"""
Kraken Long/Short Margin Bot
Strategy : Supertrend(ATR10/3.0) + MACD(12/26/9) + Volume ≥ 0.6× avg + RSI on 1h candles
Direction: LONG (spot) and SHORT (margin leverage=2) positions
Pairs    : XBTUSD and ETHUSD
Capital  : $10,000 starting
Hosting  : Render web service — HTTP status page on $PORT
"""

import base64
import hashlib
import hmac
import json
import logging
import math
import os
import random
import sys
import threading
import time
import traceback
import urllib.parse
from datetime import datetime, timezone
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path

import requests

# ═══════════════════════════════════════════════════════════════════════════════
#  CONFIG  (all overridable via env vars)
# ═══════════════════════════════════════════════════════════════════════════════

KRAKEN_API_KEY    = os.getenv('KRAKEN_API_KEY',    '')
KRAKEN_API_SECRET = os.getenv('KRAKEN_API_SECRET', '')
TELEGRAM_BOT_TOKEN = os.getenv('TELEGRAM_BOT_TOKEN', '')
TELEGRAM_CHAT_ID   = os.getenv('TELEGRAM_CHAT_ID',   '')

# Paper trading — set PAPER_TRADE=true to simulate without placing real orders
PAPER_TRADE = os.getenv('PAPER_TRADE', 'true').lower() not in ('false', '0', 'no')

PORT = int(os.getenv('PORT', '10000'))

# Trading pairs — Kraken altnames
TRADING_PAIRS = os.getenv('TRADING_PAIRS', 'XBTUSD,ETHUSD').split(',')

# Capital & sizing
POSITION_USD         = float(os.getenv('POSITION_USD',         '2000'))   # budget per trade
MIN_POSITION_USD     = float(os.getenv('MIN_POSITION_USD',     '200'))    # skip if capital below
MAX_SIMULTANEOUS     = int(  os.getenv('MAX_SIMULTANEOUS',     '2'))      # max open positions
STARTING_CAPITAL_USD = float(os.getenv('STARTING_CAPITAL_USD', '10000'))

# Risk management
STOP_LOSS_PCT              = float(os.getenv('STOP_LOSS_PCT',              '0.04'))  # 4%
TAKE_PROFIT_PCT            = float(os.getenv('TAKE_PROFIT_PCT',            '0.08'))  # 8%
PORTFOLIO_STOP_PCT         = float(os.getenv('PORTFOLIO_STOP_PCT',         '0.50'))  # halt at 50% loss
TRAILING_STOP_MIN_PEAK_PCT = float(os.getenv('TRAILING_STOP_MIN_PEAK_PCT', '1.5'))   # trail fires at ≥1.5% peak

# Margin
LEVERAGE = int(os.getenv('LEVERAGE', '2'))   # minimum for Kraken margin (enables shorts)

# Entry filters
RSI_LONG_MIN  = float(os.getenv('RSI_LONG_MIN',  '40'))   # long RSI lower bound
RSI_LONG_MAX  = float(os.getenv('RSI_LONG_MAX',  '70'))   # long RSI upper bound
RSI_SHORT_MIN = float(os.getenv('RSI_SHORT_MIN', '30'))   # short RSI lower bound
RSI_SHORT_MAX = float(os.getenv('RSI_SHORT_MAX', '60'))   # short RSI upper bound
VOLUME_MULT   = float(os.getenv('VOLUME_MULT',   '0.6'))  # last candle vol ≥ 0.6× 20-candle avg

# Indicator parameters
ST_PERIOD     = int(  os.getenv('ST_PERIOD',     '10'))
ST_MULTIPLIER = float(os.getenv('ST_MULTIPLIER', '3.0'))
MACD_FAST     = int(  os.getenv('MACD_FAST',     '12'))
MACD_SLOW     = int(  os.getenv('MACD_SLOW',     '26'))
MACD_SIGNAL   = int(  os.getenv('MACD_SIGNAL',   '9'))
RSI_PERIOD    = int(  os.getenv('RSI_PERIOD',    '14'))

# Timing
POSITION_CHECK_S    = int(os.getenv('POSITION_CHECK_S',    '30'))
SCAN_INTERVAL_MIN_S = int(os.getenv('SCAN_INTERVAL_MIN_S', '3500'))
SCAN_INTERVAL_MAX_S = int(os.getenv('SCAN_INTERVAL_MAX_S', '3700'))
STATS_SAVE_INTERVAL = int(os.getenv('STATS_SAVE_INTERVAL', '60'))

# Re-entry cooldowns
REENTRY_COOLDOWN_S      = int(os.getenv('REENTRY_COOLDOWN_S',      str(1 * 3600)))   # 1h after any close
REENTRY_COOLDOWN_LOSS_S = int(os.getenv('REENTRY_COOLDOWN_LOSS_S', str(6 * 3600)))   # 6h after stop-loss

# State files
_data_dir    = (Path('/var/data')
                if Path('/var/data').is_dir() and Path('/var/data').stat().st_mode & 0o200
                else Path('.'))
STATE_FILE   = str(_data_dir / 'kraken_ls_state.json')
JOURNAL_FILE = str(_data_dir / 'kraken_ls_journal.md')
LOG_FILE     = str(_data_dir / 'kraken_ls_bot.log')

# ── Logging ───────────────────────────────────────────────────────────────────
logging.basicConfig(
    level=logging.INFO,
    format='%(asctime)s [%(levelname)s] %(message)s',
    handlers=[
        logging.StreamHandler(sys.stdout),
        logging.FileHandler(LOG_FILE),
    ],
)
log = logging.getLogger(__name__)


# ═══════════════════════════════════════════════════════════════════════════════
#  UTILITIES
# ═══════════════════════════════════════════════════════════════════════════════

def notify(message: str):
    """Send Telegram alert — silent no-op if not configured."""
    if not TELEGRAM_BOT_TOKEN or not TELEGRAM_CHAT_ID:
        return
    for attempt in range(3):
        try:
            r = requests.post(
                f'https://api.telegram.org/bot{TELEGRAM_BOT_TOKEN}/sendMessage',
                json={'chat_id': TELEGRAM_CHAT_ID, 'text': message, 'parse_mode': 'HTML'},
                timeout=10,
            )
            if r.ok:
                return
        except Exception as e:
            log.warning("Telegram failed (attempt %d): %s", attempt + 1, e)
        time.sleep(2)


def base_asset(pair: str) -> str:
    """'XBTUSD' → 'XBT', 'ETHUSD' → 'ETH'"""
    return pair[:-3] if pair.endswith('USD') else pair[:3]


def pct_str(val: float) -> str:
    return f"{val:+.2f}%"


# ═══════════════════════════════════════════════════════════════════════════════
#  SIGNAL COMPUTATION
# ═══════════════════════════════════════════════════════════════════════════════

def calc_ema(values: list, period: int) -> list:
    if len(values) < period:
        return [None] * len(values)
    k   = 2 / (period + 1)
    out = [None] * (period - 1)
    out.append(sum(values[:period]) / period)
    for v in values[period:]:
        out.append(v * k + out[-1] * (1 - k))
    return out


def calc_rsi(closes: list, period: int = 14) -> list:
    if len(closes) < period + 1:
        return [None] * len(closes)
    gains, losses = [], []
    for i in range(1, len(closes)):
        d = closes[i] - closes[i - 1]
        gains.append(max(d, 0))
        losses.append(max(-d, 0))
    avg_g = sum(gains[:period]) / period
    avg_l = sum(losses[:period]) / period
    rsi = [None] * (period + 1)
    def _rsi(g, l): return 100.0 if l == 0 else 100 - 100 / (1 + g / l)
    rsi.append(_rsi(avg_g, avg_l))
    for i in range(period, len(gains)):
        avg_g = (avg_g * (period - 1) + gains[i]) / period
        avg_l = (avg_l * (period - 1) + losses[i]) / period
        rsi.append(_rsi(avg_g, avg_l))
    return rsi


def calc_atr(highs: list, lows: list, closes: list, period: int) -> list:
    trs = [highs[0] - lows[0]]
    for i in range(1, len(closes)):
        trs.append(max(highs[i] - lows[i],
                       abs(highs[i] - closes[i - 1]),
                       abs(lows[i]  - closes[i - 1])))
    atrs = [None] * period
    atrs.append(sum(trs[:period + 1]) / (period + 1))
    for t in trs[period + 1:]:
        atrs.append((atrs[-1] * (period - 1) + t) / period)
    return atrs


def calc_supertrend(highs, lows, closes, period=10, multiplier=3.0):
    atrs      = calc_atr(highs, lows, closes, period)
    n         = len(closes)
    direction = [None] * n
    st_val    = [None] * n
    ub = lb   = None
    for i in range(period + 1, n):
        if atrs[i] is None:
            continue
        hl2  = (highs[i] + lows[i]) / 2
        b_ub = hl2 + multiplier * atrs[i]
        b_lb = hl2 - multiplier * atrs[i]
        if ub is None:
            ub, lb       = b_ub, b_lb
            direction[i] = 1
            st_val[i]    = lb
            continue
        ub = b_ub if b_ub < ub or closes[i - 1] > ub else ub
        lb = b_lb if b_lb > lb or closes[i - 1] < lb else lb
        prev_dir = direction[i - 1] if direction[i - 1] else 1
        if prev_dir == -1 and closes[i] > ub:
            direction[i] = 1
        elif prev_dir == 1 and closes[i] < lb:
            direction[i] = -1
        else:
            direction[i] = prev_dir
        st_val[i] = lb if direction[i] == 1 else ub
    return direction, st_val


def calc_macd(closes, fast=12, slow=26, signal=9):
    e_fast = calc_ema(closes, fast)
    e_slow = calc_ema(closes, slow)
    macd   = [f - s if f and s else None for f, s in zip(e_fast, e_slow)]
    valid  = [m for m in macd if m is not None]
    sig    = [None] * (len(macd) - len(valid))
    sig   += calc_ema(valid, signal)
    hist   = [m - s if m and s else None for m, s in zip(macd, sig)]
    return macd, sig, hist


def detect_signal(ohlcv: list) -> tuple:
    """
    Analyse 1h candles and return (direction, indicators).

    direction : 'long'  — ST flip -1→+1, MACD > 0, vol ≥ 0.6×, RSI 40-70
                'short' — ST flip +1→-1, MACD < 0, vol ≥ 0.6×, RSI 30-60
                None    — no actionable signal
    indicators: dict of raw values for logging / state storage
    """
    if len(ohlcv) < MACD_SLOW + MACD_SIGNAL + 10:
        return None, {}

    highs  = [c[2] for c in ohlcv]
    lows   = [c[3] for c in ohlcv]
    closes = [c[4] for c in ohlcv]
    vols   = [c[5] for c in ohlcv]

    direction, st_val = calc_supertrend(highs, lows, closes, ST_PERIOD, ST_MULTIPLIER)
    _, _, macd_hist   = calc_macd(closes, MACD_FAST, MACD_SLOW, MACD_SIGNAL)
    rsi_vals          = calc_rsi(closes, RSI_PERIOD)

    last_dir  = next((d for d in reversed(direction) if d is not None), 0)
    last_st   = next((s for s in reversed(st_val)    if s is not None), 0.0)
    last_macd = next((h for h in reversed(macd_hist) if h is not None), None)
    last_rsi  = next((r for r in reversed(rsi_vals)  if r is not None), None)

    # ST flip in last 2 candles
    recent_dirs   = [d for d in direction[-3:] if d is not None]
    st_flip_long  = (len(recent_dirs) >= 2
                     and recent_dirs[-1] ==  1 and recent_dirs[-2] == -1)
    st_flip_short = (len(recent_dirs) >= 2
                     and recent_dirs[-1] == -1 and recent_dirs[-2] ==  1)

    # Volume: last candle vs 20-candle average
    recent_vols = [v for v in vols[-21:-1] if v]
    avg_vol     = sum(recent_vols) / len(recent_vols) if recent_vols else 0
    vol_ok      = vols[-1] >= avg_vol * VOLUME_MULT if avg_vol > 0 else False
    vol_ratio   = (vols[-1] / avg_vol) if avg_vol else 0

    macd_bull   = last_macd is not None and last_macd > 0
    macd_bear   = last_macd is not None and last_macd < 0
    rsi_long_ok = last_rsi is not None and RSI_LONG_MIN  < last_rsi < RSI_LONG_MAX
    rsi_short_ok= last_rsi is not None and RSI_SHORT_MIN < last_rsi < RSI_SHORT_MAX

    long_signal  = last_dir ==  1 and st_flip_long  and macd_bull and vol_ok and rsi_long_ok
    short_signal = last_dir == -1 and st_flip_short and macd_bear and vol_ok and rsi_short_ok

    signal_dir = 'long' if long_signal else ('short' if short_signal else None)

    indicators = {
        'st_direction': last_dir,
        'st_value':     last_st,
        'st_flip_long':  st_flip_long,
        'st_flip_short': st_flip_short,
        'macd_hist':    last_macd or 0.0,
        'macd_bullish': macd_bull,
        'macd_bearish': macd_bear,
        'rsi':          last_rsi or 0.0,
        'rsi_long_ok':  rsi_long_ok,
        'rsi_short_ok': rsi_short_ok,
        'vol_ratio':    vol_ratio,
        'vol_ok':       vol_ok,
    }
    return signal_dir, indicators


# ═══════════════════════════════════════════════════════════════════════════════
#  STATE MANAGEMENT
# ═══════════════════════════════════════════════════════════════════════════════

def _default_stats() -> dict:
    return {
        'total_trades':        0,
        'wins':                0,
        'losses':              0,
        'total_pnl_usd':       0.0,
        'max_drawdown_pct':    0.0,
        'current_capital_usd': STARTING_CAPITAL_USD,
        'peak_capital_usd':    STARTING_CAPITAL_USD,
        'portfolio_halted':    False,
        'halt_reason':         None,
    }


def load_state() -> dict:
    try:
        with open(STATE_FILE) as f:
            state = json.load(f)
        for key, default in (('positions', {}), ('stats', _default_stats()),
                              ('recent_closes', {}), ('trade_log', [])):
            state.setdefault(key, default)
        return state
    except FileNotFoundError:
        return {'positions': {}, 'stats': _default_stats(),
                'recent_closes': {}, 'trade_log': []}
    except Exception as e:
        log.error("State load error: %s", e)
        return {'positions': {}, 'stats': _default_stats(),
                'recent_closes': {}, 'trade_log': []}


def save_state(state: dict):
    try:
        with open(STATE_FILE, 'w') as f:
            json.dump(state, f, indent=2)
    except Exception as e:
        log.error("State save error: %s", e)


def journal_open(pos: dict):
    direction = pos['direction'].upper()
    entry = (
        f"\n\n## OPEN · {direction} {pos['pair']} · {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}\n\n"
        f"| Field | Value |\n|---|---|\n"
        f"| Direction | **{direction}** |\n"
        f"| Entry price | ${pos['entry_price_usd']:.4f} |\n"
        f"| Volume | {pos['volume']:.6f} {base_asset(pos['pair'])} |\n"
        f"| Cost basis | ${pos['cost_basis_usd']:.2f} |\n"
        f"| Stop loss | ${pos['sl_price']:.4f} (−{STOP_LOSS_PCT*100:.0f}%) |\n"
        f"| Take profit | ${pos['tp_price']:.4f} (+{TAKE_PROFIT_PCT*100:.0f}%) |\n"
        f"| Order ID | `{pos.get('order_id', 'n/a')}` |\n\n---"
    )
    try:
        with open(JOURNAL_FILE, 'a') as f:
            f.write(entry)
    except Exception:
        pass


def journal_close(pos: dict, exit_price: float, reason: str, pnl: float, capital: float):
    emoji = '✅' if pnl >= 0 else '🔴'
    entry = (
        f"\n\n## {emoji} CLOSED · {pos['direction'].upper()} {pos['pair']} · "
        f"{datetime.now().strftime('%Y-%m-%d %H:%M:%S')}\n"
        f"- Entry: ${pos['entry_price_usd']:.4f}  Vol: {pos['volume']:.6f}\n"
        f"- Exit: ${exit_price:.4f}  Reason: {reason}\n"
        f"- P&L: **{pnl:+.2f} USD**\n"
        f"- Capital after: ${capital:.2f}\n\n---"
    )
    try:
        with open(JOURNAL_FILE, 'a') as f:
            f.write(entry)
    except Exception:
        pass


# ═══════════════════════════════════════════════════════════════════════════════
#  KRAKEN API
# ═══════════════════════════════════════════════════════════════════════════════

class KrakenInsufficientFundsError(Exception):
    pass


class KrakenAPI:
    BASE_URL = 'https://api.kraken.com'

    def __init__(self, api_key: str, api_secret: str):
        self.api_key    = api_key
        self.api_secret = api_secret
        self.session    = requests.Session()
        self.session.headers.update({'User-Agent': 'KrakenLSBot/1.0'})
        self._pair_info_cache: dict = {}

    # ── Auth ──────────────────────────────────────────────────────────────────

    def _sign(self, urlpath: str, data: dict) -> str:
        postdata = urllib.parse.urlencode(data)
        encoded  = (str(data['nonce']) + postdata).encode()
        message  = urlpath.encode() + hashlib.sha256(encoded).digest()
        mac      = hmac.new(base64.b64decode(self.api_secret), message, hashlib.sha512)
        return base64.b64encode(mac.digest()).decode()

    def _public(self, endpoint: str, params: dict = None, retries: int = 3):
        url = f"{self.BASE_URL}/0/public/{endpoint}"
        for attempt in range(retries):
            try:
                r = self.session.get(url, params=params, timeout=15)
                r.raise_for_status()
                data = r.json()
                if data.get('error'):
                    raise Exception(f"Kraken error: {data['error']}")
                return data['result']
            except Exception as e:
                log.warning("Kraken public %s (attempt %d): %s", endpoint, attempt + 1, e)
                time.sleep(2 * (attempt + 1))
        return None

    def _private(self, endpoint: str, data: dict = None, retries: int = 3,
                 no_retry_errors: tuple = ()):
        data    = dict(data or {})
        urlpath = f"/0/private/{endpoint}"
        for attempt in range(retries):
            data['nonce'] = str(int(time.time() * 1000))
            try:
                sig = self._sign(urlpath, data)
                r   = self.session.post(
                    f"{self.BASE_URL}{urlpath}",
                    data=data,
                    headers={'API-Key': self.api_key, 'API-Sign': sig},
                    timeout=15,
                )
                r.raise_for_status()
                result = r.json()
                if result.get('error'):
                    err_str = str(result['error'])
                    if any(e in err_str for e in no_retry_errors):
                        raise KrakenInsufficientFundsError(err_str)
                    raise Exception(f"Kraken error: {result['error']}")
                return result['result']
            except KrakenInsufficientFundsError:
                raise
            except Exception as e:
                log.warning("Kraken private %s (attempt %d): %s", endpoint, attempt + 1, e)
                time.sleep(2 * (attempt + 1))
        return None

    # ── Market data ───────────────────────────────────────────────────────────

    def get_ohlcv(self, pair: str, interval: int = 60) -> list:
        result = self._public('OHLC', {'pair': pair, 'interval': interval})
        if not result:
            return []
        key     = next(k for k in result if k != 'last')
        candles = result[key][:-1]  # drop forming candle
        return [[int(c[0]), float(c[1]), float(c[2]), float(c[3]),
                 float(c[4]), float(c[6])] for c in candles]

    def get_ticker_price(self, pair: str) -> float:
        result = self._public('Ticker', {'pair': pair})
        if not result:
            return 0.0
        key = next(iter(result))
        return float(result[key]['c'][0])

    def get_ticker_prices(self, pairs: list) -> dict:
        if not pairs:
            return {}
        result = self._public('Ticker', {'pair': ','.join(pairs)})
        if not result:
            return {}
        prices = {}
        for requested in pairs:
            asset = base_asset(requested)
            for k, v in result.items():
                if asset.upper() in k.upper():
                    prices[requested] = float(v['c'][0])
                    break
        return prices

    def get_pair_info(self, pair: str) -> dict:
        if pair in self._pair_info_cache:
            return self._pair_info_cache[pair]
        result = self._public('AssetPairs', {'pair': pair})
        if not result:
            info = {'ordermin': 0.0, 'lot_decimals': 8}
        else:
            key  = next(iter(result))
            info = {
                'ordermin':     float(result[key].get('ordermin',    0)),
                'lot_decimals': int(  result[key].get('lot_decimals', 8)),
            }
        self._pair_info_cache[pair] = info
        return info

    def get_order_min(self, pair: str) -> float:
        return self.get_pair_info(pair)['ordermin']

    def floor_volume(self, pair: str, volume: float) -> float:
        decimals = self.get_pair_info(pair)['lot_decimals']
        factor   = 10 ** decimals
        return math.floor(volume * factor) / factor

    def get_usd_balance(self) -> float:
        if PAPER_TRADE:
            return STARTING_CAPITAL_USD
        bal = self._private('Balance') or {}
        return float(bal.get('ZUSD', 0))

    # ── Orders ────────────────────────────────────────────────────────────────

    def _paper_txid(self) -> str:
        return f"PAPER-{int(time.time()*1000)}"

    def _paper_fill(self, pair: str, volume: float) -> dict:
        """Fake fill order dict using live mid price."""
        price = self.get_ticker_price(pair)
        cost  = price * volume
        fee   = cost * 0.0014   # approximate maker fee
        return {
            'status':   'closed',
            'vol_exec': str(volume),
            'cost':     str(cost),
            'fee':      str(fee),
        }

    def spot_buy(self, pair: str, volume: float) -> str | None:
        """Spot market buy (for LONG entry)."""
        if PAPER_TRADE:
            txid = self._paper_txid()
            log.info("[PAPER] spot_buy %s vol=%.6f txid=%s", pair, volume, txid)
            return txid
        result = self._private('AddOrder', {
            'pair':      pair,
            'type':      'buy',
            'ordertype': 'market',
            'volume':    f'{volume:.8f}',
        })
        if not result:
            return None
        txids = result.get('txid', [])
        return txids[0] if txids else None

    def spot_sell(self, pair: str, volume: float) -> str | None:
        """Spot market sell (for LONG exit)."""
        if PAPER_TRADE:
            txid = self._paper_txid()
            log.info("[PAPER] spot_sell %s vol=%.6f txid=%s", pair, volume, txid)
            return txid
        result = self._private('AddOrder', {
            'pair':      pair,
            'type':      'sell',
            'ordertype': 'market',
            'volume':    f'{volume:.8f}',
        }, no_retry_errors=('EOrder:Insufficient funds',))
        if not result:
            return None
        txids = result.get('txid', [])
        return txids[0] if txids else None

    def margin_sell(self, pair: str, volume: float) -> str | None:
        """Open a short position — margin sell (borrow asset, sell it)."""
        if PAPER_TRADE:
            txid = self._paper_txid()
            log.info("[PAPER] margin_sell %s vol=%.6f txid=%s", pair, volume, txid)
            return txid
        result = self._private('AddOrder', {
            'pair':      pair,
            'type':      'sell',
            'ordertype': 'market',
            'volume':    f'{volume:.8f}',
            'leverage':  str(LEVERAGE),
        })
        if not result:
            return None
        txids = result.get('txid', [])
        return txids[0] if txids else None

    def margin_buy_close(self, pair: str, volume: float) -> str | None:
        """Close a short position — buy to cover the borrowed asset."""
        if PAPER_TRADE:
            txid = self._paper_txid()
            log.info("[PAPER] margin_buy_close %s vol=%.6f txid=%s", pair, volume, txid)
            return txid
        result = self._private('AddOrder', {
            'pair':      pair,
            'type':      'buy',
            'ordertype': 'market',
            'volume':    f'{volume:.8f}',
            'leverage':  str(LEVERAGE),
        })
        if not result:
            return None
        txids = result.get('txid', [])
        return txids[0] if txids else None

    def wait_for_fill(self, txid: str, timeout: int = 90, pair: str = '', volume: float = 0):
        if PAPER_TRADE:
            return self._paper_fill(pair, volume)
        deadline = time.time() + timeout
        while time.time() < deadline:
            result = self._private('QueryOrders', {'txid': txid, 'trades': 'true'})
            if result:
                order  = result.get(txid, {})
                status = order.get('status', '')
                if status == 'closed':
                    return order
                if status in ('canceled', 'expired'):
                    log.warning("Order %s %s", txid, status)
                    return None
            time.sleep(2)
        log.warning("Order %s timed out", txid)
        return None


# ═══════════════════════════════════════════════════════════════════════════════
#  HTTP STATUS PAGE
# ═══════════════════════════════════════════════════════════════════════════════

# Shared state reference for HTTP handler
_bot_state_ref: dict = {}

def _render_html() -> str:
    state   = _bot_state_ref
    stats   = state.get('stats', {})
    pos     = state.get('positions', {})
    log_    = state.get('trade_log', [])
    halted  = stats.get('portfolio_halted', False)

    capital = stats.get('current_capital_usd', STARTING_CAPITAL_USD)
    total_t = stats.get('total_trades', 0)
    wins    = stats.get('wins', 0)
    losses  = stats.get('losses', 0)
    wr      = (wins / total_t * 100) if total_t else 0
    pnl_tot = stats.get('total_pnl_usd', 0.0)
    dd      = stats.get('max_drawdown_pct', 0.0)
    status_color = '#ff4444' if halted else ('#f0a500' if PAPER_TRADE else '#00cc66')
    status_text  = 'HALTED' if halted else ('PAPER' if PAPER_TRADE else 'LIVE')
    now_str = datetime.now(timezone.utc).strftime('%Y-%m-%d %H:%M UTC')

    # ── Open positions ─────────────────────────────────────────────────────
    rows_open = ''
    for pair, p in pos.items():
        direction = p.get('direction', '?').upper()
        entry  = p.get('entry_price_usd', 0)
        cur    = p.get('last_price_usd', entry)
        sl     = p.get('sl_price', 0)
        tp     = p.get('tp_price', 0)
        opened = p.get('opened_at', '')[:16].replace('T', ' ')
        if direction == 'LONG':
            pct_change = (cur - entry) / entry * 100 if entry else 0
            pnl_usd    = (cur - entry) * p.get('volume', 0)
        else:
            pct_change = (entry - cur) / entry * 100 if entry else 0
            pnl_usd    = (entry - cur) * p.get('volume', 0)
        pnl_color  = '#00cc66' if pnl_usd >= 0 else '#ff6666'
        dir_color  = '#66aaff' if direction == 'LONG' else '#ff9944'
        rows_open += (
            f"<tr>"
            f"<td>{pair}</td>"
            f"<td style='color:{dir_color};font-weight:bold'>{direction}</td>"
            f"<td>${entry:,.2f}</td>"
            f"<td>${cur:,.2f}</td>"
            f"<td style='color:{pnl_color}'>{pct_change:+.2f}%</td>"
            f"<td style='color:{pnl_color}'>${pnl_usd:+,.2f}</td>"
            f"<td>${sl:,.2f}</td>"
            f"<td>${tp:,.2f}</td>"
            f"<td>{opened}</td>"
            f"</tr>\n"
        )
    if not rows_open:
        rows_open = "<tr><td colspan='9' style='text-align:center;color:#666'>No open positions</td></tr>"

    # ── Closed trades ──────────────────────────────────────────────────────
    running   = 0.0
    rows_log  = ''
    recent_log = list(reversed(log_[-50:]))   # newest first
    for i, t in enumerate(recent_log, 1):
        direction = t.get('direction', '?').upper()
        pair      = t.get('pair', '')
        ep        = t.get('entry_price', 0)
        xp        = t.get('exit_price', 0)
        pnl_v     = t.get('pnl', 0.0)
        reason    = t.get('reason', '')
        et        = t.get('entry_time', '')[:16].replace('T', ' ')
        xt        = t.get('exit_time', '')[:16].replace('T', ' ')
        running  += pnl_v
        pnl_color = '#00cc66' if pnl_v >= 0 else '#ff6666'
        run_color = '#00cc66' if running >= 0 else '#ff6666'
        dir_color = '#66aaff' if direction == 'LONG' else '#ff9944'
        rows_log += (
            f"<tr>"
            f"<td>{i}</td>"
            f"<td>{pair}</td>"
            f"<td style='color:{dir_color};font-weight:bold'>{direction}</td>"
            f"<td>{et}</td>"
            f"<td>${ep:,.2f}</td>"
            f"<td>{xt}</td>"
            f"<td>${xp:,.2f}</td>"
            f"<td>{reason.replace('_',' ').title()}</td>"
            f"<td style='color:{pnl_color}'>${pnl_v:+,.2f}</td>"
            f"<td style='color:{run_color};border-left:1px solid #1c1c38'>${running:+,.2f}</td>"
            f"</tr>\n"
        )
    if not rows_log:
        rows_log = "<tr><td colspan='10' style='text-align:center;color:#666'>No closed trades yet</td></tr>"

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta http-equiv="refresh" content="30">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Kraken L/S Bot</title>
<style>
  * {{ box-sizing: border-box; margin: 0; padding: 0 }}
  body {{ background: #0d0d1a; color: #e0e0e0; font-family: 'Courier New', monospace;
          font-size: 13px; padding: 20px }}
  h1 {{ font-size: 22px; color: #fff; margin-bottom: 4px }}
  h2 {{ font-size: 15px; color: #aaa; margin: 20px 0 8px }}
  .badge {{ display:inline-block; padding:3px 10px; border-radius:4px;
            color:#fff; font-weight:bold; font-size:12px }}
  .stats {{ display:flex; flex-wrap:wrap; gap:12px; margin-bottom:20px }}
  .stat {{ background:#12122a; border:1px solid #1c1c38; border-radius:6px;
           padding:10px 18px; min-width:140px }}
  .stat .label {{ font-size:11px; color:#888; margin-bottom:4px }}
  .stat .value {{ font-size:18px; font-weight:bold; color:#fff }}
  table {{ width:100%; border-collapse:collapse; margin-bottom:20px }}
  th {{ background:#12122a; color:#aaa; padding:7px 10px; text-align:left;
        font-size:11px; border-bottom:2px solid #1c1c38 }}
  td {{ padding:6px 10px; border-bottom:1px solid #1a1a2e }}
  tr:hover td {{ background:#0f0f22 }}
  .ts {{ color:#888; font-size:11px; margin-top:8px }}
</style>
</head>
<body>
<h1>⚡ Kraken Long/Short Margin Bot
  &nbsp;<span class="badge" style="background:{status_color}">{status_text}</span>
</h1>
<p class="ts">Pairs: {', '.join(TRADING_PAIRS)} &nbsp;|&nbsp; {now_str} (auto-refresh 30s)</p>

<h2>Portfolio</h2>
<div class="stats">
  <div class="stat"><div class="label">Cash Capital</div>
    <div class="value">${capital:,.2f}</div></div>
  <div class="stat"><div class="label">Starting Capital</div>
    <div class="value">${STARTING_CAPITAL_USD:,.0f}</div></div>
  <div class="stat"><div class="label">Realised P&amp;L</div>
    <div class="value" style="color:{'#00cc66' if pnl_tot>=0 else '#ff6666'}">${pnl_tot:+,.2f}</div></div>
  <div class="stat"><div class="label">Total Trades</div>
    <div class="value">{total_t}</div></div>
  <div class="stat"><div class="label">Win Rate</div>
    <div class="value">{wr:.0f}% ({wins}W / {losses}L)</div></div>
  <div class="stat"><div class="label">Max Drawdown</div>
    <div class="value" style="color:#ff9944">{dd:.1f}%</div></div>
  <div class="stat"><div class="label">Open Positions</div>
    <div class="value">{len(pos)}</div></div>
  <div class="stat"><div class="label">SL / TP</div>
    <div class="value">{STOP_LOSS_PCT*100:.0f}% / {TAKE_PROFIT_PCT*100:.0f}%</div></div>
</div>

<h2>Open Positions ({len(pos)})</h2>
<table>
<tr>
  <th>Pair</th><th>Dir</th><th>Entry</th><th>Current</th>
  <th>Chg%</th><th>Unreal P&amp;L</th><th>Stop Loss</th><th>Take Profit</th><th>Since</th>
</tr>
{rows_open}
</table>

<h2>Trade Log (last 50, newest first)</h2>
<table>
<tr>
  <th>#</th><th>Pair</th><th>Dir</th><th>Entry Time</th><th>Entry $</th>
  <th>Exit Time</th><th>Exit $</th><th>Reason</th><th>P&amp;L</th>
  <th style="border-left:1px solid #1c1c38">Running P&amp;L</th>
</tr>
{rows_log}
</table>
</body>
</html>"""


class _StatusHandler(BaseHTTPRequestHandler):
    def do_GET(self):
        html = _render_html().encode('utf-8')
        self.send_response(200)
        self.send_header('Content-Type',   'text/html; charset=utf-8')
        self.send_header('Content-Length', str(len(html)))
        self.end_headers()
        self.wfile.write(html)

    def log_message(self, fmt, *args):
        pass  # silence access log


def _start_http_server():
    srv = HTTPServer(('0.0.0.0', PORT), _StatusHandler)
    log.info("HTTP status page on port %d", PORT)
    srv.serve_forever()


# ═══════════════════════════════════════════════════════════════════════════════
#  MAIN BOT
# ═══════════════════════════════════════════════════════════════════════════════

class KrakenLSBot:
    REENTRY_COOLDOWN_S      = REENTRY_COOLDOWN_S
    REENTRY_COOLDOWN_LOSS_S = REENTRY_COOLDOWN_LOSS_S

    def __init__(self):
        if PAPER_TRADE:
            log.info("🟡 PAPER TRADING MODE — no real orders will be placed")
        else:
            if not KRAKEN_API_KEY:
                raise ValueError("KRAKEN_API_KEY not set")
            if not KRAKEN_API_SECRET:
                raise ValueError("KRAKEN_API_SECRET not set")

        self.api     = KrakenAPI(KRAKEN_API_KEY, KRAKEN_API_SECRET)
        self.running = True
        self._last_summary_date = ''

        _var = Path('/var/data')
        log.info("State storage: %s", '/var/data' if _var.is_dir() else 'local dir')

        self.state         = load_state()
        self.positions     = self.state.setdefault('positions', {})
        self.stats         = self.state.setdefault('stats', _default_stats())
        self.recent_closes = self.state.setdefault('recent_closes', {})
        self.trade_log     = self.state.setdefault('trade_log', [])

        # Make state accessible to HTTP handler
        _bot_state_ref.update(self.state)

        # ── Capital reconciliation ─────────────────────────────────────────────
        if PAPER_TRADE:
            # Paper mode: trust state file; reset to starting capital on first run
            if self.stats['current_capital_usd'] == STARTING_CAPITAL_USD and not self.positions:
                log.info("[PAPER] Starting capital: $%.2f", STARTING_CAPITAL_USD)
            else:
                log.info("[PAPER] Resuming — capital: $%.2f | positions: %d",
                         self.stats['current_capital_usd'], len(self.positions))
        else:
            on_exchange = self.api.get_usd_balance()
            in_state    = self.stats['current_capital_usd']
            log.info("USD on Kraken: $%.2f | state: $%.2f", on_exchange, in_state)
            if abs(on_exchange - in_state) > 50.0:
                log.warning("Reconciling capital: $%.2f → $%.2f", in_state, on_exchange)
                self.stats['current_capital_usd'] = on_exchange
                save_state(self.state)

        # ── Prune expired cooldowns ────────────────────────────────────────────
        expired = []
        for pair, info in self.recent_closes.items():
            try:
                ts        = info if isinstance(info, str) else info.get('closed_at', '')
                sl_losses = 0 if isinstance(info, str) else info.get('sl_losses', 0)
                age_s     = (datetime.now() - datetime.fromisoformat(ts)).total_seconds()
                cooldown  = (self.REENTRY_COOLDOWN_LOSS_S if sl_losses >= 1
                             else self.REENTRY_COOLDOWN_S)
                if age_s > cooldown:
                    expired.append(pair)
            except Exception:
                expired.append(pair)
        for pair in expired:
            del self.recent_closes[pair]
        if expired:
            log.info("Pruned %d expired cooldown(s)", len(expired))
            save_state(self.state)

        log.info("═" * 65)
        log.info("KRAKEN L/S MARGIN BOT")
        log.info("Pairs: %s  |  Position: $%.0f  |  Max: %d  |  SL: %.0f%%  TP: %.0f%%",
                 ', '.join(TRADING_PAIRS), POSITION_USD, MAX_SIMULTANEOUS,
                 STOP_LOSS_PCT * 100, TAKE_PROFIT_PCT * 100)
        log.info("Capital: $%.2f  |  Open positions: %d",
                 self.stats['current_capital_usd'], len(self.positions))
        log.info("═" * 65)

        mode_tag = "🟡 [PAPER] " if PAPER_TRADE else ""
        notify(
            f"🟢 <b>{mode_tag}Kraken L/S Bot Started</b>\n"
            f"Capital: ${self.stats['current_capital_usd']:,.2f}\n"
            f"Open positions: {len(self.positions)}\n"
            f"Scanning: {', '.join(TRADING_PAIRS)}\n"
            f"SL: {STOP_LOSS_PCT*100:.0f}%  TP: {TAKE_PROFIT_PCT*100:.0f}%\n"
            + (f"⚠️ Paper trading — no real orders" if PAPER_TRADE else "")
        )

    # ── CAN OPEN ──────────────────────────────────────────────────────────────

    def _can_open(self, pair: str) -> bool:
        if self.stats.get('portfolio_halted'):
            return False
        if len(self.positions) >= MAX_SIMULTANEOUS:
            return False
        if pair in self.positions:
            return False   # already in a position on this pair (either direction)
        if self.stats['current_capital_usd'] < MIN_POSITION_USD:
            log.warning("Insufficient capital ($%.2f) — min $%.2f",
                        self.stats['current_capital_usd'], MIN_POSITION_USD)
            return False

        info = self.recent_closes.get(pair)
        if info:
            try:
                ts        = info if isinstance(info, str) else info.get('closed_at', '')
                sl_losses = 0 if isinstance(info, str) else info.get('sl_losses', 0)
                age_s     = (datetime.now() - datetime.fromisoformat(ts)).total_seconds()
                cooldown  = (self.REENTRY_COOLDOWN_LOSS_S if sl_losses >= 1
                             else self.REENTRY_COOLDOWN_S)
                if age_s < cooldown:
                    log.debug("Cooldown active %s — %.0f min remaining", pair, (cooldown-age_s)/60)
                    return False
            except Exception:
                pass
        return True

    # ── OPEN POSITION ─────────────────────────────────────────────────────────

    def _open_position(self, pair: str, direction: str, indicators: dict):
        if not self._can_open(pair):
            return

        price = self.api.get_ticker_price(pair)
        if price <= 0:
            log.warning("Cannot get price for %s — skipping", pair)
            return

        budget_usd = min(POSITION_USD, self.stats['current_capital_usd'])
        volume     = self.api.floor_volume(pair, budget_usd / price)

        min_vol = self.api.get_order_min(pair)
        if min_vol > 0 and volume < min_vol:
            log.warning("%.6f below Kraken min %.6f — skipping %s", volume, min_vol, pair)
            return

        log.info("Opening %s %s | budget $%.2f | price $%.2f | vol %.6f",
                 direction.upper(), pair, budget_usd, price, volume)

        # Place the order
        if direction == 'long':
            txid = self.api.spot_buy(pair, volume)
        else:
            txid = self.api.margin_sell(pair, volume)

        if not txid:
            log.error("%s order failed for %s", direction, pair)
            notify(f"⚠️ <b>ORDER FAILED — {direction.upper()} {pair}</b>")
            return

        order = self.api.wait_for_fill(txid, timeout=90, pair=pair, volume=volume)
        if not order:
            log.error("Order %s did not confirm for %s", txid, pair)
            notify(f"⚠️ <b>ORDER UNFILLED — {direction.upper()} {pair}</b>\nTxid: {txid}")
            return

        vol_exec = float(order.get('vol_exec', volume))
        cost     = float(order.get('cost',     budget_usd))
        fee      = float(order.get('fee',      0))

        if direction == 'long':
            # Long: we paid cost + fee for the asset
            total_paid  = cost + fee
            entry_price = total_paid / vol_exec if vol_exec > 0 else price
            cost_basis  = total_paid
        else:
            # Short: Kraken 'cost' = notional value of the sale; fee is our cost to borrow
            # We reserve POSITION_USD as capital; entry_price from execution
            entry_price = cost / vol_exec if vol_exec > 0 else price
            cost_basis  = budget_usd  # margin reserved

        if direction == 'long':
            sl_price = entry_price * (1 - STOP_LOSS_PCT)
            tp_price = entry_price * (1 + TAKE_PROFIT_PCT)
        else:
            sl_price = entry_price * (1 + STOP_LOSS_PCT)   # short SL: price RISES
            tp_price = entry_price * (1 - TAKE_PROFIT_PCT) # short TP: price FALLS

        pos = {
            'pair':            pair,
            'direction':       direction,
            'volume':          vol_exec,
            'entry_price_usd': entry_price,
            'cost_basis_usd':  cost_basis,
            'sl_price':        sl_price,
            'tp_price':        tp_price,
            'indicators':      indicators,
            'opened_at':       datetime.now().isoformat(),
            'order_id':        txid,
            'peak_price_usd':  entry_price,
            'last_price_usd':  entry_price,
        }

        self.positions[pair] = pos
        self.stats['current_capital_usd'] -= cost_basis
        _bot_state_ref.update(self.state)
        save_state(self.state)
        journal_open(pos)

        dir_sym = '🟢' if direction == 'long' else '🔴'
        log.info("OPENED %s %s | entry $%.2f | vol %.6f | SL $%.2f | TP $%.2f | capital $%.2f",
                 direction.upper(), pair, entry_price, vol_exec, sl_price, tp_price,
                 self.stats['current_capital_usd'])
        notify(
            f"{dir_sym} <b>POSITION OPENED — {direction.upper()}</b>\n"
            f"Pair:    {pair}\n"
            f"Entry:   ${entry_price:,.2f}\n"
            f"Volume:  {vol_exec:.6f} {base_asset(pair)}\n"
            f"SL:      ${sl_price:,.2f} (−{STOP_LOSS_PCT*100:.0f}%)\n"
            f"TP:      ${tp_price:,.2f} (+{TAKE_PROFIT_PCT*100:.0f}%)\n"
            f"Capital: ${self.stats['current_capital_usd']:,.2f}"
        )

    # ── CLOSE POSITION ────────────────────────────────────────────────────────

    def _close_position(self, pair: str, reason: str, exit_price: float = 0.0):
        pos = self.positions.get(pair)
        if not pos:
            return

        direction = pos['direction']
        volume    = pos['volume']

        # Place the closing order
        if direction == 'long':
            txid = self.api.spot_sell(pair, volume)
        else:
            txid = self.api.margin_buy_close(pair, volume)

        if not txid:
            log.error("Close order failed for %s (%s) — retrying next cycle", pair, direction)
            pos['close_failed_at'] = datetime.now().isoformat()
            pos['close_reason']    = reason
            save_state(self.state)
            notify(f"⚠️ <b>CLOSE FAILED — {direction.upper()} {pair}</b>\nReason: {reason}")
            return

        order = self.api.wait_for_fill(txid, timeout=90, pair=pair, volume=volume)
        if not order:
            log.error("Close order %s did not confirm for %s", txid, pair)
            pos['close_failed_at'] = datetime.now().isoformat()
            pos['close_reason']    = reason
            save_state(self.state)
            notify(f"⚠️ <b>CLOSE UNFILLED — {pair}</b>\nTxid: {txid}")
            return

        vol_exec  = float(order.get('vol_exec', volume))
        cost      = float(order.get('cost',  0))
        fee       = float(order.get('fee',   0))

        # Calculate P&L
        entry = pos['entry_price_usd']
        if direction == 'long':
            # received = sale proceeds minus fee
            received   = cost - fee
            actual_exit = received / vol_exec if vol_exec > 0 else (exit_price or entry)
            pnl        = received - pos['cost_basis_usd']
            returned   = received
        else:
            # Cost to buy-back + fee
            total_paid  = cost + fee
            actual_exit = total_paid / vol_exec if vol_exec > 0 else (exit_price or entry)
            pnl         = (entry - actual_exit) * vol_exec   # short: profit when price falls
            returned    = pos['cost_basis_usd'] + pnl        # margin + profit (or minus loss)

        if returned <= 0:
            log.warning("Zero returned capital for %s — estimating", pair)
            returned = max(0, pos['cost_basis_usd'] + pnl)

        # ── Update stats ──────────────────────────────────────────────────────
        self.stats['current_capital_usd'] += returned
        self.stats['total_trades']        += 1
        self.stats['total_pnl_usd']       += pnl
        self.stats['peak_capital_usd']     = max(
            self.stats.get('peak_capital_usd', STARTING_CAPITAL_USD),
            self.stats['current_capital_usd'])
        peak = self.stats['peak_capital_usd']
        dd   = (peak - self.stats['current_capital_usd']) / peak * 100 if peak > 0 else 0
        self.stats['max_drawdown_pct'] = max(self.stats.get('max_drawdown_pct', 0), dd)
        if pnl >= 0:
            self.stats['wins'] += 1
        else:
            self.stats['losses'] += 1

        # ── Trade log ──────────────────────────────────────────────────────────
        self.trade_log.append({
            'pair':        pair,
            'direction':   direction,
            'entry_price': entry,
            'exit_price':  actual_exit,
            'volume':      vol_exec,
            'pnl':         pnl,
            'reason':      reason,
            'entry_time':  pos.get('opened_at', ''),
            'exit_time':   datetime.now().isoformat(),
        })
        if len(self.trade_log) > 100:
            self.trade_log = self.trade_log[-100:]

        journal_close(pos, actual_exit, reason, pnl, self.stats['current_capital_usd'])

        win_rate = (self.stats['wins'] / self.stats['total_trades'] * 100
                    if self.stats['total_trades'] else 0)
        log.info("CLOSED %s %s | P&L $%+.2f | capital $%.2f | %dW/%dL (%.0f%%)",
                 direction.upper(), pair, pnl,
                 self.stats['current_capital_usd'],
                 self.stats['wins'], self.stats['losses'], win_rate)

        emoji  = '✅' if pnl >= 0 else '🔴'
        result = 'WIN' if pnl >= 0 else 'LOSS'
        notify(
            f"{emoji} <b>TRADE CLOSED — {result}</b>\n"
            f"Pair:     {pair}  ({direction.upper()})\n"
            f"Reason:   {reason.replace('_', ' ').title()}\n"
            f"Entry:    ${entry:,.2f}\n"
            f"Exit:     ${actual_exit:,.2f}\n"
            f"P&L:      ${pnl:+,.2f}\n"
            f"Capital:  ${self.stats['current_capital_usd']:,.2f}\n"
            f"Win rate: {win_rate:.0f}% ({self.stats['wins']}W/{self.stats['losses']}L)"
        )

        self._record_close(pair, reason)

    def _record_close(self, pair: str, reason: str):
        prior     = self.recent_closes.get(pair, {})
        sl_losses = (prior.get('sl_losses', 0) if isinstance(prior, dict) else 0)
        if reason == 'stop_loss':
            sl_losses += 1
        self.recent_closes[pair] = {
            'closed_at': datetime.now().isoformat(),
            'sl_losses': sl_losses,
        }
        if sl_losses >= 1:
            log.info("Re-entry cooldown extended to 24h for %s (SL hits: %d)", pair, sl_losses)
        if pair in self.positions:
            del self.positions[pair]
        _bot_state_ref.update(self.state)
        save_state(self.state)

    # ── POSITION MONITORING ───────────────────────────────────────────────────

    def _check_positions(self):
        if not self.positions:
            return

        prices = self.api.get_ticker_prices(list(self.positions.keys()))

        for pair in list(self.positions.keys()):
            pos = self.positions.get(pair)
            if not pos:
                continue
            try:
                # Retry failed close
                if pos.get('close_failed_at'):
                    prior_reason = pos.get('close_reason', 'stop_loss')
                    log.warning("Retrying failed close for %s (reason: %s)", pair, prior_reason)
                    pos.pop('close_failed_at', None)
                    pos.pop('close_reason',    None)
                    self._close_position(pair, prior_reason)
                    continue

                price = prices.get(pair, 0.0)
                if price <= 0:
                    price = self.api.get_ticker_price(pair)
                if price <= 0:
                    continue

                pos['last_price_usd'] = price
                direction = pos['direction']
                entry     = pos['entry_price_usd']
                st_trail  = pos.get('indicators', {}).get('st_value', 0)

                if direction == 'long':
                    # Update peak (highest price seen)
                    if price > pos.get('peak_price_usd', entry):
                        pos['peak_price_usd'] = price
                    peak          = pos.get('peak_price_usd', entry)
                    peak_gain_pct = (peak - entry) / entry * 100
                    pct           = (price - entry) / entry * 100

                    if price <= pos['sl_price']:
                        log.warning("STOP LOSS  LONG %s | $%.2f ≤ SL $%.2f",
                                    pair, price, pos['sl_price'])
                        self._close_position(pair, 'stop_loss', price)

                    elif (st_trail > pos['sl_price'] and price <= st_trail
                          and peak_gain_pct >= TRAILING_STOP_MIN_PEAK_PCT):
                        log.info("TRAIL STOP LONG %s | $%.2f ≤ ST $%.2f | peak +%.2f%%",
                                 pair, price, st_trail, peak_gain_pct)
                        self._close_position(pair, 'trailing_stop', price)

                    elif price >= pos['tp_price']:
                        log.info("TAKE PROFIT LONG %s | $%.2f ≥ TP $%.2f",
                                 pair, price, pos['tp_price'])
                        self._close_position(pair, 'take_profit', price)

                    else:
                        log.debug("LONG  %s $%.2f %+.2f%%  SL $%.2f  ST $%.2f  TP $%.2f",
                                  pair, price, pct, pos['sl_price'], st_trail, pos['tp_price'])

                else:  # short
                    # Update peak (lowest price seen — most favourable for short)
                    if price < pos.get('peak_price_usd', entry):
                        pos['peak_price_usd'] = price
                    peak          = pos.get('peak_price_usd', entry)
                    peak_gain_pct = (entry - peak) / entry * 100
                    pct           = (entry - price) / entry * 100

                    if price >= pos['sl_price']:
                        log.warning("STOP LOSS  SHORT %s | $%.2f ≥ SL $%.2f",
                                    pair, price, pos['sl_price'])
                        self._close_position(pair, 'stop_loss', price)

                    elif (st_trail > 0 and price >= st_trail
                          and peak_gain_pct >= TRAILING_STOP_MIN_PEAK_PCT):
                        log.info("TRAIL STOP SHORT %s | $%.2f ≥ ST $%.2f | peak +%.2f%%",
                                 pair, price, st_trail, peak_gain_pct)
                        self._close_position(pair, 'trailing_stop', price)

                    elif price <= pos['tp_price']:
                        log.info("TAKE PROFIT SHORT %s | $%.2f ≤ TP $%.2f",
                                 pair, price, pos['tp_price'])
                        self._close_position(pair, 'take_profit', price)

                    else:
                        log.debug("SHORT %s $%.2f %+.2f%%  SL $%.2f  ST $%.2f  TP $%.2f",
                                  pair, price, pct, pos['sl_price'], st_trail, pos['tp_price'])

            except Exception as e:
                log.error("Error checking %s: %s", pair, e)

    # ── TRAILING STOP UPDATE (ratchet) ────────────────────────────────────────

    def _update_trailing_stops(self):
        for pair, pos in list(self.positions.items()):
            try:
                ohlcv = self.api.get_ohlcv(pair)
                if not ohlcv or len(ohlcv) < 30:
                    continue
                _, ind  = detect_signal(ohlcv)
                new_st  = ind.get('st_value', 0)
                new_dir = ind.get('st_direction', 0)
                old_st  = pos.get('indicators', {}).get('st_value', 0)

                if pos['direction'] == 'long':
                    # Ratchet lower band upward (only when still bullish)
                    if new_dir == 1 and new_st > old_st > 0:
                        pos['indicators']['st_value'] = new_st
                        log.info("Long trail ratcheted: %s $%.2f → $%.2f",
                                 pair, old_st, new_st)
                    elif new_dir == -1:
                        # ST flipped bearish — trailing stop will fire on next _check_positions
                        pos['indicators']['st_value'] = new_st
                        log.info("ST flipped bearish for LONG %s — trail updated to $%.2f",
                                 pair, new_st)
                else:  # short
                    # Ratchet upper band downward (only when still bearish)
                    if new_dir == -1 and 0 < new_st < old_st:
                        pos['indicators']['st_value'] = new_st
                        log.info("Short trail ratcheted: %s $%.2f → $%.2f",
                                 pair, old_st, new_st)
                    elif new_dir == 1:
                        # ST flipped bullish — trailing stop will fire
                        pos['indicators']['st_value'] = new_st
                        log.info("ST flipped bullish for SHORT %s — trail updated to $%.2f",
                                 pair, new_st)

                time.sleep(1)
            except Exception as e:
                log.warning("Trailing stop update failed for %s: %s", pair, e)

    # ── DAILY SUMMARY ─────────────────────────────────────────────────────────

    def _send_daily_summary(self):
        s       = self.stats
        total   = s['total_trades']
        wins    = s['wins']
        losses  = s['losses']
        win_pct = (wins / total * 100) if total else 0

        deployed_cost  = sum(p['cost_basis_usd'] for p in self.positions.values())
        deployed_value = 0.0
        for p in self.positions.values():
            cur = p.get('last_price_usd', p['entry_price_usd'])
            if p['direction'] == 'long':
                deployed_value += cur * p['volume']
            else:
                deployed_value += p['cost_basis_usd'] + (p['entry_price_usd'] - cur) * p['volume']
        unrealised_pnl = deployed_value - deployed_cost

        pos_lines = []
        for pair, p in self.positions.items():
            entry   = p['entry_price_usd']
            cur     = p.get('last_price_usd', entry)
            dir_    = p['direction'].upper()
            if p['direction'] == 'long':
                pct   = (cur - entry) / entry * 100
                unreal = (cur - entry) * p['volume']
            else:
                pct   = (entry - cur) / entry * 100
                unreal = (entry - cur) * p['volume']
            pos_lines.append(f"  {pair} {dir_} ({p.get('opened_at','')[:10]}): {pct:+.1f}%  ${unreal:+.2f}")

        notify(
            f"📊 <b>Daily Summary — Kraken L/S Bot</b>\n"
            f"{datetime.now(timezone.utc).strftime('%Y-%m-%d %H:%M UTC')}\n\n"
            f"<b>Closed Trades</b>\n"
            f"Total: {total}  |  ✅ {wins}W  🔴 {losses}L  |  Win: {win_pct:.0f}%\n"
            f"Realised P&amp;L: ${s['total_pnl_usd']:+,.2f}\n\n"
            f"<b>Open Positions ({len(self.positions)})</b>\n"
            f"{chr(10).join(pos_lines) if pos_lines else '  None'}\n"
            f"Unrealised: ${unrealised_pnl:+,.2f}\n\n"
            f"<b>Portfolio</b>\n"
            f"Cash: ${s['current_capital_usd']:,.2f}\n"
            f"Max drawdown: {s.get('max_drawdown_pct',0):.1f}%"
        )
        log.info("Daily summary sent")

    # ── PORTFOLIO STOP ────────────────────────────────────────────────────────

    def _portfolio_stop_hit(self) -> bool:
        deployed = 0.0
        for p in self.positions.values():
            cur = p.get('last_price_usd', p['entry_price_usd'])
            if p['direction'] == 'long':
                deployed += cur * p['volume']
            else:
                deployed += p['cost_basis_usd'] + (p['entry_price_usd'] - cur) * p['volume']
        total_val = self.stats['current_capital_usd'] + deployed
        loss      = STARTING_CAPITAL_USD - total_val
        return loss >= STARTING_CAPITAL_USD * PORTFOLIO_STOP_PCT

    # ── SCAN ─────────────────────────────────────────────────────────────────

    def scan_pairs(self) -> list:
        """Scan all pairs for LONG or SHORT signals. Returns [(pair, direction, ind), ...]."""
        log.info("Scanning %d pairs for signals...", len(TRADING_PAIRS))
        signals = []
        for pair in TRADING_PAIRS:
            try:
                ohlcv = self.api.get_ohlcv(pair)
                if not ohlcv or len(ohlcv) < MACD_SLOW + MACD_SIGNAL + 5:
                    time.sleep(1)
                    continue

                sig_dir, ind = detect_signal(ohlcv)
                st_sym  = f"+{ind.get('st_direction',0)}" if ind.get('st_direction',0) > 0 else str(ind.get('st_direction',0))
                log.info(
                    "  %-8s ST=%s flip_L/S=%-5s/%-5s MACD=%+.2f(%s) vol=%.2fx(%s) RSI=%.1f → %s",
                    pair, st_sym,
                    str(ind.get('st_flip_long',  False)),
                    str(ind.get('st_flip_short', False)),
                    ind.get('macd_hist', 0),
                    '↑' if ind.get('macd_bullish') else ('↓' if ind.get('macd_bearish') else '-'),
                    ind.get('vol_ratio', 0), '✓' if ind.get('vol_ok') else '✗',
                    ind.get('rsi', 0),
                    f'{sig_dir.upper()} ✅' if sig_dir else 'no signal',
                )
                if sig_dir:
                    signals.append((pair, sig_dir, ind))
                time.sleep(1)
            except Exception as e:
                log.warning("Scan error %s: %s", pair, e)
                time.sleep(1)

        log.info("Scan complete — %d signal(s)", len(signals))
        return signals

    # ── MAIN LOOP ─────────────────────────────────────────────────────────────

    def run(self):
        last_scan_time = 0.0
        last_save_time = 0.0
        scan_interval  = random.uniform(SCAN_INTERVAL_MIN_S, SCAN_INTERVAL_MAX_S)

        try:
            while self.running:
                now = time.time()

                # ── Portfolio stop ────────────────────────────────────────────
                if not self.stats.get('portfolio_halted') and self._portfolio_stop_hit():
                    deployed  = sum(p.get('last_price_usd', 0) * p.get('volume', 0)
                                    for p in self.positions.values())
                    total_val = self.stats['current_capital_usd'] + deployed
                    loss      = STARTING_CAPITAL_USD - total_val
                    loss_pct  = loss / STARTING_CAPITAL_USD * 100
                    log.critical("PORTFOLIO STOP — loss $%.2f (%.1f%%)", loss, loss_pct)
                    self.stats['portfolio_halted'] = True
                    self.stats['halt_reason']      = 'portfolio_stop'
                    for pair in list(self.positions.keys()):
                        self._close_position(pair, 'portfolio_stop')
                    save_state(self.state)
                    notify(
                        f"🚨 <b>PORTFOLIO STOP</b>\n"
                        f"Loss: ${loss:,.2f} ({loss_pct:.1f}%)\n"
                        f"All positions closed. Bot halted."
                    )
                    break

                # ── Daily summary at 08:00 UTC ────────────────────────────────
                utc_now   = datetime.now(timezone.utc).replace(tzinfo=None)
                today_str = utc_now.strftime('%Y-%m-%d')
                if utc_now.hour >= 8 and today_str != self._last_summary_date:
                    try:
                        self._send_daily_summary()
                    except Exception as e:
                        log.error("Daily summary failed: %s", e)
                    self._last_summary_date = today_str

                # ── Check open positions ──────────────────────────────────────
                self._check_positions()

                # ── Scan + trailing stop update (every ~1h) ───────────────────
                if now - last_scan_time >= scan_interval:
                    if self.positions:
                        self._update_trailing_stops()
                        save_state(self.state)

                    if (not self.stats.get('portfolio_halted')
                            and len(self.positions) < MAX_SIMULTANEOUS):
                        signals = self.scan_pairs()
                        for pair, sig_dir, ind in signals:
                            if len(self.positions) >= MAX_SIMULTANEOUS:
                                break
                            self._open_position(pair, sig_dir, ind)

                    last_scan_time = now
                    scan_interval  = random.uniform(SCAN_INTERVAL_MIN_S, SCAN_INTERVAL_MAX_S)

                # ── Periodic state save ───────────────────────────────────────
                if now - last_save_time >= STATS_SAVE_INTERVAL:
                    _bot_state_ref.update(self.state)
                    save_state(self.state)
                    pos_str = ', '.join(
                        f"{p['direction'].upper()[0]}:{k}" for k, p in self.positions.items()
                    ) or 'none'
                    log.info("Positions: %s | Capital: $%.2f | Next scan in: %.0fs",
                             pos_str, self.stats['current_capital_usd'],
                             max(0, scan_interval - (now - last_scan_time)))
                    last_save_time = now

                time.sleep(POSITION_CHECK_S)

        except KeyboardInterrupt:
            log.info("Shutting down gracefully...")
            self.running = False
        except Exception as e:
            log.critical("Fatal error: %s\n%s", e, traceback.format_exc())
            notify(f"🚨 <b>Kraken L/S Bot CRASHED</b>\n{e}")
            raise


# ═══════════════════════════════════════════════════════════════════════════════
#  ENTRY POINT
# ═══════════════════════════════════════════════════════════════════════════════

if __name__ == '__main__':
    # HTTP status page runs in a background daemon thread
    http_thread = threading.Thread(target=_start_http_server, daemon=True, name='HTTP')
    http_thread.start()

    log.info("Starting Kraken Long/Short Margin Bot — pairs: %s", ', '.join(TRADING_PAIRS))
    bot = KrakenLSBot()
    bot.run()
