// Chess Coach engine: rules (move generation, legality, SAN, FEN) + alpha-beta search.
// Written as one self-contained factory so it can run both on the page and inside a Web Worker.
function createChess() {
  'use strict';
  const P = 1, N = 2, B = 3, R = 4, Q = 5, K = 6;
  const F_CAP = 1, F_EP = 2, F_CASTLE = 4, F_DOUBLE = 8;
  const MATE = 30000, INF = 32000;

  const mailbox = [
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, 0, 1, 2, 3, 4, 5, 6, 7, -1,
    -1, 8, 9, 10, 11, 12, 13, 14, 15, -1,
    -1, 16, 17, 18, 19, 20, 21, 22, 23, -1,
    -1, 24, 25, 26, 27, 28, 29, 30, 31, -1,
    -1, 32, 33, 34, 35, 36, 37, 38, 39, -1,
    -1, 40, 41, 42, 43, 44, 45, 46, 47, -1,
    -1, 48, 49, 50, 51, 52, 53, 54, 55, -1,
    -1, 56, 57, 58, 59, 60, 61, 62, 63, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1
  ];
  const mailbox64 = [];
  for (let r = 0; r < 8; r++) for (let f = 0; f < 8; f++) mailbox64.push(21 + r * 10 + f);

  const KN = [-21, -19, -12, -8, 8, 12, 19, 21];
  const DIAG = [-11, -9, 9, 11];
  const ORTH = [-10, -1, 1, 10];
  const ALL = [-11, -10, -9, -1, 1, 9, 10, 11];
  const OFFS = [null, null, KN, DIAG, ORTH, ALL, ALL];
  const SLIDE = [false, false, false, true, true, true, false];

  // castling rights: 1 = white king side, 2 = white queen side, 4 = black king side, 8 = black queen side
  const cmask = new Array(64).fill(15);
  cmask[56] = 13; cmask[60] = 12; cmask[63] = 14; cmask[0] = 7; cmask[4] = 3; cmask[7] = 11;

  // ---- Zobrist hashing (two 32-bit halves) ----
  let seed = 0x9E3779B9 | 0;
  function rnd() { seed ^= seed << 13; seed ^= seed >>> 17; seed ^= seed << 5; return seed | 0; }
  const zp1 = new Int32Array(12 * 64), zp2 = new Int32Array(12 * 64);
  for (let i = 0; i < 12 * 64; i++) { zp1[i] = rnd(); zp2[i] = rnd(); }
  const zs1 = rnd(), zs2 = rnd();
  const zc1 = new Int32Array(16), zc2 = new Int32Array(16);
  for (let i = 0; i < 16; i++) { zc1[i] = rnd(); zc2[i] = rnd(); }
  const ze1 = new Int32Array(8), ze2 = new Int32Array(8);
  for (let i = 0; i < 8; i++) { ze1[i] = rnd(); ze2[i] = rnd(); }
  const pidx = p => (p > 0 ? p - 1 : 5 - p);

  // ---- state ----
  const board = new Int8Array(64);
  let side = 1, castle = 0, ep = -1, half = 0, fullmove = 1;
  const kingSq = [60, 4]; // [white, black]
  let h1 = 0, h2 = 0;
  const stack = [];
  const posHist = [];

  function xorP(p, sq) { const i = pidx(p) * 64 + sq; h1 ^= zp1[i]; h2 ^= zp2[i]; }
  function computeHash() {
    h1 = 0; h2 = 0;
    for (let s = 0; s < 64; s++) if (board[s]) xorP(board[s], s);
    if (side === -1) { h1 ^= zs1; h2 ^= zs2; }
    h1 ^= zc1[castle]; h2 ^= zc2[castle];
    if (ep >= 0) { h1 ^= ze1[ep & 7]; h2 ^= ze2[ep & 7]; }
  }

  const START = 'rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1';
  const CH = { p: P, n: N, b: B, r: R, q: Q, k: K };
  const PCH = ['', 'p', 'n', 'b', 'r', 'q', 'k'];

  function sqName(s) { return 'abcdefgh'[s & 7] + (8 - (s >> 3)); }
  function sqFromName(n) { return (8 - parseInt(n[1], 10)) * 8 + 'abcdefgh'.indexOf(n[0]); }

  function load(fen) {
    const parts = fen.trim().split(/\s+/);
    if (parts.length < 4) throw new Error('Bad FEN');
    board.fill(0);
    let s = 0;
    for (const c of parts[0]) {
      if (c === '/') continue;
      if (c >= '1' && c <= '8') { s += +c; continue; }
      const t = CH[c.toLowerCase()];
      if (!t || s > 63) throw new Error('Bad FEN');
      board[s] = c === c.toLowerCase() ? -t : t;
      if (t === K) kingSq[c === 'K' ? 0 : 1] = s;
      s++;
    }
    if (s !== 64) throw new Error('Bad FEN');
    let wk = 0, bk = 0;
    for (let i = 0; i < 64; i++) { if (board[i] === K) wk++; if (board[i] === -K) bk++; }
    if (wk !== 1 || bk !== 1) throw new Error('FEN needs exactly one king per side');
    side = parts[1] === 'b' ? -1 : 1;
    castle = 0;
    if (parts[2].includes('K') && board[60] === K && board[63] === R) castle |= 1;
    if (parts[2].includes('Q') && board[60] === K && board[56] === R) castle |= 2;
    if (parts[2].includes('k') && board[4] === -K && board[7] === -R) castle |= 4;
    if (parts[2].includes('q') && board[4] === -K && board[0] === -R) castle |= 8;
    ep = parts[3] !== '-' ? sqFromName(parts[3]) : -1;
    half = parseInt(parts[4] || '0', 10) || 0;
    fullmove = parseInt(parts[5] || '1', 10) || 1;
    stack.length = 0; posHist.length = 0;
    computeHash();
  }

  function fen() {
    let out = '';
    for (let r = 0; r < 8; r++) {
      let empty = 0;
      for (let f = 0; f < 8; f++) {
        const p = board[r * 8 + f];
        if (!p) { empty++; continue; }
        if (empty) { out += empty; empty = 0; }
        const c = PCH[Math.abs(p)];
        out += p > 0 ? c.toUpperCase() : c;
      }
      if (empty) out += empty;
      if (r < 7) out += '/';
    }
    let c = '';
    if (castle & 1) c += 'K'; if (castle & 2) c += 'Q'; if (castle & 4) c += 'k'; if (castle & 8) c += 'q';
    return out + ' ' + (side === 1 ? 'w' : 'b') + ' ' + (c || '-') + ' ' + (ep >= 0 ? sqName(ep) : '-') + ' ' + half + ' ' + fullmove;
  }

  function attacked(sq, by) {
    const s = mailbox64[sq];
    let t;
    if (by === 1) {
      t = mailbox[s + 9]; if (t !== -1 && board[t] === P) return true;
      t = mailbox[s + 11]; if (t !== -1 && board[t] === P) return true;
    } else {
      t = mailbox[s - 9]; if (t !== -1 && board[t] === -P) return true;
      t = mailbox[s - 11]; if (t !== -1 && board[t] === -P) return true;
    }
    const kn = N * by, kg = K * by, bb = B * by, rr = R * by, qq = Q * by;
    for (let i = 0; i < 8; i++) {
      t = mailbox[s + KN[i]]; if (t !== -1 && board[t] === kn) return true;
      t = mailbox[s + ALL[i]]; if (t !== -1 && board[t] === kg) return true;
    }
    for (let i = 0; i < 4; i++) {
      let x = s;
      for (;;) {
        x += DIAG[i]; t = mailbox[x]; if (t === -1) break;
        const p = board[t]; if (p) { if (p === bb || p === qq) return true; break; }
      }
      x = s;
      for (;;) {
        x += ORTH[i]; t = mailbox[x]; if (t === -1) break;
        const p = board[t]; if (p) { if (p === rr || p === qq) return true; break; }
      }
    }
    return false;
  }

  function inCheck() { return attacked(kingSq[side === 1 ? 0 : 1], -side); }

  const enc = (from, to, promo, fl) => from | (to << 6) | (promo << 12) | (fl << 16);

  function gen(capsOnly) {
    const list = [];
    const pdir = side === 1 ? -10 : 10;
    const startRow = side === 1 ? 6 : 1;
    const promoRow = side === 1 ? 0 : 7;
    function addPawn(from, to, fl) {
      if ((to >> 3) === promoRow) {
        list.push(enc(from, to, Q, fl));
        if (!capsOnly) { list.push(enc(from, to, R, fl)); list.push(enc(from, to, B, fl)); list.push(enc(from, to, N, fl)); }
      } else list.push(enc(from, to, 0, fl));
    }
    for (let sq = 0; sq < 64; sq++) {
      const p = board[sq];
      if (p * side <= 0) continue;
      const t = p > 0 ? p : -p;
      const s = mailbox64[sq];
      if (t === P) {
        for (const d of [pdir - 1, pdir + 1]) {
          const to = mailbox[s + d];
          if (to === -1) continue;
          if (board[to] * side < 0) addPawn(sq, to, F_CAP);
          else if (to === ep) list.push(enc(sq, to, 0, F_CAP | F_EP));
        }
        const one = mailbox[s + pdir];
        if (one !== -1 && board[one] === 0) {
          if (!capsOnly || (one >> 3) === promoRow) addPawn(sq, one, 0);
          if (!capsOnly && (sq >> 3) === startRow) {
            const two = mailbox[s + 2 * pdir];
            if (board[two] === 0) list.push(enc(sq, two, 0, F_DOUBLE));
          }
        }
        continue;
      }
      const offs = OFFS[t], slide = SLIDE[t];
      for (let i = 0; i < offs.length; i++) {
        let x = s;
        for (;;) {
          x += offs[i];
          const to = mailbox[x];
          if (to === -1) break;
          const q = board[to];
          if (q === 0) { if (!capsOnly) list.push(enc(sq, to, 0, 0)); }
          else { if (q * side < 0) list.push(enc(sq, to, 0, F_CAP)); break; }
          if (!slide) break;
        }
      }
      if (t === K && !capsOnly) {
        if (side === 1 && sq === 60) {
          if ((castle & 1) && !board[61] && !board[62] && !attacked(60, -1) && !attacked(61, -1) && !attacked(62, -1)) list.push(enc(60, 62, 0, F_CASTLE));
          if ((castle & 2) && !board[59] && !board[58] && !board[57] && !attacked(60, -1) && !attacked(59, -1) && !attacked(58, -1)) list.push(enc(60, 58, 0, F_CASTLE));
        } else if (side === -1 && sq === 4) {
          if ((castle & 4) && !board[5] && !board[6] && !attacked(4, 1) && !attacked(5, 1) && !attacked(6, 1)) list.push(enc(4, 6, 0, F_CASTLE));
          if ((castle & 8) && !board[3] && !board[2] && !board[1] && !attacked(4, 1) && !attacked(3, 1) && !attacked(2, 1)) list.push(enc(4, 2, 0, F_CASTLE));
        }
      }
    }
    return list;
  }

  function makeMove(m) {
    const from = m & 63, to = (m >> 6) & 63, promo = (m >> 12) & 15, fl = m >>> 16;
    const pc = board[from];
    let cap = board[to];
    posHist.push(h1);
    const sh1 = h1, sh2 = h2;
    if (fl & F_EP) {
      const cs = to + (side === 1 ? 8 : -8);
      cap = board[cs]; board[cs] = 0; xorP(cap, cs);
    } else if (cap) xorP(cap, to);
    stack.push([m, cap, castle, ep, half, sh1, sh2, fullmove]);
    xorP(pc, from);
    const np = promo ? promo * side : pc;
    board[to] = np; board[from] = 0; xorP(np, to);
    if (fl & F_CASTLE) {
      let rf, rt;
      if (to === 62) { rf = 63; rt = 61; } else if (to === 58) { rf = 56; rt = 59; }
      else if (to === 6) { rf = 7; rt = 5; } else { rf = 0; rt = 3; }
      const r = board[rf]; board[rt] = r; board[rf] = 0; xorP(r, rf); xorP(r, rt);
    }
    if (pc === K || pc === -K) kingSq[side === 1 ? 0 : 1] = to;
    h1 ^= zc1[castle]; h2 ^= zc2[castle];
    castle &= cmask[from] & cmask[to];
    h1 ^= zc1[castle]; h2 ^= zc2[castle];
    if (ep >= 0) { h1 ^= ze1[ep & 7]; h2 ^= ze2[ep & 7]; }
    ep = (fl & F_DOUBLE) ? (from + to) >> 1 : -1;
    if (ep >= 0) { h1 ^= ze1[ep & 7]; h2 ^= ze2[ep & 7]; }
    half = (pc === P || pc === -P || cap) ? 0 : half + 1;
    if (side === -1) fullmove++;
    side = -side; h1 ^= zs1; h2 ^= zs2;
    if (attacked(kingSq[side === 1 ? 1 : 0], side)) { unmakeMove(); return false; }
    return true;
  }

  function unmakeMove() {
    const rec = stack.pop();
    const m = rec[0], cap = rec[1];
    castle = rec[2]; ep = rec[3]; half = rec[4]; h1 = rec[5]; h2 = rec[6]; fullmove = rec[7];
    posHist.pop();
    side = -side;
    const from = m & 63, to = (m >> 6) & 63, promo = (m >> 12) & 15, fl = m >>> 16;
    const pc = promo ? P * side : board[to];
    board[from] = pc;
    if (fl & F_EP) { board[to] = 0; board[to + (side === 1 ? 8 : -8)] = cap; }
    else board[to] = cap;
    if (fl & F_CASTLE) {
      let rf, rt;
      if (to === 62) { rf = 63; rt = 61; } else if (to === 58) { rf = 56; rt = 59; }
      else if (to === 6) { rf = 7; rt = 5; } else { rf = 0; rt = 3; }
      board[rf] = board[rt]; board[rt] = 0;
    }
    if (pc === K || pc === -K) kingSq[side === 1 ? 0 : 1] = from;
  }

  function makeNull() {
    posHist.push(h1);
    stack.push([0, 0, castle, ep, half, h1, h2, fullmove]);
    if (ep >= 0) { h1 ^= ze1[ep & 7]; h2 ^= ze2[ep & 7]; }
    ep = -1; side = -side; h1 ^= zs1; h2 ^= zs2; half++;
  }
  function unmakeNull() {
    const rec = stack.pop(); posHist.pop();
    castle = rec[2]; ep = rec[3]; half = rec[4]; h1 = rec[5]; h2 = rec[6]; fullmove = rec[7];
    side = -side;
  }

  function legalMoves() {
    const out = [];
    for (const m of gen(false)) if (makeMove(m)) { unmakeMove(); out.push(m); }
    return out;
  }

  function uci(m) {
    const promo = (m >> 12) & 15;
    return sqName(m & 63) + sqName((m >> 6) & 63) + (promo ? PCH[promo] : '');
  }

  function san(m, legal) {
    legal = legal || legalMoves();
    const from = m & 63, to = (m >> 6) & 63, promo = (m >> 12) & 15, fl = m >>> 16;
    const t = Math.abs(board[from]);
    let s;
    if (fl & F_CASTLE) s = (to & 7) === 6 ? 'O-O' : 'O-O-O';
    else if (t === P) {
      s = (fl & F_CAP) ? 'abcdefgh'[from & 7] + 'x' + sqName(to) : sqName(to);
      if (promo) s += '=' + PCH[promo].toUpperCase();
    } else {
      s = PCH[t].toUpperCase();
      const others = legal.filter(o => o !== m && ((o >> 6) & 63) === to && Math.abs(board[o & 63]) === t);
      if (others.length) {
        const sameFile = others.some(o => ((o & 63) & 7) === (from & 7));
        const sameRank = others.some(o => ((o & 63) >> 3) === (from >> 3));
        if (!sameFile) s += 'abcdefgh'[from & 7];
        else if (!sameRank) s += (8 - (from >> 3));
        else s += sqName(from);
      }
      if (fl & F_CAP) s += 'x';
      s += sqName(to);
    }
    if (makeMove(m)) {
      if (inCheck()) s += legalMoves().length ? '+' : '#';
      unmakeMove();
    }
    return s;
  }

  function moveFromUci(str) {
    for (const m of legalMoves()) if (uci(m) === str) return m;
    return 0;
  }

  function repetitionCount() {
    let c = 0;
    for (let i = posHist.length - 2, n = 0; i >= 0 && n < half; i -= 2, n += 2) if (posHist[i] === h1) c++;
    return c;
  }

  function insufficientMaterial() {
    let minors = 0, bishopsColor = [];
    for (let s = 0; s < 64; s++) {
      const t = Math.abs(board[s]);
      if (!t || t === K) continue;
      if (t === P || t === R || t === Q) return false;
      minors++;
      if (t === B) bishopsColor.push(((s >> 3) + (s & 7)) & 1);
    }
    if (minors <= 1) return true;
    if (minors === bishopsColor.length && bishopsColor.every(c => c === bishopsColor[0])) return true;
    return false;
  }

  function status() {
    const legal = legalMoves();
    if (!legal.length) return inCheck() ? 'checkmate' : 'stalemate';
    if (half >= 100) return 'fifty';
    if (repetitionCount() >= 2) return 'repetition';
    if (insufficientMaterial()) return 'material';
    return 'ongoing';
  }

  // ---------------- Evaluation ----------------
  const VAL = [0, 100, 320, 330, 500, 900, 0];
  const PST = [null,
    [0, 0, 0, 0, 0, 0, 0, 0, 50, 50, 50, 50, 50, 50, 50, 50, 10, 10, 20, 30, 30, 20, 10, 10, 5, 5, 10, 25, 25, 10, 5, 5, 0, 0, 0, 20, 20, 0, 0, 0, 5, -5, -10, 0, 0, -10, -5, 5, 5, 10, 10, -20, -20, 10, 10, 5, 0, 0, 0, 0, 0, 0, 0, 0],
    [-50, -40, -30, -30, -30, -30, -40, -50, -40, -20, 0, 0, 0, 0, -20, -40, -30, 0, 10, 15, 15, 10, 0, -30, -30, 5, 15, 20, 20, 15, 5, -30, -30, 0, 15, 20, 20, 15, 0, -30, -30, 5, 10, 15, 15, 10, 5, -30, -40, -20, 0, 5, 5, 0, -20, -40, -50, -40, -30, -30, -30, -30, -40, -50],
    [-20, -10, -10, -10, -10, -10, -10, -20, -10, 0, 0, 0, 0, 0, 0, -10, -10, 0, 5, 10, 10, 5, 0, -10, -10, 5, 5, 10, 10, 5, 5, -10, -10, 0, 10, 10, 10, 10, 0, -10, -10, 10, 10, 10, 10, 10, 10, -10, -10, 5, 0, 0, 0, 0, 5, -10, -20, -10, -10, -10, -10, -10, -10, -20],
    [0, 0, 0, 0, 0, 0, 0, 0, 5, 10, 10, 10, 10, 10, 10, 5, -5, 0, 0, 0, 0, 0, 0, -5, -5, 0, 0, 0, 0, 0, 0, -5, -5, 0, 0, 0, 0, 0, 0, -5, -5, 0, 0, 0, 0, 0, 0, -5, -5, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 5, 5, 0, 0, 0],
    [-20, -10, -10, -5, -5, -10, -10, -20, -10, 0, 0, 0, 0, 0, 0, -10, -10, 0, 5, 5, 5, 5, 0, -10, -5, 0, 5, 5, 5, 5, 0, -5, 0, 0, 5, 5, 5, 5, 0, -5, -10, 5, 5, 5, 5, 5, 0, -10, -10, 0, 5, 0, 0, 0, 0, -10, -20, -10, -10, -5, -5, -10, -10, -20],
    [-30, -40, -40, -50, -50, -40, -40, -30, -30, -40, -40, -50, -50, -40, -40, -30, -30, -40, -40, -50, -50, -40, -40, -30, -30, -40, -40, -50, -50, -40, -40, -30, -20, -30, -30, -40, -40, -30, -30, -20, -10, -20, -20, -20, -20, -20, -20, -10, 20, 20, 0, 0, 0, 0, 20, 20, 20, 30, 10, 0, 0, 10, 30, 20]
  ];
  const KING_END = [-50, -40, -30, -20, -20, -30, -40, -50, -30, -20, -10, 0, 0, -10, -20, -30, -30, -10, 20, 30, 30, 20, -10, -30, -30, -10, 30, 40, 40, 30, -10, -30, -30, -10, 30, 40, 40, 30, -10, -30, -30, -10, 20, 30, 30, 20, -10, -30, -30, -30, 0, 0, 0, 0, -30, -30, -50, -30, -30, -30, -30, -30, -30, -50];
  const PASSED = [0, 10, 15, 25, 40, 65, 100, 0]; // by ranks advanced from start
  const PHASE = [0, 0, 1, 1, 2, 4, 0];

  const wCnt = new Int8Array(8), bCnt = new Int8Array(8), bMin = new Int8Array(8), wMax = new Int8Array(8);

  function evaluate() {
    wCnt.fill(0); bCnt.fill(0); bMin.fill(8); wMax.fill(-1);
    let phase = 0, wB = 0, bB = 0;
    for (let s = 0; s < 64; s++) {
      const p = board[s];
      if (p === P) { const f = s & 7; wCnt[f]++; if ((s >> 3) > wMax[f]) wMax[f] = s >> 3; }
      else if (p === -P) { const f = s & 7; bCnt[f]++; if ((s >> 3) < bMin[f]) bMin[f] = s >> 3; }
      else if (p) { phase += PHASE[p > 0 ? p : -p]; if (p === B) wB++; else if (p === -B) bB++; }
    }
    if (phase > 24) phase = 24;
    let mg = 0, eg = 0;
    for (let s = 0; s < 64; s++) {
      const p = board[s];
      if (!p) continue;
      const t = p > 0 ? p : -p;
      const ix = p > 0 ? s : s ^ 56;
      const r = s >> 3, f = s & 7;
      let v = VAL[t];
      let vm = 0, ve = 0;
      if (t === K) { vm = PST[K][ix]; ve = KING_END[ix]; }
      else {
        v += PST[t][ix];
        if (t === P) {
          if (p > 0) {
            let passed = true;
            for (let ff = f - 1; ff <= f + 1; ff++) if (ff >= 0 && ff < 8 && bCnt[ff] && bMin[ff] < r) { passed = false; break; }
            if (passed) { vm += PASSED[6 - r]; ve += PASSED[6 - r] * 2; }
            if ((f === 0 || !wCnt[f - 1]) && (f === 7 || !wCnt[f + 1])) v -= 12;
          } else {
            let passed = true;
            for (let ff = f - 1; ff <= f + 1; ff++) if (ff >= 0 && ff < 8 && wCnt[ff] && wMax[ff] > r) { passed = false; break; }
            if (passed) { vm += PASSED[r - 1]; ve += PASSED[r - 1] * 2; }
            if ((f === 0 || !bCnt[f - 1]) && (f === 7 || !bCnt[f + 1])) v -= 12;
          }
        } else if (t === R) {
          const own = p > 0 ? wCnt[f] : bCnt[f], opp = p > 0 ? bCnt[f] : wCnt[f];
          if (!own) v += opp ? 10 : 22;
        }
      }
      if (p > 0) { mg += v + vm; eg += v + ve; } else { mg -= v + vm; eg -= v + ve; }
    }
    for (let f = 0; f < 8; f++) {
      if (wCnt[f] > 1) { mg -= 15 * (wCnt[f] - 1); eg -= 20 * (wCnt[f] - 1); }
      if (bCnt[f] > 1) { mg += 15 * (bCnt[f] - 1); eg += 20 * (bCnt[f] - 1); }
    }
    if (wB >= 2) { mg += 30; eg += 45; }
    if (bB >= 2) { mg -= 30; eg -= 45; }
    // In endgames push the losing king to the edge and bring the winning king closer
    let score = ((mg * phase) + (eg * (24 - phase))) / 24 | 0;
    if (phase <= 6 && Math.abs(score) > 300) {
      const winK = score > 0 ? kingSq[0] : kingSq[1], loseK = score > 0 ? kingSq[1] : kingSq[0];
      const lr = loseK >> 3, lf = loseK & 7;
      const centerDist = Math.max(3 - lr, lr - 4) + Math.max(3 - lf, lf - 4);
      const kd = Math.abs((winK >> 3) - lr) + Math.abs((winK & 7) - lf);
      const bonus = centerDist * 10 + (14 - kd) * 4;
      score += score > 0 ? bonus : -bonus;
    }
    return score * side + 10;
  }

  function hasNonPawn(c) {
    for (let s = 0; s < 64; s++) { const p = board[s] * c; if (p > 1 && p < 6) return true; }
    return false;
  }

  // ---------------- Search ----------------
  const TT_BITS = 19, TT_SIZE = 1 << TT_BITS, TT_MASK = TT_SIZE - 1;
  let ttK1, ttK2, ttMove, ttScore, ttDepth, ttFlag;
  function ttInit() {
    ttK1 = new Int32Array(TT_SIZE); ttK2 = new Int32Array(TT_SIZE); ttMove = new Int32Array(TT_SIZE);
    ttScore = new Int16Array(TT_SIZE); ttDepth = new Int8Array(TT_SIZE); ttFlag = new Int8Array(TT_SIZE);
  }
  const EXACT = 1, LOWER = 2, UPPER = 3;
  function ttStore(depth, score, flag, move, ply) {
    const i = h1 & TT_MASK;
    if (ttFlag[i] && ttK1[i] === h1 && ttK2[i] === h2 && ttDepth[i] > depth && flag !== EXACT) return;
    if (score > MATE - 500) score += ply; else if (score < -MATE + 500) score -= ply;
    ttK1[i] = h1; ttK2[i] = h2; ttMove[i] = move; ttScore[i] = score; ttDepth[i] = depth; ttFlag[i] = flag;
  }

  let nodes = 0, stopped = false, deadline = 0;
  const killers = [];
  let historyT = new Int32Array(64 * 64);

  function scoreMoves(moves, ttm, ply) {
    const sc = new Array(moves.length);
    const k = killers[ply] || [0, 0];
    for (let i = 0; i < moves.length; i++) {
      const m = moves[i];
      if (m === ttm) { sc[i] = 2000000; continue; }
      const fl = m >>> 16, promo = (m >> 12) & 15;
      if (fl & F_CAP) {
        const victim = (fl & F_EP) ? P : Math.abs(board[(m >> 6) & 63]);
        sc[i] = 1000000 + VAL[victim] * 10 - Math.abs(board[m & 63]);
      } else if (promo) sc[i] = 950000 + promo;
      else if (m === k[0]) sc[i] = 900000;
      else if (m === k[1]) sc[i] = 890000;
      else sc[i] = historyT[(m & 4095)];
    }
    return sc;
  }
  function pick(moves, sc, i) {
    let best = i;
    for (let j = i + 1; j < moves.length; j++) if (sc[j] > sc[best]) best = j;
    if (best !== i) {
      let t = moves[i]; moves[i] = moves[best]; moves[best] = t;
      t = sc[i]; sc[i] = sc[best]; sc[best] = t;
    }
    return moves[i];
  }

  function checkTime() { if (Date.now() > deadline) stopped = true; }

  function qsearch(alpha, beta, ply) {
    nodes++;
    if ((nodes & 2047) === 0) checkTime();
    if (stopped) return 0;
    const stand = evaluate();
    if (ply > 60) return stand;
    if (stand >= beta) return stand;
    if (stand > alpha) alpha = stand;
    const moves = gen(true);
    const sc = scoreMoves(moves, 0, ply);
    let best = stand;
    for (let i = 0; i < moves.length; i++) {
      const m = pick(moves, sc, i);
      // delta pruning
      const fl = m >>> 16;
      if (fl & F_CAP && !((m >> 12) & 15)) {
        const victim = (fl & F_EP) ? P : Math.abs(board[(m >> 6) & 63]);
        if (stand + VAL[victim] + 200 < alpha) continue;
      }
      if (!makeMove(m)) continue;
      const score = -qsearch(-beta, -alpha, ply + 1);
      unmakeMove();
      if (stopped) return 0;
      if (score > best) {
        best = score;
        if (score > alpha) { alpha = score; if (score >= beta) return score; }
      }
    }
    return best;
  }

  function search(depth, alpha, beta, ply, allowNull) {
    nodes++;
    if ((nodes & 2047) === 0) checkTime();
    if (stopped) return 0;
    if (ply > 0 && (half >= 100 || repetitionCount() >= 1)) return 0;
    if (ply >= 100) return evaluate();
    const chk = inCheck();
    if (chk) depth++;
    if (depth <= 0) return qsearch(alpha, beta, ply);
    // mate distance pruning
    alpha = Math.max(alpha, -MATE + ply); beta = Math.min(beta, MATE - ply);
    if (alpha >= beta) return alpha;

    const pv = beta - alpha > 1;
    const i = h1 & TT_MASK;
    let ttm = 0;
    if (ttFlag[i] && ttK1[i] === h1 && ttK2[i] === h2) {
      ttm = ttMove[i];
      if (!pv && ttDepth[i] >= depth) {
        let s = ttScore[i];
        if (s > MATE - 500) s -= ply; else if (s < -MATE + 500) s += ply;
        const f = ttFlag[i];
        if (f === EXACT || (f === LOWER && s >= beta) || (f === UPPER && s <= alpha)) return s;
      }
    }

    if (!pv && !chk && allowNull && depth >= 3 && hasNonPawn(side) && evaluate() >= beta) {
      makeNull();
      const s = -search(depth - 3, -beta, -beta + 1, ply + 1, false);
      unmakeNull();
      if (stopped) return 0;
      if (s >= beta && s < MATE - 500) return beta;
    }

    const moves = gen(false);
    const sc = scoreMoves(moves, ttm, ply);
    let legal = 0, best = -INF, bestMove = 0;
    const origAlpha = alpha;
    for (let n = 0; n < moves.length; n++) {
      const m = pick(moves, sc, n);
      if (!makeMove(m)) continue;
      legal++;
      let score;
      const quiet = !((m >>> 16) & F_CAP) && !((m >> 12) & 15);
      if (legal === 1) score = -search(depth - 1, -beta, -alpha, ply + 1, true);
      else {
        let r = 0;
        if (depth >= 3 && legal > 3 && quiet && !chk && !inCheck()) r = legal > 8 && depth >= 5 ? 2 : 1;
        score = -search(depth - 1 - r, -alpha - 1, -alpha, ply + 1, true);
        if (score > alpha && r) score = -search(depth - 1, -alpha - 1, -alpha, ply + 1, true);
        if (score > alpha && score < beta) score = -search(depth - 1, -beta, -alpha, ply + 1, true);
      }
      unmakeMove();
      if (stopped) return 0;
      if (score > best) {
        best = score; bestMove = m;
        if (score > alpha) {
          alpha = score;
          if (score >= beta) {
            if (quiet) {
              const k = killers[ply] || (killers[ply] = [0, 0]);
              if (k[0] !== m) { k[1] = k[0]; k[0] = m; }
              historyT[m & 4095] += depth * depth;
            }
            ttStore(depth, score, LOWER, m, ply);
            return score;
          }
        }
      }
    }
    if (!legal) return chk ? -MATE + ply : 0;
    ttStore(depth, best, alpha > origAlpha ? EXACT : UPPER, bestMove, ply);
    return best;
  }

  function pvFrom(maxLen) {
    const line = [];
    let made = 0;
    const seen = new Set();
    while (line.length < maxLen) {
      const i = h1 & TT_MASK;
      if (!(ttFlag[i] && ttK1[i] === h1 && ttK2[i] === h2) || !ttMove[i]) break;
      if (seen.has(h1)) break;
      seen.add(h1);
      const m = ttMove[i];
      const legal = legalMoves();
      if (!legal.includes(m)) break;
      line.push(san(m, legal));
      makeMove(m); made++;
    }
    while (made--) unmakeMove();
    return line;
  }

  // Analyse the current position. Calls onInfo after each completed depth.
  function analyze(opts, onInfo) {
    const timeMs = opts.timeMs || 2000, multiPV = opts.multiPV || 3, maxDepth = opts.maxDepth || 64;
    ttInit();
    historyT = new Int32Array(64 * 64);
    killers.length = 0;
    nodes = 0; stopped = false;
    const t0 = Date.now();
    deadline = t0 + timeMs;
    const legal = legalMoves();
    if (!legal.length) return null;
    let root = legal.map(m => ({ m, score: -INF, exact: false }));
    // initial ordering: captures first
    const sc0 = scoreMoves(legal, 0, 0);
    root.forEach((r, i) => { r.score = sc0[i] - 3000000; });
    root.sort((a, b) => b.score - a.score);
    let lastInfo = null;
    for (let depth = 1; depth <= maxDepth; depth++) {
      const results = [];
      for (const r of root) {
        let alpha = -INF;
        if (results.length >= multiPV) {
          const sorted = results.map(x => x.score).sort((a, b) => b - a);
          alpha = sorted[multiPV - 1];
        }
        makeMove(r.m);
        let score;
        if (alpha === -INF) score = -search(depth - 1, -INF, INF, 1, true);
        else {
          score = -search(depth - 1, -alpha - 1, -alpha, 1, true);
          if (!stopped && score > alpha) score = -search(depth - 1, -INF, -alpha, 1, true);
        }
        unmakeMove();
        if (stopped) break;
        results.push({ m: r.m, score, exact: alpha === -INF || score > alpha });
      }
      if (stopped && results.length < root.length) {
        // incomplete iteration: keep previous result
        if (depth > 1) break;
      }
      // moves not searched this round keep last order at the end
      const searched = new Set(results.map(x => x.m));
      for (const r of root) if (!searched.has(r.m)) results.push({ m: r.m, score: -INF, exact: false });
      results.sort((a, b) => (b.exact - a.exact) || (b.score - a.score));
      results.sort((a, b) => b.score - a.score);
      root = results;
      const lines = root.slice(0, multiPV).filter(x => x.exact).map(x => {
        makeMove(x.m);
        const cont = pvFrom(Math.min(depth, 12));
        unmakeMove();
        return { uci: uci(x.m), san: san(x.m, legal), score: x.score, pv: [san(x.m, legal)].concat(cont) };
      });
      lastInfo = { depth, nodes, timeMs: Date.now() - t0, lines, side };
      if (onInfo) onInfo(lastInfo);
      if (stopped) break;
      if (Math.abs(root[0].score) > MATE - 200 && depth > (MATE - Math.abs(root[0].score)) + 2) break;
      if (legal.length === 1 && depth >= 4) break;
      if (Date.now() - t0 > timeMs * 0.55) break; // next depth would not finish
    }
    return lastInfo;
  }

  function perft(d) {
    if (d === 0) return 1;
    let n = 0;
    for (const m of gen(false)) if (makeMove(m)) { n += perft(d - 1); unmakeMove(); }
    return n;
  }

  function pieceAt(s) { return board[s]; }

  load(START);

  return {
    START, MATE, load, fen, legalMoves, makeMove, unmakeMove, san, uci, moveFromUci,
    status, inCheck, analyze, perft, pieceAt, sqName, sqFromName,
    turn: () => side, hash: () => h1
  };
}

if (typeof module !== 'undefined' && module.exports) module.exports = { createChess };
