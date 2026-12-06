// Rubik's Cube solver core — Kociemba two-phase, written fresh from the design spec.
// Scratch copy for unit testing; the repo main.ts is this file + the I/O driver.
// Plain JS (erasable-syntax TS), Node built-ins only, no clock / no randomness.

const FACES = 'URFDLB';

// BASIC face turns (clockwise quarter turns), transcribed from the kit subject file
// program/generator/subject/cube.mjs (the task's own move definition).
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// Binomial coefficients C[n][k] for n,k <= 12 (0 when k<0 or k>n).
const C = [];
for (let n = 0; n <= 12; n++) {
  C[n] = [];
  for (let k = 0; k <= 12; k++) C[n][k] = 0;
  C[n][0] = 1;
  for (let k = 1; k <= n; k++) C[n][k] = C[n - 1][k - 1] + C[n - 1][k];
}
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040];

function rotateLeft(a, l, r) {
  const t = a[l];
  for (let i = l; i < r; i++) a[i] = a[i + 1];
  a[r] = t;
}
function rotateRight(a, l, r) {
  const t = a[r];
  for (let i = r; i > l; i--) a[i] = a[i - 1];
  a[l] = t;
}

// Permutation index of the cubies in [start..end] within perm (cp length 8 / ep length 12).
// fromEnd=true: FRtoBR variant (scan from the top, combination C(maxAll-j, x+1)).
function permGet(perm, start, end, fromEnd) {
  const n = end - start + 1;
  const maxAll = perm.length - 1;
  const our = new Array(n);
  let a = 0, x = 0;
  if (!fromEnd) {
    for (let j = 0; j <= maxAll; j++) {
      const c = perm[j];
      if (c >= start && c <= end) { a += C[j][x + 1]; our[x] = c; x++; }
    }
  } else {
    for (let j = maxAll; j >= 0; j--) {
      const c = perm[j];
      if (c >= start && c <= end) { a += C[maxAll - j][x + 1]; our[n - 1 - x] = c; x++; }
    }
  }
  let b = 0;
  for (let j = n - 1; j >= 1; j--) {
    let k = 0;
    while (our[j] !== start + j) { rotateLeft(our, 0, j); k++; }
    b = (j + 1) * b + k;
  }
  return a * FACT[n] + b;
}

// Inverse of permGet: fills perm with -1, then places the subset cubies per idx.
// Callers fill the remaining -1 slots if they need a complete permutation.
function permSet(perm, start, end, fromEnd, idx) {
  const n = end - start + 1;
  const maxAll = perm.length - 1;
  const maxB = FACT[n];
  let a = (idx / maxB) | 0, b = idx % maxB;
  const our = new Array(n);
  for (let i = 0; i < n; i++) our[i] = start + i;
  for (let j = 1; j < n; j++) {
    let k = b % (j + 1); b = (b / (j + 1)) | 0;
    while (k-- > 0) rotateRight(our, 0, j);
  }
  for (let i = 0; i < perm.length; i++) perm[i] = -1;
  if (!fromEnd) {
    let x = n - 1;
    for (let j = maxAll; j >= 0 && x >= 0; j--) {
      if (a >= C[j][x + 1]) { perm[j] = our[x]; a -= C[j][x + 1]; x--; }
    }
  } else {
    let x = n - 1;
    for (let j = 0; j <= maxAll && x >= 0; j++) {
      if (a >= C[maxAll - j][x + 1]) { perm[j] = our[n - 1 - x]; a -= C[maxAll - j][x + 1]; x--; }
    }
  }
  return perm;
}

// Fill -1 slots with the cubies outside [start..end], ascending (completes the permutation).
function completePerm(perm, start, end) {
  let v = 0;
  for (let j = 0; j < perm.length; j++) {
    if (perm[j] === -1) {
      while (v >= start && v <= end) v++;
      perm[j] = v++;
    }
  }
  return perm;
}

function twistGet(co) {
  let t = 0;
  for (let i = 0; i < 7; i++) t = 3 * t + co[i];
  return t;
}
function twistSet(co, t) {
  let s = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
}
function flipGet(eo) {
  let f = 0;
  for (let i = 0; i < 11; i++) f = 2 * f + eo[i];
  return f;
}
function flipSet(eo, f) {
  let s = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = f % 2; s += eo[i]; f = f >> 1; }
  eo[11] = s % 2;
}

// --- cubie state -------------------------------------------------------------
function solvedState() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}
function resetSolved(st) {
  for (let i = 0; i < 8; i++) { st.cp[i] = i; st.co[i] = 0; }
  for (let i = 0; i < 12; i++) { st.ep[i] = i; st.eo[i] = 0; }
  return st;
}
// Apply one BASIC face turn f (quarter turn) to the state, in place.
function applyFace(st, f) {
  const b = BASIC[f];
  const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
  for (let to = 0; to < 8; to++) {
    const from = b.cp[to];
    ncp[to] = st.cp[from];
    nco[to] = (st.co[from] + b.co[to]) % 3;
  }
  for (let to = 0; to < 12; to++) {
    const from = b.ep[to];
    nep[to] = st.ep[from];
    neo[to] = (st.eo[from] + b.eo[to]) % 2;
  }
  st.cp = ncp; st.co = nco; st.ep = nep; st.eo = neo;
  return st;
}
// Apply move m (face*3 + power-1) to the state.
function applyMove(st, m) {
  const f = (m / 3) | 0, p = m % 3;
  for (let k = 0; k <= p; k++) applyFace(st, f);
  return st;
}
function isSolvedState(st) {
  for (let i = 0; i < 8; i++) if (st.cp[i] !== i || st.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (st.ep[i] !== i || st.eo[i] !== 0) return false;
  return true;
}

function toFacelets(st) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++)
    out[CORNER_FACELET[i][(n + st.co[i]) % 3]] = CORNER_COLOR[st.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++)
    out[EDGE_FACELET[i][(n + st.eo[i]) % 2]] = EDGE_COLOR[st.ep[i]][n];
  return out.join('');
}

function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const st = solvedState();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    st.cp[i] = j;
    st.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    st.ep[i] = j;
    st.eo[i] = o;
  }
  if (toFacelets(st) !== s) return null;
  return st;
}

function moveName(m) {
  return FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
}
function movesToString(moves) {
  return moves.map(moveName).join(' ');
}
function parseMoveString(text) {
  const out = [];
  for (const tok of text.split(/\s+/)) {
    if (tok === '') continue;
    const m = /^([URFDLB])([2']?)$/.exec(tok);
    if (m === null) return null;
    out.push(FACES.indexOf(m[1]) * 3 + (m[2] === '' ? 0 : m[2] === '2' ? 1 : 2));
  }
  return out;
}

// --- rotation scheme ----------------------------------------------------------
const ROT1_PERM = [18, 19, 20, 21, 22, 23, 24, 25, 26, 15, 12, 9, 16, 13, 10, 17, 14, 11, 27, 28, 29, 30, 31, 32, 33, 34, 35, 53, 52, 51, 50, 49, 48, 47, 46, 45, 38, 41, 44, 37, 40, 43, 36, 39, 42, 8, 7, 6, 5, 4, 3, 2, 1, 0];
const ROT1_RENAME = { F: 'U', D: 'F', B: 'D', U: 'B', R: 'R', L: 'L' };
const ROT2_PERM = [11, 14, 17, 10, 13, 16, 9, 12, 15, 29, 32, 35, 28, 31, 34, 27, 30, 33, 20, 23, 26, 19, 22, 25, 18, 21, 24, 38, 41, 44, 37, 40, 43, 36, 39, 42, 2, 5, 8, 1, 4, 7, 0, 3, 6, 51, 48, 45, 52, 49, 46, 53, 50, 47];
const ROT2_RENAME = { R: 'U', D: 'R', L: 'D', U: 'L', F: 'F', B: 'B' };
// Rotated face -> original face (for renaming solved moves back).
const FACE_MAP1 = [2, 1, 3, 5, 4, 0];
const FACE_MAP2 = [1, 3, 2, 4, 0, 5];

function rotateString(s, perm, rename) {
  const out = new Array(54);
  for (let j = 0; j < 54; j++) out[j] = rename[s[perm[j]]];
  return out.join('');
}
function renameMoves(moves, faceMap) {
  return moves.map((m) => faceMap[(m / 3) | 0] * 3 + (m % 3));
}

// --- tables -------------------------------------------------------------------
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IS_MOVE2 = new Uint8Array(18);
for (const m of MOVES2) IS_MOVE2[m] = 1;

function buildNext(moves) {
  const out = [];
  for (let last = 0; last <= 6; last++) {
    const arr = [];
    for (const m of moves) {
      const f = (m / 3) | 0;
      if (last <= 5) {
        if (f === last) continue;
        if (last >= 3 && f === last - 3) continue;
      }
      arr.push(m);
    }
    out.push(arr);
  }
  return out;
}
const NEXT1 = buildNext([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]);
const NEXT2 = buildNext(MOVES2);

// Move table: for each coordinate value, set a fresh solved cube to that coordinate,
// apply each face turn 1/2/3 times, read the coordinate after each step.
function buildMoveTable(size, setFn, getFn) {
  const tab = new Int32Array(size * 18);
  const st = solvedState();
  for (let i = 0; i < size; i++) {
    setFn(st, i);
    for (let f = 0; f < 6; f++) {
      applyFace(st, f); tab[i * 18 + f * 3 + 0] = getFn(st);
      applyFace(st, f); tab[i * 18 + f * 3 + 1] = getFn(st);
      applyFace(st, f); tab[i * 18 + f * 3 + 2] = getFn(st);
      applyFace(st, f); // 4th application restores the cube
    }
  }
  return tab;
}

function buildSliceMove(frMove) {
  const sm = new Int32Array(495 * 18);
  for (let s = 0; s < 495; s++) {
    for (let m = 0; m < 18; m++) sm[s * 18 + m] = (frMove[(s * 24) * 18 + m] / 24) | 0;
  }
  return sm;
}

function buildPrune1(coordMove, sliceMove) {
  const N = coordMove.length / 18 * 495;
  const dist = new Uint8Array(N);
  dist.fill(255);
  const q = new Int32Array(N);
  let head = 0, tail = 0;
  dist[0] = 0; q[tail++] = 0;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s];
    const c = (s / 495) | 0, sl = s % 495;
    const cb = c * 18, sb = sl * 18;
    for (let m = 0; m < 18; m++) {
      const n = coordMove[cb + m] * 495 + sliceMove[sb + m];
      if (dist[n] === 255) { dist[n] = d + 1; q[tail++] = n; }
    }
  }
  return dist;
}

function buildPrune2(coordMove, frMove) {
  const N = 20160 * 24 * 2;
  const dist = new Uint8Array(N);
  dist.fill(255);
  const q = new Int32Array(N);
  let head = 0, tail = 0;
  dist[0] = 0; q[tail++] = 0;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s];
    const par = s & 1;
    const t = s >> 1;
    const fr = t % 24;
    const c = (t / 24) | 0;
    const cb = c * 18, fb = fr * 18;
    for (let k = 0; k < 10; k++) {
      const m = MOVES2[k];
      const n = (coordMove[cb + m] * 24 + frMove[fb + m]) * 2 + (par ^ (m % 3 === 1 ? 0 : 1));
      if (dist[n] === 255) { dist[n] = d + 1; q[tail++] = n; }
    }
  }
  return dist;
}

function buildMerge() {
  const Aarr = [];
  const Barr = [];
  for (let x = 0; x < 336; x++) {
    const a = new Array(12);
    permSet(a, 0, 2, false, x);
    Aarr.push(a);
  }
  for (let y = 0; y < 336; y++) {
    const b = new Array(12);
    permSet(b, 3, 5, false, y);
    Barr.push(b);
  }
  const merge = new Int32Array(336 * 336);
  const tmp = new Array(12);
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      const A = Aarr[x], B = Barr[y];
      let ok = true;
      for (let i = 0; i < 12; i++) tmp[i] = B[i];
      for (let i = 0; i < 8; i++) {
        if (A[i] !== -1 && B[i] !== -1) { ok = false; break; }
        if (A[i] !== -1) tmp[i] = A[i];
      }
      merge[x * 336 + y] = ok ? permGet(tmp, 0, 5, false) : -1;
    }
  }
  return merge;
}

// Tables (module state, built once by initTables()).
let T_twist, T_flip, T_fr, T_urf, T_urtodf, T_urtoul, T_ubtodf;
let P_sliceTwist, P_sliceFlip, P_sliceUrf, P_sliceUrtodf;
let sliceMove, mergeTab;
function cornerParity(cp) {
  let p = 0;
  for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) if (cp[i] > cp[j]) p ^= 1;
  return p;
}

// Phase-2 coordinates of the cube being solved (startPhase2 replays the phase-1
// path from THESE, not from the solved cube's values — the replay base is the
// scrambled cube's own coordinates).
let initUrf = 0, initFr = 0, initPar = 0, initUul = 0, initUbd = 0;

function initTables() {
  T_twist = buildMoveTable(2187, (st, i) => { resetSolved(st); twistSet(st.co, i); }, (st) => twistGet(st.co));
  T_flip = buildMoveTable(2048, (st, i) => { resetSolved(st); flipSet(st.eo, i); }, (st) => flipGet(st.eo));
  T_fr = buildMoveTable(11880, (st, i) => { resetSolved(st); completePerm(permSet(st.ep, 8, 11, true, i), 8, 11); }, (st) => permGet(st.ep, 8, 11, true));
  T_urf = buildMoveTable(20160, (st, i) => { resetSolved(st); completePerm(permSet(st.cp, 0, 5, false, i), 0, 5); }, (st) => permGet(st.cp, 0, 5, false));
  T_urtodf = buildMoveTable(20160, (st, i) => { resetSolved(st); completePerm(permSet(st.ep, 0, 5, false, i), 0, 5); }, (st) => permGet(st.ep, 0, 5, false));
  T_urtoul = buildMoveTable(1320, (st, i) => { resetSolved(st); completePerm(permSet(st.ep, 0, 2, false, i), 0, 2); }, (st) => permGet(st.ep, 0, 2, false));
  T_ubtodf = buildMoveTable(1320, (st, i) => { resetSolved(st); completePerm(permSet(st.ep, 3, 5, false, i), 3, 5); }, (st) => permGet(st.ep, 3, 5, false));
  sliceMove = buildSliceMove(T_fr);
  mergeTab = buildMerge();
  P_sliceTwist = buildPrune1(T_twist, sliceMove);
  P_sliceFlip = buildPrune1(T_flip, sliceMove);
  P_sliceUrf = buildPrune2(T_urf, T_fr);
  P_sliceUrtodf = buildPrune2(T_urtodf, T_fr);
}

// --- search -------------------------------------------------------------------
const path = new Int32Array(24);
let best = null;
let bestLen = 23;
let spent = 0;
let nodeBudget = 0;
let stopFlag = false;
let firstFlag = false;

function dist1(flip, twist, slice) {
  const a = P_sliceFlip[flip * 495 + slice];
  const b = P_sliceTwist[twist * 495 + slice];
  return a > b ? a : b;
}
function dist2(urtodf, urf, fr, par) {
  const a = P_sliceUrtodf[(urtodf * 24 + fr) * 2 + par];
  const b = P_sliceUrf[(urf * 24 + fr) * 2 + par];
  return a > b ? a : b;
}

function phase2(depth, togo, urtodf, urf, fr, par, last) {
  spent++;
  if (spent > nodeBudget) { stopFlag = true; return false; }
  if (togo === 0) return dist2(urtodf, urf, fr, par) === 0;
  if (dist2(urtodf, urf, fr, par) > togo) return false;
  const next = NEXT2[last];
  for (let i = 0; i < next.length; i++) {
    const m = next[i];
    path[depth] = m;
    if (phase2(depth + 1, togo - 1,
      T_urtodf[urtodf * 18 + m], T_urf[urf * 18 + m], T_fr[fr * 18 + m],
      par ^ (m % 3 === 1 ? 0 : 1), (m / 3) | 0)) return true;
    if (stopFlag) return false;
  }
  return false;
}

function startPhase2(d1) {
  let urf = initUrf, fr = initFr, par = initPar, uul = initUul, ubd = initUbd;
  for (let i = 0; i < d1; i++) {
    const m = path[i];
    urf = T_urf[urf * 18 + m];
    fr = T_fr[fr * 18 + m];
    par ^= (m % 3 === 1 ? 0 : 1);
    uul = T_urtoul[uul * 18 + m];
    ubd = T_ubtodf[ubd * 18 + m];
  }
  if (uul >= 336 || ubd >= 336) return;
  const urtodf = mergeTab[uul * 336 + ubd];
  if (urtodf < 0) return;
  const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
  const d2min = dist2(urtodf, urf, fr, par);
  for (let d2 = d2min; d1 + d2 < bestLen && !stopFlag; d2++) {
    if (phase2(d1, d2, urtodf, urf, fr, par, last)) {
      bestLen = d1 + d2;
      best = Array.from(path.subarray(0, d1 + d2));
      if (firstFlag) stopFlag = true;
      return;
    }
  }
}

function phase1(depth, togo, flip, twist, slice, last) {
  spent++;
  if (spent > nodeBudget) { stopFlag = true; return; }
  if (togo === 0) {
    if (dist1(flip, twist, slice) === 0 && (depth === 0 || !IS_MOVE2[path[depth - 1]])) startPhase2(depth);
    return;
  }
  if (dist1(flip, twist, slice) > togo) return;
  const next = NEXT1[last];
  for (let i = 0; i < next.length; i++) {
    const m = next[i];
    path[depth] = m;
    phase1(depth + 1, togo - 1,
      T_flip[flip * 18 + m], T_twist[twist * 18 + m], sliceMove[slice * 18 + m], (m / 3) | 0);
    if (stopFlag) return;
  }
}

// Solve one facelet string. opts: {first, maxLength, nodes, d1max, seedBest?}.
// Returns {moves, nodes} (moves = array of move indices) or null.
function solve(facelets, opts) {
  const st = fromFacelets(facelets);
  if (!st) return null;
  const flip0 = flipGet(st.eo);
  const twist0 = twistGet(st.co);
  const slice0 = (permGet(st.ep, 8, 11, true) / 24) | 0;
  initUrf = permGet(st.cp, 0, 5, false);
  initFr = permGet(st.ep, 8, 11, true);
  initPar = cornerParity(st.cp);
  initUul = permGet(st.ep, 0, 2, false);
  initUbd = permGet(st.ep, 3, 5, false);
  bestLen = opts.seedBest !== undefined ? opts.seedBest : opts.maxLength + 1;
  best = null;
  spent = 0;
  nodeBudget = opts.nodes;
  stopFlag = false;
  firstFlag = opts.first;
  for (let d1 = 0; d1 < Math.min(bestLen, opts.d1max + 1) && !stopFlag; d1++) {
    phase1(0, d1, flip0, twist0, slice0, 6);
  }
  if (best === null) return null;
  return { moves: best, nodes: spent };
}

// Per-cube scheme: Phase 0 bank (axis 0, first:true, 50M nodes, d1max 22),
// then Phase 1 improvement (3 axes, first:false, d1max 12, B nodes/axis),
// then fallback 2b (axes 1-2, first:true, 50M, d1max 22). Returns move indices
// in the ORIGINAL frame, or null.
function solveCube(facelets, B) {
  let bestMoves = null;
  try {
    const r0 = solve(facelets, { first: true, maxLength: 22, nodes: 50000000, d1max: 22 });
    if (r0) bestMoves = r0.moves;
  } catch (e) { /* fall through to improvement runs */ }
  for (let axis = 0; axis < 3; axis++) {
    let s = facelets, fm = null;
    if (axis === 1) { s = rotateString(facelets, ROT1_PERM, ROT1_RENAME); fm = FACE_MAP1; }
    if (axis === 2) { s = rotateString(facelets, ROT2_PERM, ROT2_RENAME); fm = FACE_MAP2; }
    try {
      const r = solve(s, { first: false, maxLength: 22, nodes: B, d1max: 12 });
      if (r) {
        const renamed = fm ? renameMoves(r.moves, fm) : r.moves;
        if (!bestMoves || renamed.length < bestMoves.length) bestMoves = renamed;
      }
    } catch (e) { /* keep the best found so far */ }
  }
  if (!bestMoves) {
    for (let axis = 1; axis < 3; axis++) {
      const s = axis === 1
        ? rotateString(facelets, ROT1_PERM, ROT1_RENAME)
        : rotateString(facelets, ROT2_PERM, ROT2_RENAME);
      const fm = axis === 1 ? FACE_MAP1 : FACE_MAP2;
      try {
        const r = solve(s, { first: true, maxLength: 22, nodes: 50000000, d1max: 22 });
        if (r) { bestMoves = renameMoves(r.moves, fm); break; }
      } catch (e) { /* keep trying */ }
    }
  }
  return bestMoves;
}

// --- entry point --------------------------------------------------------------
// Node budget per axis for the Phase 1 improvement runs (default B).
const B_PER_AXIS = 5000000;

import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const IDS = ['i001', 'i002', 'i003', 'i004', 'i005', 'i006', 'i007', 'i008', 'i009', 'i010'];

initTables();
for (const id of IDS) {
  let text = '\n';
  try {
    const raw = readFileSync(join(IN_DIR, id, 'cube.txt'), 'utf8').trim();
    const moves = solveCube(raw, B_PER_AXIS);
    if (moves && moves.length > 0) text = movesToString(moves) + '\n';
    mkdirSync(join(OUT_DIR, id), { recursive: true });
    writeFileSync(join(OUT_DIR, id, 'solution.txt'), text);
  } catch (e) {
    try {
      mkdirSync(join(OUT_DIR, id), { recursive: true });
      writeFileSync(join(OUT_DIR, id, 'solution.txt'), text);
    } catch (e2) { /* nothing more can be done for this cube */ }
  }
}
