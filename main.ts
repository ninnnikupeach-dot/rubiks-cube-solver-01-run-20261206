// Original two-phase (Kociemba) Rubik's Cube solver.
// Deterministic: fixed node budgets, no clock, no randomness.

const fs = require('node:fs');
const path = require('node:path');

const N_TWIST = 2187;
const N_FLIP = 2048;
const N_SLICE = 495;
const N_CPERM = 40320;
const N_EPERM = 40320;
const N_SPERM = 24;
const SOLVED_SLICE = 494;
const N_MOVES = 18;
const MAX_P1 = 16;
const MAX_P2 = 18;
const MAX_TOTAL = 21;
const NODE_BUDGET = 8_000_000;
const LEX13_BUDGET = 14_000_000;
const DEEP_EXTRA = 6_000_000;
const DEEP_CAP = 20_000_000;
const BRANCH_CAP = 450_000;
const TOP_MOVES = 8;
const GRACE = 2_000_000;

const MOVE_NAME = [
  'U', "U2", "U'",
  'R', "R2", "R'",
  'F', "F2", "F'",
  'D', "D2", "D'",
  'L', "L2", "L'",
  'B', "B2", "B'",
];

const P2_MOVES = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const ALL_MOVES = [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
];

const FACE_CHARS = 'URFDLB';

// Corner facelets (URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB), U/D sticker first.
const CORNER_FACELET = [
  [8, 9, 20],
  [6, 18, 38],
  [0, 36, 47],
  [2, 45, 11],
  [29, 26, 15],
  [27, 44, 24],
  [33, 53, 42],
  [35, 17, 51],
];
const CORNER_COLOR = [
  [0, 1, 2],
  [0, 2, 4],
  [0, 4, 5],
  [0, 5, 1],
  [3, 2, 1],
  [3, 4, 2],
  [3, 5, 4],
  [3, 1, 5],
];

// Edge facelets (UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR).
const EDGE_FACELET = [
  [5, 10],
  [7, 19],
  [3, 37],
  [1, 46],
  [32, 16],
  [28, 25],
  [30, 43],
  [34, 52],
  [23, 12],
  [21, 41],
  [50, 39],
  [48, 14],
];
const EDGE_COLOR = [
  [0, 1],
  [0, 2],
  [0, 4],
  [0, 5],
  [3, 1],
  [3, 2],
  [3, 4],
  [3, 5],
  [2, 1],
  [2, 4],
  [5, 4],
  [5, 1],
];

type Cubie = {
  cp: number[];
  co: number[];
  ep: number[];
  eo: number[];
};

const CNK: number[][] = [];
const FACT: number[] = [1];
const INV = new Uint8Array(18);

const mvCP = new Uint8Array(18 * 8);
const mvCO = new Uint8Array(18 * 8);
const mvEP = new Uint8Array(18 * 12);
const mvEO = new Uint8Array(18 * 12);

const tcp = new Uint8Array(8);
const tco = new Uint8Array(8);
const tep = new Uint8Array(12);
const teo = new Uint8Array(12);

const twistMove = new Uint16Array(N_TWIST * N_MOVES);
const flipMove = new Uint16Array(N_FLIP * N_MOVES);
const sliceMove = new Uint16Array(N_SLICE * N_MOVES);
const cpermMove = new Uint16Array(N_CPERM * N_MOVES);
const epermMove = new Uint16Array(N_EPERM * N_MOVES);
const spermMove = new Uint16Array(N_SPERM * N_MOVES);

let twistSlicePrun: Uint8Array;
let flipSlicePrun: Uint8Array;
let cpermSpermPrun: Uint8Array;
let epermSpermPrun: Uint8Array;
const cpermDist = new Uint8Array(N_CPERM);

function newCubie(): Cubie {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

function copyCubie(c: Cubie): Cubie {
  return {
    cp: c.cp.slice(),
    co: c.co.slice(),
    ep: c.ep.slice(),
    eo: c.eo.slice(),
  };
}

function isSolvedCubie(c: Cubie): boolean {
  for (let i = 0; i < 8; i++) {
    if (c.cp[i] !== i || c.co[i] !== 0) return false;
  }
  for (let i = 0; i < 12; i++) {
    if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  }
  return true;
}

function initCombFact(): void {
  for (let n = 0; n < 13; n++) {
    CNK[n] = [1, 0, 0, 0, 0];
    for (let k = 1; k <= 4; k++) {
      if (k > n) CNK[n][k] = 0;
      else if (k === n) CNK[n][k] = 1;
      else CNK[n][k] = CNK[n - 1][k] + CNK[n - 1][k - 1];
    }
  }
  for (let i = 1; i <= 8; i++) FACT[i] = FACT[i - 1] * i;
  for (let f = 0; f < 6; f++) {
    INV[f * 3] = f * 3 + 2;
    INV[f * 3 + 1] = f * 3 + 1;
    INV[f * 3 + 2] = f * 3;
  }
}

function storeMove(
  m: number,
  cp: number[],
  co: number[],
  ep: number[],
  eo: number[],
): void {
  for (let i = 0; i < 8; i++) {
    mvCP[m * 8 + i] = cp[i];
    mvCO[m * 8 + i] = co[i];
  }
  for (let i = 0; i < 12; i++) {
    mvEP[m * 12 + i] = ep[i];
    mvEO[m * 12 + i] = eo[i];
  }
}

function composeMove(out: number, a: number, b: number): void {
  const cp: number[] = [];
  const co: number[] = [];
  const ep: number[] = [];
  const eo: number[] = [];
  for (let i = 0; i < 8; i++) {
    const j = mvCP[b * 8 + i];
    cp[i] = mvCP[a * 8 + j];
    co[i] = (mvCO[a * 8 + j] + mvCO[b * 8 + i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    const j = mvEP[b * 12 + i];
    ep[i] = mvEP[a * 12 + j];
    eo[i] = (mvEO[a * 12 + j] + mvEO[b * 12 + i]) & 1;
  }
  storeMove(out, cp, co, ep, eo);
}

function initMoves(): void {
  // Basic face turns as cubie replacements on a solved cube.
  storeMove(
    0,
    [3, 0, 1, 2, 4, 5, 6, 7],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  );
  storeMove(
    3,
    [4, 1, 2, 0, 7, 5, 6, 3],
    [2, 0, 0, 1, 1, 0, 0, 2],
    [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  );
  storeMove(
    6,
    [1, 5, 2, 3, 0, 4, 6, 7],
    [1, 2, 0, 0, 2, 1, 0, 0],
    [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
    [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  );
  storeMove(
    9,
    [0, 1, 2, 3, 5, 6, 7, 4],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  );
  storeMove(
    12,
    [0, 2, 6, 3, 4, 1, 5, 7],
    [0, 1, 2, 0, 0, 2, 1, 0],
    [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  );
  storeMove(
    15,
    [0, 1, 3, 7, 4, 5, 2, 6],
    [0, 0, 1, 2, 0, 0, 2, 1],
    [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
    [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
  );
  for (let f = 0; f < 6; f++) {
    const cw = f * 3;
    composeMove(cw + 1, cw, cw);
    composeMove(cw + 2, cw + 1, cw);
  }
}

function applyCubie(c: Cubie, m: number): void {
  for (let i = 0; i < 8; i++) {
    const j = mvCP[m * 8 + i];
    tcp[i] = c.cp[j];
    tco[i] = (c.co[j] + mvCO[m * 8 + i]) % 3;
  }
  for (let i = 0; i < 8; i++) {
    c.cp[i] = tcp[i];
    c.co[i] = tco[i];
  }
  for (let i = 0; i < 12; i++) {
    const j = mvEP[m * 12 + i];
    tep[i] = c.ep[j];
    teo[i] = (c.eo[j] + mvEO[m * 12 + i]) & 1;
  }
  for (let i = 0; i < 12; i++) {
    c.ep[i] = tep[i];
    c.eo[i] = teo[i];
  }
}

function getTwist(c: Cubie): number {
  let t = 0;
  for (let i = 0; i < 7; i++) t = 3 * t + c.co[i];
  return t;
}

function setTwist(c: Cubie, idx: number): void {
  let sum = 0;
  let rest = idx;
  for (let i = 6; i >= 0; i--) {
    const v = rest % 3;
    c.co[i] = v;
    sum += v;
    rest = (rest / 3) | 0;
  }
  c.co[7] = (3 - (sum % 3)) % 3;
}

function getFlip(c: Cubie): number {
  let f = 0;
  for (let i = 0; i < 11; i++) f = 2 * f + c.eo[i];
  return f;
}

function setFlip(c: Cubie, idx: number): void {
  let sum = 0;
  let rest = idx;
  for (let i = 10; i >= 0; i--) {
    const v = rest & 1;
    c.eo[i] = v;
    sum += v;
    rest >>= 1;
  }
  c.eo[11] = sum & 1;
}

function getSlice(c: Cubie): number {
  let a = 0;
  let x = 0;
  for (let j = 0; j < 12; j++) {
    if (c.ep[j] >= 8) {
      a += CNK[j][x + 1];
      x++;
    }
  }
  return a;
}

function setSlice(c: Cubie, idx: number): void {
  let x = 4;
  let sliceEdge = 11;
  let other = 7;
  let rest = idx;
  for (let j = 11; j >= 0; j--) {
    const bin = x > 0 ? CNK[j][x] : 0;
    if (x > 0 && bin <= rest) {
      c.ep[j] = sliceEdge--;
      rest -= bin;
      x--;
    } else {
      c.ep[j] = other--;
    }
  }
}

function rankPerm(p: number[], n: number): number {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let cnt = 0;
    for (let j = i + 1; j < n; j++) {
      if (p[j] < p[i]) cnt++;
    }
    idx += cnt * FACT[n - 1 - i];
  }
  return idx;
}

function unrankPerm(idx: number, n: number, out: number[]): void {
  const unused: number[] = [];
  for (let i = 0; i < n; i++) unused.push(i);
  let rest = idx;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (rest / f) | 0;
    rest -= q * f;
    out[i] = unused[q];
    unused.splice(q, 1);
  }
}

function getCPerm(c: Cubie): number {
  return rankPerm(c.cp, 8);
}

function setCPerm(c: Cubie, idx: number): void {
  unrankPerm(idx, 8, c.cp);
}

function getUDPerm(c: Cubie): number {
  return rankPerm(c.ep, 8);
}

function setUDPerm(c: Cubie, idx: number): void {
  unrankPerm(idx, 8, c.ep);
  for (let i = 0; i < 4; i++) c.ep[8 + i] = 8 + i;
}

function getSPerm(c: Cubie): number {
  const p = [
    c.ep[8] - 8,
    c.ep[9] - 8,
    c.ep[10] - 8,
    c.ep[11] - 8,
  ];
  return rankPerm(p, 4);
}

function setSPerm(c: Cubie, idx: number): void {
  const p: number[] = [0, 0, 0, 0];
  unrankPerm(idx, 4, p);
  for (let i = 0; i < 8; i++) c.ep[i] = i;
  for (let i = 0; i < 4; i++) c.ep[8 + i] = 8 + p[i];
}

function faceletsToCubie(s: string): Cubie {
  const f = s.replace(/\s/g, '');
  const cmap: { [k: string]: number } = {};
  cmap[f[4]] = 0;
  cmap[f[13]] = 1;
  cmap[f[22]] = 2;
  cmap[f[31]] = 3;
  cmap[f[40]] = 4;
  cmap[f[49]] = 5;
  const c = newCubie();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3) {
      const col = cmap[f[CORNER_FACELET[i][ori]]];
      if (col === 0 || col === 3) break;
      ori++;
    }
    const c0 = cmap[f[CORNER_FACELET[i][ori]]];
    const c1 = cmap[f[CORNER_FACELET[i][(ori + 1) % 3]]];
    const c2 = cmap[f[CORNER_FACELET[i][(ori + 2) % 3]]];
    for (let j = 0; j < 8; j++) {
      if (
        CORNER_COLOR[j][0] === c0 &&
        CORNER_COLOR[j][1] === c1 &&
        CORNER_COLOR[j][2] === c2
      ) {
        c.cp[i] = j;
        c.co[i] = ori;
        break;
      }
    }
  }
  for (let i = 0; i < 12; i++) {
    const a = cmap[f[EDGE_FACELET[i][0]]];
    const b = cmap[f[EDGE_FACELET[i][1]]];
    for (let j = 0; j < 12; j++) {
      if (EDGE_COLOR[j][0] === a && EDGE_COLOR[j][1] === b) {
        c.ep[i] = j;
        c.eo[i] = 0;
        break;
      }
      if (EDGE_COLOR[j][0] === b && EDGE_COLOR[j][1] === a) {
        c.ep[i] = j;
        c.eo[i] = 1;
        break;
      }
    }
  }
  return c;
}

function cubieToFacelets(c: Cubie): string {
  const f = new Array<string>(54);
  for (let i = 0; i < 6; i++) f[i * 9 + 4] = FACE_CHARS[i];
  for (let i = 0; i < 8; i++) {
    const j = c.cp[i];
    const o = c.co[i];
    for (let k = 0; k < 3; k++) {
      f[CORNER_FACELET[i][(k + o) % 3]] = FACE_CHARS[CORNER_COLOR[j][k]];
    }
  }
  for (let i = 0; i < 12; i++) {
    const j = c.ep[i];
    const o = c.eo[i];
    f[EDGE_FACELET[i][0]] = FACE_CHARS[EDGE_COLOR[j][o]];
    f[EDGE_FACELET[i][1]] = FACE_CHARS[EDGE_COLOR[j][1 - o]];
  }
  return f.join('');
}

function initCoordMoves(): void {
  const c = newCubie();
  for (let t = 0; t < N_TWIST; t++) {
    for (let i = 0; i < 8; i++) c.cp[i] = i;
    setTwist(c, t);
    for (let m = 0; m < 18; m++) {
      applyCubie(c, m);
      twistMove[t * 18 + m] = getTwist(c);
      applyCubie(c, INV[m]);
    }
  }
  for (let fl = 0; fl < N_FLIP; fl++) {
    for (let i = 0; i < 12; i++) c.ep[i] = i;
    setFlip(c, fl);
    for (let m = 0; m < 18; m++) {
      applyCubie(c, m);
      flipMove[fl * 18 + m] = getFlip(c);
      applyCubie(c, INV[m]);
    }
  }
  for (let s = 0; s < N_SLICE; s++) {
    setSlice(c, s);
    for (let m = 0; m < 18; m++) {
      applyCubie(c, m);
      sliceMove[s * 18 + m] = getSlice(c);
      applyCubie(c, INV[m]);
    }
  }
  for (let p = 0; p < N_CPERM; p++) {
    for (let i = 0; i < 8; i++) c.co[i] = 0;
    setCPerm(c, p);
    for (let m = 0; m < 18; m++) {
      applyCubie(c, m);
      cpermMove[p * 18 + m] = getCPerm(c);
      applyCubie(c, INV[m]);
    }
  }
  for (let p = 0; p < N_EPERM; p++) {
    for (let i = 0; i < 12; i++) c.eo[i] = 0;
    setUDPerm(c, p);
    for (let i = 0; i < P2_MOVES.length; i++) {
      const m = P2_MOVES[i];
      applyCubie(c, m);
      epermMove[p * 18 + m] = getUDPerm(c);
      applyCubie(c, INV[m]);
    }
  }
  for (let p = 0; p < N_SPERM; p++) {
    setSPerm(c, p);
    for (let i = 0; i < P2_MOVES.length; i++) {
      const m = P2_MOVES[i];
      applyCubie(c, m);
      spermMove[p * 18 + m] = getSPerm(c);
      applyCubie(c, INV[m]);
    }
  }
}

function bfsPrune(
  sizeA: number,
  sizeB: number,
  moveA: Uint16Array,
  moveB: Uint16Array,
  moves: number[],
  solvedA: number,
  solvedB: number,
): Uint8Array {
  const n = sizeA * sizeB;
  const prun = new Uint8Array(n);
  prun.fill(255);
  const q = new Int32Array(n);
  const start = solvedA * sizeB + solvedB;
  prun[start] = 0;
  q[0] = start;
  let qh = 0;
  let qt = 1;
  const nm = moves.length;
  while (qh < qt) {
    const v = q[qh++];
    const nd = prun[v] + 1;
    const a = (v / sizeB) | 0;
    const b = v - a * sizeB;
    for (let i = 0; i < nm; i++) {
      const m = moves[i];
      const v2 = moveA[a * 18 + m] * sizeB + moveB[b * 18 + m];
      if (prun[v2] === 255) {
        prun[v2] = nd;
        q[qt++] = v2;
      }
    }
  }
  return prun;
}

function initCpermDist(): void {
  cpermDist.fill(255);
  const q = new Int32Array(N_CPERM);
  cpermDist[0] = 0;
  q[0] = 0;
  let h = 0;
  let t = 1;
  while (h < t) {
    const v = q[h++];
    const nd = cpermDist[v] + 1;
    const base = v * 18;
    for (let m = 0; m < 18; m++) {
      const v2 = cpermMove[base + m];
      if (cpermDist[v2] === 255) {
        cpermDist[v2] = nd;
        q[t++] = v2;
      }
    }
  }
}

function initPruning(): void {
  twistSlicePrun = bfsPrune(
    N_TWIST,
    N_SLICE,
    twistMove,
    sliceMove,
    ALL_MOVES,
    0,
    SOLVED_SLICE,
  );
  flipSlicePrun = bfsPrune(
    N_FLIP,
    N_SLICE,
    flipMove,
    sliceMove,
    ALL_MOVES,
    0,
    SOLVED_SLICE,
  );
  cpermSpermPrun = bfsPrune(
    N_CPERM,
    N_SPERM,
    cpermMove,
    spermMove,
    P2_MOVES,
    0,
    0,
  );
  epermSpermPrun = bfsPrune(
    N_EPERM,
    N_SPERM,
    epermMove,
    spermMove,
    P2_MOVES,
    0,
    0,
  );
}

const NEXT1: number[][] = [];
const NEXT2: number[][] = [];

let tablesReady = false;
function initTables(): void {
  if (tablesReady) return;
  initCombFact();
  initMoves();
  initCoordMoves();
  initPruning();
  initCpermDist();
  initSuccessors();
  tablesReady = true;
}

function canFollow(prev: number, m: number): boolean {
  if (prev < 0) return true;
  const f0 = (prev / 3) | 0;
  const f1 = (m / 3) | 0;
  if (f0 === f1) return false;
  if (f0 % 3 === f1 % 3 && f1 < f0) return false;
  return true;
}

function initSuccessors(): void {
  for (let prev = -1; prev < 18; prev++) {
    const n1: number[] = [];
    for (let m = 0; m < 18; m++) {
      if (canFollow(prev, m)) n1.push(m);
    }
    NEXT1[prev + 1] = n1;
    const n2: number[] = [];
    for (let i = 0; i < P2_MOVES.length; i++) {
      const m = P2_MOVES[i];
      if (canFollow(prev, m)) n2.push(m);
    }
    NEXT2[prev + 1] = n2;
  }
}

function mergePaths(
  p1: Int8Array,
  n1: number,
  p2: Int8Array,
  n2: number,
): number[] {
  const out: number[] = [];
  for (let i = 0; i < n1; i++) out.push(p1[i]);
  for (let i = 0; i < n2; i++) {
    const m = p2[i];
    if (out.length === 0) {
      out.push(m);
      continue;
    }
    const last = out[out.length - 1];
    const f0 = (last / 3) | 0;
    const f1 = (m / 3) | 0;
    if (f0 !== f1) {
      out.push(m);
      continue;
    }
    const sum = ((last % 3) + 1 + (m % 3) + 1) % 4;
    out.pop();
    if (sum !== 0) out.push(f0 * 3 + (sum - 1));
  }
  return out;
}

function movesToString(moves: number[]): string {
  const parts: string[] = [];
  for (let i = 0; i < moves.length; i++) parts.push(MOVE_NAME[moves[i]]);
  return parts.join(' ');
}

function parseMoves(s: string): number[] {
  const out: number[] = [];
  const tok = s.trim().split(/\s+/);
  for (let i = 0; i < tok.length; i++) {
    if (tok[i] === '') continue;
    const idx = MOVE_NAME.indexOf(tok[i]);
    if (idx >= 0) out.push(idx);
  }
  return out;
}

type SearchState = {
  src: Cubie;
  nodes: number;
  budget: number;
  bestLen: number;
  best: number[];
  p1: Int8Array;
  p2: Int8Array;
  stop: boolean;
  p1StartLen: number;
  p2First: number[];
  invertBest: boolean;
  branchLimit: number;
  graceLimit: number;
  order: boolean;
  branchCap: number;
  topMoves: number;
};

const pickM = new Int8Array(24 * 24);
const pickK = new Uint16Array(24 * 24);

function searchP2(
  st: SearchState,
  cperm: number,
  eperm: number,
  sperm: number,
  depth: number,
  prev: number,
  len: number,
): boolean {
  st.nodes++;
  if (depth === 0) {
    let merged = mergePaths(st.p1, st.p1StartLen, st.p2, len);
    if (st.invertBest) merged = invertMoves(merged);
    if (merged.length < st.bestLen) {
      st.bestLen = merged.length;
      st.best = merged;
      if (st.bestLen <= 18) st.stop = true;
      else if (st.bestLen <= 19 && st.graceLimit === 0) {
        st.graceLimit = st.nodes + GRACE;
      }
    }
    return true;
  }
  const succs = len === 0 ? st.p2First : NEXT2[prev + 1];
  const nd = depth - 1;
  for (let i = 0; i < succs.length; i++) {
    const m = succs[i];
    const c2 = cpermMove[cperm * 18 + m];
    const e2 = epermMove[eperm * 18 + m];
    const s2 = spermMove[sperm * 18 + m];
    if (cpermSpermPrun[c2 * N_SPERM + s2] > nd) continue;
    if (epermSpermPrun[e2 * N_SPERM + s2] > nd) continue;
    st.p2[len] = m;
    if (searchP2(st, c2, e2, s2, nd, m, len + 1)) return true;
  }
  return false;
}

function p2FirstMoves(last: number): number[] {
  if (last < 0) return P2_MOVES;
  const face = (last / 3) | 0;
  const pref: number[] = [];
  const rest: number[] = [];
  for (let i = 0; i < P2_MOVES.length; i++) {
    const m = P2_MOVES[i];
    if (((m / 3) | 0) === face) pref.push(m);
    else rest.push(m);
  }
  return pref.concat(rest);
}

function tryPhase2(st: SearchState, p1len: number): void {
  if (p1len >= st.bestLen) return;
  const c = copyCubie(st.src);
  for (let i = 0; i < p1len; i++) applyCubie(c, st.p1[i]);
  const cperm = getCPerm(c);
  const eperm = getUDPerm(c);
  const sperm = getSPerm(c);
  const p2lb = Math.max(
    cpermSpermPrun[cperm * N_SPERM + sperm],
    epermSpermPrun[eperm * N_SPERM + sperm],
  );
  if (p1len + p2lb - 2 >= st.bestLen) return;
  st.p1StartLen = p1len;
  const maxD2 = Math.min(MAX_P2, st.bestLen - p1len + 2);
  const last = p1len > 0 ? st.p1[p1len - 1] : -1;
  st.p2First = p2FirstMoves(last);
  for (let d2 = p2lb; d2 <= maxD2; d2++) {
    if (p1len + d2 - 2 >= st.bestLen) break;
    if (searchP2(st, cperm, eperm, sperm, d2, last, 0)) break;
  }
}

function searchP1(
  st: SearchState,
  twist: number,
  flip: number,
  slice: number,
  cperm: number,
  depth: number,
  prev: number,
  len: number,
): void {
  if (st.stop) return;
  if (st.nodes >= st.branchLimit) return;
  if (st.graceLimit !== 0 && st.nodes >= st.graceLimit) {
    st.stop = true;
    return;
  }
  st.nodes++;
  if (st.nodes >= st.budget && st.bestLen <= MAX_TOTAL) {
    st.stop = true;
    return;
  }
  if (depth === 0) {
    if (
      twistSlicePrun[twist * N_SLICE + slice] === 0 &&
      flipSlicePrun[flip * N_SLICE + slice] === 0
    ) {
      tryPhase2(st, len);
    }
    return;
  }
  const succs = NEXT1[prev + 1];
  const nd = depth - 1;
  // Corner distance is admissible after allowing a 2-move boundary merge.
  const slack = st.bestLen - len;
  const base = len * 24;
  let n = 0;
  for (let i = 0; i < succs.length; i++) {
    const m = succs[i];
    const t2 = twistMove[twist * 18 + m];
    const f2 = flipMove[flip * 18 + m];
    const s2 = sliceMove[slice * 18 + m];
    const ht = twistSlicePrun[t2 * N_SLICE + s2];
    if (ht > nd) continue;
    const hf = flipSlicePrun[f2 * N_SLICE + s2];
    if (hf > nd) continue;
    const c2 = cpermMove[cperm * 18 + m];
    const cd = cpermDist[c2];
    if (cd > slack) continue;
    if (st.order && len <= 5) {
      const h = ht > hf ? ht : hf;
      const key = h * 32 + (cd < 31 ? cd : 31);
      let j = n;
      while (j > 0 && pickK[base + j - 1] > key) {
        pickM[base + j] = pickM[base + j - 1];
        pickK[base + j] = pickK[base + j - 1];
        j--;
      }
      pickM[base + j] = m;
      pickK[base + j] = key;
    } else {
      pickM[base + n] = m;
    }
    n++;
  }
  if (len === 0 && depth >= 13 && n > st.topMoves) n = st.topMoves;
  for (let i = 0; i < n; i++) {
    const m = pickM[base + i];
    if (len === 0 && depth >= 13) st.branchLimit = st.nodes + st.branchCap;
    st.p1[len] = m;
    searchP1(
      st,
      twistMove[twist * 18 + m],
      flipMove[flip * 18 + m],
      sliceMove[slice * 18 + m],
      cpermMove[cperm * 18 + m],
      nd,
      m,
      len + 1,
    );
    if (st.stop) return;
  }
}

function inverseCubie(c: Cubie): Cubie {
  const inv = newCubie();
  for (let i = 0; i < 8; i++) {
    inv.cp[c.cp[i]] = i;
    inv.co[c.cp[i]] = (3 - (c.co[i] % 3)) % 3;
  }
  for (let i = 0; i < 12; i++) {
    inv.ep[c.ep[i]] = i;
    inv.eo[c.ep[i]] = c.eo[i] & 1;
  }
  return inv;
}

function invertMoves(moves: number[]): number[] {
  const out: number[] = [];
  for (let i = moves.length - 1; i >= 0; i--) out.push(INV[moves[i]]);
  return out;
}

function solveCubie(src: Cubie): number[] {
  return solveCubieStats(src).best;
}

function solveCubieStats(src: Cubie): SearchState {
  const inv = inverseCubie(src);
  const twist = getTwist(src);
  const flip = getFlip(src);
  const slice = getSlice(src);
  const cperm = getCPerm(src);
  const itwist = getTwist(inv);
  const iflip = getFlip(inv);
  const islice = getSlice(inv);
  const icperm = getCPerm(inv);
  const p1lb = Math.max(
    twistSlicePrun[twist * N_SLICE + slice],
    flipSlicePrun[flip * N_SLICE + slice],
  );
  const ip1lb = Math.max(
    twistSlicePrun[itwist * N_SLICE + islice],
    flipSlicePrun[iflip * N_SLICE + islice],
  );
  const st: SearchState = {
    src,
    nodes: 0,
    budget: NODE_BUDGET,
    bestLen: MAX_TOTAL + 1,
    best: [],
    p1: new Int8Array(24),
    p2: new Int8Array(24),
    stop: false,
    p1StartLen: 0,
    p2First: P2_MOVES,
    invertBest: false,
    branchLimit: 1e15,
    graceLimit: 0,
    order: false,
    branchCap: BRANCH_CAP,
    topMoves: 18,
  };
  const run = (inverse: boolean, d1: number, order: boolean): void => {
    if (st.bestLen <= 18) return;
    if (st.graceLimit !== 0 && st.nodes >= st.graceLimit && st.bestLen <= 19) {
      return;
    }
    if (st.nodes >= st.budget && st.bestLen <= MAX_TOTAL) return;
    st.stop = false;
    st.order = order;
    st.branchLimit = 1e15;
    if (order) {
      st.branchCap = 700_000;
      st.topMoves = TOP_MOVES;
    } else {
      st.branchCap = BRANCH_CAP;
      st.topMoves = 18;
    }
    if (inverse) {
      if (d1 < ip1lb || d1 >= st.bestLen) return;
      st.src = inv;
      st.invertBest = true;
      searchP1(st, itwist, iflip, islice, icperm, d1, -1, 0);
    } else {
      if (d1 < p1lb || d1 >= st.bestLen) return;
      st.src = src;
      st.invertBest = false;
      searchP1(st, twist, flip, slice, cperm, d1, -1, 0);
    }
  };
  const deep = 12;
  st.budget = NODE_BUDGET;
  for (let d1 = p1lb; d1 <= deep; d1++) run(false, d1, false);
  if (st.bestLen > 18) {
    st.budget =
      st.bestLen <= 19
        ? st.graceLimit === 0
          ? st.nodes + GRACE
          : st.graceLimit
        : Math.max(5_500_000, Math.min(10_000_000, st.nodes + 2_000_000));
    for (let d1 = ip1lb; d1 <= deep; d1++) run(true, d1, false);
  }
  if (st.bestLen >= 21 && st.nodes < LEX13_BUDGET) {
    st.budget = LEX13_BUDGET;
    run(true, 13, false);
    run(false, 13, false);
  }
  if (st.bestLen >= 20) {
    const deepBudget = Math.min(st.nodes + DEEP_EXTRA, DEEP_CAP);
    if (st.nodes < deepBudget) {
      st.budget = deepBudget;
      for (let d1 = 13; d1 <= MAX_P1; d1++) {
        run(true, d1, true);
        run(false, d1, true);
        if (st.bestLen <= 19 && st.nodes >= st.graceLimit) break;
      }
    }
  }
  return st;
}

function solveFacelets(facelets: string): string {
  initTables();
  const cube = faceletsToCubie(facelets);
  const moves = solveCubie(cube);
  return movesToString(moves);
}

function applyMoves(c: Cubie, moves: number[]): void {
  for (let i = 0; i < moves.length; i++) applyCubie(c, moves[i]);
}

function selftest(): void {
  initTables();
  const seqs: number[][] = [
    [3, 0, 8, 10, 12, 15, 4, 2, 6, 9, 13, 17, 5, 1, 7, 11],
    [16, 9, 6, 14, 1, 3, 17, 11, 7, 12, 0, 4, 15, 10, 8, 13, 0],
    [0, 6, 4, 11, 15, 12, 7, 2, 3, 10, 17, 13, 8, 1, 5, 9, 16, 14],
  ];
  let allOk = true;
  const solvedFace = cubieToFacelets(newCubie());
  if (faceletsToCubie(solvedFace).cp.join('') !== '01234567') {
    console.log('FAIL solved facelet roundtrip');
    allOk = false;
  }
  for (let t = 0; t < seqs.length; t++) {
    const cube = newCubie();
    applyMoves(cube, seqs[t]);
    const facelets = cubieToFacelets(cube);
    const parsed = faceletsToCubie(facelets);
    const st = solveCubieStats(parsed);
    const sol = movesToString(st.best);
    const check = faceletsToCubie(facelets);
    applyMoves(check, parseMoves(sol));
    const ok = isSolvedCubie(check);
    console.log(
      'test' +
        (t + 1) +
        ' scramble=' +
        seqs[t].length +
        ' solution_len=' +
        st.bestLen +
        ' ok=' +
        ok,
    );
    if (!ok) allOk = false;
  }
  if (!allOk) process.exit(1);
}

function main(): void {
  initTables();
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const names = fs.readdirSync(inputDir) as string[];
  names.sort();
  for (let i = 0; i < names.length; i++) {
    const id = names[i];
    const inst = path.join(inputDir, id);
    let st;
    try {
      st = fs.statSync(inst);
    } catch {
      continue;
    }
    if (!st.isDirectory()) continue;
    const raw = fs.readFileSync(path.join(inst, 'cube.txt'), 'utf8') as string;
    const sol = solveFacelets(raw);
    const outd = path.join(outputDir, id);
    fs.mkdirSync(outd, { recursive: true });
    fs.writeFileSync(path.join(outd, 'solution.txt'), sol + '\n');
  }
}

if (process.argv.includes('--selftest')) selftest();
else main();
