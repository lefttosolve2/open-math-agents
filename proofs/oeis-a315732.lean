import OMAStatements.S_oeis_a315732
import Mathlib

/-!
Proof of the conjectured recurrence and generating function for A315732.

Method: an explicit distance certificate. Every vertex outside the origin cell lies on one of the
rays through the vertices of the growth polygon or in one of the cones between them (split into a
finite corner, two boundary strips and an interior), and is written as base + k T + j U with a base
from a finite list. The certificate gives the distance of each code as v + lT k + lU j, with step
costs lT, lU read off the growth polygon in each region. A Boolean
checker, evaluated by the kernel, verifies that every neighbour of a coded vertex has a code of
value at most one more, that every coded vertex other than the base vertex has a neighbour of value
exactly one less, and that codes are injective. So the ball of radius n is the image of the codes
of value at most n, and the coordination sequence is a sum of explicit quasi-linear counts, which
satisfies both conjectures. The certificate data was produced by a script.
-/

namespace GalCert

/-- A target code given by affine forms in two free variables `k1 j1`. -/
structure Tgt where
  r : ℕ
  b : ℕ
  ka : ℕ
  kb : ℕ
  kc : ℕ
  ja : ℕ
  jb : ℕ
  jc : ℕ
  e : ℕ

def Tgt.dflt : Tgt := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- A rule: `s b e` is a target in the same region at base `b` (offsets derived by the checker),
`f t` an explicit target. -/
inductive Rule where
  | s (b : ℕ) (e : ℕ := 0)
  | f (t : Tgt)
  | g (r b : ℕ)

structure Base (m : ℕ) where
  x : ℤ
  y : ℤ
  i : Fin m
  v : ℕ
  out : List (List Rule)
  pred : List Rule

structure Region (m : ℕ) where
  kind : ℕ
  Tx : ℤ
  Ty : ℤ
  Ux : ℤ
  Uy : ℤ
  tests : List (ℤ × ℤ × ℤ)
  px : ℤ
  py : ℤ
  pc : ℤ
  pM : ℤ
  qx : ℤ
  qy : ℤ
  qc : ℤ
  qM : ℤ
  lT : ℕ
  lU : ℕ
  al : ℕ
  be : ℕ
  bases : List (Base m)

structure Cfg (m : ℕ) where
  adj : Fin m → List (ℤ × ℤ × Fin m)
  x0 : ℤ × ℤ × Fin m
  L : ℕ
  regs : List (Region m)
  certs : List (List (List (Bool × ℕ × ℕ)))
  r0 : ℕ
  b0 : ℕ

variable {m : ℕ} [NeZero m]

def Base.dflt : Base m := ⟨0, 0, 0, 0, [], []⟩
def Region.dflt : Region m := ⟨0, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
def edflt : ℤ × ℤ × Fin m := (0, 0, 0)

def nbrs (adj : Fin m → List (ℤ × ℤ × Fin m)) (v : ℤ × ℤ × Fin m) : Finset (ℤ × ℤ × Fin m) :=
  ((adj v.2.2).map (fun d => (v.1 + d.1, v.2.1 + d.2.1, d.2.2))).toFinset

def ball (adj : Fin m → List (ℤ × ℤ × Fin m)) (x0 : ℤ × ℤ × Fin m) : ℕ → Finset (ℤ × ℤ × Fin m)
  | 0 => {x0}
  | n + 1 => ball adj x0 n ∪ (ball adj x0 n).biUnion (nbrs adj)

def sh (p d : ℤ × ℤ × Fin m) : ℤ × ℤ × Fin m := (p.1 + d.1, p.2.1 + d.2.1, d.2.2)

namespace Cfg
variable (C : Cfg m)

def reg (r : ℕ) : Region m := C.regs.getD r Region.dflt
def bas (r b : ℕ) : Base m := (C.reg r).bases.getD b Base.dflt

def dec (r b k j : ℕ) : ℤ × ℤ × Fin m :=
  ((C.bas r b).x + (k : ℤ) * (C.reg r).Tx + (j : ℤ) * (C.reg r).Ux,
   (C.bas r b).y + (k : ℤ) * (C.reg r).Ty + (j : ℤ) * (C.reg r).Uy, (C.bas r b).i)

def val (r b k j : ℕ) : ℕ := (C.bas r b).v + (C.reg r).lT * k + (C.reg r).lU * j

def Valid (r b k j : ℕ) : Prop :=
  r < C.regs.length ∧ b < (C.reg r).bases.length ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
    (2 ≤ (C.reg r).kind ∨ j = 0)

def ncases (kind : ℕ) : ℕ := if kind = 0 then 1 else if kind = 1 then 2 else 4

/-- Closure/Lipschitz rule check for source base `B` in region `R`, edge `d`, case `(kk, jj)`. -/
def okOut (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.reg t.r
  let B' := C.bas t.r t.b
  decide (t.r < C.regs.length) && decide (t.b < R'.bases.length) &&
  (decide (1 ≤ R'.kind) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kind) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux = B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy = B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (B'.i = d.2.2) &&
  decide (R'.lT * t.ka + R'.lU * t.ja ≤ R.lT * kk) && decide (R'.lT * t.kb + R'.lU * t.jb ≤ R.lU * jj) &&
  decide (B'.v + R'.lT * t.kc + R'.lU * t.jc ≤ B.v + R.lT * kk + R.lU * jj + 1)

/-- Descending rule check: the target code is a neighbour one step closer. -/
def okPred (R : Region m) (B : Base m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.reg t.r
  let B' := C.bas t.r t.b
  let d := (C.adj B'.i).getD t.e edflt
  decide (t.r < C.regs.length) && decide (t.b < R'.bases.length) &&
  decide (t.e < (C.adj B'.i).length) &&
  (decide (1 ≤ R'.kind) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kind) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux + d.1 = B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy + d.2.1 = B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (d.2.2 = B.i) &&
  decide (R'.lT * t.ka + R'.lU * t.ja = R.lT * kk) && decide (R'.lT * t.kb + R'.lU * t.jb = R.lU * jj) &&
  decide (B'.v + R'.lT * t.kc + R'.lU * t.jc + 1 = B.v + R.lT * kk + R.lU * jj)

/-- Zone membership of a base, and invariance of the zone under the region's translations. -/
def okZone (R : Region m) (B : Base m) : Bool :=
  R.tests.all (fun f => decide (f.2.2 ≤ f.1 * B.x + f.2.1 * B.y) &&
    (decide (R.kind = 0) || decide (0 ≤ f.1 * R.Tx + f.2.1 * R.Ty)) &&
    (decide (R.kind ≤ 1) || decide (0 ≤ f.1 * R.Ux + f.2.1 * R.Uy)))

def okCoord (R : Region m) (B : Base m) : Bool :=
  (decide (R.kind = 0) ||
    (decide (R.pc ≤ R.px * B.x + R.py * B.y) && decide (R.px * B.x + R.py * B.y < R.pc + R.pM))) &&
  (decide (R.kind ≤ 1) ||
    (decide (R.qc ≤ R.qx * B.x + R.qy * B.y) && decide (R.qx * B.x + R.qy * B.y < R.qc + R.qM)))

def okRegCoord (R : Region m) : Bool :=
  (decide (R.kind = 0) || (decide (0 < R.pM) && decide (R.px * R.Tx + R.py * R.Ty = R.pM))) &&
  (decide (R.kind ≤ 1) || (decide (R.px * R.Ux + R.py * R.Uy = 0) && decide (0 < R.qM) &&
    decide (R.qx * R.Ux + R.qy * R.Uy = R.qM) && decide (R.qx * R.Tx + R.qy * R.Ty = 0)))

/-- Step costs: a `T` step costs `lT`, a `U` step costs `lU`; `al` `T` steps and `be` `U` steps both cost
`al * lT`, which divides the global period `L`. -/
def okCost (L : ℕ) (R : Region m) : Bool :=
  (decide (R.kind = 0) || (decide (0 < R.lT) && decide (L % R.lT = 0))) &&
  (decide (R.kind ≤ 1) || (decide (0 < R.lU) && decide (0 < R.al) && decide (0 < R.be) &&
    decide (R.al * R.lT = R.be * R.lU) && decide (L % (R.al * R.lT) = 0)))

/-- Strict lexicographic order on base coordinates `(x, y, i)`. -/
def blt (a b : Base m) : Bool :=
  decide (a.x < b.x) || (decide (a.x = b.x) && (decide (a.y < b.y) ||
    (decide (a.y = b.y) && decide (a.i.val < b.i.val))))

/-- The bases of a region are listed in strictly increasing order, hence are distinct. -/
def sortedB : List (Base m) → Bool
  | a :: b :: l => blt a b && sortedB (b :: l)
  | _ => true

/-- Offsets `(kc, jc)` with `kc T + jc U = (dx, dy)` in region `R`, read off by the coordinate functionals. -/
def offs (R : Region m) (dx dy : ℤ) : ℕ × ℕ :=
  (if R.kind = 0 then 0 else ((R.px * dx + R.py * dy) / R.pM).toNat,
   if R.kind ≤ 1 then 0 else ((R.qx * dx + R.qy * dy) / R.qM).toNat)

def expOut (r : ℕ) (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .g r b => ⟨r, b, 0, 0, 0, 0, 0, 0, 0⟩
  | .s b e =>
    let B' := R.bases.getD b Base.dflt
    let o := offs R (B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x)
      (B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def expPred (r : ℕ) (R : Region m) (B : Base m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .g r b => ⟨r, b, 0, 0, 0, 0, 0, 0, 0⟩
  | .s b e =>
    let B' := R.bases.getD b Base.dflt
    let d := (C.adj B'.i).getD e edflt
    let o := offs R (B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x - d.1)
      (B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y - d.2.1)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def ci (k j : ℕ) : ℕ := (if k = 0 then 0 else 1) + (if j = 0 then 0 else 2)
def kkOf (c : ℕ) : ℕ := c % 2
def jjOf (c : ℕ) : ℕ := c / 2

def okBase (r b : ℕ) : Bool :=
  let R := C.reg r
  let B := C.bas r b
  okZone R B && okCoord R B && decide (R.kind ≤ 2) &&
  (!decide (B.v = 0) || decide (C.dec r b 0 0 = C.x0)) &&
  (List.range (C.adj B.i).length).all (fun e => (List.range (ncases R.kind)).all (fun c =>
    C.okOut R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c)
      (expOut r R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c) ((B.out.getD e []).getD c (.f Tgt.dflt))))) &&
  (List.range (ncases R.kind)).all (fun c =>
    (decide (kkOf c = 0 ∧ jjOf c = 0 ∧ B.v = 0)) ||
      C.okPred R B (kkOf c) (jjOf c) (C.expPred r R B (kkOf c) (jjOf c) (B.pred.getD c (.f Tgt.dflt))))

def testOf (r : ℕ) (s : Bool) (r2 idx : ℕ) : ℤ × ℤ × ℤ :=
  (C.reg (if s then r2 else r)).tests.getD idx (0, 0, 0)

def okCert (r1 r2 : ℕ) (l : List (Bool × ℕ × ℕ)) : Bool :=
  decide ((l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).1)).sum = 0) &&
  decide ((l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).2.1)).sum = 0) &&
  decide (0 < (l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).2.2)).sum)

def hasCert (r1 r2 : ℕ) : Bool :=
  C.okCert r1 r2 ((C.certs.getD r1 []).getD r2 [])

def check : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.regs.length) && decide (C.b0 < (C.reg C.r0).bases.length) &&
  decide ((C.bas C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0) &&
  (List.range C.regs.length).all (fun r => okRegCoord (C.reg r) && okCost C.L (C.reg r) && sortedB (C.reg r).bases &&
    (List.range (C.reg r).bases.length).all (fun b => C.okBase r b)) &&
  (List.range C.regs.length).all (fun r1 => (List.range C.regs.length).all (fun r2 =>
    decide (r1 = r2) || C.hasCert r1 r2))

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] (C : Cfg m)

theorem all_range {p : ℕ → Bool} {n : ℕ} (h : (List.range n).all p = true) {i : ℕ} (hi : i < n) :
    p i = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

theorem kk_ci (k j : ℕ) : kkOf (ci k j) = if k = 0 then 0 else 1 := by
  unfold kkOf ci; split_ifs <;> simp_all

theorem jj_ci (k j : ℕ) : jjOf (ci k j) = if j = 0 then 0 else 1 := by
  unfold jjOf ci; split_ifs <;> simp_all

theorem ci_lt {K k j : ℕ} (hK : K ≤ 2) (h1 : 1 ≤ K ∨ k = 0) (h2 : 2 ≤ K ∨ j = 0) :
    ci k j < ncases K := by
  unfold ci ncases; split_ifs <;> omega

theorem kk_eq (k : ℕ) : ((k : ℤ)) = ((if k = 0 then 0 else 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ) +
    ((if k = 0 then 0 else 1 : ℕ) : ℤ) := by
  split_ifs with h
  · simp [h]
  · have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h
    push_cast [Nat.cast_sub this]; ring

theorem kk_eqN (k : ℕ) : k = (if k = 0 then 0 else 1) * (k - 1) + (if k = 0 then 0 else 1) := by
  split_ifs with h <;> omega

theorem aff_le {vB vB' a b a' b' ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : a' * ka + b' * ja ≤ a * kk)
    (h2 : a' * kb + b' * jb ≤ b * jj) (h3 : vB' + a' * kc + b' * jc ≤ vB + a * kk + b * jj + 1) :
    vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) ≤
      vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) + 1 := by
  have e1 : vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) =
      (vB' + a' * kc + b' * jc) + K1 * (a' * ka + b' * ja) + J1 * (a' * kb + b' * jb) := by ring
  have e2 : vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) + 1 =
      (vB + a * kk + b * jj + 1) + K1 * (a * kk) + J1 * (b * jj) := by ring
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add h3 (Nat.mul_le_mul_left _ h1)) (Nat.mul_le_mul_left _ h2)

theorem aff_eq {vB vB' a b a' b' ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : a' * ka + b' * ja = a * kk)
    (h2 : a' * kb + b' * jb = b * jj) (h3 : vB' + a' * kc + b' * jc + 1 = vB + a * kk + b * jj) :
    vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) + 1 =
      vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) := by
  have e1 : vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) + 1 =
      (vB' + a' * kc + b' * jc + 1) + K1 * (a' * ka + b' * ja) + J1 * (a' * kb + b' * jb) := by ring
  have e2 : vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) =
      (vB + a * kk + b * jj) + K1 * (a * kk) + J1 * (b * jj) := by ring
  rw [e1, e2, h1, h2, h3]

structure Facts (C : Cfg m) : Prop where
  Lpos : 0 < C.L
  r0 : C.r0 < C.regs.length
  b0 : C.b0 < (C.reg C.r0).bases.length
  v0 : (C.bas C.r0 C.b0).v = 0
  d0 : C.dec C.r0 C.b0 0 0 = C.x0
  reg : ∀ r < C.regs.length, okRegCoord (C.reg r) = true
  cost : ∀ r < C.regs.length, okCost C.L (C.reg r) = true
  sorted : ∀ r < C.regs.length, sortedB (C.reg r).bases = true
  base : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.okBase r b = true
  cert : ∀ r1 < C.regs.length, ∀ r2 < C.regs.length, r1 ≠ r2 → C.hasCert r1 r2 = true

theorem facts (hc : C.check = true) : Facts C := by
  unfold check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.1.2
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.2
  · intro r hr b hb
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact all_range this.2 hb
  · intro r1 h1' r2 h2' hne
    have := all_range (all_range h7 h1') h2'
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.resolve_left hne

section
variable {C}

theorem okBase_parts {r b : ℕ} (h : C.okBase r b = true) :
    okZone (C.reg r) (C.bas r b) = true ∧ okCoord (C.reg r) (C.bas r b) = true ∧ (C.reg r).kind ≤ 2 ∧
    ((C.bas r b).v = 0 → C.dec r b 0 0 = C.x0) ∧
    (∀ e < (C.adj (C.bas r b).i).length, ∀ c < ncases (C.reg r).kind,
      C.okOut (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf c) (jjOf c)
        (expOut r (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf c) (jjOf c)
          (((C.bas r b).out.getD e []).getD c (.f Tgt.dflt))) = true) ∧
    (∀ c < ncases (C.reg r).kind, (kkOf c = 0 ∧ jjOf c = 0 ∧ (C.bas r b).v = 0) ∨
      C.okPred (C.reg r) (C.bas r b) (kkOf c) (jjOf c)
        (C.expPred r (C.reg r) (C.bas r b) (kkOf c) (jjOf c) ((C.bas r b).pred.getD c (.f Tgt.dflt))) = true) ∧
    True := by
  unfold okBase at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨hz, hco⟩, hk⟩, h0⟩, ho⟩, hp⟩ := h
  refine ⟨hz, hco, hk, ?_, ?_, ?_, ?_⟩
  · intro hv; rcases h0 with h0 | h0
    · exact absurd hv h0
    · exact h0
  · intro e he c hc
    exact all_range (all_range ho he) hc
  · intro c hc
    have := all_range hp hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this
  · trivial

theorem blt_trans {a b c : Base m} (h1 : blt a b = true) (h2 : blt b c = true) : blt a c = true := by
  unfold blt at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

theorem blt_ne {a b : Base m} (h : blt a b = true) (hx : a.x = b.x) (hy : a.y = b.y) (hi : a.i = b.i) :
    False := by
  have hv : a.i.val = b.i.val := by rw [hi]
  unfold blt at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem sortedB_pairwise : ∀ l : List (Base m), sortedB l = true → l.Pairwise (fun a b => blt a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    have h' : blt a b = true ∧ sortedB (b :: l) = true := by simpa [sortedB] using h
    have ih := sortedB_pairwise (b :: l) h'.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h'.1
    · exact blt_trans h'.1 (List.rel_of_pairwise_cons ih hc)

theorem out_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j) {e : ℕ}
    (he : e < (C.adj (C.bas r b).i).length) :
    ∃ r' b' k' j', C.Valid r' b' k' j' ∧
      C.dec r' b' k' j' = sh (C.dec r b k j) ((C.adj (C.bas r b).i).getD e edflt) ∧
      C.val r' b' k' j' ≤ C.val r b k j + 1 := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨-, -, hK, -, ho, -, -⟩ := okBase_parts (F.base r hr b hb)
  have hci := ci_lt hK hk1 hj1
  have h := ho e he (ci k j) hci
  set t := expOut r (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf (ci k j))
    (jjOf (ci k j)) (((C.bas r b).out.getD e []).getD (ci k j) (.f Tgt.dflt))
  set d := (C.adj (C.bas r b).i).getD e edflt
  rw [kk_ci, jj_ci] at h
  unfold okOut at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr', hb'⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨hr', hb', ?_, ?_⟩, ?_, ?_⟩
  · obtain h | h := hK1
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · obtain h | h := hK2
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · have ek := kk_eq k
    have ej := kk_eq j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold dec sh
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      push_cast
      rw [ek, ej]
      linear_combination ex3 + ((k - 1 : ℕ) : ℤ) * ex1 + ((j - 1 : ℕ) : ℤ) * ex2
    · simp only
      push_cast
      rw [ek, ej]
      linear_combination ey3 + ((k - 1 : ℕ) : ℤ) * ey1 + ((j - 1 : ℕ) : ℤ) * ey2
    · exact hi
  · have ek := kk_eqN k
    have ej := kk_eqN j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold val
    have := aff_le (K1 := k - 1) (J1 := j - 1) hv1 hv2 hv3
    rw [← ek, ← ej] at this
    exact this

theorem pred_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (hpos : 0 < C.val r b k j) :
    ∃ r' b' k' j', C.Valid r' b' k' j' ∧ C.val r' b' k' j' + 1 = C.val r b k j ∧
      C.dec r b k j ∈ nbrs C.adj (C.dec r' b' k' j') := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨-, -, hK, -, -, hp, -⟩ := okBase_parts (F.base r hr b hb)
  have hci := ci_lt hK hk1 hj1
  have h := hp (ci k j) hci
  set t := C.expPred r (C.reg r) (C.bas r b) (kkOf (ci k j)) (jjOf (ci k j))
    ((C.bas r b).pred.getD (ci k j) (.f Tgt.dflt))
  rw [kk_ci, jj_ci] at h
  rcases h with ⟨h1, h2, h3⟩ | h
  · exfalso
    unfold val at hpos
    split_ifs at h1 h2 with hk0 hj0 <;> simp_all
  unfold okPred at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr', hb'⟩, he⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨hr', hb', ?_, ?_⟩, ?_, ?_⟩
  · obtain h | h := hK1
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · obtain h | h := hK2
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · have ek := kk_eqN k
    have ej := kk_eqN j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold val
    have := aff_eq (K1 := k - 1) (J1 := j - 1) hv1 hv2 hv3
    rw [← ek, ← ej] at this
    exact this
  · unfold nbrs
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨(C.adj (C.bas t.r t.b).i).getD t.e edflt, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he
    · have ek := kk_eq k
      have ej := kk_eq j
      set kk := (if k = 0 then 0 else 1 : ℕ)
      set jj := (if j = 0 then 0 else 1 : ℕ)
      unfold dec
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only
        push_cast
        rw [ek, ej]
        linear_combination ex3 + ((k - 1 : ℕ) : ℤ) * ex1 + ((j - 1 : ℕ) : ℤ) * ex2
      · simp only
        push_cast
        rw [ek, ej]
        linear_combination ey3 + ((k - 1 : ℕ) : ℤ) * ey1 + ((j - 1 : ℕ) : ℤ) * ey2
      · exact hi

end
end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem zone_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j) :
    ∀ f ∈ (C.reg r).tests, f.2.2 ≤ f.1 * (C.dec r b k j).1 + f.2.1 * (C.dec r b k j).2.1 := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨hz, -, -, -, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  intro f hf
  unfold okZone at hz
  rw [List.all_eq_true] at hz
  have h := hz f hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have t1 : 0 ≤ (k : ℤ) * (f.1 * (C.reg r).Tx + f.2.1 * (C.reg r).Ty) := by
    rcases h1 with h1 | h1
    · rcases hk1 with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) h1
  have t2 : 0 ≤ (j : ℤ) * (f.1 * (C.reg r).Ux + f.2.1 * (C.reg r).Uy) := by
    rcases h2 with h2 | h2
    · rcases hj1 with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) h2
  unfold dec
  linarith

theorem cert_sum (x y : ℤ) (l : List (Bool × ℕ × ℕ)) (tf : Bool → ℕ → ℤ × ℤ × ℤ)
    (h : ∀ t ∈ l, (tf t.1 t.2.1).2.2 ≤ (tf t.1 t.2.1).1 * x + (tf t.1 t.2.1).2.1 * y) :
    (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).2.2)).sum ≤
      x * (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).1)).sum +
      y * (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).2.1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have : (a.2.2 : ℤ) * (tf a.1 a.2.1).2.2 ≤ (a.2.2 : ℤ) * ((tf a.1 a.2.1).1 * x + (tf a.1 a.2.1).2.1 * y) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    nlinarith [this, hl]

theorem getD_test {l : List (ℤ × ℤ × ℤ)} {x y : ℤ}
    (h : ∀ f ∈ l, f.2.2 ≤ f.1 * x + f.2.1 * y) (i : ℕ) :
    (l.getD i (0, 0, 0)).2.2 ≤ (l.getD i (0, 0, 0)).1 * x + (l.getD i (0, 0, 0)).2.1 * y := by
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; simp

theorem no_two_zones (hc : C.check = true) {r1 r2 : ℕ} (h1 : r1 < C.regs.length)
    (h2 : r2 < C.regs.length) (hne : r1 ≠ r2) (x y : ℤ)
    (z1 : ∀ f ∈ (C.reg r1).tests, f.2.2 ≤ f.1 * x + f.2.1 * y)
    (z2 : ∀ f ∈ (C.reg r2).tests, f.2.2 ≤ f.1 * x + f.2.1 * y) : False := by
  have F := facts C hc
  have hh := F.cert r1 h1 r2 h2 hne
  unfold hasCert okCert at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨s1, s2⟩, s3⟩ := hh
  set c2 := (C.certs.getD r1 []).getD r2 []
  have := cert_sum x y c2 (fun s i => C.testOf r1 s r2 i) (by
    intro t _
    unfold testOf
    split_ifs
    · exact getD_test z2 _
    · exact getD_test z1 _)
  beta_reduce at this
  rw [s1, s2] at this
  linarith

theorem coord_unique {a a' c M : ℤ} {k k' : ℕ} (hM : 0 < M) (ha : c ≤ a) (ha' : a < c + M)
    (hb : c ≤ a') (hb' : a' < c + M) (h : a + k * M = a' + k' * M) : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : (k : ℤ) + 1 ≤ k' := by exact_mod_cast hl
    nlinarith
  · have : (k' : ℤ) + 1 ≤ k := by exact_mod_cast hl
    nlinarith

theorem distinct_idx (hc : C.check = true) {r b b2 : ℕ} (hr : r < C.regs.length)
    (hb : b < (C.reg r).bases.length) (hb2 : b2 < (C.reg r).bases.length)
    (hx : (C.bas r b2).x = (C.bas r b).x) (hy : (C.bas r b2).y = (C.bas r b).y)
    (hi : (C.bas r b2).i = (C.bas r b).i) : b2 = b := by
  have hp := sortedB_pairwise _ ((facts C hc).sorted r hr)
  rw [List.pairwise_iff_getElem] at hp
  unfold bas at hx hy hi
  rw [List.getD_eq_getElem _ _ hb, List.getD_eq_getElem _ _ hb2] at hx hy hi
  rcases Nat.lt_trichotomy b2 b with h | h | h
  · exact (blt_ne (hp b2 b hb2 hb h) hx hy hi).elim
  · exact h
  · exact (blt_ne (hp b b2 hb hb2 h) hx.symm hy.symm hi.symm).elim

theorem dec_inj (hc : C.check = true) {r b k j r' b' k' j' : ℕ} (hv : C.Valid r b k j)
    (hv' : C.Valid r' b' k' j') (h : C.dec r b k j = C.dec r' b' k' j') :
    r = r' ∧ b = b' ∧ k = k' ∧ j = j' := by
  have F := facts C hc
  by_cases hr : r = r'
  · subst hr
    refine ⟨rfl, ?_⟩
    obtain ⟨hr, hb, hk1, hj1⟩ := hv
    obtain ⟨-, hb', hk1', hj1'⟩ := hv'
    obtain ⟨-, hco, hK, -, -, -, -⟩ := okBase_parts (F.base r hr b hb)
    obtain ⟨-, hco', -, -, -, -, -⟩ := okBase_parts (F.base r hr b' hb')
    have hrc := F.reg r hr
    unfold okRegCoord at hrc
    unfold okCoord at hco hco'
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrc hco hco'
    unfold dec at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hx, hy, hi⟩ := h
    have hkk : k = k' := by
      rcases hrc.1 with h0 | ⟨hM, hT⟩
      · rcases hk1 with h | h
        · omega
        · rcases hk1' with h' | h'
          · omega
          · omega
      · rcases hco.1 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.1 with h0 | ⟨q1, q2⟩
        · omega
        have hU : (j : ℤ) * ((C.reg r).px * (C.reg r).Ux + (C.reg r).py * (C.reg r).Uy) =
            (j' : ℤ) * ((C.reg r).px * (C.reg r).Ux + (C.reg r).py * (C.reg r).Uy) := by
          rcases hrc.2 with h2 | ⟨⟨⟨hU0, -⟩, -⟩, -⟩
          · rcases hj1 with h | h
            · omega
            rcases hj1' with h' | h'
            · omega
            simp [h, h']
          · rw [hU0]; simp
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hT]
        have := congrArg (fun z => (C.reg r).px * z) hx
        have h2 := congrArg (fun z => (C.reg r).py * z) hy
        linear_combination this + h2 - hU
    subst hkk
    have hjj : j = j' := by
      rcases hrc.2 with h0 | ⟨⟨⟨hU0, hM⟩, hQ⟩, hT0⟩
      · rcases hj1 with h | h
        · omega
        · rcases hj1' with h' | h'
          · omega
          · omega
      · rcases hco.2 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.2 with h0 | ⟨q1, q2⟩
        · omega
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hQ]
        have := congrArg (fun z => (C.reg r).qx * z) hx
        have h2 := congrArg (fun z => (C.reg r).qy * z) hy
        linear_combination this + h2 - (k : ℤ) * hT0 + (k : ℤ) * hT0
    subst hjj
    refine ⟨?_, rfl, rfl⟩
    exact (distinct_idx hc hr hb hb' (by linarith) (by linarith) hi.symm).symm
  · exfalso
    have z1 := zone_sound hc hv
    have z2 := zone_sound hc hv'
    rw [← h] at z2
    exact no_two_zones hc hv.1 hv'.1 hr _ _ z1 z2

theorem cost_parts {L : ℕ} {R : Region m} (h : okCost L R = true) :
    (R.kind = 0 ∨ (0 < R.lT ∧ L % R.lT = 0)) ∧
    (R.kind ≤ 1 ∨ (0 < R.lU ∧ 0 < R.al ∧ 0 < R.be ∧ R.al * R.lT = R.be * R.lU ∧
      L % (R.al * R.lT) = 0)) := by
  unfold okCost at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  tauto

theorem cost_of (hc : C.check = true) (r : ℕ) : okCost C.L (C.reg r) = true := by
  rcases Nat.lt_or_ge r C.regs.length with h | h
  · exact (facts C hc).cost r h
  · have e : C.reg r = Region.dflt := by unfold reg; exact List.getD_eq_default _ _ h
    rw [e]
    simp [okCost, Region.dflt]

theorem val_zero (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (h0 : C.val r b k j = 0) : C.dec r b k j = C.x0 := by
  have F := facts C hc
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  obtain ⟨-, -, -, hz, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  obtain ⟨c1, c2⟩ := cost_parts (cost_of hc r)
  unfold val at h0
  have hv0 : (C.bas r b).v = 0 := by omega
  have hk : k = 0 := by
    rcases hk1 with h | h
    · rcases c1 with h' | ⟨h', -⟩
      · omega
      · have e : (C.reg r).lT * k = 0 := by omega
        rcases Nat.mul_eq_zero.mp e with h'' | h''
        · omega
        · exact h''
    · exact h
  have hj : j = 0 := by
    rcases hj1 with h | h
    · rcases c2 with h' | ⟨h', -⟩
      · omega
      · have e : (C.reg r).lU * j = 0 := by omega
        rcases Nat.mul_eq_zero.mp e with h'' | h''
        · omega
        · exact h''
    · exact h
  subst hk hj
  exact hz hv0

theorem mem_nbrs {adj : Fin m → List (ℤ × ℤ × Fin m)} {x y : ℤ × ℤ × Fin m} :
    y ∈ nbrs adj x ↔ ∃ e < (adj x.2.2).length, y = sh x ((adj x.2.2).getD e edflt) := by
  unfold nbrs sh
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hd
    exact ⟨e, he, by rw [List.getD_eq_getElem _ _ he]⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, by rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he, rfl⟩

theorem ball_iff (hc : C.check = true) (n : ℕ) (x : ℤ × ℤ × Fin m) :
    x ∈ ball C.adj C.x0 n ↔ ∃ r b k j, C.Valid r b k j ∧ C.val r b k j ≤ n ∧ C.dec r b k j = x := by
  have F := facts C hc
  induction n generalizing x with
  | zero =>
    simp only [ball, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      refine ⟨C.r0, C.b0, 0, 0, ⟨F.r0, F.b0, Or.inr rfl, Or.inr rfl⟩, ?_, F.d0⟩
      unfold val; rw [F.v0]; simp
    · rintro ⟨r, b, k, j, hv, h0, rfl⟩
      exact val_zero hc hv h0
  | succ n ih =>
    simp only [ball, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨z, hz, hxz⟩)
      · obtain ⟨r, b, k, j, hv, hle, hd⟩ := (ih x).mp h
        exact ⟨r, b, k, j, hv, by omega, hd⟩
      · obtain ⟨r, b, k, j, hv, hle, rfl⟩ := (ih z).mp hz
        obtain ⟨e, he, rfl⟩ := mem_nbrs.mp hxz
        have he' : e < (C.adj (C.bas r b).i).length := he
        obtain ⟨r', b', k', j', hv', hd', hval⟩ := out_sound hc hv he'
        exact ⟨r', b', k', j', hv', by omega, hd'⟩
    · rintro ⟨r, b, k, j, hv, hle, rfl⟩
      rcases Nat.lt_or_ge n (C.val r b k j) with hlt | hge
      · right
        obtain ⟨r', b', k', j', hv', hval, hmem⟩ := pred_sound hc hv (by omega)
        exact ⟨C.dec r' b' k' j', (ih _).mpr ⟨r', b', k', j', hv', by omega, rfl⟩, hmem⟩
      · left
        exact (ih _).mpr ⟨r, b, k, j, hv, hge, rfl⟩

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m]

/-- The number of `(k, j)` with `w + M * (k + j) = n`. -/
def gcnt (M w n : ℕ) : ℕ := if w ≤ n ∧ M ∣ (n - w) then (n - w) / M + 1 else 0

/-- The number of codes of value `n` with base `B` in region `R`. -/
def pcB (R : Region m) (B : Base m) (n : ℕ) : ℕ :=
  if R.kind = 0 then (if B.v = n then 1 else 0)
  else if R.kind = 1 then
    (if B.v ≤ n ∧ R.lT ∣ (n - B.v) then 1 else 0)
  else ((List.range R.al).map (fun ρ => ((List.range R.be).map (fun σ =>
    gcnt (R.al * R.lT) (B.v + R.lT * ρ + R.lU * σ) n)).sum)).sum

def pcard (C : Cfg m) (r b n : ℕ) : ℕ := pcB (C.reg r) (C.bas r b) n

def A (C : Cfg m) (n : ℕ) : ℕ :=
  ((List.range C.regs.length).map (fun r =>
    ((List.range (C.reg r).bases.length).map (fun b => C.pcard r b n)).sum)).sum

/-- The same count, by a single pass over the data. -/
def Af (C : Cfg m) (n : ℕ) : ℕ :=
  (C.regs.map (fun R => (R.bases.map (fun B => pcB R B n)).sum)).sum

theorem map_range_getD {α β : Type} (l : List α) (d : α) (f : α → β) :
    (List.range l.length).map (fun i => f (l.getD i d)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have h3 : i < l.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ h3]

theorem Af_eq (C : Cfg m) (n : ℕ) : C.Af n = C.A n := by
  unfold Af A pcard bas reg
  rw [← map_range_getD C.regs Region.dflt]
  congr 1
  apply List.map_congr_left
  intro r _
  try dsimp only
  rw [← map_range_getD (C.regs.getD r Region.dflt).bases Base.dflt]

/-- Codes `(r, b, al * p + ρ, be * q + σ)` of value `n`, for one residue pair `(ρ, σ)`. -/
def sub (C : Cfg m) (r b n ρ σ : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ ≤ n ∧
      (C.reg r).al * (C.reg r).lT ∣ (n - ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ)) then
    (Finset.HasAntidiagonal.antidiagonal ((n - ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ)) /
      ((C.reg r).al * (C.reg r).lT)) : Finset (ℕ × ℕ)).image
      (fun p => (r, b, (C.reg r).al * p.1 + ρ, (C.reg r).be * p.2 + σ))
  else ∅

def piece (C : Cfg m) (r b n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then {(r, b, 0, 0)} else ∅)
  else if (C.reg r).kind = 1 then
    (if (C.bas r b).v ≤ n ∧ (C.reg r).lT ∣ (n - (C.bas r b).v) then
      {(r, b, (n - (C.bas r b).v) / (C.reg r).lT, 0)} else ∅)
  else (Finset.range (C.reg r).al).biUnion fun ρ => (Finset.range (C.reg r).be).biUnion fun σ =>
    C.sub r b n ρ σ

def Sph (C : Cfg m) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range C.regs.length).biUnion fun r =>
    (Finset.range (C.reg r).bases.length).biUnion fun b => C.piece r b n

/-- The largest value `v + lT ρ + lU σ` of a residue class start. -/
def vtop (C : Cfg m) (r b : ℕ) : ℕ :=
  if (C.reg r).kind ≤ 1 then (C.bas r b).v
  else (C.bas r b).v + (C.reg r).lT * ((C.reg r).al - 1) + (C.reg r).lU * ((C.reg r).be - 1)

variable {C : Cfg m}

theorem val_iff {v L s n : ℕ} (hL : 0 < L) :
    v + L * s = n ↔ v ≤ n ∧ L ∣ (n - v) ∧ s = (n - v) / L := by
  constructor
  · rintro rfl
    refine ⟨by omega, ⟨s, by omega⟩, ?_⟩
    rw [show v + L * s - v = L * s by omega, Nat.mul_div_cancel_left _ hL]
  · rintro ⟨h1, h2, rfl⟩
    rw [Nat.mul_div_cancel' h2]; omega

theorem split_val {lT lU al be v k j : ℕ} (hM : al * lT = be * lU) :
    v + lT * k + lU * j = (v + lT * (k % al) + lU * (j % be)) + al * lT * (k / al + j / be) := by
  have e1 : lT * k = lT * (k % al) + al * lT * (k / al) := by
    conv_lhs => rw [← Nat.mod_add_div k al]
    ring
  have e2 : lU * j = lU * (j % be) + al * lT * (j / be) := by
    conv_lhs => rw [← Nat.mod_add_div j be]
    rw [hM]; ring
  rw [e1, e2]; ring

theorem arith_fwd {v lT lU al be ρ σ p1 p2 n : ℕ} (hM : al * lT = be * lU) (hMp : 0 < al * lT)
    (hw : v + lT * ρ + lU * σ ≤ n ∧ al * lT ∣ n - (v + lT * ρ + lU * σ))
    (hp : p1 + p2 = (n - (v + lT * ρ + lU * σ)) / (al * lT)) :
    v + lT * (al * p1 + ρ) + lU * (be * p2 + σ) = n := by
  have h2 : lU * (be * p2) = al * lT * p2 := by rw [hM]; ring
  have e : v + lT * (al * p1 + ρ) + lU * (be * p2 + σ) =
      (v + lT * ρ + lU * σ) + al * lT * (p1 + p2) := by
    calc v + lT * (al * p1 + ρ) + lU * (be * p2 + σ)
        = (v + lT * ρ + lU * σ) + al * lT * p1 + lU * (be * p2) := by ring
      _ = (v + lT * ρ + lU * σ) + al * lT * (p1 + p2) := by rw [h2]; ring
  rw [e]
  exact (val_iff hMp).mpr ⟨hw.1, hw.2, hp⟩

theorem kind2_facts (hc : C.check = true) {r : ℕ} (h0 : ¬ (C.reg r).kind = 0) (h1 : ¬ (C.reg r).kind = 1) :
    0 < (C.reg r).lT ∧ 0 < (C.reg r).al ∧ 0 < (C.reg r).be ∧
      (C.reg r).al * (C.reg r).lT = (C.reg r).be * (C.reg r).lU ∧ C.L % ((C.reg r).al * (C.reg r).lT) = 0 := by
  obtain ⟨c1, c2⟩ := cost_parts (cost_of hc r)
  rcases c1 with h | ⟨hT, -⟩
  · exact absurd h h0
  rcases c2 with h | ⟨-, ha, hb, hM, hL⟩
  · omega
  exact ⟨hT, ha, hb, hM, hL⟩

theorem kind1_facts (hc : C.check = true) {r : ℕ} (h0 : ¬ (C.reg r).kind = 0) :
    0 < (C.reg r).lT ∧ C.L % (C.reg r).lT = 0 := by
  obtain ⟨c1, -⟩ := cost_parts (cost_of hc r)
  rcases c1 with h | h
  · exact absurd h h0
  · exact h

theorem mem_piece (hc : C.check = true) {r b n r' b' k j : ℕ} :
    (r', b', k, j) ∈ C.piece r b n ↔ r' = r ∧ b' = b ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
      (2 ≤ (C.reg r).kind ∨ j = 0) ∧ C.val r b k j = n := by
  unfold piece val
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0]
    by_cases h1 : (C.bas r b).v = n
    · rw [if_pos h1, Finset.mem_singleton]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, Or.inr rfl, Or.inr rfl, by simp [h1]⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hk' : k = 0 := by omega
        have hj' : j = 0 := by omega
        exact ⟨rfl, rfl, hk', hj'⟩
    · rw [if_neg h1]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, hk, hj, hv⟩
      have hk' : k = 0 := by omega
      have hj' : j = 0 := by omega
      subst hk' hj'
      simp at hv
      exact h1 hv
  rw [if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · obtain ⟨hT, -⟩ := kind1_facts hc h0
    rw [if_pos h2]
    by_cases h1 : (C.bas r b).v ≤ n ∧ (C.reg r).lT ∣ (n - (C.bas r b).v)
    · rw [if_pos h1, Finset.mem_singleton]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨rfl, rfl, Or.inl (by omega), Or.inr rfl, ?_⟩
        rw [mul_zero, add_zero]
        exact (val_iff hT).mpr ⟨h1.1, h1.2, rfl⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hj' : j = 0 := by omega
        subst hj'
        rw [mul_zero, add_zero] at hv
        exact ⟨rfl, rfl, ((val_iff hT).mp hv).2.2, rfl⟩
    · rw [if_neg h1]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, -, hj, hv⟩
      have hj' : j = 0 := by omega
      subst hj'
      rw [mul_zero, add_zero] at hv
      have := (val_iff hT).mp hv
      exact h1 ⟨this.1, this.2.1⟩
  rw [if_neg h2]
  obtain ⟨hT, hal, hbe, hM, -⟩ := kind2_facts hc h0 h2
  have hMp : 0 < (C.reg r).al * (C.reg r).lT := Nat.mul_pos hal hT
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨ρ, hρ, σ, hσ, hmem⟩
    unfold sub at hmem
    split_ifs at hmem with hw
    · rw [Finset.mem_image] at hmem
      obtain ⟨⟨p1, p2⟩, hp, he⟩ := hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact ⟨rfl, rfl, Or.inl (by omega), Or.inl (by omega), arith_fwd hM hMp hw hp⟩
    · simp at hmem
  · rintro ⟨h1, h2, -, -, hv⟩
    rw [h1, h2]
    refine ⟨k % (C.reg r).al, Nat.mod_lt _ hal, j % (C.reg r).be, Nat.mod_lt _ hbe, ?_⟩
    rw [split_val hM] at hv
    have hb := (val_iff hMp).mp hv
    unfold sub
    rw [if_pos (And.intro hb.1 hb.2.1), Finset.mem_image]
    refine ⟨(k / (C.reg r).al, j / (C.reg r).be), Finset.HasAntidiagonal.mem_antidiagonal.mpr hb.2.2, ?_⟩
    simp only [Nat.div_add_mod]

theorem mem_Sph (hc : C.check = true) {n r b k j : ℕ} :
    (r, b, k, j) ∈ C.Sph n ↔ C.Valid r b k j ∧ C.val r b k j = n := by
  unfold Sph Valid
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨r', hr', b', hb', h⟩
    obtain ⟨rfl, rfl, hk, hj, hv⟩ := (mem_piece hc).mp h
    exact ⟨⟨hr', hb', hk, hj⟩, hv⟩
  · rintro ⟨⟨hr, hb, hk, hj⟩, hv⟩
    exact ⟨r, hr, b, hb, (mem_piece hc).mpr ⟨rfl, rfl, hk, hj, hv⟩⟩

theorem piece_fst (hc : C.check = true) {r b n : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (h : c ∈ C.piece r b n) :
    c.1 = r ∧ c.2.1 = b := by
  obtain ⟨r', b', k, j⟩ := c
  have := (mem_piece hc).mp h
  exact ⟨this.1, this.2.1⟩

theorem mem_sub {r b n ρ σ : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (hρ : ρ < (C.reg r).al) (hσ : σ < (C.reg r).be)
    (h : c ∈ C.sub r b n ρ σ) : c.2.2.1 % (C.reg r).al = ρ ∧ c.2.2.2 % (C.reg r).be = σ := by
  unfold sub at h
  split_ifs at h
  · rw [Finset.mem_image] at h
    obtain ⟨p, -, rfl⟩ := h
    simp only
    constructor
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hσ]
  · simp at h

theorem card_sub {r b n ρ σ : ℕ} (hal : 0 < (C.reg r).al) (hbe : 0 < (C.reg r).be) :
    (C.sub r b n ρ σ).card = gcnt ((C.reg r).al * (C.reg r).lT)
      ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ) n := by
  unfold sub gcnt
  split_ifs with hw
  · rw [Finset.card_image_of_injective]
    · simp
    · intro p q h
      have h1 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) h
      have h2 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) h
      simp only at h1 h2
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hal (Nat.add_right_cancel h1))
        (Nat.eq_of_mul_eq_mul_left hbe (Nat.add_right_cancel h2))
  · rfl

theorem lsum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

theorem card_piece (hc : C.check = true) (r b n : ℕ) : (C.piece r b n).card = C.pcard r b n := by
  unfold piece pcard pcB
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0, if_pos h0]
    split_ifs <;> simp
  rw [if_neg h0, if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · rw [if_pos h2, if_pos h2]
    split_ifs <;> simp
  rw [if_neg h2, if_neg h2]
  obtain ⟨-, hal, hbe, -, -⟩ := kind2_facts hc h0 h2
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Finset.mem_range] at hρ
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro σ _
      exact card_sub hal hbe
    · intro s1 hs1 s2 hs2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      have hs1' : s1 < (C.reg r).be := by simpa using hs1
      have hs2' : s2 < (C.reg r).be := by simpa using hs2
      exact hne ((mem_sub hρ hs1' h1).2.symm.trans (mem_sub hρ hs2' h2).2)
  · intro r1 hr1 r2 hr2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    have hr1' : r1 < (C.reg r).al := by simpa using hr1
    have hr2' : r2 < (C.reg r).al := by simpa using hr2
    simp only [Finset.mem_biUnion, Finset.mem_range] at h1 h2
    obtain ⟨s1, hs1, h1⟩ := h1
    obtain ⟨s2, hs2, h2⟩ := h2
    exact hne ((mem_sub hr1' hs1 h1).1.symm.trans (mem_sub hr2' hs2 h2).1)

theorem card_Sph (hc : C.check = true) (n : ℕ) : (C.Sph n).card = C.A n := by
  unfold Sph A
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro b _
      exact card_piece hc r b n
    · intro b1 _ b2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      exact hne ((piece_fst hc h1).2.symm.trans (piece_fst hc h2).2)
  · intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_biUnion] at h1 h2
    obtain ⟨b1, -, h1⟩ := h1
    obtain ⟨b2, -, h2⟩ := h2
    exact hne ((piece_fst hc h1).1.symm.trans (piece_fst hc h2).1)

theorem ball_mono (n : ℕ) : ball C.adj C.x0 n ⊆ ball C.adj C.x0 (n + 1) := by
  intro x hx
  simp only [ball, Finset.mem_union]
  exact Or.inl hx

theorem sphere_eq (hc : C.check = true) (n : ℕ) :
    ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n =
      (C.Sph (n + 1)).image (fun c => C.dec c.1 c.2.1 c.2.2.1 c.2.2.2) := by
  ext x
  rw [Finset.mem_sdiff, Finset.mem_image, ball_iff hc, ball_iff hc]
  constructor
  · rintro ⟨⟨r, b, k, j, hv, hle, rfl⟩, hn⟩
    refine ⟨(r, b, k, j), (mem_Sph hc).mpr ⟨hv, ?_⟩, rfl⟩
    by_contra hne
    exact hn ⟨r, b, k, j, hv, by omega, rfl⟩
  · rintro ⟨⟨r, b, k, j⟩, hc', rfl⟩
    obtain ⟨hv, hval⟩ := (mem_Sph hc).mp hc'
    refine ⟨⟨r, b, k, j, hv, hval.le, rfl⟩, ?_⟩
    rintro ⟨r', b', k', j', hv', hle, hd⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv' hv hd
    omega

theorem card_step (hc : C.check = true) (n : ℕ) :
    ((ball C.adj C.x0 (n + 1)).card : ℤ) - (ball C.adj C.x0 n).card = C.A (n + 1) := by
  have h1 := Finset.card_sdiff_add_card_eq_card (ball_mono (C := C) n)
  have h2 : (ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n).card = C.A (n + 1) := by
    rw [sphere_eq hc, Finset.card_image_of_injOn, card_Sph hc]
    rintro ⟨r, b, k, j⟩ h1 ⟨r', b', k', j'⟩ h2 hd
    obtain ⟨hv, -⟩ := (mem_Sph hc).mp h1
    obtain ⟨hv', -⟩ := (mem_Sph hc).mp h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv hv' hd
    rfl
  omega

theorem gcnt_rec {M w L n : ℕ} (hM : 0 < M) (hML : M ∣ L) (hw : w ≤ n) :
    gcnt M w (n + 2 * L) + gcnt M w n = 2 * gcnt M w (n + L) := by
  obtain ⟨c, rfl⟩ := hML
  unfold gcnt
  have e2 : n + 2 * (M * c) - w = (n - w) + M * (2 * c) := by
    rw [show M * (2 * c) = 2 * (M * c) by ring]; omega
  have e1 : n + M * c - w = (n - w) + M * c := by omega
  rw [e2, e1]
  have d2 : M ∣ (n - w) + M * (2 * c) ↔ M ∣ (n - w) := Nat.dvd_add_left (Dvd.intro _ rfl)
  have d1 : M ∣ (n - w) + M * c ↔ M ∣ (n - w) := Nat.dvd_add_left (Dvd.intro _ rfl)
  have q2 : ((n - w) + M * (2 * c)) / M = (n - w) / M + 2 * c := Nat.add_mul_div_left _ _ hM
  have q1 : ((n - w) + M * c) / M = (n - w) / M + c := Nat.add_mul_div_left _ _ hM
  have t2 : w ≤ n + 2 * (M * c) := by omega
  have t1 : w ≤ n + M * c := by omega
  simp only [d2, d1, q2, q1, t2, t1, hw, true_and]
  split_ifs <;> omega

theorem v_le_vtop (r b : ℕ) : (C.bas r b).v ≤ C.vtop r b := by
  unfold vtop; split_ifs <;> omega

theorem pcard_rec (hc : C.check = true) {r b n : ℕ} (hv : C.vtop r b < n) :
    C.pcard r b (n + 2 * C.L) + C.pcard r b n = 2 * C.pcard r b (n + C.L) := by
  have hvn : (C.bas r b).v < n := lt_of_le_of_lt (v_le_vtop r b) hv
  unfold pcard pcB
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0, if_pos h0, if_pos h0]
    split_ifs <;> omega
  rw [if_neg h0, if_neg h0, if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · rw [if_pos h2, if_pos h2, if_pos h2]
    obtain ⟨hT, hL⟩ := kind1_facts hc h0
    have hd : (C.reg r).lT ∣ C.L := Nat.dvd_of_mod_eq_zero hL
    have e2 : n + 2 * C.L - (C.bas r b).v = (n - (C.bas r b).v) + 2 * C.L := by omega
    have e1 : n + C.L - (C.bas r b).v = (n - (C.bas r b).v) + C.L := by omega
    rw [e2, e1]
    have d2 : (C.reg r).lT ∣ (n - (C.bas r b).v) + 2 * C.L ↔ (C.reg r).lT ∣ (n - (C.bas r b).v) :=
      Nat.dvd_add_left (Dvd.dvd.mul_left hd 2)
    have d1 : (C.reg r).lT ∣ (n - (C.bas r b).v) + C.L ↔ (C.reg r).lT ∣ (n - (C.bas r b).v) :=
      Nat.dvd_add_left hd
    have t2 : (C.bas r b).v ≤ n + 2 * C.L := by omega
    have t1 : (C.bas r b).v ≤ n + C.L := by omega
    have t0 : (C.bas r b).v ≤ n := by omega
    simp only [d2, d1, t2, t1, t0, true_and]
    split_ifs <;> omega
  rw [if_neg h2, if_neg h2, if_neg h2]
  obtain ⟨hT, hal, hbe, -, hL⟩ := kind2_facts hc h0 h2
  have hd : (C.reg r).al * (C.reg r).lT ∣ C.L := Nat.dvd_of_mod_eq_zero hL
  have hMp : 0 < (C.reg r).al * (C.reg r).lT := Nat.mul_pos hal hT
  have hk1 : ¬ (C.reg r).kind ≤ 1 := by omega
  unfold vtop at hv
  rw [if_neg hk1] at hv
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro ρ hρ
  rw [List.mem_range] at hρ
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro σ hσ
  rw [List.mem_range] at hσ
  apply gcnt_rec hMp hd
  have a1 : (C.reg r).lT * ρ ≤ (C.reg r).lT * ((C.reg r).al - 1) := Nat.mul_le_mul_left _ (by omega)
  have a2 : (C.reg r).lU * σ ≤ (C.reg r).lU * ((C.reg r).be - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem A_rec (hc : C.check = true) {V : ℕ}
    (hV : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.vtop r b ≤ V) {n : ℕ}
    (hn : V < n) : C.A (n + 2 * C.L) + C.A n = 2 * C.A (n + C.L) := by
  unfold A
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range] at hr
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro b hb
  rw [List.mem_range] at hb
  exact pcard_rec hc (lt_of_le_of_lt (hV r hr b hb) hn)

end Cfg

theorem zero_of_window {g : ℕ → ℤ} {L N : ℕ} (hL0 : 0 < L) (hrec : ∀ n, N ≤ n → g (n + 2 * L) + g n = 2 * g (n + L))
    (hw : ∀ n, N ≤ n → n < N + 2 * L → g n = 0) : ∀ n, N ≤ n → g n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n (N + 2 * L) with h | h
    · exact hw n hn h
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 * L := ⟨n - 2 * L, by omega⟩
      have h1 := hrec n' (by omega)
      rw [ih n' (by omega) (by omega), ih (n' + L) (by omega) (by omega)] at h1
      linarith

open PowerSeries in
noncomputable def polyOf : List ℤ → PowerSeries ℤ
  | [] => 0
  | c :: l => PowerSeries.C c + PowerSeries.X * polyOf l

def conv (a : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: l, 0 => c * a 0
  | c :: l, n + 1 => c * a (n + 1) + conv a l n

open PowerSeries in
theorem coeff_mul_polyOf (a : ℕ → ℤ) (l : List ℤ) (n : ℕ) :
    coeff n (mk a * polyOf l) = conv a l n := by
  induction l generalizing n with
  | nil => simp [polyOf, conv]
  | cons c l ih =>
    rw [polyOf, mul_add, mul_comm (mk a) (C c), mul_left_comm, map_add, coeff_C_mul, coeff_mk]
    cases n with
    | zero => simp [conv]
    | succ n => rw [coeff_succ_X_mul, ih]; simp [conv]

open PowerSeries in
theorem coeff_polyOf (l : List ℤ) (n : ℕ) : coeff n (polyOf l) = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp [polyOf]
  | cons c l ih =>
    cases n with
    | zero => simp [polyOf]
    | succ n => rw [polyOf, map_add, coeff_C, coeff_succ_X_mul, ih]; simp

open PowerSeries in
theorem gf_of_conv (a : ℕ → ℤ) (dl pl : List ℤ) (h : ∀ n, conv a dl n = pl.getD n 0) :
    mk a * polyOf dl = polyOf pl := by
  ext n
  rw [coeff_mul_polyOf, coeff_polyOf, h]

end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

def vbound (C : Cfg m) (V : ℕ) : Bool :=
  (List.range C.regs.length).all (fun r =>
    (List.range (C.reg r).bases.length).all (fun b => decide (C.vtop r b ≤ V)))

theorem vbound_spec {V : ℕ} (h : C.vbound V = true) :
    ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.vtop r b ≤ V := by
  intro r hr b hb
  have := all_range (all_range h hr) hb
  simpa using this

theorem lin_rec (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2) (n : ℕ) (hn : V ≤ n) :
    (cs.map fun p => p.1 * (C.A (n + 2 * C.L + p.2) : ℤ)).sum +
      (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum =
      2 * (cs.map fun p => p.1 * (C.A (n + C.L + p.2) : ℤ)).sum := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    have hp := hs p (List.mem_cons_self ..)
    have h2 := A_rec hc (vbound_spec hV) (n := n + p.2) (by omega)
    rw [show n + p.2 + 2 * C.L = n + 2 * C.L + p.2 by omega,
      show n + p.2 + C.L = n + C.L + p.2 by omega] at h2
    have h3 : (C.A (n + 2 * C.L + p.2) : ℤ) + C.A (n + p.2) = 2 * C.A (n + C.L + p.2) := by
      exact_mod_cast h2
    linear_combination h1 + p.1 * h3

theorem lin_zero (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2)
    (hw : ∀ n < V + 2 * C.L, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0) :
    ∀ n, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  have F := facts C hc
  intro n
  rcases Nat.lt_or_ge n (V + 2 * C.L) with h | h
  · exact hw n h
  · refine zero_of_window (g := fun n => (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum)
      (L := C.L) (N := V) F.Lpos (fun n hn => lin_rec hc hV cs hs n hn) (fun n _ h2 => hw n h2) n
      (by omega)

end Cfg
end GalCert

namespace GalCert

theorem conv_cs (a : ℕ → ℤ) (l : List ℤ) (k : ℕ) :
    conv a l (k + l.length) = ((List.range l.length).map fun i => l.getD i 0 * a (k + l.length - i)).sum := by
  induction l generalizing k with
  | nil => simp [conv]
  | cons c l ih =>
    rw [List.length_cons, show k + (l.length + 1) = (k + l.length) + 1 by omega, conv, ih,
      List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [List.getD_cons_zero, Nat.sub_zero, Function.comp_def, List.getD_cons_succ]
    congr 2
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    congr 2
    omega

def csOf (l : List ℤ) (M : ℕ) : List (ℤ × ℕ) := (List.range l.length).map fun i => (l.getD i 0, M - i)

theorem csOf_pos (l : List ℤ) (M : ℕ) (hM : l.length ≤ M) : ∀ p ∈ csOf l M, 1 ≤ p.2 := by
  intro p hp
  unfold csOf at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  simp only
  omega

namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem gf_from (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (a : ℕ → ℤ)
    (ha : ∀ n, 1 ≤ n → a n = C.A n) (dl pl : List ℤ) (M : ℕ) (hM : dl.length ≤ M)
    (hP : pl.length ≤ M)
    (hw : ∀ n < V + 2 * C.L, ((csOf dl M).map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0)
    (hsmall : ∀ n < M, conv a dl n = pl.getD n 0) :
    PowerSeries.mk a * polyOf dl = polyOf pl := by
  apply gf_of_conv
  intro n
  rcases Nat.lt_or_ge n M with h | h
  · exact hsmall n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + M := ⟨n - M, by omega⟩
    rw [List.getD_eq_default _ _ (by omega),
      show k + M = (k + (M - dl.length)) + dl.length by omega, conv_cs]
    have hz := lin_zero hc hV (csOf dl M) (csOf_pos dl M hM) hw k
    unfold csOf at hz
    rw [List.map_map] at hz
    refine Eq.trans ?_ hz
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    rw [ha _ (by omega), show k + (M - dl.length) + dl.length - i = k + (M - i) by omega]

end Cfg
end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem A_of_list {N : ℕ} {Av : List ℕ} (hAv : (List.range N).map C.Af = Av) {n : ℕ} (hn : n < N) :
    C.A n = Av.getD n 0 := by
  have h3 : n < ((List.range N).map C.Af).length := by simpa using hn
  rw [← hAv, ← Af_eq, List.getD_eq_getElem _ _ h3]
  simp

theorem window_of_list {N : ℕ} {Av : List ℕ} (hAv : (List.range N).map C.Af = Av) (cs : List (ℤ × ℕ))
    (W : ℕ) (hN : ∀ p ∈ cs, W + p.2 ≤ N)
    (hw : ∀ n < W, (cs.map fun p => p.1 * (Av.getD (n + p.2) 0 : ℤ)).sum = 0) :
    ∀ n < W, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  intro n hn
  refine Eq.trans ?_ (hw n hn)
  congr 1
  apply List.map_congr_left
  intro p hp
  have hlt : n + p.2 < N := by have := hN p hp; omega
  rw [A_of_list hAv hlt]

end Cfg
end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] (C : Cfg m)

end Cfg
end GalCert

namespace P315732
open OMA.S_oeis_a315732

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 10) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨0,0,0,4,[[.g 14 14],[.g 10 40],[.g 14 24],[.s 2],[.g 4 0]],[.s 2 2]⟩,
⟨0,0,1,4,[[.g 10 41],[.g 10 44],[.s 3],[.s 4],[.g 4 1]],[.s 3 2]⟩,
⟨0,0,2,3,[[.g 10 42],[.g 10 45],[.s 0],[.s 5],[.g 4 2]],[.f ⟨10,45,0,0,0,0,0,0,3⟩]⟩,
⟨0,0,3,3,[[.g 10 43],[.g 10 46],[.s 1],[.s 6],[.g 4 3]],[.f ⟨10,46,0,0,0,0,0,0,3⟩]⟩,
⟨0,0,4,5,[[.g 10 44],[.s 1],[.g 25 20],[.g 4 1],[.g 4 4],[.g 25 30]],[.s 1 3]⟩,
⟨0,0,5,2,[[.g 10 45],[.s 2],[.s 7],[.g 4 2],[.g 4 5],[.g 4 7]],[.s 7 3]⟩,
⟨0,0,6,2,[[.g 10 46],[.s 3],[.s 8],[.g 4 3],[.g 4 6],[.g 4 8]],[.s 8 3]⟩,
⟨0,0,7,1,[[.g 10 45],[.g 10 47],[.g 10 49],[.s 5],[.s 9],[.g 4 7]],[.s 9 1]⟩,
⟨0,0,8,1,[[.g 10 46],[.g 10 48],[.g 10 49],[.s 6],[.s 9],[.g 4 8]],[.s 9 2]⟩,
⟨0,0,9,0,[[.g 10 49],[.s 7],[.s 8],[.g 4 7],[.g 4 8],[.g 4 9]],[.g 0 0]⟩]⟩,
⟨1,-4,-1,0,0,[(1,-4,0),(-1,4,0),(-4,-1,17)],-4,-1,17,17,0,0,0,0,10,0,0,0,
[⟨-4,-1,0,14,[[.g 15 14,.f ⟨15,14,1,0,1,0,0,0,0⟩],[.g 32 40,.f ⟨32,40,0,0,0,1,0,1,0⟩],[.g 15 24,.f ⟨15,24,1,0,1,0,0,0,0⟩],[.s 2,.s 2],[.g 12 0,.f ⟨13,0,1,0,0,0,0,0,0⟩]],[.s 2 2,.s 2 2]⟩,
⟨-4,-1,1,8,[[.g 32 41,.f ⟨32,41,0,0,0,1,0,1,0⟩],[.g 32 44,.f ⟨32,44,0,0,0,1,0,1,0⟩],[.s 3,.s 3],[.s 4,.s 4],[.g 12 1,.f ⟨13,1,1,0,0,0,0,0,0⟩]],[.s 4 1,.s 4 1]⟩,
⟨-4,-1,2,13,[[.g 32 42,.f ⟨32,42,0,0,0,1,0,1,0⟩],[.g 32 45,.f ⟨32,45,0,0,0,1,0,1,0⟩],[.s 0,.s 0],[.s 5,.s 5],[.g 12 2,.f ⟨13,2,1,0,0,0,0,0,0⟩]],[.f ⟨32,45,0,0,0,0,0,0,3⟩,.f ⟨32,45,0,0,0,1,0,1,3⟩]⟩,
⟨-4,-1,3,9,[[.g 32 43,.f ⟨32,43,0,0,0,1,0,1,0⟩],[.g 32 46,.f ⟨32,46,0,0,0,1,0,1,0⟩],[.s 1,.s 1],[.s 6,.s 6],[.g 12 3,.f ⟨13,3,1,0,0,0,0,0,0⟩]],[.s 1 2,.s 1 2]⟩,
⟨-4,-1,4,7,[[.g 32 44,.f ⟨32,44,0,0,0,1,0,1,0⟩],[.s 1,.s 1],[.g 10 10,.f ⟨32,10,0,0,0,1,0,0,0⟩],[.g 12 1,.f ⟨13,1,1,0,0,0,0,0,0⟩],[.g 12 4,.f ⟨13,4,1,0,0,0,0,0,0⟩],[.g 10 20,.f ⟨32,20,0,0,0,1,0,0,0⟩]],[.g 12 4,.f ⟨13,4,1,0,0,0,0,0,0⟩]⟩,
⟨-4,-1,5,12,[[.g 32 45,.f ⟨32,45,0,0,0,1,0,1,0⟩],[.s 2,.s 2],[.s 7,.s 7],[.g 12 2,.f ⟨13,2,1,0,0,0,0,0,0⟩],[.g 12 5,.f ⟨13,5,1,0,0,0,0,0,0⟩],[.g 12 7,.f ⟨13,7,1,0,0,0,0,0,0⟩]],[.s 7 3,.s 7 3]⟩,
⟨-4,-1,6,9,[[.g 32 46,.f ⟨32,46,0,0,0,1,0,1,0⟩],[.s 3,.s 3],[.s 8,.s 8],[.g 12 3,.f ⟨13,3,1,0,0,0,0,0,0⟩],[.g 12 6,.f ⟨13,6,1,0,0,0,0,0,0⟩],[.g 12 8,.f ⟨13,8,1,0,0,0,0,0,0⟩]],[.f ⟨12,3,0,0,0,0,0,0,1⟩,.f ⟨13,3,1,0,0,0,0,0,1⟩]⟩,
⟨-4,-1,7,11,[[.g 32 45,.f ⟨32,45,0,0,0,1,0,1,0⟩],[.g 32 47,.f ⟨32,47,0,0,0,1,0,1,0⟩],[.g 32 49,.f ⟨32,49,0,0,0,1,0,1,0⟩],[.s 5,.s 5],[.s 9,.s 9],[.g 12 7,.f ⟨13,7,1,0,0,0,0,0,0⟩]],[.s 9 1,.s 9 1]⟩,
⟨-4,-1,8,10,[[.g 32 46,.f ⟨32,46,0,0,0,1,0,1,0⟩],[.g 32 48,.f ⟨32,48,0,0,0,1,0,1,0⟩],[.g 32 49,.f ⟨32,49,0,0,0,1,0,1,0⟩],[.s 6,.s 6],[.s 9,.s 9],[.g 12 8,.f ⟨13,8,1,0,0,0,0,0,0⟩]],[.s 6 2,.s 6 2]⟩,
⟨-4,-1,9,10,[[.g 32 49,.f ⟨32,49,0,0,0,1,0,1,0⟩],[.s 7,.s 7],[.s 8,.s 8],[.g 12 7,.f ⟨13,7,1,0,0,0,0,0,0⟩],[.g 12 8,.f ⟨13,8,1,0,0,0,0,0,0⟩],[.g 12 9,.f ⟨13,9,1,0,0,0,0,0,0⟩]],[.f ⟨12,8,0,0,0,0,0,0,2⟩,.f ⟨13,8,1,0,0,0,0,0,2⟩]⟩]⟩,
⟨0,0,0,0,0,[(1,4,0),(-1,-4,0),(4,-1,1),(-4,1,-17)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨4,-1,0,14,[[.g 14 74],[.g 14 80],[.g 14 94],[.s 2],[.g 16 0]],[.s 2 2]⟩,
⟨4,-1,1,7,[[.g 14 81],[.g 14 84],[.s 3],[.s 4],[.g 16 1]],[.f ⟨14,81,0,0,0,0,0,0,4⟩]⟩,
⟨4,-1,2,13,[[.g 14 82],[.g 14 85],[.s 0],[.s 5],[.g 16 2]],[.f ⟨14,85,0,0,0,0,0,0,3⟩]⟩,
⟨4,-1,3,8,[[.g 14 83],[.g 14 86],[.s 1],[.s 6],[.g 16 3]],[.f ⟨14,83,0,0,0,0,0,0,4⟩]⟩,
⟨4,-1,4,7,[[.g 14 84],[.s 1],[.g 4 30],[.g 16 1],[.g 16 4],[.g 4 40]],[.f ⟨14,84,0,0,0,0,0,0,4⟩]⟩,
⟨4,-1,5,12,[[.g 14 85],[.s 2],[.s 7],[.g 16 2],[.g 16 5],[.g 16 7]],[.s 7 3]⟩,
⟨4,-1,6,9,[[.g 14 86],[.s 3],[.s 8],[.g 16 3],[.g 16 6],[.g 16 8]],[.f ⟨14,86,0,0,0,0,0,0,4⟩]⟩,
⟨4,-1,7,11,[[.g 14 85],[.g 14 87],[.g 14 89],[.s 5],[.s 9],[.g 16 7]],[.f ⟨14,89,0,0,0,0,0,0,3⟩]⟩,
⟨4,-1,8,9,[[.g 14 86],[.g 14 88],[.g 14 89],[.s 6],[.s 9],[.g 16 8]],[.f ⟨14,86,0,0,0,0,0,0,5⟩]⟩,
⟨4,-1,9,10,[[.g 14 89],[.s 7],[.s 8],[.g 16 7],[.g 16 8],[.g 16 9]],[.s 8 4]⟩]⟩,
⟨1,8,-2,0,0,[(1,4,0),(-1,-4,0),(4,-1,34)],4,-1,34,34,0,0,0,0,20,0,0,0,
[⟨8,-2,0,24,[[.f ⟨14,14,0,0,1,0,0,0,0⟩,.f ⟨14,14,1,0,2,0,0,0,0⟩],[.g 14 130,.f ⟨14,130,1,0,1,0,0,0,0⟩],[.f ⟨14,24,0,0,1,0,0,0,0⟩,.f ⟨14,24,1,0,2,0,0,0,0⟩],[.s 2,.s 2],[.g 17 0,.f ⟨17,0,1,0,1,0,0,0,0⟩]],[.s 2 2,.s 2 2]⟩,
⟨8,-2,1,17,[[.g 14 131,.f ⟨14,131,1,0,1,0,0,0,0⟩],[.g 14 134,.f ⟨14,134,1,0,1,0,0,0,0⟩],[.s 3,.s 3],[.s 4,.s 4],[.g 17 1,.f ⟨17,1,1,0,1,0,0,0,0⟩]],[.f ⟨14,131,0,0,0,0,0,0,4⟩,.f ⟨14,131,1,0,1,0,0,0,4⟩]⟩,
⟨8,-2,2,23,[[.g 14 132,.f ⟨14,132,1,0,1,0,0,0,0⟩],[.g 14 135,.f ⟨14,135,1,0,1,0,0,0,0⟩],[.s 0,.s 0],[.s 5,.s 5],[.g 17 2,.f ⟨17,2,1,0,1,0,0,0,0⟩]],[.f ⟨14,135,0,0,0,0,0,0,3⟩,.f ⟨14,135,1,0,1,0,0,0,3⟩]⟩,
⟨8,-2,3,18,[[.g 14 133,.f ⟨14,133,1,0,1,0,0,0,0⟩],[.g 14 136,.f ⟨14,136,1,0,1,0,0,0,0⟩],[.s 1,.s 1],[.s 6,.s 6],[.g 17 3,.f ⟨17,3,1,0,1,0,0,0,0⟩]],[.f ⟨14,133,0,0,0,0,0,0,4⟩,.f ⟨14,133,1,0,1,0,0,0,4⟩]⟩,
⟨8,-2,4,17,[[.g 14 134,.f ⟨14,134,1,0,1,0,0,0,0⟩],[.s 1,.s 1],[.g 18 20,.f ⟨19,70,1,0,0,0,0,0,0⟩],[.g 17 1,.f ⟨17,1,1,0,1,0,0,0,0⟩],[.g 17 4,.f ⟨17,4,1,0,1,0,0,0,0⟩],[.g 18 30,.f ⟨19,80,1,0,0,0,0,0,0⟩]],[.f ⟨14,134,0,0,0,0,0,0,4⟩,.f ⟨14,134,1,0,1,0,0,0,4⟩]⟩,
⟨8,-2,5,22,[[.g 14 135,.f ⟨14,135,1,0,1,0,0,0,0⟩],[.s 2,.s 2],[.s 7,.s 7],[.g 17 2,.f ⟨17,2,1,0,1,0,0,0,0⟩],[.g 17 5,.f ⟨17,5,1,0,1,0,0,0,0⟩],[.g 17 7,.f ⟨17,7,1,0,1,0,0,0,0⟩]],[.s 7 3,.s 7 3]⟩,
⟨8,-2,6,19,[[.g 14 136,.f ⟨14,136,1,0,1,0,0,0,0⟩],[.s 3,.s 3],[.s 8,.s 8],[.g 17 3,.f ⟨17,3,1,0,1,0,0,0,0⟩],[.g 17 6,.f ⟨17,6,1,0,1,0,0,0,0⟩],[.g 17 8,.f ⟨17,8,1,0,1,0,0,0,0⟩]],[.f ⟨14,136,0,0,0,0,0,0,4⟩,.f ⟨14,136,1,0,1,0,0,0,4⟩]⟩,
⟨8,-2,7,21,[[.g 14 135,.f ⟨14,135,1,0,1,0,0,0,0⟩],[.g 14 137,.f ⟨14,137,1,0,1,0,0,0,0⟩],[.g 14 139,.f ⟨14,139,1,0,1,0,0,0,0⟩],[.s 5,.s 5],[.s 9,.s 9],[.g 17 7,.f ⟨17,7,1,0,1,0,0,0,0⟩]],[.f ⟨14,139,0,0,0,0,0,0,3⟩,.f ⟨14,139,1,0,1,0,0,0,3⟩]⟩,
⟨8,-2,8,19,[[.g 14 136,.f ⟨14,136,1,0,1,0,0,0,0⟩],[.g 14 138,.f ⟨14,138,1,0,1,0,0,0,0⟩],[.g 14 139,.f ⟨14,139,1,0,1,0,0,0,0⟩],[.s 6,.s 6],[.s 9,.s 9],[.g 17 8,.f ⟨17,8,1,0,1,0,0,0,0⟩]],[.f ⟨14,136,0,0,0,0,0,0,5⟩,.f ⟨14,136,1,0,1,0,0,0,5⟩]⟩,
⟨8,-2,9,20,[[.g 14 139,.f ⟨14,139,1,0,1,0,0,0,0⟩],[.s 7,.s 7],[.s 8,.s 8],[.g 17 7,.f ⟨17,7,1,0,1,0,0,0,0⟩],[.g 17 8,.f ⟨17,8,1,0,1,0,0,0,0⟩],[.g 17 9,.f ⟨17,9,1,0,1,0,0,0,0⟩]],[.s 8 4,.s 8 4]⟩,
⟨12,-3,0,34,[[.f ⟨14,74,0,0,1,0,0,0,0⟩,.f ⟨14,74,1,0,2,0,0,0,0⟩],[.f ⟨14,80,0,0,1,0,0,0,0⟩,.f ⟨14,80,1,0,2,0,0,0,0⟩],[.f ⟨14,94,0,0,1,0,0,0,0⟩,.f ⟨14,94,1,0,2,0,0,0,0⟩],[.s 12,.s 12],[.g 17 10,.f ⟨17,10,1,0,1,0,0,0,0⟩]],[.s 12 2,.s 12 2]⟩,
⟨12,-3,1,27,[[.f ⟨14,81,0,0,1,0,0,0,0⟩,.f ⟨14,81,1,0,2,0,0,0,0⟩],[.f ⟨14,84,0,0,1,0,0,0,0⟩,.f ⟨14,84,1,0,2,0,0,0,0⟩],[.s 13,.s 13],[.s 14,.s 14],[.g 17 11,.f ⟨17,11,1,0,1,0,0,0,0⟩]],[.f ⟨14,81,0,0,1,0,0,0,4⟩,.f ⟨14,81,1,0,2,0,0,0,4⟩]⟩,
⟨12,-3,2,33,[[.f ⟨14,82,0,0,1,0,0,0,0⟩,.f ⟨14,82,1,0,2,0,0,0,0⟩],[.f ⟨14,85,0,0,1,0,0,0,0⟩,.f ⟨14,85,1,0,2,0,0,0,0⟩],[.s 10,.s 10],[.s 15,.s 15],[.g 17 12,.f ⟨17,12,1,0,1,0,0,0,0⟩]],[.f ⟨14,85,0,0,1,0,0,0,3⟩,.f ⟨14,85,1,0,2,0,0,0,3⟩]⟩,
⟨12,-3,3,28,[[.f ⟨14,83,0,0,1,0,0,0,0⟩,.f ⟨14,83,1,0,2,0,0,0,0⟩],[.f ⟨14,86,0,0,1,0,0,0,0⟩,.f ⟨14,86,1,0,2,0,0,0,0⟩],[.s 11,.s 11],[.s 16,.s 16],[.g 17 13,.f ⟨17,13,1,0,1,0,0,0,0⟩]],[.f ⟨14,83,0,0,1,0,0,0,4⟩,.f ⟨14,83,1,0,2,0,0,0,4⟩]⟩,
⟨12,-3,4,27,[[.f ⟨14,84,0,0,1,0,0,0,0⟩,.f ⟨14,84,1,0,2,0,0,0,0⟩],[.s 11,.s 11],[.g 19 20,.f ⟨19,20,1,0,1,0,0,0,0⟩],[.g 17 11,.f ⟨17,11,1,0,1,0,0,0,0⟩],[.g 17 14,.f ⟨17,14,1,0,1,0,0,0,0⟩],[.g 19 30,.f ⟨19,30,1,0,1,0,0,0,0⟩]],[.f ⟨14,84,0,0,1,0,0,0,4⟩,.f ⟨14,84,1,0,2,0,0,0,4⟩]⟩,
⟨12,-3,5,32,[[.f ⟨14,85,0,0,1,0,0,0,0⟩,.f ⟨14,85,1,0,2,0,0,0,0⟩],[.s 12,.s 12],[.s 17,.s 17],[.g 17 12,.f ⟨17,12,1,0,1,0,0,0,0⟩],[.g 17 15,.f ⟨17,15,1,0,1,0,0,0,0⟩],[.g 17 17,.f ⟨17,17,1,0,1,0,0,0,0⟩]],[.s 17 3,.s 17 3]⟩,
⟨12,-3,6,29,[[.f ⟨14,86,0,0,1,0,0,0,0⟩,.f ⟨14,86,1,0,2,0,0,0,0⟩],[.s 13,.s 13],[.s 18,.s 18],[.g 17 13,.f ⟨17,13,1,0,1,0,0,0,0⟩],[.g 17 16,.f ⟨17,16,1,0,1,0,0,0,0⟩],[.g 17 18,.f ⟨17,18,1,0,1,0,0,0,0⟩]],[.f ⟨14,86,0,0,1,0,0,0,4⟩,.f ⟨14,86,1,0,2,0,0,0,4⟩]⟩,
⟨12,-3,7,31,[[.f ⟨14,85,0,0,1,0,0,0,0⟩,.f ⟨14,85,1,0,2,0,0,0,0⟩],[.f ⟨14,87,0,0,1,0,0,0,0⟩,.f ⟨14,87,1,0,2,0,0,0,0⟩],[.f ⟨14,89,0,0,1,0,0,0,0⟩,.f ⟨14,89,1,0,2,0,0,0,0⟩],[.s 15,.s 15],[.s 19,.s 19],[.g 17 17,.f ⟨17,17,1,0,1,0,0,0,0⟩]],[.f ⟨14,89,0,0,1,0,0,0,3⟩,.f ⟨14,89,1,0,2,0,0,0,3⟩]⟩,
⟨12,-3,8,29,[[.f ⟨14,86,0,0,1,0,0,0,0⟩,.f ⟨14,86,1,0,2,0,0,0,0⟩],[.f ⟨14,88,0,0,1,0,0,0,0⟩,.f ⟨14,88,1,0,2,0,0,0,0⟩],[.f ⟨14,89,0,0,1,0,0,0,0⟩,.f ⟨14,89,1,0,2,0,0,0,0⟩],[.s 16,.s 16],[.s 19,.s 19],[.g 17 18,.f ⟨17,18,1,0,1,0,0,0,0⟩]],[.f ⟨14,86,0,0,1,0,0,0,5⟩,.f ⟨14,86,1,0,2,0,0,0,5⟩]⟩,
⟨12,-3,9,30,[[.f ⟨14,89,0,0,1,0,0,0,0⟩,.f ⟨14,89,1,0,2,0,0,0,0⟩],[.s 17,.s 17],[.s 18,.s 18],[.g 17 17,.f ⟨17,17,1,0,1,0,0,0,0⟩],[.g 17 18,.f ⟨17,18,1,0,1,0,0,0,0⟩],[.g 17 19,.f ⟨17,19,1,0,1,0,0,0,0⟩]],[.s 18 4,.s 18 4]⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-5)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨1,0,0,4,[[.g 14 24],[.g 0 0],[.g 14 44],[.s 2],[.s 10]],[.s 2 2]⟩,
⟨1,0,1,4,[[.g 0 1],[.g 0 4],[.s 3],[.s 4],[.s 11]],[.s 3 2]⟩,
⟨1,0,2,3,[[.g 0 2],[.g 0 5],[.s 0],[.s 5],[.s 12]],[.f ⟨0,5,0,0,0,0,0,0,3⟩]⟩,
⟨1,0,3,3,[[.g 0 3],[.g 0 6],[.s 1],[.s 6],[.s 13]],[.f ⟨0,6,0,0,0,0,0,0,3⟩]⟩,
⟨1,0,4,5,[[.g 0 4],[.s 1],[.g 25 30],[.s 11],[.s 14],[.g 25 50]],[.s 1 3]⟩,
⟨1,0,5,2,[[.g 0 5],[.s 2],[.s 7],[.s 12],[.s 15],[.s 17]],[.s 7 3]⟩,
⟨1,0,6,2,[[.g 0 6],[.s 3],[.s 8],[.s 13],[.s 16],[.s 18]],[.s 8 3]⟩,
⟨1,0,7,1,[[.g 0 5],[.g 0 7],[.g 0 9],[.s 5],[.s 9],[.s 17]],[.f ⟨0,9,0,0,0,0,0,0,3⟩]⟩,
⟨1,0,8,1,[[.g 0 6],[.g 0 8],[.g 0 9],[.s 6],[.s 9],[.s 18]],[.f ⟨0,9,0,0,0,0,0,0,4⟩]⟩,
⟨1,0,9,1,[[.g 0 9],[.s 7],[.s 8],[.s 17],[.s 18],[.s 19]],[.f ⟨0,9,0,0,0,0,0,0,5⟩]⟩,
⟨2,0,0,4,[[.g 14 44],[.s 0],[.g 14 64],[.s 12],[.s 20]],[.s 12 2]⟩,
⟨2,0,1,4,[[.s 1],[.s 4],[.s 13],[.s 14],[.s 21]],[.s 13 2]⟩,
⟨2,0,2,3,[[.s 2],[.s 5],[.s 10],[.s 15],[.s 22]],[.s 5 3]⟩,
⟨2,0,3,3,[[.s 3],[.s 6],[.s 11],[.s 16],[.s 23]],[.s 6 3]⟩,
⟨2,0,4,5,[[.s 4],[.s 11],[.g 25 50],[.s 21],[.s 24],[.g 25 70]],[.s 11 3]⟩,
⟨2,0,5,3,[[.s 5],[.s 12],[.s 17],[.s 22],[.s 25],[.s 27]],[.s 5 4]⟩,
⟨2,0,6,3,[[.s 6],[.s 13],[.s 18],[.s 23],[.s 26],[.s 28]],[.s 6 4]⟩,
⟨2,0,7,2,[[.s 5],[.s 7],[.s 9],[.s 15],[.s 19],[.s 27]],[.s 7 5]⟩,
⟨2,0,8,2,[[.s 6],[.s 8],[.s 9],[.s 16],[.s 19],[.s 28]],[.s 8 5]⟩,
⟨2,0,9,2,[[.s 9],[.s 17],[.s 18],[.s 27],[.s 28],[.s 29]],[.s 9 5]⟩,
⟨3,0,0,5,[[.g 14 64],[.s 10],[.g 14 84],[.s 22],[.s 30]],[.s 10 4]⟩,
⟨3,0,1,5,[[.s 11],[.s 14],[.s 23],[.s 24],[.s 31]],[.s 11 4]⟩,
⟨3,0,2,4,[[.s 12],[.s 15],[.s 20],[.s 25],[.s 32]],[.s 12 4]⟩,
⟨3,0,3,4,[[.s 13],[.s 16],[.s 21],[.s 26],[.s 33]],[.s 13 4]⟩,
⟨3,0,4,6,[[.s 14],[.s 21],[.g 25 70],[.s 31],[.s 34],[.g 6 0]],[.s 14 4]⟩,
⟨3,0,5,4,[[.s 15],[.s 22],[.s 27],[.s 32],[.s 35],[.s 37]],[.s 15 4]⟩,
⟨3,0,6,4,[[.s 16],[.s 23],[.s 28],[.s 33],[.s 36],[.s 38]],[.s 16 4]⟩,
⟨3,0,7,3,[[.s 15],[.s 17],[.s 19],[.s 25],[.s 29],[.s 37]],[.s 17 5]⟩,
⟨3,0,8,3,[[.s 16],[.s 18],[.s 19],[.s 26],[.s 29],[.s 38]],[.s 18 5]⟩,
⟨3,0,9,3,[[.s 19],[.s 27],[.s 28],[.s 37],[.s 38],[.s 39]],[.s 19 5]⟩,
⟨4,0,0,6,[[.g 14 84],[.s 20],[.g 2 4],[.s 32],[.s 40]],[.s 20 4]⟩,
⟨4,0,1,6,[[.s 21],[.s 24],[.s 33],[.s 34],[.s 41]],[.s 21 4]⟩,
⟨4,0,2,5,[[.s 22],[.s 25],[.s 30],[.s 35],[.s 42]],[.s 22 4]⟩,
⟨4,0,3,5,[[.s 23],[.s 26],[.s 31],[.s 36],[.s 43]],[.s 23 4]⟩,
⟨4,0,4,7,[[.s 24],[.s 31],[.g 6 0],[.s 41],[.s 44],[.g 20 0]],[.s 24 4]⟩,
⟨4,0,5,5,[[.s 25],[.s 32],[.s 37],[.s 42],[.s 45],[.s 47]],[.s 25 4]⟩,
⟨4,0,6,5,[[.s 26],[.s 33],[.s 38],[.s 43],[.s 46],[.s 48]],[.s 26 4]⟩,
⟨4,0,7,4,[[.s 25],[.s 27],[.s 29],[.s 35],[.s 39],[.s 47]],[.s 27 5]⟩,
⟨4,0,8,4,[[.s 26],[.s 28],[.s 29],[.s 36],[.s 39],[.s 48]],[.s 28 5]⟩,
⟨4,0,9,4,[[.s 29],[.s 37],[.s 38],[.s 47],[.s 48],[.s 49]],[.s 29 5]⟩,
⟨5,0,0,7,[[.g 2 4],[.s 30],[.g 16 4],[.s 42],[.g 5 0]],[.s 30 4]⟩,
⟨5,0,1,7,[[.s 31],[.s 34],[.s 43],[.s 44],[.g 5 1]],[.s 31 4]⟩,
⟨5,0,2,6,[[.s 32],[.s 35],[.s 40],[.s 45],[.g 5 2]],[.s 32 4]⟩,
⟨5,0,3,6,[[.s 33],[.s 36],[.s 41],[.s 46],[.g 5 3]],[.s 33 4]⟩,
⟨5,0,4,8,[[.s 34],[.s 41],[.g 20 0],[.g 5 1],[.g 5 4],[.g 21 0]],[.s 34 4]⟩,
⟨5,0,5,6,[[.s 35],[.s 42],[.s 47],[.g 5 2],[.g 5 5],[.g 5 7]],[.s 35 4]⟩,
⟨5,0,6,6,[[.s 36],[.s 43],[.s 48],[.g 5 3],[.g 5 6],[.g 5 8]],[.s 36 4]⟩,
⟨5,0,7,5,[[.s 35],[.s 37],[.s 39],[.s 45],[.s 49],[.g 5 7]],[.s 37 5]⟩,
⟨5,0,8,5,[[.s 36],[.s 38],[.s 39],[.s 46],[.s 49],[.g 5 8]],[.s 38 5]⟩,
⟨5,0,9,5,[[.s 39],[.s 47],[.s 48],[.g 5 7],[.g 5 8],[.g 5 9]],[.s 39 5]⟩]⟩,
⟨1,5,0,0,0,[(0,1,0),(0,-1,0),(1,0,6)],1,0,6,5,0,0,0,0,5,0,0,0,
[⟨6,0,0,8,[[.g 16 4,.f ⟨18,44,1,0,0,0,0,0,0⟩],[.g 4 40,.s 40],[.g 18 4,.f ⟨18,4,1,0,1,0,0,0,0⟩],[.s 2,.s 2],[.s 10,.s 10]],[.f ⟨4,40,0,0,0,0,0,0,4⟩,.s 40 4]⟩,
⟨6,0,1,8,[[.g 4 41,.s 41],[.g 4 44,.s 44],[.s 3,.s 3],[.s 4,.s 4],[.s 11,.s 11]],[.f ⟨4,41,0,0,0,0,0,0,4⟩,.s 41 4]⟩,
⟨6,0,2,7,[[.g 4 42,.s 42],[.g 4 45,.s 45],[.s 0,.s 0],[.s 5,.s 5],[.s 12,.s 12]],[.f ⟨4,42,0,0,0,0,0,0,4⟩,.s 42 4]⟩,
⟨6,0,3,7,[[.g 4 43,.s 43],[.g 4 46,.s 46],[.s 1,.s 1],[.s 6,.s 6],[.s 13,.s 13]],[.f ⟨4,43,0,0,0,0,0,0,4⟩,.s 43 4]⟩,
⟨6,0,4,9,[[.g 4 44,.s 44],[.s 1,.s 1],[.g 21 0,.f ⟨21,0,1,0,1,0,0,0,0⟩],[.s 11,.s 11],[.s 14,.s 14],[.g 21 10,.f ⟨21,10,1,0,1,0,0,0,0⟩]],[.f ⟨4,44,0,0,0,0,0,0,4⟩,.s 44 4]⟩,
⟨6,0,5,7,[[.g 4 45,.s 45],[.s 2,.s 2],[.s 7,.s 7],[.s 12,.s 12],[.s 15,.s 15],[.s 17,.s 17]],[.f ⟨4,45,0,0,0,0,0,0,4⟩,.s 45 4]⟩,
⟨6,0,6,7,[[.g 4 46,.s 46],[.s 3,.s 3],[.s 8,.s 8],[.s 13,.s 13],[.s 16,.s 16],[.s 18,.s 18]],[.f ⟨4,46,0,0,0,0,0,0,4⟩,.s 46 4]⟩,
⟨6,0,7,6,[[.g 4 45,.s 45],[.g 4 47,.s 47],[.g 4 49,.s 49],[.s 5,.s 5],[.s 9,.s 9],[.s 17,.s 17]],[.f ⟨4,47,0,0,0,0,0,0,5⟩,.s 47 5]⟩,
⟨6,0,8,6,[[.g 4 46,.s 46],[.g 4 48,.s 48],[.g 4 49,.s 49],[.s 6,.s 6],[.s 9,.s 9],[.s 18,.s 18]],[.f ⟨4,48,0,0,0,0,0,0,5⟩,.s 48 5]⟩,
⟨6,0,9,6,[[.g 4 49,.s 49],[.s 7,.s 7],[.s 8,.s 8],[.s 17,.s 17],[.s 18,.s 18],[.s 19,.s 19]],[.f ⟨4,49,0,0,0,0,0,0,5⟩,.s 49 5]⟩,
⟨7,0,0,9,[[.g 18 4,.f ⟨18,4,1,0,1,0,0,0,0⟩],[.s 0,.s 0],[.g 18 14,.f ⟨18,14,1,0,1,0,0,0,0⟩],[.s 12,.s 12],[.s 20,.s 20]],[.s 0 4,.s 0 4]⟩,
⟨7,0,1,9,[[.s 1,.s 1],[.s 4,.s 4],[.s 13,.s 13],[.s 14,.s 14],[.s 21,.s 21]],[.s 1 4,.s 1 4]⟩,
⟨7,0,2,8,[[.s 2,.s 2],[.s 5,.s 5],[.s 10,.s 10],[.s 15,.s 15],[.s 22,.s 22]],[.s 2 4,.s 2 4]⟩,
⟨7,0,3,8,[[.s 3,.s 3],[.s 6,.s 6],[.s 11,.s 11],[.s 16,.s 16],[.s 23,.s 23]],[.s 3 4,.s 3 4]⟩,
⟨7,0,4,10,[[.s 4,.s 4],[.s 11,.s 11],[.g 21 10,.f ⟨21,10,1,0,1,0,0,0,0⟩],[.s 21,.s 21],[.s 24,.s 24],[.g 21 20,.f ⟨21,20,1,0,1,0,0,0,0⟩]],[.s 4 4,.s 4 4]⟩,
⟨7,0,5,8,[[.s 5,.s 5],[.s 12,.s 12],[.s 17,.s 17],[.s 22,.s 22],[.s 25,.s 25],[.s 27,.s 27]],[.s 5 4,.s 5 4]⟩,
⟨7,0,6,8,[[.s 6,.s 6],[.s 13,.s 13],[.s 18,.s 18],[.s 23,.s 23],[.s 26,.s 26],[.s 28,.s 28]],[.s 6 4,.s 6 4]⟩,
⟨7,0,7,7,[[.s 5,.s 5],[.s 7,.s 7],[.s 9,.s 9],[.s 15,.s 15],[.s 19,.s 19],[.s 27,.s 27]],[.s 7 5,.s 7 5]⟩,
⟨7,0,8,7,[[.s 6,.s 6],[.s 8,.s 8],[.s 9,.s 9],[.s 16,.s 16],[.s 19,.s 19],[.s 28,.s 28]],[.s 8 5,.s 8 5]⟩,
⟨7,0,9,7,[[.s 9,.s 9],[.s 17,.s 17],[.s 18,.s 18],[.s 27,.s 27],[.s 28,.s 28],[.s 29,.s 29]],[.s 9 5,.s 9 5]⟩,
⟨8,0,0,10,[[.g 18 14,.f ⟨18,14,1,0,1,0,0,0,0⟩],[.s 10,.s 10],[.g 18 24,.f ⟨18,24,1,0,1,0,0,0,0⟩],[.s 22,.s 22],[.s 30,.s 30]],[.s 10 4,.s 10 4]⟩,
⟨8,0,1,10,[[.s 11,.s 11],[.s 14,.s 14],[.s 23,.s 23],[.s 24,.s 24],[.s 31,.s 31]],[.s 11 4,.s 11 4]⟩,
⟨8,0,2,9,[[.s 12,.s 12],[.s 15,.s 15],[.s 20,.s 20],[.s 25,.s 25],[.s 32,.s 32]],[.s 12 4,.s 12 4]⟩,
⟨8,0,3,9,[[.s 13,.s 13],[.s 16,.s 16],[.s 21,.s 21],[.s 26,.s 26],[.s 33,.s 33]],[.s 13 4,.s 13 4]⟩,
⟨8,0,4,11,[[.s 14,.s 14],[.s 21,.s 21],[.g 21 20,.f ⟨21,20,1,0,1,0,0,0,0⟩],[.s 31,.s 31],[.s 34,.s 34],[.g 21 30,.f ⟨21,30,1,0,1,0,0,0,0⟩]],[.s 14 4,.s 14 4]⟩,
⟨8,0,5,9,[[.s 15,.s 15],[.s 22,.s 22],[.s 27,.s 27],[.s 32,.s 32],[.s 35,.s 35],[.s 37,.s 37]],[.s 15 4,.s 15 4]⟩,
⟨8,0,6,9,[[.s 16,.s 16],[.s 23,.s 23],[.s 28,.s 28],[.s 33,.s 33],[.s 36,.s 36],[.s 38,.s 38]],[.s 16 4,.s 16 4]⟩,
⟨8,0,7,8,[[.s 15,.s 15],[.s 17,.s 17],[.s 19,.s 19],[.s 25,.s 25],[.s 29,.s 29],[.s 37,.s 37]],[.s 17 5,.s 17 5]⟩,
⟨8,0,8,8,[[.s 16,.s 16],[.s 18,.s 18],[.s 19,.s 19],[.s 26,.s 26],[.s 29,.s 29],[.s 38,.s 38]],[.s 18 5,.s 18 5]⟩,
⟨8,0,9,8,[[.s 19,.s 19],[.s 27,.s 27],[.s 28,.s 28],[.s 37,.s 37],[.s 38,.s 38],[.s 39,.s 39]],[.s 19 5,.s 19 5]⟩,
⟨9,0,0,11,[[.g 18 24,.f ⟨18,24,1,0,1,0,0,0,0⟩],[.s 20,.s 20],[.g 18 34,.f ⟨18,34,1,0,1,0,0,0,0⟩],[.s 32,.s 32],[.s 40,.s 40]],[.s 20 4,.s 20 4]⟩,
⟨9,0,1,11,[[.s 21,.s 21],[.s 24,.s 24],[.s 33,.s 33],[.s 34,.s 34],[.s 41,.s 41]],[.s 21 4,.s 21 4]⟩,
⟨9,0,2,10,[[.s 22,.s 22],[.s 25,.s 25],[.s 30,.s 30],[.s 35,.s 35],[.s 42,.s 42]],[.s 22 4,.s 22 4]⟩,
⟨9,0,3,10,[[.s 23,.s 23],[.s 26,.s 26],[.s 31,.s 31],[.s 36,.s 36],[.s 43,.s 43]],[.s 23 4,.s 23 4]⟩,
⟨9,0,4,12,[[.s 24,.s 24],[.s 31,.s 31],[.g 21 30,.f ⟨21,30,1,0,1,0,0,0,0⟩],[.s 41,.s 41],[.s 44,.s 44],[.g 21 40,.f ⟨21,40,1,0,1,0,0,0,0⟩]],[.s 24 4,.s 24 4]⟩,
⟨9,0,5,10,[[.s 25,.s 25],[.s 32,.s 32],[.s 37,.s 37],[.s 42,.s 42],[.s 45,.s 45],[.s 47,.s 47]],[.s 25 4,.s 25 4]⟩,
⟨9,0,6,10,[[.s 26,.s 26],[.s 33,.s 33],[.s 38,.s 38],[.s 43,.s 43],[.s 46,.s 46],[.s 48,.s 48]],[.s 26 4,.s 26 4]⟩,
⟨9,0,7,9,[[.s 25,.s 25],[.s 27,.s 27],[.s 29,.s 29],[.s 35,.s 35],[.s 39,.s 39],[.s 47,.s 47]],[.s 27 5,.s 27 5]⟩,
⟨9,0,8,9,[[.s 26,.s 26],[.s 28,.s 28],[.s 29,.s 29],[.s 36,.s 36],[.s 39,.s 39],[.s 48,.s 48]],[.s 28 5,.s 28 5]⟩,
⟨9,0,9,9,[[.s 29,.s 29],[.s 37,.s 37],[.s 38,.s 38],[.s 47,.s 47],[.s 48,.s 48],[.s 49,.s 49]],[.s 29 5,.s 29 5]⟩,
⟨10,0,0,12,[[.g 18 34,.f ⟨18,34,1,0,1,0,0,0,0⟩],[.s 30,.s 30],[.g 18 44,.f ⟨18,44,1,0,1,0,0,0,0⟩],[.s 42,.s 42],[.s 0,.s 0]],[.s 30 4,.s 30 4]⟩,
⟨10,0,1,12,[[.s 31,.s 31],[.s 34,.s 34],[.s 43,.s 43],[.s 44,.s 44],[.s 1,.s 1]],[.s 31 4,.s 31 4]⟩,
⟨10,0,2,11,[[.s 32,.s 32],[.s 35,.s 35],[.s 40,.s 40],[.s 45,.s 45],[.s 2,.s 2]],[.s 32 4,.s 32 4]⟩,
⟨10,0,3,11,[[.s 33,.s 33],[.s 36,.s 36],[.s 41,.s 41],[.s 46,.s 46],[.s 3,.s 3]],[.s 33 4,.s 33 4]⟩,
⟨10,0,4,13,[[.s 34,.s 34],[.s 41,.s 41],[.g 21 40,.f ⟨21,40,1,0,1,0,0,0,0⟩],[.s 1,.s 1],[.s 4,.s 4],[.f ⟨21,0,0,0,1,0,0,0,0⟩,.f ⟨21,0,1,0,2,0,0,0,0⟩]],[.s 34 4,.s 34 4]⟩,
⟨10,0,5,11,[[.s 35,.s 35],[.s 42,.s 42],[.s 47,.s 47],[.s 2,.s 2],[.s 5,.s 5],[.s 7,.s 7]],[.s 35 4,.s 35 4]⟩,
⟨10,0,6,11,[[.s 36,.s 36],[.s 43,.s 43],[.s 48,.s 48],[.s 3,.s 3],[.s 6,.s 6],[.s 8,.s 8]],[.s 36 4,.s 36 4]⟩,
⟨10,0,7,10,[[.s 35,.s 35],[.s 37,.s 37],[.s 39,.s 39],[.s 45,.s 45],[.s 49,.s 49],[.s 7,.s 7]],[.s 37 5,.s 37 5]⟩,
⟨10,0,8,10,[[.s 36,.s 36],[.s 38,.s 38],[.s 39,.s 39],[.s 46,.s 46],[.s 49,.s 49],[.s 8,.s 8]],[.s 38 5,.s 38 5]⟩,
⟨10,0,9,10,[[.s 39,.s 39],[.s 47,.s 47],[.s 48,.s 48],[.s 7,.s 7],[.s 8,.s 8],[.s 9,.s 9]],[.s 39 5,.s 39 5]⟩]⟩,
⟨0,0,0,0,0,[(-1,4,0),(1,-4,0),(4,1,1),(-4,-1,-17)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨4,1,0,7,[[.g 4 24],[.g 25 70],[.g 4 34],[.s 2],[.g 20 0]],[.f ⟨4,24,0,0,0,0,0,0,5⟩]⟩,
⟨4,1,1,14,[[.g 25 71],[.g 25 74],[.s 3],[.s 4],[.g 20 1]],[.s 3 2]⟩,
⟨4,1,2,8,[[.g 25 72],[.g 25 75],[.s 0],[.s 5],[.g 20 2]],[.f ⟨25,72,0,0,0,0,0,0,4⟩]⟩,
⟨4,1,3,13,[[.g 25 73],[.g 25 76],[.s 1],[.s 6],[.g 20 3]],[.f ⟨25,76,0,0,0,0,0,0,3⟩]⟩,
⟨4,1,4,15,[[.g 25 74],[.s 1],[.g 25 90],[.g 20 1],[.g 20 4],[.g 25 100]],[.s 1 3]⟩,
⟨4,1,5,9,[[.g 25 75],[.s 2],[.s 7],[.g 20 2],[.g 20 5],[.g 20 7]],[.f ⟨25,75,0,0,0,0,0,0,4⟩]⟩,
⟨4,1,6,12,[[.g 25 76],[.s 3],[.s 8],[.g 20 3],[.g 20 6],[.g 20 8]],[.s 8 3]⟩,
⟨4,1,7,9,[[.g 25 75],[.g 25 77],[.g 25 79],[.s 5],[.s 9],[.g 20 7]],[.f ⟨25,75,0,0,0,0,0,0,5⟩]⟩,
⟨4,1,8,11,[[.g 25 76],[.g 25 78],[.g 25 79],[.s 6],[.s 9],[.g 20 8]],[.f ⟨25,79,0,0,0,0,0,0,4⟩]⟩,
⟨4,1,9,10,[[.g 25 79],[.s 7],[.s 8],[.g 20 7],[.g 20 8],[.g 20 9]],[.s 7 4]⟩]⟩,
⟨1,8,2,0,0,[(-1,4,0),(1,-4,0),(4,1,34)],4,1,34,34,0,0,0,0,20,0,0,0,
[⟨8,2,0,17,[[.g 21 14,.f ⟨23,64,0,0,0,1,0,0,0⟩],[.g 25 130,.f ⟨25,130,1,0,1,0,0,0,0⟩],[.g 21 24,.f ⟨23,74,0,0,0,1,0,0,0⟩],[.s 2,.s 2],[.g 22 0,.f ⟨22,0,1,0,1,0,0,0,0⟩]],[.f ⟨21,14,0,0,0,0,0,0,5⟩,.f ⟨23,64,0,0,0,1,0,0,5⟩]⟩,
⟨8,2,1,24,[[.g 25 131,.f ⟨25,131,1,0,1,0,0,0,0⟩],[.g 25 134,.f ⟨25,134,1,0,1,0,0,0,0⟩],[.s 3,.s 3],[.s 4,.s 4],[.g 22 1,.f ⟨22,1,1,0,1,0,0,0,0⟩]],[.s 3 2,.s 3 2]⟩,
⟨8,2,2,18,[[.g 25 132,.f ⟨25,132,1,0,1,0,0,0,0⟩],[.g 25 135,.f ⟨25,135,1,0,1,0,0,0,0⟩],[.s 0,.s 0],[.s 5,.s 5],[.g 22 2,.f ⟨22,2,1,0,1,0,0,0,0⟩]],[.f ⟨25,132,0,0,0,0,0,0,4⟩,.f ⟨25,132,1,0,1,0,0,0,4⟩]⟩,
⟨8,2,3,23,[[.g 25 133,.f ⟨25,133,1,0,1,0,0,0,0⟩],[.g 25 136,.f ⟨25,136,1,0,1,0,0,0,0⟩],[.s 1,.s 1],[.s 6,.s 6],[.g 22 3,.f ⟨22,3,1,0,1,0,0,0,0⟩]],[.f ⟨25,136,0,0,0,0,0,0,3⟩,.f ⟨25,136,1,0,1,0,0,0,3⟩]⟩,
⟨8,2,4,25,[[.g 25 134,.f ⟨25,134,1,0,1,0,0,0,0⟩],[.s 1,.s 1],[.f ⟨25,20,0,0,1,0,0,0,0⟩,.f ⟨25,20,1,0,2,0,0,0,0⟩],[.g 22 1,.f ⟨22,1,1,0,1,0,0,0,0⟩],[.g 22 4,.f ⟨22,4,1,0,1,0,0,0,0⟩],[.f ⟨25,30,0,0,1,0,0,0,0⟩,.f ⟨25,30,1,0,2,0,0,0,0⟩]],[.s 1 3,.s 1 3]⟩,
⟨8,2,5,19,[[.g 25 135,.f ⟨25,135,1,0,1,0,0,0,0⟩],[.s 2,.s 2],[.s 7,.s 7],[.g 22 2,.f ⟨22,2,1,0,1,0,0,0,0⟩],[.g 22 5,.f ⟨22,5,1,0,1,0,0,0,0⟩],[.g 22 7,.f ⟨22,7,1,0,1,0,0,0,0⟩]],[.f ⟨25,135,0,0,0,0,0,0,4⟩,.f ⟨25,135,1,0,1,0,0,0,4⟩]⟩,
⟨8,2,6,22,[[.g 25 136,.f ⟨25,136,1,0,1,0,0,0,0⟩],[.s 3,.s 3],[.s 8,.s 8],[.g 22 3,.f ⟨22,3,1,0,1,0,0,0,0⟩],[.g 22 6,.f ⟨22,6,1,0,1,0,0,0,0⟩],[.g 22 8,.f ⟨22,8,1,0,1,0,0,0,0⟩]],[.s 8 3,.s 8 3]⟩,
⟨8,2,7,19,[[.g 25 135,.f ⟨25,135,1,0,1,0,0,0,0⟩],[.g 25 137,.f ⟨25,137,1,0,1,0,0,0,0⟩],[.g 25 139,.f ⟨25,139,1,0,1,0,0,0,0⟩],[.s 5,.s 5],[.s 9,.s 9],[.g 22 7,.f ⟨22,7,1,0,1,0,0,0,0⟩]],[.f ⟨25,135,0,0,0,0,0,0,5⟩,.f ⟨25,135,1,0,1,0,0,0,5⟩]⟩,
⟨8,2,8,21,[[.g 25 136,.f ⟨25,136,1,0,1,0,0,0,0⟩],[.g 25 138,.f ⟨25,138,1,0,1,0,0,0,0⟩],[.g 25 139,.f ⟨25,139,1,0,1,0,0,0,0⟩],[.s 6,.s 6],[.s 9,.s 9],[.g 22 8,.f ⟨22,8,1,0,1,0,0,0,0⟩]],[.f ⟨25,139,0,0,0,0,0,0,4⟩,.f ⟨25,139,1,0,1,0,0,0,4⟩]⟩,
⟨8,2,9,20,[[.g 25 139,.f ⟨25,139,1,0,1,0,0,0,0⟩],[.s 7,.s 7],[.s 8,.s 8],[.g 22 7,.f ⟨22,7,1,0,1,0,0,0,0⟩],[.g 22 8,.f ⟨22,8,1,0,1,0,0,0,0⟩],[.g 22 9,.f ⟨22,9,1,0,1,0,0,0,0⟩]],[.s 7 4,.s 7 4]⟩,
⟨12,3,0,27,[[.g 23 14,.f ⟨23,14,0,0,0,1,0,1,0⟩],[.f ⟨25,70,0,0,1,0,0,0,0⟩,.f ⟨25,70,1,0,2,0,0,0,0⟩],[.g 23 24,.f ⟨23,24,0,0,0,1,0,1,0⟩],[.s 12,.s 12],[.g 22 10,.f ⟨22,10,1,0,1,0,0,0,0⟩]],[.f ⟨23,14,0,0,0,0,0,0,5⟩,.f ⟨23,14,0,0,0,1,0,1,5⟩]⟩,
⟨12,3,1,34,[[.f ⟨25,71,0,0,1,0,0,0,0⟩,.f ⟨25,71,1,0,2,0,0,0,0⟩],[.f ⟨25,74,0,0,1,0,0,0,0⟩,.f ⟨25,74,1,0,2,0,0,0,0⟩],[.s 13,.s 13],[.s 14,.s 14],[.g 22 11,.f ⟨22,11,1,0,1,0,0,0,0⟩]],[.s 13 2,.s 13 2]⟩,
⟨12,3,2,28,[[.f ⟨25,72,0,0,1,0,0,0,0⟩,.f ⟨25,72,1,0,2,0,0,0,0⟩],[.f ⟨25,75,0,0,1,0,0,0,0⟩,.f ⟨25,75,1,0,2,0,0,0,0⟩],[.s 10,.s 10],[.s 15,.s 15],[.g 22 12,.f ⟨22,12,1,0,1,0,0,0,0⟩]],[.f ⟨25,72,0,0,1,0,0,0,4⟩,.f ⟨25,72,1,0,2,0,0,0,4⟩]⟩,
⟨12,3,3,33,[[.f ⟨25,73,0,0,1,0,0,0,0⟩,.f ⟨25,73,1,0,2,0,0,0,0⟩],[.f ⟨25,76,0,0,1,0,0,0,0⟩,.f ⟨25,76,1,0,2,0,0,0,0⟩],[.s 11,.s 11],[.s 16,.s 16],[.g 22 13,.f ⟨22,13,1,0,1,0,0,0,0⟩]],[.f ⟨25,76,0,0,1,0,0,0,3⟩,.f ⟨25,76,1,0,2,0,0,0,3⟩]⟩,
⟨12,3,4,35,[[.f ⟨25,74,0,0,1,0,0,0,0⟩,.f ⟨25,74,1,0,2,0,0,0,0⟩],[.s 11,.s 11],[.f ⟨25,90,0,0,1,0,0,0,0⟩,.f ⟨25,90,1,0,2,0,0,0,0⟩],[.g 22 11,.f ⟨22,11,1,0,1,0,0,0,0⟩],[.g 22 14,.f ⟨22,14,1,0,1,0,0,0,0⟩],[.f ⟨25,100,0,0,1,0,0,0,0⟩,.f ⟨25,100,1,0,2,0,0,0,0⟩]],[.s 11 3,.s 11 3]⟩,
⟨12,3,5,29,[[.f ⟨25,75,0,0,1,0,0,0,0⟩,.f ⟨25,75,1,0,2,0,0,0,0⟩],[.s 12,.s 12],[.s 17,.s 17],[.g 22 12,.f ⟨22,12,1,0,1,0,0,0,0⟩],[.g 22 15,.f ⟨22,15,1,0,1,0,0,0,0⟩],[.g 22 17,.f ⟨22,17,1,0,1,0,0,0,0⟩]],[.f ⟨25,75,0,0,1,0,0,0,4⟩,.f ⟨25,75,1,0,2,0,0,0,4⟩]⟩,
⟨12,3,6,32,[[.f ⟨25,76,0,0,1,0,0,0,0⟩,.f ⟨25,76,1,0,2,0,0,0,0⟩],[.s 13,.s 13],[.s 18,.s 18],[.g 22 13,.f ⟨22,13,1,0,1,0,0,0,0⟩],[.g 22 16,.f ⟨22,16,1,0,1,0,0,0,0⟩],[.g 22 18,.f ⟨22,18,1,0,1,0,0,0,0⟩]],[.s 18 3,.s 18 3]⟩,
⟨12,3,7,29,[[.f ⟨25,75,0,0,1,0,0,0,0⟩,.f ⟨25,75,1,0,2,0,0,0,0⟩],[.f ⟨25,77,0,0,1,0,0,0,0⟩,.f ⟨25,77,1,0,2,0,0,0,0⟩],[.f ⟨25,79,0,0,1,0,0,0,0⟩,.f ⟨25,79,1,0,2,0,0,0,0⟩],[.s 15,.s 15],[.s 19,.s 19],[.g 22 17,.f ⟨22,17,1,0,1,0,0,0,0⟩]],[.f ⟨25,75,0,0,1,0,0,0,5⟩,.f ⟨25,75,1,0,2,0,0,0,5⟩]⟩,
⟨12,3,8,31,[[.f ⟨25,76,0,0,1,0,0,0,0⟩,.f ⟨25,76,1,0,2,0,0,0,0⟩],[.f ⟨25,78,0,0,1,0,0,0,0⟩,.f ⟨25,78,1,0,2,0,0,0,0⟩],[.f ⟨25,79,0,0,1,0,0,0,0⟩,.f ⟨25,79,1,0,2,0,0,0,0⟩],[.s 16,.s 16],[.s 19,.s 19],[.g 22 18,.f ⟨22,18,1,0,1,0,0,0,0⟩]],[.f ⟨25,79,0,0,1,0,0,0,4⟩,.f ⟨25,79,1,0,2,0,0,0,4⟩]⟩,
⟨12,3,9,30,[[.f ⟨25,79,0,0,1,0,0,0,0⟩,.f ⟨25,79,1,0,2,0,0,0,0⟩],[.s 17,.s 17],[.s 18,.s 18],[.g 22 17,.f ⟨22,17,1,0,1,0,0,0,0⟩],[.g 22 18,.f ⟨22,18,1,0,1,0,0,0,0⟩],[.g 22 19,.f ⟨22,19,1,0,1,0,0,0,0⟩]],[.s 17 4,.s 17 4]⟩]⟩,
⟨0,0,0,0,0,[(-1,-4,0),(1,4,0),(-4,1,1),(4,-1,-17)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-4,1,0,8,[[.g 10 4],[.g 28 0],[.g 10 14],[.s 2],[.g 24 0]],[.f ⟨10,14,0,0,0,0,0,0,2⟩]⟩,
⟨-4,1,1,14,[[.g 28 1],[.g 28 4],[.s 3],[.s 4],[.g 24 1]],[.s 3 2]⟩,
⟨-4,1,2,9,[[.g 28 2],[.g 28 5],[.s 0],[.s 5],[.g 24 2]],[.s 0 3]⟩,
⟨-4,1,3,13,[[.g 28 3],[.g 28 6],[.s 1],[.s 6],[.g 24 3]],[.f ⟨28,6,0,0,0,0,0,0,3⟩]⟩,
⟨-4,1,4,15,[[.g 28 4],[.s 1],[.g 27 20],[.g 24 1],[.g 24 4],[.g 27 30]],[.s 1 3]⟩,
⟨-4,1,5,9,[[.g 28 5],[.s 2],[.s 7],[.g 24 2],[.g 24 5],[.g 24 7]],[.f ⟨24,2,0,0,0,0,0,0,1⟩]⟩,
⟨-4,1,6,12,[[.g 28 6],[.s 3],[.s 8],[.g 24 3],[.g 24 6],[.g 24 8]],[.s 8 3]⟩,
⟨-4,1,7,10,[[.g 28 5],[.g 28 7],[.g 28 9],[.s 5],[.s 9],[.g 24 7]],[.s 5 2]⟩,
⟨-4,1,8,11,[[.g 28 6],[.g 28 8],[.g 28 9],[.s 6],[.s 9],[.g 24 8]],[.s 9 2]⟩,
⟨-4,1,9,10,[[.g 28 9],[.s 7],[.s 8],[.g 24 7],[.g 24 8],[.g 24 9]],[.f ⟨24,7,0,0,0,0,0,0,2⟩]⟩]⟩,
⟨1,-4,1,0,0,[(-1,-4,0),(1,4,0),(-4,1,34)],-4,1,34,17,0,0,0,0,10,0,0,0,
[⟨-8,2,0,18,[[.g 30 14,.f ⟨31,14,1,0,0,0,0,0,0⟩],[.g 29 0,.f ⟨29,0,1,0,1,0,0,0,0⟩],[.g 30 24,.f ⟨31,24,1,0,0,0,0,0,0⟩],[.s 2,.s 2],[.g 26 0,.f ⟨26,0,1,0,1,0,0,0,0⟩]],[.f ⟨30,24,0,0,0,0,0,0,2⟩,.f ⟨31,24,1,0,0,0,0,0,2⟩]⟩,
⟨-8,2,1,24,[[.g 29 1,.f ⟨29,1,1,0,1,0,0,0,0⟩],[.g 29 4,.f ⟨29,4,1,0,1,0,0,0,0⟩],[.s 3,.s 3],[.s 4,.s 4],[.g 26 1,.f ⟨26,1,1,0,1,0,0,0,0⟩]],[.s 3 2,.s 3 2]⟩,
⟨-8,2,2,19,[[.g 29 2,.f ⟨29,2,1,0,1,0,0,0,0⟩],[.g 29 5,.f ⟨29,5,1,0,1,0,0,0,0⟩],[.s 0,.s 0],[.s 5,.s 5],[.g 26 2,.f ⟨26,2,1,0,1,0,0,0,0⟩]],[.s 0 3,.s 0 3]⟩,
⟨-8,2,3,23,[[.g 29 3,.f ⟨29,3,1,0,1,0,0,0,0⟩],[.g 29 6,.f ⟨29,6,1,0,1,0,0,0,0⟩],[.s 1,.s 1],[.s 6,.s 6],[.g 26 3,.f ⟨26,3,1,0,1,0,0,0,0⟩]],[.f ⟨29,6,0,0,0,0,0,0,3⟩,.f ⟨29,6,1,0,1,0,0,0,3⟩]⟩,
⟨-8,2,4,25,[[.g 29 4,.f ⟨29,4,1,0,1,0,0,0,0⟩],[.s 1,.s 1],[.f ⟨27,20,0,0,0,0,0,1,0⟩,.f ⟨27,20,0,0,0,1,0,2,0⟩],[.g 26 1,.f ⟨26,1,1,0,1,0,0,0,0⟩],[.g 26 4,.f ⟨26,4,1,0,1,0,0,0,0⟩],[.f ⟨27,30,0,0,0,0,0,1,0⟩,.f ⟨27,30,0,0,0,1,0,2,0⟩]],[.s 1 3,.s 1 3]⟩,
⟨-8,2,5,19,[[.g 29 5,.f ⟨29,5,1,0,1,0,0,0,0⟩],[.s 2,.s 2],[.s 7,.s 7],[.g 26 2,.f ⟨26,2,1,0,1,0,0,0,0⟩],[.g 26 5,.f ⟨26,5,1,0,1,0,0,0,0⟩],[.g 26 7,.f ⟨26,7,1,0,1,0,0,0,0⟩]],[.f ⟨26,2,0,0,0,0,0,0,1⟩,.f ⟨26,2,1,0,1,0,0,0,1⟩]⟩,
⟨-8,2,6,22,[[.g 29 6,.f ⟨29,6,1,0,1,0,0,0,0⟩],[.s 3,.s 3],[.s 8,.s 8],[.g 26 3,.f ⟨26,3,1,0,1,0,0,0,0⟩],[.g 26 6,.f ⟨26,6,1,0,1,0,0,0,0⟩],[.g 26 8,.f ⟨26,8,1,0,1,0,0,0,0⟩]],[.s 8 3,.s 8 3]⟩,
⟨-8,2,7,20,[[.g 29 5,.f ⟨29,5,1,0,1,0,0,0,0⟩],[.g 29 7,.f ⟨29,7,1,0,1,0,0,0,0⟩],[.g 29 9,.f ⟨29,9,1,0,1,0,0,0,0⟩],[.s 5,.s 5],[.s 9,.s 9],[.g 26 7,.f ⟨26,7,1,0,1,0,0,0,0⟩]],[.s 5 2,.s 5 2]⟩,
⟨-8,2,8,21,[[.g 29 6,.f ⟨29,6,1,0,1,0,0,0,0⟩],[.g 29 8,.f ⟨29,8,1,0,1,0,0,0,0⟩],[.g 29 9,.f ⟨29,9,1,0,1,0,0,0,0⟩],[.s 6,.s 6],[.s 9,.s 9],[.g 26 8,.f ⟨26,8,1,0,1,0,0,0,0⟩]],[.s 9 2,.s 9 2]⟩,
⟨-8,2,9,20,[[.g 29 9,.f ⟨29,9,1,0,1,0,0,0,0⟩],[.s 7,.s 7],[.s 8,.s 8],[.g 26 7,.f ⟨26,7,1,0,1,0,0,0,0⟩],[.g 26 8,.f ⟨26,8,1,0,1,0,0,0,0⟩],[.g 26 9,.f ⟨26,9,1,0,1,0,0,0,0⟩]],[.f ⟨26,7,0,0,0,0,0,0,2⟩,.f ⟨26,7,1,0,1,0,0,0,2⟩]⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-5)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-5,0,0,8,[[.g 32 34],[.g 11 40],[.g 32 44],[.s 2],[.s 10]],[.s 2 2]⟩,
⟨-5,0,1,8,[[.g 11 41],[.g 11 44],[.s 3],[.s 4],[.s 11]],[.s 3 2]⟩,
⟨-5,0,2,7,[[.g 11 42],[.g 11 45],[.s 0],[.s 5],[.s 12]],[.s 5 1]⟩,
⟨-5,0,3,7,[[.g 11 43],[.g 11 46],[.s 1],[.s 6],[.s 13]],[.s 6 1]⟩,
⟨-5,0,4,8,[[.g 11 44],[.s 1],[.g 28 0],[.s 11],[.s 14],[.g 8 0]],[.s 11 1]⟩,
⟨-5,0,5,6,[[.g 11 45],[.s 2],[.s 7],[.s 12],[.s 15],[.s 17]],[.s 15]⟩,
⟨-5,0,6,6,[[.g 11 46],[.s 3],[.s 8],[.s 13],[.s 16],[.s 18]],[.s 16]⟩,
⟨-5,0,7,6,[[.g 11 45],[.g 11 47],[.g 11 49],[.s 5],[.s 9],[.s 17]],[.s 9 1]⟩,
⟨-5,0,8,6,[[.g 11 46],[.g 11 48],[.g 11 49],[.s 6],[.s 9],[.s 18]],[.s 9 2]⟩,
⟨-5,0,9,5,[[.g 11 49],[.s 7],[.s 8],[.s 17],[.s 18],[.s 19]],[.s 19]⟩,
⟨-4,0,0,7,[[.g 32 44],[.s 0],[.g 1 4],[.s 12],[.s 20]],[.s 12 2]⟩,
⟨-4,0,1,7,[[.s 1],[.s 4],[.s 13],[.s 14],[.s 21]],[.s 13 2]⟩,
⟨-4,0,2,6,[[.s 2],[.s 5],[.s 10],[.s 15],[.s 22]],[.s 15 1]⟩,
⟨-4,0,3,6,[[.s 3],[.s 6],[.s 11],[.s 16],[.s 23]],[.s 16 1]⟩,
⟨-4,0,4,7,[[.s 4],[.s 11],[.g 8 0],[.s 21],[.s 24],[.g 24 0]],[.s 21 1]⟩,
⟨-4,0,5,5,[[.s 5],[.s 12],[.s 17],[.s 22],[.s 25],[.s 27]],[.s 25]⟩,
⟨-4,0,6,5,[[.s 6],[.s 13],[.s 18],[.s 23],[.s 26],[.s 28]],[.s 26]⟩,
⟨-4,0,7,5,[[.s 5],[.s 7],[.s 9],[.s 15],[.s 19],[.s 27]],[.s 19 1]⟩,
⟨-4,0,8,5,[[.s 6],[.s 8],[.s 9],[.s 16],[.s 19],[.s 28]],[.s 19 2]⟩,
⟨-4,0,9,4,[[.s 9],[.s 17],[.s 18],[.s 27],[.s 28],[.s 29]],[.s 29]⟩,
⟨-3,0,0,6,[[.g 1 4],[.s 10],[.g 12 4],[.s 22],[.s 30]],[.s 22 2]⟩,
⟨-3,0,1,6,[[.s 11],[.s 14],[.s 23],[.s 24],[.s 31]],[.s 23 2]⟩,
⟨-3,0,2,5,[[.s 12],[.s 15],[.s 20],[.s 25],[.s 32]],[.s 25 1]⟩,
⟨-3,0,3,5,[[.s 13],[.s 16],[.s 21],[.s 26],[.s 33]],[.s 26 1]⟩,
⟨-3,0,4,6,[[.s 14],[.s 21],[.g 24 0],[.s 31],[.s 34],[.g 25 0]],[.s 31 1]⟩,
⟨-3,0,5,4,[[.s 15],[.s 22],[.s 27],[.s 32],[.s 35],[.s 37]],[.s 35]⟩,
⟨-3,0,6,4,[[.s 16],[.s 23],[.s 28],[.s 33],[.s 36],[.s 38]],[.s 36]⟩,
⟨-3,0,7,4,[[.s 15],[.s 17],[.s 19],[.s 25],[.s 29],[.s 37]],[.s 29 1]⟩,
⟨-3,0,8,4,[[.s 16],[.s 18],[.s 19],[.s 26],[.s 29],[.s 38]],[.s 29 2]⟩,
⟨-3,0,9,3,[[.s 19],[.s 27],[.s 28],[.s 37],[.s 38],[.s 39]],[.s 39]⟩,
⟨-2,0,0,5,[[.g 12 4],[.s 20],[.g 14 4],[.s 32],[.s 40]],[.s 32 2]⟩,
⟨-2,0,1,5,[[.s 21],[.s 24],[.s 33],[.s 34],[.s 41]],[.s 33 2]⟩,
⟨-2,0,2,4,[[.s 22],[.s 25],[.s 30],[.s 35],[.s 42]],[.s 35 1]⟩,
⟨-2,0,3,4,[[.s 23],[.s 26],[.s 31],[.s 36],[.s 43]],[.s 36 1]⟩,
⟨-2,0,4,5,[[.s 24],[.s 31],[.g 25 0],[.s 41],[.s 44],[.g 25 10]],[.s 41 1]⟩,
⟨-2,0,5,3,[[.s 25],[.s 32],[.s 37],[.s 42],[.s 45],[.s 47]],[.s 45]⟩,
⟨-2,0,6,3,[[.s 26],[.s 33],[.s 38],[.s 43],[.s 46],[.s 48]],[.s 46]⟩,
⟨-2,0,7,3,[[.s 25],[.s 27],[.s 29],[.s 35],[.s 39],[.s 47]],[.s 39 1]⟩,
⟨-2,0,8,3,[[.s 26],[.s 28],[.s 29],[.s 36],[.s 39],[.s 48]],[.s 39 2]⟩,
⟨-2,0,9,2,[[.s 29],[.s 37],[.s 38],[.s 47],[.s 48],[.s 49]],[.s 49]⟩,
⟨-1,0,0,4,[[.g 14 4],[.s 30],[.g 14 14],[.s 42],[.g 0 0]],[.s 42 2]⟩,
⟨-1,0,1,4,[[.s 31],[.s 34],[.s 43],[.s 44],[.g 0 1]],[.s 43 2]⟩,
⟨-1,0,2,3,[[.s 32],[.s 35],[.s 40],[.s 45],[.g 0 2]],[.s 45 1]⟩,
⟨-1,0,3,3,[[.s 33],[.s 36],[.s 41],[.s 46],[.g 0 3]],[.s 46 1]⟩,
⟨-1,0,4,5,[[.s 34],[.s 41],[.g 25 10],[.g 0 1],[.g 0 4],[.g 25 20]],[.s 41 3]⟩,
⟨-1,0,5,2,[[.s 35],[.s 42],[.s 47],[.g 0 2],[.g 0 5],[.g 0 7]],[.g 0 7]⟩,
⟨-1,0,6,2,[[.s 36],[.s 43],[.s 48],[.g 0 3],[.g 0 6],[.g 0 8]],[.g 0 8]⟩,
⟨-1,0,7,2,[[.s 35],[.s 37],[.s 39],[.s 45],[.s 49],[.g 0 7]],[.s 49 1]⟩,
⟨-1,0,8,2,[[.s 36],[.s 38],[.s 39],[.s 46],[.s 49],[.g 0 8]],[.s 49 2]⟩,
⟨-1,0,9,1,[[.s 39],[.s 47],[.s 48],[.g 0 7],[.g 0 8],[.g 0 9]],[.g 0 9]⟩]⟩,
⟨1,-5,0,0,0,[(0,-1,0),(0,1,0),(-1,0,6)],-1,0,6,5,0,0,0,0,5,0,0,0,
[⟨-10,0,0,13,[[.f ⟨32,34,0,0,1,0,0,0,0⟩,.f ⟨32,34,1,0,2,0,0,0,0⟩],[.s 40,.s 40],[.f ⟨32,44,0,0,1,0,0,0,0⟩,.f ⟨32,44,1,0,2,0,0,0,0⟩],[.s 2,.s 2],[.s 10,.s 10]],[.s 2 2,.s 2 2]⟩,
⟨-10,0,1,13,[[.s 41,.s 41],[.s 44,.s 44],[.s 3,.s 3],[.s 4,.s 4],[.s 11,.s 11]],[.s 3 2,.s 3 2]⟩,
⟨-10,0,2,12,[[.s 42,.s 42],[.s 45,.s 45],[.s 0,.s 0],[.s 5,.s 5],[.s 12,.s 12]],[.s 5 1,.s 5 1]⟩,
⟨-10,0,3,12,[[.s 43,.s 43],[.s 46,.s 46],[.s 1,.s 1],[.s 6,.s 6],[.s 13,.s 13]],[.s 6 1,.s 6 1]⟩,
⟨-10,0,4,13,[[.s 44,.s 44],[.s 1,.s 1],[.g 30 0,.f ⟨30,0,1,0,1,0,0,0,0⟩],[.s 11,.s 11],[.s 14,.s 14],[.g 30 10,.f ⟨30,10,1,0,1,0,0,0,0⟩]],[.s 11 1,.s 11 1]⟩,
⟨-10,0,5,11,[[.s 45,.s 45],[.s 2,.s 2],[.s 7,.s 7],[.s 12,.s 12],[.s 15,.s 15],[.s 17,.s 17]],[.s 15,.s 15]⟩,
⟨-10,0,6,11,[[.s 46,.s 46],[.s 3,.s 3],[.s 8,.s 8],[.s 13,.s 13],[.s 16,.s 16],[.s 18,.s 18]],[.s 16,.s 16]⟩,
⟨-10,0,7,11,[[.s 45,.s 45],[.s 47,.s 47],[.s 49,.s 49],[.s 5,.s 5],[.s 9,.s 9],[.s 17,.s 17]],[.s 9 1,.s 9 1]⟩,
⟨-10,0,8,11,[[.s 46,.s 46],[.s 48,.s 48],[.s 49,.s 49],[.s 6,.s 6],[.s 9,.s 9],[.s 18,.s 18]],[.s 9 2,.s 9 2]⟩,
⟨-10,0,9,10,[[.s 49,.s 49],[.s 7,.s 7],[.s 8,.s 8],[.s 17,.s 17],[.s 18,.s 18],[.s 19,.s 19]],[.s 19,.s 19]⟩,
⟨-9,0,0,12,[[.f ⟨32,44,0,0,1,0,0,0,0⟩,.f ⟨32,44,1,0,2,0,0,0,0⟩],[.s 0,.s 0],[.g 32 4,.f ⟨32,4,1,0,1,0,0,0,0⟩],[.s 12,.s 12],[.s 20,.s 20]],[.s 12 2,.s 12 2]⟩,
⟨-9,0,1,12,[[.s 1,.s 1],[.s 4,.s 4],[.s 13,.s 13],[.s 14,.s 14],[.s 21,.s 21]],[.s 13 2,.s 13 2]⟩,
⟨-9,0,2,11,[[.s 2,.s 2],[.s 5,.s 5],[.s 10,.s 10],[.s 15,.s 15],[.s 22,.s 22]],[.s 15 1,.s 15 1]⟩,
⟨-9,0,3,11,[[.s 3,.s 3],[.s 6,.s 6],[.s 11,.s 11],[.s 16,.s 16],[.s 23,.s 23]],[.s 16 1,.s 16 1]⟩,
⟨-9,0,4,12,[[.s 4,.s 4],[.s 11,.s 11],[.g 30 10,.f ⟨30,10,1,0,1,0,0,0,0⟩],[.s 21,.s 21],[.s 24,.s 24],[.g 30 20,.f ⟨30,20,1,0,1,0,0,0,0⟩]],[.s 21 1,.s 21 1]⟩,
⟨-9,0,5,10,[[.s 5,.s 5],[.s 12,.s 12],[.s 17,.s 17],[.s 22,.s 22],[.s 25,.s 25],[.s 27,.s 27]],[.s 25,.s 25]⟩,
⟨-9,0,6,10,[[.s 6,.s 6],[.s 13,.s 13],[.s 18,.s 18],[.s 23,.s 23],[.s 26,.s 26],[.s 28,.s 28]],[.s 26,.s 26]⟩,
⟨-9,0,7,10,[[.s 5,.s 5],[.s 7,.s 7],[.s 9,.s 9],[.s 15,.s 15],[.s 19,.s 19],[.s 27,.s 27]],[.s 19 1,.s 19 1]⟩,
⟨-9,0,8,10,[[.s 6,.s 6],[.s 8,.s 8],[.s 9,.s 9],[.s 16,.s 16],[.s 19,.s 19],[.s 28,.s 28]],[.s 19 2,.s 19 2]⟩,
⟨-9,0,9,9,[[.s 9,.s 9],[.s 17,.s 17],[.s 18,.s 18],[.s 27,.s 27],[.s 28,.s 28],[.s 29,.s 29]],[.s 29,.s 29]⟩,
⟨-8,0,0,11,[[.g 32 4,.f ⟨32,4,1,0,1,0,0,0,0⟩],[.s 10,.s 10],[.g 32 14,.f ⟨32,14,1,0,1,0,0,0,0⟩],[.s 22,.s 22],[.s 30,.s 30]],[.s 22 2,.s 22 2]⟩,
⟨-8,0,1,11,[[.s 11,.s 11],[.s 14,.s 14],[.s 23,.s 23],[.s 24,.s 24],[.s 31,.s 31]],[.s 23 2,.s 23 2]⟩,
⟨-8,0,2,10,[[.s 12,.s 12],[.s 15,.s 15],[.s 20,.s 20],[.s 25,.s 25],[.s 32,.s 32]],[.s 25 1,.s 25 1]⟩,
⟨-8,0,3,10,[[.s 13,.s 13],[.s 16,.s 16],[.s 21,.s 21],[.s 26,.s 26],[.s 33,.s 33]],[.s 26 1,.s 26 1]⟩,
⟨-8,0,4,11,[[.s 14,.s 14],[.s 21,.s 21],[.g 30 20,.f ⟨30,20,1,0,1,0,0,0,0⟩],[.s 31,.s 31],[.s 34,.s 34],[.g 30 30,.f ⟨30,30,1,0,1,0,0,0,0⟩]],[.s 31 1,.s 31 1]⟩,
⟨-8,0,5,9,[[.s 15,.s 15],[.s 22,.s 22],[.s 27,.s 27],[.s 32,.s 32],[.s 35,.s 35],[.s 37,.s 37]],[.s 35,.s 35]⟩,
⟨-8,0,6,9,[[.s 16,.s 16],[.s 23,.s 23],[.s 28,.s 28],[.s 33,.s 33],[.s 36,.s 36],[.s 38,.s 38]],[.s 36,.s 36]⟩,
⟨-8,0,7,9,[[.s 15,.s 15],[.s 17,.s 17],[.s 19,.s 19],[.s 25,.s 25],[.s 29,.s 29],[.s 37,.s 37]],[.s 29 1,.s 29 1]⟩,
⟨-8,0,8,9,[[.s 16,.s 16],[.s 18,.s 18],[.s 19,.s 19],[.s 26,.s 26],[.s 29,.s 29],[.s 38,.s 38]],[.s 29 2,.s 29 2]⟩,
⟨-8,0,9,8,[[.s 19,.s 19],[.s 27,.s 27],[.s 28,.s 28],[.s 37,.s 37],[.s 38,.s 38],[.s 39,.s 39]],[.s 39,.s 39]⟩,
⟨-7,0,0,10,[[.g 32 14,.f ⟨32,14,1,0,1,0,0,0,0⟩],[.s 20,.s 20],[.g 32 24,.f ⟨32,24,1,0,1,0,0,0,0⟩],[.s 32,.s 32],[.s 40,.s 40]],[.s 32 2,.s 32 2]⟩,
⟨-7,0,1,10,[[.s 21,.s 21],[.s 24,.s 24],[.s 33,.s 33],[.s 34,.s 34],[.s 41,.s 41]],[.s 33 2,.s 33 2]⟩,
⟨-7,0,2,9,[[.s 22,.s 22],[.s 25,.s 25],[.s 30,.s 30],[.s 35,.s 35],[.s 42,.s 42]],[.s 35 1,.s 35 1]⟩,
⟨-7,0,3,9,[[.s 23,.s 23],[.s 26,.s 26],[.s 31,.s 31],[.s 36,.s 36],[.s 43,.s 43]],[.s 36 1,.s 36 1]⟩,
⟨-7,0,4,10,[[.s 24,.s 24],[.s 31,.s 31],[.g 30 30,.f ⟨30,30,1,0,1,0,0,0,0⟩],[.s 41,.s 41],[.s 44,.s 44],[.g 30 40,.f ⟨30,40,1,0,1,0,0,0,0⟩]],[.s 41 1,.s 41 1]⟩,
⟨-7,0,5,8,[[.s 25,.s 25],[.s 32,.s 32],[.s 37,.s 37],[.s 42,.s 42],[.s 45,.s 45],[.s 47,.s 47]],[.s 45,.s 45]⟩,
⟨-7,0,6,8,[[.s 26,.s 26],[.s 33,.s 33],[.s 38,.s 38],[.s 43,.s 43],[.s 46,.s 46],[.s 48,.s 48]],[.s 46,.s 46]⟩,
⟨-7,0,7,8,[[.s 25,.s 25],[.s 27,.s 27],[.s 29,.s 29],[.s 35,.s 35],[.s 39,.s 39],[.s 47,.s 47]],[.s 39 1,.s 39 1]⟩,
⟨-7,0,8,8,[[.s 26,.s 26],[.s 28,.s 28],[.s 29,.s 29],[.s 36,.s 36],[.s 39,.s 39],[.s 48,.s 48]],[.s 39 2,.s 39 2]⟩,
⟨-7,0,9,7,[[.s 29,.s 29],[.s 37,.s 37],[.s 38,.s 38],[.s 47,.s 47],[.s 48,.s 48],[.s 49,.s 49]],[.s 49,.s 49]⟩,
⟨-6,0,0,9,[[.g 32 24,.f ⟨32,24,1,0,1,0,0,0,0⟩],[.s 30,.s 30],[.g 32 34,.f ⟨32,34,1,0,1,0,0,0,0⟩],[.s 42,.s 42],[.g 10 0,.s 0]],[.s 42 2,.s 42 2]⟩,
⟨-6,0,1,9,[[.s 31,.s 31],[.s 34,.s 34],[.s 43,.s 43],[.s 44,.s 44],[.g 10 1,.s 1]],[.s 43 2,.s 43 2]⟩,
⟨-6,0,2,8,[[.s 32,.s 32],[.s 35,.s 35],[.s 40,.s 40],[.s 45,.s 45],[.g 10 2,.s 2]],[.s 45 1,.s 45 1]⟩,
⟨-6,0,3,8,[[.s 33,.s 33],[.s 36,.s 36],[.s 41,.s 41],[.s 46,.s 46],[.g 10 3,.s 3]],[.s 46 1,.s 46 1]⟩,
⟨-6,0,4,9,[[.s 34,.s 34],[.s 41,.s 41],[.g 30 40,.f ⟨30,40,1,0,1,0,0,0,0⟩],[.g 10 1,.s 1],[.g 10 4,.s 4],[.g 28 0,.f ⟨30,0,1,0,0,0,0,0,0⟩]],[.f ⟨10,1,0,0,0,0,0,0,1⟩,.s 1 1]⟩,
⟨-6,0,5,7,[[.s 35,.s 35],[.s 42,.s 42],[.s 47,.s 47],[.g 10 2,.s 2],[.g 10 5,.s 5],[.g 10 7,.s 7]],[.g 10 5,.s 5]⟩,
⟨-6,0,6,7,[[.s 36,.s 36],[.s 43,.s 43],[.s 48,.s 48],[.g 10 3,.s 3],[.g 10 6,.s 6],[.g 10 8,.s 8]],[.g 10 6,.s 6]⟩,
⟨-6,0,7,7,[[.s 35,.s 35],[.s 37,.s 37],[.s 39,.s 39],[.s 45,.s 45],[.s 49,.s 49],[.g 10 7,.s 7]],[.s 49 1,.s 49 1]⟩,
⟨-6,0,8,7,[[.s 36,.s 36],[.s 38,.s 38],[.s 39,.s 39],[.s 46,.s 46],[.s 49,.s 49],[.g 10 8,.s 8]],[.s 49 2,.s 49 2]⟩,
⟨-6,0,9,6,[[.s 39,.s 39],[.s 47,.s 47],[.s 48,.s 48],[.g 10 7,.s 7],[.g 10 8,.s 8],[.g 10 9,.s 9]],[.g 10 9,.s 9]⟩]⟩,
⟨0,0,0,0,0,[(-2,-8,1),(1,-4,1),(2,8,-14),(-1,4,-1)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-3,-1,0,14,[[.g 15 24],[.g 1 0],[.g 15 44],[.s 2],[.g 14 0]],[.s 2 2]⟩,
⟨-3,-1,1,7,[[.g 1 1],[.g 1 4],[.s 3],[.s 4],[.g 14 1]],[.s 4 1]⟩,
⟨-3,-1,2,13,[[.g 1 2],[.g 1 5],[.s 0],[.s 5],[.g 14 2]],[.f ⟨1,5,0,0,0,0,0,0,3⟩]⟩,
⟨-3,-1,3,8,[[.g 1 3],[.g 1 6],[.s 1],[.s 6],[.g 14 3]],[.s 1 2]⟩,
⟨-3,-1,4,6,[[.g 1 4],[.s 1],[.g 10 20],[.g 14 1],[.g 14 4],[.g 10 30]],[.g 14 4]⟩,
⟨-3,-1,5,12,[[.g 1 5],[.s 2],[.s 7],[.g 14 2],[.g 14 5],[.g 14 7]],[.s 7 3]⟩,
⟨-3,-1,6,8,[[.g 1 6],[.s 3],[.s 8],[.g 14 3],[.g 14 6],[.g 14 8]],[.f ⟨14,3,0,0,0,0,0,0,1⟩]⟩,
⟨-3,-1,7,11,[[.g 1 5],[.g 1 7],[.g 1 9],[.s 5],[.s 9],[.g 14 7]],[.f ⟨1,9,0,0,0,0,0,0,3⟩]⟩,
⟨-3,-1,8,9,[[.g 1 6],[.g 1 8],[.g 1 9],[.s 6],[.s 9],[.g 14 8]],[.s 6 2]⟩,
⟨-3,-1,9,10,[[.g 1 9],[.s 7],[.s 8],[.g 14 7],[.g 14 8],[.g 14 9]],[.s 8 4]⟩]⟩,
⟨1,-4,-1,0,0,[(-2,-8,15),(1,-4,1),(-1,4,-1)],-2,-8,15,16,0,0,0,0,10,0,0,0,
[⟨-7,-2,0,24,[[.f ⟨15,24,0,0,1,0,0,0,0⟩,.f ⟨15,24,1,0,2,0,0,0,0⟩],[.f ⟨1,0,0,0,1,0,0,0,0⟩,.f ⟨1,0,1,0,2,0,0,0,0⟩],[.f ⟨15,44,0,0,1,0,0,0,0⟩,.f ⟨15,44,1,0,2,0,0,0,0⟩],[.s 2,.s 2],[.g 15 0,.f ⟨15,0,1,0,1,0,0,0,0⟩]],[.s 2 2,.s 2 2]⟩,
⟨-7,-2,1,17,[[.f ⟨1,1,0,0,1,0,0,0,0⟩,.f ⟨1,1,1,0,2,0,0,0,0⟩],[.f ⟨1,4,0,0,1,0,0,0,0⟩,.f ⟨1,4,1,0,2,0,0,0,0⟩],[.s 3,.s 3],[.s 4,.s 4],[.g 15 1,.f ⟨15,1,1,0,1,0,0,0,0⟩]],[.s 4 1,.s 4 1]⟩,
⟨-7,-2,2,23,[[.f ⟨1,2,0,0,1,0,0,0,0⟩,.f ⟨1,2,1,0,2,0,0,0,0⟩],[.f ⟨1,5,0,0,1,0,0,0,0⟩,.f ⟨1,5,1,0,2,0,0,0,0⟩],[.s 0,.s 0],[.s 5,.s 5],[.g 15 2,.f ⟨15,2,1,0,1,0,0,0,0⟩]],[.f ⟨1,5,0,0,1,0,0,0,3⟩,.f ⟨1,5,1,0,2,0,0,0,3⟩]⟩,
⟨-7,-2,3,18,[[.f ⟨1,3,0,0,1,0,0,0,0⟩,.f ⟨1,3,1,0,2,0,0,0,0⟩],[.f ⟨1,6,0,0,1,0,0,0,0⟩,.f ⟨1,6,1,0,2,0,0,0,0⟩],[.s 1,.s 1],[.s 6,.s 6],[.g 15 3,.f ⟨15,3,1,0,1,0,0,0,0⟩]],[.s 1 2,.s 1 2]⟩,
⟨-7,-2,4,16,[[.f ⟨1,4,0,0,1,0,0,0,0⟩,.f ⟨1,4,1,0,2,0,0,0,0⟩],[.s 1,.s 1],[.g 32 20,.f ⟨32,20,0,0,0,1,0,1,0⟩],[.g 15 1,.f ⟨15,1,1,0,1,0,0,0,0⟩],[.g 15 4,.f ⟨15,4,1,0,1,0,0,0,0⟩],[.g 32 30,.f ⟨32,30,0,0,0,1,0,1,0⟩]],[.g 15 4,.f ⟨15,4,1,0,1,0,0,0,0⟩]⟩,
⟨-7,-2,5,22,[[.f ⟨1,5,0,0,1,0,0,0,0⟩,.f ⟨1,5,1,0,2,0,0,0,0⟩],[.s 2,.s 2],[.s 7,.s 7],[.g 15 2,.f ⟨15,2,1,0,1,0,0,0,0⟩],[.g 15 5,.f ⟨15,5,1,0,1,0,0,0,0⟩],[.g 15 7,.f ⟨15,7,1,0,1,0,0,0,0⟩]],[.s 7 3,.s 7 3]⟩,
⟨-7,-2,6,18,[[.f ⟨1,6,0,0,1,0,0,0,0⟩,.f ⟨1,6,1,0,2,0,0,0,0⟩],[.s 3,.s 3],[.s 8,.s 8],[.g 15 3,.f ⟨15,3,1,0,1,0,0,0,0⟩],[.g 15 6,.f ⟨15,6,1,0,1,0,0,0,0⟩],[.g 15 8,.f ⟨15,8,1,0,1,0,0,0,0⟩]],[.f ⟨15,3,0,0,0,0,0,0,1⟩,.f ⟨15,3,1,0,1,0,0,0,1⟩]⟩,
⟨-7,-2,7,21,[[.f ⟨1,5,0,0,1,0,0,0,0⟩,.f ⟨1,5,1,0,2,0,0,0,0⟩],[.f ⟨1,7,0,0,1,0,0,0,0⟩,.f ⟨1,7,1,0,2,0,0,0,0⟩],[.f ⟨1,9,0,0,1,0,0,0,0⟩,.f ⟨1,9,1,0,2,0,0,0,0⟩],[.s 5,.s 5],[.s 9,.s 9],[.g 15 7,.f ⟨15,7,1,0,1,0,0,0,0⟩]],[.f ⟨1,9,0,0,1,0,0,0,3⟩,.f ⟨1,9,1,0,2,0,0,0,3⟩]⟩,
⟨-7,-2,8,19,[[.f ⟨1,6,0,0,1,0,0,0,0⟩,.f ⟨1,6,1,0,2,0,0,0,0⟩],[.f ⟨1,8,0,0,1,0,0,0,0⟩,.f ⟨1,8,1,0,2,0,0,0,0⟩],[.f ⟨1,9,0,0,1,0,0,0,0⟩,.f ⟨1,9,1,0,2,0,0,0,0⟩],[.s 6,.s 6],[.s 9,.s 9],[.g 15 8,.f ⟨15,8,1,0,1,0,0,0,0⟩]],[.s 6 2,.s 6 2]⟩,
⟨-7,-2,9,20,[[.f ⟨1,9,0,0,1,0,0,0,0⟩,.f ⟨1,9,1,0,2,0,0,0,0⟩],[.s 7,.s 7],[.s 8,.s 8],[.g 15 7,.f ⟨15,7,1,0,1,0,0,0,0⟩],[.g 15 8,.f ⟨15,8,1,0,1,0,0,0,0⟩],[.g 15 9,.f ⟨15,9,1,0,1,0,0,0,0⟩]],[.s 8 4,.s 8 4]⟩]⟩,
⟨1,8,-2,0,0,[(1,-4,2),(-2,-8,1),(2,8,-14)],1,-4,2,16,0,0,0,0,20,0,0,0,
[⟨-2,-1,0,14,[[.g 15 44,.f ⟨15,44,0,0,0,1,0,1,0⟩],[.g 12 0,.s 100],[.g 15 64,.f ⟨15,64,0,0,0,1,0,1,0⟩],[.s 2,.s 2],[.s 10,.s 10]],[.s 2 2,.s 2 2]⟩,
⟨-2,-1,1,6,[[.g 12 1,.s 101],[.g 12 4,.s 104],[.s 3,.s 3],[.s 4,.s 4],[.s 11,.s 11]],[.s 4 1,.s 104 3]⟩,
⟨-2,-1,2,13,[[.g 12 2,.s 102],[.g 12 5,.s 105],[.s 0,.s 0],[.s 5,.s 5],[.s 12,.s 12]],[.f ⟨12,5,0,0,0,0,0,0,3⟩,.s 105 3]⟩,
⟨-2,-1,3,7,[[.g 12 3,.s 103],[.g 12 6,.s 106],[.s 1,.s 1],[.s 6,.s 6],[.s 13,.s 13]],[.s 1 2,.s 1 2]⟩,
⟨-2,-1,4,5,[[.g 12 4,.s 104],[.s 1,.s 1],[.g 10 30,.s 120],[.s 11,.s 11],[.s 14,.s 14],[.g 10 40,.s 130]],[.g 10 40,.s 120 2]⟩,
⟨-2,-1,5,12,[[.g 12 5,.s 105],[.s 2,.s 2],[.s 7,.s 7],[.s 12,.s 12],[.s 15,.s 15],[.s 17,.s 17]],[.s 7 3,.s 7 3]⟩,
⟨-2,-1,6,8,[[.g 12 6,.s 106],[.s 3,.s 3],[.s 8,.s 8],[.s 13,.s 13],[.s 16,.s 16],[.s 18,.s 18]],[.s 3 3,.s 3 3]⟩,
⟨-2,-1,7,11,[[.g 12 5,.s 105],[.g 12 7,.s 107],[.g 12 9,.s 109],[.s 5,.s 5],[.s 9,.s 9],[.s 17,.s 17]],[.f ⟨12,9,0,0,0,0,0,0,3⟩,.s 109 3]⟩,
⟨-2,-1,8,9,[[.g 12 6,.s 106],[.g 12 8,.s 108],[.g 12 9,.s 109],[.s 6,.s 6],[.s 9,.s 9],[.s 18,.s 18]],[.f ⟨12,6,0,0,0,0,0,0,5⟩,.s 106 5]⟩,
⟨-2,-1,9,10,[[.g 12 9,.s 109],[.s 7,.s 7],[.s 8,.s 8],[.s 17,.s 17],[.s 18,.s 18],[.s 19,.s 19]],[.s 8 4,.s 8 4]⟩,
⟨-1,-1,0,14,[[.g 15 64,.f ⟨15,64,0,0,0,1,0,1,0⟩],[.s 0,.s 0],[.g 15 84,.f ⟨15,84,0,0,0,1,0,1,0⟩],[.s 12,.s 12],[.s 20,.s 20]],[.s 12 2,.s 12 2]⟩,
⟨-1,-1,1,6,[[.s 1,.s 1],[.s 4,.s 4],[.s 13,.s 13],[.s 14,.s 14],[.s 21,.s 21]],[.s 4 3,.s 4 3]⟩,
⟨-1,-1,2,13,[[.s 2,.s 2],[.s 5,.s 5],[.s 10,.s 10],[.s 15,.s 15],[.s 22,.s 22]],[.s 5 3,.s 5 3]⟩,
⟨-1,-1,3,7,[[.s 3,.s 3],[.s 6,.s 6],[.s 11,.s 11],[.s 16,.s 16],[.s 23,.s 23]],[.s 11 2,.s 11 2]⟩,
⟨-1,-1,4,5,[[.s 4,.s 4],[.s 11,.s 11],[.g 10 40,.s 130],[.s 21,.s 21],[.s 24,.s 24],[.g 0 0,.f ⟨3,0,1,0,0,0,0,0,0⟩]],[.f ⟨10,40,0,0,0,0,0,0,2⟩,.s 130 2]⟩,
⟨-1,-1,5,12,[[.s 5,.s 5],[.s 12,.s 12],[.s 17,.s 17],[.s 22,.s 22],[.s 25,.s 25],[.s 27,.s 27]],[.s 17 3,.s 17 3]⟩,
⟨-1,-1,6,8,[[.s 6,.s 6],[.s 13,.s 13],[.s 18,.s 18],[.s 23,.s 23],[.s 26,.s 26],[.s 28,.s 28]],[.s 13 3,.s 13 3]⟩,
⟨-1,-1,7,11,[[.s 5,.s 5],[.s 7,.s 7],[.s 9,.s 9],[.s 15,.s 15],[.s 19,.s 19],[.s 27,.s 27]],[.s 9 3,.s 9 3]⟩,
⟨-1,-1,8,9,[[.s 6,.s 6],[.s 8,.s 8],[.s 9,.s 9],[.s 16,.s 16],[.s 19,.s 19],[.s 28,.s 28]],[.s 6 5,.s 6 5]⟩,
⟨-1,-1,9,10,[[.s 9,.s 9],[.s 17,.s 17],[.s 18,.s 18],[.s 27,.s 27],[.s 28,.s 28],[.s 29,.s 29]],[.s 18 4,.s 18 4]⟩,
⟨0,-1,0,14,[[.g 15 84,.f ⟨15,84,0,0,0,1,0,1,0⟩],[.s 10,.s 10],[.g 15 104,.f ⟨15,104,0,0,0,1,0,1,0⟩],[.s 22,.s 22],[.s 40,.s 40]],[.s 22 2,.s 22 2]⟩,
⟨0,-1,1,6,[[.s 11,.s 11],[.s 14,.s 14],[.s 23,.s 23],[.s 24,.s 24],[.s 41,.s 41]],[.s 14 3,.s 14 3]⟩,
⟨0,-1,2,13,[[.s 12,.s 12],[.s 15,.s 15],[.s 20,.s 20],[.s 25,.s 25],[.s 42,.s 42]],[.s 15 3,.s 15 3]⟩,
⟨0,-1,3,7,[[.s 13,.s 13],[.s 16,.s 16],[.s 21,.s 21],[.s 26,.s 26],[.s 43,.s 43]],[.s 21 2,.s 21 2]⟩,
⟨0,-1,4,5,[[.s 14,.s 14],[.s 21,.s 21],[.g 0 0,.f ⟨3,0,1,0,0,0,0,0,0⟩],[.s 41,.s 41],[.s 44,.s 44],[.g 4 0,.f ⟨17,0,1,0,0,0,0,0,0⟩]],[.f ⟨0,0,0,0,0,0,0,0,2⟩,.f ⟨3,0,1,0,0,0,0,0,2⟩]⟩,
⟨0,-1,5,12,[[.s 15,.s 15],[.s 22,.s 22],[.s 27,.s 27],[.s 42,.s 42],[.s 45,.s 45],[.s 47,.s 47]],[.s 27 3,.s 27 3]⟩,
⟨0,-1,6,8,[[.s 16,.s 16],[.s 23,.s 23],[.s 28,.s 28],[.s 43,.s 43],[.s 46,.s 46],[.s 48,.s 48]],[.s 23 3,.s 23 3]⟩,
⟨0,-1,7,11,[[.s 15,.s 15],[.s 17,.s 17],[.s 19,.s 19],[.s 25,.s 25],[.s 29,.s 29],[.s 47,.s 47]],[.s 19 3,.s 19 3]⟩,
⟨0,-1,8,9,[[.s 16,.s 16],[.s 18,.s 18],[.s 19,.s 19],[.s 26,.s 26],[.s 29,.s 29],[.s 48,.s 48]],[.s 16 5,.s 16 5]⟩,
⟨0,-1,9,10,[[.s 19,.s 19],[.s 27,.s 27],[.s 28,.s 28],[.s 47,.s 47],[.s 48,.s 48],[.s 49,.s 49]],[.s 28 4,.s 28 4]⟩,
⟨1,-2,0,24,[[.g 15 94,.f ⟨15,94,0,0,0,1,0,1,0⟩],[.g 15 100,.f ⟨15,100,0,0,0,1,0,1,0⟩],[.g 15 124,.f ⟨15,124,0,0,0,1,0,1,0⟩],[.s 32,.s 32],[.s 50,.s 50]],[.s 32 2,.s 32 2]⟩,
⟨1,-2,1,16,[[.g 15 101,.f ⟨15,101,0,0,0,1,0,1,0⟩],[.g 15 104,.f ⟨15,104,0,0,0,1,0,1,0⟩],[.s 33,.s 33],[.s 34,.s 34],[.s 51,.s 51]],[.f ⟨15,104,0,0,0,0,0,0,3⟩,.f ⟨15,104,0,0,0,1,0,1,3⟩]⟩,
⟨1,-2,2,23,[[.g 15 102,.f ⟨15,102,0,0,0,1,0,1,0⟩],[.g 15 105,.f ⟨15,105,0,0,0,1,0,1,0⟩],[.s 30,.s 30],[.s 35,.s 35],[.s 52,.s 52]],[.f ⟨15,105,0,0,0,0,0,0,3⟩,.f ⟨15,105,0,0,0,1,0,1,3⟩]⟩,
⟨1,-2,3,17,[[.g 15 103,.f ⟨15,103,0,0,0,1,0,1,0⟩],[.g 15 106,.f ⟨15,106,0,0,0,1,0,1,0⟩],[.s 31,.s 31],[.s 36,.s 36],[.s 53,.s 53]],[.s 31 2,.s 31 2]⟩,
⟨1,-2,4,15,[[.g 15 104,.f ⟨15,104,0,0,0,1,0,1,0⟩],[.s 31,.s 31],[.s 40,.s 40],[.s 51,.s 51],[.s 54,.s 54],[.s 60,.s 60]],[.s 40 2,.s 40 2]⟩,
⟨1,-2,5,22,[[.g 15 105,.f ⟨15,105,0,0,0,1,0,1,0⟩],[.s 32,.s 32],[.s 37,.s 37],[.s 52,.s 52],[.s 55,.s 55],[.s 57,.s 57]],[.s 37 3,.s 37 3]⟩,
⟨1,-2,6,18,[[.g 15 106,.f ⟨15,106,0,0,0,1,0,1,0⟩],[.s 33,.s 33],[.s 38,.s 38],[.s 53,.s 53],[.s 56,.s 56],[.s 58,.s 58]],[.s 33 3,.s 33 3]⟩,
⟨1,-2,7,21,[[.g 15 105,.f ⟨15,105,0,0,0,1,0,1,0⟩],[.g 15 107,.f ⟨15,107,0,0,0,1,0,1,0⟩],[.g 15 109,.f ⟨15,109,0,0,0,1,0,1,0⟩],[.s 35,.s 35],[.s 39,.s 39],[.s 57,.s 57]],[.f ⟨15,109,0,0,0,0,0,0,3⟩,.f ⟨15,109,0,0,0,1,0,1,3⟩]⟩,
⟨1,-2,8,19,[[.g 15 106,.f ⟨15,106,0,0,0,1,0,1,0⟩],[.g 15 108,.f ⟨15,108,0,0,0,1,0,1,0⟩],[.g 15 109,.f ⟨15,109,0,0,0,1,0,1,0⟩],[.s 36,.s 36],[.s 39,.s 39],[.s 58,.s 58]],[.f ⟨15,106,0,0,0,0,0,0,5⟩,.f ⟨15,106,0,0,0,1,0,1,5⟩]⟩,
⟨1,-2,9,20,[[.g 15 109,.f ⟨15,109,0,0,0,1,0,1,0⟩],[.s 37,.s 37],[.s 38,.s 38],[.s 57,.s 57],[.s 58,.s 58],[.s 59,.s 59]],[.s 38 4,.s 38 4]⟩,
⟨1,-1,0,14,[[.g 15 104,.f ⟨15,104,0,0,0,1,0,1,0⟩],[.s 20,.s 20],[.s 34,.s 34],[.s 42,.s 42],[.s 60,.s 60]],[.s 42 2,.s 42 2]⟩,
⟨1,-1,1,6,[[.s 21,.s 21],[.s 24,.s 24],[.s 43,.s 43],[.s 44,.s 44],[.s 61,.s 61]],[.s 24 3,.s 24 3]⟩,
⟨1,-1,2,13,[[.s 22,.s 22],[.s 25,.s 25],[.s 40,.s 40],[.s 45,.s 45],[.s 62,.s 62]],[.s 25 3,.s 25 3]⟩,
⟨1,-1,3,7,[[.s 23,.s 23],[.s 26,.s 26],[.s 41,.s 41],[.s 46,.s 46],[.s 63,.s 63]],[.s 41 2,.s 41 2]⟩,
⟨1,-1,4,5,[[.s 24,.s 24],[.s 41,.s 41],[.g 4 0,.f ⟨17,0,1,0,0,0,0,0,0⟩],[.s 61,.s 61],[.s 64,.s 64],[.g 4 10,.f ⟨19,0,1,0,0,0,0,0,0⟩]],[.f ⟨4,0,0,0,0,0,0,0,2⟩,.f ⟨17,0,1,0,0,0,0,0,2⟩]⟩,
⟨1,-1,5,12,[[.s 25,.s 25],[.s 42,.s 42],[.s 47,.s 47],[.s 62,.s 62],[.s 65,.s 65],[.s 67,.s 67]],[.s 47 3,.s 47 3]⟩,
⟨1,-1,6,8,[[.s 26,.s 26],[.s 43,.s 43],[.s 48,.s 48],[.s 63,.s 63],[.s 66,.s 66],[.s 68,.s 68]],[.s 43 3,.s 43 3]⟩,
⟨1,-1,7,11,[[.s 25,.s 25],[.s 27,.s 27],[.s 29,.s 29],[.s 45,.s 45],[.s 49,.s 49],[.s 67,.s 67]],[.s 29 3,.s 29 3]⟩,
⟨1,-1,8,9,[[.s 26,.s 26],[.s 28,.s 28],[.s 29,.s 29],[.s 46,.s 46],[.s 49,.s 49],[.s 68,.s 68]],[.s 26 5,.s 26 5]⟩,
⟨1,-1,9,10,[[.s 29,.s 29],[.s 47,.s 47],[.s 48,.s 48],[.s 67,.s 67],[.s 68,.s 68],[.s 69,.s 69]],[.s 48 4,.s 48 4]⟩,
⟨2,-2,0,24,[[.g 15 124,.f ⟨15,124,0,0,0,1,0,1,0⟩],[.s 30,.s 30],[.g 15 134,.f ⟨15,134,0,0,0,1,0,1,0⟩],[.s 52,.s 52],[.s 70,.s 70]],[.s 52 2,.s 52 2]⟩,
⟨2,-2,1,16,[[.s 31,.s 31],[.s 34,.s 34],[.s 53,.s 53],[.s 54,.s 54],[.s 71,.s 71]],[.s 34 3,.s 34 3]⟩,
⟨2,-2,2,23,[[.s 32,.s 32],[.s 35,.s 35],[.s 50,.s 50],[.s 55,.s 55],[.s 72,.s 72]],[.s 35 3,.s 35 3]⟩,
⟨2,-2,3,17,[[.s 33,.s 33],[.s 36,.s 36],[.s 51,.s 51],[.s 56,.s 56],[.s 73,.s 73]],[.s 51 2,.s 51 2]⟩,
⟨2,-2,4,15,[[.s 34,.s 34],[.s 51,.s 51],[.s 60,.s 60],[.s 71,.s 71],[.s 74,.s 74],[.s 80,.s 80]],[.s 60 2,.s 60 2]⟩,
⟨2,-2,5,22,[[.s 35,.s 35],[.s 52,.s 52],[.s 57,.s 57],[.s 72,.s 72],[.s 75,.s 75],[.s 77,.s 77]],[.s 57 3,.s 57 3]⟩,
⟨2,-2,6,18,[[.s 36,.s 36],[.s 53,.s 53],[.s 58,.s 58],[.s 73,.s 73],[.s 76,.s 76],[.s 78,.s 78]],[.s 53 3,.s 53 3]⟩,
⟨2,-2,7,21,[[.s 35,.s 35],[.s 37,.s 37],[.s 39,.s 39],[.s 55,.s 55],[.s 59,.s 59],[.s 77,.s 77]],[.s 39 3,.s 39 3]⟩,
⟨2,-2,8,19,[[.s 36,.s 36],[.s 38,.s 38],[.s 39,.s 39],[.s 56,.s 56],[.s 59,.s 59],[.s 78,.s 78]],[.s 36 5,.s 36 5]⟩,
⟨2,-2,9,20,[[.s 39,.s 39],[.s 57,.s 57],[.s 58,.s 58],[.s 77,.s 77],[.s 78,.s 78],[.s 79,.s 79]],[.s 58 4,.s 58 4]⟩,
⟨2,-1,0,14,[[.s 34,.s 34],[.s 40,.s 40],[.s 54,.s 54],[.s 62,.s 62],[.s 80,.s 80]],[.s 62 2,.s 62 2]⟩,
⟨2,-1,1,6,[[.s 41,.s 41],[.s 44,.s 44],[.s 63,.s 63],[.s 64,.s 64],[.s 81,.s 81]],[.s 44 3,.s 44 3]⟩,
⟨2,-1,2,13,[[.s 42,.s 42],[.s 45,.s 45],[.s 60,.s 60],[.s 65,.s 65],[.s 82,.s 82]],[.s 45 3,.s 45 3]⟩,
⟨2,-1,3,7,[[.s 43,.s 43],[.s 46,.s 46],[.s 61,.s 61],[.s 66,.s 66],[.s 83,.s 83]],[.s 61 2,.s 61 2]⟩,
⟨2,-1,4,5,[[.s 44,.s 44],[.s 61,.s 61],[.g 4 10,.f ⟨19,0,1,0,0,0,0,0,0⟩],[.s 81,.s 81],[.s 84,.s 84],[.g 4 20,.f ⟨19,10,1,0,0,0,0,0,0⟩]],[.f ⟨4,10,0,0,0,0,0,0,2⟩,.f ⟨19,0,1,0,0,0,0,0,2⟩]⟩,
⟨2,-1,5,12,[[.s 45,.s 45],[.s 62,.s 62],[.s 67,.s 67],[.s 82,.s 82],[.s 85,.s 85],[.s 87,.s 87]],[.s 67 3,.s 67 3]⟩,
⟨2,-1,6,8,[[.s 46,.s 46],[.s 63,.s 63],[.s 68,.s 68],[.s 83,.s 83],[.s 86,.s 86],[.s 88,.s 88]],[.s 63 3,.s 63 3]⟩,
⟨2,-1,7,11,[[.s 45,.s 45],[.s 47,.s 47],[.s 49,.s 49],[.s 65,.s 65],[.s 69,.s 69],[.s 87,.s 87]],[.s 49 3,.s 49 3]⟩,
⟨2,-1,8,9,[[.s 46,.s 46],[.s 48,.s 48],[.s 49,.s 49],[.s 66,.s 66],[.s 69,.s 69],[.s 88,.s 88]],[.s 46 5,.s 46 5]⟩,
⟨2,-1,9,10,[[.s 49,.s 49],[.s 67,.s 67],[.s 68,.s 68],[.s 87,.s 87],[.s 88,.s 88],[.s 89,.s 89]],[.s 68 4,.s 68 4]⟩,
⟨3,-2,0,24,[[.g 15 134,.f ⟨15,134,0,0,0,1,0,1,0⟩],[.s 50,.s 50],[.g 15 144,.f ⟨15,144,0,0,0,1,0,1,0⟩],[.s 72,.s 72],[.s 90,.s 90]],[.s 72 2,.s 72 2]⟩,
⟨3,-2,1,16,[[.s 51,.s 51],[.s 54,.s 54],[.s 73,.s 73],[.s 74,.s 74],[.s 91,.s 91]],[.s 54 3,.s 54 3]⟩,
⟨3,-2,2,23,[[.s 52,.s 52],[.s 55,.s 55],[.s 70,.s 70],[.s 75,.s 75],[.s 92,.s 92]],[.s 55 3,.s 55 3]⟩,
⟨3,-2,3,17,[[.s 53,.s 53],[.s 56,.s 56],[.s 71,.s 71],[.s 76,.s 76],[.s 93,.s 93]],[.s 71 2,.s 71 2]⟩,
⟨3,-2,4,15,[[.s 54,.s 54],[.s 71,.s 71],[.s 80,.s 80],[.s 91,.s 91],[.s 94,.s 94],[.g 2 0,.f ⟨3,10,1,0,0,0,0,0,0⟩]],[.s 80 2,.s 80 2]⟩,
⟨3,-2,5,22,[[.s 55,.s 55],[.s 72,.s 72],[.s 77,.s 77],[.s 92,.s 92],[.s 95,.s 95],[.s 97,.s 97]],[.s 77 3,.s 77 3]⟩,
⟨3,-2,6,18,[[.s 56,.s 56],[.s 73,.s 73],[.s 78,.s 78],[.s 93,.s 93],[.s 96,.s 96],[.s 98,.s 98]],[.s 73 3,.s 73 3]⟩,
⟨3,-2,7,21,[[.s 55,.s 55],[.s 57,.s 57],[.s 59,.s 59],[.s 75,.s 75],[.s 79,.s 79],[.s 97,.s 97]],[.s 59 3,.s 59 3]⟩,
⟨3,-2,8,19,[[.s 56,.s 56],[.s 58,.s 58],[.s 59,.s 59],[.s 76,.s 76],[.s 79,.s 79],[.s 98,.s 98]],[.s 56 5,.s 56 5]⟩,
⟨3,-2,9,20,[[.s 59,.s 59],[.s 77,.s 77],[.s 78,.s 78],[.s 97,.s 97],[.s 98,.s 98],[.s 99,.s 99]],[.s 78 4,.s 78 4]⟩,
⟨3,-1,0,14,[[.s 54,.s 54],[.s 60,.s 60],[.s 74,.s 74],[.s 82,.s 82],[.g 2 0,.f ⟨3,10,1,0,0,0,0,0,0⟩]],[.s 82 2,.s 82 2]⟩,
⟨3,-1,1,6,[[.s 61,.s 61],[.s 64,.s 64],[.s 83,.s 83],[.s 84,.s 84],[.g 2 1,.f ⟨3,11,1,0,0,0,0,0,0⟩]],[.s 64 3,.s 64 3]⟩,
⟨3,-1,2,13,[[.s 62,.s 62],[.s 65,.s 65],[.s 80,.s 80],[.s 85,.s 85],[.g 2 2,.f ⟨3,12,1,0,0,0,0,0,0⟩]],[.s 65 3,.s 65 3]⟩,
⟨3,-1,3,7,[[.s 63,.s 63],[.s 66,.s 66],[.s 81,.s 81],[.s 86,.s 86],[.g 2 3,.f ⟨3,13,1,0,0,0,0,0,0⟩]],[.s 81 2,.s 81 2]⟩,
⟨3,-1,4,6,[[.s 64,.s 64],[.s 81,.s 81],[.g 4 20,.f ⟨19,10,1,0,0,0,0,0,0⟩],[.g 2 1,.f ⟨3,11,1,0,0,0,0,0,0⟩],[.g 2 4,.f ⟨3,14,1,0,0,0,0,0,0⟩],[.g 4 30,.f ⟨19,20,1,0,0,0,0,0,0⟩]],[.s 64 4,.s 64 4]⟩,
⟨3,-1,5,12,[[.s 65,.s 65],[.s 82,.s 82],[.s 87,.s 87],[.g 2 2,.f ⟨3,12,1,0,0,0,0,0,0⟩],[.g 2 5,.f ⟨3,15,1,0,0,0,0,0,0⟩],[.g 2 7,.f ⟨3,17,1,0,0,0,0,0,0⟩]],[.s 87 3,.s 87 3]⟩,
⟨3,-1,6,8,[[.s 66,.s 66],[.s 83,.s 83],[.s 88,.s 88],[.g 2 3,.f ⟨3,13,1,0,0,0,0,0,0⟩],[.g 2 6,.f ⟨3,16,1,0,0,0,0,0,0⟩],[.g 2 8,.f ⟨3,18,1,0,0,0,0,0,0⟩]],[.s 83 3,.s 83 3]⟩,
⟨3,-1,7,11,[[.s 65,.s 65],[.s 67,.s 67],[.s 69,.s 69],[.s 85,.s 85],[.s 89,.s 89],[.g 2 7,.f ⟨3,17,1,0,0,0,0,0,0⟩]],[.s 69 3,.s 69 3]⟩,
⟨3,-1,8,9,[[.s 66,.s 66],[.s 68,.s 68],[.s 69,.s 69],[.s 86,.s 86],[.s 89,.s 89],[.g 2 8,.f ⟨3,18,1,0,0,0,0,0,0⟩]],[.s 66 5,.s 66 5]⟩,
⟨3,-1,9,10,[[.s 69,.s 69],[.s 87,.s 87],[.s 88,.s 88],[.g 2 7,.f ⟨3,17,1,0,0,0,0,0,0⟩],[.g 2 8,.f ⟨3,18,1,0,0,0,0,0,0⟩],[.g 2 9,.f ⟨3,19,1,0,0,0,0,0,0⟩]],[.s 88 4,.s 88 4]⟩,
⟨4,-2,0,24,[[.g 15 144,.f ⟨15,144,0,0,0,1,0,1,0⟩],[.s 70,.s 70],[.g 15 154,.f ⟨15,154,0,0,0,1,0,1,0⟩],[.s 92,.s 92],[.s 110,.s 110]],[.s 92 2,.s 92 2]⟩,
⟨4,-2,1,16,[[.s 71,.s 71],[.s 74,.s 74],[.s 93,.s 93],[.s 94,.s 94],[.s 111,.s 111]],[.s 74 3,.s 74 3]⟩,
⟨4,-2,2,23,[[.s 72,.s 72],[.s 75,.s 75],[.s 90,.s 90],[.s 95,.s 95],[.s 112,.s 112]],[.s 75 3,.s 75 3]⟩,
⟨4,-2,3,17,[[.s 73,.s 73],[.s 76,.s 76],[.s 91,.s 91],[.s 96,.s 96],[.s 113,.s 113]],[.s 91 2,.s 91 2]⟩,
⟨4,-2,4,15,[[.s 74,.s 74],[.s 91,.s 91],[.g 2 0,.f ⟨3,10,1,0,0,0,0,0,0⟩],[.s 111,.s 111],[.s 114,.s 114],[.g 16 0,.f ⟨17,10,1,0,0,0,0,0,0⟩]],[.f ⟨2,0,0,0,0,0,0,0,2⟩,.f ⟨3,10,1,0,0,0,0,0,2⟩]⟩,
⟨4,-2,5,22,[[.s 75,.s 75],[.s 92,.s 92],[.s 97,.s 97],[.s 112,.s 112],[.s 115,.s 115],[.s 117,.s 117]],[.s 97 3,.s 97 3]⟩,
⟨4,-2,6,18,[[.s 76,.s 76],[.s 93,.s 93],[.s 98,.s 98],[.s 113,.s 113],[.s 116,.s 116],[.s 118,.s 118]],[.s 93 3,.s 93 3]⟩,
⟨4,-2,7,21,[[.s 75,.s 75],[.s 77,.s 77],[.s 79,.s 79],[.s 95,.s 95],[.s 99,.s 99],[.s 117,.s 117]],[.s 79 3,.s 79 3]⟩,
⟨4,-2,8,19,[[.s 76,.s 76],[.s 78,.s 78],[.s 79,.s 79],[.s 96,.s 96],[.s 99,.s 99],[.s 118,.s 118]],[.s 76 5,.s 76 5]⟩,
⟨4,-2,9,20,[[.s 79,.s 79],[.s 97,.s 97],[.s 98,.s 98],[.s 117,.s 117],[.s 118,.s 118],[.s 119,.s 119]],[.s 98 4,.s 98 4]⟩,
⟨5,-3,0,34,[[.f ⟨15,24,0,0,0,0,0,1,0⟩,.f ⟨15,24,0,0,0,1,0,2,0⟩],[.g 15 150,.f ⟨15,150,0,0,0,1,0,1,0⟩],[.f ⟨15,44,0,0,0,0,0,1,0⟩,.f ⟨15,44,0,0,0,1,0,2,0⟩],[.s 102,.s 102],[.s 0,.s 0]],[.s 102 2,.s 102 2]⟩,
⟨5,-3,1,26,[[.g 15 151,.f ⟨15,151,0,0,0,1,0,1,0⟩],[.g 15 154,.f ⟨15,154,0,0,0,1,0,1,0⟩],[.s 103,.s 103],[.s 104,.s 104],[.s 1,.s 1]],[.f ⟨15,154,0,0,0,0,0,0,3⟩,.f ⟨15,154,0,0,0,1,0,1,3⟩]⟩,
⟨5,-3,2,33,[[.g 15 152,.f ⟨15,152,0,0,0,1,0,1,0⟩],[.g 15 155,.f ⟨15,155,0,0,0,1,0,1,0⟩],[.s 100,.s 100],[.s 105,.s 105],[.s 2,.s 2]],[.f ⟨15,155,0,0,0,0,0,0,3⟩,.f ⟨15,155,0,0,0,1,0,1,3⟩]⟩,
⟨5,-3,3,27,[[.g 15 153,.f ⟨15,153,0,0,0,1,0,1,0⟩],[.g 15 156,.f ⟨15,156,0,0,0,1,0,1,0⟩],[.s 101,.s 101],[.s 106,.s 106],[.s 3,.s 3]],[.s 101 2,.s 101 2]⟩,
⟨5,-3,4,25,[[.g 15 154,.f ⟨15,154,0,0,0,1,0,1,0⟩],[.s 101,.s 101],[.s 110,.s 110],[.s 1,.s 1],[.s 4,.s 4],[.s 120,.s 120]],[.s 110 2,.s 110 2]⟩,
⟨5,-3,5,32,[[.g 15 155,.f ⟨15,155,0,0,0,1,0,1,0⟩],[.s 102,.s 102],[.s 107,.s 107],[.s 2,.s 2],[.s 5,.s 5],[.s 7,.s 7]],[.s 107 3,.s 107 3]⟩,
⟨5,-3,6,28,[[.g 15 156,.f ⟨15,156,0,0,0,1,0,1,0⟩],[.s 103,.s 103],[.s 108,.s 108],[.s 3,.s 3],[.s 6,.s 6],[.s 8,.s 8]],[.s 103 3,.s 103 3]⟩,
⟨5,-3,7,31,[[.g 15 155,.f ⟨15,155,0,0,0,1,0,1,0⟩],[.g 15 157,.f ⟨15,157,0,0,0,1,0,1,0⟩],[.g 15 159,.f ⟨15,159,0,0,0,1,0,1,0⟩],[.s 105,.s 105],[.s 109,.s 109],[.s 7,.s 7]],[.f ⟨15,159,0,0,0,0,0,0,3⟩,.f ⟨15,159,0,0,0,1,0,1,3⟩]⟩,
⟨5,-3,8,29,[[.g 15 156,.f ⟨15,156,0,0,0,1,0,1,0⟩],[.g 15 158,.f ⟨15,158,0,0,0,1,0,1,0⟩],[.g 15 159,.f ⟨15,159,0,0,0,1,0,1,0⟩],[.s 106,.s 106],[.s 109,.s 109],[.s 8,.s 8]],[.f ⟨15,156,0,0,0,0,0,0,5⟩,.f ⟨15,156,0,0,0,1,0,1,5⟩]⟩,
⟨5,-3,9,30,[[.g 15 159,.f ⟨15,159,0,0,0,1,0,1,0⟩],[.s 107,.s 107],[.s 108,.s 108],[.s 7,.s 7],[.s 8,.s 8],[.s 9,.s 9]],[.s 108 4,.s 108 4]⟩,
⟨5,-2,0,24,[[.g 15 154,.f ⟨15,154,0,0,0,1,0,1,0⟩],[.s 90,.s 90],[.s 104,.s 104],[.s 112,.s 112],[.s 120,.s 120]],[.s 112 2,.s 112 2]⟩,
⟨5,-2,1,16,[[.s 91,.s 91],[.s 94,.s 94],[.s 113,.s 113],[.s 114,.s 114],[.s 121,.s 121]],[.s 94 3,.s 94 3]⟩,
⟨5,-2,2,23,[[.s 92,.s 92],[.s 95,.s 95],[.s 110,.s 110],[.s 115,.s 115],[.s 122,.s 122]],[.s 95 3,.s 95 3]⟩,
⟨5,-2,3,17,[[.s 93,.s 93],[.s 96,.s 96],[.s 111,.s 111],[.s 116,.s 116],[.s 123,.s 123]],[.s 111 2,.s 111 2]⟩,
⟨5,-2,4,15,[[.s 94,.s 94],[.s 111,.s 111],[.g 16 0,.f ⟨17,10,1,0,0,0,0,0,0⟩],[.s 121,.s 121],[.s 124,.s 124],[.g 18 0,.f ⟨19,40,1,0,0,0,0,0,0⟩]],[.f ⟨16,0,0,0,0,0,0,0,2⟩,.f ⟨17,10,1,0,0,0,0,0,2⟩]⟩,
⟨5,-2,5,22,[[.s 95,.s 95],[.s 112,.s 112],[.s 117,.s 117],[.s 122,.s 122],[.s 125,.s 125],[.s 127,.s 127]],[.s 117 3,.s 117 3]⟩,
⟨5,-2,6,18,[[.s 96,.s 96],[.s 113,.s 113],[.s 118,.s 118],[.s 123,.s 123],[.s 126,.s 126],[.s 128,.s 128]],[.s 113 3,.s 113 3]⟩,
⟨5,-2,7,21,[[.s 95,.s 95],[.s 97,.s 97],[.s 99,.s 99],[.s 115,.s 115],[.s 119,.s 119],[.s 127,.s 127]],[.s 99 3,.s 99 3]⟩,
⟨5,-2,8,19,[[.s 96,.s 96],[.s 98,.s 98],[.s 99,.s 99],[.s 116,.s 116],[.s 119,.s 119],[.s 128,.s 128]],[.s 96 5,.s 96 5]⟩,
⟨5,-2,9,20,[[.s 99,.s 99],[.s 117,.s 117],[.s 118,.s 118],[.s 127,.s 127],[.s 128,.s 128],[.s 129,.s 129]],[.s 118 4,.s 118 4]⟩,
⟨6,-2,0,24,[[.s 104,.s 104],[.s 110,.s 110],[.s 4,.s 4],[.s 122,.s 122],[.s 130,.s 130]],[.s 122 2,.s 122 2]⟩,
⟨6,-2,1,16,[[.s 111,.s 111],[.s 114,.s 114],[.s 123,.s 123],[.s 124,.s 124],[.s 131,.s 131]],[.s 114 3,.s 114 3]⟩,
⟨6,-2,2,23,[[.s 112,.s 112],[.s 115,.s 115],[.s 120,.s 120],[.s 125,.s 125],[.s 132,.s 132]],[.s 115 3,.s 115 3]⟩,
⟨6,-2,3,17,[[.s 113,.s 113],[.s 116,.s 116],[.s 121,.s 121],[.s 126,.s 126],[.s 133,.s 133]],[.s 121 2,.s 121 2]⟩,
⟨6,-2,4,15,[[.s 114,.s 114],[.s 121,.s 121],[.g 18 0,.f ⟨19,40,1,0,0,0,0,0,0⟩],[.s 131,.s 131],[.s 134,.s 134],[.g 18 10,.f ⟨19,60,1,0,0,0,0,0,0⟩]],[.f ⟨18,0,0,0,0,0,0,0,2⟩,.f ⟨19,40,1,0,0,0,0,0,2⟩]⟩,
⟨6,-2,5,22,[[.s 115,.s 115],[.s 122,.s 122],[.s 127,.s 127],[.s 132,.s 132],[.s 135,.s 135],[.s 137,.s 137]],[.s 127 3,.s 127 3]⟩,
⟨6,-2,6,18,[[.s 116,.s 116],[.s 123,.s 123],[.s 128,.s 128],[.s 133,.s 133],[.s 136,.s 136],[.s 138,.s 138]],[.s 123 3,.s 123 3]⟩,
⟨6,-2,7,21,[[.s 115,.s 115],[.s 117,.s 117],[.s 119,.s 119],[.s 125,.s 125],[.s 129,.s 129],[.s 137,.s 137]],[.s 119 3,.s 119 3]⟩,
⟨6,-2,8,19,[[.s 116,.s 116],[.s 118,.s 118],[.s 119,.s 119],[.s 126,.s 126],[.s 129,.s 129],[.s 138,.s 138]],[.s 116 5,.s 116 5]⟩,
⟨6,-2,9,20,[[.s 119,.s 119],[.s 127,.s 127],[.s 128,.s 128],[.s 137,.s 137],[.s 138,.s 138],[.s 139,.s 139]],[.s 128 4,.s 128 4]⟩,
⟨7,-2,0,24,[[.s 4,.s 4],[.s 120,.s 120],[.s 14,.s 14],[.s 132,.s 132],[.g 3 0,.f ⟨3,0,1,0,1,0,0,0,0⟩]],[.s 132 2,.s 132 2]⟩,
⟨7,-2,1,16,[[.s 121,.s 121],[.s 124,.s 124],[.s 133,.s 133],[.s 134,.s 134],[.g 3 1,.f ⟨3,1,1,0,1,0,0,0,0⟩]],[.s 124 3,.s 124 3]⟩,
⟨7,-2,2,23,[[.s 122,.s 122],[.s 125,.s 125],[.s 130,.s 130],[.s 135,.s 135],[.g 3 2,.f ⟨3,2,1,0,1,0,0,0,0⟩]],[.s 125 3,.s 125 3]⟩,
⟨7,-2,3,17,[[.s 123,.s 123],[.s 126,.s 126],[.s 131,.s 131],[.s 136,.s 136],[.g 3 3,.f ⟨3,3,1,0,1,0,0,0,0⟩]],[.s 131 2,.s 131 2]⟩,
⟨7,-2,4,16,[[.s 124,.s 124],[.s 131,.s 131],[.g 18 10,.f ⟨19,60,1,0,0,0,0,0,0⟩],[.g 3 1,.f ⟨3,1,1,0,1,0,0,0,0⟩],[.g 3 4,.f ⟨3,4,1,0,1,0,0,0,0⟩],[.g 18 20,.f ⟨19,70,1,0,0,0,0,0,0⟩]],[.s 124 4,.s 124 4]⟩,
⟨7,-2,5,22,[[.s 125,.s 125],[.s 132,.s 132],[.s 137,.s 137],[.g 3 2,.f ⟨3,2,1,0,1,0,0,0,0⟩],[.g 3 5,.f ⟨3,5,1,0,1,0,0,0,0⟩],[.g 3 7,.f ⟨3,7,1,0,1,0,0,0,0⟩]],[.s 137 3,.s 137 3]⟩,
⟨7,-2,6,18,[[.s 126,.s 126],[.s 133,.s 133],[.s 138,.s 138],[.g 3 3,.f ⟨3,3,1,0,1,0,0,0,0⟩],[.g 3 6,.f ⟨3,6,1,0,1,0,0,0,0⟩],[.g 3 8,.f ⟨3,8,1,0,1,0,0,0,0⟩]],[.s 133 3,.s 133 3]⟩,
⟨7,-2,7,21,[[.s 125,.s 125],[.s 127,.s 127],[.s 129,.s 129],[.s 135,.s 135],[.s 139,.s 139],[.g 3 7,.f ⟨3,7,1,0,1,0,0,0,0⟩]],[.s 129 3,.s 129 3]⟩,
⟨7,-2,8,19,[[.s 126,.s 126],[.s 128,.s 128],[.s 129,.s 129],[.s 136,.s 136],[.s 139,.s 139],[.g 3 8,.f ⟨3,8,1,0,1,0,0,0,0⟩]],[.s 126 5,.s 126 5]⟩,
⟨7,-2,9,20,[[.s 129,.s 129],[.s 137,.s 137],[.s 138,.s 138],[.g 3 7,.f ⟨3,7,1,0,1,0,0,0,0⟩],[.g 3 8,.f ⟨3,8,1,0,1,0,0,0,0⟩],[.g 3 9,.f ⟨3,9,1,0,1,0,0,0,0⟩]],[.s 138 4,.s 138 4]⟩]⟩,
⟨2,-4,-1,8,-2,[(-2,-8,15),(1,-4,2)],-2,-8,15,16,1,-4,2,16,10,20,2,1,
[⟨-6,-2,0,24,[[.s 44,.s 44,.s 44,.s 44],[.g 13 0,.f ⟨13,0,1,0,1,0,0,0,0⟩,.s 110,.s 110],[.s 64,.s 64,.s 64,.s 64],[.s 2,.s 2,.s 2,.s 2],[.s 10,.s 10,.s 10,.s 10]],[.s 2 2,.s 2 2,.s 2 2,.s 2 2]⟩,
⟨-6,-2,1,16,[[.g 13 1,.f ⟨13,1,1,0,1,0,0,0,0⟩,.s 111,.s 111],[.g 13 4,.f ⟨13,4,1,0,1,0,0,0,0⟩,.s 114,.s 114],[.s 3,.s 3,.s 3,.s 3],[.s 4,.s 4,.s 4,.s 4],[.s 11,.s 11,.s 11,.s 11]],[.s 4 1,.s 4 1,.s 114 3,.s 114 3]⟩,
⟨-6,-2,2,23,[[.g 13 2,.f ⟨13,2,1,0,1,0,0,0,0⟩,.s 112,.s 112],[.g 13 5,.f ⟨13,5,1,0,1,0,0,0,0⟩,.s 115,.s 115],[.s 0,.s 0,.s 0,.s 0],[.s 5,.s 5,.s 5,.s 5],[.s 12,.s 12,.s 12,.s 12]],[.f ⟨13,5,0,0,0,0,0,0,3⟩,.f ⟨13,5,1,0,1,0,0,0,3⟩,.s 115 3,.s 115 3]⟩,
⟨-6,-2,3,17,[[.g 13 3,.f ⟨13,3,1,0,1,0,0,0,0⟩,.s 113,.s 113],[.g 13 6,.f ⟨13,6,1,0,1,0,0,0,0⟩,.s 116,.s 116],[.s 1,.s 1,.s 1,.s 1],[.s 6,.s 6,.s 6,.s 6],[.s 13,.s 13,.s 13,.s 13]],[.s 1 2,.s 1 2,.s 1 2,.s 1 2]⟩,
⟨-6,-2,4,15,[[.g 13 4,.f ⟨13,4,1,0,1,0,0,0,0⟩,.s 114,.s 114],[.s 1,.s 1,.s 1,.s 1],[.g 32 30,.f ⟨32,30,0,0,0,1,0,1,0⟩,.s 130,.s 130],[.s 11,.s 11,.s 11,.s 11],[.s 14,.s 14,.s 14,.s 14],[.g 32 40,.f ⟨32,40,0,0,0,1,0,1,0⟩,.s 140,.s 140]],[.g 32 40,.f ⟨32,40,0,0,0,1,0,1,0⟩,.s 130 2,.s 130 2]⟩,
⟨-6,-2,5,22,[[.g 13 5,.f ⟨13,5,1,0,1,0,0,0,0⟩,.s 115,.s 115],[.s 2,.s 2,.s 2,.s 2],[.s 7,.s 7,.s 7,.s 7],[.s 12,.s 12,.s 12,.s 12],[.s 15,.s 15,.s 15,.s 15],[.s 17,.s 17,.s 17,.s 17]],[.s 7 3,.s 7 3,.s 7 3,.s 7 3]⟩,
⟨-6,-2,6,18,[[.g 13 6,.f ⟨13,6,1,0,1,0,0,0,0⟩,.s 116,.s 116],[.s 3,.s 3,.s 3,.s 3],[.s 8,.s 8,.s 8,.s 8],[.s 13,.s 13,.s 13,.s 13],[.s 16,.s 16,.s 16,.s 16],[.s 18,.s 18,.s 18,.s 18]],[.s 3 3,.s 3 3,.s 3 3,.s 3 3]⟩,
⟨-6,-2,7,21,[[.g 13 5,.f ⟨13,5,1,0,1,0,0,0,0⟩,.s 115,.s 115],[.g 13 7,.f ⟨13,7,1,0,1,0,0,0,0⟩,.s 117,.s 117],[.g 13 9,.f ⟨13,9,1,0,1,0,0,0,0⟩,.s 119,.s 119],[.s 5,.s 5,.s 5,.s 5],[.s 9,.s 9,.s 9,.s 9],[.s 17,.s 17,.s 17,.s 17]],[.f ⟨13,9,0,0,0,0,0,0,3⟩,.f ⟨13,9,1,0,1,0,0,0,3⟩,.s 119 3,.s 119 3]⟩,
⟨-6,-2,8,19,[[.g 13 6,.f ⟨13,6,1,0,1,0,0,0,0⟩,.s 116,.s 116],[.g 13 8,.f ⟨13,8,1,0,1,0,0,0,0⟩,.s 118,.s 118],[.g 13 9,.f ⟨13,9,1,0,1,0,0,0,0⟩,.s 119,.s 119],[.s 6,.s 6,.s 6,.s 6],[.s 9,.s 9,.s 9,.s 9],[.s 18,.s 18,.s 18,.s 18]],[.f ⟨13,6,0,0,0,0,0,0,5⟩,.f ⟨13,6,1,0,1,0,0,0,5⟩,.s 116 5,.s 116 5]⟩,
⟨-6,-2,9,20,[[.g 13 9,.f ⟨13,9,1,0,1,0,0,0,0⟩,.s 119,.s 119],[.s 7,.s 7,.s 7,.s 7],[.s 8,.s 8,.s 8,.s 8],[.s 17,.s 17,.s 17,.s 17],[.s 18,.s 18,.s 18,.s 18],[.s 19,.s 19,.s 19,.s 19]],[.s 8 4,.s 8 4,.s 8 4,.s 8 4]⟩,
⟨-5,-2,0,24,[[.s 64,.s 64,.s 64,.s 64],[.s 0,.s 0,.s 0,.s 0],[.s 84,.s 84,.s 84,.s 84],[.s 12,.s 12,.s 12,.s 12],[.s 20,.s 20,.s 20,.s 20]],[.s 12 2,.s 12 2,.s 12 2,.s 12 2]⟩,
⟨-5,-2,1,16,[[.s 1,.s 1,.s 1,.s 1],[.s 4,.s 4,.s 4,.s 4],[.s 13,.s 13,.s 13,.s 13],[.s 14,.s 14,.s 14,.s 14],[.s 21,.s 21,.s 21,.s 21]],[.s 4 3,.s 4 3,.s 4 3,.s 4 3]⟩,
⟨-5,-2,2,23,[[.s 2,.s 2,.s 2,.s 2],[.s 5,.s 5,.s 5,.s 5],[.s 10,.s 10,.s 10,.s 10],[.s 15,.s 15,.s 15,.s 15],[.s 22,.s 22,.s 22,.s 22]],[.s 5 3,.s 5 3,.s 5 3,.s 5 3]⟩,
⟨-5,-2,3,17,[[.s 3,.s 3,.s 3,.s 3],[.s 6,.s 6,.s 6,.s 6],[.s 11,.s 11,.s 11,.s 11],[.s 16,.s 16,.s 16,.s 16],[.s 23,.s 23,.s 23,.s 23]],[.s 11 2,.s 11 2,.s 11 2,.s 11 2]⟩,
⟨-5,-2,4,15,[[.s 4,.s 4,.s 4,.s 4],[.s 11,.s 11,.s 11,.s 11],[.g 32 40,.f ⟨32,40,0,0,0,1,0,1,0⟩,.s 140,.s 140],[.s 21,.s 21,.s 21,.s 21],[.s 24,.s 24,.s 24,.s 24],[.g 1 0,.f ⟨1,0,1,0,1,0,0,0,0⟩,.s 150,.s 150]],[.f ⟨32,40,0,0,0,0,0,0,2⟩,.f ⟨32,40,0,0,0,1,0,1,2⟩,.s 140 2,.s 140 2]⟩,
⟨-5,-2,5,22,[[.s 5,.s 5,.s 5,.s 5],[.s 12,.s 12,.s 12,.s 12],[.s 17,.s 17,.s 17,.s 17],[.s 22,.s 22,.s 22,.s 22],[.s 25,.s 25,.s 25,.s 25],[.s 27,.s 27,.s 27,.s 27]],[.s 17 3,.s 17 3,.s 17 3,.s 17 3]⟩,
⟨-5,-2,6,18,[[.s 6,.s 6,.s 6,.s 6],[.s 13,.s 13,.s 13,.s 13],[.s 18,.s 18,.s 18,.s 18],[.s 23,.s 23,.s 23,.s 23],[.s 26,.s 26,.s 26,.s 26],[.s 28,.s 28,.s 28,.s 28]],[.s 13 3,.s 13 3,.s 13 3,.s 13 3]⟩,
⟨-5,-2,7,21,[[.s 5,.s 5,.s 5,.s 5],[.s 7,.s 7,.s 7,.s 7],[.s 9,.s 9,.s 9,.s 9],[.s 15,.s 15,.s 15,.s 15],[.s 19,.s 19,.s 19,.s 19],[.s 27,.s 27,.s 27,.s 27]],[.s 9 3,.s 9 3,.s 9 3,.s 9 3]⟩,
⟨-5,-2,8,19,[[.s 6,.s 6,.s 6,.s 6],[.s 8,.s 8,.s 8,.s 8],[.s 9,.s 9,.s 9,.s 9],[.s 16,.s 16,.s 16,.s 16],[.s 19,.s 19,.s 19,.s 19],[.s 28,.s 28,.s 28,.s 28]],[.s 6 5,.s 6 5,.s 6 5,.s 6 5]⟩,
⟨-5,-2,9,20,[[.s 9,.s 9,.s 9,.s 9],[.s 17,.s 17,.s 17,.s 17],[.s 18,.s 18,.s 18,.s 18],[.s 27,.s 27,.s 27,.s 27],[.s 28,.s 28,.s 28,.s 28],[.s 29,.s 29,.s 29,.s 29]],[.s 18 4,.s 18 4,.s 18 4,.s 18 4]⟩,
⟨-4,-2,0,24,[[.s 84,.s 84,.s 84,.s 84],[.s 10,.s 10,.s 10,.s 10],[.s 104,.s 104,.s 104,.s 104],[.s 22,.s 22,.s 22,.s 22],[.s 40,.s 40,.s 40,.s 40]],[.s 22 2,.s 22 2,.s 22 2,.s 22 2]⟩,
⟨-4,-2,1,16,[[.s 11,.s 11,.s 11,.s 11],[.s 14,.s 14,.s 14,.s 14],[.s 23,.s 23,.s 23,.s 23],[.s 24,.s 24,.s 24,.s 24],[.s 41,.s 41,.s 41,.s 41]],[.s 14 3,.s 14 3,.s 14 3,.s 14 3]⟩,
⟨-4,-2,2,23,[[.s 12,.s 12,.s 12,.s 12],[.s 15,.s 15,.s 15,.s 15],[.s 20,.s 20,.s 20,.s 20],[.s 25,.s 25,.s 25,.s 25],[.s 42,.s 42,.s 42,.s 42]],[.s 15 3,.s 15 3,.s 15 3,.s 15 3]⟩,
⟨-4,-2,3,17,[[.s 13,.s 13,.s 13,.s 13],[.s 16,.s 16,.s 16,.s 16],[.s 21,.s 21,.s 21,.s 21],[.s 26,.s 26,.s 26,.s 26],[.s 43,.s 43,.s 43,.s 43]],[.s 21 2,.s 21 2,.s 21 2,.s 21 2]⟩,
⟨-4,-2,4,15,[[.s 14,.s 14,.s 14,.s 14],[.s 21,.s 21,.s 21,.s 21],[.g 1 0,.f ⟨1,0,1,0,1,0,0,0,0⟩,.s 150,.s 150],[.s 41,.s 41,.s 41,.s 41],[.s 44,.s 44,.s 44,.s 44],[.g 12 0,.f ⟨13,0,1,0,0,0,0,0,0⟩,.f ⟨14,100,0,1,0,0,0,0,0⟩,.s 110]],[.f ⟨1,0,0,0,0,0,0,0,2⟩,.f ⟨1,0,1,0,1,0,0,0,2⟩,.s 150 2,.s 150 2]⟩,
⟨-4,-2,5,22,[[.s 15,.s 15,.s 15,.s 15],[.s 22,.s 22,.s 22,.s 22],[.s 27,.s 27,.s 27,.s 27],[.s 42,.s 42,.s 42,.s 42],[.s 45,.s 45,.s 45,.s 45],[.s 47,.s 47,.s 47,.s 47]],[.s 27 3,.s 27 3,.s 27 3,.s 27 3]⟩,
⟨-4,-2,6,18,[[.s 16,.s 16,.s 16,.s 16],[.s 23,.s 23,.s 23,.s 23],[.s 28,.s 28,.s 28,.s 28],[.s 43,.s 43,.s 43,.s 43],[.s 46,.s 46,.s 46,.s 46],[.s 48,.s 48,.s 48,.s 48]],[.s 23 3,.s 23 3,.s 23 3,.s 23 3]⟩,
⟨-4,-2,7,21,[[.s 15,.s 15,.s 15,.s 15],[.s 17,.s 17,.s 17,.s 17],[.s 19,.s 19,.s 19,.s 19],[.s 25,.s 25,.s 25,.s 25],[.s 29,.s 29,.s 29,.s 29],[.s 47,.s 47,.s 47,.s 47]],[.s 19 3,.s 19 3,.s 19 3,.s 19 3]⟩,
⟨-4,-2,8,19,[[.s 16,.s 16,.s 16,.s 16],[.s 18,.s 18,.s 18,.s 18],[.s 19,.s 19,.s 19,.s 19],[.s 26,.s 26,.s 26,.s 26],[.s 29,.s 29,.s 29,.s 29],[.s 48,.s 48,.s 48,.s 48]],[.s 16 5,.s 16 5,.s 16 5,.s 16 5]⟩,
⟨-4,-2,9,20,[[.s 19,.s 19,.s 19,.s 19],[.s 27,.s 27,.s 27,.s 27],[.s 28,.s 28,.s 28,.s 28],[.s 47,.s 47,.s 47,.s 47],[.s 48,.s 48,.s 48,.s 48],[.s 49,.s 49,.s 49,.s 49]],[.s 28 4,.s 28 4,.s 28 4,.s 28 4]⟩,
⟨-3,-3,0,34,[[.s 94,.s 94,.s 94,.s 94],[.s 100,.s 100,.s 100,.s 100],[.s 124,.s 124,.s 124,.s 124],[.s 32,.s 32,.s 32,.s 32],[.s 50,.s 50,.s 50,.s 50]],[.s 32 2,.s 32 2,.s 32 2,.s 32 2]⟩,
⟨-3,-3,1,26,[[.s 101,.s 101,.s 101,.s 101],[.s 104,.s 104,.s 104,.s 104],[.s 33,.s 33,.s 33,.s 33],[.s 34,.s 34,.s 34,.s 34],[.s 51,.s 51,.s 51,.s 51]],[.s 104 3,.s 104 3,.s 104 3,.s 104 3]⟩,
⟨-3,-3,2,33,[[.s 102,.s 102,.s 102,.s 102],[.s 105,.s 105,.s 105,.s 105],[.s 30,.s 30,.s 30,.s 30],[.s 35,.s 35,.s 35,.s 35],[.s 52,.s 52,.s 52,.s 52]],[.s 105 3,.s 105 3,.s 105 3,.s 105 3]⟩,
⟨-3,-3,3,27,[[.s 103,.s 103,.s 103,.s 103],[.s 106,.s 106,.s 106,.s 106],[.s 31,.s 31,.s 31,.s 31],[.s 36,.s 36,.s 36,.s 36],[.s 53,.s 53,.s 53,.s 53]],[.s 31 2,.s 31 2,.s 31 2,.s 31 2]⟩,
⟨-3,-3,4,25,[[.s 104,.s 104,.s 104,.s 104],[.s 31,.s 31,.s 31,.s 31],[.s 40,.s 40,.s 40,.s 40],[.s 51,.s 51,.s 51,.s 51],[.s 54,.s 54,.s 54,.s 54],[.s 60,.s 60,.s 60,.s 60]],[.s 40 2,.s 40 2,.s 40 2,.s 40 2]⟩,
⟨-3,-3,5,32,[[.s 105,.s 105,.s 105,.s 105],[.s 32,.s 32,.s 32,.s 32],[.s 37,.s 37,.s 37,.s 37],[.s 52,.s 52,.s 52,.s 52],[.s 55,.s 55,.s 55,.s 55],[.s 57,.s 57,.s 57,.s 57]],[.s 37 3,.s 37 3,.s 37 3,.s 37 3]⟩,
⟨-3,-3,6,28,[[.s 106,.s 106,.s 106,.s 106],[.s 33,.s 33,.s 33,.s 33],[.s 38,.s 38,.s 38,.s 38],[.s 53,.s 53,.s 53,.s 53],[.s 56,.s 56,.s 56,.s 56],[.s 58,.s 58,.s 58,.s 58]],[.s 33 3,.s 33 3,.s 33 3,.s 33 3]⟩,
⟨-3,-3,7,31,[[.s 105,.s 105,.s 105,.s 105],[.s 107,.s 107,.s 107,.s 107],[.s 109,.s 109,.s 109,.s 109],[.s 35,.s 35,.s 35,.s 35],[.s 39,.s 39,.s 39,.s 39],[.s 57,.s 57,.s 57,.s 57]],[.s 109 3,.s 109 3,.s 109 3,.s 109 3]⟩,
⟨-3,-3,8,29,[[.s 106,.s 106,.s 106,.s 106],[.s 108,.s 108,.s 108,.s 108],[.s 109,.s 109,.s 109,.s 109],[.s 36,.s 36,.s 36,.s 36],[.s 39,.s 39,.s 39,.s 39],[.s 58,.s 58,.s 58,.s 58]],[.s 106 5,.s 106 5,.s 106 5,.s 106 5]⟩,
⟨-3,-3,9,30,[[.s 109,.s 109,.s 109,.s 109],[.s 37,.s 37,.s 37,.s 37],[.s 38,.s 38,.s 38,.s 38],[.s 57,.s 57,.s 57,.s 57],[.s 58,.s 58,.s 58,.s 58],[.s 59,.s 59,.s 59,.s 59]],[.s 38 4,.s 38 4,.s 38 4,.s 38 4]⟩,
⟨-3,-2,0,24,[[.s 104,.s 104,.s 104,.s 104],[.s 20,.s 20,.s 20,.s 20],[.s 34,.s 34,.s 34,.s 34],[.s 42,.s 42,.s 42,.s 42],[.s 60,.s 60,.s 60,.s 60]],[.s 42 2,.s 42 2,.s 42 2,.s 42 2]⟩,
⟨-3,-2,1,16,[[.s 21,.s 21,.s 21,.s 21],[.s 24,.s 24,.s 24,.s 24],[.s 43,.s 43,.s 43,.s 43],[.s 44,.s 44,.s 44,.s 44],[.s 61,.s 61,.s 61,.s 61]],[.s 24 3,.s 24 3,.s 24 3,.s 24 3]⟩,
⟨-3,-2,2,23,[[.s 22,.s 22,.s 22,.s 22],[.s 25,.s 25,.s 25,.s 25],[.s 40,.s 40,.s 40,.s 40],[.s 45,.s 45,.s 45,.s 45],[.s 62,.s 62,.s 62,.s 62]],[.s 25 3,.s 25 3,.s 25 3,.s 25 3]⟩,
⟨-3,-2,3,17,[[.s 23,.s 23,.s 23,.s 23],[.s 26,.s 26,.s 26,.s 26],[.s 41,.s 41,.s 41,.s 41],[.s 46,.s 46,.s 46,.s 46],[.s 63,.s 63,.s 63,.s 63]],[.s 41 2,.s 41 2,.s 41 2,.s 41 2]⟩,
⟨-3,-2,4,15,[[.s 24,.s 24,.s 24,.s 24],[.s 41,.s 41,.s 41,.s 41],[.g 12 0,.f ⟨13,0,1,0,0,0,0,0,0⟩,.f ⟨14,100,0,1,0,0,0,0,0⟩,.s 110],[.s 61,.s 61,.s 61,.s 61],[.s 64,.s 64,.s 64,.s 64],[.g 14 0,.s 0,.f ⟨14,0,0,1,1,0,0,0,0⟩,.s 0]],[.f ⟨12,0,0,0,0,0,0,0,2⟩,.f ⟨13,0,1,0,0,0,0,0,2⟩,.f ⟨14,100,0,1,0,0,0,0,2⟩,.s 110 2]⟩,
⟨-3,-2,5,22,[[.s 25,.s 25,.s 25,.s 25],[.s 42,.s 42,.s 42,.s 42],[.s 47,.s 47,.s 47,.s 47],[.s 62,.s 62,.s 62,.s 62],[.s 65,.s 65,.s 65,.s 65],[.s 67,.s 67,.s 67,.s 67]],[.s 47 3,.s 47 3,.s 47 3,.s 47 3]⟩,
⟨-3,-2,6,18,[[.s 26,.s 26,.s 26,.s 26],[.s 43,.s 43,.s 43,.s 43],[.s 48,.s 48,.s 48,.s 48],[.s 63,.s 63,.s 63,.s 63],[.s 66,.s 66,.s 66,.s 66],[.s 68,.s 68,.s 68,.s 68]],[.s 43 3,.s 43 3,.s 43 3,.s 43 3]⟩,
⟨-3,-2,7,21,[[.s 25,.s 25,.s 25,.s 25],[.s 27,.s 27,.s 27,.s 27],[.s 29,.s 29,.s 29,.s 29],[.s 45,.s 45,.s 45,.s 45],[.s 49,.s 49,.s 49,.s 49],[.s 67,.s 67,.s 67,.s 67]],[.s 29 3,.s 29 3,.s 29 3,.s 29 3]⟩,
⟨-3,-2,8,19,[[.s 26,.s 26,.s 26,.s 26],[.s 28,.s 28,.s 28,.s 28],[.s 29,.s 29,.s 29,.s 29],[.s 46,.s 46,.s 46,.s 46],[.s 49,.s 49,.s 49,.s 49],[.s 68,.s 68,.s 68,.s 68]],[.s 26 5,.s 26 5,.s 26 5,.s 26 5]⟩,
⟨-3,-2,9,20,[[.s 29,.s 29,.s 29,.s 29],[.s 47,.s 47,.s 47,.s 47],[.s 48,.s 48,.s 48,.s 48],[.s 67,.s 67,.s 67,.s 67],[.s 68,.s 68,.s 68,.s 68],[.s 69,.s 69,.s 69,.s 69]],[.s 48 4,.s 48 4,.s 48 4,.s 48 4]⟩,
⟨-2,-3,0,34,[[.s 124,.s 124,.s 124,.s 124],[.s 30,.s 30,.s 30,.s 30],[.s 134,.s 134,.s 134,.s 134],[.s 52,.s 52,.s 52,.s 52],[.s 70,.s 70,.s 70,.s 70]],[.s 52 2,.s 52 2,.s 52 2,.s 52 2]⟩,
⟨-2,-3,1,26,[[.s 31,.s 31,.s 31,.s 31],[.s 34,.s 34,.s 34,.s 34],[.s 53,.s 53,.s 53,.s 53],[.s 54,.s 54,.s 54,.s 54],[.s 71,.s 71,.s 71,.s 71]],[.s 34 3,.s 34 3,.s 34 3,.s 34 3]⟩,
⟨-2,-3,2,33,[[.s 32,.s 32,.s 32,.s 32],[.s 35,.s 35,.s 35,.s 35],[.s 50,.s 50,.s 50,.s 50],[.s 55,.s 55,.s 55,.s 55],[.s 72,.s 72,.s 72,.s 72]],[.s 35 3,.s 35 3,.s 35 3,.s 35 3]⟩,
⟨-2,-3,3,27,[[.s 33,.s 33,.s 33,.s 33],[.s 36,.s 36,.s 36,.s 36],[.s 51,.s 51,.s 51,.s 51],[.s 56,.s 56,.s 56,.s 56],[.s 73,.s 73,.s 73,.s 73]],[.s 51 2,.s 51 2,.s 51 2,.s 51 2]⟩,
⟨-2,-3,4,25,[[.s 34,.s 34,.s 34,.s 34],[.s 51,.s 51,.s 51,.s 51],[.s 60,.s 60,.s 60,.s 60],[.s 71,.s 71,.s 71,.s 71],[.s 74,.s 74,.s 74,.s 74],[.s 80,.s 80,.s 80,.s 80]],[.s 60 2,.s 60 2,.s 60 2,.s 60 2]⟩,
⟨-2,-3,5,32,[[.s 35,.s 35,.s 35,.s 35],[.s 52,.s 52,.s 52,.s 52],[.s 57,.s 57,.s 57,.s 57],[.s 72,.s 72,.s 72,.s 72],[.s 75,.s 75,.s 75,.s 75],[.s 77,.s 77,.s 77,.s 77]],[.s 57 3,.s 57 3,.s 57 3,.s 57 3]⟩,
⟨-2,-3,6,28,[[.s 36,.s 36,.s 36,.s 36],[.s 53,.s 53,.s 53,.s 53],[.s 58,.s 58,.s 58,.s 58],[.s 73,.s 73,.s 73,.s 73],[.s 76,.s 76,.s 76,.s 76],[.s 78,.s 78,.s 78,.s 78]],[.s 53 3,.s 53 3,.s 53 3,.s 53 3]⟩,
⟨-2,-3,7,31,[[.s 35,.s 35,.s 35,.s 35],[.s 37,.s 37,.s 37,.s 37],[.s 39,.s 39,.s 39,.s 39],[.s 55,.s 55,.s 55,.s 55],[.s 59,.s 59,.s 59,.s 59],[.s 77,.s 77,.s 77,.s 77]],[.s 39 3,.s 39 3,.s 39 3,.s 39 3]⟩,
⟨-2,-3,8,29,[[.s 36,.s 36,.s 36,.s 36],[.s 38,.s 38,.s 38,.s 38],[.s 39,.s 39,.s 39,.s 39],[.s 56,.s 56,.s 56,.s 56],[.s 59,.s 59,.s 59,.s 59],[.s 78,.s 78,.s 78,.s 78]],[.s 36 5,.s 36 5,.s 36 5,.s 36 5]⟩,
⟨-2,-3,9,30,[[.s 39,.s 39,.s 39,.s 39],[.s 57,.s 57,.s 57,.s 57],[.s 58,.s 58,.s 58,.s 58],[.s 77,.s 77,.s 77,.s 77],[.s 78,.s 78,.s 78,.s 78],[.s 79,.s 79,.s 79,.s 79]],[.s 58 4,.s 58 4,.s 58 4,.s 58 4]⟩,
⟨-2,-2,0,24,[[.s 34,.s 34,.s 34,.s 34],[.s 40,.s 40,.s 40,.s 40],[.s 54,.s 54,.s 54,.s 54],[.s 62,.s 62,.s 62,.s 62],[.s 80,.s 80,.s 80,.s 80]],[.s 62 2,.s 62 2,.s 62 2,.s 62 2]⟩,
⟨-2,-2,1,16,[[.s 41,.s 41,.s 41,.s 41],[.s 44,.s 44,.s 44,.s 44],[.s 63,.s 63,.s 63,.s 63],[.s 64,.s 64,.s 64,.s 64],[.s 81,.s 81,.s 81,.s 81]],[.s 44 3,.s 44 3,.s 44 3,.s 44 3]⟩,
⟨-2,-2,2,23,[[.s 42,.s 42,.s 42,.s 42],[.s 45,.s 45,.s 45,.s 45],[.s 60,.s 60,.s 60,.s 60],[.s 65,.s 65,.s 65,.s 65],[.s 82,.s 82,.s 82,.s 82]],[.s 45 3,.s 45 3,.s 45 3,.s 45 3]⟩,
⟨-2,-2,3,17,[[.s 43,.s 43,.s 43,.s 43],[.s 46,.s 46,.s 46,.s 46],[.s 61,.s 61,.s 61,.s 61],[.s 66,.s 66,.s 66,.s 66],[.s 83,.s 83,.s 83,.s 83]],[.s 61 2,.s 61 2,.s 61 2,.s 61 2]⟩,
⟨-2,-2,4,15,[[.s 44,.s 44,.s 44,.s 44],[.s 61,.s 61,.s 61,.s 61],[.g 14 0,.s 0,.f ⟨14,0,0,1,1,0,0,0,0⟩,.s 0],[.s 81,.s 81,.s 81,.s 81],[.s 84,.s 84,.s 84,.s 84],[.g 14 10,.s 10,.f ⟨14,10,0,1,1,0,0,0,0⟩,.s 10]],[.f ⟨14,0,0,0,0,0,0,0,2⟩,.s 0 2,.f ⟨14,0,0,1,1,0,0,0,2⟩,.s 0 2]⟩,
⟨-2,-2,5,22,[[.s 45,.s 45,.s 45,.s 45],[.s 62,.s 62,.s 62,.s 62],[.s 67,.s 67,.s 67,.s 67],[.s 82,.s 82,.s 82,.s 82],[.s 85,.s 85,.s 85,.s 85],[.s 87,.s 87,.s 87,.s 87]],[.s 67 3,.s 67 3,.s 67 3,.s 67 3]⟩,
⟨-2,-2,6,18,[[.s 46,.s 46,.s 46,.s 46],[.s 63,.s 63,.s 63,.s 63],[.s 68,.s 68,.s 68,.s 68],[.s 83,.s 83,.s 83,.s 83],[.s 86,.s 86,.s 86,.s 86],[.s 88,.s 88,.s 88,.s 88]],[.s 63 3,.s 63 3,.s 63 3,.s 63 3]⟩,
⟨-2,-2,7,21,[[.s 45,.s 45,.s 45,.s 45],[.s 47,.s 47,.s 47,.s 47],[.s 49,.s 49,.s 49,.s 49],[.s 65,.s 65,.s 65,.s 65],[.s 69,.s 69,.s 69,.s 69],[.s 87,.s 87,.s 87,.s 87]],[.s 49 3,.s 49 3,.s 49 3,.s 49 3]⟩,
⟨-2,-2,8,19,[[.s 46,.s 46,.s 46,.s 46],[.s 48,.s 48,.s 48,.s 48],[.s 49,.s 49,.s 49,.s 49],[.s 66,.s 66,.s 66,.s 66],[.s 69,.s 69,.s 69,.s 69],[.s 88,.s 88,.s 88,.s 88]],[.s 46 5,.s 46 5,.s 46 5,.s 46 5]⟩,
⟨-2,-2,9,20,[[.s 49,.s 49,.s 49,.s 49],[.s 67,.s 67,.s 67,.s 67],[.s 68,.s 68,.s 68,.s 68],[.s 87,.s 87,.s 87,.s 87],[.s 88,.s 88,.s 88,.s 88],[.s 89,.s 89,.s 89,.s 89]],[.s 68 4,.s 68 4,.s 68 4,.s 68 4]⟩,
⟨-1,-3,0,34,[[.s 134,.s 134,.s 134,.s 134],[.s 50,.s 50,.s 50,.s 50],[.s 144,.s 144,.s 144,.s 144],[.s 72,.s 72,.s 72,.s 72],[.s 90,.s 90,.s 90,.s 90]],[.s 72 2,.s 72 2,.s 72 2,.s 72 2]⟩,
⟨-1,-3,1,26,[[.s 51,.s 51,.s 51,.s 51],[.s 54,.s 54,.s 54,.s 54],[.s 73,.s 73,.s 73,.s 73],[.s 74,.s 74,.s 74,.s 74],[.s 91,.s 91,.s 91,.s 91]],[.s 54 3,.s 54 3,.s 54 3,.s 54 3]⟩,
⟨-1,-3,2,33,[[.s 52,.s 52,.s 52,.s 52],[.s 55,.s 55,.s 55,.s 55],[.s 70,.s 70,.s 70,.s 70],[.s 75,.s 75,.s 75,.s 75],[.s 92,.s 92,.s 92,.s 92]],[.s 55 3,.s 55 3,.s 55 3,.s 55 3]⟩,
⟨-1,-3,3,27,[[.s 53,.s 53,.s 53,.s 53],[.s 56,.s 56,.s 56,.s 56],[.s 71,.s 71,.s 71,.s 71],[.s 76,.s 76,.s 76,.s 76],[.s 93,.s 93,.s 93,.s 93]],[.s 71 2,.s 71 2,.s 71 2,.s 71 2]⟩,
⟨-1,-3,4,25,[[.s 54,.s 54,.s 54,.s 54],[.s 71,.s 71,.s 71,.s 71],[.s 80,.s 80,.s 80,.s 80],[.s 91,.s 91,.s 91,.s 91],[.s 94,.s 94,.s 94,.s 94],[.s 100,.s 100,.s 100,.s 100]],[.s 80 2,.s 80 2,.s 80 2,.s 80 2]⟩,
⟨-1,-3,5,32,[[.s 55,.s 55,.s 55,.s 55],[.s 72,.s 72,.s 72,.s 72],[.s 77,.s 77,.s 77,.s 77],[.s 92,.s 92,.s 92,.s 92],[.s 95,.s 95,.s 95,.s 95],[.s 97,.s 97,.s 97,.s 97]],[.s 77 3,.s 77 3,.s 77 3,.s 77 3]⟩,
⟨-1,-3,6,28,[[.s 56,.s 56,.s 56,.s 56],[.s 73,.s 73,.s 73,.s 73],[.s 78,.s 78,.s 78,.s 78],[.s 93,.s 93,.s 93,.s 93],[.s 96,.s 96,.s 96,.s 96],[.s 98,.s 98,.s 98,.s 98]],[.s 73 3,.s 73 3,.s 73 3,.s 73 3]⟩,
⟨-1,-3,7,31,[[.s 55,.s 55,.s 55,.s 55],[.s 57,.s 57,.s 57,.s 57],[.s 59,.s 59,.s 59,.s 59],[.s 75,.s 75,.s 75,.s 75],[.s 79,.s 79,.s 79,.s 79],[.s 97,.s 97,.s 97,.s 97]],[.s 59 3,.s 59 3,.s 59 3,.s 59 3]⟩,
⟨-1,-3,8,29,[[.s 56,.s 56,.s 56,.s 56],[.s 58,.s 58,.s 58,.s 58],[.s 59,.s 59,.s 59,.s 59],[.s 76,.s 76,.s 76,.s 76],[.s 79,.s 79,.s 79,.s 79],[.s 98,.s 98,.s 98,.s 98]],[.s 56 5,.s 56 5,.s 56 5,.s 56 5]⟩,
⟨-1,-3,9,30,[[.s 59,.s 59,.s 59,.s 59],[.s 77,.s 77,.s 77,.s 77],[.s 78,.s 78,.s 78,.s 78],[.s 97,.s 97,.s 97,.s 97],[.s 98,.s 98,.s 98,.s 98],[.s 99,.s 99,.s 99,.s 99]],[.s 78 4,.s 78 4,.s 78 4,.s 78 4]⟩,
⟨-1,-2,0,24,[[.s 54,.s 54,.s 54,.s 54],[.s 60,.s 60,.s 60,.s 60],[.s 74,.s 74,.s 74,.s 74],[.s 82,.s 82,.s 82,.s 82],[.s 100,.s 100,.s 100,.s 100]],[.s 82 2,.s 82 2,.s 82 2,.s 82 2]⟩,
⟨-1,-2,1,16,[[.s 61,.s 61,.s 61,.s 61],[.s 64,.s 64,.s 64,.s 64],[.s 83,.s 83,.s 83,.s 83],[.s 84,.s 84,.s 84,.s 84],[.s 101,.s 101,.s 101,.s 101]],[.s 64 3,.s 64 3,.s 64 3,.s 64 3]⟩,
⟨-1,-2,2,23,[[.s 62,.s 62,.s 62,.s 62],[.s 65,.s 65,.s 65,.s 65],[.s 80,.s 80,.s 80,.s 80],[.s 85,.s 85,.s 85,.s 85],[.s 102,.s 102,.s 102,.s 102]],[.s 65 3,.s 65 3,.s 65 3,.s 65 3]⟩,
⟨-1,-2,3,17,[[.s 63,.s 63,.s 63,.s 63],[.s 66,.s 66,.s 66,.s 66],[.s 81,.s 81,.s 81,.s 81],[.s 86,.s 86,.s 86,.s 86],[.s 103,.s 103,.s 103,.s 103]],[.s 81 2,.s 81 2,.s 81 2,.s 81 2]⟩,
⟨-1,-2,4,15,[[.s 64,.s 64,.s 64,.s 64],[.s 81,.s 81,.s 81,.s 81],[.g 14 10,.s 10,.f ⟨14,10,0,1,1,0,0,0,0⟩,.s 10],[.s 101,.s 101,.s 101,.s 101],[.s 104,.s 104,.s 104,.s 104],[.g 14 20,.s 20,.f ⟨14,20,0,1,1,0,0,0,0⟩,.s 20]],[.f ⟨14,10,0,0,0,0,0,0,2⟩,.s 10 2,.f ⟨14,10,0,1,1,0,0,0,2⟩,.s 10 2]⟩,
⟨-1,-2,5,22,[[.s 65,.s 65,.s 65,.s 65],[.s 82,.s 82,.s 82,.s 82],[.s 87,.s 87,.s 87,.s 87],[.s 102,.s 102,.s 102,.s 102],[.s 105,.s 105,.s 105,.s 105],[.s 107,.s 107,.s 107,.s 107]],[.s 87 3,.s 87 3,.s 87 3,.s 87 3]⟩,
⟨-1,-2,6,18,[[.s 66,.s 66,.s 66,.s 66],[.s 83,.s 83,.s 83,.s 83],[.s 88,.s 88,.s 88,.s 88],[.s 103,.s 103,.s 103,.s 103],[.s 106,.s 106,.s 106,.s 106],[.s 108,.s 108,.s 108,.s 108]],[.s 83 3,.s 83 3,.s 83 3,.s 83 3]⟩,
⟨-1,-2,7,21,[[.s 65,.s 65,.s 65,.s 65],[.s 67,.s 67,.s 67,.s 67],[.s 69,.s 69,.s 69,.s 69],[.s 85,.s 85,.s 85,.s 85],[.s 89,.s 89,.s 89,.s 89],[.s 107,.s 107,.s 107,.s 107]],[.s 69 3,.s 69 3,.s 69 3,.s 69 3]⟩,
⟨-1,-2,8,19,[[.s 66,.s 66,.s 66,.s 66],[.s 68,.s 68,.s 68,.s 68],[.s 69,.s 69,.s 69,.s 69],[.s 86,.s 86,.s 86,.s 86],[.s 89,.s 89,.s 89,.s 89],[.s 108,.s 108,.s 108,.s 108]],[.s 66 5,.s 66 5,.s 66 5,.s 66 5]⟩,
⟨-1,-2,9,20,[[.s 69,.s 69,.s 69,.s 69],[.s 87,.s 87,.s 87,.s 87],[.s 88,.s 88,.s 88,.s 88],[.s 107,.s 107,.s 107,.s 107],[.s 108,.s 108,.s 108,.s 108],[.s 109,.s 109,.s 109,.s 109]],[.s 88 4,.s 88 4,.s 88 4,.s 88 4]⟩,
⟨0,-3,0,34,[[.s 144,.s 144,.s 144,.s 144],[.s 70,.s 70,.s 70,.s 70],[.s 154,.s 154,.s 154,.s 154],[.s 92,.s 92,.s 92,.s 92],[.s 120,.s 120,.s 120,.s 120]],[.s 92 2,.s 92 2,.s 92 2,.s 92 2]⟩,
⟨0,-3,1,26,[[.s 71,.s 71,.s 71,.s 71],[.s 74,.s 74,.s 74,.s 74],[.s 93,.s 93,.s 93,.s 93],[.s 94,.s 94,.s 94,.s 94],[.s 121,.s 121,.s 121,.s 121]],[.s 74 3,.s 74 3,.s 74 3,.s 74 3]⟩,
⟨0,-3,2,33,[[.s 72,.s 72,.s 72,.s 72],[.s 75,.s 75,.s 75,.s 75],[.s 90,.s 90,.s 90,.s 90],[.s 95,.s 95,.s 95,.s 95],[.s 122,.s 122,.s 122,.s 122]],[.s 75 3,.s 75 3,.s 75 3,.s 75 3]⟩,
⟨0,-3,3,27,[[.s 73,.s 73,.s 73,.s 73],[.s 76,.s 76,.s 76,.s 76],[.s 91,.s 91,.s 91,.s 91],[.s 96,.s 96,.s 96,.s 96],[.s 123,.s 123,.s 123,.s 123]],[.s 91 2,.s 91 2,.s 91 2,.s 91 2]⟩,
⟨0,-3,4,25,[[.s 74,.s 74,.s 74,.s 74],[.s 91,.s 91,.s 91,.s 91],[.s 100,.s 100,.s 100,.s 100],[.s 121,.s 121,.s 121,.s 121],[.s 124,.s 124,.s 124,.s 124],[.g 14 30,.s 30,.f ⟨14,30,0,1,1,0,0,0,0⟩,.s 30]],[.s 100 2,.s 100 2,.s 100 2,.s 100 2]⟩,
⟨0,-3,5,32,[[.s 75,.s 75,.s 75,.s 75],[.s 92,.s 92,.s 92,.s 92],[.s 97,.s 97,.s 97,.s 97],[.s 122,.s 122,.s 122,.s 122],[.s 125,.s 125,.s 125,.s 125],[.s 127,.s 127,.s 127,.s 127]],[.s 97 3,.s 97 3,.s 97 3,.s 97 3]⟩,
⟨0,-3,6,28,[[.s 76,.s 76,.s 76,.s 76],[.s 93,.s 93,.s 93,.s 93],[.s 98,.s 98,.s 98,.s 98],[.s 123,.s 123,.s 123,.s 123],[.s 126,.s 126,.s 126,.s 126],[.s 128,.s 128,.s 128,.s 128]],[.s 93 3,.s 93 3,.s 93 3,.s 93 3]⟩,
⟨0,-3,7,31,[[.s 75,.s 75,.s 75,.s 75],[.s 77,.s 77,.s 77,.s 77],[.s 79,.s 79,.s 79,.s 79],[.s 95,.s 95,.s 95,.s 95],[.s 99,.s 99,.s 99,.s 99],[.s 127,.s 127,.s 127,.s 127]],[.s 79 3,.s 79 3,.s 79 3,.s 79 3]⟩,
⟨0,-3,8,29,[[.s 76,.s 76,.s 76,.s 76],[.s 78,.s 78,.s 78,.s 78],[.s 79,.s 79,.s 79,.s 79],[.s 96,.s 96,.s 96,.s 96],[.s 99,.s 99,.s 99,.s 99],[.s 128,.s 128,.s 128,.s 128]],[.s 76 5,.s 76 5,.s 76 5,.s 76 5]⟩,
⟨0,-3,9,30,[[.s 79,.s 79,.s 79,.s 79],[.s 97,.s 97,.s 97,.s 97],[.s 98,.s 98,.s 98,.s 98],[.s 127,.s 127,.s 127,.s 127],[.s 128,.s 128,.s 128,.s 128],[.s 129,.s 129,.s 129,.s 129]],[.s 98 4,.s 98 4,.s 98 4,.s 98 4]⟩,
⟨0,-2,0,24,[[.s 74,.s 74,.s 74,.s 74],[.s 80,.s 80,.s 80,.s 80],[.s 94,.s 94,.s 94,.s 94],[.s 102,.s 102,.s 102,.s 102],[.g 14 30,.s 30,.f ⟨14,30,0,1,1,0,0,0,0⟩,.s 30]],[.s 102 2,.s 102 2,.s 102 2,.s 102 2]⟩,
⟨0,-2,1,16,[[.s 81,.s 81,.s 81,.s 81],[.s 84,.s 84,.s 84,.s 84],[.s 103,.s 103,.s 103,.s 103],[.s 104,.s 104,.s 104,.s 104],[.g 14 31,.s 31,.f ⟨14,31,0,1,1,0,0,0,0⟩,.s 31]],[.s 84 3,.s 84 3,.s 84 3,.s 84 3]⟩,
⟨0,-2,2,23,[[.s 82,.s 82,.s 82,.s 82],[.s 85,.s 85,.s 85,.s 85],[.s 100,.s 100,.s 100,.s 100],[.s 105,.s 105,.s 105,.s 105],[.g 14 32,.s 32,.f ⟨14,32,0,1,1,0,0,0,0⟩,.s 32]],[.s 85 3,.s 85 3,.s 85 3,.s 85 3]⟩,
⟨0,-2,3,17,[[.s 83,.s 83,.s 83,.s 83],[.s 86,.s 86,.s 86,.s 86],[.s 101,.s 101,.s 101,.s 101],[.s 106,.s 106,.s 106,.s 106],[.g 14 33,.s 33,.f ⟨14,33,0,1,1,0,0,0,0⟩,.s 33]],[.s 101 2,.s 101 2,.s 101 2,.s 101 2]⟩,
⟨0,-2,4,15,[[.s 84,.s 84,.s 84,.s 84],[.s 101,.s 101,.s 101,.s 101],[.g 14 20,.s 20,.f ⟨14,20,0,1,1,0,0,0,0⟩,.s 20],[.g 14 31,.s 31,.f ⟨14,31,0,1,1,0,0,0,0⟩,.s 31],[.g 14 34,.s 34,.f ⟨14,34,0,1,1,0,0,0,0⟩,.s 34],[.g 14 40,.s 40,.f ⟨14,40,0,1,1,0,0,0,0⟩,.s 40]],[.f ⟨14,20,0,0,0,0,0,0,2⟩,.s 20 2,.f ⟨14,20,0,1,1,0,0,0,2⟩,.s 20 2]⟩,
⟨0,-2,5,22,[[.s 85,.s 85,.s 85,.s 85],[.s 102,.s 102,.s 102,.s 102],[.s 107,.s 107,.s 107,.s 107],[.g 14 32,.s 32,.f ⟨14,32,0,1,1,0,0,0,0⟩,.s 32],[.g 14 35,.s 35,.f ⟨14,35,0,1,1,0,0,0,0⟩,.s 35],[.g 14 37,.s 37,.f ⟨14,37,0,1,1,0,0,0,0⟩,.s 37]],[.s 107 3,.s 107 3,.s 107 3,.s 107 3]⟩,
⟨0,-2,6,18,[[.s 86,.s 86,.s 86,.s 86],[.s 103,.s 103,.s 103,.s 103],[.s 108,.s 108,.s 108,.s 108],[.g 14 33,.s 33,.f ⟨14,33,0,1,1,0,0,0,0⟩,.s 33],[.g 14 36,.s 36,.f ⟨14,36,0,1,1,0,0,0,0⟩,.s 36],[.g 14 38,.s 38,.f ⟨14,38,0,1,1,0,0,0,0⟩,.s 38]],[.s 103 3,.s 103 3,.s 103 3,.s 103 3]⟩,
⟨0,-2,7,21,[[.s 85,.s 85,.s 85,.s 85],[.s 87,.s 87,.s 87,.s 87],[.s 89,.s 89,.s 89,.s 89],[.s 105,.s 105,.s 105,.s 105],[.s 109,.s 109,.s 109,.s 109],[.g 14 37,.s 37,.f ⟨14,37,0,1,1,0,0,0,0⟩,.s 37]],[.s 89 3,.s 89 3,.s 89 3,.s 89 3]⟩,
⟨0,-2,8,19,[[.s 86,.s 86,.s 86,.s 86],[.s 88,.s 88,.s 88,.s 88],[.s 89,.s 89,.s 89,.s 89],[.s 106,.s 106,.s 106,.s 106],[.s 109,.s 109,.s 109,.s 109],[.g 14 38,.s 38,.f ⟨14,38,0,1,1,0,0,0,0⟩,.s 38]],[.s 86 5,.s 86 5,.s 86 5,.s 86 5]⟩,
⟨0,-2,9,20,[[.s 89,.s 89,.s 89,.s 89],[.s 107,.s 107,.s 107,.s 107],[.s 108,.s 108,.s 108,.s 108],[.g 14 37,.s 37,.f ⟨14,37,0,1,1,0,0,0,0⟩,.s 37],[.g 14 38,.s 38,.f ⟨14,38,0,1,1,0,0,0,0⟩,.s 38],[.g 14 39,.s 39,.f ⟨14,39,0,1,1,0,0,0,0⟩,.s 39]],[.s 108 4,.s 108 4,.s 108 4,.s 108 4]⟩,
⟨1,-4,0,44,[[.s 24,.s 24,.s 24,.s 24],[.s 150,.s 150,.s 150,.s 150],[.s 44,.s 44,.s 44,.s 44],[.s 112,.s 112,.s 112,.s 112],[.s 0,.s 0,.s 0,.s 0]],[.s 112 2,.s 112 2,.s 112 2,.s 112 2]⟩,
⟨1,-4,1,36,[[.s 151,.s 151,.s 151,.s 151],[.s 154,.s 154,.s 154,.s 154],[.s 113,.s 113,.s 113,.s 113],[.s 114,.s 114,.s 114,.s 114],[.s 1,.s 1,.s 1,.s 1]],[.s 154 3,.s 154 3,.s 154 3,.s 154 3]⟩,
⟨1,-4,2,43,[[.s 152,.s 152,.s 152,.s 152],[.s 155,.s 155,.s 155,.s 155],[.s 110,.s 110,.s 110,.s 110],[.s 115,.s 115,.s 115,.s 115],[.s 2,.s 2,.s 2,.s 2]],[.s 155 3,.s 155 3,.s 155 3,.s 155 3]⟩,
⟨1,-4,3,37,[[.s 153,.s 153,.s 153,.s 153],[.s 156,.s 156,.s 156,.s 156],[.s 111,.s 111,.s 111,.s 111],[.s 116,.s 116,.s 116,.s 116],[.s 3,.s 3,.s 3,.s 3]],[.s 111 2,.s 111 2,.s 111 2,.s 111 2]⟩,
⟨1,-4,4,35,[[.s 154,.s 154,.s 154,.s 154],[.s 111,.s 111,.s 111,.s 111],[.s 120,.s 120,.s 120,.s 120],[.s 1,.s 1,.s 1,.s 1],[.s 4,.s 4,.s 4,.s 4],[.s 130,.s 130,.s 130,.s 130]],[.s 120 2,.s 120 2,.s 120 2,.s 120 2]⟩,
⟨1,-4,5,42,[[.s 155,.s 155,.s 155,.s 155],[.s 112,.s 112,.s 112,.s 112],[.s 117,.s 117,.s 117,.s 117],[.s 2,.s 2,.s 2,.s 2],[.s 5,.s 5,.s 5,.s 5],[.s 7,.s 7,.s 7,.s 7]],[.s 117 3,.s 117 3,.s 117 3,.s 117 3]⟩,
⟨1,-4,6,38,[[.s 156,.s 156,.s 156,.s 156],[.s 113,.s 113,.s 113,.s 113],[.s 118,.s 118,.s 118,.s 118],[.s 3,.s 3,.s 3,.s 3],[.s 6,.s 6,.s 6,.s 6],[.s 8,.s 8,.s 8,.s 8]],[.s 113 3,.s 113 3,.s 113 3,.s 113 3]⟩,
⟨1,-4,7,41,[[.s 155,.s 155,.s 155,.s 155],[.s 157,.s 157,.s 157,.s 157],[.s 159,.s 159,.s 159,.s 159],[.s 115,.s 115,.s 115,.s 115],[.s 119,.s 119,.s 119,.s 119],[.s 7,.s 7,.s 7,.s 7]],[.s 159 3,.s 159 3,.s 159 3,.s 159 3]⟩,
⟨1,-4,8,39,[[.s 156,.s 156,.s 156,.s 156],[.s 158,.s 158,.s 158,.s 158],[.s 159,.s 159,.s 159,.s 159],[.s 116,.s 116,.s 116,.s 116],[.s 119,.s 119,.s 119,.s 119],[.s 8,.s 8,.s 8,.s 8]],[.s 156 5,.s 156 5,.s 156 5,.s 156 5]⟩,
⟨1,-4,9,40,[[.s 159,.s 159,.s 159,.s 159],[.s 117,.s 117,.s 117,.s 117],[.s 118,.s 118,.s 118,.s 118],[.s 7,.s 7,.s 7,.s 7],[.s 8,.s 8,.s 8,.s 8],[.s 9,.s 9,.s 9,.s 9]],[.s 118 4,.s 118 4,.s 118 4,.s 118 4]⟩,
⟨1,-3,0,34,[[.s 154,.s 154,.s 154,.s 154],[.s 90,.s 90,.s 90,.s 90],[.s 114,.s 114,.s 114,.s 114],[.s 122,.s 122,.s 122,.s 122],[.s 130,.s 130,.s 130,.s 130]],[.s 122 2,.s 122 2,.s 122 2,.s 122 2]⟩,
⟨1,-3,1,26,[[.s 91,.s 91,.s 91,.s 91],[.s 94,.s 94,.s 94,.s 94],[.s 123,.s 123,.s 123,.s 123],[.s 124,.s 124,.s 124,.s 124],[.s 131,.s 131,.s 131,.s 131]],[.s 94 3,.s 94 3,.s 94 3,.s 94 3]⟩,
⟨1,-3,2,33,[[.s 92,.s 92,.s 92,.s 92],[.s 95,.s 95,.s 95,.s 95],[.s 120,.s 120,.s 120,.s 120],[.s 125,.s 125,.s 125,.s 125],[.s 132,.s 132,.s 132,.s 132]],[.s 95 3,.s 95 3,.s 95 3,.s 95 3]⟩,
⟨1,-3,3,27,[[.s 93,.s 93,.s 93,.s 93],[.s 96,.s 96,.s 96,.s 96],[.s 121,.s 121,.s 121,.s 121],[.s 126,.s 126,.s 126,.s 126],[.s 133,.s 133,.s 133,.s 133]],[.s 121 2,.s 121 2,.s 121 2,.s 121 2]⟩,
⟨1,-3,4,25,[[.s 94,.s 94,.s 94,.s 94],[.s 121,.s 121,.s 121,.s 121],[.g 14 30,.s 30,.f ⟨14,30,0,1,1,0,0,0,0⟩,.s 30],[.s 131,.s 131,.s 131,.s 131],[.s 134,.s 134,.s 134,.s 134],[.g 14 50,.s 50,.f ⟨14,50,0,1,1,0,0,0,0⟩,.s 50]],[.f ⟨14,30,0,0,0,0,0,0,2⟩,.s 30 2,.f ⟨14,30,0,1,1,0,0,0,2⟩,.s 30 2]⟩,
⟨1,-3,5,32,[[.s 95,.s 95,.s 95,.s 95],[.s 122,.s 122,.s 122,.s 122],[.s 127,.s 127,.s 127,.s 127],[.s 132,.s 132,.s 132,.s 132],[.s 135,.s 135,.s 135,.s 135],[.s 137,.s 137,.s 137,.s 137]],[.s 127 3,.s 127 3,.s 127 3,.s 127 3]⟩,
⟨1,-3,6,28,[[.s 96,.s 96,.s 96,.s 96],[.s 123,.s 123,.s 123,.s 123],[.s 128,.s 128,.s 128,.s 128],[.s 133,.s 133,.s 133,.s 133],[.s 136,.s 136,.s 136,.s 136],[.s 138,.s 138,.s 138,.s 138]],[.s 123 3,.s 123 3,.s 123 3,.s 123 3]⟩,
⟨1,-3,7,31,[[.s 95,.s 95,.s 95,.s 95],[.s 97,.s 97,.s 97,.s 97],[.s 99,.s 99,.s 99,.s 99],[.s 125,.s 125,.s 125,.s 125],[.s 129,.s 129,.s 129,.s 129],[.s 137,.s 137,.s 137,.s 137]],[.s 99 3,.s 99 3,.s 99 3,.s 99 3]⟩,
⟨1,-3,8,29,[[.s 96,.s 96,.s 96,.s 96],[.s 98,.s 98,.s 98,.s 98],[.s 99,.s 99,.s 99,.s 99],[.s 126,.s 126,.s 126,.s 126],[.s 129,.s 129,.s 129,.s 129],[.s 138,.s 138,.s 138,.s 138]],[.s 96 5,.s 96 5,.s 96 5,.s 96 5]⟩,
⟨1,-3,9,30,[[.s 99,.s 99,.s 99,.s 99],[.s 127,.s 127,.s 127,.s 127],[.s 128,.s 128,.s 128,.s 128],[.s 137,.s 137,.s 137,.s 137],[.s 138,.s 138,.s 138,.s 138],[.s 139,.s 139,.s 139,.s 139]],[.s 128 4,.s 128 4,.s 128 4,.s 128 4]⟩,
⟨2,-3,0,34,[[.s 114,.s 114,.s 114,.s 114],[.s 120,.s 120,.s 120,.s 120],[.s 4,.s 4,.s 4,.s 4],[.s 132,.s 132,.s 132,.s 132],[.s 140,.s 140,.s 140,.s 140]],[.s 132 2,.s 132 2,.s 132 2,.s 132 2]⟩,
⟨2,-3,1,26,[[.s 121,.s 121,.s 121,.s 121],[.s 124,.s 124,.s 124,.s 124],[.s 133,.s 133,.s 133,.s 133],[.s 134,.s 134,.s 134,.s 134],[.s 141,.s 141,.s 141,.s 141]],[.s 124 3,.s 124 3,.s 124 3,.s 124 3]⟩,
⟨2,-3,2,33,[[.s 122,.s 122,.s 122,.s 122],[.s 125,.s 125,.s 125,.s 125],[.s 130,.s 130,.s 130,.s 130],[.s 135,.s 135,.s 135,.s 135],[.s 142,.s 142,.s 142,.s 142]],[.s 125 3,.s 125 3,.s 125 3,.s 125 3]⟩,
⟨2,-3,3,27,[[.s 123,.s 123,.s 123,.s 123],[.s 126,.s 126,.s 126,.s 126],[.s 131,.s 131,.s 131,.s 131],[.s 136,.s 136,.s 136,.s 136],[.s 143,.s 143,.s 143,.s 143]],[.s 131 2,.s 131 2,.s 131 2,.s 131 2]⟩,
⟨2,-3,4,25,[[.s 124,.s 124,.s 124,.s 124],[.s 131,.s 131,.s 131,.s 131],[.g 14 50,.s 50,.f ⟨14,50,0,1,1,0,0,0,0⟩,.s 50],[.s 141,.s 141,.s 141,.s 141],[.s 144,.s 144,.s 144,.s 144],[.g 14 70,.s 70,.f ⟨14,70,0,1,1,0,0,0,0⟩,.s 70]],[.f ⟨14,50,0,0,0,0,0,0,2⟩,.s 50 2,.f ⟨14,50,0,1,1,0,0,0,2⟩,.s 50 2]⟩,
⟨2,-3,5,32,[[.s 125,.s 125,.s 125,.s 125],[.s 132,.s 132,.s 132,.s 132],[.s 137,.s 137,.s 137,.s 137],[.s 142,.s 142,.s 142,.s 142],[.s 145,.s 145,.s 145,.s 145],[.s 147,.s 147,.s 147,.s 147]],[.s 137 3,.s 137 3,.s 137 3,.s 137 3]⟩,
⟨2,-3,6,28,[[.s 126,.s 126,.s 126,.s 126],[.s 133,.s 133,.s 133,.s 133],[.s 138,.s 138,.s 138,.s 138],[.s 143,.s 143,.s 143,.s 143],[.s 146,.s 146,.s 146,.s 146],[.s 148,.s 148,.s 148,.s 148]],[.s 133 3,.s 133 3,.s 133 3,.s 133 3]⟩,
⟨2,-3,7,31,[[.s 125,.s 125,.s 125,.s 125],[.s 127,.s 127,.s 127,.s 127],[.s 129,.s 129,.s 129,.s 129],[.s 135,.s 135,.s 135,.s 135],[.s 139,.s 139,.s 139,.s 139],[.s 147,.s 147,.s 147,.s 147]],[.s 129 3,.s 129 3,.s 129 3,.s 129 3]⟩,
⟨2,-3,8,29,[[.s 126,.s 126,.s 126,.s 126],[.s 128,.s 128,.s 128,.s 128],[.s 129,.s 129,.s 129,.s 129],[.s 136,.s 136,.s 136,.s 136],[.s 139,.s 139,.s 139,.s 139],[.s 148,.s 148,.s 148,.s 148]],[.s 126 5,.s 126 5,.s 126 5,.s 126 5]⟩,
⟨2,-3,9,30,[[.s 129,.s 129,.s 129,.s 129],[.s 137,.s 137,.s 137,.s 137],[.s 138,.s 138,.s 138,.s 138],[.s 147,.s 147,.s 147,.s 147],[.s 148,.s 148,.s 148,.s 148],[.s 149,.s 149,.s 149,.s 149]],[.s 138 4,.s 138 4,.s 138 4,.s 138 4]⟩,
⟨3,-3,0,34,[[.s 4,.s 4,.s 4,.s 4],[.s 130,.s 130,.s 130,.s 130],[.s 14,.s 14,.s 14,.s 14],[.s 142,.s 142,.s 142,.s 142],[.s 150,.s 150,.s 150,.s 150]],[.s 142 2,.s 142 2,.s 142 2,.s 142 2]⟩,
⟨3,-3,1,26,[[.s 131,.s 131,.s 131,.s 131],[.s 134,.s 134,.s 134,.s 134],[.s 143,.s 143,.s 143,.s 143],[.s 144,.s 144,.s 144,.s 144],[.s 151,.s 151,.s 151,.s 151]],[.s 134 3,.s 134 3,.s 134 3,.s 134 3]⟩,
⟨3,-3,2,33,[[.s 132,.s 132,.s 132,.s 132],[.s 135,.s 135,.s 135,.s 135],[.s 140,.s 140,.s 140,.s 140],[.s 145,.s 145,.s 145,.s 145],[.s 152,.s 152,.s 152,.s 152]],[.s 135 3,.s 135 3,.s 135 3,.s 135 3]⟩,
⟨3,-3,3,27,[[.s 133,.s 133,.s 133,.s 133],[.s 136,.s 136,.s 136,.s 136],[.s 141,.s 141,.s 141,.s 141],[.s 146,.s 146,.s 146,.s 146],[.s 153,.s 153,.s 153,.s 153]],[.s 141 2,.s 141 2,.s 141 2,.s 141 2]⟩,
⟨3,-3,4,25,[[.s 134,.s 134,.s 134,.s 134],[.s 141,.s 141,.s 141,.s 141],[.g 14 70,.s 70,.f ⟨14,70,0,1,1,0,0,0,0⟩,.s 70],[.s 151,.s 151,.s 151,.s 151],[.s 154,.s 154,.s 154,.s 154],[.g 14 90,.s 90,.f ⟨14,90,0,1,1,0,0,0,0⟩,.s 90]],[.f ⟨14,70,0,0,0,0,0,0,2⟩,.s 70 2,.f ⟨14,70,0,1,1,0,0,0,2⟩,.s 70 2]⟩,
⟨3,-3,5,32,[[.s 135,.s 135,.s 135,.s 135],[.s 142,.s 142,.s 142,.s 142],[.s 147,.s 147,.s 147,.s 147],[.s 152,.s 152,.s 152,.s 152],[.s 155,.s 155,.s 155,.s 155],[.s 157,.s 157,.s 157,.s 157]],[.s 147 3,.s 147 3,.s 147 3,.s 147 3]⟩,
⟨3,-3,6,28,[[.s 136,.s 136,.s 136,.s 136],[.s 143,.s 143,.s 143,.s 143],[.s 148,.s 148,.s 148,.s 148],[.s 153,.s 153,.s 153,.s 153],[.s 156,.s 156,.s 156,.s 156],[.s 158,.s 158,.s 158,.s 158]],[.s 143 3,.s 143 3,.s 143 3,.s 143 3]⟩,
⟨3,-3,7,31,[[.s 135,.s 135,.s 135,.s 135],[.s 137,.s 137,.s 137,.s 137],[.s 139,.s 139,.s 139,.s 139],[.s 145,.s 145,.s 145,.s 145],[.s 149,.s 149,.s 149,.s 149],[.s 157,.s 157,.s 157,.s 157]],[.s 139 3,.s 139 3,.s 139 3,.s 139 3]⟩,
⟨3,-3,8,29,[[.s 136,.s 136,.s 136,.s 136],[.s 138,.s 138,.s 138,.s 138],[.s 139,.s 139,.s 139,.s 139],[.s 146,.s 146,.s 146,.s 146],[.s 149,.s 149,.s 149,.s 149],[.s 158,.s 158,.s 158,.s 158]],[.s 136 5,.s 136 5,.s 136 5,.s 136 5]⟩,
⟨3,-3,9,30,[[.s 139,.s 139,.s 139,.s 139],[.s 147,.s 147,.s 147,.s 147],[.s 148,.s 148,.s 148,.s 148],[.s 157,.s 157,.s 157,.s 157],[.s 158,.s 158,.s 158,.s 158],[.s 159,.s 159,.s 159,.s 159]],[.s 148 4,.s 148 4,.s 148 4,.s 148 4]⟩,
⟨4,-3,0,34,[[.s 14,.s 14,.s 14,.s 14],[.s 140,.s 140,.s 140,.s 140],[.s 24,.s 24,.s 24,.s 24],[.s 152,.s 152,.s 152,.s 152],[.g 14 100,.s 110,.f ⟨14,100,0,1,1,0,0,0,0⟩,.s 110]],[.s 152 2,.s 152 2,.s 152 2,.s 152 2]⟩,
⟨4,-3,1,26,[[.s 141,.s 141,.s 141,.s 141],[.s 144,.s 144,.s 144,.s 144],[.s 153,.s 153,.s 153,.s 153],[.s 154,.s 154,.s 154,.s 154],[.g 14 101,.s 111,.f ⟨14,101,0,1,1,0,0,0,0⟩,.s 111]],[.s 144 3,.s 144 3,.s 144 3,.s 144 3]⟩,
⟨4,-3,2,33,[[.s 142,.s 142,.s 142,.s 142],[.s 145,.s 145,.s 145,.s 145],[.s 150,.s 150,.s 150,.s 150],[.s 155,.s 155,.s 155,.s 155],[.g 14 102,.s 112,.f ⟨14,102,0,1,1,0,0,0,0⟩,.s 112]],[.s 145 3,.s 145 3,.s 145 3,.s 145 3]⟩,
⟨4,-3,3,27,[[.s 143,.s 143,.s 143,.s 143],[.s 146,.s 146,.s 146,.s 146],[.s 151,.s 151,.s 151,.s 151],[.s 156,.s 156,.s 156,.s 156],[.g 14 103,.s 113,.f ⟨14,103,0,1,1,0,0,0,0⟩,.s 113]],[.s 151 2,.s 151 2,.s 151 2,.s 151 2]⟩,
⟨4,-3,4,25,[[.s 144,.s 144,.s 144,.s 144],[.s 151,.s 151,.s 151,.s 151],[.g 14 90,.s 90,.f ⟨14,90,0,1,1,0,0,0,0⟩,.s 90],[.g 14 101,.s 111,.f ⟨14,101,0,1,1,0,0,0,0⟩,.s 111],[.g 14 104,.s 114,.f ⟨14,104,0,1,1,0,0,0,0⟩,.s 114],[.g 14 110,.s 120,.f ⟨14,110,0,1,1,0,0,0,0⟩,.s 120]],[.f ⟨14,90,0,0,0,0,0,0,2⟩,.s 90 2,.f ⟨14,90,0,1,1,0,0,0,2⟩,.s 90 2]⟩,
⟨4,-3,5,32,[[.s 145,.s 145,.s 145,.s 145],[.s 152,.s 152,.s 152,.s 152],[.s 157,.s 157,.s 157,.s 157],[.g 14 102,.s 112,.f ⟨14,102,0,1,1,0,0,0,0⟩,.s 112],[.g 14 105,.s 115,.f ⟨14,105,0,1,1,0,0,0,0⟩,.s 115],[.g 14 107,.s 117,.f ⟨14,107,0,1,1,0,0,0,0⟩,.s 117]],[.s 157 3,.s 157 3,.s 157 3,.s 157 3]⟩,
⟨4,-3,6,28,[[.s 146,.s 146,.s 146,.s 146],[.s 153,.s 153,.s 153,.s 153],[.s 158,.s 158,.s 158,.s 158],[.g 14 103,.s 113,.f ⟨14,103,0,1,1,0,0,0,0⟩,.s 113],[.g 14 106,.s 116,.f ⟨14,106,0,1,1,0,0,0,0⟩,.s 116],[.g 14 108,.s 118,.f ⟨14,108,0,1,1,0,0,0,0⟩,.s 118]],[.s 153 3,.s 153 3,.s 153 3,.s 153 3]⟩,
⟨4,-3,7,31,[[.s 145,.s 145,.s 145,.s 145],[.s 147,.s 147,.s 147,.s 147],[.s 149,.s 149,.s 149,.s 149],[.s 155,.s 155,.s 155,.s 155],[.s 159,.s 159,.s 159,.s 159],[.g 14 107,.s 117,.f ⟨14,107,0,1,1,0,0,0,0⟩,.s 117]],[.s 149 3,.s 149 3,.s 149 3,.s 149 3]⟩,
⟨4,-3,8,29,[[.s 146,.s 146,.s 146,.s 146],[.s 148,.s 148,.s 148,.s 148],[.s 149,.s 149,.s 149,.s 149],[.s 156,.s 156,.s 156,.s 156],[.s 159,.s 159,.s 159,.s 159],[.g 14 108,.s 118,.f ⟨14,108,0,1,1,0,0,0,0⟩,.s 118]],[.s 146 5,.s 146 5,.s 146 5,.s 146 5]⟩,
⟨4,-3,9,30,[[.s 149,.s 149,.s 149,.s 149],[.s 157,.s 157,.s 157,.s 157],[.s 158,.s 158,.s 158,.s 158],[.g 14 107,.s 117,.f ⟨14,107,0,1,1,0,0,0,0⟩,.s 117],[.g 14 108,.s 118,.f ⟨14,108,0,1,1,0,0,0,0⟩,.s 118],[.g 14 109,.s 119,.f ⟨14,109,0,1,1,0,0,0,0⟩,.s 119]],[.s 158 4,.s 158 4,.s 158 4,.s 158 4]⟩]⟩,
⟨0,0,0,0,0,[(0,-5,1),(2,8,1),(0,5,-5),(-2,-8,-2)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨5,-1,0,14,[[.g 14 94],[.g 2 0],[.g 14 114],[.s 2],[.g 18 0]],[.s 2 2]⟩,
⟨5,-1,1,8,[[.g 2 1],[.g 2 4],[.s 3],[.s 4],[.g 18 1]],[.f ⟨2,1,0,0,0,0,0,0,4⟩]⟩,
⟨5,-1,2,13,[[.g 2 2],[.g 2 5],[.s 0],[.s 5],[.g 18 2]],[.f ⟨2,5,0,0,0,0,0,0,3⟩]⟩,
⟨5,-1,3,9,[[.g 2 3],[.g 2 6],[.s 1],[.s 6],[.g 18 3]],[.f ⟨2,3,0,0,0,0,0,0,4⟩]⟩,
⟨5,-1,4,8,[[.g 2 4],[.s 1],[.g 4 40],[.g 18 1],[.g 18 4],[.g 5 0]],[.f ⟨2,4,0,0,0,0,0,0,4⟩]⟩,
⟨5,-1,5,12,[[.g 2 5],[.s 2],[.s 7],[.g 18 2],[.g 18 5],[.g 18 7]],[.s 7 3]⟩,
⟨5,-1,6,10,[[.g 2 6],[.s 3],[.s 8],[.g 18 3],[.g 18 6],[.g 18 8]],[.f ⟨2,6,0,0,0,0,0,0,4⟩]⟩,
⟨5,-1,7,11,[[.g 2 5],[.g 2 7],[.g 2 9],[.s 5],[.s 9],[.g 18 7]],[.f ⟨2,9,0,0,0,0,0,0,3⟩]⟩,
⟨5,-1,8,10,[[.g 2 6],[.g 2 8],[.g 2 9],[.s 6],[.s 9],[.g 18 8]],[.f ⟨2,6,0,0,0,0,0,0,5⟩]⟩,
⟨5,-1,9,11,[[.g 2 9],[.s 7],[.s 8],[.g 18 7],[.g 18 8],[.g 18 9]],[.f ⟨2,9,0,0,0,0,0,0,5⟩]⟩]⟩,
⟨1,8,-2,0,0,[(0,-5,6),(2,8,1),(-2,-8,-2)],0,-5,6,10,0,0,0,0,20,0,0,0,
[⟨9,-2,0,24,[[.f ⟨14,24,0,0,1,0,0,0,0⟩,.f ⟨14,24,1,0,2,0,0,0,0⟩],[.g 3 0,.f ⟨3,0,1,0,1,0,0,0,0⟩],[.f ⟨14,44,0,0,1,0,0,0,0⟩,.f ⟨14,44,1,0,2,0,0,0,0⟩],[.s 2,.s 2],[.g 19 0,.f ⟨19,0,1,0,1,0,0,0,0⟩]],[.s 2 2,.s 2 2]⟩,
⟨9,-2,1,18,[[.g 3 1,.f ⟨3,1,1,0,1,0,0,0,0⟩],[.g 3 4,.f ⟨3,4,1,0,1,0,0,0,0⟩],[.s 3,.s 3],[.s 4,.s 4],[.g 19 1,.f ⟨19,1,1,0,1,0,0,0,0⟩]],[.f ⟨3,1,0,0,0,0,0,0,4⟩,.f ⟨3,1,1,0,1,0,0,0,4⟩]⟩,
⟨9,-2,2,23,[[.g 3 2,.f ⟨3,2,1,0,1,0,0,0,0⟩],[.g 3 5,.f ⟨3,5,1,0,1,0,0,0,0⟩],[.s 0,.s 0],[.s 5,.s 5],[.g 19 2,.f ⟨19,2,1,0,1,0,0,0,0⟩]],[.f ⟨3,5,0,0,0,0,0,0,3⟩,.f ⟨3,5,1,0,1,0,0,0,3⟩]⟩,
⟨9,-2,3,19,[[.g 3 3,.f ⟨3,3,1,0,1,0,0,0,0⟩],[.g 3 6,.f ⟨3,6,1,0,1,0,0,0,0⟩],[.s 1,.s 1],[.s 6,.s 6],[.g 19 3,.f ⟨19,3,1,0,1,0,0,0,0⟩]],[.f ⟨3,3,0,0,0,0,0,0,4⟩,.f ⟨3,3,1,0,1,0,0,0,4⟩]⟩,
⟨9,-2,4,18,[[.g 3 4,.f ⟨3,4,1,0,1,0,0,0,0⟩],[.s 1,.s 1],[.g 18 30,.f ⟨19,80,1,0,0,0,0,0,0⟩],[.g 19 1,.f ⟨19,1,1,0,1,0,0,0,0⟩],[.g 19 4,.f ⟨19,4,1,0,1,0,0,0,0⟩],[.g 18 40,.f ⟨19,90,1,0,0,0,0,0,0⟩]],[.f ⟨3,4,0,0,0,0,0,0,4⟩,.f ⟨3,4,1,0,1,0,0,0,4⟩]⟩,
⟨9,-2,5,22,[[.g 3 5,.f ⟨3,5,1,0,1,0,0,0,0⟩],[.s 2,.s 2],[.s 7,.s 7],[.g 19 2,.f ⟨19,2,1,0,1,0,0,0,0⟩],[.g 19 5,.f ⟨19,5,1,0,1,0,0,0,0⟩],[.g 19 7,.f ⟨19,7,1,0,1,0,0,0,0⟩]],[.s 7 3,.s 7 3]⟩,
⟨9,-2,6,20,[[.g 3 6,.f ⟨3,6,1,0,1,0,0,0,0⟩],[.s 3,.s 3],[.s 8,.s 8],[.g 19 3,.f ⟨19,3,1,0,1,0,0,0,0⟩],[.g 19 6,.f ⟨19,6,1,0,1,0,0,0,0⟩],[.g 19 8,.f ⟨19,8,1,0,1,0,0,0,0⟩]],[.f ⟨3,6,0,0,0,0,0,0,4⟩,.f ⟨3,6,1,0,1,0,0,0,4⟩]⟩,
⟨9,-2,7,21,[[.g 3 5,.f ⟨3,5,1,0,1,0,0,0,0⟩],[.g 3 7,.f ⟨3,7,1,0,1,0,0,0,0⟩],[.g 3 9,.f ⟨3,9,1,0,1,0,0,0,0⟩],[.s 5,.s 5],[.s 9,.s 9],[.g 19 7,.f ⟨19,7,1,0,1,0,0,0,0⟩]],[.f ⟨3,9,0,0,0,0,0,0,3⟩,.f ⟨3,9,1,0,1,0,0,0,3⟩]⟩,
⟨9,-2,8,20,[[.g 3 6,.f ⟨3,6,1,0,1,0,0,0,0⟩],[.g 3 8,.f ⟨3,8,1,0,1,0,0,0,0⟩],[.g 3 9,.f ⟨3,9,1,0,1,0,0,0,0⟩],[.s 6,.s 6],[.s 9,.s 9],[.g 19 8,.f ⟨19,8,1,0,1,0,0,0,0⟩]],[.f ⟨3,6,0,0,0,0,0,0,5⟩,.f ⟨3,6,1,0,1,0,0,0,5⟩]⟩,
⟨9,-2,9,21,[[.g 3 9,.f ⟨3,9,1,0,1,0,0,0,0⟩],[.s 7,.s 7],[.s 8,.s 8],[.g 19 7,.f ⟨19,7,1,0,1,0,0,0,0⟩],[.g 19 8,.f ⟨19,8,1,0,1,0,0,0,0⟩],[.g 19 9,.f ⟨19,9,1,0,1,0,0,0,0⟩]],[.f ⟨3,9,0,0,0,0,0,0,5⟩,.f ⟨3,9,1,0,1,0,0,0,5⟩]⟩,
⟨13,-3,0,34,[[.f ⟨14,94,0,0,1,0,0,0,0⟩,.f ⟨14,94,1,0,2,0,0,0,0⟩],[.g 3 10,.f ⟨3,10,1,0,1,0,0,0,0⟩],[.f ⟨14,114,0,0,1,0,0,0,0⟩,.f ⟨14,114,1,0,2,0,0,0,0⟩],[.s 12,.s 12],[.g 19 40,.f ⟨19,40,1,0,1,0,0,0,0⟩]],[.s 12 2,.s 12 2]⟩,
⟨13,-3,1,28,[[.g 3 11,.f ⟨3,11,1,0,1,0,0,0,0⟩],[.g 3 14,.f ⟨3,14,1,0,1,0,0,0,0⟩],[.s 13,.s 13],[.s 14,.s 14],[.g 19 41,.f ⟨19,41,1,0,1,0,0,0,0⟩]],[.f ⟨3,11,0,0,0,0,0,0,4⟩,.f ⟨3,11,1,0,1,0,0,0,4⟩]⟩,
⟨13,-3,2,33,[[.g 3 12,.f ⟨3,12,1,0,1,0,0,0,0⟩],[.g 3 15,.f ⟨3,15,1,0,1,0,0,0,0⟩],[.s 10,.s 10],[.s 15,.s 15],[.g 19 42,.f ⟨19,42,1,0,1,0,0,0,0⟩]],[.f ⟨3,15,0,0,0,0,0,0,3⟩,.f ⟨3,15,1,0,1,0,0,0,3⟩]⟩,
⟨13,-3,3,29,[[.g 3 13,.f ⟨3,13,1,0,1,0,0,0,0⟩],[.g 3 16,.f ⟨3,16,1,0,1,0,0,0,0⟩],[.s 11,.s 11],[.s 16,.s 16],[.g 19 43,.f ⟨19,43,1,0,1,0,0,0,0⟩]],[.f ⟨3,13,0,0,0,0,0,0,4⟩,.f ⟨3,13,1,0,1,0,0,0,4⟩]⟩,
⟨13,-3,4,28,[[.g 3 14,.f ⟨3,14,1,0,1,0,0,0,0⟩],[.s 11,.s 11],[.g 19 30,.f ⟨19,30,1,0,1,0,0,0,0⟩],[.g 19 41,.f ⟨19,41,1,0,1,0,0,0,0⟩],[.g 19 44,.f ⟨19,44,1,0,1,0,0,0,0⟩],[.g 19 50,.f ⟨19,50,1,0,1,0,0,0,0⟩]],[.f ⟨3,14,0,0,0,0,0,0,4⟩,.f ⟨3,14,1,0,1,0,0,0,4⟩]⟩,
⟨13,-3,5,32,[[.g 3 15,.f ⟨3,15,1,0,1,0,0,0,0⟩],[.s 12,.s 12],[.s 17,.s 17],[.g 19 42,.f ⟨19,42,1,0,1,0,0,0,0⟩],[.g 19 45,.f ⟨19,45,1,0,1,0,0,0,0⟩],[.g 19 47,.f ⟨19,47,1,0,1,0,0,0,0⟩]],[.s 17 3,.s 17 3]⟩,
⟨13,-3,6,30,[[.g 3 16,.f ⟨3,16,1,0,1,0,0,0,0⟩],[.s 13,.s 13],[.s 18,.s 18],[.g 19 43,.f ⟨19,43,1,0,1,0,0,0,0⟩],[.g 19 46,.f ⟨19,46,1,0,1,0,0,0,0⟩],[.g 19 48,.f ⟨19,48,1,0,1,0,0,0,0⟩]],[.f ⟨3,16,0,0,0,0,0,0,4⟩,.f ⟨3,16,1,0,1,0,0,0,4⟩]⟩,
⟨13,-3,7,31,[[.g 3 15,.f ⟨3,15,1,0,1,0,0,0,0⟩],[.g 3 17,.f ⟨3,17,1,0,1,0,0,0,0⟩],[.g 3 19,.f ⟨3,19,1,0,1,0,0,0,0⟩],[.s 15,.s 15],[.s 19,.s 19],[.g 19 47,.f ⟨19,47,1,0,1,0,0,0,0⟩]],[.f ⟨3,19,0,0,0,0,0,0,3⟩,.f ⟨3,19,1,0,1,0,0,0,3⟩]⟩,
⟨13,-3,8,30,[[.g 3 16,.f ⟨3,16,1,0,1,0,0,0,0⟩],[.g 3 18,.f ⟨3,18,1,0,1,0,0,0,0⟩],[.g 3 19,.f ⟨3,19,1,0,1,0,0,0,0⟩],[.s 16,.s 16],[.s 19,.s 19],[.g 19 48,.f ⟨19,48,1,0,1,0,0,0,0⟩]],[.f ⟨3,16,0,0,0,0,0,0,5⟩,.f ⟨3,16,1,0,1,0,0,0,5⟩]⟩,
⟨13,-3,9,31,[[.g 3 19,.f ⟨3,19,1,0,1,0,0,0,0⟩],[.s 17,.s 17],[.s 18,.s 18],[.g 19 47,.f ⟨19,47,1,0,1,0,0,0,0⟩],[.g 19 48,.f ⟨19,48,1,0,1,0,0,0,0⟩],[.g 19 49,.f ⟨19,49,1,0,1,0,0,0,0⟩]],[.f ⟨3,19,0,0,0,0,0,0,5⟩,.f ⟨3,19,1,0,1,0,0,0,5⟩]⟩]⟩,
⟨1,5,0,0,0,[(2,8,3),(0,-5,1),(0,5,-5)],2,8,3,10,0,0,0,0,5,0,0,0,
[⟨6,-1,0,14,[[.g 14 114,.f ⟨19,4,0,0,0,1,0,0,0⟩],[.g 16 0,.s 40],[.g 14 124,.f ⟨19,14,0,0,0,1,0,0,0⟩],[.s 2,.s 2],[.s 10,.s 10]],[.s 2 2,.s 40 4]⟩,
⟨6,-1,1,9,[[.g 16 1,.s 41],[.g 16 4,.s 44],[.s 3,.s 3],[.s 4,.s 4],[.s 11,.s 11]],[.f ⟨16,1,0,0,0,0,0,0,4⟩,.s 41 4]⟩,
⟨6,-1,2,13,[[.g 16 2,.s 42],[.g 16 5,.s 45],[.s 0,.s 0],[.s 5,.s 5],[.s 12,.s 12]],[.f ⟨16,5,0,0,0,0,0,0,3⟩,.s 42 4]⟩,
⟨6,-1,3,10,[[.g 16 3,.s 43],[.g 16 6,.s 46],[.s 1,.s 1],[.s 6,.s 6],[.s 13,.s 13]],[.f ⟨16,3,0,0,0,0,0,0,4⟩,.s 43 4]⟩,
⟨6,-1,4,9,[[.g 16 4,.s 44],[.s 1,.s 1],[.g 5 0,.f ⟨5,0,1,0,1,0,0,0,0⟩],[.s 11,.s 11],[.s 14,.s 14],[.g 5 10,.f ⟨5,10,1,0,1,0,0,0,0⟩]],[.f ⟨16,4,0,0,0,0,0,0,4⟩,.s 44 4]⟩,
⟨6,-1,5,13,[[.g 16 5,.s 45],[.s 2,.s 2],[.s 7,.s 7],[.s 12,.s 12],[.s 15,.s 15],[.s 17,.s 17]],[.f ⟨16,5,0,0,0,0,0,0,4⟩,.s 45 4]⟩,
⟨6,-1,6,11,[[.g 16 6,.s 46],[.s 3,.s 3],[.s 8,.s 8],[.s 13,.s 13],[.s 16,.s 16],[.s 18,.s 18]],[.f ⟨16,6,0,0,0,0,0,0,4⟩,.s 46 4]⟩,
⟨6,-1,7,12,[[.g 16 5,.s 45],[.g 16 7,.s 47],[.g 16 9,.s 49],[.s 5,.s 5],[.s 9,.s 9],[.s 17,.s 17]],[.f ⟨16,7,0,0,0,0,0,0,5⟩,.s 47 5]⟩,
⟨6,-1,8,11,[[.g 16 6,.s 46],[.g 16 8,.s 48],[.g 16 9,.s 49],[.s 6,.s 6],[.s 9,.s 9],[.s 18,.s 18]],[.f ⟨16,6,0,0,0,0,0,0,5⟩,.s 46 5]⟩,
⟨6,-1,9,12,[[.g 16 9,.s 49],[.s 7,.s 7],[.s 8,.s 8],[.s 17,.s 17],[.s 18,.s 18],[.s 19,.s 19]],[.f ⟨16,9,0,0,0,0,0,0,5⟩,.s 49 5]⟩,
⟨7,-1,0,15,[[.g 14 124,.f ⟨19,14,0,0,0,1,0,0,0⟩],[.s 0,.s 0],[.g 14 134,.f ⟨19,24,0,0,0,1,0,0,0⟩],[.s 12,.s 12],[.s 20,.s 20]],[.s 0 4,.s 0 4]⟩,
⟨7,-1,1,10,[[.s 1,.s 1],[.s 4,.s 4],[.s 13,.s 13],[.s 14,.s 14],[.s 21,.s 21]],[.s 1 4,.s 1 4]⟩,
⟨7,-1,2,14,[[.s 2,.s 2],[.s 5,.s 5],[.s 10,.s 10],[.s 15,.s 15],[.s 22,.s 22]],[.s 2 4,.s 2 4]⟩,
⟨7,-1,3,11,[[.s 3,.s 3],[.s 6,.s 6],[.s 11,.s 11],[.s 16,.s 16],[.s 23,.s 23]],[.s 3 4,.s 3 4]⟩,
⟨7,-1,4,10,[[.s 4,.s 4],[.s 11,.s 11],[.g 5 10,.f ⟨5,10,1,0,1,0,0,0,0⟩],[.s 21,.s 21],[.s 24,.s 24],[.g 5 20,.f ⟨5,20,1,0,1,0,0,0,0⟩]],[.s 4 4,.s 4 4]⟩,
⟨7,-1,5,14,[[.s 5,.s 5],[.s 12,.s 12],[.s 17,.s 17],[.s 22,.s 22],[.s 25,.s 25],[.s 27,.s 27]],[.s 5 4,.s 5 4]⟩,
⟨7,-1,6,12,[[.s 6,.s 6],[.s 13,.s 13],[.s 18,.s 18],[.s 23,.s 23],[.s 26,.s 26],[.s 28,.s 28]],[.s 6 4,.s 6 4]⟩,
⟨7,-1,7,13,[[.s 5,.s 5],[.s 7,.s 7],[.s 9,.s 9],[.s 15,.s 15],[.s 19,.s 19],[.s 27,.s 27]],[.s 7 5,.s 7 5]⟩,
⟨7,-1,8,12,[[.s 6,.s 6],[.s 8,.s 8],[.s 9,.s 9],[.s 16,.s 16],[.s 19,.s 19],[.s 28,.s 28]],[.s 6 5,.s 6 5]⟩,
⟨7,-1,9,13,[[.s 9,.s 9],[.s 17,.s 17],[.s 18,.s 18],[.s 27,.s 27],[.s 28,.s 28],[.s 29,.s 29]],[.s 9 5,.s 9 5]⟩,
⟨8,-1,0,16,[[.g 14 134,.f ⟨19,24,0,0,0,1,0,0,0⟩],[.s 10,.s 10],[.g 3 4,.f ⟨19,34,0,0,0,1,0,0,0⟩],[.s 22,.s 22],[.s 30,.s 30]],[.s 10 4,.s 10 4]⟩,
⟨8,-1,1,11,[[.s 11,.s 11],[.s 14,.s 14],[.s 23,.s 23],[.s 24,.s 24],[.s 31,.s 31]],[.s 11 4,.s 11 4]⟩,
⟨8,-1,2,15,[[.s 12,.s 12],[.s 15,.s 15],[.s 20,.s 20],[.s 25,.s 25],[.s 32,.s 32]],[.s 12 4,.s 12 4]⟩,
⟨8,-1,3,12,[[.s 13,.s 13],[.s 16,.s 16],[.s 21,.s 21],[.s 26,.s 26],[.s 33,.s 33]],[.s 13 4,.s 13 4]⟩,
⟨8,-1,4,11,[[.s 14,.s 14],[.s 21,.s 21],[.g 5 20,.f ⟨5,20,1,0,1,0,0,0,0⟩],[.s 31,.s 31],[.s 34,.s 34],[.g 5 30,.f ⟨5,30,1,0,1,0,0,0,0⟩]],[.s 14 4,.s 14 4]⟩,
⟨8,-1,5,15,[[.s 15,.s 15],[.s 22,.s 22],[.s 27,.s 27],[.s 32,.s 32],[.s 35,.s 35],[.s 37,.s 37]],[.s 15 4,.s 15 4]⟩,
⟨8,-1,6,13,[[.s 16,.s 16],[.s 23,.s 23],[.s 28,.s 28],[.s 33,.s 33],[.s 36,.s 36],[.s 38,.s 38]],[.s 16 4,.s 16 4]⟩,
⟨8,-1,7,14,[[.s 15,.s 15],[.s 17,.s 17],[.s 19,.s 19],[.s 25,.s 25],[.s 29,.s 29],[.s 37,.s 37]],[.s 17 5,.s 17 5]⟩,
⟨8,-1,8,13,[[.s 16,.s 16],[.s 18,.s 18],[.s 19,.s 19],[.s 26,.s 26],[.s 29,.s 29],[.s 38,.s 38]],[.s 16 5,.s 16 5]⟩,
⟨8,-1,9,14,[[.s 19,.s 19],[.s 27,.s 27],[.s 28,.s 28],[.s 37,.s 37],[.s 38,.s 38],[.s 39,.s 39]],[.s 19 5,.s 19 5]⟩,
⟨9,-1,0,17,[[.g 3 4,.f ⟨19,34,0,0,0,1,0,0,0⟩],[.s 20,.s 20],[.g 17 4,.f ⟨19,54,0,0,0,1,0,0,0⟩],[.s 32,.s 32],[.s 40,.s 40]],[.s 20 4,.s 20 4]⟩,
⟨9,-1,1,12,[[.s 21,.s 21],[.s 24,.s 24],[.s 33,.s 33],[.s 34,.s 34],[.s 41,.s 41]],[.s 21 4,.s 21 4]⟩,
⟨9,-1,2,16,[[.s 22,.s 22],[.s 25,.s 25],[.s 30,.s 30],[.s 35,.s 35],[.s 42,.s 42]],[.s 22 4,.s 22 4]⟩,
⟨9,-1,3,13,[[.s 23,.s 23],[.s 26,.s 26],[.s 31,.s 31],[.s 36,.s 36],[.s 43,.s 43]],[.s 23 4,.s 23 4]⟩,
⟨9,-1,4,12,[[.s 24,.s 24],[.s 31,.s 31],[.g 5 30,.f ⟨5,30,1,0,1,0,0,0,0⟩],[.s 41,.s 41],[.s 44,.s 44],[.g 5 40,.f ⟨5,40,1,0,1,0,0,0,0⟩]],[.s 24 4,.s 24 4]⟩,
⟨9,-1,5,16,[[.s 25,.s 25],[.s 32,.s 32],[.s 37,.s 37],[.s 42,.s 42],[.s 45,.s 45],[.s 47,.s 47]],[.s 25 4,.s 25 4]⟩,
⟨9,-1,6,14,[[.s 26,.s 26],[.s 33,.s 33],[.s 38,.s 38],[.s 43,.s 43],[.s 46,.s 46],[.s 48,.s 48]],[.s 26 4,.s 26 4]⟩,
⟨9,-1,7,15,[[.s 25,.s 25],[.s 27,.s 27],[.s 29,.s 29],[.s 35,.s 35],[.s 39,.s 39],[.s 47,.s 47]],[.s 27 5,.s 27 5]⟩,
⟨9,-1,8,14,[[.s 26,.s 26],[.s 28,.s 28],[.s 29,.s 29],[.s 36,.s 36],[.s 39,.s 39],[.s 48,.s 48]],[.s 26 5,.s 26 5]⟩,
⟨9,-1,9,15,[[.s 29,.s 29],[.s 37,.s 37],[.s 38,.s 38],[.s 47,.s 47],[.s 48,.s 48],[.s 49,.s 49]],[.s 29 5,.s 29 5]⟩,
⟨10,-1,0,18,[[.g 17 4,.f ⟨19,54,0,0,0,1,0,0,0⟩],[.s 30,.s 30],[.g 19 4,.f ⟨19,4,0,0,0,1,0,1,0⟩],[.s 42,.s 42],[.s 0,.s 0]],[.s 30 4,.s 30 4]⟩,
⟨10,-1,1,13,[[.s 31,.s 31],[.s 34,.s 34],[.s 43,.s 43],[.s 44,.s 44],[.s 1,.s 1]],[.s 31 4,.s 31 4]⟩,
⟨10,-1,2,17,[[.s 32,.s 32],[.s 35,.s 35],[.s 40,.s 40],[.s 45,.s 45],[.s 2,.s 2]],[.s 32 4,.s 32 4]⟩,
⟨10,-1,3,14,[[.s 33,.s 33],[.s 36,.s 36],[.s 41,.s 41],[.s 46,.s 46],[.s 3,.s 3]],[.s 33 4,.s 33 4]⟩,
⟨10,-1,4,13,[[.s 34,.s 34],[.s 41,.s 41],[.g 5 40,.f ⟨5,40,1,0,1,0,0,0,0⟩],[.s 1,.s 1],[.s 4,.s 4],[.f ⟨5,0,0,0,1,0,0,0,0⟩,.f ⟨5,0,1,0,2,0,0,0,0⟩]],[.s 34 4,.s 34 4]⟩,
⟨10,-1,5,17,[[.s 35,.s 35],[.s 42,.s 42],[.s 47,.s 47],[.s 2,.s 2],[.s 5,.s 5],[.s 7,.s 7]],[.s 35 4,.s 35 4]⟩,
⟨10,-1,6,15,[[.s 36,.s 36],[.s 43,.s 43],[.s 48,.s 48],[.s 3,.s 3],[.s 6,.s 6],[.s 8,.s 8]],[.s 36 4,.s 36 4]⟩,
⟨10,-1,7,16,[[.s 35,.s 35],[.s 37,.s 37],[.s 39,.s 39],[.s 45,.s 45],[.s 49,.s 49],[.s 7,.s 7]],[.s 37 5,.s 37 5]⟩,
⟨10,-1,8,15,[[.s 36,.s 36],[.s 38,.s 38],[.s 39,.s 39],[.s 46,.s 46],[.s 49,.s 49],[.s 8,.s 8]],[.s 36 5,.s 36 5]⟩,
⟨10,-1,9,16,[[.s 39,.s 39],[.s 47,.s 47],[.s 48,.s 48],[.s 7,.s 7],[.s 8,.s 8],[.s 9,.s 9]],[.s 39 5,.s 39 5]⟩]⟩,
⟨2,8,-2,5,0,[(0,-5,6),(2,8,3)],0,-5,6,10,2,8,3,10,20,5,1,4,
[⟨10,-2,0,24,[[.f ⟨14,44,0,0,1,0,0,0,0⟩,.f ⟨14,44,1,0,2,0,0,0,0⟩,.s 44,.s 44],[.g 17 0,.f ⟨17,0,1,0,1,0,0,0,0⟩,.s 50,.s 50],[.f ⟨14,64,0,0,1,0,0,0,0⟩,.f ⟨14,64,1,0,2,0,0,0,0⟩,.s 64,.s 64],[.s 2,.s 2,.s 2,.s 2],[.s 10,.s 10,.s 10,.s 10]],[.s 2 2,.s 2 2,.s 50 4,.s 50 4]⟩,
⟨10,-2,1,19,[[.g 17 1,.f ⟨17,1,1,0,1,0,0,0,0⟩,.s 51,.s 51],[.g 17 4,.f ⟨17,4,1,0,1,0,0,0,0⟩,.s 54,.s 54],[.s 3,.s 3,.s 3,.s 3],[.s 4,.s 4,.s 4,.s 4],[.s 11,.s 11,.s 11,.s 11]],[.f ⟨17,1,0,0,0,0,0,0,4⟩,.f ⟨17,1,1,0,1,0,0,0,4⟩,.s 51 4,.s 51 4]⟩,
⟨10,-2,2,23,[[.g 17 2,.f ⟨17,2,1,0,1,0,0,0,0⟩,.s 52,.s 52],[.g 17 5,.f ⟨17,5,1,0,1,0,0,0,0⟩,.s 55,.s 55],[.s 0,.s 0,.s 0,.s 0],[.s 5,.s 5,.s 5,.s 5],[.s 12,.s 12,.s 12,.s 12]],[.f ⟨17,5,0,0,0,0,0,0,3⟩,.f ⟨17,5,1,0,1,0,0,0,3⟩,.s 52 4,.s 52 4]⟩,
⟨10,-2,3,20,[[.g 17 3,.f ⟨17,3,1,0,1,0,0,0,0⟩,.s 53,.s 53],[.g 17 6,.f ⟨17,6,1,0,1,0,0,0,0⟩,.s 56,.s 56],[.s 1,.s 1,.s 1,.s 1],[.s 6,.s 6,.s 6,.s 6],[.s 13,.s 13,.s 13,.s 13]],[.f ⟨17,3,0,0,0,0,0,0,4⟩,.f ⟨17,3,1,0,1,0,0,0,4⟩,.s 53 4,.s 53 4]⟩,
⟨10,-2,4,19,[[.g 17 4,.f ⟨17,4,1,0,1,0,0,0,0⟩,.s 54,.s 54],[.s 1,.s 1,.s 1,.s 1],[.g 18 40,.s 90,.f ⟨18,40,0,1,1,0,0,0,0⟩,.s 90],[.s 11,.s 11,.s 11,.s 11],[.s 14,.s 14,.s 14,.s 14],[.f ⟨18,0,0,0,1,0,0,0,0⟩,.s 40,.f ⟨18,0,0,1,2,0,0,0,0⟩,.s 40]],[.f ⟨17,4,0,0,0,0,0,0,4⟩,.f ⟨17,4,1,0,1,0,0,0,4⟩,.s 54 4,.s 54 4]⟩,
⟨10,-2,5,23,[[.g 17 5,.f ⟨17,5,1,0,1,0,0,0,0⟩,.s 55,.s 55],[.s 2,.s 2,.s 2,.s 2],[.s 7,.s 7,.s 7,.s 7],[.s 12,.s 12,.s 12,.s 12],[.s 15,.s 15,.s 15,.s 15],[.s 17,.s 17,.s 17,.s 17]],[.f ⟨17,5,0,0,0,0,0,0,4⟩,.f ⟨17,5,1,0,1,0,0,0,4⟩,.s 55 4,.s 55 4]⟩,
⟨10,-2,6,21,[[.g 17 6,.f ⟨17,6,1,0,1,0,0,0,0⟩,.s 56,.s 56],[.s 3,.s 3,.s 3,.s 3],[.s 8,.s 8,.s 8,.s 8],[.s 13,.s 13,.s 13,.s 13],[.s 16,.s 16,.s 16,.s 16],[.s 18,.s 18,.s 18,.s 18]],[.f ⟨17,6,0,0,0,0,0,0,4⟩,.f ⟨17,6,1,0,1,0,0,0,4⟩,.s 56 4,.s 56 4]⟩,
⟨10,-2,7,22,[[.g 17 5,.f ⟨17,5,1,0,1,0,0,0,0⟩,.s 55,.s 55],[.g 17 7,.f ⟨17,7,1,0,1,0,0,0,0⟩,.s 57,.s 57],[.g 17 9,.f ⟨17,9,1,0,1,0,0,0,0⟩,.s 59,.s 59],[.s 5,.s 5,.s 5,.s 5],[.s 9,.s 9,.s 9,.s 9],[.s 17,.s 17,.s 17,.s 17]],[.f ⟨17,7,0,0,0,0,0,0,5⟩,.f ⟨17,7,1,0,1,0,0,0,5⟩,.s 57 5,.s 57 5]⟩,
⟨10,-2,8,21,[[.g 17 6,.f ⟨17,6,1,0,1,0,0,0,0⟩,.s 56,.s 56],[.g 17 8,.f ⟨17,8,1,0,1,0,0,0,0⟩,.s 58,.s 58],[.g 17 9,.f ⟨17,9,1,0,1,0,0,0,0⟩,.s 59,.s 59],[.s 6,.s 6,.s 6,.s 6],[.s 9,.s 9,.s 9,.s 9],[.s 18,.s 18,.s 18,.s 18]],[.f ⟨17,6,0,0,0,0,0,0,5⟩,.f ⟨17,6,1,0,1,0,0,0,5⟩,.s 56 5,.s 56 5]⟩,
⟨10,-2,9,22,[[.g 17 9,.f ⟨17,9,1,0,1,0,0,0,0⟩,.s 59,.s 59],[.s 7,.s 7,.s 7,.s 7],[.s 8,.s 8,.s 8,.s 8],[.s 17,.s 17,.s 17,.s 17],[.s 18,.s 18,.s 18,.s 18],[.s 19,.s 19,.s 19,.s 19]],[.f ⟨17,9,0,0,0,0,0,0,5⟩,.f ⟨17,9,1,0,1,0,0,0,5⟩,.s 59 5,.s 59 5]⟩,
⟨11,-2,0,25,[[.f ⟨14,64,0,0,1,0,0,0,0⟩,.f ⟨14,64,1,0,2,0,0,0,0⟩,.s 64,.s 64],[.s 0,.s 0,.s 0,.s 0],[.f ⟨14,84,0,0,1,0,0,0,0⟩,.f ⟨14,84,1,0,2,0,0,0,0⟩,.s 74,.s 74],[.s 12,.s 12,.s 12,.s 12],[.s 20,.s 20,.s 20,.s 20]],[.s 0 4,.s 0 4,.s 0 4,.s 0 4]⟩,
⟨11,-2,1,20,[[.s 1,.s 1,.s 1,.s 1],[.s 4,.s 4,.s 4,.s 4],[.s 13,.s 13,.s 13,.s 13],[.s 14,.s 14,.s 14,.s 14],[.s 21,.s 21,.s 21,.s 21]],[.s 1 4,.s 1 4,.s 1 4,.s 1 4]⟩,
⟨11,-2,2,24,[[.s 2,.s 2,.s 2,.s 2],[.s 5,.s 5,.s 5,.s 5],[.s 10,.s 10,.s 10,.s 10],[.s 15,.s 15,.s 15,.s 15],[.s 22,.s 22,.s 22,.s 22]],[.s 2 4,.s 2 4,.s 2 4,.s 2 4]⟩,
⟨11,-2,3,21,[[.s 3,.s 3,.s 3,.s 3],[.s 6,.s 6,.s 6,.s 6],[.s 11,.s 11,.s 11,.s 11],[.s 16,.s 16,.s 16,.s 16],[.s 23,.s 23,.s 23,.s 23]],[.s 3 4,.s 3 4,.s 3 4,.s 3 4]⟩,
⟨11,-2,4,20,[[.s 4,.s 4,.s 4,.s 4],[.s 11,.s 11,.s 11,.s 11],[.f ⟨18,0,0,0,1,0,0,0,0⟩,.s 40,.f ⟨18,0,0,1,2,0,0,0,0⟩,.s 40],[.s 21,.s 21,.s 21,.s 21],[.s 24,.s 24,.s 24,.s 24],[.f ⟨18,10,0,0,1,0,0,0,0⟩,.s 60,.f ⟨18,10,0,1,2,0,0,0,0⟩,.s 60]],[.s 4 4,.s 4 4,.s 4 4,.s 4 4]⟩,
⟨11,-2,5,24,[[.s 5,.s 5,.s 5,.s 5],[.s 12,.s 12,.s 12,.s 12],[.s 17,.s 17,.s 17,.s 17],[.s 22,.s 22,.s 22,.s 22],[.s 25,.s 25,.s 25,.s 25],[.s 27,.s 27,.s 27,.s 27]],[.s 5 4,.s 5 4,.s 5 4,.s 5 4]⟩,
⟨11,-2,6,22,[[.s 6,.s 6,.s 6,.s 6],[.s 13,.s 13,.s 13,.s 13],[.s 18,.s 18,.s 18,.s 18],[.s 23,.s 23,.s 23,.s 23],[.s 26,.s 26,.s 26,.s 26],[.s 28,.s 28,.s 28,.s 28]],[.s 6 4,.s 6 4,.s 6 4,.s 6 4]⟩,
⟨11,-2,7,23,[[.s 5,.s 5,.s 5,.s 5],[.s 7,.s 7,.s 7,.s 7],[.s 9,.s 9,.s 9,.s 9],[.s 15,.s 15,.s 15,.s 15],[.s 19,.s 19,.s 19,.s 19],[.s 27,.s 27,.s 27,.s 27]],[.s 7 5,.s 7 5,.s 7 5,.s 7 5]⟩,
⟨11,-2,8,22,[[.s 6,.s 6,.s 6,.s 6],[.s 8,.s 8,.s 8,.s 8],[.s 9,.s 9,.s 9,.s 9],[.s 16,.s 16,.s 16,.s 16],[.s 19,.s 19,.s 19,.s 19],[.s 28,.s 28,.s 28,.s 28]],[.s 6 5,.s 6 5,.s 6 5,.s 6 5]⟩,
⟨11,-2,9,23,[[.s 9,.s 9,.s 9,.s 9],[.s 17,.s 17,.s 17,.s 17],[.s 18,.s 18,.s 18,.s 18],[.s 27,.s 27,.s 27,.s 27],[.s 28,.s 28,.s 28,.s 28],[.s 29,.s 29,.s 29,.s 29]],[.s 9 5,.s 9 5,.s 9 5,.s 9 5]⟩,
⟨12,-2,0,26,[[.f ⟨14,84,0,0,1,0,0,0,0⟩,.f ⟨14,84,1,0,2,0,0,0,0⟩,.s 74,.s 74],[.s 10,.s 10,.s 10,.s 10],[.g 3 14,.f ⟨3,14,1,0,1,0,0,0,0⟩,.s 84,.s 84],[.s 22,.s 22,.s 22,.s 22],[.s 30,.s 30,.s 30,.s 30]],[.s 10 4,.s 10 4,.s 10 4,.s 10 4]⟩,
⟨12,-2,1,21,[[.s 11,.s 11,.s 11,.s 11],[.s 14,.s 14,.s 14,.s 14],[.s 23,.s 23,.s 23,.s 23],[.s 24,.s 24,.s 24,.s 24],[.s 31,.s 31,.s 31,.s 31]],[.s 11 4,.s 11 4,.s 11 4,.s 11 4]⟩,
⟨12,-2,2,25,[[.s 12,.s 12,.s 12,.s 12],[.s 15,.s 15,.s 15,.s 15],[.s 20,.s 20,.s 20,.s 20],[.s 25,.s 25,.s 25,.s 25],[.s 32,.s 32,.s 32,.s 32]],[.s 12 4,.s 12 4,.s 12 4,.s 12 4]⟩,
⟨12,-2,3,22,[[.s 13,.s 13,.s 13,.s 13],[.s 16,.s 16,.s 16,.s 16],[.s 21,.s 21,.s 21,.s 21],[.s 26,.s 26,.s 26,.s 26],[.s 33,.s 33,.s 33,.s 33]],[.s 13 4,.s 13 4,.s 13 4,.s 13 4]⟩,
⟨12,-2,4,21,[[.s 14,.s 14,.s 14,.s 14],[.s 21,.s 21,.s 21,.s 21],[.f ⟨18,10,0,0,1,0,0,0,0⟩,.s 60,.f ⟨18,10,0,1,2,0,0,0,0⟩,.s 60],[.s 31,.s 31,.s 31,.s 31],[.s 34,.s 34,.s 34,.s 34],[.f ⟨18,20,0,0,1,0,0,0,0⟩,.s 70,.f ⟨18,20,0,1,2,0,0,0,0⟩,.s 70]],[.s 14 4,.s 14 4,.s 14 4,.s 14 4]⟩,
⟨12,-2,5,25,[[.s 15,.s 15,.s 15,.s 15],[.s 22,.s 22,.s 22,.s 22],[.s 27,.s 27,.s 27,.s 27],[.s 32,.s 32,.s 32,.s 32],[.s 35,.s 35,.s 35,.s 35],[.s 37,.s 37,.s 37,.s 37]],[.s 15 4,.s 15 4,.s 15 4,.s 15 4]⟩,
⟨12,-2,6,23,[[.s 16,.s 16,.s 16,.s 16],[.s 23,.s 23,.s 23,.s 23],[.s 28,.s 28,.s 28,.s 28],[.s 33,.s 33,.s 33,.s 33],[.s 36,.s 36,.s 36,.s 36],[.s 38,.s 38,.s 38,.s 38]],[.s 16 4,.s 16 4,.s 16 4,.s 16 4]⟩,
⟨12,-2,7,24,[[.s 15,.s 15,.s 15,.s 15],[.s 17,.s 17,.s 17,.s 17],[.s 19,.s 19,.s 19,.s 19],[.s 25,.s 25,.s 25,.s 25],[.s 29,.s 29,.s 29,.s 29],[.s 37,.s 37,.s 37,.s 37]],[.s 17 5,.s 17 5,.s 17 5,.s 17 5]⟩,
⟨12,-2,8,23,[[.s 16,.s 16,.s 16,.s 16],[.s 18,.s 18,.s 18,.s 18],[.s 19,.s 19,.s 19,.s 19],[.s 26,.s 26,.s 26,.s 26],[.s 29,.s 29,.s 29,.s 29],[.s 38,.s 38,.s 38,.s 38]],[.s 16 5,.s 16 5,.s 16 5,.s 16 5]⟩,
⟨12,-2,9,24,[[.s 19,.s 19,.s 19,.s 19],[.s 27,.s 27,.s 27,.s 27],[.s 28,.s 28,.s 28,.s 28],[.s 37,.s 37,.s 37,.s 37],[.s 38,.s 38,.s 38,.s 38],[.s 39,.s 39,.s 39,.s 39]],[.s 19 5,.s 19 5,.s 19 5,.s 19 5]⟩,
⟨13,-2,0,27,[[.g 3 14,.f ⟨3,14,1,0,1,0,0,0,0⟩,.s 84,.s 84],[.s 20,.s 20,.s 20,.s 20],[.g 17 14,.f ⟨17,14,1,0,1,0,0,0,0⟩,.s 94,.s 94],[.s 32,.s 32,.s 32,.s 32],[.s 50,.s 50,.s 50,.s 50]],[.s 20 4,.s 20 4,.s 20 4,.s 20 4]⟩,
⟨13,-2,1,22,[[.s 21,.s 21,.s 21,.s 21],[.s 24,.s 24,.s 24,.s 24],[.s 33,.s 33,.s 33,.s 33],[.s 34,.s 34,.s 34,.s 34],[.s 51,.s 51,.s 51,.s 51]],[.s 21 4,.s 21 4,.s 21 4,.s 21 4]⟩,
⟨13,-2,2,26,[[.s 22,.s 22,.s 22,.s 22],[.s 25,.s 25,.s 25,.s 25],[.s 30,.s 30,.s 30,.s 30],[.s 35,.s 35,.s 35,.s 35],[.s 52,.s 52,.s 52,.s 52]],[.s 22 4,.s 22 4,.s 22 4,.s 22 4]⟩,
⟨13,-2,3,23,[[.s 23,.s 23,.s 23,.s 23],[.s 26,.s 26,.s 26,.s 26],[.s 31,.s 31,.s 31,.s 31],[.s 36,.s 36,.s 36,.s 36],[.s 53,.s 53,.s 53,.s 53]],[.s 23 4,.s 23 4,.s 23 4,.s 23 4]⟩,
⟨13,-2,4,22,[[.s 24,.s 24,.s 24,.s 24],[.s 31,.s 31,.s 31,.s 31],[.f ⟨18,20,0,0,1,0,0,0,0⟩,.s 70,.f ⟨18,20,0,1,2,0,0,0,0⟩,.s 70],[.s 51,.s 51,.s 51,.s 51],[.s 54,.s 54,.s 54,.s 54],[.f ⟨18,30,0,0,1,0,0,0,0⟩,.s 80,.f ⟨18,30,0,1,2,0,0,0,0⟩,.s 80]],[.s 24 4,.s 24 4,.s 24 4,.s 24 4]⟩,
⟨13,-2,5,26,[[.s 25,.s 25,.s 25,.s 25],[.s 32,.s 32,.s 32,.s 32],[.s 37,.s 37,.s 37,.s 37],[.s 52,.s 52,.s 52,.s 52],[.s 55,.s 55,.s 55,.s 55],[.s 57,.s 57,.s 57,.s 57]],[.s 25 4,.s 25 4,.s 25 4,.s 25 4]⟩,
⟨13,-2,6,24,[[.s 26,.s 26,.s 26,.s 26],[.s 33,.s 33,.s 33,.s 33],[.s 38,.s 38,.s 38,.s 38],[.s 53,.s 53,.s 53,.s 53],[.s 56,.s 56,.s 56,.s 56],[.s 58,.s 58,.s 58,.s 58]],[.s 26 4,.s 26 4,.s 26 4,.s 26 4]⟩,
⟨13,-2,7,25,[[.s 25,.s 25,.s 25,.s 25],[.s 27,.s 27,.s 27,.s 27],[.s 29,.s 29,.s 29,.s 29],[.s 35,.s 35,.s 35,.s 35],[.s 39,.s 39,.s 39,.s 39],[.s 57,.s 57,.s 57,.s 57]],[.s 27 5,.s 27 5,.s 27 5,.s 27 5]⟩,
⟨13,-2,8,24,[[.s 26,.s 26,.s 26,.s 26],[.s 28,.s 28,.s 28,.s 28],[.s 29,.s 29,.s 29,.s 29],[.s 36,.s 36,.s 36,.s 36],[.s 39,.s 39,.s 39,.s 39],[.s 58,.s 58,.s 58,.s 58]],[.s 26 5,.s 26 5,.s 26 5,.s 26 5]⟩,
⟨13,-2,9,25,[[.s 29,.s 29,.s 29,.s 29],[.s 37,.s 37,.s 37,.s 37],[.s 38,.s 38,.s 38,.s 38],[.s 57,.s 57,.s 57,.s 57],[.s 58,.s 58,.s 58,.s 58],[.s 59,.s 59,.s 59,.s 59]],[.s 29 5,.s 29 5,.s 29 5,.s 29 5]⟩,
⟨14,-3,0,34,[[.f ⟨14,114,0,0,1,0,0,0,0⟩,.f ⟨14,114,1,0,2,0,0,0,0⟩,.s 4,.s 4],[.g 17 10,.f ⟨17,10,1,0,1,0,0,0,0⟩,.s 90,.s 90],[.f ⟨14,124,0,0,1,0,0,0,0⟩,.f ⟨14,124,1,0,2,0,0,0,0⟩,.s 14,.s 14],[.s 42,.s 42,.s 42,.s 42],[.s 60,.s 60,.s 60,.s 60]],[.s 42 2,.s 42 2,.s 90 4,.s 90 4]⟩,
⟨14,-3,1,29,[[.g 17 11,.f ⟨17,11,1,0,1,0,0,0,0⟩,.s 91,.s 91],[.g 17 14,.f ⟨17,14,1,0,1,0,0,0,0⟩,.s 94,.s 94],[.s 43,.s 43,.s 43,.s 43],[.s 44,.s 44,.s 44,.s 44],[.s 61,.s 61,.s 61,.s 61]],[.f ⟨17,11,0,0,0,0,0,0,4⟩,.f ⟨17,11,1,0,1,0,0,0,4⟩,.s 91 4,.s 91 4]⟩,
⟨14,-3,2,33,[[.g 17 12,.f ⟨17,12,1,0,1,0,0,0,0⟩,.s 92,.s 92],[.g 17 15,.f ⟨17,15,1,0,1,0,0,0,0⟩,.s 95,.s 95],[.s 40,.s 40,.s 40,.s 40],[.s 45,.s 45,.s 45,.s 45],[.s 62,.s 62,.s 62,.s 62]],[.f ⟨17,15,0,0,0,0,0,0,3⟩,.f ⟨17,15,1,0,1,0,0,0,3⟩,.s 92 4,.s 92 4]⟩,
⟨14,-3,3,30,[[.g 17 13,.f ⟨17,13,1,0,1,0,0,0,0⟩,.s 93,.s 93],[.g 17 16,.f ⟨17,16,1,0,1,0,0,0,0⟩,.s 96,.s 96],[.s 41,.s 41,.s 41,.s 41],[.s 46,.s 46,.s 46,.s 46],[.s 63,.s 63,.s 63,.s 63]],[.f ⟨17,13,0,0,0,0,0,0,4⟩,.f ⟨17,13,1,0,1,0,0,0,4⟩,.s 93 4,.s 93 4]⟩,
⟨14,-3,4,29,[[.g 17 14,.f ⟨17,14,1,0,1,0,0,0,0⟩,.s 94,.s 94],[.s 41,.s 41,.s 41,.s 41],[.s 50,.s 50,.s 50,.s 50],[.s 61,.s 61,.s 61,.s 61],[.s 64,.s 64,.s 64,.s 64],[.s 0,.s 0,.s 0,.s 0]],[.f ⟨17,14,0,0,0,0,0,0,4⟩,.f ⟨17,14,1,0,1,0,0,0,4⟩,.s 94 4,.s 94 4]⟩,
⟨14,-3,5,33,[[.g 17 15,.f ⟨17,15,1,0,1,0,0,0,0⟩,.s 95,.s 95],[.s 42,.s 42,.s 42,.s 42],[.s 47,.s 47,.s 47,.s 47],[.s 62,.s 62,.s 62,.s 62],[.s 65,.s 65,.s 65,.s 65],[.s 67,.s 67,.s 67,.s 67]],[.f ⟨17,15,0,0,0,0,0,0,4⟩,.f ⟨17,15,1,0,1,0,0,0,4⟩,.s 95 4,.s 95 4]⟩,
⟨14,-3,6,31,[[.g 17 16,.f ⟨17,16,1,0,1,0,0,0,0⟩,.s 96,.s 96],[.s 43,.s 43,.s 43,.s 43],[.s 48,.s 48,.s 48,.s 48],[.s 63,.s 63,.s 63,.s 63],[.s 66,.s 66,.s 66,.s 66],[.s 68,.s 68,.s 68,.s 68]],[.f ⟨17,16,0,0,0,0,0,0,4⟩,.f ⟨17,16,1,0,1,0,0,0,4⟩,.s 96 4,.s 96 4]⟩,
⟨14,-3,7,32,[[.g 17 15,.f ⟨17,15,1,0,1,0,0,0,0⟩,.s 95,.s 95],[.g 17 17,.f ⟨17,17,1,0,1,0,0,0,0⟩,.s 97,.s 97],[.g 17 19,.f ⟨17,19,1,0,1,0,0,0,0⟩,.s 99,.s 99],[.s 45,.s 45,.s 45,.s 45],[.s 49,.s 49,.s 49,.s 49],[.s 67,.s 67,.s 67,.s 67]],[.f ⟨17,17,0,0,0,0,0,0,5⟩,.f ⟨17,17,1,0,1,0,0,0,5⟩,.s 97 5,.s 97 5]⟩,
⟨14,-3,8,31,[[.g 17 16,.f ⟨17,16,1,0,1,0,0,0,0⟩,.s 96,.s 96],[.g 17 18,.f ⟨17,18,1,0,1,0,0,0,0⟩,.s 98,.s 98],[.g 17 19,.f ⟨17,19,1,0,1,0,0,0,0⟩,.s 99,.s 99],[.s 46,.s 46,.s 46,.s 46],[.s 49,.s 49,.s 49,.s 49],[.s 68,.s 68,.s 68,.s 68]],[.f ⟨17,16,0,0,0,0,0,0,5⟩,.f ⟨17,16,1,0,1,0,0,0,5⟩,.s 96 5,.s 96 5]⟩,
⟨14,-3,9,32,[[.g 17 19,.f ⟨17,19,1,0,1,0,0,0,0⟩,.s 99,.s 99],[.s 47,.s 47,.s 47,.s 47],[.s 48,.s 48,.s 48,.s 48],[.s 67,.s 67,.s 67,.s 67],[.s 68,.s 68,.s 68,.s 68],[.s 69,.s 69,.s 69,.s 69]],[.f ⟨17,19,0,0,0,0,0,0,5⟩,.f ⟨17,19,1,0,1,0,0,0,5⟩,.s 99 5,.s 99 5]⟩,
⟨14,-2,0,28,[[.g 17 14,.f ⟨17,14,1,0,1,0,0,0,0⟩,.s 94,.s 94],[.s 30,.s 30,.s 30,.s 30],[.s 44,.s 44,.s 44,.s 44],[.s 52,.s 52,.s 52,.s 52],[.s 0,.s 0,.s 0,.s 0]],[.s 30 4,.s 30 4,.s 30 4,.s 30 4]⟩,
⟨14,-2,1,23,[[.s 31,.s 31,.s 31,.s 31],[.s 34,.s 34,.s 34,.s 34],[.s 53,.s 53,.s 53,.s 53],[.s 54,.s 54,.s 54,.s 54],[.s 1,.s 1,.s 1,.s 1]],[.s 31 4,.s 31 4,.s 31 4,.s 31 4]⟩,
⟨14,-2,2,27,[[.s 32,.s 32,.s 32,.s 32],[.s 35,.s 35,.s 35,.s 35],[.s 50,.s 50,.s 50,.s 50],[.s 55,.s 55,.s 55,.s 55],[.s 2,.s 2,.s 2,.s 2]],[.s 32 4,.s 32 4,.s 32 4,.s 32 4]⟩,
⟨14,-2,3,24,[[.s 33,.s 33,.s 33,.s 33],[.s 36,.s 36,.s 36,.s 36],[.s 51,.s 51,.s 51,.s 51],[.s 56,.s 56,.s 56,.s 56],[.s 3,.s 3,.s 3,.s 3]],[.s 33 4,.s 33 4,.s 33 4,.s 33 4]⟩,
⟨14,-2,4,23,[[.s 34,.s 34,.s 34,.s 34],[.s 51,.s 51,.s 51,.s 51],[.f ⟨18,30,0,0,1,0,0,0,0⟩,.s 80,.f ⟨18,30,0,1,2,0,0,0,0⟩,.s 80],[.s 1,.s 1,.s 1,.s 1],[.s 4,.s 4,.s 4,.s 4],[.f ⟨18,40,0,0,1,0,0,0,0⟩,.s 90,.f ⟨18,40,0,1,2,0,0,0,0⟩,.s 90]],[.s 34 4,.s 34 4,.s 34 4,.s 34 4]⟩,
⟨14,-2,5,27,[[.s 35,.s 35,.s 35,.s 35],[.s 52,.s 52,.s 52,.s 52],[.s 57,.s 57,.s 57,.s 57],[.s 2,.s 2,.s 2,.s 2],[.s 5,.s 5,.s 5,.s 5],[.s 7,.s 7,.s 7,.s 7]],[.s 35 4,.s 35 4,.s 35 4,.s 35 4]⟩,
⟨14,-2,6,25,[[.s 36,.s 36,.s 36,.s 36],[.s 53,.s 53,.s 53,.s 53],[.s 58,.s 58,.s 58,.s 58],[.s 3,.s 3,.s 3,.s 3],[.s 6,.s 6,.s 6,.s 6],[.s 8,.s 8,.s 8,.s 8]],[.s 36 4,.s 36 4,.s 36 4,.s 36 4]⟩,
⟨14,-2,7,26,[[.s 35,.s 35,.s 35,.s 35],[.s 37,.s 37,.s 37,.s 37],[.s 39,.s 39,.s 39,.s 39],[.s 55,.s 55,.s 55,.s 55],[.s 59,.s 59,.s 59,.s 59],[.s 7,.s 7,.s 7,.s 7]],[.s 37 5,.s 37 5,.s 37 5,.s 37 5]⟩,
⟨14,-2,8,25,[[.s 36,.s 36,.s 36,.s 36],[.s 38,.s 38,.s 38,.s 38],[.s 39,.s 39,.s 39,.s 39],[.s 56,.s 56,.s 56,.s 56],[.s 59,.s 59,.s 59,.s 59],[.s 8,.s 8,.s 8,.s 8]],[.s 36 5,.s 36 5,.s 36 5,.s 36 5]⟩,
⟨14,-2,9,26,[[.s 39,.s 39,.s 39,.s 39],[.s 57,.s 57,.s 57,.s 57],[.s 58,.s 58,.s 58,.s 58],[.s 7,.s 7,.s 7,.s 7],[.s 8,.s 8,.s 8,.s 8],[.s 9,.s 9,.s 9,.s 9]],[.s 39 5,.s 39 5,.s 39 5,.s 39 5]⟩,
⟨15,-3,0,35,[[.f ⟨14,124,0,0,1,0,0,0,0⟩,.f ⟨14,124,1,0,2,0,0,0,0⟩,.s 14,.s 14],[.s 40,.s 40,.s 40,.s 40],[.f ⟨14,134,0,0,1,0,0,0,0⟩,.f ⟨14,134,1,0,2,0,0,0,0⟩,.s 24,.s 24],[.s 62,.s 62,.s 62,.s 62],[.s 70,.s 70,.s 70,.s 70]],[.s 40 4,.s 40 4,.s 40 4,.s 40 4]⟩,
⟨15,-3,1,30,[[.s 41,.s 41,.s 41,.s 41],[.s 44,.s 44,.s 44,.s 44],[.s 63,.s 63,.s 63,.s 63],[.s 64,.s 64,.s 64,.s 64],[.s 71,.s 71,.s 71,.s 71]],[.s 41 4,.s 41 4,.s 41 4,.s 41 4]⟩,
⟨15,-3,2,34,[[.s 42,.s 42,.s 42,.s 42],[.s 45,.s 45,.s 45,.s 45],[.s 60,.s 60,.s 60,.s 60],[.s 65,.s 65,.s 65,.s 65],[.s 72,.s 72,.s 72,.s 72]],[.s 42 4,.s 42 4,.s 42 4,.s 42 4]⟩,
⟨15,-3,3,31,[[.s 43,.s 43,.s 43,.s 43],[.s 46,.s 46,.s 46,.s 46],[.s 61,.s 61,.s 61,.s 61],[.s 66,.s 66,.s 66,.s 66],[.s 73,.s 73,.s 73,.s 73]],[.s 43 4,.s 43 4,.s 43 4,.s 43 4]⟩,
⟨15,-3,4,30,[[.s 44,.s 44,.s 44,.s 44],[.s 61,.s 61,.s 61,.s 61],[.s 0,.s 0,.s 0,.s 0],[.s 71,.s 71,.s 71,.s 71],[.s 74,.s 74,.s 74,.s 74],[.s 10,.s 10,.s 10,.s 10]],[.s 44 4,.s 44 4,.s 44 4,.s 44 4]⟩,
⟨15,-3,5,34,[[.s 45,.s 45,.s 45,.s 45],[.s 62,.s 62,.s 62,.s 62],[.s 67,.s 67,.s 67,.s 67],[.s 72,.s 72,.s 72,.s 72],[.s 75,.s 75,.s 75,.s 75],[.s 77,.s 77,.s 77,.s 77]],[.s 45 4,.s 45 4,.s 45 4,.s 45 4]⟩,
⟨15,-3,6,32,[[.s 46,.s 46,.s 46,.s 46],[.s 63,.s 63,.s 63,.s 63],[.s 68,.s 68,.s 68,.s 68],[.s 73,.s 73,.s 73,.s 73],[.s 76,.s 76,.s 76,.s 76],[.s 78,.s 78,.s 78,.s 78]],[.s 46 4,.s 46 4,.s 46 4,.s 46 4]⟩,
⟨15,-3,7,33,[[.s 45,.s 45,.s 45,.s 45],[.s 47,.s 47,.s 47,.s 47],[.s 49,.s 49,.s 49,.s 49],[.s 65,.s 65,.s 65,.s 65],[.s 69,.s 69,.s 69,.s 69],[.s 77,.s 77,.s 77,.s 77]],[.s 47 5,.s 47 5,.s 47 5,.s 47 5]⟩,
⟨15,-3,8,32,[[.s 46,.s 46,.s 46,.s 46],[.s 48,.s 48,.s 48,.s 48],[.s 49,.s 49,.s 49,.s 49],[.s 66,.s 66,.s 66,.s 66],[.s 69,.s 69,.s 69,.s 69],[.s 78,.s 78,.s 78,.s 78]],[.s 46 5,.s 46 5,.s 46 5,.s 46 5]⟩,
⟨15,-3,9,33,[[.s 49,.s 49,.s 49,.s 49],[.s 67,.s 67,.s 67,.s 67],[.s 68,.s 68,.s 68,.s 68],[.s 77,.s 77,.s 77,.s 77],[.s 78,.s 78,.s 78,.s 78],[.s 79,.s 79,.s 79,.s 79]],[.s 49 5,.s 49 5,.s 49 5,.s 49 5]⟩,
⟨16,-3,0,36,[[.f ⟨14,134,0,0,1,0,0,0,0⟩,.f ⟨14,134,1,0,2,0,0,0,0⟩,.s 24,.s 24],[.s 60,.s 60,.s 60,.s 60],[.f ⟨3,4,0,0,1,0,0,0,0⟩,.f ⟨3,4,1,0,2,0,0,0,0⟩,.s 34,.s 34],[.s 72,.s 72,.s 72,.s 72],[.s 80,.s 80,.s 80,.s 80]],[.s 60 4,.s 60 4,.s 60 4,.s 60 4]⟩,
⟨16,-3,1,31,[[.s 61,.s 61,.s 61,.s 61],[.s 64,.s 64,.s 64,.s 64],[.s 73,.s 73,.s 73,.s 73],[.s 74,.s 74,.s 74,.s 74],[.s 81,.s 81,.s 81,.s 81]],[.s 61 4,.s 61 4,.s 61 4,.s 61 4]⟩,
⟨16,-3,2,35,[[.s 62,.s 62,.s 62,.s 62],[.s 65,.s 65,.s 65,.s 65],[.s 70,.s 70,.s 70,.s 70],[.s 75,.s 75,.s 75,.s 75],[.s 82,.s 82,.s 82,.s 82]],[.s 62 4,.s 62 4,.s 62 4,.s 62 4]⟩,
⟨16,-3,3,32,[[.s 63,.s 63,.s 63,.s 63],[.s 66,.s 66,.s 66,.s 66],[.s 71,.s 71,.s 71,.s 71],[.s 76,.s 76,.s 76,.s 76],[.s 83,.s 83,.s 83,.s 83]],[.s 63 4,.s 63 4,.s 63 4,.s 63 4]⟩,
⟨16,-3,4,31,[[.s 64,.s 64,.s 64,.s 64],[.s 71,.s 71,.s 71,.s 71],[.s 10,.s 10,.s 10,.s 10],[.s 81,.s 81,.s 81,.s 81],[.s 84,.s 84,.s 84,.s 84],[.s 20,.s 20,.s 20,.s 20]],[.s 64 4,.s 64 4,.s 64 4,.s 64 4]⟩,
⟨16,-3,5,35,[[.s 65,.s 65,.s 65,.s 65],[.s 72,.s 72,.s 72,.s 72],[.s 77,.s 77,.s 77,.s 77],[.s 82,.s 82,.s 82,.s 82],[.s 85,.s 85,.s 85,.s 85],[.s 87,.s 87,.s 87,.s 87]],[.s 65 4,.s 65 4,.s 65 4,.s 65 4]⟩,
⟨16,-3,6,33,[[.s 66,.s 66,.s 66,.s 66],[.s 73,.s 73,.s 73,.s 73],[.s 78,.s 78,.s 78,.s 78],[.s 83,.s 83,.s 83,.s 83],[.s 86,.s 86,.s 86,.s 86],[.s 88,.s 88,.s 88,.s 88]],[.s 66 4,.s 66 4,.s 66 4,.s 66 4]⟩,
⟨16,-3,7,34,[[.s 65,.s 65,.s 65,.s 65],[.s 67,.s 67,.s 67,.s 67],[.s 69,.s 69,.s 69,.s 69],[.s 75,.s 75,.s 75,.s 75],[.s 79,.s 79,.s 79,.s 79],[.s 87,.s 87,.s 87,.s 87]],[.s 67 5,.s 67 5,.s 67 5,.s 67 5]⟩,
⟨16,-3,8,33,[[.s 66,.s 66,.s 66,.s 66],[.s 68,.s 68,.s 68,.s 68],[.s 69,.s 69,.s 69,.s 69],[.s 76,.s 76,.s 76,.s 76],[.s 79,.s 79,.s 79,.s 79],[.s 88,.s 88,.s 88,.s 88]],[.s 66 5,.s 66 5,.s 66 5,.s 66 5]⟩,
⟨16,-3,9,34,[[.s 69,.s 69,.s 69,.s 69],[.s 77,.s 77,.s 77,.s 77],[.s 78,.s 78,.s 78,.s 78],[.s 87,.s 87,.s 87,.s 87],[.s 88,.s 88,.s 88,.s 88],[.s 89,.s 89,.s 89,.s 89]],[.s 69 5,.s 69 5,.s 69 5,.s 69 5]⟩,
⟨17,-3,0,37,[[.f ⟨3,4,0,0,1,0,0,0,0⟩,.f ⟨3,4,1,0,2,0,0,0,0⟩,.s 34,.s 34],[.s 70,.s 70,.s 70,.s 70],[.f ⟨17,4,0,0,1,0,0,0,0⟩,.f ⟨17,4,1,0,2,0,0,0,0⟩,.s 54,.s 54],[.s 82,.s 82,.s 82,.s 82],[.s 90,.s 90,.s 90,.s 90]],[.s 70 4,.s 70 4,.s 70 4,.s 70 4]⟩,
⟨17,-3,1,32,[[.s 71,.s 71,.s 71,.s 71],[.s 74,.s 74,.s 74,.s 74],[.s 83,.s 83,.s 83,.s 83],[.s 84,.s 84,.s 84,.s 84],[.s 91,.s 91,.s 91,.s 91]],[.s 71 4,.s 71 4,.s 71 4,.s 71 4]⟩,
⟨17,-3,2,36,[[.s 72,.s 72,.s 72,.s 72],[.s 75,.s 75,.s 75,.s 75],[.s 80,.s 80,.s 80,.s 80],[.s 85,.s 85,.s 85,.s 85],[.s 92,.s 92,.s 92,.s 92]],[.s 72 4,.s 72 4,.s 72 4,.s 72 4]⟩,
⟨17,-3,3,33,[[.s 73,.s 73,.s 73,.s 73],[.s 76,.s 76,.s 76,.s 76],[.s 81,.s 81,.s 81,.s 81],[.s 86,.s 86,.s 86,.s 86],[.s 93,.s 93,.s 93,.s 93]],[.s 73 4,.s 73 4,.s 73 4,.s 73 4]⟩,
⟨17,-3,4,32,[[.s 74,.s 74,.s 74,.s 74],[.s 81,.s 81,.s 81,.s 81],[.s 20,.s 20,.s 20,.s 20],[.s 91,.s 91,.s 91,.s 91],[.s 94,.s 94,.s 94,.s 94],[.s 30,.s 30,.s 30,.s 30]],[.s 74 4,.s 74 4,.s 74 4,.s 74 4]⟩,
⟨17,-3,5,36,[[.s 75,.s 75,.s 75,.s 75],[.s 82,.s 82,.s 82,.s 82],[.s 87,.s 87,.s 87,.s 87],[.s 92,.s 92,.s 92,.s 92],[.s 95,.s 95,.s 95,.s 95],[.s 97,.s 97,.s 97,.s 97]],[.s 75 4,.s 75 4,.s 75 4,.s 75 4]⟩,
⟨17,-3,6,34,[[.s 76,.s 76,.s 76,.s 76],[.s 83,.s 83,.s 83,.s 83],[.s 88,.s 88,.s 88,.s 88],[.s 93,.s 93,.s 93,.s 93],[.s 96,.s 96,.s 96,.s 96],[.s 98,.s 98,.s 98,.s 98]],[.s 76 4,.s 76 4,.s 76 4,.s 76 4]⟩,
⟨17,-3,7,35,[[.s 75,.s 75,.s 75,.s 75],[.s 77,.s 77,.s 77,.s 77],[.s 79,.s 79,.s 79,.s 79],[.s 85,.s 85,.s 85,.s 85],[.s 89,.s 89,.s 89,.s 89],[.s 97,.s 97,.s 97,.s 97]],[.s 77 5,.s 77 5,.s 77 5,.s 77 5]⟩,
⟨17,-3,8,34,[[.s 76,.s 76,.s 76,.s 76],[.s 78,.s 78,.s 78,.s 78],[.s 79,.s 79,.s 79,.s 79],[.s 86,.s 86,.s 86,.s 86],[.s 89,.s 89,.s 89,.s 89],[.s 98,.s 98,.s 98,.s 98]],[.s 76 5,.s 76 5,.s 76 5,.s 76 5]⟩,
⟨17,-3,9,35,[[.s 79,.s 79,.s 79,.s 79],[.s 87,.s 87,.s 87,.s 87],[.s 88,.s 88,.s 88,.s 88],[.s 97,.s 97,.s 97,.s 97],[.s 98,.s 98,.s 98,.s 98],[.s 99,.s 99,.s 99,.s 99]],[.s 79 5,.s 79 5,.s 79 5,.s 79 5]⟩,
⟨18,-3,0,38,[[.f ⟨17,4,0,0,1,0,0,0,0⟩,.f ⟨17,4,1,0,2,0,0,0,0⟩,.s 54,.s 54],[.s 80,.s 80,.s 80,.s 80],[.s 4,.s 4,.s 4,.s 4],[.s 92,.s 92,.s 92,.s 92],[.s 40,.s 40,.s 40,.s 40]],[.s 80 4,.s 80 4,.s 80 4,.s 80 4]⟩,
⟨18,-3,1,33,[[.s 81,.s 81,.s 81,.s 81],[.s 84,.s 84,.s 84,.s 84],[.s 93,.s 93,.s 93,.s 93],[.s 94,.s 94,.s 94,.s 94],[.s 41,.s 41,.s 41,.s 41]],[.s 81 4,.s 81 4,.s 81 4,.s 81 4]⟩,
⟨18,-3,2,37,[[.s 82,.s 82,.s 82,.s 82],[.s 85,.s 85,.s 85,.s 85],[.s 90,.s 90,.s 90,.s 90],[.s 95,.s 95,.s 95,.s 95],[.s 42,.s 42,.s 42,.s 42]],[.s 82 4,.s 82 4,.s 82 4,.s 82 4]⟩,
⟨18,-3,3,34,[[.s 83,.s 83,.s 83,.s 83],[.s 86,.s 86,.s 86,.s 86],[.s 91,.s 91,.s 91,.s 91],[.s 96,.s 96,.s 96,.s 96],[.s 43,.s 43,.s 43,.s 43]],[.s 83 4,.s 83 4,.s 83 4,.s 83 4]⟩,
⟨18,-3,4,33,[[.s 84,.s 84,.s 84,.s 84],[.s 91,.s 91,.s 91,.s 91],[.s 30,.s 30,.s 30,.s 30],[.s 41,.s 41,.s 41,.s 41],[.s 44,.s 44,.s 44,.s 44],[.s 50,.s 50,.s 50,.s 50]],[.s 84 4,.s 84 4,.s 84 4,.s 84 4]⟩,
⟨18,-3,5,37,[[.s 85,.s 85,.s 85,.s 85],[.s 92,.s 92,.s 92,.s 92],[.s 97,.s 97,.s 97,.s 97],[.s 42,.s 42,.s 42,.s 42],[.s 45,.s 45,.s 45,.s 45],[.s 47,.s 47,.s 47,.s 47]],[.s 85 4,.s 85 4,.s 85 4,.s 85 4]⟩,
⟨18,-3,6,35,[[.s 86,.s 86,.s 86,.s 86],[.s 93,.s 93,.s 93,.s 93],[.s 98,.s 98,.s 98,.s 98],[.s 43,.s 43,.s 43,.s 43],[.s 46,.s 46,.s 46,.s 46],[.s 48,.s 48,.s 48,.s 48]],[.s 86 4,.s 86 4,.s 86 4,.s 86 4]⟩,
⟨18,-3,7,36,[[.s 85,.s 85,.s 85,.s 85],[.s 87,.s 87,.s 87,.s 87],[.s 89,.s 89,.s 89,.s 89],[.s 95,.s 95,.s 95,.s 95],[.s 99,.s 99,.s 99,.s 99],[.s 47,.s 47,.s 47,.s 47]],[.s 87 5,.s 87 5,.s 87 5,.s 87 5]⟩,
⟨18,-3,8,35,[[.s 86,.s 86,.s 86,.s 86],[.s 88,.s 88,.s 88,.s 88],[.s 89,.s 89,.s 89,.s 89],[.s 96,.s 96,.s 96,.s 96],[.s 99,.s 99,.s 99,.s 99],[.s 48,.s 48,.s 48,.s 48]],[.s 86 5,.s 86 5,.s 86 5,.s 86 5]⟩,
⟨18,-3,9,36,[[.s 89,.s 89,.s 89,.s 89],[.s 97,.s 97,.s 97,.s 97],[.s 98,.s 98,.s 98,.s 98],[.s 47,.s 47,.s 47,.s 47],[.s 48,.s 48,.s 48,.s 48],[.s 49,.s 49,.s 49,.s 49]],[.s 89 5,.s 89 5,.s 89 5,.s 89 5]⟩]⟩,
⟨0,0,0,0,0,[(2,-8,1),(0,5,1),(-2,8,-2),(0,-5,-5)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨5,1,0,8,[[.g 4 34],[.g 6 0],[.g 4 44],[.s 2],[.g 21 0]],[.f ⟨4,34,0,0,0,0,0,0,5⟩]⟩,
⟨5,1,1,14,[[.g 6 1],[.g 6 4],[.s 3],[.s 4],[.g 21 1]],[.s 3 2]⟩,
⟨5,1,2,9,[[.g 6 2],[.g 6 5],[.s 0],[.s 5],[.g 21 2]],[.f ⟨6,2,0,0,0,0,0,0,4⟩]⟩,
⟨5,1,3,13,[[.g 6 3],[.g 6 6],[.s 1],[.s 6],[.g 21 3]],[.f ⟨6,6,0,0,0,0,0,0,3⟩]⟩,
⟨5,1,4,15,[[.g 6 4],[.s 1],[.g 25 100],[.g 21 1],[.g 21 4],[.g 25 120]],[.s 1 3]⟩,
⟨5,1,5,10,[[.g 6 5],[.s 2],[.s 7],[.g 21 2],[.g 21 5],[.g 21 7]],[.f ⟨6,5,0,0,0,0,0,0,4⟩]⟩,
⟨5,1,6,12,[[.g 6 6],[.s 3],[.s 8],[.g 21 3],[.g 21 6],[.g 21 8]],[.s 8 3]⟩,
⟨5,1,7,10,[[.g 6 5],[.g 6 7],[.g 6 9],[.s 5],[.s 9],[.g 21 7]],[.f ⟨6,5,0,0,0,0,0,0,5⟩]⟩,
⟨5,1,8,11,[[.g 6 6],[.g 6 8],[.g 6 9],[.s 6],[.s 9],[.g 21 8]],[.f ⟨6,9,0,0,0,0,0,0,4⟩]⟩,
⟨5,1,9,11,[[.g 6 9],[.s 7],[.s 8],[.g 21 7],[.g 21 8],[.g 21 9]],[.f ⟨6,9,0,0,0,0,0,0,5⟩]⟩]⟩,
⟨1,5,0,0,0,[(2,-8,3),(0,5,1),(0,-5,-5)],2,-8,3,10,0,0,0,0,5,0,0,0,
[⟨6,1,0,9,[[.g 4 44,.f ⟨5,44,1,0,0,0,0,0,0⟩],[.g 20 0,.s 40],[.g 5 4,.f ⟨5,4,1,0,1,0,0,0,0⟩],[.s 2,.s 2],[.s 10,.s 10]],[.f ⟨4,44,0,0,0,0,0,0,5⟩,.f ⟨5,44,1,0,0,0,0,0,5⟩]⟩,
⟨6,1,1,14,[[.g 20 1,.s 41],[.g 20 4,.s 44],[.s 3,.s 3],[.s 4,.s 4],[.s 11,.s 11]],[.s 3 2,.s 41 4]⟩,
⟨6,1,2,10,[[.g 20 2,.s 42],[.g 20 5,.s 45],[.s 0,.s 0],[.s 5,.s 5],[.s 12,.s 12]],[.f ⟨20,2,0,0,0,0,0,0,4⟩,.s 42 4]⟩,
⟨6,1,3,13,[[.g 20 3,.s 43],[.g 20 6,.s 46],[.s 1,.s 1],[.s 6,.s 6],[.s 13,.s 13]],[.f ⟨20,6,0,0,0,0,0,0,3⟩,.s 43 4]⟩,
⟨6,1,4,15,[[.g 20 4,.s 44],[.s 1,.s 1],[.g 25 120,.f ⟨23,10,1,0,0,0,0,0,0⟩],[.s 11,.s 11],[.s 14,.s 14],[.g 25 130,.f ⟨23,20,1,0,0,0,0,0,0⟩]],[.s 1 3,.s 44 4]⟩,
⟨6,1,5,11,[[.g 20 5,.s 45],[.s 2,.s 2],[.s 7,.s 7],[.s 12,.s 12],[.s 15,.s 15],[.s 17,.s 17]],[.f ⟨20,5,0,0,0,0,0,0,4⟩,.s 45 4]⟩,
⟨6,1,6,13,[[.g 20 6,.s 46],[.s 3,.s 3],[.s 8,.s 8],[.s 13,.s 13],[.s 16,.s 16],[.s 18,.s 18]],[.f ⟨20,6,0,0,0,0,0,0,4⟩,.s 46 4]⟩,
⟨6,1,7,11,[[.g 20 5,.s 45],[.g 20 7,.s 47],[.g 20 9,.s 49],[.s 5,.s 5],[.s 9,.s 9],[.s 17,.s 17]],[.f ⟨20,5,0,0,0,0,0,0,5⟩,.s 45 5]⟩,
⟨6,1,8,12,[[.g 20 6,.s 46],[.g 20 8,.s 48],[.g 20 9,.s 49],[.s 6,.s 6],[.s 9,.s 9],[.s 18,.s 18]],[.f ⟨20,8,0,0,0,0,0,0,5⟩,.s 48 5]⟩,
⟨6,1,9,12,[[.g 20 9,.s 49],[.s 7,.s 7],[.s 8,.s 8],[.s 17,.s 17],[.s 18,.s 18],[.s 19,.s 19]],[.f ⟨20,9,0,0,0,0,0,0,5⟩,.s 49 5]⟩,
⟨7,1,0,10,[[.g 5 4,.f ⟨5,4,1,0,1,0,0,0,0⟩],[.s 0,.s 0],[.g 5 14,.f ⟨5,14,1,0,1,0,0,0,0⟩],[.s 12,.s 12],[.s 20,.s 20]],[.f ⟨5,4,0,0,0,0,0,0,5⟩,.f ⟨5,4,1,0,1,0,0,0,5⟩]⟩,
⟨7,1,1,15,[[.s 1,.s 1],[.s 4,.s 4],[.s 13,.s 13],[.s 14,.s 14],[.s 21,.s 21]],[.s 1 4,.s 1 4]⟩,
⟨7,1,2,11,[[.s 2,.s 2],[.s 5,.s 5],[.s 10,.s 10],[.s 15,.s 15],[.s 22,.s 22]],[.s 2 4,.s 2 4]⟩,
⟨7,1,3,14,[[.s 3,.s 3],[.s 6,.s 6],[.s 11,.s 11],[.s 16,.s 16],[.s 23,.s 23]],[.s 3 4,.s 3 4]⟩,
⟨7,1,4,16,[[.s 4,.s 4],[.s 11,.s 11],[.g 25 130,.f ⟨23,20,1,0,0,0,0,0,0⟩],[.s 21,.s 21],[.s 24,.s 24],[.g 7 0,.f ⟨23,30,1,0,0,0,0,0,0⟩]],[.s 4 4,.s 4 4]⟩,
⟨7,1,5,12,[[.s 5,.s 5],[.s 12,.s 12],[.s 17,.s 17],[.s 22,.s 22],[.s 25,.s 25],[.s 27,.s 27]],[.s 5 4,.s 5 4]⟩,
⟨7,1,6,14,[[.s 6,.s 6],[.s 13,.s 13],[.s 18,.s 18],[.s 23,.s 23],[.s 26,.s 26],[.s 28,.s 28]],[.s 6 4,.s 6 4]⟩,
⟨7,1,7,12,[[.s 5,.s 5],[.s 7,.s 7],[.s 9,.s 9],[.s 15,.s 15],[.s 19,.s 19],[.s 27,.s 27]],[.s 5 5,.s 5 5]⟩,
⟨7,1,8,13,[[.s 6,.s 6],[.s 8,.s 8],[.s 9,.s 9],[.s 16,.s 16],[.s 19,.s 19],[.s 28,.s 28]],[.s 8 5,.s 8 5]⟩,
⟨7,1,9,13,[[.s 9,.s 9],[.s 17,.s 17],[.s 18,.s 18],[.s 27,.s 27],[.s 28,.s 28],[.s 29,.s 29]],[.s 9 5,.s 9 5]⟩,
⟨8,1,0,11,[[.g 5 14,.f ⟨5,14,1,0,1,0,0,0,0⟩],[.s 10,.s 10],[.g 5 24,.f ⟨5,24,1,0,1,0,0,0,0⟩],[.s 22,.s 22],[.s 30,.s 30]],[.f ⟨5,14,0,0,0,0,0,0,5⟩,.f ⟨5,14,1,0,1,0,0,0,5⟩]⟩,
⟨8,1,1,16,[[.s 11,.s 11],[.s 14,.s 14],[.s 23,.s 23],[.s 24,.s 24],[.s 31,.s 31]],[.s 11 4,.s 11 4]⟩,
⟨8,1,2,12,[[.s 12,.s 12],[.s 15,.s 15],[.s 20,.s 20],[.s 25,.s 25],[.s 32,.s 32]],[.s 12 4,.s 12 4]⟩,
⟨8,1,3,15,[[.s 13,.s 13],[.s 16,.s 16],[.s 21,.s 21],[.s 26,.s 26],[.s 33,.s 33]],[.s 13 4,.s 13 4]⟩,
⟨8,1,4,17,[[.s 14,.s 14],[.s 21,.s 21],[.g 7 0,.f ⟨23,30,1,0,0,0,0,0,0⟩],[.s 31,.s 31],[.s 34,.s 34],[.g 22 0,.f ⟨23,40,1,0,0,0,0,0,0⟩]],[.s 14 4,.s 14 4]⟩,
⟨8,1,5,13,[[.s 15,.s 15],[.s 22,.s 22],[.s 27,.s 27],[.s 32,.s 32],[.s 35,.s 35],[.s 37,.s 37]],[.s 15 4,.s 15 4]⟩,
⟨8,1,6,15,[[.s 16,.s 16],[.s 23,.s 23],[.s 28,.s 28],[.s 33,.s 33],[.s 36,.s 36],[.s 38,.s 38]],[.s 16 4,.s 16 4]⟩,
⟨8,1,7,13,[[.s 15,.s 15],[.s 17,.s 17],[.s 19,.s 19],[.s 25,.s 25],[.s 29,.s 29],[.s 37,.s 37]],[.s 15 5,.s 15 5]⟩,
⟨8,1,8,14,[[.s 16,.s 16],[.s 18,.s 18],[.s 19,.s 19],[.s 26,.s 26],[.s 29,.s 29],[.s 38,.s 38]],[.s 18 5,.s 18 5]⟩,
⟨8,1,9,14,[[.s 19,.s 19],[.s 27,.s 27],[.s 28,.s 28],[.s 37,.s 37],[.s 38,.s 38],[.s 39,.s 39]],[.s 19 5,.s 19 5]⟩,
⟨9,1,0,12,[[.g 5 24,.f ⟨5,24,1,0,1,0,0,0,0⟩],[.s 20,.s 20],[.g 5 34,.f ⟨5,34,1,0,1,0,0,0,0⟩],[.s 32,.s 32],[.s 40,.s 40]],[.f ⟨5,24,0,0,0,0,0,0,5⟩,.f ⟨5,24,1,0,1,0,0,0,5⟩]⟩,
⟨9,1,1,17,[[.s 21,.s 21],[.s 24,.s 24],[.s 33,.s 33],[.s 34,.s 34],[.s 41,.s 41]],[.s 21 4,.s 21 4]⟩,
⟨9,1,2,13,[[.s 22,.s 22],[.s 25,.s 25],[.s 30,.s 30],[.s 35,.s 35],[.s 42,.s 42]],[.s 22 4,.s 22 4]⟩,
⟨9,1,3,16,[[.s 23,.s 23],[.s 26,.s 26],[.s 31,.s 31],[.s 36,.s 36],[.s 43,.s 43]],[.s 23 4,.s 23 4]⟩,
⟨9,1,4,18,[[.s 24,.s 24],[.s 31,.s 31],[.g 22 0,.f ⟨23,40,1,0,0,0,0,0,0⟩],[.s 41,.s 41],[.s 44,.s 44],[.g 23 0,.f ⟨23,0,1,0,1,0,0,0,0⟩]],[.s 24 4,.s 24 4]⟩,
⟨9,1,5,14,[[.s 25,.s 25],[.s 32,.s 32],[.s 37,.s 37],[.s 42,.s 42],[.s 45,.s 45],[.s 47,.s 47]],[.s 25 4,.s 25 4]⟩,
⟨9,1,6,16,[[.s 26,.s 26],[.s 33,.s 33],[.s 38,.s 38],[.s 43,.s 43],[.s 46,.s 46],[.s 48,.s 48]],[.s 26 4,.s 26 4]⟩,
⟨9,1,7,14,[[.s 25,.s 25],[.s 27,.s 27],[.s 29,.s 29],[.s 35,.s 35],[.s 39,.s 39],[.s 47,.s 47]],[.s 25 5,.s 25 5]⟩,
⟨9,1,8,15,[[.s 26,.s 26],[.s 28,.s 28],[.s 29,.s 29],[.s 36,.s 36],[.s 39,.s 39],[.s 48,.s 48]],[.s 28 5,.s 28 5]⟩,
⟨9,1,9,15,[[.s 29,.s 29],[.s 37,.s 37],[.s 38,.s 38],[.s 47,.s 47],[.s 48,.s 48],[.s 49,.s 49]],[.s 29 5,.s 29 5]⟩,
⟨10,1,0,13,[[.g 5 34,.f ⟨5,34,1,0,1,0,0,0,0⟩],[.s 30,.s 30],[.g 5 44,.f ⟨5,44,1,0,1,0,0,0,0⟩],[.s 42,.s 42],[.s 0,.s 0]],[.f ⟨5,34,0,0,0,0,0,0,5⟩,.f ⟨5,34,1,0,1,0,0,0,5⟩]⟩,
⟨10,1,1,18,[[.s 31,.s 31],[.s 34,.s 34],[.s 43,.s 43],[.s 44,.s 44],[.s 1,.s 1]],[.s 31 4,.s 31 4]⟩,
⟨10,1,2,14,[[.s 32,.s 32],[.s 35,.s 35],[.s 40,.s 40],[.s 45,.s 45],[.s 2,.s 2]],[.s 32 4,.s 32 4]⟩,
⟨10,1,3,17,[[.s 33,.s 33],[.s 36,.s 36],[.s 41,.s 41],[.s 46,.s 46],[.s 3,.s 3]],[.s 33 4,.s 33 4]⟩,
⟨10,1,4,19,[[.s 34,.s 34],[.s 41,.s 41],[.g 23 0,.f ⟨23,0,1,0,1,0,0,0,0⟩],[.s 1,.s 1],[.s 4,.s 4],[.g 23 10,.f ⟨23,10,1,0,1,0,0,0,0⟩]],[.s 34 4,.s 34 4]⟩,
⟨10,1,5,15,[[.s 35,.s 35],[.s 42,.s 42],[.s 47,.s 47],[.s 2,.s 2],[.s 5,.s 5],[.s 7,.s 7]],[.s 35 4,.s 35 4]⟩,
⟨10,1,6,17,[[.s 36,.s 36],[.s 43,.s 43],[.s 48,.s 48],[.s 3,.s 3],[.s 6,.s 6],[.s 8,.s 8]],[.s 36 4,.s 36 4]⟩,
⟨10,1,7,15,[[.s 35,.s 35],[.s 37,.s 37],[.s 39,.s 39],[.s 45,.s 45],[.s 49,.s 49],[.s 7,.s 7]],[.s 35 5,.s 35 5]⟩,
⟨10,1,8,16,[[.s 36,.s 36],[.s 38,.s 38],[.s 39,.s 39],[.s 46,.s 46],[.s 49,.s 49],[.s 8,.s 8]],[.s 38 5,.s 38 5]⟩,
⟨10,1,9,16,[[.s 39,.s 39],[.s 47,.s 47],[.s 48,.s 48],[.s 7,.s 7],[.s 8,.s 8],[.s 9,.s 9]],[.s 39 5,.s 39 5]⟩]⟩,
⟨1,8,2,0,0,[(0,5,6),(2,-8,1),(-2,8,-2)],0,5,6,10,0,0,0,0,20,0,0,0,
[⟨9,2,0,18,[[.g 21 24,.f ⟨23,74,0,0,0,1,0,0,0⟩],[.g 7 0,.f ⟨7,0,1,0,1,0,0,0,0⟩],[.g 21 34,.f ⟨23,84,0,0,0,1,0,0,0⟩],[.s 2,.s 2],[.g 23 0,.f ⟨23,0,0,0,0,1,0,1,0⟩]],[.f ⟨21,24,0,0,0,0,0,0,5⟩,.f ⟨23,74,0,0,0,1,0,0,5⟩]⟩,
⟨9,2,1,24,[[.g 7 1,.f ⟨7,1,1,0,1,0,0,0,0⟩],[.g 7 4,.f ⟨7,4,1,0,1,0,0,0,0⟩],[.s 3,.s 3],[.s 4,.s 4],[.g 23 1,.f ⟨23,1,0,0,0,1,0,1,0⟩]],[.s 3 2,.s 3 2]⟩,
⟨9,2,2,19,[[.g 7 2,.f ⟨7,2,1,0,1,0,0,0,0⟩],[.g 7 5,.f ⟨7,5,1,0,1,0,0,0,0⟩],[.s 0,.s 0],[.s 5,.s 5],[.g 23 2,.f ⟨23,2,0,0,0,1,0,1,0⟩]],[.f ⟨7,2,0,0,0,0,0,0,4⟩,.f ⟨7,2,1,0,1,0,0,0,4⟩]⟩,
⟨9,2,3,23,[[.g 7 3,.f ⟨7,3,1,0,1,0,0,0,0⟩],[.g 7 6,.f ⟨7,6,1,0,1,0,0,0,0⟩],[.s 1,.s 1],[.s 6,.s 6],[.g 23 3,.f ⟨23,3,0,0,0,1,0,1,0⟩]],[.f ⟨7,6,0,0,0,0,0,0,3⟩,.f ⟨7,6,1,0,1,0,0,0,3⟩]⟩,
⟨9,2,4,25,[[.g 7 4,.f ⟨7,4,1,0,1,0,0,0,0⟩],[.s 1,.s 1],[.f ⟨25,30,0,0,1,0,0,0,0⟩,.f ⟨25,30,1,0,2,0,0,0,0⟩],[.g 23 1,.f ⟨23,1,0,0,0,1,0,1,0⟩],[.g 23 4,.f ⟨23,4,0,0,0,1,0,1,0⟩],[.f ⟨25,50,0,0,1,0,0,0,0⟩,.f ⟨25,50,1,0,2,0,0,0,0⟩]],[.s 1 3,.s 1 3]⟩,
⟨9,2,5,20,[[.g 7 5,.f ⟨7,5,1,0,1,0,0,0,0⟩],[.s 2,.s 2],[.s 7,.s 7],[.g 23 2,.f ⟨23,2,0,0,0,1,0,1,0⟩],[.g 23 5,.f ⟨23,5,0,0,0,1,0,1,0⟩],[.g 23 7,.f ⟨23,7,0,0,0,1,0,1,0⟩]],[.f ⟨7,5,0,0,0,0,0,0,4⟩,.f ⟨7,5,1,0,1,0,0,0,4⟩]⟩,
⟨9,2,6,22,[[.g 7 6,.f ⟨7,6,1,0,1,0,0,0,0⟩],[.s 3,.s 3],[.s 8,.s 8],[.g 23 3,.f ⟨23,3,0,0,0,1,0,1,0⟩],[.g 23 6,.f ⟨23,6,0,0,0,1,0,1,0⟩],[.g 23 8,.f ⟨23,8,0,0,0,1,0,1,0⟩]],[.s 8 3,.s 8 3]⟩,
⟨9,2,7,20,[[.g 7 5,.f ⟨7,5,1,0,1,0,0,0,0⟩],[.g 7 7,.f ⟨7,7,1,0,1,0,0,0,0⟩],[.g 7 9,.f ⟨7,9,1,0,1,0,0,0,0⟩],[.s 5,.s 5],[.s 9,.s 9],[.g 23 7,.f ⟨23,7,0,0,0,1,0,1,0⟩]],[.f ⟨7,5,0,0,0,0,0,0,5⟩,.f ⟨7,5,1,0,1,0,0,0,5⟩]⟩,
⟨9,2,8,21,[[.g 7 6,.f ⟨7,6,1,0,1,0,0,0,0⟩],[.g 7 8,.f ⟨7,8,1,0,1,0,0,0,0⟩],[.g 7 9,.f ⟨7,9,1,0,1,0,0,0,0⟩],[.s 6,.s 6],[.s 9,.s 9],[.g 23 8,.f ⟨23,8,0,0,0,1,0,1,0⟩]],[.f ⟨7,9,0,0,0,0,0,0,4⟩,.f ⟨7,9,1,0,1,0,0,0,4⟩]⟩,
⟨9,2,9,21,[[.g 7 9,.f ⟨7,9,1,0,1,0,0,0,0⟩],[.s 7,.s 7],[.s 8,.s 8],[.g 23 7,.f ⟨23,7,0,0,0,1,0,1,0⟩],[.g 23 8,.f ⟨23,8,0,0,0,1,0,1,0⟩],[.g 23 9,.f ⟨23,9,0,0,0,1,0,1,0⟩]],[.f ⟨7,9,0,0,0,0,0,0,5⟩,.f ⟨7,9,1,0,1,0,0,0,5⟩]⟩,
⟨13,3,0,28,[[.g 23 24,.f ⟨23,24,0,0,0,1,0,1,0⟩],[.g 7 10,.f ⟨7,10,1,0,1,0,0,0,0⟩],[.g 23 34,.f ⟨23,34,0,0,0,1,0,1,0⟩],[.s 12,.s 12],[.g 23 50,.f ⟨23,50,0,0,0,1,0,1,0⟩]],[.f ⟨23,24,0,0,0,0,0,0,5⟩,.f ⟨23,24,0,0,0,1,0,1,5⟩]⟩,
⟨13,3,1,34,[[.g 7 11,.f ⟨7,11,1,0,1,0,0,0,0⟩],[.g 7 14,.f ⟨7,14,1,0,1,0,0,0,0⟩],[.s 13,.s 13],[.s 14,.s 14],[.g 23 51,.f ⟨23,51,0,0,0,1,0,1,0⟩]],[.s 13 2,.s 13 2]⟩,
⟨13,3,2,29,[[.g 7 12,.f ⟨7,12,1,0,1,0,0,0,0⟩],[.g 7 15,.f ⟨7,15,1,0,1,0,0,0,0⟩],[.s 10,.s 10],[.s 15,.s 15],[.g 23 52,.f ⟨23,52,0,0,0,1,0,1,0⟩]],[.f ⟨7,12,0,0,0,0,0,0,4⟩,.f ⟨7,12,1,0,1,0,0,0,4⟩]⟩,
⟨13,3,3,33,[[.g 7 13,.f ⟨7,13,1,0,1,0,0,0,0⟩],[.g 7 16,.f ⟨7,16,1,0,1,0,0,0,0⟩],[.s 11,.s 11],[.s 16,.s 16],[.g 23 53,.f ⟨23,53,0,0,0,1,0,1,0⟩]],[.f ⟨7,16,0,0,0,0,0,0,3⟩,.f ⟨7,16,1,0,1,0,0,0,3⟩]⟩,
⟨13,3,4,35,[[.g 7 14,.f ⟨7,14,1,0,1,0,0,0,0⟩],[.s 11,.s 11],[.f ⟨25,100,0,0,1,0,0,0,0⟩,.f ⟨25,100,1,0,2,0,0,0,0⟩],[.g 23 51,.f ⟨23,51,0,0,0,1,0,1,0⟩],[.g 23 54,.f ⟨23,54,0,0,0,1,0,1,0⟩],[.f ⟨25,120,0,0,1,0,0,0,0⟩,.f ⟨25,120,1,0,2,0,0,0,0⟩]],[.s 11 3,.s 11 3]⟩,
⟨13,3,5,30,[[.g 7 15,.f ⟨7,15,1,0,1,0,0,0,0⟩],[.s 12,.s 12],[.s 17,.s 17],[.g 23 52,.f ⟨23,52,0,0,0,1,0,1,0⟩],[.g 23 55,.f ⟨23,55,0,0,0,1,0,1,0⟩],[.g 23 57,.f ⟨23,57,0,0,0,1,0,1,0⟩]],[.f ⟨7,15,0,0,0,0,0,0,4⟩,.f ⟨7,15,1,0,1,0,0,0,4⟩]⟩,
⟨13,3,6,32,[[.g 7 16,.f ⟨7,16,1,0,1,0,0,0,0⟩],[.s 13,.s 13],[.s 18,.s 18],[.g 23 53,.f ⟨23,53,0,0,0,1,0,1,0⟩],[.g 23 56,.f ⟨23,56,0,0,0,1,0,1,0⟩],[.g 23 58,.f ⟨23,58,0,0,0,1,0,1,0⟩]],[.s 18 3,.s 18 3]⟩,
⟨13,3,7,30,[[.g 7 15,.f ⟨7,15,1,0,1,0,0,0,0⟩],[.g 7 17,.f ⟨7,17,1,0,1,0,0,0,0⟩],[.g 7 19,.f ⟨7,19,1,0,1,0,0,0,0⟩],[.s 15,.s 15],[.s 19,.s 19],[.g 23 57,.f ⟨23,57,0,0,0,1,0,1,0⟩]],[.f ⟨7,15,0,0,0,0,0,0,5⟩,.f ⟨7,15,1,0,1,0,0,0,5⟩]⟩,
⟨13,3,8,31,[[.g 7 16,.f ⟨7,16,1,0,1,0,0,0,0⟩],[.g 7 18,.f ⟨7,18,1,0,1,0,0,0,0⟩],[.g 7 19,.f ⟨7,19,1,0,1,0,0,0,0⟩],[.s 16,.s 16],[.s 19,.s 19],[.g 23 58,.f ⟨23,58,0,0,0,1,0,1,0⟩]],[.f ⟨7,19,0,0,0,0,0,0,4⟩,.f ⟨7,19,1,0,1,0,0,0,4⟩]⟩,
⟨13,3,9,31,[[.g 7 19,.f ⟨7,19,1,0,1,0,0,0,0⟩],[.s 17,.s 17],[.s 18,.s 18],[.g 23 57,.f ⟨23,57,0,0,0,1,0,1,0⟩],[.g 23 58,.f ⟨23,58,0,0,0,1,0,1,0⟩],[.g 23 59,.f ⟨23,59,0,0,0,1,0,1,0⟩]],[.f ⟨7,19,0,0,0,0,0,0,5⟩,.f ⟨7,19,1,0,1,0,0,0,5⟩]⟩]⟩,
⟨2,5,0,8,2,[(2,-8,3),(0,5,6)],2,-8,3,10,0,5,6,10,5,20,4,1,
[⟨10,2,0,19,[[.g 21 34,.f ⟨21,34,1,0,1,0,0,0,0⟩,.s 84,.s 84],[.g 22 0,.s 40,.f ⟨22,0,0,1,1,0,0,0,0⟩,.s 40],[.g 21 44,.f ⟨21,44,1,0,1,0,0,0,0⟩,.s 94,.s 94],[.s 2,.s 2,.s 2,.s 2],[.s 10,.s 10,.s 10,.s 10]],[.f ⟨21,34,0,0,0,0,0,0,5⟩,.f ⟨21,34,1,0,1,0,0,0,5⟩,.s 84 5,.s 84 5]⟩,
⟨10,2,1,24,[[.g 22 1,.s 41,.f ⟨22,1,0,1,1,0,0,0,0⟩,.s 41],[.g 22 4,.s 44,.f ⟨22,4,0,1,1,0,0,0,0⟩,.s 44],[.s 3,.s 3,.s 3,.s 3],[.s 4,.s 4,.s 4,.s 4],[.s 11,.s 11,.s 11,.s 11]],[.s 3 2,.s 41 4,.s 3 2,.s 41 4]⟩,
⟨10,2,2,20,[[.g 22 2,.s 42,.f ⟨22,2,0,1,1,0,0,0,0⟩,.s 42],[.g 22 5,.s 45,.f ⟨22,5,0,1,1,0,0,0,0⟩,.s 45],[.s 0,.s 0,.s 0,.s 0],[.s 5,.s 5,.s 5,.s 5],[.s 12,.s 12,.s 12,.s 12]],[.f ⟨22,2,0,0,0,0,0,0,4⟩,.s 42 4,.f ⟨22,2,0,1,1,0,0,0,4⟩,.s 42 4]⟩,
⟨10,2,3,23,[[.g 22 3,.s 43,.f ⟨22,3,0,1,1,0,0,0,0⟩,.s 43],[.g 22 6,.s 46,.f ⟨22,6,0,1,1,0,0,0,0⟩,.s 46],[.s 1,.s 1,.s 1,.s 1],[.s 6,.s 6,.s 6,.s 6],[.s 13,.s 13,.s 13,.s 13]],[.f ⟨22,6,0,0,0,0,0,0,3⟩,.s 43 4,.f ⟨22,6,0,1,1,0,0,0,3⟩,.s 43 4]⟩,
⟨10,2,4,25,[[.g 22 4,.s 44,.f ⟨22,4,0,1,1,0,0,0,0⟩,.s 44],[.s 1,.s 1,.s 1,.s 1],[.f ⟨25,50,0,0,1,0,0,0,0⟩,.s 60,.f ⟨25,50,0,1,2,0,0,0,0⟩,.s 60],[.s 11,.s 11,.s 11,.s 11],[.s 14,.s 14,.s 14,.s 14],[.f ⟨25,70,0,0,1,0,0,0,0⟩,.s 70,.f ⟨25,70,0,1,2,0,0,0,0⟩,.s 70]],[.s 1 3,.s 44 4,.s 1 3,.s 44 4]⟩,
⟨10,2,5,21,[[.g 22 5,.s 45,.f ⟨22,5,0,1,1,0,0,0,0⟩,.s 45],[.s 2,.s 2,.s 2,.s 2],[.s 7,.s 7,.s 7,.s 7],[.s 12,.s 12,.s 12,.s 12],[.s 15,.s 15,.s 15,.s 15],[.s 17,.s 17,.s 17,.s 17]],[.f ⟨22,5,0,0,0,0,0,0,4⟩,.s 45 4,.f ⟨22,5,0,1,1,0,0,0,4⟩,.s 45 4]⟩,
⟨10,2,6,23,[[.g 22 6,.s 46,.f ⟨22,6,0,1,1,0,0,0,0⟩,.s 46],[.s 3,.s 3,.s 3,.s 3],[.s 8,.s 8,.s 8,.s 8],[.s 13,.s 13,.s 13,.s 13],[.s 16,.s 16,.s 16,.s 16],[.s 18,.s 18,.s 18,.s 18]],[.f ⟨22,6,0,0,0,0,0,0,4⟩,.s 46 4,.f ⟨22,6,0,1,1,0,0,0,4⟩,.s 46 4]⟩,
⟨10,2,7,21,[[.g 22 5,.s 45,.f ⟨22,5,0,1,1,0,0,0,0⟩,.s 45],[.g 22 7,.s 47,.f ⟨22,7,0,1,1,0,0,0,0⟩,.s 47],[.g 22 9,.s 49,.f ⟨22,9,0,1,1,0,0,0,0⟩,.s 49],[.s 5,.s 5,.s 5,.s 5],[.s 9,.s 9,.s 9,.s 9],[.s 17,.s 17,.s 17,.s 17]],[.f ⟨22,5,0,0,0,0,0,0,5⟩,.s 45 5,.f ⟨22,5,0,1,1,0,0,0,5⟩,.s 45 5]⟩,
⟨10,2,8,22,[[.g 22 6,.s 46,.f ⟨22,6,0,1,1,0,0,0,0⟩,.s 46],[.g 22 8,.s 48,.f ⟨22,8,0,1,1,0,0,0,0⟩,.s 48],[.g 22 9,.s 49,.f ⟨22,9,0,1,1,0,0,0,0⟩,.s 49],[.s 6,.s 6,.s 6,.s 6],[.s 9,.s 9,.s 9,.s 9],[.s 18,.s 18,.s 18,.s 18]],[.f ⟨22,8,0,0,0,0,0,0,5⟩,.s 48 5,.f ⟨22,8,0,1,1,0,0,0,5⟩,.s 48 5]⟩,
⟨10,2,9,22,[[.g 22 9,.s 49,.f ⟨22,9,0,1,1,0,0,0,0⟩,.s 49],[.s 7,.s 7,.s 7,.s 7],[.s 8,.s 8,.s 8,.s 8],[.s 17,.s 17,.s 17,.s 17],[.s 18,.s 18,.s 18,.s 18],[.s 19,.s 19,.s 19,.s 19]],[.f ⟨22,9,0,0,0,0,0,0,5⟩,.s 49 5,.f ⟨22,9,0,1,1,0,0,0,5⟩,.s 49 5]⟩,
⟨11,2,0,20,[[.g 21 44,.f ⟨21,44,1,0,1,0,0,0,0⟩,.s 94,.s 94],[.s 0,.s 0,.s 0,.s 0],[.f ⟨21,4,0,0,1,0,0,0,0⟩,.f ⟨21,4,1,0,2,0,0,0,0⟩,.s 54,.s 54],[.s 12,.s 12,.s 12,.s 12],[.s 20,.s 20,.s 20,.s 20]],[.f ⟨21,44,0,0,0,0,0,0,5⟩,.f ⟨21,44,1,0,1,0,0,0,5⟩,.s 94 5,.s 94 5]⟩,
⟨11,2,1,25,[[.s 1,.s 1,.s 1,.s 1],[.s 4,.s 4,.s 4,.s 4],[.s 13,.s 13,.s 13,.s 13],[.s 14,.s 14,.s 14,.s 14],[.s 21,.s 21,.s 21,.s 21]],[.s 1 4,.s 1 4,.s 1 4,.s 1 4]⟩,
⟨11,2,2,21,[[.s 2,.s 2,.s 2,.s 2],[.s 5,.s 5,.s 5,.s 5],[.s 10,.s 10,.s 10,.s 10],[.s 15,.s 15,.s 15,.s 15],[.s 22,.s 22,.s 22,.s 22]],[.s 2 4,.s 2 4,.s 2 4,.s 2 4]⟩,
⟨11,2,3,24,[[.s 3,.s 3,.s 3,.s 3],[.s 6,.s 6,.s 6,.s 6],[.s 11,.s 11,.s 11,.s 11],[.s 16,.s 16,.s 16,.s 16],[.s 23,.s 23,.s 23,.s 23]],[.s 3 4,.s 3 4,.s 3 4,.s 3 4]⟩,
⟨11,2,4,26,[[.s 4,.s 4,.s 4,.s 4],[.s 11,.s 11,.s 11,.s 11],[.f ⟨25,70,0,0,1,0,0,0,0⟩,.s 70,.f ⟨25,70,0,1,2,0,0,0,0⟩,.s 70],[.s 21,.s 21,.s 21,.s 21],[.s 24,.s 24,.s 24,.s 24],[.g 7 10,.s 80,.f ⟨7,10,0,1,1,0,0,0,0⟩,.s 80]],[.s 4 4,.s 4 4,.s 4 4,.s 4 4]⟩,
⟨11,2,5,22,[[.s 5,.s 5,.s 5,.s 5],[.s 12,.s 12,.s 12,.s 12],[.s 17,.s 17,.s 17,.s 17],[.s 22,.s 22,.s 22,.s 22],[.s 25,.s 25,.s 25,.s 25],[.s 27,.s 27,.s 27,.s 27]],[.s 5 4,.s 5 4,.s 5 4,.s 5 4]⟩,
⟨11,2,6,24,[[.s 6,.s 6,.s 6,.s 6],[.s 13,.s 13,.s 13,.s 13],[.s 18,.s 18,.s 18,.s 18],[.s 23,.s 23,.s 23,.s 23],[.s 26,.s 26,.s 26,.s 26],[.s 28,.s 28,.s 28,.s 28]],[.s 6 4,.s 6 4,.s 6 4,.s 6 4]⟩,
⟨11,2,7,22,[[.s 5,.s 5,.s 5,.s 5],[.s 7,.s 7,.s 7,.s 7],[.s 9,.s 9,.s 9,.s 9],[.s 15,.s 15,.s 15,.s 15],[.s 19,.s 19,.s 19,.s 19],[.s 27,.s 27,.s 27,.s 27]],[.s 5 5,.s 5 5,.s 5 5,.s 5 5]⟩,
⟨11,2,8,23,[[.s 6,.s 6,.s 6,.s 6],[.s 8,.s 8,.s 8,.s 8],[.s 9,.s 9,.s 9,.s 9],[.s 16,.s 16,.s 16,.s 16],[.s 19,.s 19,.s 19,.s 19],[.s 28,.s 28,.s 28,.s 28]],[.s 8 5,.s 8 5,.s 8 5,.s 8 5]⟩,
⟨11,2,9,23,[[.s 9,.s 9,.s 9,.s 9],[.s 17,.s 17,.s 17,.s 17],[.s 18,.s 18,.s 18,.s 18],[.s 27,.s 27,.s 27,.s 27],[.s 28,.s 28,.s 28,.s 28],[.s 29,.s 29,.s 29,.s 29]],[.s 9 5,.s 9 5,.s 9 5,.s 9 5]⟩,
⟨12,2,0,21,[[.f ⟨21,4,0,0,1,0,0,0,0⟩,.f ⟨21,4,1,0,2,0,0,0,0⟩,.s 54,.s 54],[.s 10,.s 10,.s 10,.s 10],[.f ⟨21,14,0,0,1,0,0,0,0⟩,.f ⟨21,14,1,0,2,0,0,0,0⟩,.s 64,.s 64],[.s 22,.s 22,.s 22,.s 22],[.s 30,.s 30,.s 30,.s 30]],[.f ⟨21,4,0,0,1,0,0,0,5⟩,.f ⟨21,4,1,0,2,0,0,0,5⟩,.s 54 5,.s 54 5]⟩,
⟨12,2,1,26,[[.s 11,.s 11,.s 11,.s 11],[.s 14,.s 14,.s 14,.s 14],[.s 23,.s 23,.s 23,.s 23],[.s 24,.s 24,.s 24,.s 24],[.s 31,.s 31,.s 31,.s 31]],[.s 11 4,.s 11 4,.s 11 4,.s 11 4]⟩,
⟨12,2,2,22,[[.s 12,.s 12,.s 12,.s 12],[.s 15,.s 15,.s 15,.s 15],[.s 20,.s 20,.s 20,.s 20],[.s 25,.s 25,.s 25,.s 25],[.s 32,.s 32,.s 32,.s 32]],[.s 12 4,.s 12 4,.s 12 4,.s 12 4]⟩,
⟨12,2,3,25,[[.s 13,.s 13,.s 13,.s 13],[.s 16,.s 16,.s 16,.s 16],[.s 21,.s 21,.s 21,.s 21],[.s 26,.s 26,.s 26,.s 26],[.s 33,.s 33,.s 33,.s 33]],[.s 13 4,.s 13 4,.s 13 4,.s 13 4]⟩,
⟨12,2,4,27,[[.s 14,.s 14,.s 14,.s 14],[.s 21,.s 21,.s 21,.s 21],[.g 7 10,.s 80,.f ⟨7,10,0,1,1,0,0,0,0⟩,.s 80],[.s 31,.s 31,.s 31,.s 31],[.s 34,.s 34,.s 34,.s 34],[.g 22 10,.s 90,.f ⟨22,10,0,1,1,0,0,0,0⟩,.s 90]],[.s 14 4,.s 14 4,.s 14 4,.s 14 4]⟩,
⟨12,2,5,23,[[.s 15,.s 15,.s 15,.s 15],[.s 22,.s 22,.s 22,.s 22],[.s 27,.s 27,.s 27,.s 27],[.s 32,.s 32,.s 32,.s 32],[.s 35,.s 35,.s 35,.s 35],[.s 37,.s 37,.s 37,.s 37]],[.s 15 4,.s 15 4,.s 15 4,.s 15 4]⟩,
⟨12,2,6,25,[[.s 16,.s 16,.s 16,.s 16],[.s 23,.s 23,.s 23,.s 23],[.s 28,.s 28,.s 28,.s 28],[.s 33,.s 33,.s 33,.s 33],[.s 36,.s 36,.s 36,.s 36],[.s 38,.s 38,.s 38,.s 38]],[.s 16 4,.s 16 4,.s 16 4,.s 16 4]⟩,
⟨12,2,7,23,[[.s 15,.s 15,.s 15,.s 15],[.s 17,.s 17,.s 17,.s 17],[.s 19,.s 19,.s 19,.s 19],[.s 25,.s 25,.s 25,.s 25],[.s 29,.s 29,.s 29,.s 29],[.s 37,.s 37,.s 37,.s 37]],[.s 15 5,.s 15 5,.s 15 5,.s 15 5]⟩,
⟨12,2,8,24,[[.s 16,.s 16,.s 16,.s 16],[.s 18,.s 18,.s 18,.s 18],[.s 19,.s 19,.s 19,.s 19],[.s 26,.s 26,.s 26,.s 26],[.s 29,.s 29,.s 29,.s 29],[.s 38,.s 38,.s 38,.s 38]],[.s 18 5,.s 18 5,.s 18 5,.s 18 5]⟩,
⟨12,2,9,24,[[.s 19,.s 19,.s 19,.s 19],[.s 27,.s 27,.s 27,.s 27],[.s 28,.s 28,.s 28,.s 28],[.s 37,.s 37,.s 37,.s 37],[.s 38,.s 38,.s 38,.s 38],[.s 39,.s 39,.s 39,.s 39]],[.s 19 5,.s 19 5,.s 19 5,.s 19 5]⟩,
⟨13,2,0,22,[[.f ⟨21,14,0,0,1,0,0,0,0⟩,.f ⟨21,14,1,0,2,0,0,0,0⟩,.s 64,.s 64],[.s 20,.s 20,.s 20,.s 20],[.f ⟨21,24,0,0,1,0,0,0,0⟩,.f ⟨21,24,1,0,2,0,0,0,0⟩,.s 74,.s 74],[.s 32,.s 32,.s 32,.s 32],[.s 40,.s 40,.s 40,.s 40]],[.f ⟨21,14,0,0,1,0,0,0,5⟩,.f ⟨21,14,1,0,2,0,0,0,5⟩,.s 64 5,.s 64 5]⟩,
⟨13,2,1,27,[[.s 21,.s 21,.s 21,.s 21],[.s 24,.s 24,.s 24,.s 24],[.s 33,.s 33,.s 33,.s 33],[.s 34,.s 34,.s 34,.s 34],[.s 41,.s 41,.s 41,.s 41]],[.s 21 4,.s 21 4,.s 21 4,.s 21 4]⟩,
⟨13,2,2,23,[[.s 22,.s 22,.s 22,.s 22],[.s 25,.s 25,.s 25,.s 25],[.s 30,.s 30,.s 30,.s 30],[.s 35,.s 35,.s 35,.s 35],[.s 42,.s 42,.s 42,.s 42]],[.s 22 4,.s 22 4,.s 22 4,.s 22 4]⟩,
⟨13,2,3,26,[[.s 23,.s 23,.s 23,.s 23],[.s 26,.s 26,.s 26,.s 26],[.s 31,.s 31,.s 31,.s 31],[.s 36,.s 36,.s 36,.s 36],[.s 43,.s 43,.s 43,.s 43]],[.s 23 4,.s 23 4,.s 23 4,.s 23 4]⟩,
⟨13,2,4,28,[[.s 24,.s 24,.s 24,.s 24],[.s 31,.s 31,.s 31,.s 31],[.g 22 10,.s 90,.f ⟨22,10,0,1,1,0,0,0,0⟩,.s 90],[.s 41,.s 41,.s 41,.s 41],[.s 44,.s 44,.s 44,.s 44],[.s 50,.s 50,.s 50,.s 50]],[.s 24 4,.s 24 4,.s 24 4,.s 24 4]⟩,
⟨13,2,5,24,[[.s 25,.s 25,.s 25,.s 25],[.s 32,.s 32,.s 32,.s 32],[.s 37,.s 37,.s 37,.s 37],[.s 42,.s 42,.s 42,.s 42],[.s 45,.s 45,.s 45,.s 45],[.s 47,.s 47,.s 47,.s 47]],[.s 25 4,.s 25 4,.s 25 4,.s 25 4]⟩,
⟨13,2,6,26,[[.s 26,.s 26,.s 26,.s 26],[.s 33,.s 33,.s 33,.s 33],[.s 38,.s 38,.s 38,.s 38],[.s 43,.s 43,.s 43,.s 43],[.s 46,.s 46,.s 46,.s 46],[.s 48,.s 48,.s 48,.s 48]],[.s 26 4,.s 26 4,.s 26 4,.s 26 4]⟩,
⟨13,2,7,24,[[.s 25,.s 25,.s 25,.s 25],[.s 27,.s 27,.s 27,.s 27],[.s 29,.s 29,.s 29,.s 29],[.s 35,.s 35,.s 35,.s 35],[.s 39,.s 39,.s 39,.s 39],[.s 47,.s 47,.s 47,.s 47]],[.s 25 5,.s 25 5,.s 25 5,.s 25 5]⟩,
⟨13,2,8,25,[[.s 26,.s 26,.s 26,.s 26],[.s 28,.s 28,.s 28,.s 28],[.s 29,.s 29,.s 29,.s 29],[.s 36,.s 36,.s 36,.s 36],[.s 39,.s 39,.s 39,.s 39],[.s 48,.s 48,.s 48,.s 48]],[.s 28 5,.s 28 5,.s 28 5,.s 28 5]⟩,
⟨13,2,9,25,[[.s 29,.s 29,.s 29,.s 29],[.s 37,.s 37,.s 37,.s 37],[.s 38,.s 38,.s 38,.s 38],[.s 47,.s 47,.s 47,.s 47],[.s 48,.s 48,.s 48,.s 48],[.s 49,.s 49,.s 49,.s 49]],[.s 29 5,.s 29 5,.s 29 5,.s 29 5]⟩,
⟨14,2,0,23,[[.f ⟨21,24,0,0,1,0,0,0,0⟩,.f ⟨21,24,1,0,2,0,0,0,0⟩,.s 74,.s 74],[.s 30,.s 30,.s 30,.s 30],[.f ⟨21,34,0,0,1,0,0,0,0⟩,.f ⟨21,34,1,0,2,0,0,0,0⟩,.s 84,.s 84],[.s 42,.s 42,.s 42,.s 42],[.s 0,.s 0,.s 0,.s 0]],[.f ⟨21,24,0,0,1,0,0,0,5⟩,.f ⟨21,24,1,0,2,0,0,0,5⟩,.s 74 5,.s 74 5]⟩,
⟨14,2,1,28,[[.s 31,.s 31,.s 31,.s 31],[.s 34,.s 34,.s 34,.s 34],[.s 43,.s 43,.s 43,.s 43],[.s 44,.s 44,.s 44,.s 44],[.s 1,.s 1,.s 1,.s 1]],[.s 31 4,.s 31 4,.s 31 4,.s 31 4]⟩,
⟨14,2,2,24,[[.s 32,.s 32,.s 32,.s 32],[.s 35,.s 35,.s 35,.s 35],[.s 40,.s 40,.s 40,.s 40],[.s 45,.s 45,.s 45,.s 45],[.s 2,.s 2,.s 2,.s 2]],[.s 32 4,.s 32 4,.s 32 4,.s 32 4]⟩,
⟨14,2,3,27,[[.s 33,.s 33,.s 33,.s 33],[.s 36,.s 36,.s 36,.s 36],[.s 41,.s 41,.s 41,.s 41],[.s 46,.s 46,.s 46,.s 46],[.s 3,.s 3,.s 3,.s 3]],[.s 33 4,.s 33 4,.s 33 4,.s 33 4]⟩,
⟨14,2,4,29,[[.s 34,.s 34,.s 34,.s 34],[.s 41,.s 41,.s 41,.s 41],[.s 50,.s 50,.s 50,.s 50],[.s 1,.s 1,.s 1,.s 1],[.s 4,.s 4,.s 4,.s 4],[.s 60,.s 60,.s 60,.s 60]],[.s 34 4,.s 34 4,.s 34 4,.s 34 4]⟩,
⟨14,2,5,25,[[.s 35,.s 35,.s 35,.s 35],[.s 42,.s 42,.s 42,.s 42],[.s 47,.s 47,.s 47,.s 47],[.s 2,.s 2,.s 2,.s 2],[.s 5,.s 5,.s 5,.s 5],[.s 7,.s 7,.s 7,.s 7]],[.s 35 4,.s 35 4,.s 35 4,.s 35 4]⟩,
⟨14,2,6,27,[[.s 36,.s 36,.s 36,.s 36],[.s 43,.s 43,.s 43,.s 43],[.s 48,.s 48,.s 48,.s 48],[.s 3,.s 3,.s 3,.s 3],[.s 6,.s 6,.s 6,.s 6],[.s 8,.s 8,.s 8,.s 8]],[.s 36 4,.s 36 4,.s 36 4,.s 36 4]⟩,
⟨14,2,7,25,[[.s 35,.s 35,.s 35,.s 35],[.s 37,.s 37,.s 37,.s 37],[.s 39,.s 39,.s 39,.s 39],[.s 45,.s 45,.s 45,.s 45],[.s 49,.s 49,.s 49,.s 49],[.s 7,.s 7,.s 7,.s 7]],[.s 35 5,.s 35 5,.s 35 5,.s 35 5]⟩,
⟨14,2,8,26,[[.s 36,.s 36,.s 36,.s 36],[.s 38,.s 38,.s 38,.s 38],[.s 39,.s 39,.s 39,.s 39],[.s 46,.s 46,.s 46,.s 46],[.s 49,.s 49,.s 49,.s 49],[.s 8,.s 8,.s 8,.s 8]],[.s 38 5,.s 38 5,.s 38 5,.s 38 5]⟩,
⟨14,2,9,26,[[.s 39,.s 39,.s 39,.s 39],[.s 47,.s 47,.s 47,.s 47],[.s 48,.s 48,.s 48,.s 48],[.s 7,.s 7,.s 7,.s 7],[.s 8,.s 8,.s 8,.s 8],[.s 9,.s 9,.s 9,.s 9]],[.s 39 5,.s 39 5,.s 39 5,.s 39 5]⟩,
⟨14,3,0,29,[[.s 34,.s 34,.s 34,.s 34],[.g 22 10,.s 90,.f ⟨22,10,0,1,1,0,0,0,0⟩,.s 90],[.s 44,.s 44,.s 44,.s 44],[.s 52,.s 52,.s 52,.s 52],[.s 60,.s 60,.s 60,.s 60]],[.s 34 5,.s 34 5,.s 34 5,.s 34 5]⟩,
⟨14,3,1,34,[[.g 22 11,.s 91,.f ⟨22,11,0,1,1,0,0,0,0⟩,.s 91],[.g 22 14,.s 94,.f ⟨22,14,0,1,1,0,0,0,0⟩,.s 94],[.s 53,.s 53,.s 53,.s 53],[.s 54,.s 54,.s 54,.s 54],[.s 61,.s 61,.s 61,.s 61]],[.s 53 2,.s 91 4,.s 53 2,.s 91 4]⟩,
⟨14,3,2,30,[[.g 22 12,.s 92,.f ⟨22,12,0,1,1,0,0,0,0⟩,.s 92],[.g 22 15,.s 95,.f ⟨22,15,0,1,1,0,0,0,0⟩,.s 95],[.s 50,.s 50,.s 50,.s 50],[.s 55,.s 55,.s 55,.s 55],[.s 62,.s 62,.s 62,.s 62]],[.f ⟨22,12,0,0,0,0,0,0,4⟩,.s 92 4,.f ⟨22,12,0,1,1,0,0,0,4⟩,.s 92 4]⟩,
⟨14,3,3,33,[[.g 22 13,.s 93,.f ⟨22,13,0,1,1,0,0,0,0⟩,.s 93],[.g 22 16,.s 96,.f ⟨22,16,0,1,1,0,0,0,0⟩,.s 96],[.s 51,.s 51,.s 51,.s 51],[.s 56,.s 56,.s 56,.s 56],[.s 63,.s 63,.s 63,.s 63]],[.f ⟨22,16,0,0,0,0,0,0,3⟩,.s 93 4,.f ⟨22,16,0,1,1,0,0,0,3⟩,.s 93 4]⟩,
⟨14,3,4,35,[[.g 22 14,.s 94,.f ⟨22,14,0,1,1,0,0,0,0⟩,.s 94],[.s 51,.s 51,.s 51,.s 51],[.f ⟨25,120,0,0,1,0,0,0,0⟩,.s 10,.f ⟨25,120,0,1,2,0,0,0,0⟩,.s 10],[.s 61,.s 61,.s 61,.s 61],[.s 64,.s 64,.s 64,.s 64],[.f ⟨25,130,0,0,1,0,0,0,0⟩,.s 20,.f ⟨25,130,0,1,2,0,0,0,0⟩,.s 20]],[.s 51 3,.s 94 4,.s 51 3,.s 94 4]⟩,
⟨14,3,5,31,[[.g 22 15,.s 95,.f ⟨22,15,0,1,1,0,0,0,0⟩,.s 95],[.s 52,.s 52,.s 52,.s 52],[.s 57,.s 57,.s 57,.s 57],[.s 62,.s 62,.s 62,.s 62],[.s 65,.s 65,.s 65,.s 65],[.s 67,.s 67,.s 67,.s 67]],[.f ⟨22,15,0,0,0,0,0,0,4⟩,.s 95 4,.f ⟨22,15,0,1,1,0,0,0,4⟩,.s 95 4]⟩,
⟨14,3,6,33,[[.g 22 16,.s 96,.f ⟨22,16,0,1,1,0,0,0,0⟩,.s 96],[.s 53,.s 53,.s 53,.s 53],[.s 58,.s 58,.s 58,.s 58],[.s 63,.s 63,.s 63,.s 63],[.s 66,.s 66,.s 66,.s 66],[.s 68,.s 68,.s 68,.s 68]],[.f ⟨22,16,0,0,0,0,0,0,4⟩,.s 96 4,.f ⟨22,16,0,1,1,0,0,0,4⟩,.s 96 4]⟩,
⟨14,3,7,31,[[.g 22 15,.s 95,.f ⟨22,15,0,1,1,0,0,0,0⟩,.s 95],[.g 22 17,.s 97,.f ⟨22,17,0,1,1,0,0,0,0⟩,.s 97],[.g 22 19,.s 99,.f ⟨22,19,0,1,1,0,0,0,0⟩,.s 99],[.s 55,.s 55,.s 55,.s 55],[.s 59,.s 59,.s 59,.s 59],[.s 67,.s 67,.s 67,.s 67]],[.f ⟨22,15,0,0,0,0,0,0,5⟩,.s 95 5,.f ⟨22,15,0,1,1,0,0,0,5⟩,.s 95 5]⟩,
⟨14,3,8,32,[[.g 22 16,.s 96,.f ⟨22,16,0,1,1,0,0,0,0⟩,.s 96],[.g 22 18,.s 98,.f ⟨22,18,0,1,1,0,0,0,0⟩,.s 98],[.g 22 19,.s 99,.f ⟨22,19,0,1,1,0,0,0,0⟩,.s 99],[.s 56,.s 56,.s 56,.s 56],[.s 59,.s 59,.s 59,.s 59],[.s 68,.s 68,.s 68,.s 68]],[.f ⟨22,18,0,0,0,0,0,0,5⟩,.s 98 5,.f ⟨22,18,0,1,1,0,0,0,5⟩,.s 98 5]⟩,
⟨14,3,9,32,[[.g 22 19,.s 99,.f ⟨22,19,0,1,1,0,0,0,0⟩,.s 99],[.s 57,.s 57,.s 57,.s 57],[.s 58,.s 58,.s 58,.s 58],[.s 67,.s 67,.s 67,.s 67],[.s 68,.s 68,.s 68,.s 68],[.s 69,.s 69,.s 69,.s 69]],[.f ⟨22,19,0,0,0,0,0,0,5⟩,.s 99 5,.f ⟨22,19,0,1,1,0,0,0,5⟩,.s 99 5]⟩,
⟨15,3,0,30,[[.s 44,.s 44,.s 44,.s 44],[.s 50,.s 50,.s 50,.s 50],[.s 4,.s 4,.s 4,.s 4],[.s 62,.s 62,.s 62,.s 62],[.s 70,.s 70,.s 70,.s 70]],[.s 44 5,.s 44 5,.s 44 5,.s 44 5]⟩,
⟨15,3,1,35,[[.s 51,.s 51,.s 51,.s 51],[.s 54,.s 54,.s 54,.s 54],[.s 63,.s 63,.s 63,.s 63],[.s 64,.s 64,.s 64,.s 64],[.s 71,.s 71,.s 71,.s 71]],[.s 51 4,.s 51 4,.s 51 4,.s 51 4]⟩,
⟨15,3,2,31,[[.s 52,.s 52,.s 52,.s 52],[.s 55,.s 55,.s 55,.s 55],[.s 60,.s 60,.s 60,.s 60],[.s 65,.s 65,.s 65,.s 65],[.s 72,.s 72,.s 72,.s 72]],[.s 52 4,.s 52 4,.s 52 4,.s 52 4]⟩,
⟨15,3,3,34,[[.s 53,.s 53,.s 53,.s 53],[.s 56,.s 56,.s 56,.s 56],[.s 61,.s 61,.s 61,.s 61],[.s 66,.s 66,.s 66,.s 66],[.s 73,.s 73,.s 73,.s 73]],[.s 53 4,.s 53 4,.s 53 4,.s 53 4]⟩,
⟨15,3,4,36,[[.s 54,.s 54,.s 54,.s 54],[.s 61,.s 61,.s 61,.s 61],[.f ⟨25,130,0,0,1,0,0,0,0⟩,.s 20,.f ⟨25,130,0,1,2,0,0,0,0⟩,.s 20],[.s 71,.s 71,.s 71,.s 71],[.s 74,.s 74,.s 74,.s 74],[.f ⟨7,0,0,0,1,0,0,0,0⟩,.s 30,.f ⟨7,0,0,1,2,0,0,0,0⟩,.s 30]],[.s 54 4,.s 54 4,.s 54 4,.s 54 4]⟩,
⟨15,3,5,32,[[.s 55,.s 55,.s 55,.s 55],[.s 62,.s 62,.s 62,.s 62],[.s 67,.s 67,.s 67,.s 67],[.s 72,.s 72,.s 72,.s 72],[.s 75,.s 75,.s 75,.s 75],[.s 77,.s 77,.s 77,.s 77]],[.s 55 4,.s 55 4,.s 55 4,.s 55 4]⟩,
⟨15,3,6,34,[[.s 56,.s 56,.s 56,.s 56],[.s 63,.s 63,.s 63,.s 63],[.s 68,.s 68,.s 68,.s 68],[.s 73,.s 73,.s 73,.s 73],[.s 76,.s 76,.s 76,.s 76],[.s 78,.s 78,.s 78,.s 78]],[.s 56 4,.s 56 4,.s 56 4,.s 56 4]⟩,
⟨15,3,7,32,[[.s 55,.s 55,.s 55,.s 55],[.s 57,.s 57,.s 57,.s 57],[.s 59,.s 59,.s 59,.s 59],[.s 65,.s 65,.s 65,.s 65],[.s 69,.s 69,.s 69,.s 69],[.s 77,.s 77,.s 77,.s 77]],[.s 55 5,.s 55 5,.s 55 5,.s 55 5]⟩,
⟨15,3,8,33,[[.s 56,.s 56,.s 56,.s 56],[.s 58,.s 58,.s 58,.s 58],[.s 59,.s 59,.s 59,.s 59],[.s 66,.s 66,.s 66,.s 66],[.s 69,.s 69,.s 69,.s 69],[.s 78,.s 78,.s 78,.s 78]],[.s 58 5,.s 58 5,.s 58 5,.s 58 5]⟩,
⟨15,3,9,33,[[.s 59,.s 59,.s 59,.s 59],[.s 67,.s 67,.s 67,.s 67],[.s 68,.s 68,.s 68,.s 68],[.s 77,.s 77,.s 77,.s 77],[.s 78,.s 78,.s 78,.s 78],[.s 79,.s 79,.s 79,.s 79]],[.s 59 5,.s 59 5,.s 59 5,.s 59 5]⟩,
⟨16,3,0,31,[[.s 4,.s 4,.s 4,.s 4],[.s 60,.s 60,.s 60,.s 60],[.s 14,.s 14,.s 14,.s 14],[.s 72,.s 72,.s 72,.s 72],[.s 80,.s 80,.s 80,.s 80]],[.s 4 5,.s 4 5,.s 4 5,.s 4 5]⟩,
⟨16,3,1,36,[[.s 61,.s 61,.s 61,.s 61],[.s 64,.s 64,.s 64,.s 64],[.s 73,.s 73,.s 73,.s 73],[.s 74,.s 74,.s 74,.s 74],[.s 81,.s 81,.s 81,.s 81]],[.s 61 4,.s 61 4,.s 61 4,.s 61 4]⟩,
⟨16,3,2,32,[[.s 62,.s 62,.s 62,.s 62],[.s 65,.s 65,.s 65,.s 65],[.s 70,.s 70,.s 70,.s 70],[.s 75,.s 75,.s 75,.s 75],[.s 82,.s 82,.s 82,.s 82]],[.s 62 4,.s 62 4,.s 62 4,.s 62 4]⟩,
⟨16,3,3,35,[[.s 63,.s 63,.s 63,.s 63],[.s 66,.s 66,.s 66,.s 66],[.s 71,.s 71,.s 71,.s 71],[.s 76,.s 76,.s 76,.s 76],[.s 83,.s 83,.s 83,.s 83]],[.s 63 4,.s 63 4,.s 63 4,.s 63 4]⟩,
⟨16,3,4,37,[[.s 64,.s 64,.s 64,.s 64],[.s 71,.s 71,.s 71,.s 71],[.f ⟨7,0,0,0,1,0,0,0,0⟩,.s 30,.f ⟨7,0,0,1,2,0,0,0,0⟩,.s 30],[.s 81,.s 81,.s 81,.s 81],[.s 84,.s 84,.s 84,.s 84],[.f ⟨22,0,0,0,1,0,0,0,0⟩,.s 40,.f ⟨22,0,0,1,2,0,0,0,0⟩,.s 40]],[.s 64 4,.s 64 4,.s 64 4,.s 64 4]⟩,
⟨16,3,5,33,[[.s 65,.s 65,.s 65,.s 65],[.s 72,.s 72,.s 72,.s 72],[.s 77,.s 77,.s 77,.s 77],[.s 82,.s 82,.s 82,.s 82],[.s 85,.s 85,.s 85,.s 85],[.s 87,.s 87,.s 87,.s 87]],[.s 65 4,.s 65 4,.s 65 4,.s 65 4]⟩,
⟨16,3,6,35,[[.s 66,.s 66,.s 66,.s 66],[.s 73,.s 73,.s 73,.s 73],[.s 78,.s 78,.s 78,.s 78],[.s 83,.s 83,.s 83,.s 83],[.s 86,.s 86,.s 86,.s 86],[.s 88,.s 88,.s 88,.s 88]],[.s 66 4,.s 66 4,.s 66 4,.s 66 4]⟩,
⟨16,3,7,33,[[.s 65,.s 65,.s 65,.s 65],[.s 67,.s 67,.s 67,.s 67],[.s 69,.s 69,.s 69,.s 69],[.s 75,.s 75,.s 75,.s 75],[.s 79,.s 79,.s 79,.s 79],[.s 87,.s 87,.s 87,.s 87]],[.s 65 5,.s 65 5,.s 65 5,.s 65 5]⟩,
⟨16,3,8,34,[[.s 66,.s 66,.s 66,.s 66],[.s 68,.s 68,.s 68,.s 68],[.s 69,.s 69,.s 69,.s 69],[.s 76,.s 76,.s 76,.s 76],[.s 79,.s 79,.s 79,.s 79],[.s 88,.s 88,.s 88,.s 88]],[.s 68 5,.s 68 5,.s 68 5,.s 68 5]⟩,
⟨16,3,9,34,[[.s 69,.s 69,.s 69,.s 69],[.s 77,.s 77,.s 77,.s 77],[.s 78,.s 78,.s 78,.s 78],[.s 87,.s 87,.s 87,.s 87],[.s 88,.s 88,.s 88,.s 88],[.s 89,.s 89,.s 89,.s 89]],[.s 69 5,.s 69 5,.s 69 5,.s 69 5]⟩,
⟨17,3,0,32,[[.s 14,.s 14,.s 14,.s 14],[.s 70,.s 70,.s 70,.s 70],[.s 24,.s 24,.s 24,.s 24],[.s 82,.s 82,.s 82,.s 82],[.s 90,.s 90,.s 90,.s 90]],[.s 14 5,.s 14 5,.s 14 5,.s 14 5]⟩,
⟨17,3,1,37,[[.s 71,.s 71,.s 71,.s 71],[.s 74,.s 74,.s 74,.s 74],[.s 83,.s 83,.s 83,.s 83],[.s 84,.s 84,.s 84,.s 84],[.s 91,.s 91,.s 91,.s 91]],[.s 71 4,.s 71 4,.s 71 4,.s 71 4]⟩,
⟨17,3,2,33,[[.s 72,.s 72,.s 72,.s 72],[.s 75,.s 75,.s 75,.s 75],[.s 80,.s 80,.s 80,.s 80],[.s 85,.s 85,.s 85,.s 85],[.s 92,.s 92,.s 92,.s 92]],[.s 72 4,.s 72 4,.s 72 4,.s 72 4]⟩,
⟨17,3,3,36,[[.s 73,.s 73,.s 73,.s 73],[.s 76,.s 76,.s 76,.s 76],[.s 81,.s 81,.s 81,.s 81],[.s 86,.s 86,.s 86,.s 86],[.s 93,.s 93,.s 93,.s 93]],[.s 73 4,.s 73 4,.s 73 4,.s 73 4]⟩,
⟨17,3,4,38,[[.s 74,.s 74,.s 74,.s 74],[.s 81,.s 81,.s 81,.s 81],[.f ⟨22,0,0,0,1,0,0,0,0⟩,.s 40,.f ⟨22,0,0,1,2,0,0,0,0⟩,.s 40],[.s 91,.s 91,.s 91,.s 91],[.s 94,.s 94,.s 94,.s 94],[.s 0,.s 0,.s 0,.s 0]],[.s 74 4,.s 74 4,.s 74 4,.s 74 4]⟩,
⟨17,3,5,34,[[.s 75,.s 75,.s 75,.s 75],[.s 82,.s 82,.s 82,.s 82],[.s 87,.s 87,.s 87,.s 87],[.s 92,.s 92,.s 92,.s 92],[.s 95,.s 95,.s 95,.s 95],[.s 97,.s 97,.s 97,.s 97]],[.s 75 4,.s 75 4,.s 75 4,.s 75 4]⟩,
⟨17,3,6,36,[[.s 76,.s 76,.s 76,.s 76],[.s 83,.s 83,.s 83,.s 83],[.s 88,.s 88,.s 88,.s 88],[.s 93,.s 93,.s 93,.s 93],[.s 96,.s 96,.s 96,.s 96],[.s 98,.s 98,.s 98,.s 98]],[.s 76 4,.s 76 4,.s 76 4,.s 76 4]⟩,
⟨17,3,7,34,[[.s 75,.s 75,.s 75,.s 75],[.s 77,.s 77,.s 77,.s 77],[.s 79,.s 79,.s 79,.s 79],[.s 85,.s 85,.s 85,.s 85],[.s 89,.s 89,.s 89,.s 89],[.s 97,.s 97,.s 97,.s 97]],[.s 75 5,.s 75 5,.s 75 5,.s 75 5]⟩,
⟨17,3,8,35,[[.s 76,.s 76,.s 76,.s 76],[.s 78,.s 78,.s 78,.s 78],[.s 79,.s 79,.s 79,.s 79],[.s 86,.s 86,.s 86,.s 86],[.s 89,.s 89,.s 89,.s 89],[.s 98,.s 98,.s 98,.s 98]],[.s 78 5,.s 78 5,.s 78 5,.s 78 5]⟩,
⟨17,3,9,35,[[.s 79,.s 79,.s 79,.s 79],[.s 87,.s 87,.s 87,.s 87],[.s 88,.s 88,.s 88,.s 88],[.s 97,.s 97,.s 97,.s 97],[.s 98,.s 98,.s 98,.s 98],[.s 99,.s 99,.s 99,.s 99]],[.s 79 5,.s 79 5,.s 79 5,.s 79 5]⟩,
⟨18,3,0,33,[[.s 24,.s 24,.s 24,.s 24],[.s 80,.s 80,.s 80,.s 80],[.s 34,.s 34,.s 34,.s 34],[.s 92,.s 92,.s 92,.s 92],[.s 50,.s 50,.s 50,.s 50]],[.s 24 5,.s 24 5,.s 24 5,.s 24 5]⟩,
⟨18,3,1,38,[[.s 81,.s 81,.s 81,.s 81],[.s 84,.s 84,.s 84,.s 84],[.s 93,.s 93,.s 93,.s 93],[.s 94,.s 94,.s 94,.s 94],[.s 51,.s 51,.s 51,.s 51]],[.s 81 4,.s 81 4,.s 81 4,.s 81 4]⟩,
⟨18,3,2,34,[[.s 82,.s 82,.s 82,.s 82],[.s 85,.s 85,.s 85,.s 85],[.s 90,.s 90,.s 90,.s 90],[.s 95,.s 95,.s 95,.s 95],[.s 52,.s 52,.s 52,.s 52]],[.s 82 4,.s 82 4,.s 82 4,.s 82 4]⟩,
⟨18,3,3,37,[[.s 83,.s 83,.s 83,.s 83],[.s 86,.s 86,.s 86,.s 86],[.s 91,.s 91,.s 91,.s 91],[.s 96,.s 96,.s 96,.s 96],[.s 53,.s 53,.s 53,.s 53]],[.s 83 4,.s 83 4,.s 83 4,.s 83 4]⟩,
⟨18,3,4,39,[[.s 84,.s 84,.s 84,.s 84],[.s 91,.s 91,.s 91,.s 91],[.s 0,.s 0,.s 0,.s 0],[.s 51,.s 51,.s 51,.s 51],[.s 54,.s 54,.s 54,.s 54],[.s 10,.s 10,.s 10,.s 10]],[.s 84 4,.s 84 4,.s 84 4,.s 84 4]⟩,
⟨18,3,5,35,[[.s 85,.s 85,.s 85,.s 85],[.s 92,.s 92,.s 92,.s 92],[.s 97,.s 97,.s 97,.s 97],[.s 52,.s 52,.s 52,.s 52],[.s 55,.s 55,.s 55,.s 55],[.s 57,.s 57,.s 57,.s 57]],[.s 85 4,.s 85 4,.s 85 4,.s 85 4]⟩,
⟨18,3,6,37,[[.s 86,.s 86,.s 86,.s 86],[.s 93,.s 93,.s 93,.s 93],[.s 98,.s 98,.s 98,.s 98],[.s 53,.s 53,.s 53,.s 53],[.s 56,.s 56,.s 56,.s 56],[.s 58,.s 58,.s 58,.s 58]],[.s 86 4,.s 86 4,.s 86 4,.s 86 4]⟩,
⟨18,3,7,35,[[.s 85,.s 85,.s 85,.s 85],[.s 87,.s 87,.s 87,.s 87],[.s 89,.s 89,.s 89,.s 89],[.s 95,.s 95,.s 95,.s 95],[.s 99,.s 99,.s 99,.s 99],[.s 57,.s 57,.s 57,.s 57]],[.s 85 5,.s 85 5,.s 85 5,.s 85 5]⟩,
⟨18,3,8,36,[[.s 86,.s 86,.s 86,.s 86],[.s 88,.s 88,.s 88,.s 88],[.s 89,.s 89,.s 89,.s 89],[.s 96,.s 96,.s 96,.s 96],[.s 99,.s 99,.s 99,.s 99],[.s 58,.s 58,.s 58,.s 58]],[.s 88 5,.s 88 5,.s 88 5,.s 88 5]⟩,
⟨18,3,9,36,[[.s 89,.s 89,.s 89,.s 89],[.s 97,.s 97,.s 97,.s 97],[.s 98,.s 98,.s 98,.s 98],[.s 57,.s 57,.s 57,.s 57],[.s 58,.s 58,.s 58,.s 58],[.s 59,.s 59,.s 59,.s 59]],[.s 89 5,.s 89 5,.s 89 5,.s 89 5]⟩]⟩,
⟨0,0,0,0,0,[(1,4,1),(-2,8,1),(-1,-4,-1),(2,-8,-14)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-3,1,0,7,[[.g 10 14],[.g 8 0],[.g 10 24],[.s 2],[.g 25 0]],[.f ⟨10,24,0,0,0,0,0,0,2⟩]⟩,
⟨-3,1,1,14,[[.g 8 1],[.g 8 4],[.s 3],[.s 4],[.g 25 1]],[.s 3 2]⟩,
⟨-3,1,2,8,[[.g 8 2],[.g 8 5],[.s 0],[.s 5],[.g 25 2]],[.s 0 3]⟩,
⟨-3,1,3,13,[[.g 8 3],[.g 8 6],[.s 1],[.s 6],[.g 25 3]],[.f ⟨8,6,0,0,0,0,0,0,3⟩]⟩,
⟨-3,1,4,15,[[.g 8 4],[.s 1],[.g 27 30],[.g 25 1],[.g 25 4],[.g 27 50]],[.s 1 3]⟩,
⟨-3,1,5,8,[[.g 8 5],[.s 2],[.s 7],[.g 25 2],[.g 25 5],[.g 25 7]],[.f ⟨25,2,0,0,0,0,0,0,1⟩]⟩,
⟨-3,1,6,12,[[.g 8 6],[.s 3],[.s 8],[.g 25 3],[.g 25 6],[.g 25 8]],[.s 8 3]⟩,
⟨-3,1,7,9,[[.g 8 5],[.g 8 7],[.g 8 9],[.s 5],[.s 9],[.g 25 7]],[.s 5 2]⟩,
⟨-3,1,8,11,[[.g 8 6],[.g 8 8],[.g 8 9],[.s 6],[.s 9],[.g 25 8]],[.f ⟨8,9,0,0,0,0,0,0,4⟩]⟩,
⟨-3,1,9,10,[[.g 8 9],[.s 7],[.s 8],[.g 25 7],[.g 25 8],[.g 25 9]],[.s 7 4]⟩]⟩,
⟨1,8,2,0,0,[(1,4,2),(-2,8,1),(2,-8,-14)],1,4,2,16,0,0,0,0,20,0,0,0,
[⟨-2,1,0,6,[[.g 10 24,.s 104],[.g 24 0,.s 110],[.g 10 34,.s 124],[.s 2,.s 2],[.s 10,.s 10]],[.f ⟨10,34,0,0,0,0,0,0,2⟩,.s 104 5]⟩,
⟨-2,1,1,14,[[.g 24 1,.s 111],[.g 24 4,.s 114],[.s 3,.s 3],[.s 4,.s 4],[.s 11,.s 11]],[.s 3 2,.s 3 2]⟩,
⟨-2,1,2,7,[[.g 24 2,.s 112],[.g 24 5,.s 115],[.s 0,.s 0],[.s 5,.s 5],[.s 12,.s 12]],[.s 0 3,.s 0 3]⟩,
⟨-2,1,3,13,[[.g 24 3,.s 113],[.g 24 6,.s 116],[.s 1,.s 1],[.s 6,.s 6],[.s 13,.s 13]],[.f ⟨24,6,0,0,0,0,0,0,3⟩,.s 116 3]⟩,
⟨-2,1,4,15,[[.g 24 4,.s 114],[.s 1,.s 1],[.g 27 50,.f ⟨27,50,1,0,1,0,0,0,0⟩],[.s 11,.s 11],[.s 14,.s 14],[.g 27 70,.f ⟨27,70,1,0,1,0,0,0,0⟩]],[.s 1 3,.s 1 3]⟩,
⟨-2,1,5,8,[[.g 24 5,.s 115],[.s 2,.s 2],[.s 7,.s 7],[.s 12,.s 12],[.s 15,.s 15],[.s 17,.s 17]],[.s 2 3,.s 2 3]⟩,
⟨-2,1,6,12,[[.g 24 6,.s 116],[.s 3,.s 3],[.s 8,.s 8],[.s 13,.s 13],[.s 16,.s 16],[.s 18,.s 18]],[.s 8 3,.s 8 3]⟩,
⟨-2,1,7,9,[[.g 24 5,.s 115],[.g 24 7,.s 117],[.g 24 9,.s 119],[.s 5,.s 5],[.s 9,.s 9],[.s 17,.s 17]],[.f ⟨24,5,0,0,0,0,0,0,5⟩,.s 115 5]⟩,
⟨-2,1,8,11,[[.g 24 6,.s 116],[.g 24 8,.s 118],[.g 24 9,.s 119],[.s 6,.s 6],[.s 9,.s 9],[.s 18,.s 18]],[.f ⟨24,9,0,0,0,0,0,0,4⟩,.s 119 4]⟩,
⟨-2,1,9,10,[[.g 24 9,.s 119],[.s 7,.s 7],[.s 8,.s 8],[.s 17,.s 17],[.s 18,.s 18],[.s 19,.s 19]],[.s 7 4,.s 7 4]⟩,
⟨-1,1,0,6,[[.g 10 34,.s 124],[.s 0,.s 0],[.g 10 44,.s 134],[.s 12,.s 12],[.s 20,.s 20]],[.f ⟨10,34,0,0,0,0,0,0,5⟩,.s 124 5]⟩,
⟨-1,1,1,14,[[.s 1,.s 1],[.s 4,.s 4],[.s 13,.s 13],[.s 14,.s 14],[.s 21,.s 21]],[.s 13 2,.s 13 2]⟩,
⟨-1,1,2,7,[[.s 2,.s 2],[.s 5,.s 5],[.s 10,.s 10],[.s 15,.s 15],[.s 22,.s 22]],[.s 10 3,.s 10 3]⟩,
⟨-1,1,3,13,[[.s 3,.s 3],[.s 6,.s 6],[.s 11,.s 11],[.s 16,.s 16],[.s 23,.s 23]],[.s 6 3,.s 6 3]⟩,
⟨-1,1,4,15,[[.s 4,.s 4],[.s 11,.s 11],[.g 27 70,.f ⟨27,70,1,0,1,0,0,0,0⟩],[.s 21,.s 21],[.s 24,.s 24],[.g 27 90,.f ⟨27,90,1,0,1,0,0,0,0⟩]],[.s 11 3,.s 11 3]⟩,
⟨-1,1,5,8,[[.s 5,.s 5],[.s 12,.s 12],[.s 17,.s 17],[.s 22,.s 22],[.s 25,.s 25],[.s 27,.s 27]],[.s 12 3,.s 12 3]⟩,
⟨-1,1,6,12,[[.s 6,.s 6],[.s 13,.s 13],[.s 18,.s 18],[.s 23,.s 23],[.s 26,.s 26],[.s 28,.s 28]],[.s 18 3,.s 18 3]⟩,
⟨-1,1,7,9,[[.s 5,.s 5],[.s 7,.s 7],[.s 9,.s 9],[.s 15,.s 15],[.s 19,.s 19],[.s 27,.s 27]],[.s 5 5,.s 5 5]⟩,
⟨-1,1,8,11,[[.s 6,.s 6],[.s 8,.s 8],[.s 9,.s 9],[.s 16,.s 16],[.s 19,.s 19],[.s 28,.s 28]],[.s 9 4,.s 9 4]⟩,
⟨-1,1,9,10,[[.s 9,.s 9],[.s 17,.s 17],[.s 18,.s 18],[.s 27,.s 27],[.s 28,.s 28],[.s 29,.s 29]],[.s 17 4,.s 17 4]⟩,
⟨0,1,0,6,[[.g 10 44,.s 134],[.s 10,.s 10],[.g 0 4,.f ⟨7,4,1,0,0,0,0,0,0⟩],[.s 22,.s 22],[.s 30,.s 30]],[.f ⟨10,44,0,0,0,0,0,0,5⟩,.s 134 5]⟩,
⟨0,1,1,14,[[.s 11,.s 11],[.s 14,.s 14],[.s 23,.s 23],[.s 24,.s 24],[.s 31,.s 31]],[.s 23 2,.s 23 2]⟩,
⟨0,1,2,7,[[.s 12,.s 12],[.s 15,.s 15],[.s 20,.s 20],[.s 25,.s 25],[.s 32,.s 32]],[.s 20 3,.s 20 3]⟩,
⟨0,1,3,13,[[.s 13,.s 13],[.s 16,.s 16],[.s 21,.s 21],[.s 26,.s 26],[.s 33,.s 33]],[.s 16 3,.s 16 3]⟩,
⟨0,1,4,15,[[.s 14,.s 14],[.s 21,.s 21],[.g 27 90,.f ⟨27,90,1,0,1,0,0,0,0⟩],[.s 31,.s 31],[.s 34,.s 34],[.s 40,.s 40]],[.s 21 3,.s 21 3]⟩,
⟨0,1,5,8,[[.s 15,.s 15],[.s 22,.s 22],[.s 27,.s 27],[.s 32,.s 32],[.s 35,.s 35],[.s 37,.s 37]],[.s 22 3,.s 22 3]⟩,
⟨0,1,6,12,[[.s 16,.s 16],[.s 23,.s 23],[.s 28,.s 28],[.s 33,.s 33],[.s 36,.s 36],[.s 38,.s 38]],[.s 28 3,.s 28 3]⟩,
⟨0,1,7,9,[[.s 15,.s 15],[.s 17,.s 17],[.s 19,.s 19],[.s 25,.s 25],[.s 29,.s 29],[.s 37,.s 37]],[.s 15 5,.s 15 5]⟩,
⟨0,1,8,11,[[.s 16,.s 16],[.s 18,.s 18],[.s 19,.s 19],[.s 26,.s 26],[.s 29,.s 29],[.s 38,.s 38]],[.s 19 4,.s 19 4]⟩,
⟨0,1,9,10,[[.s 19,.s 19],[.s 27,.s 27],[.s 28,.s 28],[.s 37,.s 37],[.s 38,.s 38],[.s 39,.s 39]],[.s 27 4,.s 27 4]⟩,
⟨1,1,0,6,[[.g 0 4,.f ⟨7,4,1,0,0,0,0,0,0⟩],[.s 20,.s 20],[.g 4 4,.f ⟨22,4,1,0,0,0,0,0,0⟩],[.s 32,.s 32],[.s 50,.s 50]],[.f ⟨0,4,0,0,0,0,0,0,5⟩,.f ⟨7,4,1,0,0,0,0,0,5⟩]⟩,
⟨1,1,1,14,[[.s 21,.s 21],[.s 24,.s 24],[.s 33,.s 33],[.s 34,.s 34],[.s 51,.s 51]],[.s 33 2,.s 33 2]⟩,
⟨1,1,2,7,[[.s 22,.s 22],[.s 25,.s 25],[.s 30,.s 30],[.s 35,.s 35],[.s 52,.s 52]],[.s 30 3,.s 30 3]⟩,
⟨1,1,3,13,[[.s 23,.s 23],[.s 26,.s 26],[.s 31,.s 31],[.s 36,.s 36],[.s 53,.s 53]],[.s 26 3,.s 26 3]⟩,
⟨1,1,4,15,[[.s 24,.s 24],[.s 31,.s 31],[.s 40,.s 40],[.s 51,.s 51],[.s 54,.s 54],[.s 60,.s 60]],[.s 31 3,.s 31 3]⟩,
⟨1,1,5,8,[[.s 25,.s 25],[.s 32,.s 32],[.s 37,.s 37],[.s 52,.s 52],[.s 55,.s 55],[.s 57,.s 57]],[.s 32 3,.s 32 3]⟩,
⟨1,1,6,12,[[.s 26,.s 26],[.s 33,.s 33],[.s 38,.s 38],[.s 53,.s 53],[.s 56,.s 56],[.s 58,.s 58]],[.s 38 3,.s 38 3]⟩,
⟨1,1,7,9,[[.s 25,.s 25],[.s 27,.s 27],[.s 29,.s 29],[.s 35,.s 35],[.s 39,.s 39],[.s 57,.s 57]],[.s 25 5,.s 25 5]⟩,
⟨1,1,8,11,[[.s 26,.s 26],[.s 28,.s 28],[.s 29,.s 29],[.s 36,.s 36],[.s 39,.s 39],[.s 58,.s 58]],[.s 29 4,.s 29 4]⟩,
⟨1,1,9,10,[[.s 29,.s 29],[.s 37,.s 37],[.s 38,.s 38],[.s 57,.s 57],[.s 58,.s 58],[.s 59,.s 59]],[.s 37 4,.s 37 4]⟩,
⟨1,2,0,16,[[.s 24,.s 24],[.g 27 90,.f ⟨27,90,1,0,1,0,0,0,0⟩],[.s 34,.s 34],[.s 42,.s 42],[.s 60,.s 60]],[.s 24 5,.s 24 5]⟩,
⟨1,2,1,24,[[.g 27 91,.f ⟨27,91,1,0,1,0,0,0,0⟩],[.g 27 94,.f ⟨27,94,1,0,1,0,0,0,0⟩],[.s 43,.s 43],[.s 44,.s 44],[.s 61,.s 61]],[.s 43 2,.s 43 2]⟩,
⟨1,2,2,17,[[.g 27 92,.f ⟨27,92,1,0,1,0,0,0,0⟩],[.g 27 95,.f ⟨27,95,1,0,1,0,0,0,0⟩],[.s 40,.s 40],[.s 45,.s 45],[.s 62,.s 62]],[.s 40 3,.s 40 3]⟩,
⟨1,2,3,23,[[.g 27 93,.f ⟨27,93,1,0,1,0,0,0,0⟩],[.g 27 96,.f ⟨27,96,1,0,1,0,0,0,0⟩],[.s 41,.s 41],[.s 46,.s 46],[.s 63,.s 63]],[.f ⟨27,96,0,0,0,0,0,0,3⟩,.f ⟨27,96,1,0,1,0,0,0,3⟩]⟩,
⟨1,2,4,25,[[.g 27 94,.f ⟨27,94,1,0,1,0,0,0,0⟩],[.s 41,.s 41],[.g 27 110,.f ⟨27,110,1,0,1,0,0,0,0⟩],[.s 61,.s 61],[.s 64,.s 64],[.g 27 130,.f ⟨27,130,1,0,1,0,0,0,0⟩]],[.s 41 3,.s 41 3]⟩,
⟨1,2,5,18,[[.g 27 95,.f ⟨27,95,1,0,1,0,0,0,0⟩],[.s 42,.s 42],[.s 47,.s 47],[.s 62,.s 62],[.s 65,.s 65],[.s 67,.s 67]],[.s 42 3,.s 42 3]⟩,
⟨1,2,6,22,[[.g 27 96,.f ⟨27,96,1,0,1,0,0,0,0⟩],[.s 43,.s 43],[.s 48,.s 48],[.s 63,.s 63],[.s 66,.s 66],[.s 68,.s 68]],[.s 48 3,.s 48 3]⟩,
⟨1,2,7,19,[[.g 27 95,.f ⟨27,95,1,0,1,0,0,0,0⟩],[.g 27 97,.f ⟨27,97,1,0,1,0,0,0,0⟩],[.g 27 99,.f ⟨27,99,1,0,1,0,0,0,0⟩],[.s 45,.s 45],[.s 49,.s 49],[.s 67,.s 67]],[.f ⟨27,95,0,0,0,0,0,0,5⟩,.f ⟨27,95,1,0,1,0,0,0,5⟩]⟩,
⟨1,2,8,21,[[.g 27 96,.f ⟨27,96,1,0,1,0,0,0,0⟩],[.g 27 98,.f ⟨27,98,1,0,1,0,0,0,0⟩],[.g 27 99,.f ⟨27,99,1,0,1,0,0,0,0⟩],[.s 46,.s 46],[.s 49,.s 49],[.s 68,.s 68]],[.f ⟨27,99,0,0,0,0,0,0,4⟩,.f ⟨27,99,1,0,1,0,0,0,4⟩]⟩,
⟨1,2,9,20,[[.g 27 99,.f ⟨27,99,1,0,1,0,0,0,0⟩],[.s 47,.s 47],[.s 48,.s 48],[.s 67,.s 67],[.s 68,.s 68],[.s 69,.s 69]],[.s 47 4,.s 47 4]⟩,
⟨2,1,0,6,[[.g 4 4,.f ⟨22,4,1,0,0,0,0,0,0⟩],[.s 30,.s 30],[.g 4 14,.f ⟨23,4,0,0,0,1,0,0,0⟩],[.s 52,.s 52],[.s 70,.s 70]],[.f ⟨4,4,0,0,0,0,0,0,5⟩,.f ⟨22,4,1,0,0,0,0,0,5⟩]⟩,
⟨2,1,1,14,[[.s 31,.s 31],[.s 34,.s 34],[.s 53,.s 53],[.s 54,.s 54],[.s 71,.s 71]],[.s 53 2,.s 53 2]⟩,
⟨2,1,2,7,[[.s 32,.s 32],[.s 35,.s 35],[.s 50,.s 50],[.s 55,.s 55],[.s 72,.s 72]],[.s 50 3,.s 50 3]⟩,
⟨2,1,3,13,[[.s 33,.s 33],[.s 36,.s 36],[.s 51,.s 51],[.s 56,.s 56],[.s 73,.s 73]],[.s 36 3,.s 36 3]⟩,
⟨2,1,4,15,[[.s 34,.s 34],[.s 51,.s 51],[.s 60,.s 60],[.s 71,.s 71],[.s 74,.s 74],[.s 80,.s 80]],[.s 51 3,.s 51 3]⟩,
⟨2,1,5,8,[[.s 35,.s 35],[.s 52,.s 52],[.s 57,.s 57],[.s 72,.s 72],[.s 75,.s 75],[.s 77,.s 77]],[.s 52 3,.s 52 3]⟩,
⟨2,1,6,12,[[.s 36,.s 36],[.s 53,.s 53],[.s 58,.s 58],[.s 73,.s 73],[.s 76,.s 76],[.s 78,.s 78]],[.s 58 3,.s 58 3]⟩,
⟨2,1,7,9,[[.s 35,.s 35],[.s 37,.s 37],[.s 39,.s 39],[.s 55,.s 55],[.s 59,.s 59],[.s 77,.s 77]],[.s 35 5,.s 35 5]⟩,
⟨2,1,8,11,[[.s 36,.s 36],[.s 38,.s 38],[.s 39,.s 39],[.s 56,.s 56],[.s 59,.s 59],[.s 78,.s 78]],[.s 39 4,.s 39 4]⟩,
⟨2,1,9,10,[[.s 39,.s 39],[.s 57,.s 57],[.s 58,.s 58],[.s 77,.s 77],[.s 78,.s 78],[.s 79,.s 79]],[.s 57 4,.s 57 4]⟩,
⟨2,2,0,16,[[.s 34,.s 34],[.s 40,.s 40],[.s 54,.s 54],[.s 62,.s 62],[.s 80,.s 80]],[.s 34 5,.s 34 5]⟩,
⟨2,2,1,24,[[.s 41,.s 41],[.s 44,.s 44],[.s 63,.s 63],[.s 64,.s 64],[.s 81,.s 81]],[.s 63 2,.s 63 2]⟩,
⟨2,2,2,17,[[.s 42,.s 42],[.s 45,.s 45],[.s 60,.s 60],[.s 65,.s 65],[.s 82,.s 82]],[.s 60 3,.s 60 3]⟩,
⟨2,2,3,23,[[.s 43,.s 43],[.s 46,.s 46],[.s 61,.s 61],[.s 66,.s 66],[.s 83,.s 83]],[.s 46 3,.s 46 3]⟩,
⟨2,2,4,25,[[.s 44,.s 44],[.s 61,.s 61],[.g 27 130,.f ⟨27,130,1,0,1,0,0,0,0⟩],[.s 81,.s 81],[.s 84,.s 84],[.g 27 140,.f ⟨27,140,1,0,1,0,0,0,0⟩]],[.s 61 3,.s 61 3]⟩,
⟨2,2,5,18,[[.s 45,.s 45],[.s 62,.s 62],[.s 67,.s 67],[.s 82,.s 82],[.s 85,.s 85],[.s 87,.s 87]],[.s 62 3,.s 62 3]⟩,
⟨2,2,6,22,[[.s 46,.s 46],[.s 63,.s 63],[.s 68,.s 68],[.s 83,.s 83],[.s 86,.s 86],[.s 88,.s 88]],[.s 68 3,.s 68 3]⟩,
⟨2,2,7,19,[[.s 45,.s 45],[.s 47,.s 47],[.s 49,.s 49],[.s 65,.s 65],[.s 69,.s 69],[.s 87,.s 87]],[.s 45 5,.s 45 5]⟩,
⟨2,2,8,21,[[.s 46,.s 46],[.s 48,.s 48],[.s 49,.s 49],[.s 66,.s 66],[.s 69,.s 69],[.s 88,.s 88]],[.s 49 4,.s 49 4]⟩,
⟨2,2,9,20,[[.s 49,.s 49],[.s 67,.s 67],[.s 68,.s 68],[.s 87,.s 87],[.s 88,.s 88],[.s 89,.s 89]],[.s 67 4,.s 67 4]⟩,
⟨3,1,0,6,[[.g 4 14,.f ⟨23,4,0,0,0,1,0,0,0⟩],[.s 50,.s 50],[.g 4 24,.f ⟨23,14,0,0,0,1,0,0,0⟩],[.s 72,.s 72],[.g 6 0,.f ⟨7,10,1,0,0,0,0,0,0⟩]],[.f ⟨4,14,0,0,0,0,0,0,5⟩,.f ⟨23,4,0,0,0,1,0,0,5⟩]⟩,
⟨3,1,1,14,[[.s 51,.s 51],[.s 54,.s 54],[.s 73,.s 73],[.s 74,.s 74],[.g 6 1,.f ⟨7,11,1,0,0,0,0,0,0⟩]],[.s 73 2,.s 73 2]⟩,
⟨3,1,2,7,[[.s 52,.s 52],[.s 55,.s 55],[.s 70,.s 70],[.s 75,.s 75],[.g 6 2,.f ⟨7,12,1,0,0,0,0,0,0⟩]],[.s 70 3,.s 70 3]⟩,
⟨3,1,3,13,[[.s 53,.s 53],[.s 56,.s 56],[.s 71,.s 71],[.s 76,.s 76],[.g 6 3,.f ⟨7,13,1,0,0,0,0,0,0⟩]],[.s 56 3,.s 56 3]⟩,
⟨3,1,4,15,[[.s 54,.s 54],[.s 71,.s 71],[.s 80,.s 80],[.g 6 1,.f ⟨7,11,1,0,0,0,0,0,0⟩],[.g 6 4,.f ⟨7,14,1,0,0,0,0,0,0⟩],[.s 90,.s 90]],[.s 71 3,.s 71 3]⟩,
⟨3,1,5,8,[[.s 55,.s 55],[.s 72,.s 72],[.s 77,.s 77],[.g 6 2,.f ⟨7,12,1,0,0,0,0,0,0⟩],[.g 6 5,.f ⟨7,15,1,0,0,0,0,0,0⟩],[.g 6 7,.f ⟨7,17,1,0,0,0,0,0,0⟩]],[.s 72 3,.s 72 3]⟩,
⟨3,1,6,12,[[.s 56,.s 56],[.s 73,.s 73],[.s 78,.s 78],[.g 6 3,.f ⟨7,13,1,0,0,0,0,0,0⟩],[.g 6 6,.f ⟨7,16,1,0,0,0,0,0,0⟩],[.g 6 8,.f ⟨7,18,1,0,0,0,0,0,0⟩]],[.s 78 3,.s 78 3]⟩,
⟨3,1,7,9,[[.s 55,.s 55],[.s 57,.s 57],[.s 59,.s 59],[.s 75,.s 75],[.s 79,.s 79],[.g 6 7,.f ⟨7,17,1,0,0,0,0,0,0⟩]],[.s 55 5,.s 55 5]⟩,
⟨3,1,8,11,[[.s 56,.s 56],[.s 58,.s 58],[.s 59,.s 59],[.s 76,.s 76],[.s 79,.s 79],[.g 6 8,.f ⟨7,18,1,0,0,0,0,0,0⟩]],[.s 59 4,.s 59 4]⟩,
⟨3,1,9,10,[[.s 59,.s 59],[.s 77,.s 77],[.s 78,.s 78],[.g 6 7,.f ⟨7,17,1,0,0,0,0,0,0⟩],[.g 6 8,.f ⟨7,18,1,0,0,0,0,0,0⟩],[.g 6 9,.f ⟨7,19,1,0,0,0,0,0,0⟩]],[.s 77 4,.s 77 4]⟩,
⟨3,2,0,16,[[.s 54,.s 54],[.s 60,.s 60],[.s 74,.s 74],[.s 82,.s 82],[.s 90,.s 90]],[.s 54 5,.s 54 5]⟩,
⟨3,2,1,24,[[.s 61,.s 61],[.s 64,.s 64],[.s 83,.s 83],[.s 84,.s 84],[.s 91,.s 91]],[.s 83 2,.s 83 2]⟩,
⟨3,2,2,17,[[.s 62,.s 62],[.s 65,.s 65],[.s 80,.s 80],[.s 85,.s 85],[.s 92,.s 92]],[.s 80 3,.s 80 3]⟩,
⟨3,2,3,23,[[.s 63,.s 63],[.s 66,.s 66],[.s 81,.s 81],[.s 86,.s 86],[.s 93,.s 93]],[.s 66 3,.s 66 3]⟩,
⟨3,2,4,25,[[.s 64,.s 64],[.s 81,.s 81],[.g 27 140,.f ⟨27,140,1,0,1,0,0,0,0⟩],[.s 91,.s 91],[.s 94,.s 94],[.g 27 150,.f ⟨27,150,1,0,1,0,0,0,0⟩]],[.s 81 3,.s 81 3]⟩,
⟨3,2,5,18,[[.s 65,.s 65],[.s 82,.s 82],[.s 87,.s 87],[.s 92,.s 92],[.s 95,.s 95],[.s 97,.s 97]],[.s 82 3,.s 82 3]⟩,
⟨3,2,6,22,[[.s 66,.s 66],[.s 83,.s 83],[.s 88,.s 88],[.s 93,.s 93],[.s 96,.s 96],[.s 98,.s 98]],[.s 88 3,.s 88 3]⟩,
⟨3,2,7,19,[[.s 65,.s 65],[.s 67,.s 67],[.s 69,.s 69],[.s 85,.s 85],[.s 89,.s 89],[.s 97,.s 97]],[.s 65 5,.s 65 5]⟩,
⟨3,2,8,21,[[.s 66,.s 66],[.s 68,.s 68],[.s 69,.s 69],[.s 86,.s 86],[.s 89,.s 89],[.s 98,.s 98]],[.s 69 4,.s 69 4]⟩,
⟨3,2,9,20,[[.s 69,.s 69],[.s 87,.s 87],[.s 88,.s 88],[.s 97,.s 97],[.s 98,.s 98],[.s 99,.s 99]],[.s 87 4,.s 87 4]⟩,
⟨4,2,0,16,[[.s 74,.s 74],[.s 80,.s 80],[.g 6 4,.f ⟨7,14,1,0,0,0,0,0,0⟩],[.s 92,.s 92],[.s 100,.s 100]],[.s 74 5,.s 74 5]⟩,
⟨4,2,1,24,[[.s 81,.s 81],[.s 84,.s 84],[.s 93,.s 93],[.s 94,.s 94],[.s 101,.s 101]],[.s 93 2,.s 93 2]⟩,
⟨4,2,2,17,[[.s 82,.s 82],[.s 85,.s 85],[.s 90,.s 90],[.s 95,.s 95],[.s 102,.s 102]],[.s 90 3,.s 90 3]⟩,
⟨4,2,3,23,[[.s 83,.s 83],[.s 86,.s 86],[.s 91,.s 91],[.s 96,.s 96],[.s 103,.s 103]],[.s 86 3,.s 86 3]⟩,
⟨4,2,4,25,[[.s 84,.s 84],[.s 91,.s 91],[.g 27 150,.f ⟨27,150,1,0,1,0,0,0,0⟩],[.s 101,.s 101],[.s 104,.s 104],[.s 110,.s 110]],[.s 91 3,.s 91 3]⟩,
⟨4,2,5,18,[[.s 85,.s 85],[.s 92,.s 92],[.s 97,.s 97],[.s 102,.s 102],[.s 105,.s 105],[.s 107,.s 107]],[.s 92 3,.s 92 3]⟩,
⟨4,2,6,22,[[.s 86,.s 86],[.s 93,.s 93],[.s 98,.s 98],[.s 103,.s 103],[.s 106,.s 106],[.s 108,.s 108]],[.s 98 3,.s 98 3]⟩,
⟨4,2,7,19,[[.s 85,.s 85],[.s 87,.s 87],[.s 89,.s 89],[.s 95,.s 95],[.s 99,.s 99],[.s 107,.s 107]],[.s 85 5,.s 85 5]⟩,
⟨4,2,8,21,[[.s 86,.s 86],[.s 88,.s 88],[.s 89,.s 89],[.s 96,.s 96],[.s 99,.s 99],[.s 108,.s 108]],[.s 89 4,.s 89 4]⟩,
⟨4,2,9,20,[[.s 89,.s 89],[.s 97,.s 97],[.s 98,.s 98],[.s 107,.s 107],[.s 108,.s 108],[.s 109,.s 109]],[.s 97 4,.s 97 4]⟩,
⟨5,2,0,16,[[.g 6 4,.f ⟨7,14,1,0,0,0,0,0,0⟩],[.s 90,.s 90],[.g 20 4,.f ⟨22,14,1,0,0,0,0,0,0⟩],[.s 102,.s 102],[.s 120,.s 120]],[.f ⟨6,4,0,0,0,0,0,0,5⟩,.f ⟨7,14,1,0,0,0,0,0,5⟩]⟩,
⟨5,2,1,24,[[.s 91,.s 91],[.s 94,.s 94],[.s 103,.s 103],[.s 104,.s 104],[.s 121,.s 121]],[.s 103 2,.s 103 2]⟩,
⟨5,2,2,17,[[.s 92,.s 92],[.s 95,.s 95],[.s 100,.s 100],[.s 105,.s 105],[.s 122,.s 122]],[.s 100 3,.s 100 3]⟩,
⟨5,2,3,23,[[.s 93,.s 93],[.s 96,.s 96],[.s 101,.s 101],[.s 106,.s 106],[.s 123,.s 123]],[.s 96 3,.s 96 3]⟩,
⟨5,2,4,25,[[.s 94,.s 94],[.s 101,.s 101],[.s 110,.s 110],[.s 121,.s 121],[.s 124,.s 124],[.s 0,.s 0]],[.s 101 3,.s 101 3]⟩,
⟨5,2,5,18,[[.s 95,.s 95],[.s 102,.s 102],[.s 107,.s 107],[.s 122,.s 122],[.s 125,.s 125],[.s 127,.s 127]],[.s 102 3,.s 102 3]⟩,
⟨5,2,6,22,[[.s 96,.s 96],[.s 103,.s 103],[.s 108,.s 108],[.s 123,.s 123],[.s 126,.s 126],[.s 128,.s 128]],[.s 108 3,.s 108 3]⟩,
⟨5,2,7,19,[[.s 95,.s 95],[.s 97,.s 97],[.s 99,.s 99],[.s 105,.s 105],[.s 109,.s 109],[.s 127,.s 127]],[.s 95 5,.s 95 5]⟩,
⟨5,2,8,21,[[.s 96,.s 96],[.s 98,.s 98],[.s 99,.s 99],[.s 106,.s 106],[.s 109,.s 109],[.s 128,.s 128]],[.s 99 4,.s 99 4]⟩,
⟨5,2,9,20,[[.s 99,.s 99],[.s 107,.s 107],[.s 108,.s 108],[.s 127,.s 127],[.s 128,.s 128],[.s 129,.s 129]],[.s 107 4,.s 107 4]⟩,
⟨5,3,0,26,[[.s 94,.s 94],[.g 27 150,.f ⟨27,150,1,0,1,0,0,0,0⟩],[.s 104,.s 104],[.s 112,.s 112],[.s 0,.s 0]],[.s 94 5,.s 94 5]⟩,
⟨5,3,1,34,[[.g 27 151,.f ⟨27,151,1,0,1,0,0,0,0⟩],[.g 27 154,.f ⟨27,154,1,0,1,0,0,0,0⟩],[.s 113,.s 113],[.s 114,.s 114],[.s 1,.s 1]],[.s 113 2,.s 113 2]⟩,
⟨5,3,2,27,[[.g 27 152,.f ⟨27,152,1,0,1,0,0,0,0⟩],[.g 27 155,.f ⟨27,155,1,0,1,0,0,0,0⟩],[.s 110,.s 110],[.s 115,.s 115],[.s 2,.s 2]],[.s 110 3,.s 110 3]⟩,
⟨5,3,3,33,[[.g 27 153,.f ⟨27,153,1,0,1,0,0,0,0⟩],[.g 27 156,.f ⟨27,156,1,0,1,0,0,0,0⟩],[.s 111,.s 111],[.s 116,.s 116],[.s 3,.s 3]],[.f ⟨27,156,0,0,0,0,0,0,3⟩,.f ⟨27,156,1,0,1,0,0,0,3⟩]⟩,
⟨5,3,4,35,[[.g 27 154,.f ⟨27,154,1,0,1,0,0,0,0⟩],[.s 111,.s 111],[.f ⟨27,30,0,0,1,0,0,0,0⟩,.f ⟨27,30,1,0,2,0,0,0,0⟩],[.s 1,.s 1],[.s 4,.s 4],[.f ⟨27,50,0,0,1,0,0,0,0⟩,.f ⟨27,50,1,0,2,0,0,0,0⟩]],[.s 111 3,.s 111 3]⟩,
⟨5,3,5,28,[[.g 27 155,.f ⟨27,155,1,0,1,0,0,0,0⟩],[.s 112,.s 112],[.s 117,.s 117],[.s 2,.s 2],[.s 5,.s 5],[.s 7,.s 7]],[.s 112 3,.s 112 3]⟩,
⟨5,3,6,32,[[.g 27 156,.f ⟨27,156,1,0,1,0,0,0,0⟩],[.s 113,.s 113],[.s 118,.s 118],[.s 3,.s 3],[.s 6,.s 6],[.s 8,.s 8]],[.s 118 3,.s 118 3]⟩,
⟨5,3,7,29,[[.g 27 155,.f ⟨27,155,1,0,1,0,0,0,0⟩],[.g 27 157,.f ⟨27,157,1,0,1,0,0,0,0⟩],[.g 27 159,.f ⟨27,159,1,0,1,0,0,0,0⟩],[.s 115,.s 115],[.s 119,.s 119],[.s 7,.s 7]],[.f ⟨27,155,0,0,0,0,0,0,5⟩,.f ⟨27,155,1,0,1,0,0,0,5⟩]⟩,
⟨5,3,8,31,[[.g 27 156,.f ⟨27,156,1,0,1,0,0,0,0⟩],[.g 27 158,.f ⟨27,158,1,0,1,0,0,0,0⟩],[.g 27 159,.f ⟨27,159,1,0,1,0,0,0,0⟩],[.s 116,.s 116],[.s 119,.s 119],[.s 8,.s 8]],[.f ⟨27,159,0,0,0,0,0,0,4⟩,.f ⟨27,159,1,0,1,0,0,0,4⟩]⟩,
⟨5,3,9,30,[[.g 27 159,.f ⟨27,159,1,0,1,0,0,0,0⟩],[.s 117,.s 117],[.s 118,.s 118],[.s 7,.s 7],[.s 8,.s 8],[.s 9,.s 9]],[.s 117 4,.s 117 4]⟩,
⟨6,2,0,16,[[.g 20 4,.f ⟨22,14,1,0,0,0,0,0,0⟩],[.s 100,.s 100],[.g 21 4,.f ⟨23,54,0,0,0,1,0,0,0⟩],[.s 122,.s 122],[.s 130,.s 130]],[.f ⟨20,4,0,0,0,0,0,0,5⟩,.f ⟨22,14,1,0,0,0,0,0,5⟩]⟩,
⟨6,2,1,24,[[.s 101,.s 101],[.s 104,.s 104],[.s 123,.s 123],[.s 124,.s 124],[.s 131,.s 131]],[.s 123 2,.s 123 2]⟩,
⟨6,2,2,17,[[.s 102,.s 102],[.s 105,.s 105],[.s 120,.s 120],[.s 125,.s 125],[.s 132,.s 132]],[.s 120 3,.s 120 3]⟩,
⟨6,2,3,23,[[.s 103,.s 103],[.s 106,.s 106],[.s 121,.s 121],[.s 126,.s 126],[.s 133,.s 133]],[.s 106 3,.s 106 3]⟩,
⟨6,2,4,25,[[.s 104,.s 104],[.s 121,.s 121],[.s 0,.s 0],[.s 131,.s 131],[.s 134,.s 134],[.s 10,.s 10]],[.s 121 3,.s 121 3]⟩,
⟨6,2,5,18,[[.s 105,.s 105],[.s 122,.s 122],[.s 127,.s 127],[.s 132,.s 132],[.s 135,.s 135],[.s 137,.s 137]],[.s 122 3,.s 122 3]⟩,
⟨6,2,6,22,[[.s 106,.s 106],[.s 123,.s 123],[.s 128,.s 128],[.s 133,.s 133],[.s 136,.s 136],[.s 138,.s 138]],[.s 128 3,.s 128 3]⟩,
⟨6,2,7,19,[[.s 105,.s 105],[.s 107,.s 107],[.s 109,.s 109],[.s 125,.s 125],[.s 129,.s 129],[.s 137,.s 137]],[.s 105 5,.s 105 5]⟩,
⟨6,2,8,21,[[.s 106,.s 106],[.s 108,.s 108],[.s 109,.s 109],[.s 126,.s 126],[.s 129,.s 129],[.s 138,.s 138]],[.s 109 4,.s 109 4]⟩,
⟨6,2,9,20,[[.s 109,.s 109],[.s 127,.s 127],[.s 128,.s 128],[.s 137,.s 137],[.s 138,.s 138],[.s 139,.s 139]],[.s 127 4,.s 127 4]⟩,
⟨7,2,0,16,[[.g 21 4,.f ⟨23,54,0,0,0,1,0,0,0⟩],[.s 120,.s 120],[.g 21 14,.f ⟨23,64,0,0,0,1,0,0,0⟩],[.s 132,.s 132],[.g 7 0,.f ⟨7,0,1,0,1,0,0,0,0⟩]],[.f ⟨21,4,0,0,0,0,0,0,5⟩,.f ⟨23,54,0,0,0,1,0,0,5⟩]⟩,
⟨7,2,1,24,[[.s 121,.s 121],[.s 124,.s 124],[.s 133,.s 133],[.s 134,.s 134],[.g 7 1,.f ⟨7,1,1,0,1,0,0,0,0⟩]],[.s 133 2,.s 133 2]⟩,
⟨7,2,2,17,[[.s 122,.s 122],[.s 125,.s 125],[.s 130,.s 130],[.s 135,.s 135],[.g 7 2,.f ⟨7,2,1,0,1,0,0,0,0⟩]],[.s 130 3,.s 130 3]⟩,
⟨7,2,3,23,[[.s 123,.s 123],[.s 126,.s 126],[.s 131,.s 131],[.s 136,.s 136],[.g 7 3,.f ⟨7,3,1,0,1,0,0,0,0⟩]],[.s 126 3,.s 126 3]⟩,
⟨7,2,4,25,[[.s 124,.s 124],[.s 131,.s 131],[.s 10,.s 10],[.g 7 1,.f ⟨7,1,1,0,1,0,0,0,0⟩],[.g 7 4,.f ⟨7,4,1,0,1,0,0,0,0⟩],[.s 20,.s 20]],[.s 131 3,.s 131 3]⟩,
⟨7,2,5,18,[[.s 125,.s 125],[.s 132,.s 132],[.s 137,.s 137],[.g 7 2,.f ⟨7,2,1,0,1,0,0,0,0⟩],[.g 7 5,.f ⟨7,5,1,0,1,0,0,0,0⟩],[.g 7 7,.f ⟨7,7,1,0,1,0,0,0,0⟩]],[.s 132 3,.s 132 3]⟩,
⟨7,2,6,22,[[.s 126,.s 126],[.s 133,.s 133],[.s 138,.s 138],[.g 7 3,.f ⟨7,3,1,0,1,0,0,0,0⟩],[.g 7 6,.f ⟨7,6,1,0,1,0,0,0,0⟩],[.g 7 8,.f ⟨7,8,1,0,1,0,0,0,0⟩]],[.s 138 3,.s 138 3]⟩,
⟨7,2,7,19,[[.s 125,.s 125],[.s 127,.s 127],[.s 129,.s 129],[.s 135,.s 135],[.s 139,.s 139],[.g 7 7,.f ⟨7,7,1,0,1,0,0,0,0⟩]],[.s 125 5,.s 125 5]⟩,
⟨7,2,8,21,[[.s 126,.s 126],[.s 128,.s 128],[.s 129,.s 129],[.s 136,.s 136],[.s 139,.s 139],[.g 7 8,.f ⟨7,8,1,0,1,0,0,0,0⟩]],[.s 129 4,.s 129 4]⟩,
⟨7,2,9,20,[[.s 129,.s 129],[.s 137,.s 137],[.s 138,.s 138],[.g 7 7,.f ⟨7,7,1,0,1,0,0,0,0⟩],[.g 7 8,.f ⟨7,8,1,0,1,0,0,0,0⟩],[.g 7 9,.f ⟨7,9,1,0,1,0,0,0,0⟩]],[.s 137 4,.s 137 4]⟩]⟩,
⟨1,-4,1,0,0,[(-2,8,15),(1,4,1),(-1,-4,-1)],-2,8,15,16,0,0,0,0,10,0,0,0,
[⟨-7,2,0,17,[[.g 30 24,.f ⟨31,24,1,0,0,0,0,0,0⟩],[.g 9 0,.f ⟨9,0,1,0,1,0,0,0,0⟩],[.g 30 34,.f ⟨31,34,1,0,0,0,0,0,0⟩],[.s 2,.s 2],[.g 27 0,.f ⟨27,0,0,0,0,1,0,1,0⟩]],[.f ⟨30,34,0,0,0,0,0,0,2⟩,.f ⟨31,34,1,0,0,0,0,0,2⟩]⟩,
⟨-7,2,1,24,[[.g 9 1,.f ⟨9,1,1,0,1,0,0,0,0⟩],[.g 9 4,.f ⟨9,4,1,0,1,0,0,0,0⟩],[.s 3,.s 3],[.s 4,.s 4],[.g 27 1,.f ⟨27,1,0,0,0,1,0,1,0⟩]],[.s 3 2,.s 3 2]⟩,
⟨-7,2,2,18,[[.g 9 2,.f ⟨9,2,1,0,1,0,0,0,0⟩],[.g 9 5,.f ⟨9,5,1,0,1,0,0,0,0⟩],[.s 0,.s 0],[.s 5,.s 5],[.g 27 2,.f ⟨27,2,0,0,0,1,0,1,0⟩]],[.s 0 3,.s 0 3]⟩,
⟨-7,2,3,23,[[.g 9 3,.f ⟨9,3,1,0,1,0,0,0,0⟩],[.g 9 6,.f ⟨9,6,1,0,1,0,0,0,0⟩],[.s 1,.s 1],[.s 6,.s 6],[.g 27 3,.f ⟨27,3,0,0,0,1,0,1,0⟩]],[.f ⟨9,6,0,0,0,0,0,0,3⟩,.f ⟨9,6,1,0,1,0,0,0,3⟩]⟩,
⟨-7,2,4,25,[[.g 9 4,.f ⟨9,4,1,0,1,0,0,0,0⟩],[.s 1,.s 1],[.f ⟨27,30,0,0,0,0,0,1,0⟩,.f ⟨27,30,0,0,0,1,0,2,0⟩],[.g 27 1,.f ⟨27,1,0,0,0,1,0,1,0⟩],[.g 27 4,.f ⟨27,4,0,0,0,1,0,1,0⟩],[.f ⟨27,50,0,0,0,0,0,1,0⟩,.f ⟨27,50,0,0,0,1,0,2,0⟩]],[.s 1 3,.s 1 3]⟩,
⟨-7,2,5,18,[[.g 9 5,.f ⟨9,5,1,0,1,0,0,0,0⟩],[.s 2,.s 2],[.s 7,.s 7],[.g 27 2,.f ⟨27,2,0,0,0,1,0,1,0⟩],[.g 27 5,.f ⟨27,5,0,0,0,1,0,1,0⟩],[.g 27 7,.f ⟨27,7,0,0,0,1,0,1,0⟩]],[.f ⟨27,2,0,0,0,0,0,0,1⟩,.f ⟨27,2,0,0,0,1,0,1,1⟩]⟩,
⟨-7,2,6,22,[[.g 9 6,.f ⟨9,6,1,0,1,0,0,0,0⟩],[.s 3,.s 3],[.s 8,.s 8],[.g 27 3,.f ⟨27,3,0,0,0,1,0,1,0⟩],[.g 27 6,.f ⟨27,6,0,0,0,1,0,1,0⟩],[.g 27 8,.f ⟨27,8,0,0,0,1,0,1,0⟩]],[.s 8 3,.s 8 3]⟩,
⟨-7,2,7,19,[[.g 9 5,.f ⟨9,5,1,0,1,0,0,0,0⟩],[.g 9 7,.f ⟨9,7,1,0,1,0,0,0,0⟩],[.g 9 9,.f ⟨9,9,1,0,1,0,0,0,0⟩],[.s 5,.s 5],[.s 9,.s 9],[.g 27 7,.f ⟨27,7,0,0,0,1,0,1,0⟩]],[.s 5 2,.s 5 2]⟩,
⟨-7,2,8,21,[[.g 9 6,.f ⟨9,6,1,0,1,0,0,0,0⟩],[.g 9 8,.f ⟨9,8,1,0,1,0,0,0,0⟩],[.g 9 9,.f ⟨9,9,1,0,1,0,0,0,0⟩],[.s 6,.s 6],[.s 9,.s 9],[.g 27 8,.f ⟨27,8,0,0,0,1,0,1,0⟩]],[.f ⟨9,9,0,0,0,0,0,0,4⟩,.f ⟨9,9,1,0,1,0,0,0,4⟩]⟩,
⟨-7,2,9,20,[[.g 9 9,.f ⟨9,9,1,0,1,0,0,0,0⟩],[.s 7,.s 7],[.s 8,.s 8],[.g 27 7,.f ⟨27,7,0,0,0,1,0,1,0⟩],[.g 27 8,.f ⟨27,8,0,0,0,1,0,1,0⟩],[.g 27 9,.f ⟨27,9,0,0,0,1,0,1,0⟩]],[.s 7 4,.s 7 4]⟩]⟩,
⟨2,8,2,-4,1,[(1,4,2),(-2,8,15)],1,4,2,16,-2,8,15,16,20,10,1,2,
[⟨-6,2,0,16,[[.g 30 34,.s 114,.f ⟨31,34,0,1,0,0,0,0,0⟩,.s 114],[.g 26 0,.s 120,.f ⟨26,0,0,1,1,0,0,0,0⟩,.s 120],[.g 30 44,.s 134,.f ⟨31,44,0,1,0,0,0,0,0⟩,.s 134],[.s 2,.s 2,.s 2,.s 2],[.s 10,.s 10,.s 10,.s 10]],[.f ⟨30,44,0,0,0,0,0,0,2⟩,.s 114 5,.f ⟨31,44,0,1,0,0,0,0,2⟩,.s 114 5]⟩,
⟨-6,2,1,24,[[.g 26 1,.s 121,.f ⟨26,1,0,1,1,0,0,0,0⟩,.s 121],[.g 26 4,.s 124,.f ⟨26,4,0,1,1,0,0,0,0⟩,.s 124],[.s 3,.s 3,.s 3,.s 3],[.s 4,.s 4,.s 4,.s 4],[.s 11,.s 11,.s 11,.s 11]],[.s 3 2,.s 3 2,.s 3 2,.s 3 2]⟩,
⟨-6,2,2,17,[[.g 26 2,.s 122,.f ⟨26,2,0,1,1,0,0,0,0⟩,.s 122],[.g 26 5,.s 125,.f ⟨26,5,0,1,1,0,0,0,0⟩,.s 125],[.s 0,.s 0,.s 0,.s 0],[.s 5,.s 5,.s 5,.s 5],[.s 12,.s 12,.s 12,.s 12]],[.s 0 3,.s 0 3,.s 0 3,.s 0 3]⟩,
⟨-6,2,3,23,[[.g 26 3,.s 123,.f ⟨26,3,0,1,1,0,0,0,0⟩,.s 123],[.g 26 6,.s 126,.f ⟨26,6,0,1,1,0,0,0,0⟩,.s 126],[.s 1,.s 1,.s 1,.s 1],[.s 6,.s 6,.s 6,.s 6],[.s 13,.s 13,.s 13,.s 13]],[.f ⟨26,6,0,0,0,0,0,0,3⟩,.s 126 3,.f ⟨26,6,0,1,1,0,0,0,3⟩,.s 126 3]⟩,
⟨-6,2,4,25,[[.g 26 4,.s 124,.f ⟨26,4,0,1,1,0,0,0,0⟩,.s 124],[.s 1,.s 1,.s 1,.s 1],[.s 50,.s 50,.s 50,.s 50],[.s 11,.s 11,.s 11,.s 11],[.s 14,.s 14,.s 14,.s 14],[.s 70,.s 70,.s 70,.s 70]],[.s 1 3,.s 1 3,.s 1 3,.s 1 3]⟩,
⟨-6,2,5,18,[[.g 26 5,.s 125,.f ⟨26,5,0,1,1,0,0,0,0⟩,.s 125],[.s 2,.s 2,.s 2,.s 2],[.s 7,.s 7,.s 7,.s 7],[.s 12,.s 12,.s 12,.s 12],[.s 15,.s 15,.s 15,.s 15],[.s 17,.s 17,.s 17,.s 17]],[.s 2 3,.s 2 3,.s 2 3,.s 2 3]⟩,
⟨-6,2,6,22,[[.g 26 6,.s 126,.f ⟨26,6,0,1,1,0,0,0,0⟩,.s 126],[.s 3,.s 3,.s 3,.s 3],[.s 8,.s 8,.s 8,.s 8],[.s 13,.s 13,.s 13,.s 13],[.s 16,.s 16,.s 16,.s 16],[.s 18,.s 18,.s 18,.s 18]],[.s 8 3,.s 8 3,.s 8 3,.s 8 3]⟩,
⟨-6,2,7,19,[[.g 26 5,.s 125,.f ⟨26,5,0,1,1,0,0,0,0⟩,.s 125],[.g 26 7,.s 127,.f ⟨26,7,0,1,1,0,0,0,0⟩,.s 127],[.g 26 9,.s 129,.f ⟨26,9,0,1,1,0,0,0,0⟩,.s 129],[.s 5,.s 5,.s 5,.s 5],[.s 9,.s 9,.s 9,.s 9],[.s 17,.s 17,.s 17,.s 17]],[.f ⟨26,5,0,0,0,0,0,0,5⟩,.s 125 5,.f ⟨26,5,0,1,1,0,0,0,5⟩,.s 125 5]⟩,
⟨-6,2,8,21,[[.g 26 6,.s 126,.f ⟨26,6,0,1,1,0,0,0,0⟩,.s 126],[.g 26 8,.s 128,.f ⟨26,8,0,1,1,0,0,0,0⟩,.s 128],[.g 26 9,.s 129,.f ⟨26,9,0,1,1,0,0,0,0⟩,.s 129],[.s 6,.s 6,.s 6,.s 6],[.s 9,.s 9,.s 9,.s 9],[.s 18,.s 18,.s 18,.s 18]],[.f ⟨26,9,0,0,0,0,0,0,4⟩,.s 129 4,.f ⟨26,9,0,1,1,0,0,0,4⟩,.s 129 4]⟩,
⟨-6,2,9,20,[[.g 26 9,.s 129,.f ⟨26,9,0,1,1,0,0,0,0⟩,.s 129],[.s 7,.s 7,.s 7,.s 7],[.s 8,.s 8,.s 8,.s 8],[.s 17,.s 17,.s 17,.s 17],[.s 18,.s 18,.s 18,.s 18],[.s 19,.s 19,.s 19,.s 19]],[.s 7 4,.s 7 4,.s 7 4,.s 7 4]⟩,
⟨-5,2,0,16,[[.g 30 44,.s 134,.f ⟨31,44,0,1,0,0,0,0,0⟩,.s 134],[.s 0,.s 0,.s 0,.s 0],[.g 28 4,.s 144,.f ⟨29,4,0,1,0,0,0,0,0⟩,.s 144],[.s 12,.s 12,.s 12,.s 12],[.s 20,.s 20,.s 20,.s 20]],[.f ⟨30,44,0,0,0,0,0,0,5⟩,.s 134 5,.f ⟨31,44,0,1,0,0,0,0,5⟩,.s 134 5]⟩,
⟨-5,2,1,24,[[.s 1,.s 1,.s 1,.s 1],[.s 4,.s 4,.s 4,.s 4],[.s 13,.s 13,.s 13,.s 13],[.s 14,.s 14,.s 14,.s 14],[.s 21,.s 21,.s 21,.s 21]],[.s 13 2,.s 13 2,.s 13 2,.s 13 2]⟩,
⟨-5,2,2,17,[[.s 2,.s 2,.s 2,.s 2],[.s 5,.s 5,.s 5,.s 5],[.s 10,.s 10,.s 10,.s 10],[.s 15,.s 15,.s 15,.s 15],[.s 22,.s 22,.s 22,.s 22]],[.s 10 3,.s 10 3,.s 10 3,.s 10 3]⟩,
⟨-5,2,3,23,[[.s 3,.s 3,.s 3,.s 3],[.s 6,.s 6,.s 6,.s 6],[.s 11,.s 11,.s 11,.s 11],[.s 16,.s 16,.s 16,.s 16],[.s 23,.s 23,.s 23,.s 23]],[.s 6 3,.s 6 3,.s 6 3,.s 6 3]⟩,
⟨-5,2,4,25,[[.s 4,.s 4,.s 4,.s 4],[.s 11,.s 11,.s 11,.s 11],[.s 70,.s 70,.s 70,.s 70],[.s 21,.s 21,.s 21,.s 21],[.s 24,.s 24,.s 24,.s 24],[.s 90,.s 90,.s 90,.s 90]],[.s 11 3,.s 11 3,.s 11 3,.s 11 3]⟩,
⟨-5,2,5,18,[[.s 5,.s 5,.s 5,.s 5],[.s 12,.s 12,.s 12,.s 12],[.s 17,.s 17,.s 17,.s 17],[.s 22,.s 22,.s 22,.s 22],[.s 25,.s 25,.s 25,.s 25],[.s 27,.s 27,.s 27,.s 27]],[.s 12 3,.s 12 3,.s 12 3,.s 12 3]⟩,
⟨-5,2,6,22,[[.s 6,.s 6,.s 6,.s 6],[.s 13,.s 13,.s 13,.s 13],[.s 18,.s 18,.s 18,.s 18],[.s 23,.s 23,.s 23,.s 23],[.s 26,.s 26,.s 26,.s 26],[.s 28,.s 28,.s 28,.s 28]],[.s 18 3,.s 18 3,.s 18 3,.s 18 3]⟩,
⟨-5,2,7,19,[[.s 5,.s 5,.s 5,.s 5],[.s 7,.s 7,.s 7,.s 7],[.s 9,.s 9,.s 9,.s 9],[.s 15,.s 15,.s 15,.s 15],[.s 19,.s 19,.s 19,.s 19],[.s 27,.s 27,.s 27,.s 27]],[.s 5 5,.s 5 5,.s 5 5,.s 5 5]⟩,
⟨-5,2,8,21,[[.s 6,.s 6,.s 6,.s 6],[.s 8,.s 8,.s 8,.s 8],[.s 9,.s 9,.s 9,.s 9],[.s 16,.s 16,.s 16,.s 16],[.s 19,.s 19,.s 19,.s 19],[.s 28,.s 28,.s 28,.s 28]],[.s 9 4,.s 9 4,.s 9 4,.s 9 4]⟩,
⟨-5,2,9,20,[[.s 9,.s 9,.s 9,.s 9],[.s 17,.s 17,.s 17,.s 17],[.s 18,.s 18,.s 18,.s 18],[.s 27,.s 27,.s 27,.s 27],[.s 28,.s 28,.s 28,.s 28],[.s 29,.s 29,.s 29,.s 29]],[.s 17 4,.s 17 4,.s 17 4,.s 17 4]⟩,
⟨-4,2,0,16,[[.g 28 4,.s 144,.f ⟨29,4,0,1,0,0,0,0,0⟩,.s 144],[.s 10,.s 10,.s 10,.s 10],[.g 8 4,.s 154,.f ⟨9,4,0,1,0,0,0,0,0⟩,.s 154],[.s 22,.s 22,.s 22,.s 22],[.s 30,.s 30,.s 30,.s 30]],[.f ⟨28,4,0,0,0,0,0,0,5⟩,.s 144 5,.f ⟨29,4,0,1,0,0,0,0,5⟩,.s 144 5]⟩,
⟨-4,2,1,24,[[.s 11,.s 11,.s 11,.s 11],[.s 14,.s 14,.s 14,.s 14],[.s 23,.s 23,.s 23,.s 23],[.s 24,.s 24,.s 24,.s 24],[.s 31,.s 31,.s 31,.s 31]],[.s 23 2,.s 23 2,.s 23 2,.s 23 2]⟩,
⟨-4,2,2,17,[[.s 12,.s 12,.s 12,.s 12],[.s 15,.s 15,.s 15,.s 15],[.s 20,.s 20,.s 20,.s 20],[.s 25,.s 25,.s 25,.s 25],[.s 32,.s 32,.s 32,.s 32]],[.s 20 3,.s 20 3,.s 20 3,.s 20 3]⟩,
⟨-4,2,3,23,[[.s 13,.s 13,.s 13,.s 13],[.s 16,.s 16,.s 16,.s 16],[.s 21,.s 21,.s 21,.s 21],[.s 26,.s 26,.s 26,.s 26],[.s 33,.s 33,.s 33,.s 33]],[.s 16 3,.s 16 3,.s 16 3,.s 16 3]⟩,
⟨-4,2,4,25,[[.s 14,.s 14,.s 14,.s 14],[.s 21,.s 21,.s 21,.s 21],[.s 90,.s 90,.s 90,.s 90],[.s 31,.s 31,.s 31,.s 31],[.s 34,.s 34,.s 34,.s 34],[.s 40,.s 40,.s 40,.s 40]],[.s 21 3,.s 21 3,.s 21 3,.s 21 3]⟩,
⟨-4,2,5,18,[[.s 15,.s 15,.s 15,.s 15],[.s 22,.s 22,.s 22,.s 22],[.s 27,.s 27,.s 27,.s 27],[.s 32,.s 32,.s 32,.s 32],[.s 35,.s 35,.s 35,.s 35],[.s 37,.s 37,.s 37,.s 37]],[.s 22 3,.s 22 3,.s 22 3,.s 22 3]⟩,
⟨-4,2,6,22,[[.s 16,.s 16,.s 16,.s 16],[.s 23,.s 23,.s 23,.s 23],[.s 28,.s 28,.s 28,.s 28],[.s 33,.s 33,.s 33,.s 33],[.s 36,.s 36,.s 36,.s 36],[.s 38,.s 38,.s 38,.s 38]],[.s 28 3,.s 28 3,.s 28 3,.s 28 3]⟩,
⟨-4,2,7,19,[[.s 15,.s 15,.s 15,.s 15],[.s 17,.s 17,.s 17,.s 17],[.s 19,.s 19,.s 19,.s 19],[.s 25,.s 25,.s 25,.s 25],[.s 29,.s 29,.s 29,.s 29],[.s 37,.s 37,.s 37,.s 37]],[.s 15 5,.s 15 5,.s 15 5,.s 15 5]⟩,
⟨-4,2,8,21,[[.s 16,.s 16,.s 16,.s 16],[.s 18,.s 18,.s 18,.s 18],[.s 19,.s 19,.s 19,.s 19],[.s 26,.s 26,.s 26,.s 26],[.s 29,.s 29,.s 29,.s 29],[.s 38,.s 38,.s 38,.s 38]],[.s 19 4,.s 19 4,.s 19 4,.s 19 4]⟩,
⟨-4,2,9,20,[[.s 19,.s 19,.s 19,.s 19],[.s 27,.s 27,.s 27,.s 27],[.s 28,.s 28,.s 28,.s 28],[.s 37,.s 37,.s 37,.s 37],[.s 38,.s 38,.s 38,.s 38],[.s 39,.s 39,.s 39,.s 39]],[.s 27 4,.s 27 4,.s 27 4,.s 27 4]⟩,
⟨-3,2,0,16,[[.g 8 4,.s 154,.f ⟨9,4,0,1,0,0,0,0,0⟩,.s 154],[.s 20,.s 20,.s 20,.s 20],[.g 24 4,.f ⟨25,114,1,0,0,0,0,0,0⟩,.f ⟨26,4,0,1,0,0,0,0,0⟩,.s 124],[.s 32,.s 32,.s 32,.s 32],[.s 50,.s 50,.s 50,.s 50]],[.f ⟨8,4,0,0,0,0,0,0,5⟩,.s 154 5,.f ⟨9,4,0,1,0,0,0,0,5⟩,.s 154 5]⟩,
⟨-3,2,1,24,[[.s 21,.s 21,.s 21,.s 21],[.s 24,.s 24,.s 24,.s 24],[.s 33,.s 33,.s 33,.s 33],[.s 34,.s 34,.s 34,.s 34],[.s 51,.s 51,.s 51,.s 51]],[.s 33 2,.s 33 2,.s 33 2,.s 33 2]⟩,
⟨-3,2,2,17,[[.s 22,.s 22,.s 22,.s 22],[.s 25,.s 25,.s 25,.s 25],[.s 30,.s 30,.s 30,.s 30],[.s 35,.s 35,.s 35,.s 35],[.s 52,.s 52,.s 52,.s 52]],[.s 30 3,.s 30 3,.s 30 3,.s 30 3]⟩,
⟨-3,2,3,23,[[.s 23,.s 23,.s 23,.s 23],[.s 26,.s 26,.s 26,.s 26],[.s 31,.s 31,.s 31,.s 31],[.s 36,.s 36,.s 36,.s 36],[.s 53,.s 53,.s 53,.s 53]],[.s 26 3,.s 26 3,.s 26 3,.s 26 3]⟩,
⟨-3,2,4,25,[[.s 24,.s 24,.s 24,.s 24],[.s 31,.s 31,.s 31,.s 31],[.s 40,.s 40,.s 40,.s 40],[.s 51,.s 51,.s 51,.s 51],[.s 54,.s 54,.s 54,.s 54],[.s 60,.s 60,.s 60,.s 60]],[.s 31 3,.s 31 3,.s 31 3,.s 31 3]⟩,
⟨-3,2,5,18,[[.s 25,.s 25,.s 25,.s 25],[.s 32,.s 32,.s 32,.s 32],[.s 37,.s 37,.s 37,.s 37],[.s 52,.s 52,.s 52,.s 52],[.s 55,.s 55,.s 55,.s 55],[.s 57,.s 57,.s 57,.s 57]],[.s 32 3,.s 32 3,.s 32 3,.s 32 3]⟩,
⟨-3,2,6,22,[[.s 26,.s 26,.s 26,.s 26],[.s 33,.s 33,.s 33,.s 33],[.s 38,.s 38,.s 38,.s 38],[.s 53,.s 53,.s 53,.s 53],[.s 56,.s 56,.s 56,.s 56],[.s 58,.s 58,.s 58,.s 58]],[.s 38 3,.s 38 3,.s 38 3,.s 38 3]⟩,
⟨-3,2,7,19,[[.s 25,.s 25,.s 25,.s 25],[.s 27,.s 27,.s 27,.s 27],[.s 29,.s 29,.s 29,.s 29],[.s 35,.s 35,.s 35,.s 35],[.s 39,.s 39,.s 39,.s 39],[.s 57,.s 57,.s 57,.s 57]],[.s 25 5,.s 25 5,.s 25 5,.s 25 5]⟩,
⟨-3,2,8,21,[[.s 26,.s 26,.s 26,.s 26],[.s 28,.s 28,.s 28,.s 28],[.s 29,.s 29,.s 29,.s 29],[.s 36,.s 36,.s 36,.s 36],[.s 39,.s 39,.s 39,.s 39],[.s 58,.s 58,.s 58,.s 58]],[.s 29 4,.s 29 4,.s 29 4,.s 29 4]⟩,
⟨-3,2,9,20,[[.s 29,.s 29,.s 29,.s 29],[.s 37,.s 37,.s 37,.s 37],[.s 38,.s 38,.s 38,.s 38],[.s 57,.s 57,.s 57,.s 57],[.s 58,.s 58,.s 58,.s 58],[.s 59,.s 59,.s 59,.s 59]],[.s 37 4,.s 37 4,.s 37 4,.s 37 4]⟩,
⟨-3,3,0,26,[[.s 24,.s 24,.s 24,.s 24],[.s 90,.s 90,.s 90,.s 90],[.s 34,.s 34,.s 34,.s 34],[.s 42,.s 42,.s 42,.s 42],[.s 60,.s 60,.s 60,.s 60]],[.s 24 5,.s 24 5,.s 24 5,.s 24 5]⟩,
⟨-3,3,1,34,[[.s 91,.s 91,.s 91,.s 91],[.s 94,.s 94,.s 94,.s 94],[.s 43,.s 43,.s 43,.s 43],[.s 44,.s 44,.s 44,.s 44],[.s 61,.s 61,.s 61,.s 61]],[.s 43 2,.s 43 2,.s 43 2,.s 43 2]⟩,
⟨-3,3,2,27,[[.s 92,.s 92,.s 92,.s 92],[.s 95,.s 95,.s 95,.s 95],[.s 40,.s 40,.s 40,.s 40],[.s 45,.s 45,.s 45,.s 45],[.s 62,.s 62,.s 62,.s 62]],[.s 40 3,.s 40 3,.s 40 3,.s 40 3]⟩,
⟨-3,3,3,33,[[.s 93,.s 93,.s 93,.s 93],[.s 96,.s 96,.s 96,.s 96],[.s 41,.s 41,.s 41,.s 41],[.s 46,.s 46,.s 46,.s 46],[.s 63,.s 63,.s 63,.s 63]],[.s 96 3,.s 96 3,.s 96 3,.s 96 3]⟩,
⟨-3,3,4,35,[[.s 94,.s 94,.s 94,.s 94],[.s 41,.s 41,.s 41,.s 41],[.s 110,.s 110,.s 110,.s 110],[.s 61,.s 61,.s 61,.s 61],[.s 64,.s 64,.s 64,.s 64],[.s 130,.s 130,.s 130,.s 130]],[.s 41 3,.s 41 3,.s 41 3,.s 41 3]⟩,
⟨-3,3,5,28,[[.s 95,.s 95,.s 95,.s 95],[.s 42,.s 42,.s 42,.s 42],[.s 47,.s 47,.s 47,.s 47],[.s 62,.s 62,.s 62,.s 62],[.s 65,.s 65,.s 65,.s 65],[.s 67,.s 67,.s 67,.s 67]],[.s 42 3,.s 42 3,.s 42 3,.s 42 3]⟩,
⟨-3,3,6,32,[[.s 96,.s 96,.s 96,.s 96],[.s 43,.s 43,.s 43,.s 43],[.s 48,.s 48,.s 48,.s 48],[.s 63,.s 63,.s 63,.s 63],[.s 66,.s 66,.s 66,.s 66],[.s 68,.s 68,.s 68,.s 68]],[.s 48 3,.s 48 3,.s 48 3,.s 48 3]⟩,
⟨-3,3,7,29,[[.s 95,.s 95,.s 95,.s 95],[.s 97,.s 97,.s 97,.s 97],[.s 99,.s 99,.s 99,.s 99],[.s 45,.s 45,.s 45,.s 45],[.s 49,.s 49,.s 49,.s 49],[.s 67,.s 67,.s 67,.s 67]],[.s 95 5,.s 95 5,.s 95 5,.s 95 5]⟩,
⟨-3,3,8,31,[[.s 96,.s 96,.s 96,.s 96],[.s 98,.s 98,.s 98,.s 98],[.s 99,.s 99,.s 99,.s 99],[.s 46,.s 46,.s 46,.s 46],[.s 49,.s 49,.s 49,.s 49],[.s 68,.s 68,.s 68,.s 68]],[.s 99 4,.s 99 4,.s 99 4,.s 99 4]⟩,
⟨-3,3,9,30,[[.s 99,.s 99,.s 99,.s 99],[.s 47,.s 47,.s 47,.s 47],[.s 48,.s 48,.s 48,.s 48],[.s 67,.s 67,.s 67,.s 67],[.s 68,.s 68,.s 68,.s 68],[.s 69,.s 69,.s 69,.s 69]],[.s 47 4,.s 47 4,.s 47 4,.s 47 4]⟩,
⟨-2,2,0,16,[[.g 24 4,.f ⟨25,114,1,0,0,0,0,0,0⟩,.f ⟨26,4,0,1,0,0,0,0,0⟩,.s 124],[.s 30,.s 30,.s 30,.s 30],[.g 25 4,.f ⟨25,4,1,0,1,0,0,0,0⟩,.s 4,.s 4],[.s 52,.s 52,.s 52,.s 52],[.s 70,.s 70,.s 70,.s 70]],[.f ⟨24,4,0,0,0,0,0,0,5⟩,.f ⟨25,114,1,0,0,0,0,0,5⟩,.f ⟨26,4,0,1,0,0,0,0,5⟩,.s 124 5]⟩,
⟨-2,2,1,24,[[.s 31,.s 31,.s 31,.s 31],[.s 34,.s 34,.s 34,.s 34],[.s 53,.s 53,.s 53,.s 53],[.s 54,.s 54,.s 54,.s 54],[.s 71,.s 71,.s 71,.s 71]],[.s 53 2,.s 53 2,.s 53 2,.s 53 2]⟩,
⟨-2,2,2,17,[[.s 32,.s 32,.s 32,.s 32],[.s 35,.s 35,.s 35,.s 35],[.s 50,.s 50,.s 50,.s 50],[.s 55,.s 55,.s 55,.s 55],[.s 72,.s 72,.s 72,.s 72]],[.s 50 3,.s 50 3,.s 50 3,.s 50 3]⟩,
⟨-2,2,3,23,[[.s 33,.s 33,.s 33,.s 33],[.s 36,.s 36,.s 36,.s 36],[.s 51,.s 51,.s 51,.s 51],[.s 56,.s 56,.s 56,.s 56],[.s 73,.s 73,.s 73,.s 73]],[.s 36 3,.s 36 3,.s 36 3,.s 36 3]⟩,
⟨-2,2,4,25,[[.s 34,.s 34,.s 34,.s 34],[.s 51,.s 51,.s 51,.s 51],[.s 60,.s 60,.s 60,.s 60],[.s 71,.s 71,.s 71,.s 71],[.s 74,.s 74,.s 74,.s 74],[.s 80,.s 80,.s 80,.s 80]],[.s 51 3,.s 51 3,.s 51 3,.s 51 3]⟩,
⟨-2,2,5,18,[[.s 35,.s 35,.s 35,.s 35],[.s 52,.s 52,.s 52,.s 52],[.s 57,.s 57,.s 57,.s 57],[.s 72,.s 72,.s 72,.s 72],[.s 75,.s 75,.s 75,.s 75],[.s 77,.s 77,.s 77,.s 77]],[.s 52 3,.s 52 3,.s 52 3,.s 52 3]⟩,
⟨-2,2,6,22,[[.s 36,.s 36,.s 36,.s 36],[.s 53,.s 53,.s 53,.s 53],[.s 58,.s 58,.s 58,.s 58],[.s 73,.s 73,.s 73,.s 73],[.s 76,.s 76,.s 76,.s 76],[.s 78,.s 78,.s 78,.s 78]],[.s 58 3,.s 58 3,.s 58 3,.s 58 3]⟩,
⟨-2,2,7,19,[[.s 35,.s 35,.s 35,.s 35],[.s 37,.s 37,.s 37,.s 37],[.s 39,.s 39,.s 39,.s 39],[.s 55,.s 55,.s 55,.s 55],[.s 59,.s 59,.s 59,.s 59],[.s 77,.s 77,.s 77,.s 77]],[.s 35 5,.s 35 5,.s 35 5,.s 35 5]⟩,
⟨-2,2,8,21,[[.s 36,.s 36,.s 36,.s 36],[.s 38,.s 38,.s 38,.s 38],[.s 39,.s 39,.s 39,.s 39],[.s 56,.s 56,.s 56,.s 56],[.s 59,.s 59,.s 59,.s 59],[.s 78,.s 78,.s 78,.s 78]],[.s 39 4,.s 39 4,.s 39 4,.s 39 4]⟩,
⟨-2,2,9,20,[[.s 39,.s 39,.s 39,.s 39],[.s 57,.s 57,.s 57,.s 57],[.s 58,.s 58,.s 58,.s 58],[.s 77,.s 77,.s 77,.s 77],[.s 78,.s 78,.s 78,.s 78],[.s 79,.s 79,.s 79,.s 79]],[.s 57 4,.s 57 4,.s 57 4,.s 57 4]⟩,
⟨-2,3,0,26,[[.s 34,.s 34,.s 34,.s 34],[.s 40,.s 40,.s 40,.s 40],[.s 54,.s 54,.s 54,.s 54],[.s 62,.s 62,.s 62,.s 62],[.s 80,.s 80,.s 80,.s 80]],[.s 34 5,.s 34 5,.s 34 5,.s 34 5]⟩,
⟨-2,3,1,34,[[.s 41,.s 41,.s 41,.s 41],[.s 44,.s 44,.s 44,.s 44],[.s 63,.s 63,.s 63,.s 63],[.s 64,.s 64,.s 64,.s 64],[.s 81,.s 81,.s 81,.s 81]],[.s 63 2,.s 63 2,.s 63 2,.s 63 2]⟩,
⟨-2,3,2,27,[[.s 42,.s 42,.s 42,.s 42],[.s 45,.s 45,.s 45,.s 45],[.s 60,.s 60,.s 60,.s 60],[.s 65,.s 65,.s 65,.s 65],[.s 82,.s 82,.s 82,.s 82]],[.s 60 3,.s 60 3,.s 60 3,.s 60 3]⟩,
⟨-2,3,3,33,[[.s 43,.s 43,.s 43,.s 43],[.s 46,.s 46,.s 46,.s 46],[.s 61,.s 61,.s 61,.s 61],[.s 66,.s 66,.s 66,.s 66],[.s 83,.s 83,.s 83,.s 83]],[.s 46 3,.s 46 3,.s 46 3,.s 46 3]⟩,
⟨-2,3,4,35,[[.s 44,.s 44,.s 44,.s 44],[.s 61,.s 61,.s 61,.s 61],[.s 130,.s 130,.s 130,.s 130],[.s 81,.s 81,.s 81,.s 81],[.s 84,.s 84,.s 84,.s 84],[.s 140,.s 140,.s 140,.s 140]],[.s 61 3,.s 61 3,.s 61 3,.s 61 3]⟩,
⟨-2,3,5,28,[[.s 45,.s 45,.s 45,.s 45],[.s 62,.s 62,.s 62,.s 62],[.s 67,.s 67,.s 67,.s 67],[.s 82,.s 82,.s 82,.s 82],[.s 85,.s 85,.s 85,.s 85],[.s 87,.s 87,.s 87,.s 87]],[.s 62 3,.s 62 3,.s 62 3,.s 62 3]⟩,
⟨-2,3,6,32,[[.s 46,.s 46,.s 46,.s 46],[.s 63,.s 63,.s 63,.s 63],[.s 68,.s 68,.s 68,.s 68],[.s 83,.s 83,.s 83,.s 83],[.s 86,.s 86,.s 86,.s 86],[.s 88,.s 88,.s 88,.s 88]],[.s 68 3,.s 68 3,.s 68 3,.s 68 3]⟩,
⟨-2,3,7,29,[[.s 45,.s 45,.s 45,.s 45],[.s 47,.s 47,.s 47,.s 47],[.s 49,.s 49,.s 49,.s 49],[.s 65,.s 65,.s 65,.s 65],[.s 69,.s 69,.s 69,.s 69],[.s 87,.s 87,.s 87,.s 87]],[.s 45 5,.s 45 5,.s 45 5,.s 45 5]⟩,
⟨-2,3,8,31,[[.s 46,.s 46,.s 46,.s 46],[.s 48,.s 48,.s 48,.s 48],[.s 49,.s 49,.s 49,.s 49],[.s 66,.s 66,.s 66,.s 66],[.s 69,.s 69,.s 69,.s 69],[.s 88,.s 88,.s 88,.s 88]],[.s 49 4,.s 49 4,.s 49 4,.s 49 4]⟩,
⟨-2,3,9,30,[[.s 49,.s 49,.s 49,.s 49],[.s 67,.s 67,.s 67,.s 67],[.s 68,.s 68,.s 68,.s 68],[.s 87,.s 87,.s 87,.s 87],[.s 88,.s 88,.s 88,.s 88],[.s 89,.s 89,.s 89,.s 89]],[.s 67 4,.s 67 4,.s 67 4,.s 67 4]⟩,
⟨-1,2,0,16,[[.g 25 4,.f ⟨25,4,1,0,1,0,0,0,0⟩,.s 4,.s 4],[.s 50,.s 50,.s 50,.s 50],[.g 25 14,.f ⟨25,14,1,0,1,0,0,0,0⟩,.s 14,.s 14],[.s 72,.s 72,.s 72,.s 72],[.s 90,.s 90,.s 90,.s 90]],[.f ⟨25,4,0,0,0,0,0,0,5⟩,.f ⟨25,4,1,0,1,0,0,0,5⟩,.s 4 5,.s 4 5]⟩,
⟨-1,2,1,24,[[.s 51,.s 51,.s 51,.s 51],[.s 54,.s 54,.s 54,.s 54],[.s 73,.s 73,.s 73,.s 73],[.s 74,.s 74,.s 74,.s 74],[.s 91,.s 91,.s 91,.s 91]],[.s 73 2,.s 73 2,.s 73 2,.s 73 2]⟩,
⟨-1,2,2,17,[[.s 52,.s 52,.s 52,.s 52],[.s 55,.s 55,.s 55,.s 55],[.s 70,.s 70,.s 70,.s 70],[.s 75,.s 75,.s 75,.s 75],[.s 92,.s 92,.s 92,.s 92]],[.s 70 3,.s 70 3,.s 70 3,.s 70 3]⟩,
⟨-1,2,3,23,[[.s 53,.s 53,.s 53,.s 53],[.s 56,.s 56,.s 56,.s 56],[.s 71,.s 71,.s 71,.s 71],[.s 76,.s 76,.s 76,.s 76],[.s 93,.s 93,.s 93,.s 93]],[.s 56 3,.s 56 3,.s 56 3,.s 56 3]⟩,
⟨-1,2,4,25,[[.s 54,.s 54,.s 54,.s 54],[.s 71,.s 71,.s 71,.s 71],[.s 80,.s 80,.s 80,.s 80],[.s 91,.s 91,.s 91,.s 91],[.s 94,.s 94,.s 94,.s 94],[.s 100,.s 100,.s 100,.s 100]],[.s 71 3,.s 71 3,.s 71 3,.s 71 3]⟩,
⟨-1,2,5,18,[[.s 55,.s 55,.s 55,.s 55],[.s 72,.s 72,.s 72,.s 72],[.s 77,.s 77,.s 77,.s 77],[.s 92,.s 92,.s 92,.s 92],[.s 95,.s 95,.s 95,.s 95],[.s 97,.s 97,.s 97,.s 97]],[.s 72 3,.s 72 3,.s 72 3,.s 72 3]⟩,
⟨-1,2,6,22,[[.s 56,.s 56,.s 56,.s 56],[.s 73,.s 73,.s 73,.s 73],[.s 78,.s 78,.s 78,.s 78],[.s 93,.s 93,.s 93,.s 93],[.s 96,.s 96,.s 96,.s 96],[.s 98,.s 98,.s 98,.s 98]],[.s 78 3,.s 78 3,.s 78 3,.s 78 3]⟩,
⟨-1,2,7,19,[[.s 55,.s 55,.s 55,.s 55],[.s 57,.s 57,.s 57,.s 57],[.s 59,.s 59,.s 59,.s 59],[.s 75,.s 75,.s 75,.s 75],[.s 79,.s 79,.s 79,.s 79],[.s 97,.s 97,.s 97,.s 97]],[.s 55 5,.s 55 5,.s 55 5,.s 55 5]⟩,
⟨-1,2,8,21,[[.s 56,.s 56,.s 56,.s 56],[.s 58,.s 58,.s 58,.s 58],[.s 59,.s 59,.s 59,.s 59],[.s 76,.s 76,.s 76,.s 76],[.s 79,.s 79,.s 79,.s 79],[.s 98,.s 98,.s 98,.s 98]],[.s 59 4,.s 59 4,.s 59 4,.s 59 4]⟩,
⟨-1,2,9,20,[[.s 59,.s 59,.s 59,.s 59],[.s 77,.s 77,.s 77,.s 77],[.s 78,.s 78,.s 78,.s 78],[.s 97,.s 97,.s 97,.s 97],[.s 98,.s 98,.s 98,.s 98],[.s 99,.s 99,.s 99,.s 99]],[.s 77 4,.s 77 4,.s 77 4,.s 77 4]⟩,
⟨-1,3,0,26,[[.s 54,.s 54,.s 54,.s 54],[.s 60,.s 60,.s 60,.s 60],[.s 74,.s 74,.s 74,.s 74],[.s 82,.s 82,.s 82,.s 82],[.s 100,.s 100,.s 100,.s 100]],[.s 54 5,.s 54 5,.s 54 5,.s 54 5]⟩,
⟨-1,3,1,34,[[.s 61,.s 61,.s 61,.s 61],[.s 64,.s 64,.s 64,.s 64],[.s 83,.s 83,.s 83,.s 83],[.s 84,.s 84,.s 84,.s 84],[.s 101,.s 101,.s 101,.s 101]],[.s 83 2,.s 83 2,.s 83 2,.s 83 2]⟩,
⟨-1,3,2,27,[[.s 62,.s 62,.s 62,.s 62],[.s 65,.s 65,.s 65,.s 65],[.s 80,.s 80,.s 80,.s 80],[.s 85,.s 85,.s 85,.s 85],[.s 102,.s 102,.s 102,.s 102]],[.s 80 3,.s 80 3,.s 80 3,.s 80 3]⟩,
⟨-1,3,3,33,[[.s 63,.s 63,.s 63,.s 63],[.s 66,.s 66,.s 66,.s 66],[.s 81,.s 81,.s 81,.s 81],[.s 86,.s 86,.s 86,.s 86],[.s 103,.s 103,.s 103,.s 103]],[.s 66 3,.s 66 3,.s 66 3,.s 66 3]⟩,
⟨-1,3,4,35,[[.s 64,.s 64,.s 64,.s 64],[.s 81,.s 81,.s 81,.s 81],[.s 140,.s 140,.s 140,.s 140],[.s 101,.s 101,.s 101,.s 101],[.s 104,.s 104,.s 104,.s 104],[.s 150,.s 150,.s 150,.s 150]],[.s 81 3,.s 81 3,.s 81 3,.s 81 3]⟩,
⟨-1,3,5,28,[[.s 65,.s 65,.s 65,.s 65],[.s 82,.s 82,.s 82,.s 82],[.s 87,.s 87,.s 87,.s 87],[.s 102,.s 102,.s 102,.s 102],[.s 105,.s 105,.s 105,.s 105],[.s 107,.s 107,.s 107,.s 107]],[.s 82 3,.s 82 3,.s 82 3,.s 82 3]⟩,
⟨-1,3,6,32,[[.s 66,.s 66,.s 66,.s 66],[.s 83,.s 83,.s 83,.s 83],[.s 88,.s 88,.s 88,.s 88],[.s 103,.s 103,.s 103,.s 103],[.s 106,.s 106,.s 106,.s 106],[.s 108,.s 108,.s 108,.s 108]],[.s 88 3,.s 88 3,.s 88 3,.s 88 3]⟩,
⟨-1,3,7,29,[[.s 65,.s 65,.s 65,.s 65],[.s 67,.s 67,.s 67,.s 67],[.s 69,.s 69,.s 69,.s 69],[.s 85,.s 85,.s 85,.s 85],[.s 89,.s 89,.s 89,.s 89],[.s 107,.s 107,.s 107,.s 107]],[.s 65 5,.s 65 5,.s 65 5,.s 65 5]⟩,
⟨-1,3,8,31,[[.s 66,.s 66,.s 66,.s 66],[.s 68,.s 68,.s 68,.s 68],[.s 69,.s 69,.s 69,.s 69],[.s 86,.s 86,.s 86,.s 86],[.s 89,.s 89,.s 89,.s 89],[.s 108,.s 108,.s 108,.s 108]],[.s 69 4,.s 69 4,.s 69 4,.s 69 4]⟩,
⟨-1,3,9,30,[[.s 69,.s 69,.s 69,.s 69],[.s 87,.s 87,.s 87,.s 87],[.s 88,.s 88,.s 88,.s 88],[.s 107,.s 107,.s 107,.s 107],[.s 108,.s 108,.s 108,.s 108],[.s 109,.s 109,.s 109,.s 109]],[.s 87 4,.s 87 4,.s 87 4,.s 87 4]⟩,
⟨0,2,0,16,[[.g 25 14,.f ⟨25,14,1,0,1,0,0,0,0⟩,.s 14,.s 14],[.s 70,.s 70,.s 70,.s 70],[.g 25 24,.f ⟨25,24,1,0,1,0,0,0,0⟩,.s 24,.s 24],[.s 92,.s 92,.s 92,.s 92],[.g 25 40,.f ⟨25,40,1,0,1,0,0,0,0⟩,.s 40,.s 40]],[.f ⟨25,14,0,0,0,0,0,0,5⟩,.f ⟨25,14,1,0,1,0,0,0,5⟩,.s 14 5,.s 14 5]⟩,
⟨0,2,1,24,[[.s 71,.s 71,.s 71,.s 71],[.s 74,.s 74,.s 74,.s 74],[.s 93,.s 93,.s 93,.s 93],[.s 94,.s 94,.s 94,.s 94],[.g 25 41,.f ⟨25,41,1,0,1,0,0,0,0⟩,.s 41,.s 41]],[.s 93 2,.s 93 2,.s 93 2,.s 93 2]⟩,
⟨0,2,2,17,[[.s 72,.s 72,.s 72,.s 72],[.s 75,.s 75,.s 75,.s 75],[.s 90,.s 90,.s 90,.s 90],[.s 95,.s 95,.s 95,.s 95],[.g 25 42,.f ⟨25,42,1,0,1,0,0,0,0⟩,.s 42,.s 42]],[.s 90 3,.s 90 3,.s 90 3,.s 90 3]⟩,
⟨0,2,3,23,[[.s 73,.s 73,.s 73,.s 73],[.s 76,.s 76,.s 76,.s 76],[.s 91,.s 91,.s 91,.s 91],[.s 96,.s 96,.s 96,.s 96],[.g 25 43,.f ⟨25,43,1,0,1,0,0,0,0⟩,.s 43,.s 43]],[.s 76 3,.s 76 3,.s 76 3,.s 76 3]⟩,
⟨0,2,4,25,[[.s 74,.s 74,.s 74,.s 74],[.s 91,.s 91,.s 91,.s 91],[.s 100,.s 100,.s 100,.s 100],[.g 25 41,.f ⟨25,41,1,0,1,0,0,0,0⟩,.s 41,.s 41],[.g 25 44,.f ⟨25,44,1,0,1,0,0,0,0⟩,.s 44,.s 44],[.s 110,.s 110,.s 110,.s 110]],[.s 91 3,.s 91 3,.s 91 3,.s 91 3]⟩,
⟨0,2,5,18,[[.s 75,.s 75,.s 75,.s 75],[.s 92,.s 92,.s 92,.s 92],[.s 97,.s 97,.s 97,.s 97],[.g 25 42,.f ⟨25,42,1,0,1,0,0,0,0⟩,.s 42,.s 42],[.g 25 45,.f ⟨25,45,1,0,1,0,0,0,0⟩,.s 45,.s 45],[.g 25 47,.f ⟨25,47,1,0,1,0,0,0,0⟩,.s 47,.s 47]],[.s 92 3,.s 92 3,.s 92 3,.s 92 3]⟩,
⟨0,2,6,22,[[.s 76,.s 76,.s 76,.s 76],[.s 93,.s 93,.s 93,.s 93],[.s 98,.s 98,.s 98,.s 98],[.g 25 43,.f ⟨25,43,1,0,1,0,0,0,0⟩,.s 43,.s 43],[.g 25 46,.f ⟨25,46,1,0,1,0,0,0,0⟩,.s 46,.s 46],[.g 25 48,.f ⟨25,48,1,0,1,0,0,0,0⟩,.s 48,.s 48]],[.s 98 3,.s 98 3,.s 98 3,.s 98 3]⟩,
⟨0,2,7,19,[[.s 75,.s 75,.s 75,.s 75],[.s 77,.s 77,.s 77,.s 77],[.s 79,.s 79,.s 79,.s 79],[.s 95,.s 95,.s 95,.s 95],[.s 99,.s 99,.s 99,.s 99],[.g 25 47,.f ⟨25,47,1,0,1,0,0,0,0⟩,.s 47,.s 47]],[.s 75 5,.s 75 5,.s 75 5,.s 75 5]⟩,
⟨0,2,8,21,[[.s 76,.s 76,.s 76,.s 76],[.s 78,.s 78,.s 78,.s 78],[.s 79,.s 79,.s 79,.s 79],[.s 96,.s 96,.s 96,.s 96],[.s 99,.s 99,.s 99,.s 99],[.g 25 48,.f ⟨25,48,1,0,1,0,0,0,0⟩,.s 48,.s 48]],[.s 79 4,.s 79 4,.s 79 4,.s 79 4]⟩,
⟨0,2,9,20,[[.s 79,.s 79,.s 79,.s 79],[.s 97,.s 97,.s 97,.s 97],[.s 98,.s 98,.s 98,.s 98],[.g 25 47,.f ⟨25,47,1,0,1,0,0,0,0⟩,.s 47,.s 47],[.g 25 48,.f ⟨25,48,1,0,1,0,0,0,0⟩,.s 48,.s 48],[.g 25 49,.f ⟨25,49,1,0,1,0,0,0,0⟩,.s 49,.s 49]],[.s 97 4,.s 97 4,.s 97 4,.s 97 4]⟩,
⟨0,3,0,26,[[.s 74,.s 74,.s 74,.s 74],[.s 80,.s 80,.s 80,.s 80],[.s 94,.s 94,.s 94,.s 94],[.s 102,.s 102,.s 102,.s 102],[.s 110,.s 110,.s 110,.s 110]],[.s 74 5,.s 74 5,.s 74 5,.s 74 5]⟩,
⟨0,3,1,34,[[.s 81,.s 81,.s 81,.s 81],[.s 84,.s 84,.s 84,.s 84],[.s 103,.s 103,.s 103,.s 103],[.s 104,.s 104,.s 104,.s 104],[.s 111,.s 111,.s 111,.s 111]],[.s 103 2,.s 103 2,.s 103 2,.s 103 2]⟩,
⟨0,3,2,27,[[.s 82,.s 82,.s 82,.s 82],[.s 85,.s 85,.s 85,.s 85],[.s 100,.s 100,.s 100,.s 100],[.s 105,.s 105,.s 105,.s 105],[.s 112,.s 112,.s 112,.s 112]],[.s 100 3,.s 100 3,.s 100 3,.s 100 3]⟩,
⟨0,3,3,33,[[.s 83,.s 83,.s 83,.s 83],[.s 86,.s 86,.s 86,.s 86],[.s 101,.s 101,.s 101,.s 101],[.s 106,.s 106,.s 106,.s 106],[.s 113,.s 113,.s 113,.s 113]],[.s 86 3,.s 86 3,.s 86 3,.s 86 3]⟩,
⟨0,3,4,35,[[.s 84,.s 84,.s 84,.s 84],[.s 101,.s 101,.s 101,.s 101],[.s 150,.s 150,.s 150,.s 150],[.s 111,.s 111,.s 111,.s 111],[.s 114,.s 114,.s 114,.s 114],[.s 120,.s 120,.s 120,.s 120]],[.s 101 3,.s 101 3,.s 101 3,.s 101 3]⟩,
⟨0,3,5,28,[[.s 85,.s 85,.s 85,.s 85],[.s 102,.s 102,.s 102,.s 102],[.s 107,.s 107,.s 107,.s 107],[.s 112,.s 112,.s 112,.s 112],[.s 115,.s 115,.s 115,.s 115],[.s 117,.s 117,.s 117,.s 117]],[.s 102 3,.s 102 3,.s 102 3,.s 102 3]⟩,
⟨0,3,6,32,[[.s 86,.s 86,.s 86,.s 86],[.s 103,.s 103,.s 103,.s 103],[.s 108,.s 108,.s 108,.s 108],[.s 113,.s 113,.s 113,.s 113],[.s 116,.s 116,.s 116,.s 116],[.s 118,.s 118,.s 118,.s 118]],[.s 108 3,.s 108 3,.s 108 3,.s 108 3]⟩,
⟨0,3,7,29,[[.s 85,.s 85,.s 85,.s 85],[.s 87,.s 87,.s 87,.s 87],[.s 89,.s 89,.s 89,.s 89],[.s 105,.s 105,.s 105,.s 105],[.s 109,.s 109,.s 109,.s 109],[.s 117,.s 117,.s 117,.s 117]],[.s 85 5,.s 85 5,.s 85 5,.s 85 5]⟩,
⟨0,3,8,31,[[.s 86,.s 86,.s 86,.s 86],[.s 88,.s 88,.s 88,.s 88],[.s 89,.s 89,.s 89,.s 89],[.s 106,.s 106,.s 106,.s 106],[.s 109,.s 109,.s 109,.s 109],[.s 118,.s 118,.s 118,.s 118]],[.s 89 4,.s 89 4,.s 89 4,.s 89 4]⟩,
⟨0,3,9,30,[[.s 89,.s 89,.s 89,.s 89],[.s 107,.s 107,.s 107,.s 107],[.s 108,.s 108,.s 108,.s 108],[.s 117,.s 117,.s 117,.s 117],[.s 118,.s 118,.s 118,.s 118],[.s 119,.s 119,.s 119,.s 119]],[.s 107 4,.s 107 4,.s 107 4,.s 107 4]⟩,
⟨1,3,0,26,[[.s 94,.s 94,.s 94,.s 94],[.s 100,.s 100,.s 100,.s 100],[.g 25 44,.f ⟨25,44,1,0,1,0,0,0,0⟩,.s 44,.s 44],[.s 112,.s 112,.s 112,.s 112],[.s 130,.s 130,.s 130,.s 130]],[.s 94 5,.s 94 5,.s 94 5,.s 94 5]⟩,
⟨1,3,1,34,[[.s 101,.s 101,.s 101,.s 101],[.s 104,.s 104,.s 104,.s 104],[.s 113,.s 113,.s 113,.s 113],[.s 114,.s 114,.s 114,.s 114],[.s 131,.s 131,.s 131,.s 131]],[.s 113 2,.s 113 2,.s 113 2,.s 113 2]⟩,
⟨1,3,2,27,[[.s 102,.s 102,.s 102,.s 102],[.s 105,.s 105,.s 105,.s 105],[.s 110,.s 110,.s 110,.s 110],[.s 115,.s 115,.s 115,.s 115],[.s 132,.s 132,.s 132,.s 132]],[.s 110 3,.s 110 3,.s 110 3,.s 110 3]⟩,
⟨1,3,3,33,[[.s 103,.s 103,.s 103,.s 103],[.s 106,.s 106,.s 106,.s 106],[.s 111,.s 111,.s 111,.s 111],[.s 116,.s 116,.s 116,.s 116],[.s 133,.s 133,.s 133,.s 133]],[.s 106 3,.s 106 3,.s 106 3,.s 106 3]⟩,
⟨1,3,4,35,[[.s 104,.s 104,.s 104,.s 104],[.s 111,.s 111,.s 111,.s 111],[.s 120,.s 120,.s 120,.s 120],[.s 131,.s 131,.s 131,.s 131],[.s 134,.s 134,.s 134,.s 134],[.s 0,.s 0,.s 0,.s 0]],[.s 111 3,.s 111 3,.s 111 3,.s 111 3]⟩,
⟨1,3,5,28,[[.s 105,.s 105,.s 105,.s 105],[.s 112,.s 112,.s 112,.s 112],[.s 117,.s 117,.s 117,.s 117],[.s 132,.s 132,.s 132,.s 132],[.s 135,.s 135,.s 135,.s 135],[.s 137,.s 137,.s 137,.s 137]],[.s 112 3,.s 112 3,.s 112 3,.s 112 3]⟩,
⟨1,3,6,32,[[.s 106,.s 106,.s 106,.s 106],[.s 113,.s 113,.s 113,.s 113],[.s 118,.s 118,.s 118,.s 118],[.s 133,.s 133,.s 133,.s 133],[.s 136,.s 136,.s 136,.s 136],[.s 138,.s 138,.s 138,.s 138]],[.s 118 3,.s 118 3,.s 118 3,.s 118 3]⟩,
⟨1,3,7,29,[[.s 105,.s 105,.s 105,.s 105],[.s 107,.s 107,.s 107,.s 107],[.s 109,.s 109,.s 109,.s 109],[.s 115,.s 115,.s 115,.s 115],[.s 119,.s 119,.s 119,.s 119],[.s 137,.s 137,.s 137,.s 137]],[.s 105 5,.s 105 5,.s 105 5,.s 105 5]⟩,
⟨1,3,8,31,[[.s 106,.s 106,.s 106,.s 106],[.s 108,.s 108,.s 108,.s 108],[.s 109,.s 109,.s 109,.s 109],[.s 116,.s 116,.s 116,.s 116],[.s 119,.s 119,.s 119,.s 119],[.s 138,.s 138,.s 138,.s 138]],[.s 109 4,.s 109 4,.s 109 4,.s 109 4]⟩,
⟨1,3,9,30,[[.s 109,.s 109,.s 109,.s 109],[.s 117,.s 117,.s 117,.s 117],[.s 118,.s 118,.s 118,.s 118],[.s 137,.s 137,.s 137,.s 137],[.s 138,.s 138,.s 138,.s 138],[.s 139,.s 139,.s 139,.s 139]],[.s 117 4,.s 117 4,.s 117 4,.s 117 4]⟩,
⟨1,4,0,36,[[.s 104,.s 104,.s 104,.s 104],[.s 150,.s 150,.s 150,.s 150],[.s 114,.s 114,.s 114,.s 114],[.s 122,.s 122,.s 122,.s 122],[.s 0,.s 0,.s 0,.s 0]],[.s 104 5,.s 104 5,.s 104 5,.s 104 5]⟩,
⟨1,4,1,44,[[.s 151,.s 151,.s 151,.s 151],[.s 154,.s 154,.s 154,.s 154],[.s 123,.s 123,.s 123,.s 123],[.s 124,.s 124,.s 124,.s 124],[.s 1,.s 1,.s 1,.s 1]],[.s 123 2,.s 123 2,.s 123 2,.s 123 2]⟩,
⟨1,4,2,37,[[.s 152,.s 152,.s 152,.s 152],[.s 155,.s 155,.s 155,.s 155],[.s 120,.s 120,.s 120,.s 120],[.s 125,.s 125,.s 125,.s 125],[.s 2,.s 2,.s 2,.s 2]],[.s 120 3,.s 120 3,.s 120 3,.s 120 3]⟩,
⟨1,4,3,43,[[.s 153,.s 153,.s 153,.s 153],[.s 156,.s 156,.s 156,.s 156],[.s 121,.s 121,.s 121,.s 121],[.s 126,.s 126,.s 126,.s 126],[.s 3,.s 3,.s 3,.s 3]],[.s 156 3,.s 156 3,.s 156 3,.s 156 3]⟩,
⟨1,4,4,45,[[.s 154,.s 154,.s 154,.s 154],[.s 121,.s 121,.s 121,.s 121],[.s 30,.s 30,.s 30,.s 30],[.s 1,.s 1,.s 1,.s 1],[.s 4,.s 4,.s 4,.s 4],[.s 50,.s 50,.s 50,.s 50]],[.s 121 3,.s 121 3,.s 121 3,.s 121 3]⟩,
⟨1,4,5,38,[[.s 155,.s 155,.s 155,.s 155],[.s 122,.s 122,.s 122,.s 122],[.s 127,.s 127,.s 127,.s 127],[.s 2,.s 2,.s 2,.s 2],[.s 5,.s 5,.s 5,.s 5],[.s 7,.s 7,.s 7,.s 7]],[.s 122 3,.s 122 3,.s 122 3,.s 122 3]⟩,
⟨1,4,6,42,[[.s 156,.s 156,.s 156,.s 156],[.s 123,.s 123,.s 123,.s 123],[.s 128,.s 128,.s 128,.s 128],[.s 3,.s 3,.s 3,.s 3],[.s 6,.s 6,.s 6,.s 6],[.s 8,.s 8,.s 8,.s 8]],[.s 128 3,.s 128 3,.s 128 3,.s 128 3]⟩,
⟨1,4,7,39,[[.s 155,.s 155,.s 155,.s 155],[.s 157,.s 157,.s 157,.s 157],[.s 159,.s 159,.s 159,.s 159],[.s 125,.s 125,.s 125,.s 125],[.s 129,.s 129,.s 129,.s 129],[.s 7,.s 7,.s 7,.s 7]],[.s 155 5,.s 155 5,.s 155 5,.s 155 5]⟩,
⟨1,4,8,41,[[.s 156,.s 156,.s 156,.s 156],[.s 158,.s 158,.s 158,.s 158],[.s 159,.s 159,.s 159,.s 159],[.s 126,.s 126,.s 126,.s 126],[.s 129,.s 129,.s 129,.s 129],[.s 8,.s 8,.s 8,.s 8]],[.s 159 4,.s 159 4,.s 159 4,.s 159 4]⟩,
⟨1,4,9,40,[[.s 159,.s 159,.s 159,.s 159],[.s 127,.s 127,.s 127,.s 127],[.s 128,.s 128,.s 128,.s 128],[.s 7,.s 7,.s 7,.s 7],[.s 8,.s 8,.s 8,.s 8],[.s 9,.s 9,.s 9,.s 9]],[.s 127 4,.s 127 4,.s 127 4,.s 127 4]⟩,
⟨2,3,0,26,[[.g 25 44,.f ⟨25,44,1,0,1,0,0,0,0⟩,.s 44,.s 44],[.s 110,.s 110,.s 110,.s 110],[.g 25 64,.f ⟨25,64,1,0,1,0,0,0,0⟩,.s 64,.s 64],[.s 132,.s 132,.s 132,.s 132],[.s 140,.s 140,.s 140,.s 140]],[.f ⟨25,44,0,0,0,0,0,0,5⟩,.f ⟨25,44,1,0,1,0,0,0,5⟩,.s 44 5,.s 44 5]⟩,
⟨2,3,1,34,[[.s 111,.s 111,.s 111,.s 111],[.s 114,.s 114,.s 114,.s 114],[.s 133,.s 133,.s 133,.s 133],[.s 134,.s 134,.s 134,.s 134],[.s 141,.s 141,.s 141,.s 141]],[.s 133 2,.s 133 2,.s 133 2,.s 133 2]⟩,
⟨2,3,2,27,[[.s 112,.s 112,.s 112,.s 112],[.s 115,.s 115,.s 115,.s 115],[.s 130,.s 130,.s 130,.s 130],[.s 135,.s 135,.s 135,.s 135],[.s 142,.s 142,.s 142,.s 142]],[.s 130 3,.s 130 3,.s 130 3,.s 130 3]⟩,
⟨2,3,3,33,[[.s 113,.s 113,.s 113,.s 113],[.s 116,.s 116,.s 116,.s 116],[.s 131,.s 131,.s 131,.s 131],[.s 136,.s 136,.s 136,.s 136],[.s 143,.s 143,.s 143,.s 143]],[.s 116 3,.s 116 3,.s 116 3,.s 116 3]⟩,
⟨2,3,4,35,[[.s 114,.s 114,.s 114,.s 114],[.s 131,.s 131,.s 131,.s 131],[.s 0,.s 0,.s 0,.s 0],[.s 141,.s 141,.s 141,.s 141],[.s 144,.s 144,.s 144,.s 144],[.s 10,.s 10,.s 10,.s 10]],[.s 131 3,.s 131 3,.s 131 3,.s 131 3]⟩,
⟨2,3,5,28,[[.s 115,.s 115,.s 115,.s 115],[.s 132,.s 132,.s 132,.s 132],[.s 137,.s 137,.s 137,.s 137],[.s 142,.s 142,.s 142,.s 142],[.s 145,.s 145,.s 145,.s 145],[.s 147,.s 147,.s 147,.s 147]],[.s 132 3,.s 132 3,.s 132 3,.s 132 3]⟩,
⟨2,3,6,32,[[.s 116,.s 116,.s 116,.s 116],[.s 133,.s 133,.s 133,.s 133],[.s 138,.s 138,.s 138,.s 138],[.s 143,.s 143,.s 143,.s 143],[.s 146,.s 146,.s 146,.s 146],[.s 148,.s 148,.s 148,.s 148]],[.s 138 3,.s 138 3,.s 138 3,.s 138 3]⟩,
⟨2,3,7,29,[[.s 115,.s 115,.s 115,.s 115],[.s 117,.s 117,.s 117,.s 117],[.s 119,.s 119,.s 119,.s 119],[.s 135,.s 135,.s 135,.s 135],[.s 139,.s 139,.s 139,.s 139],[.s 147,.s 147,.s 147,.s 147]],[.s 115 5,.s 115 5,.s 115 5,.s 115 5]⟩,
⟨2,3,8,31,[[.s 116,.s 116,.s 116,.s 116],[.s 118,.s 118,.s 118,.s 118],[.s 119,.s 119,.s 119,.s 119],[.s 136,.s 136,.s 136,.s 136],[.s 139,.s 139,.s 139,.s 139],[.s 148,.s 148,.s 148,.s 148]],[.s 119 4,.s 119 4,.s 119 4,.s 119 4]⟩,
⟨2,3,9,30,[[.s 119,.s 119,.s 119,.s 119],[.s 137,.s 137,.s 137,.s 137],[.s 138,.s 138,.s 138,.s 138],[.s 147,.s 147,.s 147,.s 147],[.s 148,.s 148,.s 148,.s 148],[.s 149,.s 149,.s 149,.s 149]],[.s 137 4,.s 137 4,.s 137 4,.s 137 4]⟩,
⟨3,3,0,26,[[.g 25 64,.f ⟨25,64,1,0,1,0,0,0,0⟩,.s 64,.s 64],[.s 130,.s 130,.s 130,.s 130],[.g 25 84,.f ⟨25,84,1,0,1,0,0,0,0⟩,.s 84,.s 84],[.s 142,.s 142,.s 142,.s 142],[.s 150,.s 150,.s 150,.s 150]],[.f ⟨25,64,0,0,0,0,0,0,5⟩,.f ⟨25,64,1,0,1,0,0,0,5⟩,.s 64 5,.s 64 5]⟩,
⟨3,3,1,34,[[.s 131,.s 131,.s 131,.s 131],[.s 134,.s 134,.s 134,.s 134],[.s 143,.s 143,.s 143,.s 143],[.s 144,.s 144,.s 144,.s 144],[.s 151,.s 151,.s 151,.s 151]],[.s 143 2,.s 143 2,.s 143 2,.s 143 2]⟩,
⟨3,3,2,27,[[.s 132,.s 132,.s 132,.s 132],[.s 135,.s 135,.s 135,.s 135],[.s 140,.s 140,.s 140,.s 140],[.s 145,.s 145,.s 145,.s 145],[.s 152,.s 152,.s 152,.s 152]],[.s 140 3,.s 140 3,.s 140 3,.s 140 3]⟩,
⟨3,3,3,33,[[.s 133,.s 133,.s 133,.s 133],[.s 136,.s 136,.s 136,.s 136],[.s 141,.s 141,.s 141,.s 141],[.s 146,.s 146,.s 146,.s 146],[.s 153,.s 153,.s 153,.s 153]],[.s 136 3,.s 136 3,.s 136 3,.s 136 3]⟩,
⟨3,3,4,35,[[.s 134,.s 134,.s 134,.s 134],[.s 141,.s 141,.s 141,.s 141],[.s 10,.s 10,.s 10,.s 10],[.s 151,.s 151,.s 151,.s 151],[.s 154,.s 154,.s 154,.s 154],[.s 20,.s 20,.s 20,.s 20]],[.s 141 3,.s 141 3,.s 141 3,.s 141 3]⟩,
⟨3,3,5,28,[[.s 135,.s 135,.s 135,.s 135],[.s 142,.s 142,.s 142,.s 142],[.s 147,.s 147,.s 147,.s 147],[.s 152,.s 152,.s 152,.s 152],[.s 155,.s 155,.s 155,.s 155],[.s 157,.s 157,.s 157,.s 157]],[.s 142 3,.s 142 3,.s 142 3,.s 142 3]⟩,
⟨3,3,6,32,[[.s 136,.s 136,.s 136,.s 136],[.s 143,.s 143,.s 143,.s 143],[.s 148,.s 148,.s 148,.s 148],[.s 153,.s 153,.s 153,.s 153],[.s 156,.s 156,.s 156,.s 156],[.s 158,.s 158,.s 158,.s 158]],[.s 148 3,.s 148 3,.s 148 3,.s 148 3]⟩,
⟨3,3,7,29,[[.s 135,.s 135,.s 135,.s 135],[.s 137,.s 137,.s 137,.s 137],[.s 139,.s 139,.s 139,.s 139],[.s 145,.s 145,.s 145,.s 145],[.s 149,.s 149,.s 149,.s 149],[.s 157,.s 157,.s 157,.s 157]],[.s 135 5,.s 135 5,.s 135 5,.s 135 5]⟩,
⟨3,3,8,31,[[.s 136,.s 136,.s 136,.s 136],[.s 138,.s 138,.s 138,.s 138],[.s 139,.s 139,.s 139,.s 139],[.s 146,.s 146,.s 146,.s 146],[.s 149,.s 149,.s 149,.s 149],[.s 158,.s 158,.s 158,.s 158]],[.s 139 4,.s 139 4,.s 139 4,.s 139 4]⟩,
⟨3,3,9,30,[[.s 139,.s 139,.s 139,.s 139],[.s 147,.s 147,.s 147,.s 147],[.s 148,.s 148,.s 148,.s 148],[.s 157,.s 157,.s 157,.s 157],[.s 158,.s 158,.s 158,.s 158],[.s 159,.s 159,.s 159,.s 159]],[.s 147 4,.s 147 4,.s 147 4,.s 147 4]⟩,
⟨4,3,0,26,[[.g 25 84,.f ⟨25,84,1,0,1,0,0,0,0⟩,.s 84,.s 84],[.s 140,.s 140,.s 140,.s 140],[.g 25 94,.f ⟨25,94,1,0,1,0,0,0,0⟩,.s 104,.s 104],[.s 152,.s 152,.s 152,.s 152],[.g 25 110,.f ⟨25,110,1,0,1,0,0,0,0⟩,.s 120,.s 120]],[.f ⟨25,84,0,0,0,0,0,0,5⟩,.f ⟨25,84,1,0,1,0,0,0,5⟩,.s 84 5,.s 84 5]⟩,
⟨4,3,1,34,[[.s 141,.s 141,.s 141,.s 141],[.s 144,.s 144,.s 144,.s 144],[.s 153,.s 153,.s 153,.s 153],[.s 154,.s 154,.s 154,.s 154],[.g 25 111,.f ⟨25,111,1,0,1,0,0,0,0⟩,.s 121,.s 121]],[.s 153 2,.s 153 2,.s 153 2,.s 153 2]⟩,
⟨4,3,2,27,[[.s 142,.s 142,.s 142,.s 142],[.s 145,.s 145,.s 145,.s 145],[.s 150,.s 150,.s 150,.s 150],[.s 155,.s 155,.s 155,.s 155],[.g 25 112,.f ⟨25,112,1,0,1,0,0,0,0⟩,.s 122,.s 122]],[.s 150 3,.s 150 3,.s 150 3,.s 150 3]⟩,
⟨4,3,3,33,[[.s 143,.s 143,.s 143,.s 143],[.s 146,.s 146,.s 146,.s 146],[.s 151,.s 151,.s 151,.s 151],[.s 156,.s 156,.s 156,.s 156],[.g 25 113,.f ⟨25,113,1,0,1,0,0,0,0⟩,.s 123,.s 123]],[.s 146 3,.s 146 3,.s 146 3,.s 146 3]⟩,
⟨4,3,4,35,[[.s 144,.s 144,.s 144,.s 144],[.s 151,.s 151,.s 151,.s 151],[.s 20,.s 20,.s 20,.s 20],[.g 25 111,.f ⟨25,111,1,0,1,0,0,0,0⟩,.s 121,.s 121],[.g 25 114,.f ⟨25,114,1,0,1,0,0,0,0⟩,.s 124,.s 124],[.s 30,.s 30,.s 30,.s 30]],[.s 151 3,.s 151 3,.s 151 3,.s 151 3]⟩,
⟨4,3,5,28,[[.s 145,.s 145,.s 145,.s 145],[.s 152,.s 152,.s 152,.s 152],[.s 157,.s 157,.s 157,.s 157],[.g 25 112,.f ⟨25,112,1,0,1,0,0,0,0⟩,.s 122,.s 122],[.g 25 115,.f ⟨25,115,1,0,1,0,0,0,0⟩,.s 125,.s 125],[.g 25 117,.f ⟨25,117,1,0,1,0,0,0,0⟩,.s 127,.s 127]],[.s 152 3,.s 152 3,.s 152 3,.s 152 3]⟩,
⟨4,3,6,32,[[.s 146,.s 146,.s 146,.s 146],[.s 153,.s 153,.s 153,.s 153],[.s 158,.s 158,.s 158,.s 158],[.g 25 113,.f ⟨25,113,1,0,1,0,0,0,0⟩,.s 123,.s 123],[.g 25 116,.f ⟨25,116,1,0,1,0,0,0,0⟩,.s 126,.s 126],[.g 25 118,.f ⟨25,118,1,0,1,0,0,0,0⟩,.s 128,.s 128]],[.s 158 3,.s 158 3,.s 158 3,.s 158 3]⟩,
⟨4,3,7,29,[[.s 145,.s 145,.s 145,.s 145],[.s 147,.s 147,.s 147,.s 147],[.s 149,.s 149,.s 149,.s 149],[.s 155,.s 155,.s 155,.s 155],[.s 159,.s 159,.s 159,.s 159],[.g 25 117,.f ⟨25,117,1,0,1,0,0,0,0⟩,.s 127,.s 127]],[.s 145 5,.s 145 5,.s 145 5,.s 145 5]⟩,
⟨4,3,8,31,[[.s 146,.s 146,.s 146,.s 146],[.s 148,.s 148,.s 148,.s 148],[.s 149,.s 149,.s 149,.s 149],[.s 156,.s 156,.s 156,.s 156],[.s 159,.s 159,.s 159,.s 159],[.g 25 118,.f ⟨25,118,1,0,1,0,0,0,0⟩,.s 128,.s 128]],[.s 149 4,.s 149 4,.s 149 4,.s 149 4]⟩,
⟨4,3,9,30,[[.s 149,.s 149,.s 149,.s 149],[.s 157,.s 157,.s 157,.s 157],[.s 158,.s 158,.s 158,.s 158],[.g 25 117,.f ⟨25,117,1,0,1,0,0,0,0⟩,.s 127,.s 127],[.g 25 118,.f ⟨25,118,1,0,1,0,0,0,0⟩,.s 128,.s 128],[.g 25 119,.f ⟨25,119,1,0,1,0,0,0,0⟩,.s 129,.s 129]],[.s 157 4,.s 157 4,.s 157 4,.s 157 4]⟩]⟩,
⟨0,0,0,0,0,[(0,5,1),(-1,-4,1),(0,-5,-5),(1,4,-1)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-5,1,0,9,[[.g 11 44],[.g 30 40],[.g 10 4],[.s 2],[.g 8 0]],[.f ⟨10,4,0,0,0,0,0,0,2⟩]⟩,
⟨-5,1,1,14,[[.g 30 41],[.g 30 44],[.s 3],[.s 4],[.g 8 1]],[.s 3 2]⟩,
⟨-5,1,2,10,[[.g 30 42],[.g 30 45],[.s 0],[.s 5],[.g 8 2]],[.s 0 3]⟩,
⟨-5,1,3,13,[[.g 30 43],[.g 30 46],[.s 1],[.s 6],[.g 8 3]],[.s 6 1]⟩,
⟨-5,1,4,15,[[.g 30 44],[.s 1],[.g 27 10],[.g 8 1],[.g 8 4],[.g 27 20]],[.s 1 3]⟩,
⟨-5,1,5,10,[[.g 30 45],[.s 2],[.s 7],[.g 8 2],[.g 8 5],[.g 8 7]],[.f ⟨8,2,0,0,0,0,0,0,1⟩]⟩,
⟨-5,1,6,12,[[.g 30 46],[.s 3],[.s 8],[.g 8 3],[.g 8 6],[.g 8 8]],[.g 8 8]⟩,
⟨-5,1,7,11,[[.g 30 45],[.g 30 47],[.g 30 49],[.s 5],[.s 9],[.g 8 7]],[.s 5 2]⟩,
⟨-5,1,8,12,[[.g 30 46],[.g 30 48],[.g 30 49],[.s 6],[.s 9],[.g 8 8]],[.s 9 2]⟩,
⟨-5,1,9,11,[[.g 30 49],[.s 7],[.s 8],[.g 8 7],[.g 8 8],[.g 8 9]],[.f ⟨8,7,0,0,0,0,0,0,2⟩]⟩]⟩,
⟨1,-4,1,0,0,[(0,5,6),(-1,-4,1),(1,4,-1)],0,5,6,5,0,0,0,0,10,0,0,0,
[⟨-9,2,0,19,[[.g 30 4,.f ⟨31,4,1,0,0,0,0,0,0⟩],[.g 31 40,.f ⟨31,40,1,0,1,0,0,0,0⟩],[.g 30 14,.f ⟨31,14,1,0,0,0,0,0,0⟩],[.s 2,.s 2],[.g 9 0,.f ⟨9,0,1,0,1,0,0,0,0⟩]],[.f ⟨30,14,0,0,0,0,0,0,2⟩,.f ⟨31,14,1,0,0,0,0,0,2⟩]⟩,
⟨-9,2,1,24,[[.g 31 41,.f ⟨31,41,1,0,1,0,0,0,0⟩],[.g 31 44,.f ⟨31,44,1,0,1,0,0,0,0⟩],[.s 3,.s 3],[.s 4,.s 4],[.g 9 1,.f ⟨9,1,1,0,1,0,0,0,0⟩]],[.s 3 2,.s 3 2]⟩,
⟨-9,2,2,20,[[.g 31 42,.f ⟨31,42,1,0,1,0,0,0,0⟩],[.g 31 45,.f ⟨31,45,1,0,1,0,0,0,0⟩],[.s 0,.s 0],[.s 5,.s 5],[.g 9 2,.f ⟨9,2,1,0,1,0,0,0,0⟩]],[.s 0 3,.s 0 3]⟩,
⟨-9,2,3,23,[[.g 31 43,.f ⟨31,43,1,0,1,0,0,0,0⟩],[.g 31 46,.f ⟨31,46,1,0,1,0,0,0,0⟩],[.s 1,.s 1],[.s 6,.s 6],[.g 9 3,.f ⟨9,3,1,0,1,0,0,0,0⟩]],[.s 6 1,.s 6 1]⟩,
⟨-9,2,4,25,[[.g 31 44,.f ⟨31,44,1,0,1,0,0,0,0⟩],[.s 1,.s 1],[.f ⟨27,10,0,0,0,0,0,1,0⟩,.f ⟨27,10,0,0,0,1,0,2,0⟩],[.g 9 1,.f ⟨9,1,1,0,1,0,0,0,0⟩],[.g 9 4,.f ⟨9,4,1,0,1,0,0,0,0⟩],[.f ⟨27,20,0,0,0,0,0,1,0⟩,.f ⟨27,20,0,0,0,1,0,2,0⟩]],[.s 1 3,.s 1 3]⟩,
⟨-9,2,5,20,[[.g 31 45,.f ⟨31,45,1,0,1,0,0,0,0⟩],[.s 2,.s 2],[.s 7,.s 7],[.g 9 2,.f ⟨9,2,1,0,1,0,0,0,0⟩],[.g 9 5,.f ⟨9,5,1,0,1,0,0,0,0⟩],[.g 9 7,.f ⟨9,7,1,0,1,0,0,0,0⟩]],[.f ⟨9,2,0,0,0,0,0,0,1⟩,.f ⟨9,2,1,0,1,0,0,0,1⟩]⟩,
⟨-9,2,6,22,[[.g 31 46,.f ⟨31,46,1,0,1,0,0,0,0⟩],[.s 3,.s 3],[.s 8,.s 8],[.g 9 3,.f ⟨9,3,1,0,1,0,0,0,0⟩],[.g 9 6,.f ⟨9,6,1,0,1,0,0,0,0⟩],[.g 9 8,.f ⟨9,8,1,0,1,0,0,0,0⟩]],[.g 9 8,.f ⟨9,8,1,0,1,0,0,0,0⟩]⟩,
⟨-9,2,7,21,[[.g 31 45,.f ⟨31,45,1,0,1,0,0,0,0⟩],[.g 31 47,.f ⟨31,47,1,0,1,0,0,0,0⟩],[.g 31 49,.f ⟨31,49,1,0,1,0,0,0,0⟩],[.s 5,.s 5],[.s 9,.s 9],[.g 9 7,.f ⟨9,7,1,0,1,0,0,0,0⟩]],[.s 5 2,.s 5 2]⟩,
⟨-9,2,8,22,[[.g 31 46,.f ⟨31,46,1,0,1,0,0,0,0⟩],[.g 31 48,.f ⟨31,48,1,0,1,0,0,0,0⟩],[.g 31 49,.f ⟨31,49,1,0,1,0,0,0,0⟩],[.s 6,.s 6],[.s 9,.s 9],[.g 9 8,.f ⟨9,8,1,0,1,0,0,0,0⟩]],[.s 9 2,.s 9 2]⟩,
⟨-9,2,9,21,[[.g 31 49,.f ⟨31,49,1,0,1,0,0,0,0⟩],[.s 7,.s 7],[.s 8,.s 8],[.g 9 7,.f ⟨9,7,1,0,1,0,0,0,0⟩],[.g 9 8,.f ⟨9,8,1,0,1,0,0,0,0⟩],[.g 9 9,.f ⟨9,9,1,0,1,0,0,0,0⟩]],[.f ⟨9,7,0,0,0,0,0,0,2⟩,.f ⟨9,7,1,0,1,0,0,0,2⟩]⟩]⟩,
⟨1,-5,0,0,0,[(-1,-4,2),(0,5,1),(0,-5,-5)],-1,-4,2,5,0,0,0,0,5,0,0,0,
[⟨-10,1,0,14,[[.f ⟨11,44,0,0,1,0,0,0,0⟩,.f ⟨11,44,1,0,2,0,0,0,0⟩],[.s 40,.s 40],[.g 11 4,.f ⟨11,4,1,0,1,0,0,0,0⟩],[.s 2,.s 2],[.s 10,.s 10]],[.f ⟨11,4,0,0,0,0,0,0,2⟩,.f ⟨11,4,1,0,1,0,0,0,2⟩]⟩,
⟨-10,1,1,19,[[.s 41,.s 41],[.s 44,.s 44],[.s 3,.s 3],[.s 4,.s 4],[.s 11,.s 11]],[.s 3 2,.s 3 2]⟩,
⟨-10,1,2,15,[[.s 42,.s 42],[.s 45,.s 45],[.s 0,.s 0],[.s 5,.s 5],[.s 12,.s 12]],[.s 0 3,.s 0 3]⟩,
⟨-10,1,3,18,[[.s 43,.s 43],[.s 46,.s 46],[.s 1,.s 1],[.s 6,.s 6],[.s 13,.s 13]],[.s 6 1,.s 6 1]⟩,
⟨-10,1,4,19,[[.s 44,.s 44],[.s 1,.s 1],[.g 31 40,.f ⟨31,40,0,0,0,1,0,1,0⟩],[.s 11,.s 11],[.s 14,.s 14],[.g 29 0,.f ⟨31,0,0,0,0,1,0,0,0⟩]],[.s 11 1,.s 11 1]⟩,
⟨-10,1,5,15,[[.s 45,.s 45],[.s 2,.s 2],[.s 7,.s 7],[.s 12,.s 12],[.s 15,.s 15],[.s 17,.s 17]],[.s 12 1,.s 12 1]⟩,
⟨-10,1,6,17,[[.s 46,.s 46],[.s 3,.s 3],[.s 8,.s 8],[.s 13,.s 13],[.s 16,.s 16],[.s 18,.s 18]],[.s 16,.s 16]⟩,
⟨-10,1,7,16,[[.s 45,.s 45],[.s 47,.s 47],[.s 49,.s 49],[.s 5,.s 5],[.s 9,.s 9],[.s 17,.s 17]],[.s 5 2,.s 5 2]⟩,
⟨-10,1,8,17,[[.s 46,.s 46],[.s 48,.s 48],[.s 49,.s 49],[.s 6,.s 6],[.s 9,.s 9],[.s 18,.s 18]],[.s 9 2,.s 9 2]⟩,
⟨-10,1,9,16,[[.s 49,.s 49],[.s 7,.s 7],[.s 8,.s 8],[.s 17,.s 17],[.s 18,.s 18],[.s 19,.s 19]],[.s 17 2,.s 17 2]⟩,
⟨-9,1,0,13,[[.g 11 4,.f ⟨11,4,1,0,1,0,0,0,0⟩],[.s 0,.s 0],[.g 11 14,.f ⟨11,14,1,0,1,0,0,0,0⟩],[.s 12,.s 12],[.s 20,.s 20]],[.f ⟨11,14,0,0,0,0,0,0,2⟩,.f ⟨11,14,1,0,1,0,0,0,2⟩]⟩,
⟨-9,1,1,18,[[.s 1,.s 1],[.s 4,.s 4],[.s 13,.s 13],[.s 14,.s 14],[.s 21,.s 21]],[.s 13 2,.s 13 2]⟩,
⟨-9,1,2,14,[[.s 2,.s 2],[.s 5,.s 5],[.s 10,.s 10],[.s 15,.s 15],[.s 22,.s 22]],[.s 10 3,.s 10 3]⟩,
⟨-9,1,3,17,[[.s 3,.s 3],[.s 6,.s 6],[.s 11,.s 11],[.s 16,.s 16],[.s 23,.s 23]],[.s 16 1,.s 16 1]⟩,
⟨-9,1,4,18,[[.s 4,.s 4],[.s 11,.s 11],[.g 29 0,.f ⟨31,0,0,0,0,1,0,0,0⟩],[.s 21,.s 21],[.s 24,.s 24],[.g 9 0,.f ⟨31,10,0,0,0,1,0,0,0⟩]],[.s 21 1,.s 21 1]⟩,
⟨-9,1,5,14,[[.s 5,.s 5],[.s 12,.s 12],[.s 17,.s 17],[.s 22,.s 22],[.s 25,.s 25],[.s 27,.s 27]],[.s 22 1,.s 22 1]⟩,
⟨-9,1,6,16,[[.s 6,.s 6],[.s 13,.s 13],[.s 18,.s 18],[.s 23,.s 23],[.s 26,.s 26],[.s 28,.s 28]],[.s 26,.s 26]⟩,
⟨-9,1,7,15,[[.s 5,.s 5],[.s 7,.s 7],[.s 9,.s 9],[.s 15,.s 15],[.s 19,.s 19],[.s 27,.s 27]],[.s 15 2,.s 15 2]⟩,
⟨-9,1,8,16,[[.s 6,.s 6],[.s 8,.s 8],[.s 9,.s 9],[.s 16,.s 16],[.s 19,.s 19],[.s 28,.s 28]],[.s 19 2,.s 19 2]⟩,
⟨-9,1,9,15,[[.s 9,.s 9],[.s 17,.s 17],[.s 18,.s 18],[.s 27,.s 27],[.s 28,.s 28],[.s 29,.s 29]],[.s 27 2,.s 27 2]⟩,
⟨-8,1,0,12,[[.g 11 14,.f ⟨11,14,1,0,1,0,0,0,0⟩],[.s 10,.s 10],[.g 11 24,.f ⟨11,24,1,0,1,0,0,0,0⟩],[.s 22,.s 22],[.s 30,.s 30]],[.f ⟨11,24,0,0,0,0,0,0,2⟩,.f ⟨11,24,1,0,1,0,0,0,2⟩]⟩,
⟨-8,1,1,17,[[.s 11,.s 11],[.s 14,.s 14],[.s 23,.s 23],[.s 24,.s 24],[.s 31,.s 31]],[.s 23 2,.s 23 2]⟩,
⟨-8,1,2,13,[[.s 12,.s 12],[.s 15,.s 15],[.s 20,.s 20],[.s 25,.s 25],[.s 32,.s 32]],[.s 20 3,.s 20 3]⟩,
⟨-8,1,3,16,[[.s 13,.s 13],[.s 16,.s 16],[.s 21,.s 21],[.s 26,.s 26],[.s 33,.s 33]],[.s 26 1,.s 26 1]⟩,
⟨-8,1,4,17,[[.s 14,.s 14],[.s 21,.s 21],[.g 9 0,.f ⟨31,10,0,0,0,1,0,0,0⟩],[.s 31,.s 31],[.s 34,.s 34],[.g 26 0,.f ⟨31,20,0,0,0,1,0,0,0⟩]],[.s 31 1,.s 31 1]⟩,
⟨-8,1,5,13,[[.s 15,.s 15],[.s 22,.s 22],[.s 27,.s 27],[.s 32,.s 32],[.s 35,.s 35],[.s 37,.s 37]],[.s 32 1,.s 32 1]⟩,
⟨-8,1,6,15,[[.s 16,.s 16],[.s 23,.s 23],[.s 28,.s 28],[.s 33,.s 33],[.s 36,.s 36],[.s 38,.s 38]],[.s 36,.s 36]⟩,
⟨-8,1,7,14,[[.s 15,.s 15],[.s 17,.s 17],[.s 19,.s 19],[.s 25,.s 25],[.s 29,.s 29],[.s 37,.s 37]],[.s 25 2,.s 25 2]⟩,
⟨-8,1,8,15,[[.s 16,.s 16],[.s 18,.s 18],[.s 19,.s 19],[.s 26,.s 26],[.s 29,.s 29],[.s 38,.s 38]],[.s 29 2,.s 29 2]⟩,
⟨-8,1,9,14,[[.s 19,.s 19],[.s 27,.s 27],[.s 28,.s 28],[.s 37,.s 37],[.s 38,.s 38],[.s 39,.s 39]],[.s 37 2,.s 37 2]⟩,
⟨-7,1,0,11,[[.g 11 24,.f ⟨11,24,1,0,1,0,0,0,0⟩],[.s 20,.s 20],[.g 11 34,.f ⟨11,34,1,0,1,0,0,0,0⟩],[.s 32,.s 32],[.s 40,.s 40]],[.f ⟨11,34,0,0,0,0,0,0,2⟩,.f ⟨11,34,1,0,1,0,0,0,2⟩]⟩,
⟨-7,1,1,16,[[.s 21,.s 21],[.s 24,.s 24],[.s 33,.s 33],[.s 34,.s 34],[.s 41,.s 41]],[.s 33 2,.s 33 2]⟩,
⟨-7,1,2,12,[[.s 22,.s 22],[.s 25,.s 25],[.s 30,.s 30],[.s 35,.s 35],[.s 42,.s 42]],[.s 30 3,.s 30 3]⟩,
⟨-7,1,3,15,[[.s 23,.s 23],[.s 26,.s 26],[.s 31,.s 31],[.s 36,.s 36],[.s 43,.s 43]],[.s 36 1,.s 36 1]⟩,
⟨-7,1,4,16,[[.s 24,.s 24],[.s 31,.s 31],[.g 26 0,.f ⟨31,20,0,0,0,1,0,0,0⟩],[.s 41,.s 41],[.s 44,.s 44],[.g 27 0,.f ⟨31,30,0,0,0,1,0,0,0⟩]],[.s 41 1,.s 41 1]⟩,
⟨-7,1,5,12,[[.s 25,.s 25],[.s 32,.s 32],[.s 37,.s 37],[.s 42,.s 42],[.s 45,.s 45],[.s 47,.s 47]],[.s 42 1,.s 42 1]⟩,
⟨-7,1,6,14,[[.s 26,.s 26],[.s 33,.s 33],[.s 38,.s 38],[.s 43,.s 43],[.s 46,.s 46],[.s 48,.s 48]],[.s 46,.s 46]⟩,
⟨-7,1,7,13,[[.s 25,.s 25],[.s 27,.s 27],[.s 29,.s 29],[.s 35,.s 35],[.s 39,.s 39],[.s 47,.s 47]],[.s 35 2,.s 35 2]⟩,
⟨-7,1,8,14,[[.s 26,.s 26],[.s 28,.s 28],[.s 29,.s 29],[.s 36,.s 36],[.s 39,.s 39],[.s 48,.s 48]],[.s 39 2,.s 39 2]⟩,
⟨-7,1,9,13,[[.s 29,.s 29],[.s 37,.s 37],[.s 38,.s 38],[.s 47,.s 47],[.s 48,.s 48],[.s 49,.s 49]],[.s 47 2,.s 47 2]⟩,
⟨-6,1,0,10,[[.g 11 34,.f ⟨11,34,1,0,1,0,0,0,0⟩],[.s 30,.s 30],[.g 11 44,.f ⟨11,44,1,0,1,0,0,0,0⟩],[.s 42,.s 42],[.g 28 0,.s 0]],[.f ⟨11,44,0,0,0,0,0,0,2⟩,.f ⟨11,44,1,0,1,0,0,0,2⟩]⟩,
⟨-6,1,1,15,[[.s 31,.s 31],[.s 34,.s 34],[.s 43,.s 43],[.s 44,.s 44],[.g 28 1,.s 1]],[.s 43 2,.s 43 2]⟩,
⟨-6,1,2,11,[[.s 32,.s 32],[.s 35,.s 35],[.s 40,.s 40],[.s 45,.s 45],[.g 28 2,.s 2]],[.s 40 3,.s 40 3]⟩,
⟨-6,1,3,14,[[.s 33,.s 33],[.s 36,.s 36],[.s 41,.s 41],[.s 46,.s 46],[.g 28 3,.s 3]],[.s 46 1,.s 46 1]⟩,
⟨-6,1,4,15,[[.s 34,.s 34],[.s 41,.s 41],[.g 27 0,.f ⟨31,30,0,0,0,1,0,0,0⟩],[.g 28 1,.s 1],[.g 28 4,.s 4],[.g 27 10,.f ⟨31,40,0,0,0,1,0,0,0⟩]],[.f ⟨28,1,0,0,0,0,0,0,1⟩,.s 1 1]⟩,
⟨-6,1,5,11,[[.s 35,.s 35],[.s 42,.s 42],[.s 47,.s 47],[.g 28 2,.s 2],[.g 28 5,.s 5],[.g 28 7,.s 7]],[.f ⟨28,2,0,0,0,0,0,0,1⟩,.s 2 1]⟩,
⟨-6,1,6,13,[[.s 36,.s 36],[.s 43,.s 43],[.s 48,.s 48],[.g 28 3,.s 3],[.g 28 6,.s 6],[.g 28 8,.s 8]],[.g 28 6,.s 6]⟩,
⟨-6,1,7,12,[[.s 35,.s 35],[.s 37,.s 37],[.s 39,.s 39],[.s 45,.s 45],[.s 49,.s 49],[.g 28 7,.s 7]],[.s 45 2,.s 45 2]⟩,
⟨-6,1,8,13,[[.s 36,.s 36],[.s 38,.s 38],[.s 39,.s 39],[.s 46,.s 46],[.s 49,.s 49],[.g 28 8,.s 8]],[.s 49 2,.s 49 2]⟩,
⟨-6,1,9,12,[[.s 39,.s 39],[.s 47,.s 47],[.s 48,.s 48],[.g 28 7,.s 7],[.g 28 8,.s 8],[.g 28 9,.s 9]],[.f ⟨28,7,0,0,0,0,0,0,2⟩,.s 7 2]⟩]⟩,
⟨2,-4,1,-5,0,[(0,5,6),(-1,-4,2)],0,5,6,5,-1,-4,2,5,10,5,1,2,
[⟨-14,2,0,24,[[.f ⟨30,4,0,0,1,0,0,0,0⟩,.s 4,.f ⟨30,4,0,1,2,0,0,0,0⟩,.s 4],[.s 40,.s 40,.s 40,.s 40],[.f ⟨30,14,0,0,1,0,0,0,0⟩,.s 14,.f ⟨30,14,0,1,2,0,0,0,0⟩,.s 14],[.s 2,.s 2,.s 2,.s 2],[.s 10,.s 10,.s 10,.s 10]],[.f ⟨30,14,0,0,1,0,0,0,2⟩,.s 14 2,.f ⟨30,14,0,1,2,0,0,0,2⟩,.s 14 2]⟩,
⟨-14,2,1,29,[[.s 41,.s 41,.s 41,.s 41],[.s 44,.s 44,.s 44,.s 44],[.s 3,.s 3,.s 3,.s 3],[.s 4,.s 4,.s 4,.s 4],[.s 11,.s 11,.s 11,.s 11]],[.s 3 2,.s 3 2,.s 3 2,.s 3 2]⟩,
⟨-14,2,2,25,[[.s 42,.s 42,.s 42,.s 42],[.s 45,.s 45,.s 45,.s 45],[.s 0,.s 0,.s 0,.s 0],[.s 5,.s 5,.s 5,.s 5],[.s 12,.s 12,.s 12,.s 12]],[.s 0 3,.s 0 3,.s 0 3,.s 0 3]⟩,
⟨-14,2,3,28,[[.s 43,.s 43,.s 43,.s 43],[.s 46,.s 46,.s 46,.s 46],[.s 1,.s 1,.s 1,.s 1],[.s 6,.s 6,.s 6,.s 6],[.s 13,.s 13,.s 13,.s 13]],[.s 6 1,.s 6 1,.s 6 1,.s 6 1]⟩,
⟨-14,2,4,29,[[.s 44,.s 44,.s 44,.s 44],[.s 1,.s 1,.s 1,.s 1],[.s 40,.s 40,.s 40,.s 40],[.s 11,.s 11,.s 11,.s 11],[.s 14,.s 14,.s 14,.s 14],[.f ⟨29,0,0,0,1,0,0,0,0⟩,.f ⟨29,0,1,0,2,0,0,0,0⟩,.s 0,.s 0]],[.s 11 1,.s 11 1,.s 11 1,.s 11 1]⟩,
⟨-14,2,5,25,[[.s 45,.s 45,.s 45,.s 45],[.s 2,.s 2,.s 2,.s 2],[.s 7,.s 7,.s 7,.s 7],[.s 12,.s 12,.s 12,.s 12],[.s 15,.s 15,.s 15,.s 15],[.s 17,.s 17,.s 17,.s 17]],[.s 12 1,.s 12 1,.s 12 1,.s 12 1]⟩,
⟨-14,2,6,27,[[.s 46,.s 46,.s 46,.s 46],[.s 3,.s 3,.s 3,.s 3],[.s 8,.s 8,.s 8,.s 8],[.s 13,.s 13,.s 13,.s 13],[.s 16,.s 16,.s 16,.s 16],[.s 18,.s 18,.s 18,.s 18]],[.s 16,.s 16,.s 16,.s 16]⟩,
⟨-14,2,7,26,[[.s 45,.s 45,.s 45,.s 45],[.s 47,.s 47,.s 47,.s 47],[.s 49,.s 49,.s 49,.s 49],[.s 5,.s 5,.s 5,.s 5],[.s 9,.s 9,.s 9,.s 9],[.s 17,.s 17,.s 17,.s 17]],[.s 5 2,.s 5 2,.s 5 2,.s 5 2]⟩,
⟨-14,2,8,27,[[.s 46,.s 46,.s 46,.s 46],[.s 48,.s 48,.s 48,.s 48],[.s 49,.s 49,.s 49,.s 49],[.s 6,.s 6,.s 6,.s 6],[.s 9,.s 9,.s 9,.s 9],[.s 18,.s 18,.s 18,.s 18]],[.s 9 2,.s 9 2,.s 9 2,.s 9 2]⟩,
⟨-14,2,9,26,[[.s 49,.s 49,.s 49,.s 49],[.s 7,.s 7,.s 7,.s 7],[.s 8,.s 8,.s 8,.s 8],[.s 17,.s 17,.s 17,.s 17],[.s 18,.s 18,.s 18,.s 18],[.s 19,.s 19,.s 19,.s 19]],[.s 17 2,.s 17 2,.s 17 2,.s 17 2]⟩,
⟨-13,2,0,23,[[.f ⟨30,14,0,0,1,0,0,0,0⟩,.s 14,.f ⟨30,14,0,1,2,0,0,0,0⟩,.s 14],[.s 0,.s 0,.s 0,.s 0],[.f ⟨30,24,0,0,1,0,0,0,0⟩,.s 24,.f ⟨30,24,0,1,2,0,0,0,0⟩,.s 24],[.s 12,.s 12,.s 12,.s 12],[.s 20,.s 20,.s 20,.s 20]],[.f ⟨30,24,0,0,1,0,0,0,2⟩,.s 24 2,.f ⟨30,24,0,1,2,0,0,0,2⟩,.s 24 2]⟩,
⟨-13,2,1,28,[[.s 1,.s 1,.s 1,.s 1],[.s 4,.s 4,.s 4,.s 4],[.s 13,.s 13,.s 13,.s 13],[.s 14,.s 14,.s 14,.s 14],[.s 21,.s 21,.s 21,.s 21]],[.s 13 2,.s 13 2,.s 13 2,.s 13 2]⟩,
⟨-13,2,2,24,[[.s 2,.s 2,.s 2,.s 2],[.s 5,.s 5,.s 5,.s 5],[.s 10,.s 10,.s 10,.s 10],[.s 15,.s 15,.s 15,.s 15],[.s 22,.s 22,.s 22,.s 22]],[.s 10 3,.s 10 3,.s 10 3,.s 10 3]⟩,
⟨-13,2,3,27,[[.s 3,.s 3,.s 3,.s 3],[.s 6,.s 6,.s 6,.s 6],[.s 11,.s 11,.s 11,.s 11],[.s 16,.s 16,.s 16,.s 16],[.s 23,.s 23,.s 23,.s 23]],[.s 16 1,.s 16 1,.s 16 1,.s 16 1]⟩,
⟨-13,2,4,28,[[.s 4,.s 4,.s 4,.s 4],[.s 11,.s 11,.s 11,.s 11],[.f ⟨29,0,0,0,1,0,0,0,0⟩,.f ⟨29,0,1,0,2,0,0,0,0⟩,.s 0,.s 0],[.s 21,.s 21,.s 21,.s 21],[.s 24,.s 24,.s 24,.s 24],[.f ⟨9,0,0,0,1,0,0,0,0⟩,.f ⟨9,0,1,0,2,0,0,0,0⟩,.s 10,.s 10]],[.s 21 1,.s 21 1,.s 21 1,.s 21 1]⟩,
⟨-13,2,5,24,[[.s 5,.s 5,.s 5,.s 5],[.s 12,.s 12,.s 12,.s 12],[.s 17,.s 17,.s 17,.s 17],[.s 22,.s 22,.s 22,.s 22],[.s 25,.s 25,.s 25,.s 25],[.s 27,.s 27,.s 27,.s 27]],[.s 22 1,.s 22 1,.s 22 1,.s 22 1]⟩,
⟨-13,2,6,26,[[.s 6,.s 6,.s 6,.s 6],[.s 13,.s 13,.s 13,.s 13],[.s 18,.s 18,.s 18,.s 18],[.s 23,.s 23,.s 23,.s 23],[.s 26,.s 26,.s 26,.s 26],[.s 28,.s 28,.s 28,.s 28]],[.s 26,.s 26,.s 26,.s 26]⟩,
⟨-13,2,7,25,[[.s 5,.s 5,.s 5,.s 5],[.s 7,.s 7,.s 7,.s 7],[.s 9,.s 9,.s 9,.s 9],[.s 15,.s 15,.s 15,.s 15],[.s 19,.s 19,.s 19,.s 19],[.s 27,.s 27,.s 27,.s 27]],[.s 15 2,.s 15 2,.s 15 2,.s 15 2]⟩,
⟨-13,2,8,26,[[.s 6,.s 6,.s 6,.s 6],[.s 8,.s 8,.s 8,.s 8],[.s 9,.s 9,.s 9,.s 9],[.s 16,.s 16,.s 16,.s 16],[.s 19,.s 19,.s 19,.s 19],[.s 28,.s 28,.s 28,.s 28]],[.s 19 2,.s 19 2,.s 19 2,.s 19 2]⟩,
⟨-13,2,9,25,[[.s 9,.s 9,.s 9,.s 9],[.s 17,.s 17,.s 17,.s 17],[.s 18,.s 18,.s 18,.s 18],[.s 27,.s 27,.s 27,.s 27],[.s 28,.s 28,.s 28,.s 28],[.s 29,.s 29,.s 29,.s 29]],[.s 27 2,.s 27 2,.s 27 2,.s 27 2]⟩,
⟨-12,2,0,22,[[.f ⟨30,24,0,0,1,0,0,0,0⟩,.s 24,.f ⟨30,24,0,1,2,0,0,0,0⟩,.s 24],[.s 10,.s 10,.s 10,.s 10],[.f ⟨30,34,0,0,1,0,0,0,0⟩,.s 34,.f ⟨30,34,0,1,2,0,0,0,0⟩,.s 34],[.s 22,.s 22,.s 22,.s 22],[.s 30,.s 30,.s 30,.s 30]],[.f ⟨30,34,0,0,1,0,0,0,2⟩,.s 34 2,.f ⟨30,34,0,1,2,0,0,0,2⟩,.s 34 2]⟩,
⟨-12,2,1,27,[[.s 11,.s 11,.s 11,.s 11],[.s 14,.s 14,.s 14,.s 14],[.s 23,.s 23,.s 23,.s 23],[.s 24,.s 24,.s 24,.s 24],[.s 31,.s 31,.s 31,.s 31]],[.s 23 2,.s 23 2,.s 23 2,.s 23 2]⟩,
⟨-12,2,2,23,[[.s 12,.s 12,.s 12,.s 12],[.s 15,.s 15,.s 15,.s 15],[.s 20,.s 20,.s 20,.s 20],[.s 25,.s 25,.s 25,.s 25],[.s 32,.s 32,.s 32,.s 32]],[.s 20 3,.s 20 3,.s 20 3,.s 20 3]⟩,
⟨-12,2,3,26,[[.s 13,.s 13,.s 13,.s 13],[.s 16,.s 16,.s 16,.s 16],[.s 21,.s 21,.s 21,.s 21],[.s 26,.s 26,.s 26,.s 26],[.s 33,.s 33,.s 33,.s 33]],[.s 26 1,.s 26 1,.s 26 1,.s 26 1]⟩,
⟨-12,2,4,27,[[.s 14,.s 14,.s 14,.s 14],[.s 21,.s 21,.s 21,.s 21],[.f ⟨9,0,0,0,1,0,0,0,0⟩,.f ⟨9,0,1,0,2,0,0,0,0⟩,.s 10,.s 10],[.s 31,.s 31,.s 31,.s 31],[.s 34,.s 34,.s 34,.s 34],[.f ⟨26,0,0,0,1,0,0,0,0⟩,.f ⟨26,0,1,0,2,0,0,0,0⟩,.s 20,.s 20]],[.s 31 1,.s 31 1,.s 31 1,.s 31 1]⟩,
⟨-12,2,5,23,[[.s 15,.s 15,.s 15,.s 15],[.s 22,.s 22,.s 22,.s 22],[.s 27,.s 27,.s 27,.s 27],[.s 32,.s 32,.s 32,.s 32],[.s 35,.s 35,.s 35,.s 35],[.s 37,.s 37,.s 37,.s 37]],[.s 32 1,.s 32 1,.s 32 1,.s 32 1]⟩,
⟨-12,2,6,25,[[.s 16,.s 16,.s 16,.s 16],[.s 23,.s 23,.s 23,.s 23],[.s 28,.s 28,.s 28,.s 28],[.s 33,.s 33,.s 33,.s 33],[.s 36,.s 36,.s 36,.s 36],[.s 38,.s 38,.s 38,.s 38]],[.s 36,.s 36,.s 36,.s 36]⟩,
⟨-12,2,7,24,[[.s 15,.s 15,.s 15,.s 15],[.s 17,.s 17,.s 17,.s 17],[.s 19,.s 19,.s 19,.s 19],[.s 25,.s 25,.s 25,.s 25],[.s 29,.s 29,.s 29,.s 29],[.s 37,.s 37,.s 37,.s 37]],[.s 25 2,.s 25 2,.s 25 2,.s 25 2]⟩,
⟨-12,2,8,25,[[.s 16,.s 16,.s 16,.s 16],[.s 18,.s 18,.s 18,.s 18],[.s 19,.s 19,.s 19,.s 19],[.s 26,.s 26,.s 26,.s 26],[.s 29,.s 29,.s 29,.s 29],[.s 38,.s 38,.s 38,.s 38]],[.s 29 2,.s 29 2,.s 29 2,.s 29 2]⟩,
⟨-12,2,9,24,[[.s 19,.s 19,.s 19,.s 19],[.s 27,.s 27,.s 27,.s 27],[.s 28,.s 28,.s 28,.s 28],[.s 37,.s 37,.s 37,.s 37],[.s 38,.s 38,.s 38,.s 38],[.s 39,.s 39,.s 39,.s 39]],[.s 37 2,.s 37 2,.s 37 2,.s 37 2]⟩,
⟨-11,2,0,21,[[.f ⟨30,34,0,0,1,0,0,0,0⟩,.s 34,.f ⟨30,34,0,1,2,0,0,0,0⟩,.s 34],[.s 20,.s 20,.s 20,.s 20],[.f ⟨30,44,0,0,1,0,0,0,0⟩,.s 44,.f ⟨30,44,0,1,2,0,0,0,0⟩,.s 44],[.s 32,.s 32,.s 32,.s 32],[.s 40,.s 40,.s 40,.s 40]],[.f ⟨30,44,0,0,1,0,0,0,2⟩,.s 44 2,.f ⟨30,44,0,1,2,0,0,0,2⟩,.s 44 2]⟩,
⟨-11,2,1,26,[[.s 21,.s 21,.s 21,.s 21],[.s 24,.s 24,.s 24,.s 24],[.s 33,.s 33,.s 33,.s 33],[.s 34,.s 34,.s 34,.s 34],[.s 41,.s 41,.s 41,.s 41]],[.s 33 2,.s 33 2,.s 33 2,.s 33 2]⟩,
⟨-11,2,2,22,[[.s 22,.s 22,.s 22,.s 22],[.s 25,.s 25,.s 25,.s 25],[.s 30,.s 30,.s 30,.s 30],[.s 35,.s 35,.s 35,.s 35],[.s 42,.s 42,.s 42,.s 42]],[.s 30 3,.s 30 3,.s 30 3,.s 30 3]⟩,
⟨-11,2,3,25,[[.s 23,.s 23,.s 23,.s 23],[.s 26,.s 26,.s 26,.s 26],[.s 31,.s 31,.s 31,.s 31],[.s 36,.s 36,.s 36,.s 36],[.s 43,.s 43,.s 43,.s 43]],[.s 36 1,.s 36 1,.s 36 1,.s 36 1]⟩,
⟨-11,2,4,26,[[.s 24,.s 24,.s 24,.s 24],[.s 31,.s 31,.s 31,.s 31],[.f ⟨26,0,0,0,1,0,0,0,0⟩,.f ⟨26,0,1,0,2,0,0,0,0⟩,.s 20,.s 20],[.s 41,.s 41,.s 41,.s 41],[.s 44,.s 44,.s 44,.s 44],[.f ⟨27,0,0,0,0,0,0,1,0⟩,.f ⟨27,0,0,0,0,1,0,2,0⟩,.s 30,.s 30]],[.s 41 1,.s 41 1,.s 41 1,.s 41 1]⟩,
⟨-11,2,5,22,[[.s 25,.s 25,.s 25,.s 25],[.s 32,.s 32,.s 32,.s 32],[.s 37,.s 37,.s 37,.s 37],[.s 42,.s 42,.s 42,.s 42],[.s 45,.s 45,.s 45,.s 45],[.s 47,.s 47,.s 47,.s 47]],[.s 42 1,.s 42 1,.s 42 1,.s 42 1]⟩,
⟨-11,2,6,24,[[.s 26,.s 26,.s 26,.s 26],[.s 33,.s 33,.s 33,.s 33],[.s 38,.s 38,.s 38,.s 38],[.s 43,.s 43,.s 43,.s 43],[.s 46,.s 46,.s 46,.s 46],[.s 48,.s 48,.s 48,.s 48]],[.s 46,.s 46,.s 46,.s 46]⟩,
⟨-11,2,7,23,[[.s 25,.s 25,.s 25,.s 25],[.s 27,.s 27,.s 27,.s 27],[.s 29,.s 29,.s 29,.s 29],[.s 35,.s 35,.s 35,.s 35],[.s 39,.s 39,.s 39,.s 39],[.s 47,.s 47,.s 47,.s 47]],[.s 35 2,.s 35 2,.s 35 2,.s 35 2]⟩,
⟨-11,2,8,24,[[.s 26,.s 26,.s 26,.s 26],[.s 28,.s 28,.s 28,.s 28],[.s 29,.s 29,.s 29,.s 29],[.s 36,.s 36,.s 36,.s 36],[.s 39,.s 39,.s 39,.s 39],[.s 48,.s 48,.s 48,.s 48]],[.s 39 2,.s 39 2,.s 39 2,.s 39 2]⟩,
⟨-11,2,9,23,[[.s 29,.s 29,.s 29,.s 29],[.s 37,.s 37,.s 37,.s 37],[.s 38,.s 38,.s 38,.s 38],[.s 47,.s 47,.s 47,.s 47],[.s 48,.s 48,.s 48,.s 48],[.s 49,.s 49,.s 49,.s 49]],[.s 47 2,.s 47 2,.s 47 2,.s 47 2]⟩,
⟨-10,2,0,20,[[.f ⟨30,44,0,0,1,0,0,0,0⟩,.s 44,.f ⟨30,44,0,1,2,0,0,0,0⟩,.s 44],[.s 30,.s 30,.s 30,.s 30],[.g 30 4,.s 4,.f ⟨30,4,0,1,1,0,0,0,0⟩,.s 4],[.s 42,.s 42,.s 42,.s 42],[.g 29 0,.f ⟨29,0,1,0,1,0,0,0,0⟩,.s 0,.s 0]],[.f ⟨30,4,0,0,0,0,0,0,2⟩,.s 4 2,.f ⟨30,4,0,1,1,0,0,0,2⟩,.s 4 2]⟩,
⟨-10,2,1,25,[[.s 31,.s 31,.s 31,.s 31],[.s 34,.s 34,.s 34,.s 34],[.s 43,.s 43,.s 43,.s 43],[.s 44,.s 44,.s 44,.s 44],[.g 29 1,.f ⟨29,1,1,0,1,0,0,0,0⟩,.s 1,.s 1]],[.s 43 2,.s 43 2,.s 43 2,.s 43 2]⟩,
⟨-10,2,2,21,[[.s 32,.s 32,.s 32,.s 32],[.s 35,.s 35,.s 35,.s 35],[.s 40,.s 40,.s 40,.s 40],[.s 45,.s 45,.s 45,.s 45],[.g 29 2,.f ⟨29,2,1,0,1,0,0,0,0⟩,.s 2,.s 2]],[.s 40 3,.s 40 3,.s 40 3,.s 40 3]⟩,
⟨-10,2,3,24,[[.s 33,.s 33,.s 33,.s 33],[.s 36,.s 36,.s 36,.s 36],[.s 41,.s 41,.s 41,.s 41],[.s 46,.s 46,.s 46,.s 46],[.g 29 3,.f ⟨29,3,1,0,1,0,0,0,0⟩,.s 3,.s 3]],[.s 46 1,.s 46 1,.s 46 1,.s 46 1]⟩,
⟨-10,2,4,25,[[.s 34,.s 34,.s 34,.s 34],[.s 41,.s 41,.s 41,.s 41],[.f ⟨27,0,0,0,0,0,0,1,0⟩,.f ⟨27,0,0,0,0,1,0,2,0⟩,.s 30,.s 30],[.g 29 1,.f ⟨29,1,1,0,1,0,0,0,0⟩,.s 1,.s 1],[.g 29 4,.f ⟨29,4,1,0,1,0,0,0,0⟩,.s 4,.s 4],[.f ⟨27,10,0,0,0,0,0,1,0⟩,.f ⟨27,10,0,0,0,1,0,2,0⟩,.s 40,.s 40]],[.f ⟨29,1,0,0,0,0,0,0,1⟩,.f ⟨29,1,1,0,1,0,0,0,1⟩,.s 1 1,.s 1 1]⟩,
⟨-10,2,5,21,[[.s 35,.s 35,.s 35,.s 35],[.s 42,.s 42,.s 42,.s 42],[.s 47,.s 47,.s 47,.s 47],[.g 29 2,.f ⟨29,2,1,0,1,0,0,0,0⟩,.s 2,.s 2],[.g 29 5,.f ⟨29,5,1,0,1,0,0,0,0⟩,.s 5,.s 5],[.g 29 7,.f ⟨29,7,1,0,1,0,0,0,0⟩,.s 7,.s 7]],[.f ⟨29,2,0,0,0,0,0,0,1⟩,.f ⟨29,2,1,0,1,0,0,0,1⟩,.s 2 1,.s 2 1]⟩,
⟨-10,2,6,23,[[.s 36,.s 36,.s 36,.s 36],[.s 43,.s 43,.s 43,.s 43],[.s 48,.s 48,.s 48,.s 48],[.g 29 3,.f ⟨29,3,1,0,1,0,0,0,0⟩,.s 3,.s 3],[.g 29 6,.f ⟨29,6,1,0,1,0,0,0,0⟩,.s 6,.s 6],[.g 29 8,.f ⟨29,8,1,0,1,0,0,0,0⟩,.s 8,.s 8]],[.g 29 6,.f ⟨29,6,1,0,1,0,0,0,0⟩,.s 6,.s 6]⟩,
⟨-10,2,7,22,[[.s 35,.s 35,.s 35,.s 35],[.s 37,.s 37,.s 37,.s 37],[.s 39,.s 39,.s 39,.s 39],[.s 45,.s 45,.s 45,.s 45],[.s 49,.s 49,.s 49,.s 49],[.g 29 7,.f ⟨29,7,1,0,1,0,0,0,0⟩,.s 7,.s 7]],[.s 45 2,.s 45 2,.s 45 2,.s 45 2]⟩,
⟨-10,2,8,23,[[.s 36,.s 36,.s 36,.s 36],[.s 38,.s 38,.s 38,.s 38],[.s 39,.s 39,.s 39,.s 39],[.s 46,.s 46,.s 46,.s 46],[.s 49,.s 49,.s 49,.s 49],[.g 29 8,.f ⟨29,8,1,0,1,0,0,0,0⟩,.s 8,.s 8]],[.s 49 2,.s 49 2,.s 49 2,.s 49 2]⟩,
⟨-10,2,9,22,[[.s 39,.s 39,.s 39,.s 39],[.s 47,.s 47,.s 47,.s 47],[.s 48,.s 48,.s 48,.s 48],[.g 29 7,.f ⟨29,7,1,0,1,0,0,0,0⟩,.s 7,.s 7],[.g 29 8,.f ⟨29,8,1,0,1,0,0,0,0⟩,.s 8,.s 8],[.g 29 9,.f ⟨29,9,1,0,1,0,0,0,0⟩,.s 9,.s 9]],[.f ⟨29,7,0,0,0,0,0,0,2⟩,.f ⟨29,7,1,0,1,0,0,0,2⟩,.s 7 2,.s 7 2]⟩]⟩,
⟨2,-5,0,-4,-1,[(-1,4,1),(0,-5,1)],-1,4,1,5,0,-5,1,5,5,10,2,1,
[⟨-9,-1,0,18,[[.s 34,.s 34,.s 34,.s 34],[.s 40,.s 40,.s 40,.s 40],[.s 44,.s 44,.s 44,.s 44],[.s 2,.s 2,.s 2,.s 2],[.s 10,.s 10,.s 10,.s 10]],[.s 2 2,.s 2 2,.s 2 2,.s 2 2]⟩,
⟨-9,-1,1,13,[[.s 41,.s 41,.s 41,.s 41],[.s 44,.s 44,.s 44,.s 44],[.s 3,.s 3,.s 3,.s 3],[.s 4,.s 4,.s 4,.s 4],[.s 11,.s 11,.s 11,.s 11]],[.s 4 1,.s 4 1,.s 4 1,.s 4 1]⟩,
⟨-9,-1,2,17,[[.s 42,.s 42,.s 42,.s 42],[.s 45,.s 45,.s 45,.s 45],[.s 0,.s 0,.s 0,.s 0],[.s 5,.s 5,.s 5,.s 5],[.s 12,.s 12,.s 12,.s 12]],[.s 5 1,.s 5 1,.s 5 1,.s 5 1]⟩,
⟨-9,-1,3,14,[[.s 43,.s 43,.s 43,.s 43],[.s 46,.s 46,.s 46,.s 46],[.s 1,.s 1,.s 1,.s 1],[.s 6,.s 6,.s 6,.s 6],[.s 13,.s 13,.s 13,.s 13]],[.s 1 2,.s 1 2,.s 1 2,.s 1 2]⟩,
⟨-9,-1,4,12,[[.s 44,.s 44,.s 44,.s 44],[.s 1,.s 1,.s 1,.s 1],[.g 11 10,.f ⟨11,10,1,0,1,0,0,0,0⟩,.s 10,.s 10],[.s 11,.s 11,.s 11,.s 11],[.s 14,.s 14,.s 14,.s 14],[.g 11 20,.f ⟨11,20,1,0,1,0,0,0,0⟩,.s 20,.s 20]],[.s 14,.s 14,.s 14,.s 14]⟩,
⟨-9,-1,5,16,[[.s 45,.s 45,.s 45,.s 45],[.s 2,.s 2,.s 2,.s 2],[.s 7,.s 7,.s 7,.s 7],[.s 12,.s 12,.s 12,.s 12],[.s 15,.s 15,.s 15,.s 15],[.s 17,.s 17,.s 17,.s 17]],[.s 15,.s 15,.s 15,.s 15]⟩,
⟨-9,-1,6,14,[[.s 46,.s 46,.s 46,.s 46],[.s 3,.s 3,.s 3,.s 3],[.s 8,.s 8,.s 8,.s 8],[.s 13,.s 13,.s 13,.s 13],[.s 16,.s 16,.s 16,.s 16],[.s 18,.s 18,.s 18,.s 18]],[.s 13 1,.s 13 1,.s 13 1,.s 13 1]⟩,
⟨-9,-1,7,16,[[.s 45,.s 45,.s 45,.s 45],[.s 47,.s 47,.s 47,.s 47],[.s 49,.s 49,.s 49,.s 49],[.s 5,.s 5,.s 5,.s 5],[.s 9,.s 9,.s 9,.s 9],[.s 17,.s 17,.s 17,.s 17]],[.s 9 1,.s 9 1,.s 9 1,.s 9 1]⟩,
⟨-9,-1,8,15,[[.s 46,.s 46,.s 46,.s 46],[.s 48,.s 48,.s 48,.s 48],[.s 49,.s 49,.s 49,.s 49],[.s 6,.s 6,.s 6,.s 6],[.s 9,.s 9,.s 9,.s 9],[.s 18,.s 18,.s 18,.s 18]],[.s 6 2,.s 6 2,.s 6 2,.s 6 2]⟩,
⟨-9,-1,9,15,[[.s 49,.s 49,.s 49,.s 49],[.s 7,.s 7,.s 7,.s 7],[.s 8,.s 8,.s 8,.s 8],[.s 17,.s 17,.s 17,.s 17],[.s 18,.s 18,.s 18,.s 18],[.s 19,.s 19,.s 19,.s 19]],[.s 18 2,.s 18 2,.s 18 2,.s 18 2]⟩,
⟨-8,-1,0,17,[[.s 44,.s 44,.s 44,.s 44],[.s 0,.s 0,.s 0,.s 0],[.f ⟨1,4,0,0,1,0,0,0,0⟩,.s 4,.f ⟨1,4,0,1,2,0,0,0,0⟩,.s 4],[.s 12,.s 12,.s 12,.s 12],[.s 20,.s 20,.s 20,.s 20]],[.s 12 2,.s 12 2,.s 12 2,.s 12 2]⟩,
⟨-8,-1,1,12,[[.s 1,.s 1,.s 1,.s 1],[.s 4,.s 4,.s 4,.s 4],[.s 13,.s 13,.s 13,.s 13],[.s 14,.s 14,.s 14,.s 14],[.s 21,.s 21,.s 21,.s 21]],[.s 14 1,.s 14 1,.s 14 1,.s 14 1]⟩,
⟨-8,-1,2,16,[[.s 2,.s 2,.s 2,.s 2],[.s 5,.s 5,.s 5,.s 5],[.s 10,.s 10,.s 10,.s 10],[.s 15,.s 15,.s 15,.s 15],[.s 22,.s 22,.s 22,.s 22]],[.s 15 1,.s 15 1,.s 15 1,.s 15 1]⟩,
⟨-8,-1,3,13,[[.s 3,.s 3,.s 3,.s 3],[.s 6,.s 6,.s 6,.s 6],[.s 11,.s 11,.s 11,.s 11],[.s 16,.s 16,.s 16,.s 16],[.s 23,.s 23,.s 23,.s 23]],[.s 11 2,.s 11 2,.s 11 2,.s 11 2]⟩,
⟨-8,-1,4,11,[[.s 4,.s 4,.s 4,.s 4],[.s 11,.s 11,.s 11,.s 11],[.g 11 20,.f ⟨11,20,1,0,1,0,0,0,0⟩,.s 20,.s 20],[.s 21,.s 21,.s 21,.s 21],[.s 24,.s 24,.s 24,.s 24],[.g 11 30,.f ⟨11,30,1,0,1,0,0,0,0⟩,.s 30,.s 30]],[.s 24,.s 24,.s 24,.s 24]⟩,
⟨-8,-1,5,15,[[.s 5,.s 5,.s 5,.s 5],[.s 12,.s 12,.s 12,.s 12],[.s 17,.s 17,.s 17,.s 17],[.s 22,.s 22,.s 22,.s 22],[.s 25,.s 25,.s 25,.s 25],[.s 27,.s 27,.s 27,.s 27]],[.s 25,.s 25,.s 25,.s 25]⟩,
⟨-8,-1,6,13,[[.s 6,.s 6,.s 6,.s 6],[.s 13,.s 13,.s 13,.s 13],[.s 18,.s 18,.s 18,.s 18],[.s 23,.s 23,.s 23,.s 23],[.s 26,.s 26,.s 26,.s 26],[.s 28,.s 28,.s 28,.s 28]],[.s 23 1,.s 23 1,.s 23 1,.s 23 1]⟩,
⟨-8,-1,7,15,[[.s 5,.s 5,.s 5,.s 5],[.s 7,.s 7,.s 7,.s 7],[.s 9,.s 9,.s 9,.s 9],[.s 15,.s 15,.s 15,.s 15],[.s 19,.s 19,.s 19,.s 19],[.s 27,.s 27,.s 27,.s 27]],[.s 19 1,.s 19 1,.s 19 1,.s 19 1]⟩,
⟨-8,-1,8,14,[[.s 6,.s 6,.s 6,.s 6],[.s 8,.s 8,.s 8,.s 8],[.s 9,.s 9,.s 9,.s 9],[.s 16,.s 16,.s 16,.s 16],[.s 19,.s 19,.s 19,.s 19],[.s 28,.s 28,.s 28,.s 28]],[.s 16 2,.s 16 2,.s 16 2,.s 16 2]⟩,
⟨-8,-1,9,14,[[.s 9,.s 9,.s 9,.s 9],[.s 17,.s 17,.s 17,.s 17],[.s 18,.s 18,.s 18,.s 18],[.s 27,.s 27,.s 27,.s 27],[.s 28,.s 28,.s 28,.s 28],[.s 29,.s 29,.s 29,.s 29]],[.s 28 2,.s 28 2,.s 28 2,.s 28 2]⟩,
⟨-7,-1,0,16,[[.f ⟨1,4,0,0,1,0,0,0,0⟩,.s 4,.f ⟨1,4,0,1,2,0,0,0,0⟩,.s 4],[.s 10,.s 10,.s 10,.s 10],[.g 13 4,.s 14,.f ⟨13,4,0,1,1,0,0,0,0⟩,.s 14],[.s 22,.s 22,.s 22,.s 22],[.s 30,.s 30,.s 30,.s 30]],[.s 22 2,.s 22 2,.s 22 2,.s 22 2]⟩,
⟨-7,-1,1,11,[[.s 11,.s 11,.s 11,.s 11],[.s 14,.s 14,.s 14,.s 14],[.s 23,.s 23,.s 23,.s 23],[.s 24,.s 24,.s 24,.s 24],[.s 31,.s 31,.s 31,.s 31]],[.s 24 1,.s 24 1,.s 24 1,.s 24 1]⟩,
⟨-7,-1,2,15,[[.s 12,.s 12,.s 12,.s 12],[.s 15,.s 15,.s 15,.s 15],[.s 20,.s 20,.s 20,.s 20],[.s 25,.s 25,.s 25,.s 25],[.s 32,.s 32,.s 32,.s 32]],[.s 25 1,.s 25 1,.s 25 1,.s 25 1]⟩,
⟨-7,-1,3,12,[[.s 13,.s 13,.s 13,.s 13],[.s 16,.s 16,.s 16,.s 16],[.s 21,.s 21,.s 21,.s 21],[.s 26,.s 26,.s 26,.s 26],[.s 33,.s 33,.s 33,.s 33]],[.s 21 2,.s 21 2,.s 21 2,.s 21 2]⟩,
⟨-7,-1,4,10,[[.s 14,.s 14,.s 14,.s 14],[.s 21,.s 21,.s 21,.s 21],[.g 11 30,.f ⟨11,30,1,0,1,0,0,0,0⟩,.s 30,.s 30],[.s 31,.s 31,.s 31,.s 31],[.s 34,.s 34,.s 34,.s 34],[.g 11 40,.f ⟨11,40,1,0,1,0,0,0,0⟩,.s 40,.s 40]],[.s 34,.s 34,.s 34,.s 34]⟩,
⟨-7,-1,5,14,[[.s 15,.s 15,.s 15,.s 15],[.s 22,.s 22,.s 22,.s 22],[.s 27,.s 27,.s 27,.s 27],[.s 32,.s 32,.s 32,.s 32],[.s 35,.s 35,.s 35,.s 35],[.s 37,.s 37,.s 37,.s 37]],[.s 35,.s 35,.s 35,.s 35]⟩,
⟨-7,-1,6,12,[[.s 16,.s 16,.s 16,.s 16],[.s 23,.s 23,.s 23,.s 23],[.s 28,.s 28,.s 28,.s 28],[.s 33,.s 33,.s 33,.s 33],[.s 36,.s 36,.s 36,.s 36],[.s 38,.s 38,.s 38,.s 38]],[.s 33 1,.s 33 1,.s 33 1,.s 33 1]⟩,
⟨-7,-1,7,14,[[.s 15,.s 15,.s 15,.s 15],[.s 17,.s 17,.s 17,.s 17],[.s 19,.s 19,.s 19,.s 19],[.s 25,.s 25,.s 25,.s 25],[.s 29,.s 29,.s 29,.s 29],[.s 37,.s 37,.s 37,.s 37]],[.s 29 1,.s 29 1,.s 29 1,.s 29 1]⟩,
⟨-7,-1,8,13,[[.s 16,.s 16,.s 16,.s 16],[.s 18,.s 18,.s 18,.s 18],[.s 19,.s 19,.s 19,.s 19],[.s 26,.s 26,.s 26,.s 26],[.s 29,.s 29,.s 29,.s 29],[.s 38,.s 38,.s 38,.s 38]],[.s 26 2,.s 26 2,.s 26 2,.s 26 2]⟩,
⟨-7,-1,9,13,[[.s 19,.s 19,.s 19,.s 19],[.s 27,.s 27,.s 27,.s 27],[.s 28,.s 28,.s 28,.s 28],[.s 37,.s 37,.s 37,.s 37],[.s 38,.s 38,.s 38,.s 38],[.s 39,.s 39,.s 39,.s 39]],[.s 38 2,.s 38 2,.s 38 2,.s 38 2]⟩,
⟨-6,-1,0,15,[[.g 13 4,.s 14,.f ⟨13,4,0,1,1,0,0,0,0⟩,.s 14],[.s 20,.s 20,.s 20,.s 20],[.g 15 4,.s 24,.f ⟨15,4,0,1,1,0,0,0,0⟩,.s 24],[.s 32,.s 32,.s 32,.s 32],[.s 40,.s 40,.s 40,.s 40]],[.s 32 2,.s 32 2,.s 32 2,.s 32 2]⟩,
⟨-6,-1,1,10,[[.s 21,.s 21,.s 21,.s 21],[.s 24,.s 24,.s 24,.s 24],[.s 33,.s 33,.s 33,.s 33],[.s 34,.s 34,.s 34,.s 34],[.s 41,.s 41,.s 41,.s 41]],[.s 34 1,.s 34 1,.s 34 1,.s 34 1]⟩,
⟨-6,-1,2,14,[[.s 22,.s 22,.s 22,.s 22],[.s 25,.s 25,.s 25,.s 25],[.s 30,.s 30,.s 30,.s 30],[.s 35,.s 35,.s 35,.s 35],[.s 42,.s 42,.s 42,.s 42]],[.s 35 1,.s 35 1,.s 35 1,.s 35 1]⟩,
⟨-6,-1,3,11,[[.s 23,.s 23,.s 23,.s 23],[.s 26,.s 26,.s 26,.s 26],[.s 31,.s 31,.s 31,.s 31],[.s 36,.s 36,.s 36,.s 36],[.s 43,.s 43,.s 43,.s 43]],[.s 31 2,.s 31 2,.s 31 2,.s 31 2]⟩,
⟨-6,-1,4,9,[[.s 24,.s 24,.s 24,.s 24],[.s 31,.s 31,.s 31,.s 31],[.g 11 40,.f ⟨11,40,1,0,1,0,0,0,0⟩,.s 40,.s 40],[.s 41,.s 41,.s 41,.s 41],[.s 44,.s 44,.s 44,.s 44],[.g 10 0,.f ⟨11,0,1,0,0,0,0,0,0⟩,.s 0,.s 0]],[.s 44,.s 44,.s 44,.s 44]⟩,
⟨-6,-1,5,13,[[.s 25,.s 25,.s 25,.s 25],[.s 32,.s 32,.s 32,.s 32],[.s 37,.s 37,.s 37,.s 37],[.s 42,.s 42,.s 42,.s 42],[.s 45,.s 45,.s 45,.s 45],[.s 47,.s 47,.s 47,.s 47]],[.s 45,.s 45,.s 45,.s 45]⟩,
⟨-6,-1,6,11,[[.s 26,.s 26,.s 26,.s 26],[.s 33,.s 33,.s 33,.s 33],[.s 38,.s 38,.s 38,.s 38],[.s 43,.s 43,.s 43,.s 43],[.s 46,.s 46,.s 46,.s 46],[.s 48,.s 48,.s 48,.s 48]],[.s 43 1,.s 43 1,.s 43 1,.s 43 1]⟩,
⟨-6,-1,7,13,[[.s 25,.s 25,.s 25,.s 25],[.s 27,.s 27,.s 27,.s 27],[.s 29,.s 29,.s 29,.s 29],[.s 35,.s 35,.s 35,.s 35],[.s 39,.s 39,.s 39,.s 39],[.s 47,.s 47,.s 47,.s 47]],[.s 39 1,.s 39 1,.s 39 1,.s 39 1]⟩,
⟨-6,-1,8,12,[[.s 26,.s 26,.s 26,.s 26],[.s 28,.s 28,.s 28,.s 28],[.s 29,.s 29,.s 29,.s 29],[.s 36,.s 36,.s 36,.s 36],[.s 39,.s 39,.s 39,.s 39],[.s 48,.s 48,.s 48,.s 48]],[.s 36 2,.s 36 2,.s 36 2,.s 36 2]⟩,
⟨-6,-1,9,12,[[.s 29,.s 29,.s 29,.s 29],[.s 37,.s 37,.s 37,.s 37],[.s 38,.s 38,.s 38,.s 38],[.s 47,.s 47,.s 47,.s 47],[.s 48,.s 48,.s 48,.s 48],[.s 49,.s 49,.s 49,.s 49]],[.s 48 2,.s 48 2,.s 48 2,.s 48 2]⟩,
⟨-5,-1,0,14,[[.g 15 4,.s 24,.f ⟨15,4,0,1,1,0,0,0,0⟩,.s 24],[.s 30,.s 30,.s 30,.s 30],[.g 15 14,.s 34,.f ⟨15,14,0,1,1,0,0,0,0⟩,.s 34],[.s 42,.s 42,.s 42,.s 42],[.g 1 0,.s 0,.f ⟨1,0,0,1,1,0,0,0,0⟩,.s 0]],[.s 42 2,.s 42 2,.s 42 2,.s 42 2]⟩,
⟨-5,-1,1,9,[[.s 31,.s 31,.s 31,.s 31],[.s 34,.s 34,.s 34,.s 34],[.s 43,.s 43,.s 43,.s 43],[.s 44,.s 44,.s 44,.s 44],[.g 1 1,.s 1,.f ⟨1,1,0,1,1,0,0,0,0⟩,.s 1]],[.s 44 1,.s 44 1,.s 44 1,.s 44 1]⟩,
⟨-5,-1,2,13,[[.s 32,.s 32,.s 32,.s 32],[.s 35,.s 35,.s 35,.s 35],[.s 40,.s 40,.s 40,.s 40],[.s 45,.s 45,.s 45,.s 45],[.g 1 2,.s 2,.f ⟨1,2,0,1,1,0,0,0,0⟩,.s 2]],[.s 45 1,.s 45 1,.s 45 1,.s 45 1]⟩,
⟨-5,-1,3,10,[[.s 33,.s 33,.s 33,.s 33],[.s 36,.s 36,.s 36,.s 36],[.s 41,.s 41,.s 41,.s 41],[.s 46,.s 46,.s 46,.s 46],[.g 1 3,.s 3,.f ⟨1,3,0,1,1,0,0,0,0⟩,.s 3]],[.s 41 2,.s 41 2,.s 41 2,.s 41 2]⟩,
⟨-5,-1,4,8,[[.s 34,.s 34,.s 34,.s 34],[.s 41,.s 41,.s 41,.s 41],[.g 10 0,.f ⟨11,0,1,0,0,0,0,0,0⟩,.s 0,.s 0],[.g 1 1,.s 1,.f ⟨1,1,0,1,1,0,0,0,0⟩,.s 1],[.g 1 4,.s 4,.f ⟨1,4,0,1,1,0,0,0,0⟩,.s 4],[.g 10 10,.f ⟨11,10,1,0,0,0,0,0,0⟩,.s 10,.s 10]],[.g 1 4,.s 4,.f ⟨1,4,0,1,1,0,0,0,0⟩,.s 4]⟩,
⟨-5,-1,5,12,[[.s 35,.s 35,.s 35,.s 35],[.s 42,.s 42,.s 42,.s 42],[.s 47,.s 47,.s 47,.s 47],[.g 1 2,.s 2,.f ⟨1,2,0,1,1,0,0,0,0⟩,.s 2],[.g 1 5,.s 5,.f ⟨1,5,0,1,1,0,0,0,0⟩,.s 5],[.g 1 7,.s 7,.f ⟨1,7,0,1,1,0,0,0,0⟩,.s 7]],[.g 1 7,.s 5,.f ⟨1,7,0,1,1,0,0,0,0⟩,.s 5]⟩,
⟨-5,-1,6,10,[[.s 36,.s 36,.s 36,.s 36],[.s 43,.s 43,.s 43,.s 43],[.s 48,.s 48,.s 48,.s 48],[.g 1 3,.s 3,.f ⟨1,3,0,1,1,0,0,0,0⟩,.s 3],[.g 1 6,.s 6,.f ⟨1,6,0,1,1,0,0,0,0⟩,.s 6],[.g 1 8,.s 8,.f ⟨1,8,0,1,1,0,0,0,0⟩,.s 8]],[.f ⟨1,3,0,0,0,0,0,0,1⟩,.s 3 1,.f ⟨1,3,0,1,1,0,0,0,1⟩,.s 3 1]⟩,
⟨-5,-1,7,12,[[.s 35,.s 35,.s 35,.s 35],[.s 37,.s 37,.s 37,.s 37],[.s 39,.s 39,.s 39,.s 39],[.s 45,.s 45,.s 45,.s 45],[.s 49,.s 49,.s 49,.s 49],[.g 1 7,.s 7,.f ⟨1,7,0,1,1,0,0,0,0⟩,.s 7]],[.s 49 1,.s 49 1,.s 49 1,.s 49 1]⟩,
⟨-5,-1,8,11,[[.s 36,.s 36,.s 36,.s 36],[.s 38,.s 38,.s 38,.s 38],[.s 39,.s 39,.s 39,.s 39],[.s 46,.s 46,.s 46,.s 46],[.s 49,.s 49,.s 49,.s 49],[.g 1 8,.s 8,.f ⟨1,8,0,1,1,0,0,0,0⟩,.s 8]],[.s 46 2,.s 46 2,.s 46 2,.s 46 2]⟩,
⟨-5,-1,9,11,[[.s 39,.s 39,.s 39,.s 39],[.s 47,.s 47,.s 47,.s 47],[.s 48,.s 48,.s 48,.s 48],[.g 1 7,.s 7,.f ⟨1,7,0,1,1,0,0,0,0⟩,.s 7],[.g 1 8,.s 8,.f ⟨1,8,0,1,1,0,0,0,0⟩,.s 8],[.g 1 9,.s 9,.f ⟨1,9,0,1,1,0,0,0,0⟩,.s 9]],[.f ⟨1,8,0,0,0,0,0,0,2⟩,.s 8 2,.f ⟨1,8,0,1,1,0,0,0,2⟩,.s 8 2]⟩]⟩]

set_option maxRecDepth 100000 in
def F := false
def T := true
def certsData : List (List (List (Bool × ℕ × ℕ))) := [
[[],[(F,0,4),(F,2,1),(T,2,1)],[(F,1,4),(F,2,1),(T,2,1)],[(F,1,4),(F,2,1),(T,2,1)],[(F,1,1),(T,2,1)],[(F,1,1),(T,2,1)],[(F,1,4),(F,3,1),(T,2,1)],[(F,1,4),(F,3,1),(T,2,1)],[(F,0,4),(F,3,1),(T,2,1)],[(F,0,4),(F,3,1),(T,2,1)],[(F,0,1),(T,2,1)],[(F,0,1),(T,2,1)],[(F,0,2),(F,2,8),(T,0,1)],[(F,0,2),(F,2,8),(T,0,1)],[(F,0,2),(F,2,8),(T,1,1)],[(F,0,2),(F,2,8),(T,0,1)],[(F,2,5),(T,0,1)],[(F,2,5),(T,0,1)],[(F,2,5),(T,1,1)],[(F,2,5),(T,0,1)],[(F,3,5),(T,1,1)],[(F,3,5),(T,1,1)],[(F,3,5),(T,0,1)],[(F,3,5),(T,1,1)],[(F,0,2),(F,3,8),(T,1,1)],[(F,0,2),(F,3,8),(T,1,1)],[(F,0,2),(F,3,8),(T,0,1)],[(F,0,2),(F,3,8),(T,1,1)],[(F,3,5),(T,0,1)],[(F,3,5),(T,0,1)],[(F,3,5),(T,1,1)],[(F,3,5),(T,0,1)],[(F,2,5),(T,1,1)]],
[[(F,0,4),(F,2,1),(T,2,17)],[],[(F,0,15),(F,2,8),(T,0,17)],[(F,0,15),(F,2,8),(T,0,17)],[(F,0,4),(F,2,1),(T,0,17)],[(F,0,4),(F,2,1),(T,0,17)],[(F,2,1),(T,2,1)],[(F,2,1),(T,2,1)],[(F,0,15),(F,2,8),(T,1,17)],[(F,0,15),(F,2,8),(T,1,17)],[(F,0,4),(F,2,1),(T,1,17)],[(F,0,4),(F,2,1),(T,1,17)],[(F,1,1),(T,1,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,0,30),(F,2,16),(T,1,17)],[(F,0,30),(F,2,16),(T,1,17)],[(F,0,30),(F,2,16),(T,0,17)],[(F,0,30),(F,2,16),(T,1,17)],[(F,1,2),(T,0,1)],[(F,1,2),(T,0,1)],[(F,1,2),(T,1,1)],[(F,1,2),(T,0,1)],[(F,0,2),(T,1,1)],[(F,0,2),(T,1,1)],[(F,0,2),(T,0,1)],[(F,0,2),(T,1,1)],[(F,0,20),(F,2,5),(T,0,17)],[(F,0,20),(F,2,5),(T,0,17)],[(F,0,20),(F,2,5),(T,1,17)],[(F,0,20),(F,2,5),(T,0,17)],[(F,0,1),(T,0,1)]],
[[(F,0,1),(F,2,4),(T,1,17)],[(F,0,8),(F,2,15),(T,2,17)],[],[(F,3,1),(T,2,1)],[(F,1,4),(F,2,1),(T,0,17)],[(F,1,4),(F,2,1),(T,0,17)],[(F,1,15),(F,2,8),(T,0,17)],[(F,1,15),(F,2,8),(T,0,17)],[(F,2,1),(T,2,1)],[(F,2,1),(T,2,1)],[(F,0,1),(F,2,4),(T,2,17)],[(F,0,1),(F,2,4),(T,2,17)],[(F,0,2),(T,0,1)],[(F,0,2),(T,0,1)],[(F,0,2),(T,1,1)],[(F,0,2),(T,0,1)],[(F,1,2),(T,1,1)],[(F,1,2),(T,1,1)],[(F,1,2),(T,0,1)],[(F,1,2),(T,1,1)],[(F,1,20),(F,2,5),(T,1,17)],[(F,1,20),(F,2,5),(T,1,17)],[(F,1,20),(F,2,5),(T,0,17)],[(F,1,20),(F,2,5),(T,1,17)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,5),(T,0,5),(T,1,8)]],
[[(F,0,1),(F,2,4),(T,1,17)],[(F,0,8),(F,2,15),(T,2,17)],[(F,2,1),(T,3,1)],[],[(F,0,1),(F,2,4),(T,3,17)],[(F,1,4),(F,2,1),(T,0,17)],[(F,0,8),(F,2,15),(T,3,17)],[(F,1,15),(F,2,8),(T,0,17)],[(F,2,1),(T,2,1)],[(F,2,1),(T,2,1)],[(F,0,1),(F,2,4),(T,2,17)],[(F,0,1),(F,2,4),(T,2,17)],[(F,0,2),(T,0,1)],[(F,0,2),(T,0,1)],[(F,0,2),(T,1,1)],[(F,0,2),(T,0,1)],[(F,1,2),(T,1,1)],[(F,1,2),(T,1,1)],[(F,1,2),(T,0,1)],[(F,1,2),(T,1,1)],[(F,1,20),(F,2,5),(T,1,17)],[(F,1,20),(F,2,5),(T,1,17)],[(F,1,20),(F,2,5),(T,0,17)],[(F,1,20),(F,2,5),(T,1,17)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,5),(T,0,5),(T,1,8)]],
[[(F,2,1),(T,1,1)],[(F,0,1),(F,2,4),(T,2,1)],[(F,0,4),(F,2,1),(T,1,1)],[(F,0,4),(F,2,1),(T,1,1)],[],[(F,3,1),(T,2,1)],[(F,1,4),(F,2,1),(T,0,1)],[(F,1,4),(F,2,1),(T,0,1)],[(F,0,4),(F,2,1),(T,0,1)],[(F,0,4),(F,2,1),(T,0,1)],[(F,2,1),(T,2,1)],[(F,2,1),(T,2,1)],[(F,0,8),(F,2,2),(T,0,1)],[(F,0,8),(F,2,2),(T,0,1)],[(F,0,8),(F,2,2),(T,1,1)],[(F,0,8),(F,2,2),(T,0,1)],[(F,0,5),(T,0,1)],[(F,0,5),(T,0,1)],[(F,0,5),(T,1,1)],[(F,0,5),(T,0,1)],[(F,1,5),(T,1,1)],[(F,1,5),(T,1,1)],[(F,1,5),(T,0,1)],[(F,1,5),(T,1,1)],[(F,1,8),(F,2,2),(T,1,1)],[(F,1,8),(F,2,2),(T,1,1)],[(F,1,8),(F,2,2),(T,0,1)],[(F,1,8),(F,2,2),(T,1,1)],[(F,1,5),(T,0,1)],[(F,1,5),(T,0,1)],[(F,1,5),(T,1,1)],[(F,1,5),(T,0,1)],[(F,0,5),(T,1,1)]],
[[(F,2,1),(T,1,1)],[(F,0,1),(F,2,4),(T,2,1)],[(F,0,4),(F,2,1),(T,1,1)],[(F,0,4),(F,2,1),(T,1,1)],[(F,2,1),(T,3,1)],[],[(F,0,1),(F,2,4),(T,3,1)],[(F,1,4),(F,2,1),(T,0,1)],[(F,0,4),(F,2,1),(T,0,1)],[(F,0,4),(F,2,1),(T,0,1)],[(F,2,1),(T,2,1)],[(F,2,1),(T,2,1)],[(F,0,8),(F,2,2),(T,0,1)],[(F,0,8),(F,2,2),(T,0,1)],[(F,0,8),(F,2,2),(T,1,1)],[(F,0,8),(F,2,2),(T,0,1)],[(F,0,5),(T,0,1)],[(F,0,5),(T,0,1)],[(F,0,5),(T,1,1)],[(F,0,5),(T,0,1)],[(F,1,5),(T,1,1)],[(F,1,5),(T,1,1)],[(F,1,5),(T,0,1)],[(F,1,5),(T,1,1)],[(F,0,4),(F,2,1),(T,2,1)],[(F,1,8),(F,2,2),(T,1,1)],[(F,0,4),(F,2,1),(T,2,1)],[(F,1,8),(F,2,2),(T,1,1)],[(F,1,5),(T,0,1)],[(F,1,5),(T,0,1)],[(F,1,5),(T,1,1)],[(F,1,5),(T,0,1)],[(F,0,5),(T,1,1)]],
[[(F,0,4),(F,2,1),(T,3,17)],[(F,2,1),(T,2,1)],[(F,0,15),(F,2,8),(T,1,17)],[(F,0,15),(F,2,8),(T,1,17)],[(F,0,4),(F,2,1),(T,1,17)],[(F,0,4),(F,2,1),(T,1,17)],[],[(F,3,1),(T,2,1)],[(F,0,15),(F,2,8),(T,0,17)],[(F,0,15),(F,2,8),(T,0,17)],[(F,0,4),(F,2,1),(T,0,17)],[(F,0,4),(F,2,1),(T,0,17)],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,20),(F,2,5),(T,0,17)],[(F,0,20),(F,2,5),(T,0,17)],[(F,0,20),(F,2,5),(T,1,17)],[(F,0,20),(F,2,5),(T,0,17)],[(F,0,2),(T,0,1)],[(F,0,2),(T,0,1)],[(F,0,2),(T,1,1)],[(F,0,2),(T,0,1)],[(F,1,2),(T,1,1)],[(F,1,2),(T,1,1)],[(F,1,2),(T,0,1)],[(F,1,2),(T,1,1)],[(F,0,15),(F,2,8),(T,1,17)],[(F,0,15),(F,2,8),(T,1,17)],[(F,0,15),(F,2,8),(T,0,17)],[(F,0,15),(F,2,8),(T,1,17)],[(F,1,1),(T,0,1)]],
[[(F,0,4),(F,2,1),(T,3,17)],[(F,2,1),(T,2,1)],[(F,0,15),(F,2,8),(T,1,17)],[(F,0,15),(F,2,8),(T,1,17)],[(F,0,4),(F,2,1),(T,1,17)],[(F,0,4),(F,2,1),(T,1,17)],[(F,2,1),(T,3,1)],[],[(F,0,15),(F,2,8),(T,0,17)],[(F,0,15),(F,2,8),(T,0,17)],[(F,0,4),(F,2,1),(T,0,17)],[(F,0,4),(F,2,1),(T,0,17)],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,20),(F,2,5),(T,0,17)],[(F,0,20),(F,2,5),(T,0,17)],[(F,0,20),(F,2,5),(T,1,17)],[(F,0,20),(F,2,5),(T,0,17)],[(F,0,2),(T,0,1)],[(F,0,2),(T,0,1)],[(F,0,2),(T,1,1)],[(F,0,2),(T,0,1)],[(F,1,2),(T,1,1)],[(F,1,2),(T,1,1)],[(F,1,2),(T,0,1)],[(F,1,2),(T,1,1)],[(F,0,15),(F,2,8),(T,1,17)],[(F,0,15),(F,2,8),(T,1,17)],[(F,0,15),(F,2,8),(T,0,17)],[(F,0,15),(F,2,8),(T,1,17)],[(F,1,1),(T,0,1)]],
[[(F,0,1),(F,2,4),(T,0,17)],[(F,1,15),(F,2,8),(T,0,17)],[(F,2,1),(T,2,1)],[(F,2,1),(T,2,1)],[(F,0,1),(F,2,4),(T,2,17)],[(F,0,1),(F,2,4),(T,2,17)],[(F,0,8),(F,2,15),(T,2,17)],[(F,0,8),(F,2,15),(T,2,17)],[],[(F,3,1),(T,2,1)],[(F,1,4),(F,2,1),(T,0,17)],[(F,1,4),(F,2,1),(T,0,17)],[(F,1,2),(T,0,1)],[(F,1,2),(T,0,1)],[(F,1,2),(T,1,1)],[(F,1,2),(T,0,1)],[(F,0,2),(T,1,1)],[(F,0,2),(T,1,1)],[(F,0,2),(T,0,1)],[(F,0,2),(T,1,1)],[(F,0,10),(T,0,5),(T,1,16)],[(F,0,10),(T,0,5),(T,1,16)],[(F,0,20),(F,3,5),(T,0,17)],[(F,0,20),(F,3,5),(T,1,17)],[(F,0,1),(T,0,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,20),(F,2,5),(T,1,17)]],
[[(F,0,1),(F,2,4),(T,0,17)],[(F,1,15),(F,2,8),(T,0,17)],[(F,2,1),(T,2,1)],[(F,2,1),(T,2,1)],[(F,0,1),(F,2,4),(T,2,17)],[(F,0,1),(F,2,4),(T,2,17)],[(F,0,8),(F,2,15),(T,2,17)],[(F,0,8),(F,2,15),(T,2,17)],[(F,2,1),(T,3,1)],[],[(F,0,1),(F,2,4),(T,3,17)],[(F,1,4),(F,2,1),(T,0,17)],[(F,1,2),(T,0,1)],[(F,1,2),(T,0,1)],[(F,1,2),(T,1,1)],[(F,1,2),(T,0,1)],[(F,0,2),(T,1,1)],[(F,0,2),(T,1,1)],[(F,0,2),(T,0,1)],[(F,0,2),(T,1,1)],[(F,0,10),(T,0,5),(T,1,16)],[(F,0,10),(T,0,5),(T,1,16)],[(F,0,10),(T,0,16),(T,1,5)],[(F,0,10),(T,0,5),(T,1,16)],[(F,0,1),(T,0,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,20),(F,2,5),(T,1,17)]],
[[(F,2,1),(T,0,1)],[(F,1,4),(F,2,1),(T,0,1)],[(F,0,4),(F,2,1),(T,0,1)],[(F,0,4),(F,2,1),(T,0,1)],[(F,2,1),(T,2,1)],[(F,2,1),(T,2,1)],[(F,0,1),(F,2,4),(T,2,1)],[(F,0,1),(F,2,4),(T,2,1)],[(F,0,4),(F,2,1),(T,1,1)],[(F,0,4),(F,2,1),(T,1,1)],[],[(F,3,1),(T,2,1)],[(F,1,4),(F,2,1),(T,1,1)],[(F,1,4),(F,2,1),(T,1,1)],[(F,1,4),(F,2,1),(T,0,1)],[(F,1,4),(F,2,1),(T,1,1)],[(F,1,5),(T,0,1)],[(F,1,5),(T,0,1)],[(F,1,5),(T,1,1)],[(F,1,5),(T,0,1)],[(F,0,5),(T,1,1)],[(F,0,5),(T,1,1)],[(F,0,5),(T,0,1)],[(F,0,5),(T,1,1)],[(F,0,4),(F,2,1),(T,0,1)],[(F,0,4),(F,2,1),(T,0,1)],[(F,0,4),(F,2,1),(T,1,1)],[(F,0,4),(F,2,1),(T,0,1)],[(F,0,5),(T,0,1)],[(F,0,5),(T,0,1)],[(F,0,5),(T,1,1)],[(F,0,5),(T,0,1)],[(F,1,5),(T,1,1)]],
[[(F,2,1),(T,0,1)],[(F,1,4),(F,2,1),(T,0,1)],[(F,0,4),(F,2,1),(T,0,1)],[(F,0,4),(F,2,1),(T,0,1)],[(F,2,1),(T,2,1)],[(F,2,1),(T,2,1)],[(F,0,1),(F,2,4),(T,2,1)],[(F,0,1),(F,2,4),(T,2,1)],[(F,0,4),(F,2,1),(T,1,1)],[(F,0,4),(F,2,1),(T,1,1)],[(F,2,1),(T,3,1)],[],[(F,1,4),(F,2,1),(T,1,1)],[(F,1,4),(F,2,1),(T,1,1)],[(F,1,4),(F,2,1),(T,0,1)],[(F,1,4),(F,2,1),(T,1,1)],[(F,1,5),(T,0,1)],[(F,1,5),(T,0,1)],[(F,1,5),(T,1,1)],[(F,1,5),(T,0,1)],[(F,0,5),(T,1,1)],[(F,0,5),(T,1,1)],[(F,0,5),(T,0,1)],[(F,0,5),(T,1,1)],[(F,0,4),(F,2,1),(T,0,1)],[(F,0,4),(F,2,1),(T,0,1)],[(F,0,4),(F,2,1),(T,1,1)],[(F,0,4),(F,2,1),(T,0,1)],[(F,0,5),(T,0,1)],[(F,0,5),(T,0,1)],[(F,0,5),(T,1,1)],[(F,0,5),(T,0,1)],[(F,1,5),(T,1,1)]],
[[(F,0,1),(F,1,2),(T,2,16)],[(F,1,1),(T,1,1)],[(F,0,1),(T,0,2)],[(F,0,1),(T,0,2)],[(F,0,1),(F,1,2),(T,0,16)],[(F,0,1),(F,1,2),(T,0,16)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,0,1),(T,1,2)],[(F,0,1),(T,1,2)],[(F,0,1),(F,1,2),(T,1,16)],[(F,0,1),(F,1,2),(T,1,16)],[],[(F,2,1),(T,0,1)],[(F,3,1),(T,0,1)],[(F,2,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,5),(F,1,10),(T,1,16)],[(F,3,2),(T,0,1)],[(F,0,5),(F,1,10),(T,0,16)],[(F,3,2),(T,0,1)],[(F,0,1),(T,0,2)],[(F,0,1),(T,0,2)],[(F,0,1),(T,1,2)],[(F,0,1),(T,0,2)],[(F,0,5),(F,1,10),(T,0,16)],[(F,0,5),(F,1,10),(T,0,16)],[(F,0,5),(F,1,10),(T,1,16)],[(F,0,5),(F,1,10),(T,0,16)],[(F,1,1),(T,0,1)]],
[[(F,0,1),(F,1,2),(T,2,16)],[(F,1,1),(T,1,1)],[(F,0,1),(T,0,2)],[(F,0,1),(T,0,2)],[(F,0,1),(F,1,2),(T,0,16)],[(F,0,1),(F,1,2),(T,0,16)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,0,1),(T,1,2)],[(F,0,1),(T,1,2)],[(F,0,1),(F,1,2),(T,1,16)],[(F,0,1),(F,1,2),(T,1,16)],[(F,0,1),(T,2,1)],[],[(F,0,1),(T,2,1)],[(F,2,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,5),(F,1,10),(T,1,16)],[(F,2,2),(T,0,1)],[(F,0,5),(F,1,10),(T,0,16)],[(F,2,2),(T,0,1)],[(F,0,1),(T,0,2)],[(F,0,1),(T,0,2)],[(F,0,1),(T,1,2)],[(F,0,1),(T,0,2)],[(F,0,1),(T,3,2)],[(F,0,1),(T,2,2)],[(F,0,5),(F,1,10),(T,1,16)],[(F,0,5),(F,1,10),(T,0,16)],[(F,1,1),(T,0,1)]],
[[(F,0,2),(F,1,1),(T,2,16)],[(F,0,1),(T,1,1)],[(F,1,1),(T,0,2)],[(F,1,1),(T,0,2)],[(F,0,2),(F,1,1),(T,0,16)],[(F,0,2),(F,1,1),(T,0,16)],[(F,0,1),(T,0,1)],[(F,0,1),(T,0,1)],[(F,1,1),(T,1,2)],[(F,1,1),(T,1,2)],[(F,0,2),(F,1,1),(T,1,16)],[(F,0,2),(F,1,1),(T,1,16)],[(F,0,1),(T,3,1)],[(F,0,1),(T,2,1)],[],[(F,2,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,0,2),(T,2,1)],[(F,0,10),(F,1,5),(T,1,16)],[(F,0,2),(T,2,1)],[(F,0,10),(F,1,5),(T,1,16)],[(F,0,2),(T,1,1)],[(F,0,2),(T,1,1)],[(F,0,2),(T,0,1)],[(F,0,2),(T,1,1)],[(F,0,10),(F,1,5),(T,0,16)],[(F,0,10),(F,1,5),(T,0,16)],[(F,0,10),(F,1,5),(T,1,16)],[(F,0,10),(F,1,5),(T,0,16)],[(F,0,1),(T,0,1)]],
[[(F,0,1),(F,1,2),(T,2,16)],[(F,1,1),(T,1,1)],[(F,0,1),(T,0,2)],[(F,0,1),(T,0,2)],[(F,0,1),(F,1,2),(T,0,16)],[(F,0,1),(F,1,2),(T,0,16)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,0,1),(T,1,2)],[(F,0,1),(T,1,2)],[(F,0,1),(F,1,2),(T,1,16)],[(F,0,1),(F,1,2),(T,1,16)],[(F,0,1),(T,2,1)],[(F,1,1),(T,2,1)],[(F,0,1),(T,2,1)],[],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,1,2),(T,2,1)],[(F,0,5),(F,1,10),(T,1,16)],[(F,1,2),(T,2,1)],[(F,0,5),(F,1,10),(T,1,16)],[(F,0,1),(T,0,2)],[(F,0,1),(T,0,2)],[(F,0,1),(T,1,2)],[(F,0,1),(T,0,2)],[(F,0,1),(T,3,2)],[(F,0,1),(T,2,2)],[(F,0,5),(F,1,10),(T,1,16)],[(F,0,5),(F,1,10),(T,0,16)],[(F,1,1),(T,0,1)]],
[[(F,0,1),(T,2,5)],[(F,0,16),(F,1,5),(T,1,10)],[(F,1,1),(T,1,2)],[(F,1,1),(T,1,2)],[(F,0,1),(T,0,5)],[(F,0,1),(T,0,5)],[(F,0,16),(F,1,5),(T,0,10)],[(F,0,16),(F,1,5),(T,0,10)],[(F,1,1),(T,0,2)],[(F,1,1),(T,0,2)],[(F,0,1),(T,1,5)],[(F,0,1),(T,1,5)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[],[(F,2,1),(T,0,1)],[(F,3,1),(T,0,1)],[(F,2,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,16),(F,1,5),(T,1,5)],[(F,3,1),(T,0,2)],[(F,0,16),(F,1,5),(T,0,5)],[(F,3,1),(T,0,2)],[(F,0,1),(T,0,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,16),(F,1,5),(T,0,10)]],
[[(F,0,1),(T,2,5)],[(F,0,16),(F,1,5),(T,1,10)],[(F,1,1),(T,1,2)],[(F,1,1),(T,1,2)],[(F,0,1),(T,0,5)],[(F,0,1),(T,0,5)],[(F,0,16),(F,1,5),(T,0,10)],[(F,0,16),(F,1,5),(T,0,10)],[(F,1,1),(T,0,2)],[(F,1,1),(T,0,2)],[(F,0,1),(T,1,5)],[(F,0,1),(T,1,5)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[(F,0,1),(T,2,1)],[],[(F,0,1),(T,2,1)],[(F,2,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,16),(F,1,5),(T,1,5)],[(F,2,1),(T,0,2)],[(F,0,16),(F,1,5),(T,0,5)],[(F,2,1),(T,0,2)],[(F,0,1),(T,0,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,16),(F,1,5),(T,0,10)]],
[[(F,1,1),(T,2,5)],[(F,0,5),(F,1,16),(T,1,10)],[(F,0,1),(T,1,2)],[(F,0,1),(T,1,2)],[(F,1,1),(T,0,5)],[(F,1,1),(T,0,5)],[(F,0,5),(F,1,16),(T,0,10)],[(F,0,5),(F,1,16),(T,0,10)],[(F,0,1),(T,0,2)],[(F,0,1),(T,0,2)],[(F,1,1),(T,1,5)],[(F,1,1),(T,1,5)],[(F,0,1),(T,0,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,3,1)],[(F,0,1),(T,2,1)],[],[(F,2,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,0,1),(T,2,2)],[(F,0,5),(F,1,16),(T,1,5)],[(F,0,1),(T,2,2)],[(F,0,5),(F,1,16),(T,1,5)],[(F,0,1),(T,1,2)],[(F,0,1),(T,1,2)],[(F,0,1),(T,0,2)],[(F,0,1),(T,1,2)],[(F,0,5),(F,1,16),(T,0,10)]],
[[(F,0,1),(T,2,5)],[(F,0,16),(F,1,5),(T,1,10)],[(F,1,1),(T,1,2)],[(F,1,1),(T,1,2)],[(F,0,1),(T,0,5)],[(F,0,1),(T,0,5)],[(F,0,16),(F,1,5),(T,0,10)],[(F,0,16),(F,1,5),(T,0,10)],[(F,1,1),(T,0,2)],[(F,1,1),(T,0,2)],[(F,0,1),(T,1,5)],[(F,0,1),(T,1,5)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[(F,0,1),(T,2,1)],[(F,1,1),(T,2,1)],[(F,0,1),(T,2,1)],[],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,1,1),(T,2,2)],[(F,0,16),(F,1,5),(T,1,5)],[(F,1,1),(T,2,2)],[(F,0,16),(F,1,5),(T,1,5)],[(F,0,1),(T,0,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,16),(F,1,5),(T,0,10)]],
[[(F,1,1),(T,3,5)],[(F,0,1),(T,1,2)],[(F,0,5),(F,1,16),(T,1,10)],[(F,0,5),(F,1,16),(T,1,10)],[(F,1,1),(T,1,5)],[(F,1,1),(T,1,5)],[(F,0,1),(T,0,2)],[(F,0,1),(T,0,2)],[(F,0,5),(F,1,16),(T,0,10)],[(F,0,5),(F,1,16),(T,0,10)],[(F,1,1),(T,0,5)],[(F,1,1),(T,0,5)],[(F,0,5),(F,1,16),(T,0,5)],[(F,0,5),(F,1,16),(T,0,5)],[(F,2,1),(T,0,2)],[(F,2,1),(T,1,2)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[],[(F,2,1),(T,0,1)],[(F,3,1),(T,0,1)],[(F,2,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,5),(F,1,16),(T,1,10)],[(F,3,1),(T,0,1)],[(F,0,5),(F,1,16),(T,0,10)],[(F,3,1),(T,0,1)],[(F,0,1),(T,0,2)]],
[[(F,1,1),(T,3,5)],[(F,0,1),(T,1,2)],[(F,0,5),(F,1,16),(T,1,10)],[(F,0,5),(F,1,16),(T,1,10)],[(F,1,1),(T,1,5)],[(F,1,1),(T,1,5)],[(F,0,1),(T,0,2)],[(F,0,1),(T,0,2)],[(F,0,5),(F,1,16),(T,0,10)],[(F,0,5),(F,1,16),(T,0,10)],[(F,1,1),(T,0,5)],[(F,1,1),(T,0,5)],[(F,0,1),(T,3,2)],[(F,0,1),(T,2,2)],[(F,0,5),(F,1,16),(T,1,5)],[(F,0,5),(F,1,16),(T,0,5)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[(F,0,1),(T,2,1)],[],[(F,0,1),(T,2,1)],[(F,2,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,5),(F,1,16),(T,1,10)],[(F,2,1),(T,0,1)],[(F,0,5),(F,1,16),(T,0,10)],[(F,2,1),(T,0,1)],[(F,0,1),(T,0,2)]],
[[(F,0,1),(T,3,5)],[(F,1,1),(T,1,2)],[(F,0,16),(F,1,5),(T,1,10)],[(F,0,16),(F,1,5),(T,1,10)],[(F,0,1),(T,1,5)],[(F,0,1),(T,1,5)],[(F,1,1),(T,0,2)],[(F,1,1),(T,0,2)],[(F,0,16),(F,1,5),(T,0,10)],[(F,0,16),(F,1,5),(T,0,10)],[(F,0,1),(T,0,5)],[(F,0,1),(T,0,5)],[(F,0,16),(F,1,5),(T,0,5)],[(F,0,16),(F,1,5),(T,0,5)],[(F,2,1),(T,0,2)],[(F,2,1),(T,1,2)],[(F,0,1),(T,0,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,3,1)],[(F,0,1),(T,2,1)],[],[(F,2,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,0,1),(T,2,1)],[(F,0,16),(F,1,5),(T,1,10)],[(F,0,1),(T,2,1)],[(F,0,16),(F,1,5),(T,1,10)],[(F,0,1),(T,1,1)]],
[[(F,1,1),(T,3,5)],[(F,0,1),(T,1,2)],[(F,0,5),(F,1,16),(T,1,10)],[(F,0,5),(F,1,16),(T,1,10)],[(F,1,1),(T,1,5)],[(F,1,1),(T,1,5)],[(F,0,1),(T,0,2)],[(F,0,1),(T,0,2)],[(F,0,5),(F,1,16),(T,0,10)],[(F,0,5),(F,1,16),(T,0,10)],[(F,1,1),(T,0,5)],[(F,1,1),(T,0,5)],[(F,0,1),(T,3,2)],[(F,0,1),(T,2,2)],[(F,0,5),(F,1,16),(T,1,5)],[(F,0,5),(F,1,16),(T,0,5)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[(F,0,1),(T,2,1)],[(F,1,1),(T,2,1)],[(F,0,1),(T,2,1)],[],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,1,1),(T,2,1)],[(F,0,5),(F,1,16),(T,1,10)],[(F,1,1),(T,2,1)],[(F,0,5),(F,1,16),(T,1,10)],[(F,0,1),(T,0,2)]],
[[(F,0,2),(F,1,1),(T,3,16)],[(F,1,1),(T,0,2)],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,2),(F,1,1),(T,1,16)],[(F,0,2),(F,1,1),(T,1,16)],[(F,1,1),(T,1,2)],[(F,1,1),(T,1,2)],[(F,0,1),(T,0,1)],[(F,0,1),(T,0,1)],[(F,0,2),(F,1,1),(T,0,16)],[(F,0,2),(F,1,1),(T,0,16)],[(F,0,2),(T,0,1)],[(F,0,2),(T,0,1)],[(F,0,2),(T,1,1)],[(F,0,2),(T,0,1)],[(F,0,10),(F,1,5),(T,0,16)],[(F,0,10),(F,1,5),(T,0,16)],[(F,2,2),(T,0,1)],[(F,2,2),(T,1,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[],[(F,2,1),(T,0,1)],[(F,3,1),(T,0,1)],[(F,2,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,10),(F,1,5),(T,1,16)]],
[[(F,0,2),(F,1,1),(T,3,16)],[(F,1,1),(T,0,2)],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,2),(F,1,1),(T,1,16)],[(F,0,2),(F,1,1),(T,1,16)],[(F,1,1),(T,1,2)],[(F,1,1),(T,1,2)],[(F,0,1),(T,0,1)],[(F,0,1),(T,0,1)],[(F,0,2),(F,1,1),(T,0,16)],[(F,0,2),(F,1,1),(T,0,16)],[(F,0,2),(T,0,1)],[(F,0,2),(T,0,1)],[(F,0,2),(T,1,1)],[(F,0,2),(T,0,1)],[(F,0,2),(T,3,1)],[(F,0,2),(T,2,1)],[(F,0,10),(F,1,5),(T,1,16)],[(F,0,10),(F,1,5),(T,0,16)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[(F,0,1),(T,2,1)],[],[(F,0,1),(T,2,1)],[(F,2,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,10),(F,1,5),(T,1,16)]],
[[(F,0,1),(F,1,2),(T,3,16)],[(F,0,1),(T,0,2)],[(F,1,1),(T,1,1)],[(F,1,1),(T,1,1)],[(F,0,1),(F,1,2),(T,1,16)],[(F,0,1),(F,1,2),(T,1,16)],[(F,0,1),(T,1,2)],[(F,0,1),(T,1,2)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,0,1),(F,1,2),(T,0,16)],[(F,0,1),(F,1,2),(T,0,16)],[(F,0,1),(T,1,2)],[(F,0,1),(T,1,2)],[(F,0,1),(T,0,2)],[(F,0,1),(T,1,2)],[(F,0,5),(F,1,10),(T,0,16)],[(F,0,5),(F,1,10),(T,0,16)],[(F,2,2),(T,0,1)],[(F,2,2),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,3,1)],[(F,0,1),(T,2,1)],[],[(F,2,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,0,5),(F,1,10),(T,1,16)]],
[[(F,0,2),(F,1,1),(T,3,16)],[(F,1,1),(T,0,2)],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,2),(F,1,1),(T,1,16)],[(F,0,2),(F,1,1),(T,1,16)],[(F,1,1),(T,1,2)],[(F,1,1),(T,1,2)],[(F,0,1),(T,0,1)],[(F,0,1),(T,0,1)],[(F,0,2),(F,1,1),(T,0,16)],[(F,0,2),(F,1,1),(T,0,16)],[(F,0,2),(T,0,1)],[(F,0,2),(T,0,1)],[(F,0,2),(T,1,1)],[(F,0,2),(T,0,1)],[(F,0,2),(T,3,1)],[(F,0,2),(T,2,1)],[(F,0,10),(F,1,5),(T,1,16)],[(F,0,10),(F,1,5),(T,0,16)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[(F,0,1),(T,2,1)],[(F,1,1),(T,2,1)],[(F,0,1),(T,2,1)],[],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,10),(F,1,5),(T,1,16)]],
[[(F,0,1),(T,3,5)],[(F,0,8),(F,1,5),(T,0,5)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,0,1),(T,1,5)],[(F,0,1),(T,1,5)],[(F,0,8),(F,1,5),(T,1,5)],[(F,0,8),(F,1,5),(T,1,5)],[(F,1,1),(T,1,1)],[(F,1,1),(T,1,1)],[(F,0,1),(T,0,5)],[(F,0,1),(T,0,5)],[(F,0,8),(F,1,5),(T,1,5)],[(F,3,2),(T,0,1)],[(F,0,8),(F,1,5),(T,0,5)],[(F,3,2),(T,0,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,16),(F,1,10),(T,0,5)],[(F,0,16),(F,1,10),(T,0,5)],[(F,2,1),(T,0,1)],[(F,2,1),(T,1,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[],[(F,2,1),(T,0,1)],[(F,3,1),(T,0,1)],[(F,2,1),(T,0,1)],[(F,0,1),(T,1,1)]],
[[(F,0,1),(T,3,5)],[(F,0,8),(F,1,5),(T,0,5)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,0,1),(T,1,5)],[(F,0,1),(T,1,5)],[(F,0,8),(F,1,5),(T,1,5)],[(F,0,8),(F,1,5),(T,1,5)],[(F,1,1),(T,1,1)],[(F,1,1),(T,1,1)],[(F,0,1),(T,0,5)],[(F,0,1),(T,0,5)],[(F,0,8),(F,1,5),(T,1,5)],[(F,2,2),(T,0,1)],[(F,0,8),(F,1,5),(T,0,5)],[(F,2,2),(T,0,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,3,1)],[(F,0,1),(T,2,1)],[(F,0,16),(F,1,10),(T,1,5)],[(F,0,16),(F,1,10),(T,0,5)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[(F,0,1),(T,2,1)],[],[(F,0,1),(T,2,1)],[(F,2,1),(T,1,1)],[(F,0,1),(T,1,1)]],
[[(F,1,1),(T,3,5)],[(F,0,5),(F,1,8),(T,0,5)],[(F,0,1),(T,0,1)],[(F,0,1),(T,0,1)],[(F,1,1),(T,1,5)],[(F,1,1),(T,1,5)],[(F,0,5),(F,1,8),(T,1,5)],[(F,0,5),(F,1,8),(T,1,5)],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,1,1),(T,0,5)],[(F,1,1),(T,0,5)],[(F,0,5),(F,1,8),(T,1,5)],[(F,0,5),(F,1,8),(T,1,5)],[(F,0,5),(F,1,8),(T,0,5)],[(F,0,5),(F,1,8),(T,1,5)],[(F,0,2),(T,1,1)],[(F,0,2),(T,1,1)],[(F,0,2),(T,0,1)],[(F,0,2),(T,1,1)],[(F,0,10),(F,1,16),(T,0,5)],[(F,0,10),(F,1,16),(T,0,5)],[(F,2,1),(T,0,1)],[(F,2,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,3,1)],[(F,0,1),(T,2,1)],[],[(F,2,1),(T,0,1)],[(F,1,1),(T,1,1)]],
[[(F,0,1),(T,3,5)],[(F,0,8),(F,1,5),(T,0,5)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,0,1),(T,1,5)],[(F,0,1),(T,1,5)],[(F,0,8),(F,1,5),(T,1,5)],[(F,0,8),(F,1,5),(T,1,5)],[(F,1,1),(T,1,1)],[(F,1,1),(T,1,1)],[(F,0,1),(T,0,5)],[(F,0,1),(T,0,5)],[(F,0,8),(F,1,5),(T,1,5)],[(F,0,8),(F,1,5),(T,1,5)],[(F,0,8),(F,1,5),(T,0,5)],[(F,0,8),(F,1,5),(T,1,5)],[(F,0,1),(T,0,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,3,1)],[(F,0,1),(T,2,1)],[(F,0,16),(F,1,10),(T,1,5)],[(F,0,16),(F,1,10),(T,0,5)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[(F,0,1),(T,2,1)],[(F,1,1),(T,2,1)],[(F,0,1),(T,2,1)],[],[(F,0,1),(T,1,1)]],
[[(F,1,1),(T,2,5)],[(F,0,1),(T,0,1)],[(F,0,5),(F,1,8),(T,0,5)],[(F,0,5),(F,1,8),(T,0,5)],[(F,1,1),(T,0,5)],[(F,1,1),(T,0,5)],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,5),(F,1,8),(T,1,5)],[(F,0,5),(F,1,8),(T,1,5)],[(F,1,1),(T,1,5)],[(F,1,1),(T,1,5)],[(F,0,1),(T,1,1)],[(F,0,1),(T,1,1)],[(F,0,1),(T,0,1)],[(F,0,1),(T,1,1)],[(F,0,10),(F,1,16),(T,1,5)],[(F,0,10),(F,1,16),(T,1,5)],[(F,0,10),(F,1,16),(T,0,5)],[(F,0,10),(F,1,16),(T,1,5)],[(F,0,2),(T,0,1)],[(F,0,2),(T,0,1)],[(F,0,2),(T,1,1)],[(F,0,2),(T,0,1)],[(F,0,5),(F,1,8),(T,0,5)],[(F,0,5),(F,1,8),(T,0,5)],[(F,0,5),(F,1,8),(T,1,5)],[(F,0,5),(F,1,8),(T,0,5)],[(F,1,1),(T,0,1)],[(F,1,1),(T,0,1)],[(F,1,1),(T,1,1)],[(F,1,1),(T,0,1)],[]]]

def cfg : GalCert.Cfg 10 := ⟨adj, (0, 0, 9), 20, regsData, certsData, 0, 9⟩

set_option maxRecDepth 100000 in
theorem hc : cfg.check = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem hV : cfg.vbound 55 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,6,12,18,22,28,34,38,44,50,56,62,68,74,78,84,90,94,100,106,112,118,124,130,134,140,146,150,156,162,168,174,180,186,190,196,202,206,212,218,224,230,236,242,246,252,258,262,268,274,280,286,292,298,302,308,314,318,324,330,336,342,348,354,358,364,370,374,380,386,392,398,404,410,414,420,426,430,436,442,448,454,460,466,470,476,482,486,492,498,504,510,516,522,526,532,538,542,548,554,560,566,572,578,582,588,594]

set_option maxRecDepth 100000 in
theorem hAv : (List.range 107).map cfg.Af = Avals := by decide +kernel

set_option maxHeartbeats 0 in
theorem hrec : ∀ k, (([(1, 11), (-2, 10), (2, 9), (-2, 8), (2, 7), (-2, 6), (2, 5), (-2, 4), (2, 3), (-2, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
theorem hgfw : ∀ n < 55 + 2 * cfg.L, ((GalCert.csOf [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] 11).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem hsmall : ∀ n < 11, GalCert.conv a [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] n = ([1, 4, 2, 4, 0, 6, 0, 4, 2, 4, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else if n < 107 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · have h0 : n ≠ 0 := by omega
      rw [if_neg h0]
      split_ifs with h2
      · rw [ha n h, GalCert.Cfg.A_of_list hAv h2]
      · exact ha n h
  rw [e]
  decide +kernel

end P315732

open PowerSeries OMA.S_oeis_a315732 in
theorem OMA.solution : type_of% @OMA.S_oeis_a315732.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    have h := P315732.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    simp (disch := omega) only [Nat.reduceSubDiff, P315732.ha]
    linarith
  · have hD : ((X - 1)^2*(X^4 - X^3 + X^2 - X + 1)*(X^4 + X^3 + X^2 + X + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^10 + 4*X^9 + 2*X^8 + 4*X^7 + 6*X^5 + 4*X^3 + 2*X^2 + 4*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 4, 2, 4, 0, 6, 0, 4, 2, 4, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P315732.hc P315732.hV a P315732.ha _ _ 11 (by decide) (by decide) P315732.hgfw P315732.hsmall
