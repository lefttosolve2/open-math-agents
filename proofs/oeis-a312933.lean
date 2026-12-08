import OMAStatements.S_oeis_a312933
import Mathlib

/-!
Proof of the conjectured recurrence and generating function for A312933.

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
      C.okPred R B (kkOf c) (jjOf c) (C.expPred r R B (kkOf c) (jjOf c) (B.pred.getD c (.f Tgt.dflt)))) &&
  (List.range R.bases.length).all (fun b2 =>
    decide (b2 = b) || !(decide ((C.bas r b2).x = B.x ∧ (C.bas r b2).y = B.y ∧ (C.bas r b2).i = B.i)))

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
  (List.range C.regs.length).all (fun r => okRegCoord (C.reg r) && okCost C.L (C.reg r) &&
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
  base : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.okBase r b = true
  cert : ∀ r1 < C.regs.length, ∀ r2 < C.regs.length, r1 ≠ r2 → C.hasCert r1 r2 = true

theorem facts (hc : C.check = true) : Facts C := by
  unfold check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.1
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
    (∀ b2 < (C.reg r).bases.length, (C.bas r b2).x = (C.bas r b).x → (C.bas r b2).y = (C.bas r b).y →
      (C.bas r b2).i = (C.bas r b).i → b2 = b) := by
  unfold okBase at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨hz, hco⟩, hk⟩, h0⟩, ho⟩, hp⟩, hd⟩ := h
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
  · intro b2 hb2 hx hy hi
    have := all_range hd hb2
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    rcases this with h | h
    · exact h
    · exact absurd ⟨hx, hy, hi⟩ h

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

theorem dec_inj (hc : C.check = true) {r b k j r' b' k' j' : ℕ} (hv : C.Valid r b k j)
    (hv' : C.Valid r' b' k' j') (h : C.dec r b k j = C.dec r' b' k' j') :
    r = r' ∧ b = b' ∧ k = k' ∧ j = j' := by
  have F := facts C hc
  by_cases hr : r = r'
  · subst hr
    refine ⟨rfl, ?_⟩
    obtain ⟨hr, hb, hk1, hj1⟩ := hv
    obtain ⟨-, hb', hk1', hj1'⟩ := hv'
    obtain ⟨-, hco, hK, -, -, -, hd⟩ := okBase_parts (F.base r hr b hb)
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
    exact (hd b' hb' (by linarith) (by linarith) hi.symm).symm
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

namespace P312933
open OMA.S_oeis_a312933

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 12) := [
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨0, 0, 0, 10, [[.g 10 0], [.g 10 1], [.g 12 14], [.g 5 0]], [.f ⟨10, 1, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨0, 0, 1, 9, [[.g 10 1], [.s 3], [.g 5 0], [.g 5 1]], [.s 3 1]⟩,
    ⟨0, 0, 2, 1, [[.g 10 2], [.s 4], [.g 21 0], [.g 5 2]], [.s 4 1]⟩,
    ⟨0, 0, 3, 8, [[.g 10 3], [.s 1], [.s 5], [.g 5 3]], [.s 5 1]⟩,
    ⟨0, 0, 4, 0, [[.g 10 4], [.s 2], [.s 6], [.g 5 4]], [.g 0 0]⟩,
    ⟨0, 0, 5, 7, [[.g 10 5], [.s 3], [.s 7], [.g 5 5]], [.s 7 1]⟩,
    ⟨0, 0, 6, 1, [[.g 10 6], [.g 10 9], [.s 4], [.s 9], [.g 5 6]], [.s 4 2]⟩,
    ⟨0, 0, 7, 6, [[.g 10 7], [.s 5], [.s 8], [.g 5 7], [.g 5 8]], [.s 8 2]⟩,
    ⟨0, 0, 8, 5, [[.g 10 7], [.g 10 8], [.s 7], [.s 10], [.g 5 8]], [.s 10 2]⟩,
    ⟨0, 0, 9, 2, [[.g 10 9], [.s 6], [.s 11], [.g 5 6], [.g 5 9]], [.s 6 3]⟩,
    ⟨0, 0, 10, 4, [[.g 10 10], [.g 10 11], [.s 8], [.s 11], [.g 5 10]], [.f ⟨10, 11, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨0, 0, 11, 3, [[.g 10 11], [.s 9], [.s 10], [.g 5 10], [.g 5 11]], [.s 9 2]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(1, -1, 0), (-1, 1, 0), (-1, -1, 1), (1, 1, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-1, -1, 0, 22, [[.g 28 0], [.g 28 1], [.g 12 2], [.g 12 12]], [.f ⟨28, 1, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-1, -1, 1, 21, [[.g 28 1], [.s 3], [.g 12 12], [.g 12 13]], [.s 3 1]⟩,
    ⟨-1, -1, 2, 11, [[.g 28 2], [.s 4], [.g 10 0], [.g 12 14]], [.f ⟨10, 0, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-1, -1, 3, 20, [[.g 28 3], [.s 1], [.s 5], [.g 12 15]], [.s 5 1]⟩,
    ⟨-1, -1, 4, 12, [[.g 28 4], [.s 2], [.s 6], [.g 12 16]], [.s 2 1]⟩,
    ⟨-1, -1, 5, 19, [[.g 28 5], [.s 3], [.s 7], [.g 12 17]], [.s 7 1]⟩,
    ⟨-1, -1, 6, 13, [[.g 28 6], [.g 28 9], [.s 4], [.s 9], [.g 12 18]], [.s 4 2]⟩,
    ⟨-1, -1, 7, 18, [[.g 28 7], [.s 5], [.s 8], [.g 12 19], [.g 12 20]], [.s 8 2]⟩,
    ⟨-1, -1, 8, 17, [[.g 28 7], [.g 28 8], [.s 7], [.s 10], [.g 12 20]], [.s 10 2]⟩,
    ⟨-1, -1, 9, 14, [[.g 28 9], [.s 6], [.s 11], [.g 12 18], [.g 12 21]], [.s 6 3]⟩,
    ⟨-1, -1, 10, 16, [[.g 28 10], [.g 28 11], [.s 8], [.s 11], [.g 12 22]], [.f ⟨28, 11, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨-1, -1, 11, 15, [[.g 28 11], [.s 9], [.s 10], [.g 12 22], [.g 12 23]], [.s 9 2]⟩]⟩,
  ⟨1, -2, -2, 0, 0, [(1, -1, 0), (-1, 1, 0), (-1, -1, 4)], -1, -1, 4, 4, 0, 0, 0, 0, 24, 0, 0, 0,
   [⟨-2, -2, 0, 34, [[.g 30 12, .f ⟨30, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.g 30 13, .f ⟨30, 13, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨12, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 14, 1, 0, 2, 0, 0, 0, 0⟩], [.g 12 0, .f ⟨12, 0, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨30, 13, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨30, 13, 1, 0, 1, 0, 0, 0, 2⟩]⟩,
    ⟨-2, -2, 1, 33, [[.g 30 13, .f ⟨30, 13, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3, .s 3], [.g 12 0, .f ⟨12, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.g 12 1, .f ⟨12, 1, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 3 1, .s 3 1]⟩,
    ⟨-2, -2, 2, 23, [[.g 30 14, .f ⟨30, 14, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4, .s 4], [.g 28 0, .f ⟨30, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.g 12 2, .f ⟨12, 2, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨28, 0, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨30, 0, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-2, -2, 3, 32, [[.g 30 15, .f ⟨30, 15, 1, 0, 1, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 5, .s 5], [.g 12 3, .f ⟨12, 3, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 5 1, .s 5 1]⟩,
    ⟨-2, -2, 4, 24, [[.g 30 16, .f ⟨30, 16, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2, .s 2], [.s 6, .s 6], [.g 12 4, .f ⟨12, 4, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 2 1, .s 2 1]⟩,
    ⟨-2, -2, 5, 31, [[.g 30 17, .f ⟨30, 17, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3, .s 3], [.s 7, .s 7], [.g 12 5, .f ⟨12, 5, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 7 1, .s 7 1]⟩,
    ⟨-2, -2, 6, 25, [[.g 30 18, .f ⟨30, 18, 1, 0, 1, 0, 0, 0, 0⟩], [.g 30 21, .f ⟨30, 21, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4, .s 4], [.s 9, .s 9], [.g 12 6, .f ⟨12, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 4 2, .s 4 2]⟩,
    ⟨-2, -2, 7, 30, [[.g 30 19, .f ⟨30, 19, 1, 0, 1, 0, 0, 0, 0⟩], [.s 5, .s 5], [.s 8, .s 8], [.g 12 7, .f ⟨12, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.g 12 8, .f ⟨12, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 8 2, .s 8 2]⟩,
    ⟨-2, -2, 8, 29, [[.g 30 19, .f ⟨30, 19, 1, 0, 1, 0, 0, 0, 0⟩], [.g 30 20, .f ⟨30, 20, 1, 0, 1, 0, 0, 0, 0⟩], [.s 7, .s 7], [.s 10, .s 10], [.g 12 8, .f ⟨12, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 10 2, .s 10 2]⟩,
    ⟨-2, -2, 9, 26, [[.g 30 21, .f ⟨30, 21, 1, 0, 1, 0, 0, 0, 0⟩], [.s 6, .s 6], [.s 11, .s 11], [.g 12 6, .f ⟨12, 6, 1, 0, 1, 0, 0, 0, 0⟩], [.g 12 9, .f ⟨12, 9, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 6 3, .s 6 3]⟩,
    ⟨-2, -2, 10, 28, [[.g 30 22, .f ⟨30, 22, 1, 0, 1, 0, 0, 0, 0⟩], [.g 30 23, .f ⟨30, 23, 1, 0, 1, 0, 0, 0, 0⟩], [.s 8, .s 8], [.s 11, .s 11], [.g 12 10, .f ⟨12, 10, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨30, 23, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨30, 23, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨-2, -2, 11, 27, [[.g 30 23, .f ⟨30, 23, 1, 0, 1, 0, 0, 0, 0⟩], [.s 9, .s 9], [.s 10, .s 10], [.g 12 10, .f ⟨12, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.g 12 11, .f ⟨12, 11, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 9 2, .s 9 2]⟩,
    ⟨-3, -3, 0, 46, [[.g 30 0, .f ⟨30, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.g 30 1, .f ⟨30, 1, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨12, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 2, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨12, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 12, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨30, 1, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨30, 1, 1, 0, 1, 0, 0, 0, 2⟩]⟩,
    ⟨-3, -3, 1, 45, [[.g 30 1, .f ⟨30, 1, 1, 0, 1, 0, 0, 0, 0⟩], [.s 15, .s 15], [.f ⟨12, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 12, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨12, 13, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 13, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 15 1, .s 15 1]⟩,
    ⟨-3, -3, 2, 35, [[.g 30 2, .f ⟨30, 2, 1, 0, 1, 0, 0, 0, 0⟩], [.s 16, .s 16], [.g 30 12, .f ⟨30, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨12, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 14, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨30, 12, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨30, 12, 1, 0, 1, 0, 0, 0, 2⟩]⟩,
    ⟨-3, -3, 3, 44, [[.g 30 3, .f ⟨30, 3, 1, 0, 1, 0, 0, 0, 0⟩], [.s 13, .s 13], [.s 17, .s 17], [.f ⟨12, 15, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 15, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 17 1, .s 17 1]⟩,
    ⟨-3, -3, 4, 36, [[.g 30 4, .f ⟨30, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.s 14, .s 14], [.s 18, .s 18], [.f ⟨12, 16, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 16, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 14 1, .s 14 1]⟩,
    ⟨-3, -3, 5, 43, [[.g 30 5, .f ⟨30, 5, 1, 0, 1, 0, 0, 0, 0⟩], [.s 15, .s 15], [.s 19, .s 19], [.f ⟨12, 17, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 17, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 19 1, .s 19 1]⟩,
    ⟨-3, -3, 6, 37, [[.g 30 6, .f ⟨30, 6, 1, 0, 1, 0, 0, 0, 0⟩], [.g 30 9, .f ⟨30, 9, 1, 0, 1, 0, 0, 0, 0⟩], [.s 16, .s 16], [.s 21, .s 21], [.f ⟨12, 18, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 18, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 16 2, .s 16 2]⟩,
    ⟨-3, -3, 7, 42, [[.g 30 7, .f ⟨30, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.s 17, .s 17], [.s 20, .s 20], [.f ⟨12, 19, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 19, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨12, 20, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 20, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 20 2, .s 20 2]⟩,
    ⟨-3, -3, 8, 41, [[.g 30 7, .f ⟨30, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.g 30 8, .f ⟨30, 8, 1, 0, 1, 0, 0, 0, 0⟩], [.s 19, .s 19], [.s 22, .s 22], [.f ⟨12, 20, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 20, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 22 2, .s 22 2]⟩,
    ⟨-3, -3, 9, 38, [[.g 30 9, .f ⟨30, 9, 1, 0, 1, 0, 0, 0, 0⟩], [.s 18, .s 18], [.s 23, .s 23], [.f ⟨12, 18, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 18, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨12, 21, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 21, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 18 3, .s 18 3]⟩,
    ⟨-3, -3, 10, 40, [[.g 30 10, .f ⟨30, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.g 30 11, .f ⟨30, 11, 1, 0, 1, 0, 0, 0, 0⟩], [.s 20, .s 20], [.s 23, .s 23], [.f ⟨12, 22, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 22, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨30, 11, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨30, 11, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨-3, -3, 11, 39, [[.g 30 11, .f ⟨30, 11, 1, 0, 1, 0, 0, 0, 0⟩], [.s 21, .s 21], [.s 22, .s 22], [.f ⟨12, 22, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 22, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨12, 23, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 23, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 21 2, .s 21 2]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(1, 2, 0), (-1, -2, 0), (2, -1, 1), (-2, 1, -5)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨2, -1, 0, 22, [[.g 13 0], [.g 13 1], [.g 14 98], [.g 15 0]], [.f ⟨13, 1, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨2, -1, 1, 21, [[.g 13 1], [.s 3], [.g 15 0], [.g 15 1]], [.s 3 1]⟩,
    ⟨2, -1, 2, 11, [[.g 13 2], [.s 4], [.g 5 12], [.g 15 2]], [.f ⟨5, 12, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨2, -1, 3, 20, [[.g 13 3], [.s 1], [.s 5], [.g 15 3]], [.s 5 1]⟩,
    ⟨2, -1, 4, 12, [[.g 13 4], [.s 2], [.s 6], [.g 15 4]], [.s 2 1]⟩,
    ⟨2, -1, 5, 19, [[.g 13 5], [.s 3], [.s 7], [.g 15 5]], [.s 7 1]⟩,
    ⟨2, -1, 6, 13, [[.g 13 6], [.g 13 9], [.s 4], [.s 9], [.g 15 6]], [.s 4 2]⟩,
    ⟨2, -1, 7, 18, [[.g 13 7], [.s 5], [.s 8], [.g 15 7], [.g 15 8]], [.s 8 2]⟩,
    ⟨2, -1, 8, 17, [[.g 13 7], [.g 13 8], [.s 7], [.s 10], [.g 15 8]], [.s 10 2]⟩,
    ⟨2, -1, 9, 14, [[.g 13 9], [.s 6], [.s 11], [.g 15 6], [.g 15 9]], [.s 6 3]⟩,
    ⟨2, -1, 10, 16, [[.g 13 10], [.g 13 11], [.s 8], [.s 11], [.g 15 10]], [.f ⟨13, 11, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨2, -1, 11, 15, [[.g 13 11], [.s 9], [.s 10], [.g 15 10], [.g 15 11]], [.s 9 2]⟩]⟩,
  ⟨1, 4, -2, 0, 0, [(1, 2, 0), (-1, -2, 0), (2, -1, 10)], 2, -1, 10, 10, 0, 0, 0, 0, 24, 0, 0, 0,
   [⟨4, -2, 0, 34, [[.g 13 12, .f ⟨13, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.g 13 13, .f ⟨13, 13, 1, 0, 1, 0, 0, 0, 0⟩], [.g 14 134, .f ⟨14, 134, 0, 0, 0, 1, 0, 1, 0⟩], [.g 16 0, .f ⟨16, 0, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨13, 13, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨13, 13, 1, 0, 1, 0, 0, 0, 2⟩]⟩,
    ⟨4, -2, 1, 33, [[.g 13 13, .f ⟨13, 13, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3, .s 3], [.g 16 0, .f ⟨16, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.g 16 1, .f ⟨16, 1, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 3 1, .s 3 1]⟩,
    ⟨4, -2, 2, 23, [[.g 13 14, .f ⟨13, 14, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4, .s 4], [.g 17 0, .f ⟨18, 24, 1, 0, 0, 0, 0, 0, 0⟩], [.g 16 2, .f ⟨16, 2, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨17, 0, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨18, 24, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨4, -2, 3, 32, [[.g 13 15, .f ⟨13, 15, 1, 0, 1, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 5, .s 5], [.g 16 3, .f ⟨16, 3, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 5 1, .s 5 1]⟩,
    ⟨4, -2, 4, 24, [[.g 13 16, .f ⟨13, 16, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2, .s 2], [.s 6, .s 6], [.g 16 4, .f ⟨16, 4, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 2 1, .s 2 1]⟩,
    ⟨4, -2, 5, 31, [[.g 13 17, .f ⟨13, 17, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3, .s 3], [.s 7, .s 7], [.g 16 5, .f ⟨16, 5, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 7 1, .s 7 1]⟩,
    ⟨4, -2, 6, 25, [[.g 13 18, .f ⟨13, 18, 1, 0, 1, 0, 0, 0, 0⟩], [.g 13 21, .f ⟨13, 21, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4, .s 4], [.s 9, .s 9], [.g 16 6, .f ⟨16, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 4 2, .s 4 2]⟩,
    ⟨4, -2, 7, 30, [[.g 13 19, .f ⟨13, 19, 1, 0, 1, 0, 0, 0, 0⟩], [.s 5, .s 5], [.s 8, .s 8], [.g 16 7, .f ⟨16, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.g 16 8, .f ⟨16, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 8 2, .s 8 2]⟩,
    ⟨4, -2, 8, 29, [[.g 13 19, .f ⟨13, 19, 1, 0, 1, 0, 0, 0, 0⟩], [.g 13 20, .f ⟨13, 20, 1, 0, 1, 0, 0, 0, 0⟩], [.s 7, .s 7], [.s 10, .s 10], [.g 16 8, .f ⟨16, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 10 2, .s 10 2]⟩,
    ⟨4, -2, 9, 26, [[.g 13 21, .f ⟨13, 21, 1, 0, 1, 0, 0, 0, 0⟩], [.s 6, .s 6], [.s 11, .s 11], [.g 16 6, .f ⟨16, 6, 1, 0, 1, 0, 0, 0, 0⟩], [.g 16 9, .f ⟨16, 9, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 6 3, .s 6 3]⟩,
    ⟨4, -2, 10, 28, [[.g 13 22, .f ⟨13, 22, 1, 0, 1, 0, 0, 0, 0⟩], [.g 13 23, .f ⟨13, 23, 1, 0, 1, 0, 0, 0, 0⟩], [.s 8, .s 8], [.s 11, .s 11], [.g 16 10, .f ⟨16, 10, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨13, 23, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨13, 23, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨4, -2, 11, 27, [[.g 13 23, .f ⟨13, 23, 1, 0, 1, 0, 0, 0, 0⟩], [.s 9, .s 9], [.s 10, .s 10], [.g 16 10, .f ⟨16, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.g 16 11, .f ⟨16, 11, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 9 2, .s 9 2]⟩,
    ⟨6, -3, 0, 46, [[.f ⟨13, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 0, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨13, 1, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 1, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨14, 98, 0, 0, 0, 0, 0, 1, 0⟩, .f ⟨14, 98, 0, 0, 0, 1, 0, 2, 0⟩], [.g 16 12, .f ⟨16, 12, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨13, 1, 0, 0, 1, 0, 0, 0, 2⟩, .f ⟨13, 1, 1, 0, 2, 0, 0, 0, 2⟩]⟩,
    ⟨6, -3, 1, 45, [[.f ⟨13, 1, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 1, 1, 0, 2, 0, 0, 0, 0⟩], [.s 15, .s 15], [.g 16 12, .f ⟨16, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.g 16 13, .f ⟨16, 13, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 15 1, .s 15 1]⟩,
    ⟨6, -3, 2, 35, [[.f ⟨13, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 2, 1, 0, 2, 0, 0, 0, 0⟩], [.s 16, .s 16], [.g 18 0, .f ⟨18, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.g 16 14, .f ⟨16, 14, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨18, 0, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨18, 0, 1, 0, 1, 0, 0, 0, 2⟩]⟩,
    ⟨6, -3, 3, 44, [[.f ⟨13, 3, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 3, 1, 0, 2, 0, 0, 0, 0⟩], [.s 13, .s 13], [.s 17, .s 17], [.g 16 15, .f ⟨16, 15, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 17 1, .s 17 1]⟩,
    ⟨6, -3, 4, 36, [[.f ⟨13, 4, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 4, 1, 0, 2, 0, 0, 0, 0⟩], [.s 14, .s 14], [.s 18, .s 18], [.g 16 16, .f ⟨16, 16, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 14 1, .s 14 1]⟩,
    ⟨6, -3, 5, 43, [[.f ⟨13, 5, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 5, 1, 0, 2, 0, 0, 0, 0⟩], [.s 15, .s 15], [.s 19, .s 19], [.g 16 17, .f ⟨16, 17, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 19 1, .s 19 1]⟩,
    ⟨6, -3, 6, 37, [[.f ⟨13, 6, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 6, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨13, 9, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 9, 1, 0, 2, 0, 0, 0, 0⟩], [.s 16, .s 16], [.s 21, .s 21], [.g 16 18, .f ⟨16, 18, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 16 2, .s 16 2]⟩,
    ⟨6, -3, 7, 42, [[.f ⟨13, 7, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 7, 1, 0, 2, 0, 0, 0, 0⟩], [.s 17, .s 17], [.s 20, .s 20], [.g 16 19, .f ⟨16, 19, 1, 0, 1, 0, 0, 0, 0⟩], [.g 16 20, .f ⟨16, 20, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 20 2, .s 20 2]⟩,
    ⟨6, -3, 8, 41, [[.f ⟨13, 7, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 7, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨13, 8, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 8, 1, 0, 2, 0, 0, 0, 0⟩], [.s 19, .s 19], [.s 22, .s 22], [.g 16 20, .f ⟨16, 20, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 22 2, .s 22 2]⟩,
    ⟨6, -3, 9, 38, [[.f ⟨13, 9, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 9, 1, 0, 2, 0, 0, 0, 0⟩], [.s 18, .s 18], [.s 23, .s 23], [.g 16 18, .f ⟨16, 18, 1, 0, 1, 0, 0, 0, 0⟩], [.g 16 21, .f ⟨16, 21, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 18 3, .s 18 3]⟩,
    ⟨6, -3, 10, 40, [[.f ⟨13, 10, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 10, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨13, 11, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 11, 1, 0, 2, 0, 0, 0, 0⟩], [.s 20, .s 20], [.s 23, .s 23], [.g 16 22, .f ⟨16, 22, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨13, 11, 0, 0, 1, 0, 0, 0, 3⟩, .f ⟨13, 11, 1, 0, 2, 0, 0, 0, 3⟩]⟩,
    ⟨6, -3, 11, 39, [[.f ⟨13, 11, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 11, 1, 0, 2, 0, 0, 0, 0⟩], [.s 21, .s 21], [.s 22, .s 22], [.g 16 22, .f ⟨16, 22, 1, 0, 1, 0, 0, 0, 0⟩], [.g 16 23, .f ⟨16, 23, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 21 2, .s 21 2]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 1), (-1, 0, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨1, 0, 0, 10, [[.g 0 0], [.g 0 1], [.g 13 2], [.s 12]], [.f ⟨0, 1, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨1, 0, 1, 9, [[.g 0 1], [.s 3], [.s 12], [.s 13]], [.s 3 1]⟩,
    ⟨1, 0, 2, 2, [[.g 0 2], [.s 4], [.g 7 0], [.s 14]], [.f ⟨0, 2, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨1, 0, 3, 8, [[.g 0 3], [.s 1], [.s 5], [.s 15]], [.s 5 1]⟩,
    ⟨1, 0, 4, 1, [[.g 0 4], [.s 2], [.s 6], [.s 16]], [.f ⟨0, 4, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨1, 0, 5, 7, [[.g 0 5], [.s 3], [.s 7], [.s 17]], [.s 7 1]⟩,
    ⟨1, 0, 6, 2, [[.g 0 6], [.g 0 9], [.s 4], [.s 9], [.s 18]], [.f ⟨0, 6, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨1, 0, 7, 6, [[.g 0 7], [.s 5], [.s 8], [.s 19], [.s 20]], [.s 8 2]⟩,
    ⟨1, 0, 8, 5, [[.g 0 7], [.g 0 8], [.s 7], [.s 10], [.s 20]], [.s 10 2]⟩,
    ⟨1, 0, 9, 3, [[.g 0 9], [.s 6], [.s 11], [.s 18], [.s 21]], [.f ⟨0, 9, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨1, 0, 10, 4, [[.g 0 10], [.g 0 11], [.s 8], [.s 11], [.s 22]], [.f ⟨0, 11, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨1, 0, 11, 4, [[.g 0 11], [.s 9], [.s 10], [.s 22], [.s 23]], [.f ⟨0, 11, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨2, 0, 0, 10, [[.s 0], [.s 1], [.g 3 2], [.g 6 0]], [.s 1 2]⟩,
    ⟨2, 0, 1, 10, [[.s 1], [.s 15], [.g 6 0], [.g 6 1]], [.s 1 3]⟩,
    ⟨2, 0, 2, 3, [[.s 2], [.s 16], [.g 19 0], [.g 6 2]], [.s 2 3]⟩,
    ⟨2, 0, 3, 9, [[.s 3], [.s 13], [.s 17], [.g 6 3]], [.s 3 3]⟩,
    ⟨2, 0, 4, 2, [[.s 4], [.s 14], [.s 18], [.g 6 4]], [.s 4 3]⟩,
    ⟨2, 0, 5, 8, [[.s 5], [.s 15], [.s 19], [.g 6 5]], [.s 5 3]⟩,
    ⟨2, 0, 6, 3, [[.s 6], [.s 9], [.s 16], [.s 21], [.g 6 6]], [.s 6 4]⟩,
    ⟨2, 0, 7, 7, [[.s 7], [.s 17], [.s 20], [.g 6 7], [.g 6 8]], [.s 7 3]⟩,
    ⟨2, 0, 8, 6, [[.s 7], [.s 8], [.s 19], [.s 22], [.g 6 8]], [.s 8 4]⟩,
    ⟨2, 0, 9, 4, [[.s 9], [.s 18], [.s 23], [.g 6 6], [.g 6 9]], [.s 9 4]⟩,
    ⟨2, 0, 10, 5, [[.s 10], [.s 11], [.s 20], [.s 23], [.g 6 10]], [.s 10 4]⟩,
    ⟨2, 0, 11, 5, [[.s 11], [.s 21], [.s 22], [.g 6 10], [.g 6 11]], [.s 11 4]⟩]⟩,
  ⟨1, 2, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 3)], 1, 0, 3, 2, 0, 0, 0, 0, 2, 0, 0, 0,
   [⟨3, 0, 0, 11, [[.g 5 12, .s 12], [.g 5 13, .s 13], [.g 15 2, .f ⟨17, 14, 1, 0, 0, 0, 0, 0, 0⟩], [.s 12, .s 12]], [.f ⟨5, 12, 0, 0, 0, 0, 0, 0, 3⟩, .s 12 3]⟩,
    ⟨3, 0, 1, 11, [[.g 5 13, .s 13], [.s 3, .s 3], [.s 12, .s 12], [.s 13, .s 13]], [.f ⟨5, 13, 0, 0, 0, 0, 0, 0, 3⟩, .s 13 3]⟩,
    ⟨3, 0, 2, 4, [[.g 5 14, .s 14], [.s 4, .s 4], [.g 19 12, .f ⟨19, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.s 14, .s 14]], [.f ⟨5, 14, 0, 0, 0, 0, 0, 0, 3⟩, .s 14 3]⟩,
    ⟨3, 0, 3, 10, [[.g 5 15, .s 15], [.s 1, .s 1], [.s 5, .s 5], [.s 15, .s 15]], [.f ⟨5, 15, 0, 0, 0, 0, 0, 0, 3⟩, .s 15 3]⟩,
    ⟨3, 0, 4, 3, [[.g 5 16, .s 16], [.s 2, .s 2], [.s 6, .s 6], [.s 16, .s 16]], [.f ⟨5, 16, 0, 0, 0, 0, 0, 0, 3⟩, .s 16 3]⟩,
    ⟨3, 0, 5, 9, [[.g 5 17, .s 17], [.s 3, .s 3], [.s 7, .s 7], [.s 17, .s 17]], [.f ⟨5, 17, 0, 0, 0, 0, 0, 0, 3⟩, .s 17 3]⟩,
    ⟨3, 0, 6, 4, [[.g 5 18, .s 18], [.g 5 21, .s 21], [.s 4, .s 4], [.s 9, .s 9], [.s 18, .s 18]], [.f ⟨5, 18, 0, 0, 0, 0, 0, 0, 4⟩, .s 18 4]⟩,
    ⟨3, 0, 7, 8, [[.g 5 19, .s 19], [.s 5, .s 5], [.s 8, .s 8], [.s 19, .s 19], [.s 20, .s 20]], [.f ⟨5, 19, 0, 0, 0, 0, 0, 0, 3⟩, .s 19 3]⟩,
    ⟨3, 0, 8, 7, [[.g 5 19, .s 19], [.g 5 20, .s 20], [.s 7, .s 7], [.s 10, .s 10], [.s 20, .s 20]], [.f ⟨5, 20, 0, 0, 0, 0, 0, 0, 4⟩, .s 20 4]⟩,
    ⟨3, 0, 9, 5, [[.g 5 21, .s 21], [.s 6, .s 6], [.s 11, .s 11], [.s 18, .s 18], [.s 21, .s 21]], [.f ⟨5, 21, 0, 0, 0, 0, 0, 0, 4⟩, .s 21 4]⟩,
    ⟨3, 0, 10, 6, [[.g 5 22, .s 22], [.g 5 23, .s 23], [.s 8, .s 8], [.s 11, .s 11], [.s 22, .s 22]], [.f ⟨5, 22, 0, 0, 0, 0, 0, 0, 4⟩, .s 22 4]⟩,
    ⟨3, 0, 11, 6, [[.g 5 23, .s 23], [.s 9, .s 9], [.s 10, .s 10], [.s 22, .s 22], [.s 23, .s 23]], [.f ⟨5, 23, 0, 0, 0, 0, 0, 0, 4⟩, .s 23 4]⟩,
    ⟨4, 0, 0, 12, [[.s 0, .s 0], [.s 1, .s 1], [.g 17 2, .f ⟨17, 2, 1, 0, 1, 0, 0, 0, 0⟩], [.s 0, .s 0]], [.s 0 3, .s 0 3]⟩,
    ⟨4, 0, 1, 12, [[.s 1, .s 1], [.s 15, .s 15], [.s 0, .s 0], [.s 1, .s 1]], [.s 1 3, .s 1 3]⟩,
    ⟨4, 0, 2, 5, [[.s 2, .s 2], [.s 16, .s 16], [.f ⟨19, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 0, 1, 0, 2, 0, 0, 0, 0⟩], [.s 2, .s 2]], [.s 2 3, .s 2 3]⟩,
    ⟨4, 0, 3, 11, [[.s 3, .s 3], [.s 13, .s 13], [.s 17, .s 17], [.s 3, .s 3]], [.s 3 3, .s 3 3]⟩,
    ⟨4, 0, 4, 4, [[.s 4, .s 4], [.s 14, .s 14], [.s 18, .s 18], [.s 4, .s 4]], [.s 4 3, .s 4 3]⟩,
    ⟨4, 0, 5, 10, [[.s 5, .s 5], [.s 15, .s 15], [.s 19, .s 19], [.s 5, .s 5]], [.s 5 3, .s 5 3]⟩,
    ⟨4, 0, 6, 5, [[.s 6, .s 6], [.s 9, .s 9], [.s 16, .s 16], [.s 21, .s 21], [.s 6, .s 6]], [.s 6 4, .s 6 4]⟩,
    ⟨4, 0, 7, 9, [[.s 7, .s 7], [.s 17, .s 17], [.s 20, .s 20], [.s 7, .s 7], [.s 8, .s 8]], [.s 7 3, .s 7 3]⟩,
    ⟨4, 0, 8, 8, [[.s 7, .s 7], [.s 8, .s 8], [.s 19, .s 19], [.s 22, .s 22], [.s 8, .s 8]], [.s 8 4, .s 8 4]⟩,
    ⟨4, 0, 9, 6, [[.s 9, .s 9], [.s 18, .s 18], [.s 23, .s 23], [.s 6, .s 6], [.s 9, .s 9]], [.s 9 4, .s 9 4]⟩,
    ⟨4, 0, 10, 7, [[.s 10, .s 10], [.s 11, .s 11], [.s 20, .s 20], [.s 23, .s 23], [.s 10, .s 10]], [.s 10 4, .s 10 4]⟩,
    ⟨4, 0, 11, 7, [[.s 11, .s 11], [.s 21, .s 21], [.s 22, .s 22], [.s 10, .s 10], [.s 11, .s 11]], [.s 11 4, .s 11 4]⟩]⟩,
  ⟨1, 1, 1, 0, 0, [(-1, 1, 0), (1, -1, 0), (1, 1, 2)], 1, 1, 2, 2, 0, 0, 0, 0, 12, 0, 0, 0,
   [⟨1, 1, 0, 3, [[.g 21 0, .f ⟨21, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.g 21 1, .f ⟨21, 1, 1, 0, 1, 0, 0, 0, 0⟩], [.g 5 2, .f ⟨19, 2, 0, 0, 0, 1, 0, 0, 0⟩], [.g 19 0, .f ⟨19, 0, 0, 0, 0, 1, 0, 1, 0⟩]], [.f ⟨21, 0, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨21, 0, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨1, 1, 1, 5, [[.g 21 1, .f ⟨21, 1, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3, .s 3], [.g 19 0, .f ⟨19, 0, 0, 0, 0, 1, 0, 1, 0⟩], [.g 19 1, .f ⟨19, 1, 0, 0, 0, 1, 0, 1, 0⟩]], [.f ⟨21, 1, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨21, 1, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨1, 1, 2, 13, [[.g 21 2, .f ⟨21, 2, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4, .s 4], [.f ⟨21, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨21, 0, 1, 0, 2, 0, 0, 0, 0⟩], [.g 19 2, .f ⟨19, 2, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 4 1, .s 4 1]⟩,
    ⟨1, 1, 3, 6, [[.g 21 3, .f ⟨21, 3, 1, 0, 1, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 5, .s 5], [.g 19 3, .f ⟨19, 3, 0, 0, 0, 1, 0, 1, 0⟩]], [.f ⟨21, 3, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨21, 3, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨1, 1, 4, 12, [[.g 21 4, .f ⟨21, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2, .s 2], [.s 6, .s 6], [.g 19 4, .f ⟨19, 4, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 6 2, .s 6 2]⟩,
    ⟨1, 1, 5, 7, [[.g 21 5, .f ⟨21, 5, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3, .s 3], [.s 7, .s 7], [.g 19 5, .f ⟨19, 5, 0, 0, 0, 1, 0, 1, 0⟩]], [.f ⟨21, 5, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨21, 5, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨1, 1, 6, 11, [[.g 21 6, .f ⟨21, 6, 1, 0, 1, 0, 0, 0, 0⟩], [.g 21 9, .f ⟨21, 9, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4, .s 4], [.s 9, .s 9], [.g 19 6, .f ⟨19, 6, 0, 0, 0, 1, 0, 1, 0⟩]], [.f ⟨21, 9, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨21, 9, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨1, 1, 7, 8, [[.g 21 7, .f ⟨21, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.s 5, .s 5], [.s 8, .s 8], [.g 19 7, .f ⟨19, 7, 0, 0, 0, 1, 0, 1, 0⟩], [.g 19 8, .f ⟨19, 8, 0, 0, 0, 1, 0, 1, 0⟩]], [.f ⟨21, 7, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨21, 7, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨1, 1, 8, 8, [[.g 21 7, .f ⟨21, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.g 21 8, .f ⟨21, 8, 1, 0, 1, 0, 0, 0, 0⟩], [.s 7, .s 7], [.s 10, .s 10], [.g 19 8, .f ⟨19, 8, 0, 0, 0, 1, 0, 1, 0⟩]], [.f ⟨21, 7, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨21, 7, 1, 0, 1, 0, 0, 0, 4⟩]⟩,
    ⟨1, 1, 9, 11, [[.g 21 9, .f ⟨21, 9, 1, 0, 1, 0, 0, 0, 0⟩], [.s 6, .s 6], [.s 11, .s 11], [.g 19 6, .f ⟨19, 6, 0, 0, 0, 1, 0, 1, 0⟩], [.g 19 9, .f ⟨19, 9, 0, 0, 0, 1, 0, 1, 0⟩]], [.f ⟨21, 9, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨21, 9, 1, 0, 1, 0, 0, 0, 4⟩]⟩,
    ⟨1, 1, 10, 9, [[.g 21 10, .f ⟨21, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.g 21 11, .f ⟨21, 11, 1, 0, 1, 0, 0, 0, 0⟩], [.s 8, .s 8], [.s 11, .s 11], [.g 19 10, .f ⟨19, 10, 0, 0, 0, 1, 0, 1, 0⟩]], [.f ⟨21, 10, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨21, 10, 1, 0, 1, 0, 0, 0, 4⟩]⟩,
    ⟨1, 1, 11, 10, [[.g 21 11, .f ⟨21, 11, 1, 0, 1, 0, 0, 0, 0⟩], [.s 9, .s 9], [.s 10, .s 10], [.g 19 10, .f ⟨19, 10, 0, 0, 0, 1, 0, 1, 0⟩], [.g 19 11, .f ⟨19, 11, 0, 0, 0, 1, 0, 1, 0⟩]], [.f ⟨21, 11, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨21, 11, 1, 0, 1, 0, 0, 0, 4⟩]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(-1, -2, 0), (1, 2, 0), (-2, 1, 1), (2, -1, -5)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-2, 1, 0, 4, [[.g 24 0], [.g 24 1], [.g 10 14], [.g 20 0]], [.f ⟨10, 14, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-2, 1, 1, 4, [[.g 24 1], [.s 3], [.g 20 0], [.g 20 1]], [.f ⟨20, 0, 0, 0, 0, 0, 0, 0, 1⟩]⟩,
    ⟨-2, 1, 2, 13, [[.g 24 2], [.s 4], [.g 23 0], [.g 20 2]], [.s 4 1]⟩,
    ⟨-2, 1, 3, 5, [[.g 24 3], [.s 1], [.s 5], [.g 20 3]], [.s 1 1]⟩,
    ⟨-2, 1, 4, 12, [[.g 24 4], [.s 2], [.s 6], [.g 20 4]], [.s 6 2]⟩,
    ⟨-2, 1, 5, 6, [[.g 24 5], [.s 3], [.s 7], [.g 20 5]], [.s 3 2]⟩,
    ⟨-2, 1, 6, 11, [[.g 24 6], [.g 24 9], [.s 4], [.s 9], [.g 20 6]], [.s 9 1]⟩,
    ⟨-2, 1, 7, 7, [[.g 24 7], [.s 5], [.s 8], [.g 20 7], [.g 20 8]], [.s 5 2]⟩,
    ⟨-2, 1, 8, 8, [[.g 24 7], [.g 24 8], [.s 7], [.s 10], [.g 20 8]], [.s 7 2]⟩,
    ⟨-2, 1, 9, 10, [[.g 24 9], [.s 6], [.s 11], [.g 20 6], [.g 20 9]], [.s 11 1]⟩,
    ⟨-2, 1, 10, 9, [[.g 24 10], [.g 24 11], [.s 8], [.s 11], [.g 20 10]], [.s 8 3]⟩,
    ⟨-2, 1, 11, 9, [[.g 24 11], [.s 9], [.s 10], [.g 20 10], [.g 20 11]], [.f ⟨20, 10, 0, 0, 0, 0, 0, 0, 1⟩]⟩]⟩,
  ⟨1, -2, 1, 0, 0, [(-1, -2, 0), (1, 2, 0), (-2, 1, 10)], -2, 1, 10, 5, 0, 0, 0, 0, 12, 0, 0, 0,
   [⟨-4, 2, 0, 16, [[.g 25 0, .f ⟨25, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.g 25 1, .f ⟨25, 1, 1, 0, 1, 0, 0, 0, 0⟩], [.g 26 14, .f ⟨27, 14, 1, 0, 0, 0, 0, 0, 0⟩], [.g 22 0, .f ⟨22, 0, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨26, 14, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨27, 14, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-4, 2, 1, 16, [[.g 25 1, .f ⟨25, 1, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3, .s 3], [.g 22 0, .f ⟨22, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.g 22 1, .f ⟨22, 1, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨22, 0, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨22, 0, 1, 0, 1, 0, 0, 0, 1⟩]⟩,
    ⟨-4, 2, 2, 25, [[.g 25 2, .f ⟨25, 2, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4, .s 4], [.f ⟨23, 0, 0, 0, 0, 0, 0, 1, 0⟩, .f ⟨23, 0, 0, 0, 0, 1, 0, 2, 0⟩], [.g 22 2, .f ⟨22, 2, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 4 1, .s 4 1]⟩,
    ⟨-4, 2, 3, 17, [[.g 25 3, .f ⟨25, 3, 1, 0, 1, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 5, .s 5], [.g 22 3, .f ⟨22, 3, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 1 1, .s 1 1]⟩,
    ⟨-4, 2, 4, 24, [[.g 25 4, .f ⟨25, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2, .s 2], [.s 6, .s 6], [.g 22 4, .f ⟨22, 4, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 6 2, .s 6 2]⟩,
    ⟨-4, 2, 5, 18, [[.g 25 5, .f ⟨25, 5, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3, .s 3], [.s 7, .s 7], [.g 22 5, .f ⟨22, 5, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 3 2, .s 3 2]⟩,
    ⟨-4, 2, 6, 23, [[.g 25 6, .f ⟨25, 6, 1, 0, 1, 0, 0, 0, 0⟩], [.g 25 9, .f ⟨25, 9, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4, .s 4], [.s 9, .s 9], [.g 22 6, .f ⟨22, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 9 1, .s 9 1]⟩,
    ⟨-4, 2, 7, 19, [[.g 25 7, .f ⟨25, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.s 5, .s 5], [.s 8, .s 8], [.g 22 7, .f ⟨22, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.g 22 8, .f ⟨22, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 5 2, .s 5 2]⟩,
    ⟨-4, 2, 8, 20, [[.g 25 7, .f ⟨25, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.g 25 8, .f ⟨25, 8, 1, 0, 1, 0, 0, 0, 0⟩], [.s 7, .s 7], [.s 10, .s 10], [.g 22 8, .f ⟨22, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 7 2, .s 7 2]⟩,
    ⟨-4, 2, 9, 22, [[.g 25 9, .f ⟨25, 9, 1, 0, 1, 0, 0, 0, 0⟩], [.s 6, .s 6], [.s 11, .s 11], [.g 22 6, .f ⟨22, 6, 1, 0, 1, 0, 0, 0, 0⟩], [.g 22 9, .f ⟨22, 9, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 11 1, .s 11 1]⟩,
    ⟨-4, 2, 10, 21, [[.g 25 10, .f ⟨25, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.g 25 11, .f ⟨25, 11, 1, 0, 1, 0, 0, 0, 0⟩], [.s 8, .s 8], [.s 11, .s 11], [.g 22 10, .f ⟨22, 10, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 8 3, .s 8 3]⟩,
    ⟨-4, 2, 11, 21, [[.g 25 11, .f ⟨25, 11, 1, 0, 1, 0, 0, 0, 0⟩], [.s 9, .s 9], [.s 10, .s 10], [.g 22 10, .f ⟨22, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.g 22 11, .f ⟨22, 11, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨22, 10, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨22, 10, 1, 0, 1, 0, 0, 0, 1⟩]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 1), (1, 0, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-1, 0, 0, 10, [[.s 12], [.s 13], [.g 1 2], [.g 0 0]], [.s 13 2]⟩,
    ⟨-1, 0, 1, 9, [[.s 13], [.s 3], [.g 0 0], [.g 0 1]], [.s 3 1]⟩,
    ⟨-1, 0, 2, 2, [[.s 14], [.s 4], [.g 20 0], [.g 0 2]], [.s 4 1]⟩,
    ⟨-1, 0, 3, 8, [[.s 15], [.s 1], [.s 5], [.g 0 3]], [.s 5 1]⟩,
    ⟨-1, 0, 4, 1, [[.s 16], [.s 2], [.s 6], [.g 0 4]], [.g 0 4]⟩,
    ⟨-1, 0, 5, 7, [[.s 17], [.s 3], [.s 7], [.g 0 5]], [.s 7 1]⟩,
    ⟨-1, 0, 6, 2, [[.s 18], [.s 21], [.s 4], [.s 9], [.g 0 6]], [.s 4 2]⟩,
    ⟨-1, 0, 7, 6, [[.s 19], [.s 5], [.s 8], [.g 0 7], [.g 0 8]], [.s 8 2]⟩,
    ⟨-1, 0, 8, 5, [[.s 19], [.s 20], [.s 7], [.s 10], [.g 0 8]], [.s 10 2]⟩,
    ⟨-1, 0, 9, 2, [[.s 21], [.s 6], [.s 11], [.g 0 6], [.g 0 9]], [.f ⟨0, 6, 0, 0, 0, 0, 0, 0, 1⟩]⟩,
    ⟨-1, 0, 10, 4, [[.s 22], [.s 23], [.s 8], [.s 11], [.g 0 10]], [.s 11 2]⟩,
    ⟨-1, 0, 11, 3, [[.s 23], [.s 9], [.s 10], [.g 0 10], [.g 0 11]], [.s 9 2]⟩,
    ⟨-2, 0, 0, 11, [[.g 11 0], [.g 11 1], [.g 28 2], [.s 0]], [.f ⟨11, 1, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-2, 0, 1, 9, [[.g 11 1], [.s 15], [.s 0], [.s 1]], [.s 15 1]⟩,
    ⟨-2, 0, 2, 3, [[.g 11 2], [.s 16], [.g 8 0], [.s 2]], [.s 16 1]⟩,
    ⟨-2, 0, 3, 8, [[.g 11 3], [.s 13], [.s 17], [.s 3]], [.s 17 1]⟩,
    ⟨-2, 0, 4, 2, [[.g 11 4], [.s 14], [.s 18], [.s 4]], [.s 4]⟩,
    ⟨-2, 0, 5, 7, [[.g 11 5], [.s 15], [.s 19], [.s 5]], [.s 19 1]⟩,
    ⟨-2, 0, 6, 3, [[.g 11 6], [.g 11 9], [.s 16], [.s 21], [.s 6]], [.s 16 2]⟩,
    ⟨-2, 0, 7, 6, [[.g 11 7], [.s 17], [.s 20], [.s 7], [.s 8]], [.s 8]⟩,
    ⟨-2, 0, 8, 6, [[.g 11 7], [.g 11 8], [.s 19], [.s 22], [.s 8]], [.s 22 2]⟩,
    ⟨-2, 0, 9, 3, [[.g 11 9], [.s 18], [.s 23], [.s 6], [.s 9]], [.s 6 1]⟩,
    ⟨-2, 0, 10, 5, [[.g 11 10], [.g 11 11], [.s 20], [.s 23], [.s 10]], [.s 23 2]⟩,
    ⟨-2, 0, 11, 4, [[.g 11 11], [.s 21], [.s 22], [.s 10], [.s 11]], [.s 21 2]⟩]⟩,
  ⟨1, -2, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 3)], -1, 0, 3, 2, 0, 0, 0, 0, 2, 0, 0, 0,
   [⟨-3, 0, 0, 12, [[.s 12, .s 12], [.s 13, .s 13], [.g 29 14, .f ⟨29, 14, 1, 0, 1, 0, 0, 0, 0⟩], [.g 10 12, .s 12]], [.s 13 2, .s 13 2]⟩,
    ⟨-3, 0, 1, 10, [[.s 13, .s 13], [.s 3, .s 3], [.g 10 12, .s 12], [.g 10 13, .s 13]], [.s 3 1, .s 3 1]⟩,
    ⟨-3, 0, 2, 4, [[.s 14, .s 14], [.s 4, .s 4], [.g 24 0, .f ⟨26, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.g 10 14, .s 14]], [.s 4 1, .s 4 1]⟩,
    ⟨-3, 0, 3, 9, [[.s 15, .s 15], [.s 1, .s 1], [.s 5, .s 5], [.g 10 15, .s 15]], [.s 5 1, .s 5 1]⟩,
    ⟨-3, 0, 4, 3, [[.s 16, .s 16], [.s 2, .s 2], [.s 6, .s 6], [.g 10 16, .s 16]], [.g 10 16, .s 16]⟩,
    ⟨-3, 0, 5, 8, [[.s 17, .s 17], [.s 3, .s 3], [.s 7, .s 7], [.g 10 17, .s 17]], [.s 7 1, .s 7 1]⟩,
    ⟨-3, 0, 6, 4, [[.s 18, .s 18], [.s 21, .s 21], [.s 4, .s 4], [.s 9, .s 9], [.g 10 18, .s 18]], [.s 4 2, .s 4 2]⟩,
    ⟨-3, 0, 7, 7, [[.s 19, .s 19], [.s 5, .s 5], [.s 8, .s 8], [.g 10 19, .s 19], [.g 10 20, .s 20]], [.g 10 19, .s 19]⟩,
    ⟨-3, 0, 8, 7, [[.s 19, .s 19], [.s 20, .s 20], [.s 7, .s 7], [.s 10, .s 10], [.g 10 20, .s 20]], [.s 10 2, .s 10 2]⟩,
    ⟨-3, 0, 9, 4, [[.s 21, .s 21], [.s 6, .s 6], [.s 11, .s 11], [.g 10 18, .s 18], [.g 10 21, .s 21]], [.f ⟨10, 18, 0, 0, 0, 0, 0, 0, 1⟩, .s 18 1]⟩,
    ⟨-3, 0, 10, 6, [[.s 22, .s 22], [.s 23, .s 23], [.s 8, .s 8], [.s 11, .s 11], [.g 10 22, .s 22]], [.s 11 2, .s 11 2]⟩,
    ⟨-3, 0, 11, 5, [[.s 23, .s 23], [.s 9, .s 9], [.s 10, .s 10], [.g 10 22, .s 22], [.g 10 23, .s 23]], [.s 9 2, .s 9 2]⟩,
    ⟨-4, 0, 0, 13, [[.s 0, .s 0], [.s 1, .s 1], [.g 29 2, .f ⟨29, 2, 1, 0, 1, 0, 0, 0, 0⟩], [.s 0, .s 0]], [.s 1 2, .s 1 2]⟩,
    ⟨-4, 0, 1, 11, [[.s 1, .s 1], [.s 15, .s 15], [.s 0, .s 0], [.s 1, .s 1]], [.s 15 1, .s 15 1]⟩,
    ⟨-4, 0, 2, 5, [[.s 2, .s 2], [.s 16, .s 16], [.g 26 12, .f ⟨26, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2, .s 2]], [.s 16 1, .s 16 1]⟩,
    ⟨-4, 0, 3, 10, [[.s 3, .s 3], [.s 13, .s 13], [.s 17, .s 17], [.s 3, .s 3]], [.s 17 1, .s 17 1]⟩,
    ⟨-4, 0, 4, 4, [[.s 4, .s 4], [.s 14, .s 14], [.s 18, .s 18], [.s 4, .s 4]], [.s 4, .s 4]⟩,
    ⟨-4, 0, 5, 9, [[.s 5, .s 5], [.s 15, .s 15], [.s 19, .s 19], [.s 5, .s 5]], [.s 19 1, .s 19 1]⟩,
    ⟨-4, 0, 6, 5, [[.s 6, .s 6], [.s 9, .s 9], [.s 16, .s 16], [.s 21, .s 21], [.s 6, .s 6]], [.s 16 2, .s 16 2]⟩,
    ⟨-4, 0, 7, 8, [[.s 7, .s 7], [.s 17, .s 17], [.s 20, .s 20], [.s 7, .s 7], [.s 8, .s 8]], [.s 7, .s 7]⟩,
    ⟨-4, 0, 8, 8, [[.s 7, .s 7], [.s 8, .s 8], [.s 19, .s 19], [.s 22, .s 22], [.s 8, .s 8]], [.s 22 2, .s 22 2]⟩,
    ⟨-4, 0, 9, 5, [[.s 9, .s 9], [.s 18, .s 18], [.s 23, .s 23], [.s 6, .s 6], [.s 9, .s 9]], [.s 6 1, .s 6 1]⟩,
    ⟨-4, 0, 10, 7, [[.s 10, .s 10], [.s 11, .s 11], [.s 20, .s 20], [.s 23, .s 23], [.s 10, .s 10]], [.s 23 2, .s 23 2]⟩,
    ⟨-4, 0, 11, 6, [[.s 11, .s 11], [.s 21, .s 21], [.s 22, .s 22], [.s 10, .s 10], [.s 11, .s 11]], [.s 21 2, .s 21 2]⟩]⟩,
  ⟨1, -2, -2, 0, 0, [(-2, -4, 3), (2, -2, 1), (-2, 2, -2)], -2, -4, 3, 12, 0, 0, 0, 0, 24, 0, 0, 0,
   [⟨-1, -2, 0, 34, [[.g 2 0, .f ⟨2, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.g 2 1, .f ⟨2, 1, 1, 0, 1, 0, 0, 0, 0⟩], [.g 14 2, .f ⟨14, 2, 1, 0, 1, 0, 0, 0, 0⟩], [.g 14 24, .f ⟨14, 24, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨2, 1, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨2, 1, 1, 0, 1, 0, 0, 0, 2⟩]⟩,
    ⟨-1, -2, 1, 33, [[.g 2 1, .f ⟨2, 1, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3, .s 3], [.g 14 24, .f ⟨14, 24, 1, 0, 1, 0, 0, 0, 0⟩], [.g 14 25, .f ⟨14, 25, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 3 1, .s 3 1]⟩,
    ⟨-1, -2, 2, 23, [[.g 2 2, .f ⟨2, 2, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4, .s 4], [.g 1 0, .f ⟨2, 12, 1, 0, 0, 0, 0, 0, 0⟩], [.g 14 26, .f ⟨14, 26, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨1, 0, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨2, 12, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-1, -2, 3, 32, [[.g 2 3, .f ⟨2, 3, 1, 0, 1, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 5, .s 5], [.g 14 27, .f ⟨14, 27, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 5 1, .s 5 1]⟩,
    ⟨-1, -2, 4, 24, [[.g 2 4, .f ⟨2, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2, .s 2], [.s 6, .s 6], [.g 14 28, .f ⟨14, 28, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 2 1, .s 2 1]⟩,
    ⟨-1, -2, 5, 31, [[.g 2 5, .f ⟨2, 5, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3, .s 3], [.s 7, .s 7], [.g 14 29, .f ⟨14, 29, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 7 1, .s 7 1]⟩,
    ⟨-1, -2, 6, 25, [[.g 2 6, .f ⟨2, 6, 1, 0, 1, 0, 0, 0, 0⟩], [.g 2 9, .f ⟨2, 9, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4, .s 4], [.s 9, .s 9], [.g 14 30, .f ⟨14, 30, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 4 2, .s 4 2]⟩,
    ⟨-1, -2, 7, 30, [[.g 2 7, .f ⟨2, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.s 5, .s 5], [.s 8, .s 8], [.g 14 31, .f ⟨14, 31, 1, 0, 1, 0, 0, 0, 0⟩], [.g 14 32, .f ⟨14, 32, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 8 2, .s 8 2]⟩,
    ⟨-1, -2, 8, 29, [[.g 2 7, .f ⟨2, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.g 2 8, .f ⟨2, 8, 1, 0, 1, 0, 0, 0, 0⟩], [.s 7, .s 7], [.s 10, .s 10], [.g 14 32, .f ⟨14, 32, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 10 2, .s 10 2]⟩,
    ⟨-1, -2, 9, 26, [[.g 2 9, .f ⟨2, 9, 1, 0, 1, 0, 0, 0, 0⟩], [.s 6, .s 6], [.s 11, .s 11], [.g 14 30, .f ⟨14, 30, 1, 0, 1, 0, 0, 0, 0⟩], [.g 14 33, .f ⟨14, 33, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 6 3, .s 6 3]⟩,
    ⟨-1, -2, 10, 28, [[.g 2 10, .f ⟨2, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.g 2 11, .f ⟨2, 11, 1, 0, 1, 0, 0, 0, 0⟩], [.s 8, .s 8], [.s 11, .s 11], [.g 14 34, .f ⟨14, 34, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨2, 11, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨2, 11, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨-1, -2, 11, 27, [[.g 2 11, .f ⟨2, 11, 1, 0, 1, 0, 0, 0, 0⟩], [.s 9, .s 9], [.s 10, .s 10], [.g 14 34, .f ⟨14, 34, 1, 0, 1, 0, 0, 0, 0⟩], [.g 14 35, .f ⟨14, 35, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 9 2, .s 9 2]⟩,
    ⟨0, -1, 0, 22, [[.g 1 0, .f ⟨2, 12, 1, 0, 0, 0, 0, 0, 0⟩], [.g 1 1, .f ⟨2, 13, 1, 0, 0, 0, 0, 0, 0⟩], [.g 14 26, .f ⟨14, 26, 1, 0, 1, 0, 0, 0, 0⟩], [.g 13 0, .f ⟨14, 0, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨1, 1, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨2, 13, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨0, -1, 1, 21, [[.g 1 1, .f ⟨2, 13, 1, 0, 0, 0, 0, 0, 0⟩], [.s 15, .s 15], [.g 13 0, .f ⟨14, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.g 13 1, .f ⟨14, 1, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 15 1, .s 15 1]⟩,
    ⟨0, -1, 2, 11, [[.g 1 2, .f ⟨2, 14, 1, 0, 0, 0, 0, 0, 0⟩], [.s 16, .s 16], [.g 0 0, .f ⟨2, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.g 13 2, .f ⟨14, 2, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨0, 0, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨2, 0, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨0, -1, 3, 20, [[.g 1 3, .f ⟨2, 15, 1, 0, 0, 0, 0, 0, 0⟩], [.s 13, .s 13], [.s 17, .s 17], [.g 13 3, .f ⟨14, 3, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 17 1, .s 17 1]⟩,
    ⟨0, -1, 4, 12, [[.g 1 4, .f ⟨2, 16, 1, 0, 0, 0, 0, 0, 0⟩], [.s 14, .s 14], [.s 18, .s 18], [.g 13 4, .f ⟨14, 4, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 14 1, .s 14 1]⟩,
    ⟨0, -1, 5, 19, [[.g 1 5, .f ⟨2, 17, 1, 0, 0, 0, 0, 0, 0⟩], [.s 15, .s 15], [.s 19, .s 19], [.g 13 5, .f ⟨14, 5, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 19 1, .s 19 1]⟩,
    ⟨0, -1, 6, 13, [[.g 1 6, .f ⟨2, 18, 1, 0, 0, 0, 0, 0, 0⟩], [.g 1 9, .f ⟨2, 21, 1, 0, 0, 0, 0, 0, 0⟩], [.s 16, .s 16], [.s 21, .s 21], [.g 13 6, .f ⟨14, 6, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 16 2, .s 16 2]⟩,
    ⟨0, -1, 7, 18, [[.g 1 7, .f ⟨2, 19, 1, 0, 0, 0, 0, 0, 0⟩], [.s 17, .s 17], [.s 20, .s 20], [.g 13 7, .f ⟨14, 7, 1, 0, 0, 0, 0, 0, 0⟩], [.g 13 8, .f ⟨14, 8, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 20 2, .s 20 2]⟩,
    ⟨0, -1, 8, 17, [[.g 1 7, .f ⟨2, 19, 1, 0, 0, 0, 0, 0, 0⟩], [.g 1 8, .f ⟨2, 20, 1, 0, 0, 0, 0, 0, 0⟩], [.s 19, .s 19], [.s 22, .s 22], [.g 13 8, .f ⟨14, 8, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 22 2, .s 22 2]⟩,
    ⟨0, -1, 9, 14, [[.g 1 9, .f ⟨2, 21, 1, 0, 0, 0, 0, 0, 0⟩], [.s 18, .s 18], [.s 23, .s 23], [.g 13 6, .f ⟨14, 6, 1, 0, 0, 0, 0, 0, 0⟩], [.g 13 9, .f ⟨14, 9, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 18 3, .s 18 3]⟩,
    ⟨0, -1, 10, 16, [[.g 1 10, .f ⟨2, 22, 1, 0, 0, 0, 0, 0, 0⟩], [.g 1 11, .f ⟨2, 23, 1, 0, 0, 0, 0, 0, 0⟩], [.s 20, .s 20], [.s 23, .s 23], [.g 13 10, .f ⟨14, 10, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨1, 11, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨2, 23, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨0, -1, 11, 15, [[.g 1 11, .f ⟨2, 23, 1, 0, 0, 0, 0, 0, 0⟩], [.s 21, .s 21], [.s 22, .s 22], [.g 13 10, .f ⟨14, 10, 1, 0, 0, 0, 0, 0, 0⟩], [.g 13 11, .f ⟨14, 11, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 21 2, .s 21 2]⟩]⟩,
  ⟨1, 4, -2, 0, 0, [(2, -2, 3), (-2, -4, 1), (2, 4, -2)], 2, -2, 3, 12, 0, 0, 0, 0, 24, 0, 0, 0,
   [⟨1, -1, 0, 22, [[.g 12 12, .f ⟨14, 132, 0, 0, 0, 1, 0, 0, 0⟩], [.g 12 13, .f ⟨14, 133, 0, 0, 0, 1, 0, 0, 0⟩], [.g 14 62, .f ⟨14, 62, 0, 0, 0, 1, 0, 1, 0⟩], [.g 3 0, .f ⟨4, 12, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨12, 13, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨14, 133, 0, 0, 0, 1, 0, 0, 2⟩]⟩,
    ⟨1, -1, 1, 21, [[.g 12 13, .f ⟨14, 133, 0, 0, 0, 1, 0, 0, 0⟩], [.s 3, .s 3], [.g 3 0, .f ⟨4, 12, 1, 0, 0, 0, 0, 0, 0⟩], [.g 3 1, .f ⟨4, 13, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 3 1, .s 3 1]⟩,
    ⟨1, -1, 2, 11, [[.g 12 14, .f ⟨14, 134, 0, 0, 0, 1, 0, 0, 0⟩], [.s 4, .s 4], [.g 5 0, .f ⟨16, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.g 3 2, .f ⟨4, 14, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨5, 0, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨16, 0, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨1, -1, 3, 20, [[.g 12 15, .f ⟨14, 135, 0, 0, 0, 1, 0, 0, 0⟩], [.s 1, .s 1], [.s 5, .s 5], [.g 3 3, .f ⟨4, 15, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 5 1, .s 5 1]⟩,
    ⟨1, -1, 4, 12, [[.g 12 16, .f ⟨14, 136, 0, 0, 0, 1, 0, 0, 0⟩], [.s 2, .s 2], [.s 6, .s 6], [.g 3 4, .f ⟨4, 16, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 2 1, .s 2 1]⟩,
    ⟨1, -1, 5, 19, [[.g 12 17, .f ⟨14, 137, 0, 0, 0, 1, 0, 0, 0⟩], [.s 3, .s 3], [.s 7, .s 7], [.g 3 5, .f ⟨4, 17, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 7 1, .s 7 1]⟩,
    ⟨1, -1, 6, 13, [[.g 12 18, .f ⟨14, 138, 0, 0, 0, 1, 0, 0, 0⟩], [.g 12 21, .f ⟨14, 141, 0, 0, 0, 1, 0, 0, 0⟩], [.s 4, .s 4], [.s 9, .s 9], [.g 3 6, .f ⟨4, 18, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 4 2, .s 4 2]⟩,
    ⟨1, -1, 7, 18, [[.g 12 19, .f ⟨14, 139, 0, 0, 0, 1, 0, 0, 0⟩], [.s 5, .s 5], [.s 8, .s 8], [.g 3 7, .f ⟨4, 19, 1, 0, 0, 0, 0, 0, 0⟩], [.g 3 8, .f ⟨4, 20, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 8 2, .s 8 2]⟩,
    ⟨1, -1, 8, 17, [[.g 12 19, .f ⟨14, 139, 0, 0, 0, 1, 0, 0, 0⟩], [.g 12 20, .f ⟨14, 140, 0, 0, 0, 1, 0, 0, 0⟩], [.s 7, .s 7], [.s 10, .s 10], [.g 3 8, .f ⟨4, 20, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 10 2, .s 10 2]⟩,
    ⟨1, -1, 9, 14, [[.g 12 21, .f ⟨14, 141, 0, 0, 0, 1, 0, 0, 0⟩], [.s 6, .s 6], [.s 11, .s 11], [.g 3 6, .f ⟨4, 18, 1, 0, 0, 0, 0, 0, 0⟩], [.g 3 9, .f ⟨4, 21, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 6 3, .s 6 3]⟩,
    ⟨1, -1, 10, 16, [[.g 12 22, .f ⟨14, 142, 0, 0, 0, 1, 0, 0, 0⟩], [.g 12 23, .f ⟨14, 143, 0, 0, 0, 1, 0, 0, 0⟩], [.s 8, .s 8], [.s 11, .s 11], [.g 3 10, .f ⟨4, 22, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨12, 23, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨14, 143, 0, 0, 0, 1, 0, 0, 3⟩]⟩,
    ⟨1, -1, 11, 15, [[.g 12 23, .f ⟨14, 143, 0, 0, 0, 1, 0, 0, 0⟩], [.s 9, .s 9], [.s 10, .s 10], [.g 3 10, .f ⟨4, 22, 1, 0, 0, 0, 0, 0, 0⟩], [.g 3 11, .f ⟨4, 23, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 9 2, .s 9 2]⟩,
    ⟨3, -2, 0, 34, [[.g 14 96, .f ⟨14, 96, 0, 0, 0, 1, 0, 1, 0⟩], [.g 14 97, .f ⟨14, 97, 0, 0, 0, 1, 0, 1, 0⟩], [.g 14 122, .f ⟨14, 122, 0, 0, 0, 1, 0, 1, 0⟩], [.g 4 0, .f ⟨4, 0, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨14, 97, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨14, 97, 0, 0, 0, 1, 0, 1, 2⟩]⟩,
    ⟨3, -2, 1, 33, [[.g 14 97, .f ⟨14, 97, 0, 0, 0, 1, 0, 1, 0⟩], [.s 15, .s 15], [.g 4 0, .f ⟨4, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.g 4 1, .f ⟨4, 1, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 15 1, .s 15 1]⟩,
    ⟨3, -2, 2, 23, [[.g 14 98, .f ⟨14, 98, 0, 0, 0, 1, 0, 1, 0⟩], [.s 16, .s 16], [.g 15 0, .f ⟨16, 12, 1, 0, 0, 0, 0, 0, 0⟩], [.g 4 2, .f ⟨4, 2, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨15, 0, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨16, 12, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨3, -2, 3, 32, [[.g 14 99, .f ⟨14, 99, 0, 0, 0, 1, 0, 1, 0⟩], [.s 13, .s 13], [.s 17, .s 17], [.g 4 3, .f ⟨4, 3, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 17 1, .s 17 1]⟩,
    ⟨3, -2, 4, 24, [[.g 14 100, .f ⟨14, 100, 0, 0, 0, 1, 0, 1, 0⟩], [.s 14, .s 14], [.s 18, .s 18], [.g 4 4, .f ⟨4, 4, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 14 1, .s 14 1]⟩,
    ⟨3, -2, 5, 31, [[.g 14 101, .f ⟨14, 101, 0, 0, 0, 1, 0, 1, 0⟩], [.s 15, .s 15], [.s 19, .s 19], [.g 4 5, .f ⟨4, 5, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 19 1, .s 19 1]⟩,
    ⟨3, -2, 6, 25, [[.g 14 102, .f ⟨14, 102, 0, 0, 0, 1, 0, 1, 0⟩], [.g 14 105, .f ⟨14, 105, 0, 0, 0, 1, 0, 1, 0⟩], [.s 16, .s 16], [.s 21, .s 21], [.g 4 6, .f ⟨4, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 16 2, .s 16 2]⟩,
    ⟨3, -2, 7, 30, [[.g 14 103, .f ⟨14, 103, 0, 0, 0, 1, 0, 1, 0⟩], [.s 17, .s 17], [.s 20, .s 20], [.g 4 7, .f ⟨4, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.g 4 8, .f ⟨4, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 20 2, .s 20 2]⟩,
    ⟨3, -2, 8, 29, [[.g 14 103, .f ⟨14, 103, 0, 0, 0, 1, 0, 1, 0⟩], [.g 14 104, .f ⟨14, 104, 0, 0, 0, 1, 0, 1, 0⟩], [.s 19, .s 19], [.s 22, .s 22], [.g 4 8, .f ⟨4, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 22 2, .s 22 2]⟩,
    ⟨3, -2, 9, 26, [[.g 14 105, .f ⟨14, 105, 0, 0, 0, 1, 0, 1, 0⟩], [.s 18, .s 18], [.s 23, .s 23], [.g 4 6, .f ⟨4, 6, 1, 0, 1, 0, 0, 0, 0⟩], [.g 4 9, .f ⟨4, 9, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 18 3, .s 18 3]⟩,
    ⟨3, -2, 10, 28, [[.g 14 106, .f ⟨14, 106, 0, 0, 0, 1, 0, 1, 0⟩], [.g 14 107, .f ⟨14, 107, 0, 0, 0, 1, 0, 1, 0⟩], [.s 20, .s 20], [.s 23, .s 23], [.g 4 10, .f ⟨4, 10, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨14, 107, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨14, 107, 0, 0, 0, 1, 0, 1, 3⟩]⟩,
    ⟨3, -2, 11, 27, [[.g 14 107, .f ⟨14, 107, 0, 0, 0, 1, 0, 1, 0⟩], [.s 21, .s 21], [.s 22, .s 22], [.g 4 10, .f ⟨4, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.g 4 11, .f ⟨4, 11, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 21 2, .s 21 2]⟩]⟩,
  ⟨2, -2, -2, 4, -2, [(-2, -4, 3), (2, -2, 3)], -2, -4, 3, 12, 2, -2, 3, 12, 24, 24, 1, 1,
   [⟨-1, -3, 0, 46, [[.f ⟨12, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 12, 1, 0, 2, 0, 0, 0, 0⟩, .s 132, .s 132], [.f ⟨12, 13, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 13, 1, 0, 2, 0, 0, 0, 0⟩, .s 133, .s 133], [.s 62, .s 62, .s 62, .s 62], [.s 12, .s 12, .s 12, .s 12]], [.f ⟨12, 13, 0, 0, 1, 0, 0, 0, 2⟩, .f ⟨12, 13, 1, 0, 2, 0, 0, 0, 2⟩, .s 133 2, .s 133 2]⟩,
    ⟨-1, -3, 1, 45, [[.f ⟨12, 13, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 13, 1, 0, 2, 0, 0, 0, 0⟩, .s 133, .s 133], [.s 3, .s 3, .s 3, .s 3], [.s 12, .s 12, .s 12, .s 12], [.s 13, .s 13, .s 13, .s 13]], [.s 3 1, .s 3 1, .s 3 1, .s 3 1]⟩,
    ⟨-1, -3, 2, 35, [[.f ⟨12, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 14, 1, 0, 2, 0, 0, 0, 0⟩, .s 134, .s 134], [.s 4, .s 4, .s 4, .s 4], [.g 12 0, .f ⟨12, 0, 1, 0, 1, 0, 0, 0, 0⟩, .s 108, .s 108], [.s 14, .s 14, .s 14, .s 14]], [.f ⟨12, 0, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨12, 0, 1, 0, 1, 0, 0, 0, 2⟩, .s 108 2, .s 108 2]⟩,
    ⟨-1, -3, 3, 44, [[.f ⟨12, 15, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 15, 1, 0, 2, 0, 0, 0, 0⟩, .s 135, .s 135], [.s 1, .s 1, .s 1, .s 1], [.s 5, .s 5, .s 5, .s 5], [.s 15, .s 15, .s 15, .s 15]], [.s 5 1, .s 5 1, .s 5 1, .s 5 1]⟩,
    ⟨-1, -3, 4, 36, [[.f ⟨12, 16, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 16, 1, 0, 2, 0, 0, 0, 0⟩, .s 136, .s 136], [.s 2, .s 2, .s 2, .s 2], [.s 6, .s 6, .s 6, .s 6], [.s 16, .s 16, .s 16, .s 16]], [.s 2 1, .s 2 1, .s 2 1, .s 2 1]⟩,
    ⟨-1, -3, 5, 43, [[.f ⟨12, 17, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 17, 1, 0, 2, 0, 0, 0, 0⟩, .s 137, .s 137], [.s 3, .s 3, .s 3, .s 3], [.s 7, .s 7, .s 7, .s 7], [.s 17, .s 17, .s 17, .s 17]], [.s 7 1, .s 7 1, .s 7 1, .s 7 1]⟩,
    ⟨-1, -3, 6, 37, [[.f ⟨12, 18, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 18, 1, 0, 2, 0, 0, 0, 0⟩, .s 138, .s 138], [.f ⟨12, 21, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 21, 1, 0, 2, 0, 0, 0, 0⟩, .s 141, .s 141], [.s 4, .s 4, .s 4, .s 4], [.s 9, .s 9, .s 9, .s 9], [.s 18, .s 18, .s 18, .s 18]], [.s 4 2, .s 4 2, .s 4 2, .s 4 2]⟩,
    ⟨-1, -3, 7, 42, [[.f ⟨12, 19, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 19, 1, 0, 2, 0, 0, 0, 0⟩, .s 139, .s 139], [.s 5, .s 5, .s 5, .s 5], [.s 8, .s 8, .s 8, .s 8], [.s 19, .s 19, .s 19, .s 19], [.s 20, .s 20, .s 20, .s 20]], [.s 8 2, .s 8 2, .s 8 2, .s 8 2]⟩,
    ⟨-1, -3, 8, 41, [[.f ⟨12, 19, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 19, 1, 0, 2, 0, 0, 0, 0⟩, .s 139, .s 139], [.f ⟨12, 20, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 20, 1, 0, 2, 0, 0, 0, 0⟩, .s 140, .s 140], [.s 7, .s 7, .s 7, .s 7], [.s 10, .s 10, .s 10, .s 10], [.s 20, .s 20, .s 20, .s 20]], [.s 10 2, .s 10 2, .s 10 2, .s 10 2]⟩,
    ⟨-1, -3, 9, 38, [[.f ⟨12, 21, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 21, 1, 0, 2, 0, 0, 0, 0⟩, .s 141, .s 141], [.s 6, .s 6, .s 6, .s 6], [.s 11, .s 11, .s 11, .s 11], [.s 18, .s 18, .s 18, .s 18], [.s 21, .s 21, .s 21, .s 21]], [.s 6 3, .s 6 3, .s 6 3, .s 6 3]⟩,
    ⟨-1, -3, 10, 40, [[.f ⟨12, 22, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 22, 1, 0, 2, 0, 0, 0, 0⟩, .s 142, .s 142], [.f ⟨12, 23, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 23, 1, 0, 2, 0, 0, 0, 0⟩, .s 143, .s 143], [.s 8, .s 8, .s 8, .s 8], [.s 11, .s 11, .s 11, .s 11], [.s 22, .s 22, .s 22, .s 22]], [.f ⟨12, 23, 0, 0, 1, 0, 0, 0, 3⟩, .f ⟨12, 23, 1, 0, 2, 0, 0, 0, 3⟩, .s 143 3, .s 143 3]⟩,
    ⟨-1, -3, 11, 39, [[.f ⟨12, 23, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 23, 1, 0, 2, 0, 0, 0, 0⟩, .s 143, .s 143], [.s 9, .s 9, .s 9, .s 9], [.s 10, .s 10, .s 10, .s 10], [.s 22, .s 22, .s 22, .s 22], [.s 23, .s 23, .s 23, .s 23]], [.s 9 2, .s 9 2, .s 9 2, .s 9 2]⟩,
    ⟨0, -3, 0, 46, [[.s 0, .s 0, .s 0, .s 0], [.s 1, .s 1, .s 1, .s 1], [.s 98, .s 98, .s 98, .s 98], [.s 48, .s 48, .s 48, .s 48]], [.s 1 2, .s 1 2, .s 1 2, .s 1 2]⟩,
    ⟨0, -3, 1, 45, [[.s 1, .s 1, .s 1, .s 1], [.s 15, .s 15, .s 15, .s 15], [.s 48, .s 48, .s 48, .s 48], [.s 49, .s 49, .s 49, .s 49]], [.s 15 1, .s 15 1, .s 15 1, .s 15 1]⟩,
    ⟨0, -3, 2, 35, [[.s 2, .s 2, .s 2, .s 2], [.s 16, .s 16, .s 16, .s 16], [.s 24, .s 24, .s 24, .s 24], [.s 50, .s 50, .s 50, .s 50]], [.s 24 2, .s 24 2, .s 24 2, .s 24 2]⟩,
    ⟨0, -3, 3, 44, [[.s 3, .s 3, .s 3, .s 3], [.s 13, .s 13, .s 13, .s 13], [.s 17, .s 17, .s 17, .s 17], [.s 51, .s 51, .s 51, .s 51]], [.s 17 1, .s 17 1, .s 17 1, .s 17 1]⟩,
    ⟨0, -3, 4, 36, [[.s 4, .s 4, .s 4, .s 4], [.s 14, .s 14, .s 14, .s 14], [.s 18, .s 18, .s 18, .s 18], [.s 52, .s 52, .s 52, .s 52]], [.s 14 1, .s 14 1, .s 14 1, .s 14 1]⟩,
    ⟨0, -3, 5, 43, [[.s 5, .s 5, .s 5, .s 5], [.s 15, .s 15, .s 15, .s 15], [.s 19, .s 19, .s 19, .s 19], [.s 53, .s 53, .s 53, .s 53]], [.s 19 1, .s 19 1, .s 19 1, .s 19 1]⟩,
    ⟨0, -3, 6, 37, [[.s 6, .s 6, .s 6, .s 6], [.s 9, .s 9, .s 9, .s 9], [.s 16, .s 16, .s 16, .s 16], [.s 21, .s 21, .s 21, .s 21], [.s 54, .s 54, .s 54, .s 54]], [.s 16 2, .s 16 2, .s 16 2, .s 16 2]⟩,
    ⟨0, -3, 7, 42, [[.s 7, .s 7, .s 7, .s 7], [.s 17, .s 17, .s 17, .s 17], [.s 20, .s 20, .s 20, .s 20], [.s 55, .s 55, .s 55, .s 55], [.s 56, .s 56, .s 56, .s 56]], [.s 20 2, .s 20 2, .s 20 2, .s 20 2]⟩,
    ⟨0, -3, 8, 41, [[.s 7, .s 7, .s 7, .s 7], [.s 8, .s 8, .s 8, .s 8], [.s 19, .s 19, .s 19, .s 19], [.s 22, .s 22, .s 22, .s 22], [.s 56, .s 56, .s 56, .s 56]], [.s 22 2, .s 22 2, .s 22 2, .s 22 2]⟩,
    ⟨0, -3, 9, 38, [[.s 9, .s 9, .s 9, .s 9], [.s 18, .s 18, .s 18, .s 18], [.s 23, .s 23, .s 23, .s 23], [.s 54, .s 54, .s 54, .s 54], [.s 57, .s 57, .s 57, .s 57]], [.s 18 3, .s 18 3, .s 18 3, .s 18 3]⟩,
    ⟨0, -3, 10, 40, [[.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11], [.s 20, .s 20, .s 20, .s 20], [.s 23, .s 23, .s 23, .s 23], [.s 58, .s 58, .s 58, .s 58]], [.s 11 3, .s 11 3, .s 11 3, .s 11 3]⟩,
    ⟨0, -3, 11, 39, [[.s 11, .s 11, .s 11, .s 11], [.s 21, .s 21, .s 21, .s 21], [.s 22, .s 22, .s 22, .s 22], [.s 58, .s 58, .s 58, .s 58], [.s 59, .s 59, .s 59, .s 59]], [.s 21 2, .s 21 2, .s 21 2, .s 21 2]⟩,
    ⟨0, -2, 0, 34, [[.g 12 0, .f ⟨12, 0, 1, 0, 1, 0, 0, 0, 0⟩, .s 108, .s 108], [.g 12 1, .f ⟨12, 1, 1, 0, 1, 0, 0, 0, 0⟩, .s 109, .s 109], [.s 14, .s 14, .s 14, .s 14], [.s 60, .s 60, .s 60, .s 60]], [.f ⟨12, 1, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨12, 1, 1, 0, 1, 0, 0, 0, 2⟩, .s 109 2, .s 109 2]⟩,
    ⟨0, -2, 1, 33, [[.g 12 1, .f ⟨12, 1, 1, 0, 1, 0, 0, 0, 0⟩, .s 109, .s 109], [.s 27, .s 27, .s 27, .s 27], [.s 60, .s 60, .s 60, .s 60], [.s 61, .s 61, .s 61, .s 61]], [.s 27 1, .s 27 1, .s 27 1, .s 27 1]⟩,
    ⟨0, -2, 2, 23, [[.g 12 2, .f ⟨12, 2, 1, 0, 1, 0, 0, 0, 0⟩, .s 110, .s 110], [.s 28, .s 28, .s 28, .s 28], [.g 12 12, .f ⟨12, 12, 1, 0, 1, 0, 0, 0, 0⟩, .s 132, .s 132], [.s 62, .s 62, .s 62, .s 62]], [.f ⟨12, 12, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨12, 12, 1, 0, 1, 0, 0, 0, 2⟩, .s 132 2, .s 132 2]⟩,
    ⟨0, -2, 3, 32, [[.g 12 3, .f ⟨12, 3, 1, 0, 1, 0, 0, 0, 0⟩, .s 111, .s 111], [.s 25, .s 25, .s 25, .s 25], [.s 29, .s 29, .s 29, .s 29], [.s 63, .s 63, .s 63, .s 63]], [.s 29 1, .s 29 1, .s 29 1, .s 29 1]⟩,
    ⟨0, -2, 4, 24, [[.g 12 4, .f ⟨12, 4, 1, 0, 1, 0, 0, 0, 0⟩, .s 112, .s 112], [.s 26, .s 26, .s 26, .s 26], [.s 30, .s 30, .s 30, .s 30], [.s 64, .s 64, .s 64, .s 64]], [.s 26 1, .s 26 1, .s 26 1, .s 26 1]⟩,
    ⟨0, -2, 5, 31, [[.g 12 5, .f ⟨12, 5, 1, 0, 1, 0, 0, 0, 0⟩, .s 113, .s 113], [.s 27, .s 27, .s 27, .s 27], [.s 31, .s 31, .s 31, .s 31], [.s 65, .s 65, .s 65, .s 65]], [.s 31 1, .s 31 1, .s 31 1, .s 31 1]⟩,
    ⟨0, -2, 6, 25, [[.g 12 6, .f ⟨12, 6, 1, 0, 1, 0, 0, 0, 0⟩, .s 114, .s 114], [.g 12 9, .f ⟨12, 9, 1, 0, 1, 0, 0, 0, 0⟩, .s 117, .s 117], [.s 28, .s 28, .s 28, .s 28], [.s 33, .s 33, .s 33, .s 33], [.s 66, .s 66, .s 66, .s 66]], [.s 28 2, .s 28 2, .s 28 2, .s 28 2]⟩,
    ⟨0, -2, 7, 30, [[.g 12 7, .f ⟨12, 7, 1, 0, 1, 0, 0, 0, 0⟩, .s 115, .s 115], [.s 29, .s 29, .s 29, .s 29], [.s 32, .s 32, .s 32, .s 32], [.s 67, .s 67, .s 67, .s 67], [.s 68, .s 68, .s 68, .s 68]], [.s 32 2, .s 32 2, .s 32 2, .s 32 2]⟩,
    ⟨0, -2, 8, 29, [[.g 12 7, .f ⟨12, 7, 1, 0, 1, 0, 0, 0, 0⟩, .s 115, .s 115], [.g 12 8, .f ⟨12, 8, 1, 0, 1, 0, 0, 0, 0⟩, .s 116, .s 116], [.s 31, .s 31, .s 31, .s 31], [.s 34, .s 34, .s 34, .s 34], [.s 68, .s 68, .s 68, .s 68]], [.s 34 2, .s 34 2, .s 34 2, .s 34 2]⟩,
    ⟨0, -2, 9, 26, [[.g 12 9, .f ⟨12, 9, 1, 0, 1, 0, 0, 0, 0⟩, .s 117, .s 117], [.s 30, .s 30, .s 30, .s 30], [.s 35, .s 35, .s 35, .s 35], [.s 66, .s 66, .s 66, .s 66], [.s 69, .s 69, .s 69, .s 69]], [.s 30 3, .s 30 3, .s 30 3, .s 30 3]⟩,
    ⟨0, -2, 10, 28, [[.g 12 10, .f ⟨12, 10, 1, 0, 1, 0, 0, 0, 0⟩, .s 118, .s 118], [.g 12 11, .f ⟨12, 11, 1, 0, 1, 0, 0, 0, 0⟩, .s 119, .s 119], [.s 32, .s 32, .s 32, .s 32], [.s 35, .s 35, .s 35, .s 35], [.s 70, .s 70, .s 70, .s 70]], [.f ⟨12, 11, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨12, 11, 1, 0, 1, 0, 0, 0, 3⟩, .s 119 3, .s 119 3]⟩,
    ⟨0, -2, 11, 27, [[.g 12 11, .f ⟨12, 11, 1, 0, 1, 0, 0, 0, 0⟩, .s 119, .s 119], [.s 33, .s 33, .s 33, .s 33], [.s 34, .s 34, .s 34, .s 34], [.s 70, .s 70, .s 70, .s 70], [.s 71, .s 71, .s 71, .s 71]], [.s 33 2, .s 33 2, .s 33 2, .s 33 2]⟩,
    ⟨1, -4, 0, 58, [[.s 96, .s 96, .s 96, .s 96], [.s 97, .s 97, .s 97, .s 97], [.s 122, .s 122, .s 122, .s 122], [.s 72, .s 72, .s 72, .s 72]], [.s 97 2, .s 97 2, .s 97 2, .s 97 2]⟩,
    ⟨1, -4, 1, 57, [[.s 97, .s 97, .s 97, .s 97], [.s 39, .s 39, .s 39, .s 39], [.s 72, .s 72, .s 72, .s 72], [.s 73, .s 73, .s 73, .s 73]], [.s 39 1, .s 39 1, .s 39 1, .s 39 1]⟩,
    ⟨1, -4, 2, 47, [[.s 98, .s 98, .s 98, .s 98], [.s 40, .s 40, .s 40, .s 40], [.s 48, .s 48, .s 48, .s 48], [.s 74, .s 74, .s 74, .s 74]], [.s 48 2, .s 48 2, .s 48 2, .s 48 2]⟩,
    ⟨1, -4, 3, 56, [[.s 99, .s 99, .s 99, .s 99], [.s 37, .s 37, .s 37, .s 37], [.s 41, .s 41, .s 41, .s 41], [.s 75, .s 75, .s 75, .s 75]], [.s 41 1, .s 41 1, .s 41 1, .s 41 1]⟩,
    ⟨1, -4, 4, 48, [[.s 100, .s 100, .s 100, .s 100], [.s 38, .s 38, .s 38, .s 38], [.s 42, .s 42, .s 42, .s 42], [.s 76, .s 76, .s 76, .s 76]], [.s 38 1, .s 38 1, .s 38 1, .s 38 1]⟩,
    ⟨1, -4, 5, 55, [[.s 101, .s 101, .s 101, .s 101], [.s 39, .s 39, .s 39, .s 39], [.s 43, .s 43, .s 43, .s 43], [.s 77, .s 77, .s 77, .s 77]], [.s 43 1, .s 43 1, .s 43 1, .s 43 1]⟩,
    ⟨1, -4, 6, 49, [[.s 102, .s 102, .s 102, .s 102], [.s 105, .s 105, .s 105, .s 105], [.s 40, .s 40, .s 40, .s 40], [.s 45, .s 45, .s 45, .s 45], [.s 78, .s 78, .s 78, .s 78]], [.s 40 2, .s 40 2, .s 40 2, .s 40 2]⟩,
    ⟨1, -4, 7, 54, [[.s 103, .s 103, .s 103, .s 103], [.s 41, .s 41, .s 41, .s 41], [.s 44, .s 44, .s 44, .s 44], [.s 79, .s 79, .s 79, .s 79], [.s 80, .s 80, .s 80, .s 80]], [.s 44 2, .s 44 2, .s 44 2, .s 44 2]⟩,
    ⟨1, -4, 8, 53, [[.s 103, .s 103, .s 103, .s 103], [.s 104, .s 104, .s 104, .s 104], [.s 43, .s 43, .s 43, .s 43], [.s 46, .s 46, .s 46, .s 46], [.s 80, .s 80, .s 80, .s 80]], [.s 46 2, .s 46 2, .s 46 2, .s 46 2]⟩,
    ⟨1, -4, 9, 50, [[.s 105, .s 105, .s 105, .s 105], [.s 42, .s 42, .s 42, .s 42], [.s 47, .s 47, .s 47, .s 47], [.s 78, .s 78, .s 78, .s 78], [.s 81, .s 81, .s 81, .s 81]], [.s 42 3, .s 42 3, .s 42 3, .s 42 3]⟩,
    ⟨1, -4, 10, 52, [[.s 106, .s 106, .s 106, .s 106], [.s 107, .s 107, .s 107, .s 107], [.s 44, .s 44, .s 44, .s 44], [.s 47, .s 47, .s 47, .s 47], [.s 82, .s 82, .s 82, .s 82]], [.s 107 3, .s 107 3, .s 107 3, .s 107 3]⟩,
    ⟨1, -4, 11, 51, [[.s 107, .s 107, .s 107, .s 107], [.s 45, .s 45, .s 45, .s 45], [.s 46, .s 46, .s 46, .s 46], [.s 82, .s 82, .s 82, .s 82], [.s 83, .s 83, .s 83, .s 83]], [.s 45 2, .s 45 2, .s 45 2, .s 45 2]⟩,
    ⟨1, -3, 0, 46, [[.s 12, .s 12, .s 12, .s 12], [.s 13, .s 13, .s 13, .s 13], [.s 38, .s 38, .s 38, .s 38], [.s 84, .s 84, .s 84, .s 84]], [.s 13 2, .s 13 2, .s 13 2, .s 13 2]⟩,
    ⟨1, -3, 1, 45, [[.s 13, .s 13, .s 13, .s 13], [.s 51, .s 51, .s 51, .s 51], [.s 84, .s 84, .s 84, .s 84], [.s 85, .s 85, .s 85, .s 85]], [.s 51 1, .s 51 1, .s 51 1, .s 51 1]⟩,
    ⟨1, -3, 2, 35, [[.s 14, .s 14, .s 14, .s 14], [.s 52, .s 52, .s 52, .s 52], [.s 60, .s 60, .s 60, .s 60], [.s 86, .s 86, .s 86, .s 86]], [.s 60 2, .s 60 2, .s 60 2, .s 60 2]⟩,
    ⟨1, -3, 3, 44, [[.s 15, .s 15, .s 15, .s 15], [.s 49, .s 49, .s 49, .s 49], [.s 53, .s 53, .s 53, .s 53], [.s 87, .s 87, .s 87, .s 87]], [.s 53 1, .s 53 1, .s 53 1, .s 53 1]⟩,
    ⟨1, -3, 4, 36, [[.s 16, .s 16, .s 16, .s 16], [.s 50, .s 50, .s 50, .s 50], [.s 54, .s 54, .s 54, .s 54], [.s 88, .s 88, .s 88, .s 88]], [.s 50 1, .s 50 1, .s 50 1, .s 50 1]⟩,
    ⟨1, -3, 5, 43, [[.s 17, .s 17, .s 17, .s 17], [.s 51, .s 51, .s 51, .s 51], [.s 55, .s 55, .s 55, .s 55], [.s 89, .s 89, .s 89, .s 89]], [.s 55 1, .s 55 1, .s 55 1, .s 55 1]⟩,
    ⟨1, -3, 6, 37, [[.s 18, .s 18, .s 18, .s 18], [.s 21, .s 21, .s 21, .s 21], [.s 52, .s 52, .s 52, .s 52], [.s 57, .s 57, .s 57, .s 57], [.s 90, .s 90, .s 90, .s 90]], [.s 52 2, .s 52 2, .s 52 2, .s 52 2]⟩,
    ⟨1, -3, 7, 42, [[.s 19, .s 19, .s 19, .s 19], [.s 53, .s 53, .s 53, .s 53], [.s 56, .s 56, .s 56, .s 56], [.s 91, .s 91, .s 91, .s 91], [.s 92, .s 92, .s 92, .s 92]], [.s 56 2, .s 56 2, .s 56 2, .s 56 2]⟩,
    ⟨1, -3, 8, 41, [[.s 19, .s 19, .s 19, .s 19], [.s 20, .s 20, .s 20, .s 20], [.s 55, .s 55, .s 55, .s 55], [.s 58, .s 58, .s 58, .s 58], [.s 92, .s 92, .s 92, .s 92]], [.s 58 2, .s 58 2, .s 58 2, .s 58 2]⟩,
    ⟨1, -3, 9, 38, [[.s 21, .s 21, .s 21, .s 21], [.s 54, .s 54, .s 54, .s 54], [.s 59, .s 59, .s 59, .s 59], [.s 90, .s 90, .s 90, .s 90], [.s 93, .s 93, .s 93, .s 93]], [.s 54 3, .s 54 3, .s 54 3, .s 54 3]⟩,
    ⟨1, -3, 10, 40, [[.s 22, .s 22, .s 22, .s 22], [.s 23, .s 23, .s 23, .s 23], [.s 56, .s 56, .s 56, .s 56], [.s 59, .s 59, .s 59, .s 59], [.s 94, .s 94, .s 94, .s 94]], [.s 23 3, .s 23 3, .s 23 3, .s 23 3]⟩,
    ⟨1, -3, 11, 39, [[.s 23, .s 23, .s 23, .s 23], [.s 57, .s 57, .s 57, .s 57], [.s 58, .s 58, .s 58, .s 58], [.s 94, .s 94, .s 94, .s 94], [.s 95, .s 95, .s 95, .s 95]], [.s 57 2, .s 57 2, .s 57 2, .s 57 2]⟩,
    ⟨1, -2, 0, 34, [[.s 24, .s 24, .s 24, .s 24], [.s 25, .s 25, .s 25, .s 25], [.s 50, .s 50, .s 50, .s 50], [.s 96, .s 96, .s 96, .s 96]], [.s 25 2, .s 25 2, .s 25 2, .s 25 2]⟩,
    ⟨1, -2, 1, 33, [[.s 25, .s 25, .s 25, .s 25], [.s 63, .s 63, .s 63, .s 63], [.s 96, .s 96, .s 96, .s 96], [.s 97, .s 97, .s 97, .s 97]], [.s 63 1, .s 63 1, .s 63 1, .s 63 1]⟩,
    ⟨1, -2, 2, 23, [[.s 26, .s 26, .s 26, .s 26], [.s 64, .s 64, .s 64, .s 64], [.g 13 0, .s 0, .f ⟨13, 0, 0, 1, 1, 0, 0, 0, 0⟩, .s 0], [.s 98, .s 98, .s 98, .s 98]], [.f ⟨13, 0, 0, 0, 0, 0, 0, 0, 2⟩, .s 0 2, .f ⟨13, 0, 0, 1, 1, 0, 0, 0, 2⟩, .s 0 2]⟩,
    ⟨1, -2, 3, 32, [[.s 27, .s 27, .s 27, .s 27], [.s 61, .s 61, .s 61, .s 61], [.s 65, .s 65, .s 65, .s 65], [.s 99, .s 99, .s 99, .s 99]], [.s 65 1, .s 65 1, .s 65 1, .s 65 1]⟩,
    ⟨1, -2, 4, 24, [[.s 28, .s 28, .s 28, .s 28], [.s 62, .s 62, .s 62, .s 62], [.s 66, .s 66, .s 66, .s 66], [.s 100, .s 100, .s 100, .s 100]], [.s 62 1, .s 62 1, .s 62 1, .s 62 1]⟩,
    ⟨1, -2, 5, 31, [[.s 29, .s 29, .s 29, .s 29], [.s 63, .s 63, .s 63, .s 63], [.s 67, .s 67, .s 67, .s 67], [.s 101, .s 101, .s 101, .s 101]], [.s 67 1, .s 67 1, .s 67 1, .s 67 1]⟩,
    ⟨1, -2, 6, 25, [[.s 30, .s 30, .s 30, .s 30], [.s 33, .s 33, .s 33, .s 33], [.s 64, .s 64, .s 64, .s 64], [.s 69, .s 69, .s 69, .s 69], [.s 102, .s 102, .s 102, .s 102]], [.s 64 2, .s 64 2, .s 64 2, .s 64 2]⟩,
    ⟨1, -2, 7, 30, [[.s 31, .s 31, .s 31, .s 31], [.s 65, .s 65, .s 65, .s 65], [.s 68, .s 68, .s 68, .s 68], [.s 103, .s 103, .s 103, .s 103], [.s 104, .s 104, .s 104, .s 104]], [.s 68 2, .s 68 2, .s 68 2, .s 68 2]⟩,
    ⟨1, -2, 8, 29, [[.s 31, .s 31, .s 31, .s 31], [.s 32, .s 32, .s 32, .s 32], [.s 67, .s 67, .s 67, .s 67], [.s 70, .s 70, .s 70, .s 70], [.s 104, .s 104, .s 104, .s 104]], [.s 70 2, .s 70 2, .s 70 2, .s 70 2]⟩,
    ⟨1, -2, 9, 26, [[.s 33, .s 33, .s 33, .s 33], [.s 66, .s 66, .s 66, .s 66], [.s 71, .s 71, .s 71, .s 71], [.s 102, .s 102, .s 102, .s 102], [.s 105, .s 105, .s 105, .s 105]], [.s 66 3, .s 66 3, .s 66 3, .s 66 3]⟩,
    ⟨1, -2, 10, 28, [[.s 34, .s 34, .s 34, .s 34], [.s 35, .s 35, .s 35, .s 35], [.s 68, .s 68, .s 68, .s 68], [.s 71, .s 71, .s 71, .s 71], [.s 106, .s 106, .s 106, .s 106]], [.s 35 3, .s 35 3, .s 35 3, .s 35 3]⟩,
    ⟨1, -2, 11, 27, [[.s 35, .s 35, .s 35, .s 35], [.s 69, .s 69, .s 69, .s 69], [.s 70, .s 70, .s 70, .s 70], [.s 106, .s 106, .s 106, .s 106], [.s 107, .s 107, .s 107, .s 107]], [.s 69 2, .s 69 2, .s 69 2, .s 69 2]⟩,
    ⟨2, -4, 0, 58, [[.s 36, .s 36, .s 36, .s 36], [.s 37, .s 37, .s 37, .s 37], [.s 134, .s 134, .s 134, .s 134], [.s 108, .s 108, .s 108, .s 108]], [.s 37 2, .s 37 2, .s 37 2, .s 37 2]⟩,
    ⟨2, -4, 1, 57, [[.s 37, .s 37, .s 37, .s 37], [.s 75, .s 75, .s 75, .s 75], [.s 108, .s 108, .s 108, .s 108], [.s 109, .s 109, .s 109, .s 109]], [.s 75 1, .s 75 1, .s 75 1, .s 75 1]⟩,
    ⟨2, -4, 2, 47, [[.s 38, .s 38, .s 38, .s 38], [.s 76, .s 76, .s 76, .s 76], [.s 84, .s 84, .s 84, .s 84], [.s 110, .s 110, .s 110, .s 110]], [.s 84 2, .s 84 2, .s 84 2, .s 84 2]⟩,
    ⟨2, -4, 3, 56, [[.s 39, .s 39, .s 39, .s 39], [.s 73, .s 73, .s 73, .s 73], [.s 77, .s 77, .s 77, .s 77], [.s 111, .s 111, .s 111, .s 111]], [.s 77 1, .s 77 1, .s 77 1, .s 77 1]⟩,
    ⟨2, -4, 4, 48, [[.s 40, .s 40, .s 40, .s 40], [.s 74, .s 74, .s 74, .s 74], [.s 78, .s 78, .s 78, .s 78], [.s 112, .s 112, .s 112, .s 112]], [.s 74 1, .s 74 1, .s 74 1, .s 74 1]⟩,
    ⟨2, -4, 5, 55, [[.s 41, .s 41, .s 41, .s 41], [.s 75, .s 75, .s 75, .s 75], [.s 79, .s 79, .s 79, .s 79], [.s 113, .s 113, .s 113, .s 113]], [.s 79 1, .s 79 1, .s 79 1, .s 79 1]⟩,
    ⟨2, -4, 6, 49, [[.s 42, .s 42, .s 42, .s 42], [.s 45, .s 45, .s 45, .s 45], [.s 76, .s 76, .s 76, .s 76], [.s 81, .s 81, .s 81, .s 81], [.s 114, .s 114, .s 114, .s 114]], [.s 76 2, .s 76 2, .s 76 2, .s 76 2]⟩,
    ⟨2, -4, 7, 54, [[.s 43, .s 43, .s 43, .s 43], [.s 77, .s 77, .s 77, .s 77], [.s 80, .s 80, .s 80, .s 80], [.s 115, .s 115, .s 115, .s 115], [.s 116, .s 116, .s 116, .s 116]], [.s 80 2, .s 80 2, .s 80 2, .s 80 2]⟩,
    ⟨2, -4, 8, 53, [[.s 43, .s 43, .s 43, .s 43], [.s 44, .s 44, .s 44, .s 44], [.s 79, .s 79, .s 79, .s 79], [.s 82, .s 82, .s 82, .s 82], [.s 116, .s 116, .s 116, .s 116]], [.s 82 2, .s 82 2, .s 82 2, .s 82 2]⟩,
    ⟨2, -4, 9, 50, [[.s 45, .s 45, .s 45, .s 45], [.s 78, .s 78, .s 78, .s 78], [.s 83, .s 83, .s 83, .s 83], [.s 114, .s 114, .s 114, .s 114], [.s 117, .s 117, .s 117, .s 117]], [.s 78 3, .s 78 3, .s 78 3, .s 78 3]⟩,
    ⟨2, -4, 10, 52, [[.s 46, .s 46, .s 46, .s 46], [.s 47, .s 47, .s 47, .s 47], [.s 80, .s 80, .s 80, .s 80], [.s 83, .s 83, .s 83, .s 83], [.s 118, .s 118, .s 118, .s 118]], [.s 47 3, .s 47 3, .s 47 3, .s 47 3]⟩,
    ⟨2, -4, 11, 51, [[.s 47, .s 47, .s 47, .s 47], [.s 81, .s 81, .s 81, .s 81], [.s 82, .s 82, .s 82, .s 82], [.s 118, .s 118, .s 118, .s 118], [.s 119, .s 119, .s 119, .s 119]], [.s 81 2, .s 81 2, .s 81 2, .s 81 2]⟩,
    ⟨2, -3, 0, 46, [[.s 48, .s 48, .s 48, .s 48], [.s 49, .s 49, .s 49, .s 49], [.s 74, .s 74, .s 74, .s 74], [.s 120, .s 120, .s 120, .s 120]], [.s 49 2, .s 49 2, .s 49 2, .s 49 2]⟩,
    ⟨2, -3, 1, 45, [[.s 49, .s 49, .s 49, .s 49], [.s 87, .s 87, .s 87, .s 87], [.s 120, .s 120, .s 120, .s 120], [.s 121, .s 121, .s 121, .s 121]], [.s 87 1, .s 87 1, .s 87 1, .s 87 1]⟩,
    ⟨2, -3, 2, 35, [[.s 50, .s 50, .s 50, .s 50], [.s 88, .s 88, .s 88, .s 88], [.s 96, .s 96, .s 96, .s 96], [.s 122, .s 122, .s 122, .s 122]], [.s 96 2, .s 96 2, .s 96 2, .s 96 2]⟩,
    ⟨2, -3, 3, 44, [[.s 51, .s 51, .s 51, .s 51], [.s 85, .s 85, .s 85, .s 85], [.s 89, .s 89, .s 89, .s 89], [.s 123, .s 123, .s 123, .s 123]], [.s 89 1, .s 89 1, .s 89 1, .s 89 1]⟩,
    ⟨2, -3, 4, 36, [[.s 52, .s 52, .s 52, .s 52], [.s 86, .s 86, .s 86, .s 86], [.s 90, .s 90, .s 90, .s 90], [.s 124, .s 124, .s 124, .s 124]], [.s 86 1, .s 86 1, .s 86 1, .s 86 1]⟩,
    ⟨2, -3, 5, 43, [[.s 53, .s 53, .s 53, .s 53], [.s 87, .s 87, .s 87, .s 87], [.s 91, .s 91, .s 91, .s 91], [.s 125, .s 125, .s 125, .s 125]], [.s 91 1, .s 91 1, .s 91 1, .s 91 1]⟩,
    ⟨2, -3, 6, 37, [[.s 54, .s 54, .s 54, .s 54], [.s 57, .s 57, .s 57, .s 57], [.s 88, .s 88, .s 88, .s 88], [.s 93, .s 93, .s 93, .s 93], [.s 126, .s 126, .s 126, .s 126]], [.s 88 2, .s 88 2, .s 88 2, .s 88 2]⟩,
    ⟨2, -3, 7, 42, [[.s 55, .s 55, .s 55, .s 55], [.s 89, .s 89, .s 89, .s 89], [.s 92, .s 92, .s 92, .s 92], [.s 127, .s 127, .s 127, .s 127], [.s 128, .s 128, .s 128, .s 128]], [.s 92 2, .s 92 2, .s 92 2, .s 92 2]⟩,
    ⟨2, -3, 8, 41, [[.s 55, .s 55, .s 55, .s 55], [.s 56, .s 56, .s 56, .s 56], [.s 91, .s 91, .s 91, .s 91], [.s 94, .s 94, .s 94, .s 94], [.s 128, .s 128, .s 128, .s 128]], [.s 94 2, .s 94 2, .s 94 2, .s 94 2]⟩,
    ⟨2, -3, 9, 38, [[.s 57, .s 57, .s 57, .s 57], [.s 90, .s 90, .s 90, .s 90], [.s 95, .s 95, .s 95, .s 95], [.s 126, .s 126, .s 126, .s 126], [.s 129, .s 129, .s 129, .s 129]], [.s 90 3, .s 90 3, .s 90 3, .s 90 3]⟩,
    ⟨2, -3, 10, 40, [[.s 58, .s 58, .s 58, .s 58], [.s 59, .s 59, .s 59, .s 59], [.s 92, .s 92, .s 92, .s 92], [.s 95, .s 95, .s 95, .s 95], [.s 130, .s 130, .s 130, .s 130]], [.s 59 3, .s 59 3, .s 59 3, .s 59 3]⟩,
    ⟨2, -3, 11, 39, [[.s 59, .s 59, .s 59, .s 59], [.s 93, .s 93, .s 93, .s 93], [.s 94, .s 94, .s 94, .s 94], [.s 130, .s 130, .s 130, .s 130], [.s 131, .s 131, .s 131, .s 131]], [.s 93 2, .s 93 2, .s 93 2, .s 93 2]⟩,
    ⟨2, -2, 0, 34, [[.s 60, .s 60, .s 60, .s 60], [.s 61, .s 61, .s 61, .s 61], [.s 86, .s 86, .s 86, .s 86], [.g 13 12, .s 36, .f ⟨13, 12, 0, 1, 1, 0, 0, 0, 0⟩, .s 36]], [.s 61 2, .s 61 2, .s 61 2, .s 61 2]⟩,
    ⟨2, -2, 1, 33, [[.s 61, .s 61, .s 61, .s 61], [.s 99, .s 99, .s 99, .s 99], [.g 13 12, .s 36, .f ⟨13, 12, 0, 1, 1, 0, 0, 0, 0⟩, .s 36], [.g 13 13, .s 37, .f ⟨13, 13, 0, 1, 1, 0, 0, 0, 0⟩, .s 37]], [.s 99 1, .s 99 1, .s 99 1, .s 99 1]⟩,
    ⟨2, -2, 2, 23, [[.s 62, .s 62, .s 62, .s 62], [.s 100, .s 100, .s 100, .s 100], [.g 3 0, .s 12, .f ⟨4, 12, 0, 1, 0, 0, 0, 0, 0⟩, .s 12], [.g 13 14, .s 38, .f ⟨13, 14, 0, 1, 1, 0, 0, 0, 0⟩, .s 38]], [.f ⟨3, 0, 0, 0, 0, 0, 0, 0, 2⟩, .s 12 2, .f ⟨4, 12, 0, 1, 0, 0, 0, 0, 2⟩, .s 12 2]⟩,
    ⟨2, -2, 3, 32, [[.s 63, .s 63, .s 63, .s 63], [.s 97, .s 97, .s 97, .s 97], [.s 101, .s 101, .s 101, .s 101], [.g 13 15, .s 39, .f ⟨13, 15, 0, 1, 1, 0, 0, 0, 0⟩, .s 39]], [.s 101 1, .s 101 1, .s 101 1, .s 101 1]⟩,
    ⟨2, -2, 4, 24, [[.s 64, .s 64, .s 64, .s 64], [.s 98, .s 98, .s 98, .s 98], [.s 102, .s 102, .s 102, .s 102], [.g 13 16, .s 40, .f ⟨13, 16, 0, 1, 1, 0, 0, 0, 0⟩, .s 40]], [.s 98 1, .s 98 1, .s 98 1, .s 98 1]⟩,
    ⟨2, -2, 5, 31, [[.s 65, .s 65, .s 65, .s 65], [.s 99, .s 99, .s 99, .s 99], [.s 103, .s 103, .s 103, .s 103], [.g 13 17, .s 41, .f ⟨13, 17, 0, 1, 1, 0, 0, 0, 0⟩, .s 41]], [.s 103 1, .s 103 1, .s 103 1, .s 103 1]⟩,
    ⟨2, -2, 6, 25, [[.s 66, .s 66, .s 66, .s 66], [.s 69, .s 69, .s 69, .s 69], [.s 100, .s 100, .s 100, .s 100], [.s 105, .s 105, .s 105, .s 105], [.g 13 18, .s 42, .f ⟨13, 18, 0, 1, 1, 0, 0, 0, 0⟩, .s 42]], [.s 100 2, .s 100 2, .s 100 2, .s 100 2]⟩,
    ⟨2, -2, 7, 30, [[.s 67, .s 67, .s 67, .s 67], [.s 101, .s 101, .s 101, .s 101], [.s 104, .s 104, .s 104, .s 104], [.g 13 19, .s 43, .f ⟨13, 19, 0, 1, 1, 0, 0, 0, 0⟩, .s 43], [.g 13 20, .s 44, .f ⟨13, 20, 0, 1, 1, 0, 0, 0, 0⟩, .s 44]], [.s 104 2, .s 104 2, .s 104 2, .s 104 2]⟩,
    ⟨2, -2, 8, 29, [[.s 67, .s 67, .s 67, .s 67], [.s 68, .s 68, .s 68, .s 68], [.s 103, .s 103, .s 103, .s 103], [.s 106, .s 106, .s 106, .s 106], [.g 13 20, .s 44, .f ⟨13, 20, 0, 1, 1, 0, 0, 0, 0⟩, .s 44]], [.s 106 2, .s 106 2, .s 106 2, .s 106 2]⟩,
    ⟨2, -2, 9, 26, [[.s 69, .s 69, .s 69, .s 69], [.s 102, .s 102, .s 102, .s 102], [.s 107, .s 107, .s 107, .s 107], [.g 13 18, .s 42, .f ⟨13, 18, 0, 1, 1, 0, 0, 0, 0⟩, .s 42], [.g 13 21, .s 45, .f ⟨13, 21, 0, 1, 1, 0, 0, 0, 0⟩, .s 45]], [.s 102 3, .s 102 3, .s 102 3, .s 102 3]⟩,
    ⟨2, -2, 10, 28, [[.s 70, .s 70, .s 70, .s 70], [.s 71, .s 71, .s 71, .s 71], [.s 104, .s 104, .s 104, .s 104], [.s 107, .s 107, .s 107, .s 107], [.g 13 22, .s 46, .f ⟨13, 22, 0, 1, 1, 0, 0, 0, 0⟩, .s 46]], [.s 71 3, .s 71 3, .s 71 3, .s 71 3]⟩,
    ⟨2, -2, 11, 27, [[.s 71, .s 71, .s 71, .s 71], [.s 105, .s 105, .s 105, .s 105], [.s 106, .s 106, .s 106, .s 106], [.g 13 22, .s 46, .f ⟨13, 22, 0, 1, 1, 0, 0, 0, 0⟩, .s 46], [.g 13 23, .s 47, .f ⟨13, 23, 0, 1, 1, 0, 0, 0, 0⟩, .s 47]], [.s 105 2, .s 105 2, .s 105 2, .s 105 2]⟩,
    ⟨3, -4, 0, 58, [[.s 72, .s 72, .s 72, .s 72], [.s 73, .s 73, .s 73, .s 73], [.s 2, .s 2, .s 2, .s 2], [.s 24, .s 24, .s 24, .s 24]], [.s 73 2, .s 73 2, .s 73 2, .s 73 2]⟩,
    ⟨3, -4, 1, 57, [[.s 73, .s 73, .s 73, .s 73], [.s 111, .s 111, .s 111, .s 111], [.s 24, .s 24, .s 24, .s 24], [.s 25, .s 25, .s 25, .s 25]], [.s 111 1, .s 111 1, .s 111 1, .s 111 1]⟩,
    ⟨3, -4, 2, 47, [[.s 74, .s 74, .s 74, .s 74], [.s 112, .s 112, .s 112, .s 112], [.s 120, .s 120, .s 120, .s 120], [.s 26, .s 26, .s 26, .s 26]], [.s 120 2, .s 120 2, .s 120 2, .s 120 2]⟩,
    ⟨3, -4, 3, 56, [[.s 75, .s 75, .s 75, .s 75], [.s 109, .s 109, .s 109, .s 109], [.s 113, .s 113, .s 113, .s 113], [.s 27, .s 27, .s 27, .s 27]], [.s 113 1, .s 113 1, .s 113 1, .s 113 1]⟩,
    ⟨3, -4, 4, 48, [[.s 76, .s 76, .s 76, .s 76], [.s 110, .s 110, .s 110, .s 110], [.s 114, .s 114, .s 114, .s 114], [.s 28, .s 28, .s 28, .s 28]], [.s 110 1, .s 110 1, .s 110 1, .s 110 1]⟩,
    ⟨3, -4, 5, 55, [[.s 77, .s 77, .s 77, .s 77], [.s 111, .s 111, .s 111, .s 111], [.s 115, .s 115, .s 115, .s 115], [.s 29, .s 29, .s 29, .s 29]], [.s 115 1, .s 115 1, .s 115 1, .s 115 1]⟩,
    ⟨3, -4, 6, 49, [[.s 78, .s 78, .s 78, .s 78], [.s 81, .s 81, .s 81, .s 81], [.s 112, .s 112, .s 112, .s 112], [.s 117, .s 117, .s 117, .s 117], [.s 30, .s 30, .s 30, .s 30]], [.s 112 2, .s 112 2, .s 112 2, .s 112 2]⟩,
    ⟨3, -4, 7, 54, [[.s 79, .s 79, .s 79, .s 79], [.s 113, .s 113, .s 113, .s 113], [.s 116, .s 116, .s 116, .s 116], [.s 31, .s 31, .s 31, .s 31], [.s 32, .s 32, .s 32, .s 32]], [.s 116 2, .s 116 2, .s 116 2, .s 116 2]⟩,
    ⟨3, -4, 8, 53, [[.s 79, .s 79, .s 79, .s 79], [.s 80, .s 80, .s 80, .s 80], [.s 115, .s 115, .s 115, .s 115], [.s 118, .s 118, .s 118, .s 118], [.s 32, .s 32, .s 32, .s 32]], [.s 118 2, .s 118 2, .s 118 2, .s 118 2]⟩,
    ⟨3, -4, 9, 50, [[.s 81, .s 81, .s 81, .s 81], [.s 114, .s 114, .s 114, .s 114], [.s 119, .s 119, .s 119, .s 119], [.s 30, .s 30, .s 30, .s 30], [.s 33, .s 33, .s 33, .s 33]], [.s 114 3, .s 114 3, .s 114 3, .s 114 3]⟩,
    ⟨3, -4, 10, 52, [[.s 82, .s 82, .s 82, .s 82], [.s 83, .s 83, .s 83, .s 83], [.s 116, .s 116, .s 116, .s 116], [.s 119, .s 119, .s 119, .s 119], [.s 34, .s 34, .s 34, .s 34]], [.s 83 3, .s 83 3, .s 83 3, .s 83 3]⟩,
    ⟨3, -4, 11, 51, [[.s 83, .s 83, .s 83, .s 83], [.s 117, .s 117, .s 117, .s 117], [.s 118, .s 118, .s 118, .s 118], [.s 34, .s 34, .s 34, .s 34], [.s 35, .s 35, .s 35, .s 35]], [.s 117 2, .s 117 2, .s 117 2, .s 117 2]⟩,
    ⟨3, -3, 0, 46, [[.s 84, .s 84, .s 84, .s 84], [.s 85, .s 85, .s 85, .s 85], [.s 110, .s 110, .s 110, .s 110], [.s 132, .s 132, .s 132, .s 132]], [.s 85 2, .s 85 2, .s 85 2, .s 85 2]⟩,
    ⟨3, -3, 1, 45, [[.s 85, .s 85, .s 85, .s 85], [.s 123, .s 123, .s 123, .s 123], [.s 132, .s 132, .s 132, .s 132], [.s 133, .s 133, .s 133, .s 133]], [.s 123 1, .s 123 1, .s 123 1, .s 123 1]⟩,
    ⟨3, -3, 2, 35, [[.s 86, .s 86, .s 86, .s 86], [.s 124, .s 124, .s 124, .s 124], [.g 13 12, .s 36, .f ⟨13, 12, 0, 1, 1, 0, 0, 0, 0⟩, .s 36], [.s 134, .s 134, .s 134, .s 134]], [.f ⟨13, 12, 0, 0, 0, 0, 0, 0, 2⟩, .s 36 2, .f ⟨13, 12, 0, 1, 1, 0, 0, 0, 2⟩, .s 36 2]⟩,
    ⟨3, -3, 3, 44, [[.s 87, .s 87, .s 87, .s 87], [.s 121, .s 121, .s 121, .s 121], [.s 125, .s 125, .s 125, .s 125], [.s 135, .s 135, .s 135, .s 135]], [.s 125 1, .s 125 1, .s 125 1, .s 125 1]⟩,
    ⟨3, -3, 4, 36, [[.s 88, .s 88, .s 88, .s 88], [.s 122, .s 122, .s 122, .s 122], [.s 126, .s 126, .s 126, .s 126], [.s 136, .s 136, .s 136, .s 136]], [.s 122 1, .s 122 1, .s 122 1, .s 122 1]⟩,
    ⟨3, -3, 5, 43, [[.s 89, .s 89, .s 89, .s 89], [.s 123, .s 123, .s 123, .s 123], [.s 127, .s 127, .s 127, .s 127], [.s 137, .s 137, .s 137, .s 137]], [.s 127 1, .s 127 1, .s 127 1, .s 127 1]⟩,
    ⟨3, -3, 6, 37, [[.s 90, .s 90, .s 90, .s 90], [.s 93, .s 93, .s 93, .s 93], [.s 124, .s 124, .s 124, .s 124], [.s 129, .s 129, .s 129, .s 129], [.s 138, .s 138, .s 138, .s 138]], [.s 124 2, .s 124 2, .s 124 2, .s 124 2]⟩,
    ⟨3, -3, 7, 42, [[.s 91, .s 91, .s 91, .s 91], [.s 125, .s 125, .s 125, .s 125], [.s 128, .s 128, .s 128, .s 128], [.s 139, .s 139, .s 139, .s 139], [.s 140, .s 140, .s 140, .s 140]], [.s 128 2, .s 128 2, .s 128 2, .s 128 2]⟩,
    ⟨3, -3, 8, 41, [[.s 91, .s 91, .s 91, .s 91], [.s 92, .s 92, .s 92, .s 92], [.s 127, .s 127, .s 127, .s 127], [.s 130, .s 130, .s 130, .s 130], [.s 140, .s 140, .s 140, .s 140]], [.s 130 2, .s 130 2, .s 130 2, .s 130 2]⟩,
    ⟨3, -3, 9, 38, [[.s 93, .s 93, .s 93, .s 93], [.s 126, .s 126, .s 126, .s 126], [.s 131, .s 131, .s 131, .s 131], [.s 138, .s 138, .s 138, .s 138], [.s 141, .s 141, .s 141, .s 141]], [.s 126 3, .s 126 3, .s 126 3, .s 126 3]⟩,
    ⟨3, -3, 10, 40, [[.s 94, .s 94, .s 94, .s 94], [.s 95, .s 95, .s 95, .s 95], [.s 128, .s 128, .s 128, .s 128], [.s 131, .s 131, .s 131, .s 131], [.s 142, .s 142, .s 142, .s 142]], [.s 95 3, .s 95 3, .s 95 3, .s 95 3]⟩,
    ⟨3, -3, 11, 39, [[.s 95, .s 95, .s 95, .s 95], [.s 129, .s 129, .s 129, .s 129], [.s 130, .s 130, .s 130, .s 130], [.s 142, .s 142, .s 142, .s 142], [.s 143, .s 143, .s 143, .s 143]], [.s 129 2, .s 129 2, .s 129 2, .s 129 2]⟩,
    ⟨4, -3, 0, 46, [[.s 120, .s 120, .s 120, .s 120], [.s 121, .s 121, .s 121, .s 121], [.s 26, .s 26, .s 26, .s 26], [.f ⟨13, 0, 0, 0, 1, 0, 0, 0, 0⟩, .s 0, .f ⟨13, 0, 0, 1, 2, 0, 0, 0, 0⟩, .s 0]], [.s 121 2, .s 121 2, .s 121 2, .s 121 2]⟩,
    ⟨4, -3, 1, 45, [[.s 121, .s 121, .s 121, .s 121], [.s 135, .s 135, .s 135, .s 135], [.f ⟨13, 0, 0, 0, 1, 0, 0, 0, 0⟩, .s 0, .f ⟨13, 0, 0, 1, 2, 0, 0, 0, 0⟩, .s 0], [.f ⟨13, 1, 0, 0, 1, 0, 0, 0, 0⟩, .s 1, .f ⟨13, 1, 0, 1, 2, 0, 0, 0, 0⟩, .s 1]], [.s 135 1, .s 135 1, .s 135 1, .s 135 1]⟩,
    ⟨4, -3, 2, 35, [[.s 122, .s 122, .s 122, .s 122], [.s 136, .s 136, .s 136, .s 136], [.g 4 0, .s 72, .f ⟨4, 0, 0, 1, 1, 0, 0, 0, 0⟩, .s 72], [.f ⟨13, 2, 0, 0, 1, 0, 0, 0, 0⟩, .s 2, .f ⟨13, 2, 0, 1, 2, 0, 0, 0, 0⟩, .s 2]], [.f ⟨4, 0, 0, 0, 0, 0, 0, 0, 2⟩, .s 72 2, .f ⟨4, 0, 0, 1, 1, 0, 0, 0, 2⟩, .s 72 2]⟩,
    ⟨4, -3, 3, 44, [[.s 123, .s 123, .s 123, .s 123], [.s 133, .s 133, .s 133, .s 133], [.s 137, .s 137, .s 137, .s 137], [.f ⟨13, 3, 0, 0, 1, 0, 0, 0, 0⟩, .s 3, .f ⟨13, 3, 0, 1, 2, 0, 0, 0, 0⟩, .s 3]], [.s 137 1, .s 137 1, .s 137 1, .s 137 1]⟩,
    ⟨4, -3, 4, 36, [[.s 124, .s 124, .s 124, .s 124], [.s 134, .s 134, .s 134, .s 134], [.s 138, .s 138, .s 138, .s 138], [.f ⟨13, 4, 0, 0, 1, 0, 0, 0, 0⟩, .s 4, .f ⟨13, 4, 0, 1, 2, 0, 0, 0, 0⟩, .s 4]], [.s 134 1, .s 134 1, .s 134 1, .s 134 1]⟩,
    ⟨4, -3, 5, 43, [[.s 125, .s 125, .s 125, .s 125], [.s 135, .s 135, .s 135, .s 135], [.s 139, .s 139, .s 139, .s 139], [.f ⟨13, 5, 0, 0, 1, 0, 0, 0, 0⟩, .s 5, .f ⟨13, 5, 0, 1, 2, 0, 0, 0, 0⟩, .s 5]], [.s 139 1, .s 139 1, .s 139 1, .s 139 1]⟩,
    ⟨4, -3, 6, 37, [[.s 126, .s 126, .s 126, .s 126], [.s 129, .s 129, .s 129, .s 129], [.s 136, .s 136, .s 136, .s 136], [.s 141, .s 141, .s 141, .s 141], [.f ⟨13, 6, 0, 0, 1, 0, 0, 0, 0⟩, .s 6, .f ⟨13, 6, 0, 1, 2, 0, 0, 0, 0⟩, .s 6]], [.s 136 2, .s 136 2, .s 136 2, .s 136 2]⟩,
    ⟨4, -3, 7, 42, [[.s 127, .s 127, .s 127, .s 127], [.s 137, .s 137, .s 137, .s 137], [.s 140, .s 140, .s 140, .s 140], [.f ⟨13, 7, 0, 0, 1, 0, 0, 0, 0⟩, .s 7, .f ⟨13, 7, 0, 1, 2, 0, 0, 0, 0⟩, .s 7], [.f ⟨13, 8, 0, 0, 1, 0, 0, 0, 0⟩, .s 8, .f ⟨13, 8, 0, 1, 2, 0, 0, 0, 0⟩, .s 8]], [.s 140 2, .s 140 2, .s 140 2, .s 140 2]⟩,
    ⟨4, -3, 8, 41, [[.s 127, .s 127, .s 127, .s 127], [.s 128, .s 128, .s 128, .s 128], [.s 139, .s 139, .s 139, .s 139], [.s 142, .s 142, .s 142, .s 142], [.f ⟨13, 8, 0, 0, 1, 0, 0, 0, 0⟩, .s 8, .f ⟨13, 8, 0, 1, 2, 0, 0, 0, 0⟩, .s 8]], [.s 142 2, .s 142 2, .s 142 2, .s 142 2]⟩,
    ⟨4, -3, 9, 38, [[.s 129, .s 129, .s 129, .s 129], [.s 138, .s 138, .s 138, .s 138], [.s 143, .s 143, .s 143, .s 143], [.f ⟨13, 6, 0, 0, 1, 0, 0, 0, 0⟩, .s 6, .f ⟨13, 6, 0, 1, 2, 0, 0, 0, 0⟩, .s 6], [.f ⟨13, 9, 0, 0, 1, 0, 0, 0, 0⟩, .s 9, .f ⟨13, 9, 0, 1, 2, 0, 0, 0, 0⟩, .s 9]], [.s 138 3, .s 138 3, .s 138 3, .s 138 3]⟩,
    ⟨4, -3, 10, 40, [[.s 130, .s 130, .s 130, .s 130], [.s 131, .s 131, .s 131, .s 131], [.s 140, .s 140, .s 140, .s 140], [.s 143, .s 143, .s 143, .s 143], [.f ⟨13, 10, 0, 0, 1, 0, 0, 0, 0⟩, .s 10, .f ⟨13, 10, 0, 1, 2, 0, 0, 0, 0⟩, .s 10]], [.s 131 3, .s 131 3, .s 131 3, .s 131 3]⟩,
    ⟨4, -3, 11, 39, [[.s 131, .s 131, .s 131, .s 131], [.s 141, .s 141, .s 141, .s 141], [.s 142, .s 142, .s 142, .s 142], [.f ⟨13, 10, 0, 0, 1, 0, 0, 0, 0⟩, .s 10, .f ⟨13, 10, 0, 1, 2, 0, 0, 0, 0⟩, .s 10], [.f ⟨13, 11, 0, 0, 1, 0, 0, 0, 0⟩, .s 11, .f ⟨13, 11, 0, 1, 2, 0, 0, 0, 0⟩, .s 11]], [.s 141 2, .s 141 2, .s 141 2, .s 141 2]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(0, -2, 1), (2, 4, 1), (0, 2, -2), (-2, -4, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨3, -1, 0, 22, [[.g 3 0], [.g 3 1], [.g 13 14], [.g 17 0]], [.f ⟨3, 1, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨3, -1, 1, 21, [[.g 3 1], [.s 3], [.g 17 0], [.g 17 1]], [.s 3 1]⟩,
    ⟨3, -1, 2, 12, [[.g 3 2], [.s 4], [.g 6 0], [.g 17 2]], [.f ⟨3, 2, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨3, -1, 3, 20, [[.g 3 3], [.s 1], [.s 5], [.g 17 3]], [.s 5 1]⟩,
    ⟨3, -1, 4, 13, [[.g 3 4], [.s 2], [.s 6], [.g 17 4]], [.f ⟨3, 4, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨3, -1, 5, 19, [[.g 3 5], [.s 3], [.s 7], [.g 17 5]], [.s 7 1]⟩,
    ⟨3, -1, 6, 14, [[.g 3 6], [.g 3 9], [.s 4], [.s 9], [.g 17 6]], [.f ⟨3, 6, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨3, -1, 7, 18, [[.g 3 7], [.s 5], [.s 8], [.g 17 7], [.g 17 8]], [.s 8 2]⟩,
    ⟨3, -1, 8, 17, [[.g 3 7], [.g 3 8], [.s 7], [.s 10], [.g 17 8]], [.s 10 2]⟩,
    ⟨3, -1, 9, 15, [[.g 3 9], [.s 6], [.s 11], [.g 17 6], [.g 17 9]], [.f ⟨3, 9, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨3, -1, 10, 16, [[.g 3 10], [.g 3 11], [.s 8], [.s 11], [.g 17 10]], [.f ⟨3, 11, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨3, -1, 11, 16, [[.g 3 11], [.s 9], [.s 10], [.g 17 10], [.g 17 11]], [.f ⟨3, 11, 0, 0, 0, 0, 0, 0, 4⟩]⟩]⟩,
  ⟨1, 4, -2, 0, 0, [(0, -2, 3), (2, 4, 1), (-2, -4, -2)], 0, -2, 3, 4, 0, 0, 0, 0, 24, 0, 0, 0,
   [⟨5, -2, 0, 34, [[.g 4 0, .f ⟨4, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.g 4 1, .f ⟨4, 1, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨13, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 2, 1, 0, 2, 0, 0, 0, 0⟩], [.g 18 0, .f ⟨18, 0, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨4, 1, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨4, 1, 1, 0, 1, 0, 0, 0, 2⟩]⟩,
    ⟨5, -2, 1, 33, [[.g 4 1, .f ⟨4, 1, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3, .s 3], [.g 18 0, .f ⟨18, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.g 18 1, .f ⟨18, 1, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 3 1, .s 3 1]⟩,
    ⟨5, -2, 2, 24, [[.g 4 2, .f ⟨4, 2, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4, .s 4], [.g 17 12, .f ⟨18, 36, 1, 0, 0, 0, 0, 0, 0⟩], [.g 18 2, .f ⟨18, 2, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨4, 2, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨4, 2, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨5, -2, 3, 32, [[.g 4 3, .f ⟨4, 3, 1, 0, 1, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 5, .s 5], [.g 18 3, .f ⟨18, 3, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 5 1, .s 5 1]⟩,
    ⟨5, -2, 4, 25, [[.g 4 4, .f ⟨4, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2, .s 2], [.s 6, .s 6], [.g 18 4, .f ⟨18, 4, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨4, 4, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨4, 4, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨5, -2, 5, 31, [[.g 4 5, .f ⟨4, 5, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3, .s 3], [.s 7, .s 7], [.g 18 5, .f ⟨18, 5, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 7 1, .s 7 1]⟩,
    ⟨5, -2, 6, 26, [[.g 4 6, .f ⟨4, 6, 1, 0, 1, 0, 0, 0, 0⟩], [.g 4 9, .f ⟨4, 9, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4, .s 4], [.s 9, .s 9], [.g 18 6, .f ⟨18, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨4, 6, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨4, 6, 1, 0, 1, 0, 0, 0, 4⟩]⟩,
    ⟨5, -2, 7, 30, [[.g 4 7, .f ⟨4, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.s 5, .s 5], [.s 8, .s 8], [.g 18 7, .f ⟨18, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.g 18 8, .f ⟨18, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 8 2, .s 8 2]⟩,
    ⟨5, -2, 8, 29, [[.g 4 7, .f ⟨4, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.g 4 8, .f ⟨4, 8, 1, 0, 1, 0, 0, 0, 0⟩], [.s 7, .s 7], [.s 10, .s 10], [.g 18 8, .f ⟨18, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 10 2, .s 10 2]⟩,
    ⟨5, -2, 9, 27, [[.g 4 9, .f ⟨4, 9, 1, 0, 1, 0, 0, 0, 0⟩], [.s 6, .s 6], [.s 11, .s 11], [.g 18 6, .f ⟨18, 6, 1, 0, 1, 0, 0, 0, 0⟩], [.g 18 9, .f ⟨18, 9, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨4, 9, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨4, 9, 1, 0, 1, 0, 0, 0, 4⟩]⟩,
    ⟨5, -2, 10, 28, [[.g 4 10, .f ⟨4, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.g 4 11, .f ⟨4, 11, 1, 0, 1, 0, 0, 0, 0⟩], [.s 8, .s 8], [.s 11, .s 11], [.g 18 10, .f ⟨18, 10, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨4, 11, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨4, 11, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨5, -2, 11, 28, [[.g 4 11, .f ⟨4, 11, 1, 0, 1, 0, 0, 0, 0⟩], [.s 9, .s 9], [.s 10, .s 10], [.g 18 10, .f ⟨18, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.g 18 11, .f ⟨18, 11, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨4, 11, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨4, 11, 1, 0, 1, 0, 0, 0, 4⟩]⟩,
    ⟨7, -3, 0, 46, [[.g 4 12, .f ⟨4, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.g 4 13, .f ⟨4, 13, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨13, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨13, 14, 1, 0, 2, 0, 0, 0, 0⟩], [.g 18 24, .f ⟨18, 24, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨4, 13, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨4, 13, 1, 0, 1, 0, 0, 0, 2⟩]⟩,
    ⟨7, -3, 1, 45, [[.g 4 13, .f ⟨4, 13, 1, 0, 1, 0, 0, 0, 0⟩], [.s 15, .s 15], [.g 18 24, .f ⟨18, 24, 1, 0, 1, 0, 0, 0, 0⟩], [.g 18 25, .f ⟨18, 25, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 15 1, .s 15 1]⟩,
    ⟨7, -3, 2, 36, [[.g 4 14, .f ⟨4, 14, 1, 0, 1, 0, 0, 0, 0⟩], [.s 16, .s 16], [.g 18 12, .f ⟨18, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.g 18 26, .f ⟨18, 26, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨4, 14, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨4, 14, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨7, -3, 3, 44, [[.g 4 15, .f ⟨4, 15, 1, 0, 1, 0, 0, 0, 0⟩], [.s 13, .s 13], [.s 17, .s 17], [.g 18 27, .f ⟨18, 27, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 17 1, .s 17 1]⟩,
    ⟨7, -3, 4, 37, [[.g 4 16, .f ⟨4, 16, 1, 0, 1, 0, 0, 0, 0⟩], [.s 14, .s 14], [.s 18, .s 18], [.g 18 28, .f ⟨18, 28, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨4, 16, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨4, 16, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨7, -3, 5, 43, [[.g 4 17, .f ⟨4, 17, 1, 0, 1, 0, 0, 0, 0⟩], [.s 15, .s 15], [.s 19, .s 19], [.g 18 29, .f ⟨18, 29, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 19 1, .s 19 1]⟩,
    ⟨7, -3, 6, 38, [[.g 4 18, .f ⟨4, 18, 1, 0, 1, 0, 0, 0, 0⟩], [.g 4 21, .f ⟨4, 21, 1, 0, 1, 0, 0, 0, 0⟩], [.s 16, .s 16], [.s 21, .s 21], [.g 18 30, .f ⟨18, 30, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨4, 18, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨4, 18, 1, 0, 1, 0, 0, 0, 4⟩]⟩,
    ⟨7, -3, 7, 42, [[.g 4 19, .f ⟨4, 19, 1, 0, 1, 0, 0, 0, 0⟩], [.s 17, .s 17], [.s 20, .s 20], [.g 18 31, .f ⟨18, 31, 1, 0, 1, 0, 0, 0, 0⟩], [.g 18 32, .f ⟨18, 32, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 20 2, .s 20 2]⟩,
    ⟨7, -3, 8, 41, [[.g 4 19, .f ⟨4, 19, 1, 0, 1, 0, 0, 0, 0⟩], [.g 4 20, .f ⟨4, 20, 1, 0, 1, 0, 0, 0, 0⟩], [.s 19, .s 19], [.s 22, .s 22], [.g 18 32, .f ⟨18, 32, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 22 2, .s 22 2]⟩,
    ⟨7, -3, 9, 39, [[.g 4 21, .f ⟨4, 21, 1, 0, 1, 0, 0, 0, 0⟩], [.s 18, .s 18], [.s 23, .s 23], [.g 18 30, .f ⟨18, 30, 1, 0, 1, 0, 0, 0, 0⟩], [.g 18 33, .f ⟨18, 33, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨4, 21, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨4, 21, 1, 0, 1, 0, 0, 0, 4⟩]⟩,
    ⟨7, -3, 10, 40, [[.g 4 22, .f ⟨4, 22, 1, 0, 1, 0, 0, 0, 0⟩], [.g 4 23, .f ⟨4, 23, 1, 0, 1, 0, 0, 0, 0⟩], [.s 20, .s 20], [.s 23, .s 23], [.g 18 34, .f ⟨18, 34, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨4, 23, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨4, 23, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨7, -3, 11, 40, [[.g 4 23, .f ⟨4, 23, 1, 0, 1, 0, 0, 0, 0⟩], [.s 21, .s 21], [.s 22, .s 22], [.g 18 34, .f ⟨18, 34, 1, 0, 1, 0, 0, 0, 0⟩], [.g 18 35, .f ⟨18, 35, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨4, 23, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨4, 23, 1, 0, 1, 0, 0, 0, 4⟩]⟩]⟩,
  ⟨1, 2, 0, 0, 0, [(2, 4, 3), (0, -2, 1), (0, 2, -2)], 2, 4, 3, 4, 0, 0, 0, 0, 2, 0, 0, 0,
   [⟨4, -1, 0, 22, [[.g 15 0, .s 12], [.g 15 1, .s 13], [.g 4 2, .f ⟨18, 2, 0, 0, 0, 1, 0, 0, 0⟩], [.s 12, .s 12]], [.f ⟨15, 1, 0, 0, 0, 0, 0, 0, 2⟩, .s 12 3]⟩,
    ⟨4, -1, 1, 22, [[.g 15 1, .s 13], [.s 3, .s 3], [.s 12, .s 12], [.s 13, .s 13]], [.f ⟨15, 1, 0, 0, 0, 0, 0, 0, 3⟩, .s 13 3]⟩,
    ⟨4, -1, 2, 13, [[.g 15 2, .s 14], [.s 4, .s 4], [.g 6 12, .f ⟨6, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.s 14, .s 14]], [.f ⟨15, 2, 0, 0, 0, 0, 0, 0, 3⟩, .s 14 3]⟩,
    ⟨4, -1, 3, 21, [[.g 15 3, .s 15], [.s 1, .s 1], [.s 5, .s 5], [.s 15, .s 15]], [.f ⟨15, 3, 0, 0, 0, 0, 0, 0, 3⟩, .s 15 3]⟩,
    ⟨4, -1, 4, 14, [[.g 15 4, .s 16], [.s 2, .s 2], [.s 6, .s 6], [.s 16, .s 16]], [.f ⟨15, 4, 0, 0, 0, 0, 0, 0, 3⟩, .s 16 3]⟩,
    ⟨4, -1, 5, 20, [[.g 15 5, .s 17], [.s 3, .s 3], [.s 7, .s 7], [.s 17, .s 17]], [.f ⟨15, 5, 0, 0, 0, 0, 0, 0, 3⟩, .s 17 3]⟩,
    ⟨4, -1, 6, 15, [[.g 15 6, .s 18], [.g 15 9, .s 21], [.s 4, .s 4], [.s 9, .s 9], [.s 18, .s 18]], [.f ⟨15, 6, 0, 0, 0, 0, 0, 0, 4⟩, .s 18 4]⟩,
    ⟨4, -1, 7, 19, [[.g 15 7, .s 19], [.s 5, .s 5], [.s 8, .s 8], [.s 19, .s 19], [.s 20, .s 20]], [.f ⟨15, 7, 0, 0, 0, 0, 0, 0, 3⟩, .s 19 3]⟩,
    ⟨4, -1, 8, 18, [[.g 15 7, .s 19], [.g 15 8, .s 20], [.s 7, .s 7], [.s 10, .s 10], [.s 20, .s 20]], [.f ⟨15, 8, 0, 0, 0, 0, 0, 0, 4⟩, .s 20 4]⟩,
    ⟨4, -1, 9, 16, [[.g 15 9, .s 21], [.s 6, .s 6], [.s 11, .s 11], [.s 18, .s 18], [.s 21, .s 21]], [.f ⟨15, 9, 0, 0, 0, 0, 0, 0, 4⟩, .s 21 4]⟩,
    ⟨4, -1, 10, 17, [[.g 15 10, .s 22], [.g 15 11, .s 23], [.s 8, .s 8], [.s 11, .s 11], [.s 22, .s 22]], [.f ⟨15, 10, 0, 0, 0, 0, 0, 0, 4⟩, .s 22 4]⟩,
    ⟨4, -1, 11, 17, [[.g 15 11, .s 23], [.s 9, .s 9], [.s 10, .s 10], [.s 22, .s 22], [.s 23, .s 23]], [.f ⟨15, 11, 0, 0, 0, 0, 0, 0, 4⟩, .s 23 4]⟩,
    ⟨5, -1, 0, 23, [[.s 0, .s 0], [.s 1, .s 1], [.g 16 2, .f ⟨18, 14, 0, 0, 0, 1, 0, 0, 0⟩], [.s 0, .s 0]], [.s 0 3, .s 0 3]⟩,
    ⟨5, -1, 1, 23, [[.s 1, .s 1], [.s 15, .s 15], [.s 0, .s 0], [.s 1, .s 1]], [.s 1 3, .s 1 3]⟩,
    ⟨5, -1, 2, 14, [[.s 2, .s 2], [.s 16, .s 16], [.f ⟨6, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨6, 0, 1, 0, 2, 0, 0, 0, 0⟩], [.s 2, .s 2]], [.s 2 3, .s 2 3]⟩,
    ⟨5, -1, 3, 22, [[.s 3, .s 3], [.s 13, .s 13], [.s 17, .s 17], [.s 3, .s 3]], [.s 3 3, .s 3 3]⟩,
    ⟨5, -1, 4, 15, [[.s 4, .s 4], [.s 14, .s 14], [.s 18, .s 18], [.s 4, .s 4]], [.s 4 3, .s 4 3]⟩,
    ⟨5, -1, 5, 21, [[.s 5, .s 5], [.s 15, .s 15], [.s 19, .s 19], [.s 5, .s 5]], [.s 5 3, .s 5 3]⟩,
    ⟨5, -1, 6, 16, [[.s 6, .s 6], [.s 9, .s 9], [.s 16, .s 16], [.s 21, .s 21], [.s 6, .s 6]], [.s 6 4, .s 6 4]⟩,
    ⟨5, -1, 7, 20, [[.s 7, .s 7], [.s 17, .s 17], [.s 20, .s 20], [.s 7, .s 7], [.s 8, .s 8]], [.s 7 3, .s 7 3]⟩,
    ⟨5, -1, 8, 19, [[.s 7, .s 7], [.s 8, .s 8], [.s 19, .s 19], [.s 22, .s 22], [.s 8, .s 8]], [.s 8 4, .s 8 4]⟩,
    ⟨5, -1, 9, 17, [[.s 9, .s 9], [.s 18, .s 18], [.s 23, .s 23], [.s 6, .s 6], [.s 9, .s 9]], [.s 9 4, .s 9 4]⟩,
    ⟨5, -1, 10, 18, [[.s 10, .s 10], [.s 11, .s 11], [.s 20, .s 20], [.s 23, .s 23], [.s 10, .s 10]], [.s 10 4, .s 10 4]⟩,
    ⟨5, -1, 11, 18, [[.s 11, .s 11], [.s 21, .s 21], [.s 22, .s 22], [.s 10, .s 10], [.s 11, .s 11]], [.s 11 4, .s 11 4]⟩]⟩,
  ⟨2, 4, -2, 2, 0, [(0, -2, 3), (2, 4, 3)], 0, -2, 3, 4, 2, 4, 3, 4, 24, 2, 1, 12,
   [⟨6, -2, 0, 34, [[.g 16 0, .f ⟨16, 0, 1, 0, 1, 0, 0, 0, 0⟩, .s 12, .s 12], [.g 16 1, .f ⟨16, 1, 1, 0, 1, 0, 0, 0, 0⟩, .s 13, .s 13], [.g 4 14, .f ⟨4, 14, 1, 0, 1, 0, 0, 0, 0⟩, .s 26, .s 26], [.s 12, .s 12, .s 12, .s 12]], [.f ⟨16, 1, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨16, 1, 1, 0, 1, 0, 0, 0, 2⟩, .s 12 3, .s 12 3]⟩,
    ⟨6, -2, 1, 34, [[.g 16 1, .f ⟨16, 1, 1, 0, 1, 0, 0, 0, 0⟩, .s 13, .s 13], [.s 3, .s 3, .s 3, .s 3], [.s 12, .s 12, .s 12, .s 12], [.s 13, .s 13, .s 13, .s 13]], [.f ⟨16, 1, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨16, 1, 1, 0, 1, 0, 0, 0, 3⟩, .s 13 3, .s 13 3]⟩,
    ⟨6, -2, 2, 25, [[.g 16 2, .f ⟨16, 2, 1, 0, 1, 0, 0, 0, 0⟩, .s 14, .s 14], [.s 4, .s 4, .s 4, .s 4], [.f ⟨17, 0, 0, 0, 1, 0, 0, 0, 0⟩, .s 24, .f ⟨17, 0, 0, 1, 2, 0, 0, 0, 0⟩, .s 24], [.s 14, .s 14, .s 14, .s 14]], [.f ⟨16, 2, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨16, 2, 1, 0, 1, 0, 0, 0, 3⟩, .s 14 3, .s 14 3]⟩,
    ⟨6, -2, 3, 33, [[.g 16 3, .f ⟨16, 3, 1, 0, 1, 0, 0, 0, 0⟩, .s 15, .s 15], [.s 1, .s 1, .s 1, .s 1], [.s 5, .s 5, .s 5, .s 5], [.s 15, .s 15, .s 15, .s 15]], [.f ⟨16, 3, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨16, 3, 1, 0, 1, 0, 0, 0, 3⟩, .s 15 3, .s 15 3]⟩,
    ⟨6, -2, 4, 26, [[.g 16 4, .f ⟨16, 4, 1, 0, 1, 0, 0, 0, 0⟩, .s 16, .s 16], [.s 2, .s 2, .s 2, .s 2], [.s 6, .s 6, .s 6, .s 6], [.s 16, .s 16, .s 16, .s 16]], [.f ⟨16, 4, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨16, 4, 1, 0, 1, 0, 0, 0, 3⟩, .s 16 3, .s 16 3]⟩,
    ⟨6, -2, 5, 32, [[.g 16 5, .f ⟨16, 5, 1, 0, 1, 0, 0, 0, 0⟩, .s 17, .s 17], [.s 3, .s 3, .s 3, .s 3], [.s 7, .s 7, .s 7, .s 7], [.s 17, .s 17, .s 17, .s 17]], [.f ⟨16, 5, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨16, 5, 1, 0, 1, 0, 0, 0, 3⟩, .s 17 3, .s 17 3]⟩,
    ⟨6, -2, 6, 27, [[.g 16 6, .f ⟨16, 6, 1, 0, 1, 0, 0, 0, 0⟩, .s 18, .s 18], [.g 16 9, .f ⟨16, 9, 1, 0, 1, 0, 0, 0, 0⟩, .s 21, .s 21], [.s 4, .s 4, .s 4, .s 4], [.s 9, .s 9, .s 9, .s 9], [.s 18, .s 18, .s 18, .s 18]], [.f ⟨16, 6, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨16, 6, 1, 0, 1, 0, 0, 0, 4⟩, .s 18 4, .s 18 4]⟩,
    ⟨6, -2, 7, 31, [[.g 16 7, .f ⟨16, 7, 1, 0, 1, 0, 0, 0, 0⟩, .s 19, .s 19], [.s 5, .s 5, .s 5, .s 5], [.s 8, .s 8, .s 8, .s 8], [.s 19, .s 19, .s 19, .s 19], [.s 20, .s 20, .s 20, .s 20]], [.f ⟨16, 7, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨16, 7, 1, 0, 1, 0, 0, 0, 3⟩, .s 19 3, .s 19 3]⟩,
    ⟨6, -2, 8, 30, [[.g 16 7, .f ⟨16, 7, 1, 0, 1, 0, 0, 0, 0⟩, .s 19, .s 19], [.g 16 8, .f ⟨16, 8, 1, 0, 1, 0, 0, 0, 0⟩, .s 20, .s 20], [.s 7, .s 7, .s 7, .s 7], [.s 10, .s 10, .s 10, .s 10], [.s 20, .s 20, .s 20, .s 20]], [.f ⟨16, 8, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨16, 8, 1, 0, 1, 0, 0, 0, 4⟩, .s 20 4, .s 20 4]⟩,
    ⟨6, -2, 9, 28, [[.g 16 9, .f ⟨16, 9, 1, 0, 1, 0, 0, 0, 0⟩, .s 21, .s 21], [.s 6, .s 6, .s 6, .s 6], [.s 11, .s 11, .s 11, .s 11], [.s 18, .s 18, .s 18, .s 18], [.s 21, .s 21, .s 21, .s 21]], [.f ⟨16, 9, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨16, 9, 1, 0, 1, 0, 0, 0, 4⟩, .s 21 4, .s 21 4]⟩,
    ⟨6, -2, 10, 29, [[.g 16 10, .f ⟨16, 10, 1, 0, 1, 0, 0, 0, 0⟩, .s 22, .s 22], [.g 16 11, .f ⟨16, 11, 1, 0, 1, 0, 0, 0, 0⟩, .s 23, .s 23], [.s 8, .s 8, .s 8, .s 8], [.s 11, .s 11, .s 11, .s 11], [.s 22, .s 22, .s 22, .s 22]], [.f ⟨16, 10, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨16, 10, 1, 0, 1, 0, 0, 0, 4⟩, .s 22 4, .s 22 4]⟩,
    ⟨6, -2, 11, 29, [[.g 16 11, .f ⟨16, 11, 1, 0, 1, 0, 0, 0, 0⟩, .s 23, .s 23], [.s 9, .s 9, .s 9, .s 9], [.s 10, .s 10, .s 10, .s 10], [.s 22, .s 22, .s 22, .s 22], [.s 23, .s 23, .s 23, .s 23]], [.f ⟨16, 11, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨16, 11, 1, 0, 1, 0, 0, 0, 4⟩, .s 23 4, .s 23 4]⟩,
    ⟨7, -2, 0, 35, [[.s 0, .s 0, .s 0, .s 0], [.s 1, .s 1, .s 1, .s 1], [.g 16 14, .f ⟨16, 14, 1, 0, 1, 0, 0, 0, 0⟩, .s 38, .s 38], [.s 0, .s 0, .s 0, .s 0]], [.s 0 3, .s 0 3, .s 0 3, .s 0 3]⟩,
    ⟨7, -2, 1, 35, [[.s 1, .s 1, .s 1, .s 1], [.s 15, .s 15, .s 15, .s 15], [.s 0, .s 0, .s 0, .s 0], [.s 1, .s 1, .s 1, .s 1]], [.s 1 3, .s 1 3, .s 1 3, .s 1 3]⟩,
    ⟨7, -2, 2, 26, [[.s 2, .s 2, .s 2, .s 2], [.s 16, .s 16, .s 16, .s 16], [.f ⟨17, 12, 0, 0, 1, 0, 0, 0, 0⟩, .s 36, .f ⟨17, 12, 0, 1, 2, 0, 0, 0, 0⟩, .s 36], [.s 2, .s 2, .s 2, .s 2]], [.s 2 3, .s 2 3, .s 2 3, .s 2 3]⟩,
    ⟨7, -2, 3, 34, [[.s 3, .s 3, .s 3, .s 3], [.s 13, .s 13, .s 13, .s 13], [.s 17, .s 17, .s 17, .s 17], [.s 3, .s 3, .s 3, .s 3]], [.s 3 3, .s 3 3, .s 3 3, .s 3 3]⟩,
    ⟨7, -2, 4, 27, [[.s 4, .s 4, .s 4, .s 4], [.s 14, .s 14, .s 14, .s 14], [.s 18, .s 18, .s 18, .s 18], [.s 4, .s 4, .s 4, .s 4]], [.s 4 3, .s 4 3, .s 4 3, .s 4 3]⟩,
    ⟨7, -2, 5, 33, [[.s 5, .s 5, .s 5, .s 5], [.s 15, .s 15, .s 15, .s 15], [.s 19, .s 19, .s 19, .s 19], [.s 5, .s 5, .s 5, .s 5]], [.s 5 3, .s 5 3, .s 5 3, .s 5 3]⟩,
    ⟨7, -2, 6, 28, [[.s 6, .s 6, .s 6, .s 6], [.s 9, .s 9, .s 9, .s 9], [.s 16, .s 16, .s 16, .s 16], [.s 21, .s 21, .s 21, .s 21], [.s 6, .s 6, .s 6, .s 6]], [.s 6 4, .s 6 4, .s 6 4, .s 6 4]⟩,
    ⟨7, -2, 7, 32, [[.s 7, .s 7, .s 7, .s 7], [.s 17, .s 17, .s 17, .s 17], [.s 20, .s 20, .s 20, .s 20], [.s 7, .s 7, .s 7, .s 7], [.s 8, .s 8, .s 8, .s 8]], [.s 7 3, .s 7 3, .s 7 3, .s 7 3]⟩,
    ⟨7, -2, 8, 31, [[.s 7, .s 7, .s 7, .s 7], [.s 8, .s 8, .s 8, .s 8], [.s 19, .s 19, .s 19, .s 19], [.s 22, .s 22, .s 22, .s 22], [.s 8, .s 8, .s 8, .s 8]], [.s 8 4, .s 8 4, .s 8 4, .s 8 4]⟩,
    ⟨7, -2, 9, 29, [[.s 9, .s 9, .s 9, .s 9], [.s 18, .s 18, .s 18, .s 18], [.s 23, .s 23, .s 23, .s 23], [.s 6, .s 6, .s 6, .s 6], [.s 9, .s 9, .s 9, .s 9]], [.s 9 4, .s 9 4, .s 9 4, .s 9 4]⟩,
    ⟨7, -2, 10, 30, [[.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11], [.s 20, .s 20, .s 20, .s 20], [.s 23, .s 23, .s 23, .s 23], [.s 10, .s 10, .s 10, .s 10]], [.s 10 4, .s 10 4, .s 10 4, .s 10 4]⟩,
    ⟨7, -2, 11, 30, [[.s 11, .s 11, .s 11, .s 11], [.s 21, .s 21, .s 21, .s 21], [.s 22, .s 22, .s 22, .s 22], [.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11]], [.s 11 4, .s 11 4, .s 11 4, .s 11 4]⟩,
    ⟨8, -3, 0, 46, [[.g 16 12, .f ⟨16, 12, 1, 0, 1, 0, 0, 0, 0⟩, .s 36, .s 36], [.g 16 13, .f ⟨16, 13, 1, 0, 1, 0, 0, 0, 0⟩, .s 37, .s 37], [.f ⟨4, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨4, 2, 1, 0, 2, 0, 0, 0, 0⟩, .s 2, .s 2], [.s 36, .s 36, .s 36, .s 36]], [.f ⟨16, 13, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨16, 13, 1, 0, 1, 0, 0, 0, 2⟩, .s 36 3, .s 36 3]⟩,
    ⟨8, -3, 1, 46, [[.g 16 13, .f ⟨16, 13, 1, 0, 1, 0, 0, 0, 0⟩, .s 37, .s 37], [.s 27, .s 27, .s 27, .s 27], [.s 36, .s 36, .s 36, .s 36], [.s 37, .s 37, .s 37, .s 37]], [.f ⟨16, 13, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨16, 13, 1, 0, 1, 0, 0, 0, 3⟩, .s 37 3, .s 37 3]⟩,
    ⟨8, -3, 2, 37, [[.g 16 14, .f ⟨16, 14, 1, 0, 1, 0, 0, 0, 0⟩, .s 38, .s 38], [.s 28, .s 28, .s 28, .s 28], [.s 0, .s 0, .s 0, .s 0], [.s 38, .s 38, .s 38, .s 38]], [.f ⟨16, 14, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨16, 14, 1, 0, 1, 0, 0, 0, 3⟩, .s 38 3, .s 38 3]⟩,
    ⟨8, -3, 3, 45, [[.g 16 15, .f ⟨16, 15, 1, 0, 1, 0, 0, 0, 0⟩, .s 39, .s 39], [.s 25, .s 25, .s 25, .s 25], [.s 29, .s 29, .s 29, .s 29], [.s 39, .s 39, .s 39, .s 39]], [.f ⟨16, 15, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨16, 15, 1, 0, 1, 0, 0, 0, 3⟩, .s 39 3, .s 39 3]⟩,
    ⟨8, -3, 4, 38, [[.g 16 16, .f ⟨16, 16, 1, 0, 1, 0, 0, 0, 0⟩, .s 40, .s 40], [.s 26, .s 26, .s 26, .s 26], [.s 30, .s 30, .s 30, .s 30], [.s 40, .s 40, .s 40, .s 40]], [.f ⟨16, 16, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨16, 16, 1, 0, 1, 0, 0, 0, 3⟩, .s 40 3, .s 40 3]⟩,
    ⟨8, -3, 5, 44, [[.g 16 17, .f ⟨16, 17, 1, 0, 1, 0, 0, 0, 0⟩, .s 41, .s 41], [.s 27, .s 27, .s 27, .s 27], [.s 31, .s 31, .s 31, .s 31], [.s 41, .s 41, .s 41, .s 41]], [.f ⟨16, 17, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨16, 17, 1, 0, 1, 0, 0, 0, 3⟩, .s 41 3, .s 41 3]⟩,
    ⟨8, -3, 6, 39, [[.g 16 18, .f ⟨16, 18, 1, 0, 1, 0, 0, 0, 0⟩, .s 42, .s 42], [.g 16 21, .f ⟨16, 21, 1, 0, 1, 0, 0, 0, 0⟩, .s 45, .s 45], [.s 28, .s 28, .s 28, .s 28], [.s 33, .s 33, .s 33, .s 33], [.s 42, .s 42, .s 42, .s 42]], [.f ⟨16, 18, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨16, 18, 1, 0, 1, 0, 0, 0, 4⟩, .s 42 4, .s 42 4]⟩,
    ⟨8, -3, 7, 43, [[.g 16 19, .f ⟨16, 19, 1, 0, 1, 0, 0, 0, 0⟩, .s 43, .s 43], [.s 29, .s 29, .s 29, .s 29], [.s 32, .s 32, .s 32, .s 32], [.s 43, .s 43, .s 43, .s 43], [.s 44, .s 44, .s 44, .s 44]], [.f ⟨16, 19, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨16, 19, 1, 0, 1, 0, 0, 0, 3⟩, .s 43 3, .s 43 3]⟩,
    ⟨8, -3, 8, 42, [[.g 16 19, .f ⟨16, 19, 1, 0, 1, 0, 0, 0, 0⟩, .s 43, .s 43], [.g 16 20, .f ⟨16, 20, 1, 0, 1, 0, 0, 0, 0⟩, .s 44, .s 44], [.s 31, .s 31, .s 31, .s 31], [.s 34, .s 34, .s 34, .s 34], [.s 44, .s 44, .s 44, .s 44]], [.f ⟨16, 20, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨16, 20, 1, 0, 1, 0, 0, 0, 4⟩, .s 44 4, .s 44 4]⟩,
    ⟨8, -3, 9, 40, [[.g 16 21, .f ⟨16, 21, 1, 0, 1, 0, 0, 0, 0⟩, .s 45, .s 45], [.s 30, .s 30, .s 30, .s 30], [.s 35, .s 35, .s 35, .s 35], [.s 42, .s 42, .s 42, .s 42], [.s 45, .s 45, .s 45, .s 45]], [.f ⟨16, 21, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨16, 21, 1, 0, 1, 0, 0, 0, 4⟩, .s 45 4, .s 45 4]⟩,
    ⟨8, -3, 10, 41, [[.g 16 22, .f ⟨16, 22, 1, 0, 1, 0, 0, 0, 0⟩, .s 46, .s 46], [.g 16 23, .f ⟨16, 23, 1, 0, 1, 0, 0, 0, 0⟩, .s 47, .s 47], [.s 32, .s 32, .s 32, .s 32], [.s 35, .s 35, .s 35, .s 35], [.s 46, .s 46, .s 46, .s 46]], [.f ⟨16, 22, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨16, 22, 1, 0, 1, 0, 0, 0, 4⟩, .s 46 4, .s 46 4]⟩,
    ⟨8, -3, 11, 41, [[.g 16 23, .f ⟨16, 23, 1, 0, 1, 0, 0, 0, 0⟩, .s 47, .s 47], [.s 33, .s 33, .s 33, .s 33], [.s 34, .s 34, .s 34, .s 34], [.s 46, .s 46, .s 46, .s 46], [.s 47, .s 47, .s 47, .s 47]], [.f ⟨16, 23, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨16, 23, 1, 0, 1, 0, 0, 0, 4⟩, .s 47 4, .s 47 4]⟩,
    ⟨9, -3, 0, 47, [[.s 24, .s 24, .s 24, .s 24], [.s 25, .s 25, .s 25, .s 25], [.f ⟨16, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨16, 2, 1, 0, 2, 0, 0, 0, 0⟩, .s 14, .s 14], [.s 24, .s 24, .s 24, .s 24]], [.s 24 3, .s 24 3, .s 24 3, .s 24 3]⟩,
    ⟨9, -3, 1, 47, [[.s 25, .s 25, .s 25, .s 25], [.s 39, .s 39, .s 39, .s 39], [.s 24, .s 24, .s 24, .s 24], [.s 25, .s 25, .s 25, .s 25]], [.s 25 3, .s 25 3, .s 25 3, .s 25 3]⟩,
    ⟨9, -3, 2, 38, [[.s 26, .s 26, .s 26, .s 26], [.s 40, .s 40, .s 40, .s 40], [.s 12, .s 12, .s 12, .s 12], [.s 26, .s 26, .s 26, .s 26]], [.s 26 3, .s 26 3, .s 26 3, .s 26 3]⟩,
    ⟨9, -3, 3, 46, [[.s 27, .s 27, .s 27, .s 27], [.s 37, .s 37, .s 37, .s 37], [.s 41, .s 41, .s 41, .s 41], [.s 27, .s 27, .s 27, .s 27]], [.s 27 3, .s 27 3, .s 27 3, .s 27 3]⟩,
    ⟨9, -3, 4, 39, [[.s 28, .s 28, .s 28, .s 28], [.s 38, .s 38, .s 38, .s 38], [.s 42, .s 42, .s 42, .s 42], [.s 28, .s 28, .s 28, .s 28]], [.s 28 3, .s 28 3, .s 28 3, .s 28 3]⟩,
    ⟨9, -3, 5, 45, [[.s 29, .s 29, .s 29, .s 29], [.s 39, .s 39, .s 39, .s 39], [.s 43, .s 43, .s 43, .s 43], [.s 29, .s 29, .s 29, .s 29]], [.s 29 3, .s 29 3, .s 29 3, .s 29 3]⟩,
    ⟨9, -3, 6, 40, [[.s 30, .s 30, .s 30, .s 30], [.s 33, .s 33, .s 33, .s 33], [.s 40, .s 40, .s 40, .s 40], [.s 45, .s 45, .s 45, .s 45], [.s 30, .s 30, .s 30, .s 30]], [.s 30 4, .s 30 4, .s 30 4, .s 30 4]⟩,
    ⟨9, -3, 7, 44, [[.s 31, .s 31, .s 31, .s 31], [.s 41, .s 41, .s 41, .s 41], [.s 44, .s 44, .s 44, .s 44], [.s 31, .s 31, .s 31, .s 31], [.s 32, .s 32, .s 32, .s 32]], [.s 31 3, .s 31 3, .s 31 3, .s 31 3]⟩,
    ⟨9, -3, 8, 43, [[.s 31, .s 31, .s 31, .s 31], [.s 32, .s 32, .s 32, .s 32], [.s 43, .s 43, .s 43, .s 43], [.s 46, .s 46, .s 46, .s 46], [.s 32, .s 32, .s 32, .s 32]], [.s 32 4, .s 32 4, .s 32 4, .s 32 4]⟩,
    ⟨9, -3, 9, 41, [[.s 33, .s 33, .s 33, .s 33], [.s 42, .s 42, .s 42, .s 42], [.s 47, .s 47, .s 47, .s 47], [.s 30, .s 30, .s 30, .s 30], [.s 33, .s 33, .s 33, .s 33]], [.s 33 4, .s 33 4, .s 33 4, .s 33 4]⟩,
    ⟨9, -3, 10, 42, [[.s 34, .s 34, .s 34, .s 34], [.s 35, .s 35, .s 35, .s 35], [.s 44, .s 44, .s 44, .s 44], [.s 47, .s 47, .s 47, .s 47], [.s 34, .s 34, .s 34, .s 34]], [.s 34 4, .s 34 4, .s 34 4, .s 34 4]⟩,
    ⟨9, -3, 11, 42, [[.s 35, .s 35, .s 35, .s 35], [.s 45, .s 45, .s 45, .s 45], [.s 46, .s 46, .s 46, .s 46], [.s 34, .s 34, .s 34, .s 34], [.s 35, .s 35, .s 35, .s 35]], [.s 35 4, .s 35 4, .s 35 4, .s 35 4]⟩]⟩,
  ⟨2, 2, 0, 1, 1, [(1, -1, 1), (0, 2, 1)], 1, -1, 1, 2, 0, 2, 1, 2, 2, 12, 6, 1,
   [⟨2, 1, 0, 4, [[.g 7 0, .s 12, .f ⟨7, 0, 0, 1, 1, 0, 0, 0, 0⟩, .s 12], [.g 7 1, .s 13, .f ⟨7, 1, 0, 1, 1, 0, 0, 0, 0⟩, .s 13], [.g 5 14, .f ⟨6, 14, 1, 0, 0, 0, 0, 0, 0⟩, .s 14, .s 14], [.s 12, .s 12, .s 12, .s 12]], [.f ⟨7, 0, 0, 0, 0, 0, 0, 0, 3⟩, .s 12 3, .f ⟨7, 0, 0, 1, 1, 0, 0, 0, 3⟩, .s 12 3]⟩,
    ⟨2, 1, 1, 6, [[.g 7 1, .s 13, .f ⟨7, 1, 0, 1, 1, 0, 0, 0, 0⟩, .s 13], [.s 3, .s 3, .s 3, .s 3], [.s 12, .s 12, .s 12, .s 12], [.s 13, .s 13, .s 13, .s 13]], [.f ⟨7, 1, 0, 0, 0, 0, 0, 0, 3⟩, .s 13 3, .f ⟨7, 1, 0, 1, 1, 0, 0, 0, 3⟩, .s 13 3]⟩,
    ⟨2, 1, 2, 14, [[.g 7 2, .s 14, .f ⟨7, 2, 0, 1, 1, 0, 0, 0, 0⟩, .s 14], [.s 4, .s 4, .s 4, .s 4], [.f ⟨7, 0, 0, 0, 1, 0, 0, 0, 0⟩, .s 12, .f ⟨7, 0, 0, 1, 2, 0, 0, 0, 0⟩, .s 12], [.s 14, .s 14, .s 14, .s 14]], [.f ⟨7, 2, 0, 0, 0, 0, 0, 0, 3⟩, .s 14 3, .f ⟨7, 2, 0, 1, 1, 0, 0, 0, 3⟩, .s 14 3]⟩,
    ⟨2, 1, 3, 7, [[.g 7 3, .s 15, .f ⟨7, 3, 0, 1, 1, 0, 0, 0, 0⟩, .s 15], [.s 1, .s 1, .s 1, .s 1], [.s 5, .s 5, .s 5, .s 5], [.s 15, .s 15, .s 15, .s 15]], [.f ⟨7, 3, 0, 0, 0, 0, 0, 0, 3⟩, .s 15 3, .f ⟨7, 3, 0, 1, 1, 0, 0, 0, 3⟩, .s 15 3]⟩,
    ⟨2, 1, 4, 13, [[.g 7 4, .s 16, .f ⟨7, 4, 0, 1, 1, 0, 0, 0, 0⟩, .s 16], [.s 2, .s 2, .s 2, .s 2], [.s 6, .s 6, .s 6, .s 6], [.s 16, .s 16, .s 16, .s 16]], [.f ⟨7, 4, 0, 0, 0, 0, 0, 0, 3⟩, .s 16 3, .f ⟨7, 4, 0, 1, 1, 0, 0, 0, 3⟩, .s 16 3]⟩,
    ⟨2, 1, 5, 8, [[.g 7 5, .s 17, .f ⟨7, 5, 0, 1, 1, 0, 0, 0, 0⟩, .s 17], [.s 3, .s 3, .s 3, .s 3], [.s 7, .s 7, .s 7, .s 7], [.s 17, .s 17, .s 17, .s 17]], [.f ⟨7, 5, 0, 0, 0, 0, 0, 0, 3⟩, .s 17 3, .f ⟨7, 5, 0, 1, 1, 0, 0, 0, 3⟩, .s 17 3]⟩,
    ⟨2, 1, 6, 12, [[.g 7 6, .s 18, .f ⟨7, 6, 0, 1, 1, 0, 0, 0, 0⟩, .s 18], [.g 7 9, .s 21, .f ⟨7, 9, 0, 1, 1, 0, 0, 0, 0⟩, .s 21], [.s 4, .s 4, .s 4, .s 4], [.s 9, .s 9, .s 9, .s 9], [.s 18, .s 18, .s 18, .s 18]], [.f ⟨7, 6, 0, 0, 0, 0, 0, 0, 4⟩, .s 18 4, .f ⟨7, 6, 0, 1, 1, 0, 0, 0, 4⟩, .s 18 4]⟩,
    ⟨2, 1, 7, 9, [[.g 7 7, .s 19, .f ⟨7, 7, 0, 1, 1, 0, 0, 0, 0⟩, .s 19], [.s 5, .s 5, .s 5, .s 5], [.s 8, .s 8, .s 8, .s 8], [.s 19, .s 19, .s 19, .s 19], [.s 20, .s 20, .s 20, .s 20]], [.f ⟨7, 7, 0, 0, 0, 0, 0, 0, 3⟩, .s 19 3, .f ⟨7, 7, 0, 1, 1, 0, 0, 0, 3⟩, .s 19 3]⟩,
    ⟨2, 1, 8, 9, [[.g 7 7, .s 19, .f ⟨7, 7, 0, 1, 1, 0, 0, 0, 0⟩, .s 19], [.g 7 8, .s 20, .f ⟨7, 8, 0, 1, 1, 0, 0, 0, 0⟩, .s 20], [.s 7, .s 7, .s 7, .s 7], [.s 10, .s 10, .s 10, .s 10], [.s 20, .s 20, .s 20, .s 20]], [.f ⟨7, 7, 0, 0, 0, 0, 0, 0, 4⟩, .s 19 4, .f ⟨7, 7, 0, 1, 1, 0, 0, 0, 4⟩, .s 19 4]⟩,
    ⟨2, 1, 9, 12, [[.g 7 9, .s 21, .f ⟨7, 9, 0, 1, 1, 0, 0, 0, 0⟩, .s 21], [.s 6, .s 6, .s 6, .s 6], [.s 11, .s 11, .s 11, .s 11], [.s 18, .s 18, .s 18, .s 18], [.s 21, .s 21, .s 21, .s 21]], [.f ⟨7, 9, 0, 0, 0, 0, 0, 0, 4⟩, .s 21 4, .f ⟨7, 9, 0, 1, 1, 0, 0, 0, 4⟩, .s 21 4]⟩,
    ⟨2, 1, 10, 10, [[.g 7 10, .s 22, .f ⟨7, 10, 0, 1, 1, 0, 0, 0, 0⟩, .s 22], [.g 7 11, .s 23, .f ⟨7, 11, 0, 1, 1, 0, 0, 0, 0⟩, .s 23], [.s 8, .s 8, .s 8, .s 8], [.s 11, .s 11, .s 11, .s 11], [.s 22, .s 22, .s 22, .s 22]], [.f ⟨7, 10, 0, 0, 0, 0, 0, 0, 4⟩, .s 22 4, .f ⟨7, 10, 0, 1, 1, 0, 0, 0, 4⟩, .s 22 4]⟩,
    ⟨2, 1, 11, 11, [[.g 7 11, .s 23, .f ⟨7, 11, 0, 1, 1, 0, 0, 0, 0⟩, .s 23], [.s 9, .s 9, .s 9, .s 9], [.s 10, .s 10, .s 10, .s 10], [.s 22, .s 22, .s 22, .s 22], [.s 23, .s 23, .s 23, .s 23]], [.f ⟨7, 11, 0, 0, 0, 0, 0, 0, 4⟩, .s 23 4, .f ⟨7, 11, 0, 1, 1, 0, 0, 0, 4⟩, .s 23 4]⟩,
    ⟨3, 1, 0, 5, [[.s 0, .s 0, .s 0, .s 0], [.s 1, .s 1, .s 1, .s 1], [.g 6 2, .f ⟨6, 2, 1, 0, 1, 0, 0, 0, 0⟩, .s 2, .s 2], [.s 0, .s 0, .s 0, .s 0]], [.s 0 3, .s 0 3, .s 0 3, .s 0 3]⟩,
    ⟨3, 1, 1, 7, [[.s 1, .s 1, .s 1, .s 1], [.s 15, .s 15, .s 15, .s 15], [.s 0, .s 0, .s 0, .s 0], [.s 1, .s 1, .s 1, .s 1]], [.s 1 3, .s 1 3, .s 1 3, .s 1 3]⟩,
    ⟨3, 1, 2, 15, [[.s 2, .s 2, .s 2, .s 2], [.s 16, .s 16, .s 16, .s 16], [.s 0, .s 0, .s 0, .s 0], [.s 2, .s 2, .s 2, .s 2]], [.s 2 3, .s 2 3, .s 2 3, .s 2 3]⟩,
    ⟨3, 1, 3, 8, [[.s 3, .s 3, .s 3, .s 3], [.s 13, .s 13, .s 13, .s 13], [.s 17, .s 17, .s 17, .s 17], [.s 3, .s 3, .s 3, .s 3]], [.s 3 3, .s 3 3, .s 3 3, .s 3 3]⟩,
    ⟨3, 1, 4, 14, [[.s 4, .s 4, .s 4, .s 4], [.s 14, .s 14, .s 14, .s 14], [.s 18, .s 18, .s 18, .s 18], [.s 4, .s 4, .s 4, .s 4]], [.s 4 3, .s 4 3, .s 4 3, .s 4 3]⟩,
    ⟨3, 1, 5, 9, [[.s 5, .s 5, .s 5, .s 5], [.s 15, .s 15, .s 15, .s 15], [.s 19, .s 19, .s 19, .s 19], [.s 5, .s 5, .s 5, .s 5]], [.s 5 3, .s 5 3, .s 5 3, .s 5 3]⟩,
    ⟨3, 1, 6, 13, [[.s 6, .s 6, .s 6, .s 6], [.s 9, .s 9, .s 9, .s 9], [.s 16, .s 16, .s 16, .s 16], [.s 21, .s 21, .s 21, .s 21], [.s 6, .s 6, .s 6, .s 6]], [.s 6 4, .s 6 4, .s 6 4, .s 6 4]⟩,
    ⟨3, 1, 7, 10, [[.s 7, .s 7, .s 7, .s 7], [.s 17, .s 17, .s 17, .s 17], [.s 20, .s 20, .s 20, .s 20], [.s 7, .s 7, .s 7, .s 7], [.s 8, .s 8, .s 8, .s 8]], [.s 7 3, .s 7 3, .s 7 3, .s 7 3]⟩,
    ⟨3, 1, 8, 10, [[.s 7, .s 7, .s 7, .s 7], [.s 8, .s 8, .s 8, .s 8], [.s 19, .s 19, .s 19, .s 19], [.s 22, .s 22, .s 22, .s 22], [.s 8, .s 8, .s 8, .s 8]], [.s 7 4, .s 7 4, .s 7 4, .s 7 4]⟩,
    ⟨3, 1, 9, 13, [[.s 9, .s 9, .s 9, .s 9], [.s 18, .s 18, .s 18, .s 18], [.s 23, .s 23, .s 23, .s 23], [.s 6, .s 6, .s 6, .s 6], [.s 9, .s 9, .s 9, .s 9]], [.s 9 4, .s 9 4, .s 9 4, .s 9 4]⟩,
    ⟨3, 1, 10, 11, [[.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11], [.s 20, .s 20, .s 20, .s 20], [.s 23, .s 23, .s 23, .s 23], [.s 10, .s 10, .s 10, .s 10]], [.s 10 4, .s 10 4, .s 10 4, .s 10 4]⟩,
    ⟨3, 1, 11, 12, [[.s 11, .s 11, .s 11, .s 11], [.s 21, .s 21, .s 21, .s 21], [.s 22, .s 22, .s 22, .s 22], [.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11]], [.s 11 4, .s 11 4, .s 11 4, .s 11 4]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(1, 2, 1), (-1, 1, 1), (-1, -2, -1), (1, -1, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-1, 1, 0, 3, [[.g 8 0], [.g 8 1], [.g 10 2], [.g 21 0]], [.f ⟨10, 2, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-1, 1, 1, 3, [[.g 8 1], [.s 3], [.g 21 0], [.g 21 1]], [.f ⟨21, 0, 0, 0, 0, 0, 0, 0, 1⟩]⟩,
    ⟨-1, 1, 2, 13, [[.g 8 2], [.s 4], [.g 23 24], [.g 21 2]], [.s 4 1]⟩,
    ⟨-1, 1, 3, 4, [[.g 8 3], [.s 1], [.s 5], [.g 21 3]], [.s 1 1]⟩,
    ⟨-1, 1, 4, 12, [[.g 8 4], [.s 2], [.s 6], [.g 21 4]], [.s 6 2]⟩,
    ⟨-1, 1, 5, 5, [[.g 8 5], [.s 3], [.s 7], [.g 21 5]], [.s 3 2]⟩,
    ⟨-1, 1, 6, 11, [[.g 8 6], [.g 8 9], [.s 4], [.s 9], [.g 21 6]], [.f ⟨8, 9, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨-1, 1, 7, 6, [[.g 8 7], [.s 5], [.s 8], [.g 21 7], [.g 21 8]], [.s 5 2]⟩,
    ⟨-1, 1, 8, 7, [[.g 8 7], [.g 8 8], [.s 7], [.s 10], [.g 21 8]], [.s 7 2]⟩,
    ⟨-1, 1, 9, 10, [[.g 8 9], [.s 6], [.s 11], [.g 21 6], [.g 21 9]], [.s 11 1]⟩,
    ⟨-1, 1, 10, 8, [[.g 8 10], [.g 8 11], [.s 8], [.s 11], [.g 21 10]], [.s 8 3]⟩,
    ⟨-1, 1, 11, 9, [[.g 8 11], [.s 9], [.s 10], [.g 21 10], [.g 21 11]], [.s 10 3]⟩]⟩,
  ⟨1, 1, 1, 0, 0, [(1, 2, 2), (-1, 1, 1), (1, -1, -2)], 1, 2, 2, 3, 0, 0, 0, 0, 12, 0, 0, 0,
   [⟨0, 1, 0, 2, [[.g 20 0, .s 12], [.g 20 1, .s 13], [.g 0 2, .f ⟨7, 2, 1, 0, 0, 0, 0, 0, 0⟩], [.g 7 0, .f ⟨7, 0, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨0, 2, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨7, 2, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨0, 1, 1, 4, [[.g 20 1, .s 13], [.s 3, .s 3], [.g 7 0, .f ⟨7, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.g 7 1, .f ⟨7, 1, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨20, 1, 0, 0, 0, 0, 0, 0, 3⟩, .s 13 3]⟩,
    ⟨0, 1, 2, 13, [[.g 20 2, .s 14], [.s 4, .s 4], [.s 12, .s 12], [.g 7 2, .f ⟨7, 2, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 4 1, .s 4 1]⟩,
    ⟨0, 1, 3, 5, [[.g 20 3, .s 15], [.s 1, .s 1], [.s 5, .s 5], [.g 7 3, .f ⟨7, 3, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨20, 3, 0, 0, 0, 0, 0, 0, 3⟩, .s 15 3]⟩,
    ⟨0, 1, 4, 12, [[.g 20 4, .s 16], [.s 2, .s 2], [.s 6, .s 6], [.g 7 4, .f ⟨7, 4, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 6 2, .s 6 2]⟩,
    ⟨0, 1, 5, 6, [[.g 20 5, .s 17], [.s 3, .s 3], [.s 7, .s 7], [.g 7 5, .f ⟨7, 5, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨20, 5, 0, 0, 0, 0, 0, 0, 3⟩, .s 17 3]⟩,
    ⟨0, 1, 6, 11, [[.g 20 6, .s 18], [.g 20 9, .s 21], [.s 4, .s 4], [.s 9, .s 9], [.g 7 6, .f ⟨7, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨20, 9, 0, 0, 0, 0, 0, 0, 3⟩, .s 21 3]⟩,
    ⟨0, 1, 7, 7, [[.g 20 7, .s 19], [.s 5, .s 5], [.s 8, .s 8], [.g 7 7, .f ⟨7, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.g 7 8, .f ⟨7, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨20, 7, 0, 0, 0, 0, 0, 0, 3⟩, .s 19 3]⟩,
    ⟨0, 1, 8, 7, [[.g 20 7, .s 19], [.g 20 8, .s 20], [.s 7, .s 7], [.s 10, .s 10], [.g 7 8, .f ⟨7, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨20, 7, 0, 0, 0, 0, 0, 0, 4⟩, .s 19 4]⟩,
    ⟨0, 1, 9, 10, [[.g 20 9, .s 21], [.s 6, .s 6], [.s 11, .s 11], [.g 7 6, .f ⟨7, 6, 1, 0, 1, 0, 0, 0, 0⟩], [.g 7 9, .f ⟨7, 9, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 11 1, .s 11 1]⟩,
    ⟨0, 1, 10, 8, [[.g 20 10, .s 22], [.g 20 11, .s 23], [.s 8, .s 8], [.s 11, .s 11], [.g 7 10, .f ⟨7, 10, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 8 3, .s 8 3]⟩,
    ⟨0, 1, 11, 9, [[.g 20 11, .s 23], [.s 9, .s 9], [.s 10, .s 10], [.g 7 10, .f ⟨7, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.g 7 11, .f ⟨7, 11, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 10 3, .s 10 3]⟩,
    ⟨0, 2, 0, 14, [[.g 23 24, .f ⟨23, 24, 1, 0, 1, 0, 0, 0, 0⟩], [.g 23 25, .f ⟨23, 25, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2, .s 2], [.s 0, .s 0]], [.s 2 2, .s 2 2]⟩,
    ⟨0, 2, 1, 15, [[.g 23 25, .f ⟨23, 25, 1, 0, 1, 0, 0, 0, 0⟩], [.s 15, .s 15], [.s 0, .s 0], [.s 1, .s 1]], [.s 0 1, .s 0 1]⟩,
    ⟨0, 2, 2, 25, [[.g 23 26, .f ⟨23, 26, 1, 0, 1, 0, 0, 0, 0⟩], [.s 16, .s 16], [.f ⟨23, 24, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨23, 24, 1, 0, 2, 0, 0, 0, 0⟩], [.s 2, .s 2]], [.s 16 1, .s 16 1]⟩,
    ⟨0, 2, 3, 16, [[.g 23 27, .f ⟨23, 27, 1, 0, 1, 0, 0, 0, 0⟩], [.s 13, .s 13], [.s 17, .s 17], [.s 3, .s 3]], [.s 13 1, .s 13 1]⟩,
    ⟨0, 2, 4, 24, [[.g 23 28, .f ⟨23, 28, 1, 0, 1, 0, 0, 0, 0⟩], [.s 14, .s 14], [.s 18, .s 18], [.s 4, .s 4]], [.s 18 2, .s 18 2]⟩,
    ⟨0, 2, 5, 17, [[.g 23 29, .f ⟨23, 29, 1, 0, 1, 0, 0, 0, 0⟩], [.s 15, .s 15], [.s 19, .s 19], [.s 5, .s 5]], [.s 15 2, .s 15 2]⟩,
    ⟨0, 2, 6, 23, [[.g 23 30, .f ⟨23, 30, 1, 0, 1, 0, 0, 0, 0⟩], [.g 23 33, .f ⟨23, 33, 1, 0, 1, 0, 0, 0, 0⟩], [.s 16, .s 16], [.s 21, .s 21], [.s 6, .s 6]], [.f ⟨23, 33, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨23, 33, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨0, 2, 7, 18, [[.g 23 31, .f ⟨23, 31, 1, 0, 1, 0, 0, 0, 0⟩], [.s 17, .s 17], [.s 20, .s 20], [.s 7, .s 7], [.s 8, .s 8]], [.s 17 2, .s 17 2]⟩,
    ⟨0, 2, 8, 19, [[.g 23 31, .f ⟨23, 31, 1, 0, 1, 0, 0, 0, 0⟩], [.g 23 32, .f ⟨23, 32, 1, 0, 1, 0, 0, 0, 0⟩], [.s 19, .s 19], [.s 22, .s 22], [.s 8, .s 8]], [.f ⟨23, 31, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨23, 31, 1, 0, 1, 0, 0, 0, 4⟩]⟩,
    ⟨0, 2, 9, 22, [[.g 23 33, .f ⟨23, 33, 1, 0, 1, 0, 0, 0, 0⟩], [.s 18, .s 18], [.s 23, .s 23], [.s 6, .s 6], [.s 9, .s 9]], [.s 23 1, .s 23 1]⟩,
    ⟨0, 2, 10, 20, [[.g 23 34, .f ⟨23, 34, 1, 0, 1, 0, 0, 0, 0⟩], [.g 23 35, .f ⟨23, 35, 1, 0, 1, 0, 0, 0, 0⟩], [.s 20, .s 20], [.s 23, .s 23], [.s 10, .s 10]], [.s 20 3, .s 20 3]⟩,
    ⟨0, 2, 11, 21, [[.g 23 35, .f ⟨23, 35, 1, 0, 1, 0, 0, 0, 0⟩], [.s 21, .s 21], [.s 22, .s 22], [.s 10, .s 10], [.s 11, .s 11]], [.s 22 3, .s 22 3]⟩]⟩,
  ⟨1, -2, 1, 0, 0, [(-1, 1, 3), (1, 2, 1), (-1, -2, -1)], -1, 1, 3, 3, 0, 0, 0, 0, 12, 0, 0, 0,
   [⟨-3, 2, 0, 15, [[.g 9 0, .f ⟨9, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.g 9 1, .f ⟨9, 1, 1, 0, 1, 0, 0, 0, 0⟩], [.g 24 2, .f ⟨25, 2, 1, 0, 0, 0, 0, 0, 0⟩], [.g 23 0, .f ⟨23, 0, 0, 0, 0, 1, 0, 1, 0⟩]], [.f ⟨24, 2, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨25, 2, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-3, 2, 1, 15, [[.g 9 1, .f ⟨9, 1, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3, .s 3], [.g 23 0, .f ⟨23, 0, 0, 0, 0, 1, 0, 1, 0⟩], [.g 23 1, .f ⟨23, 1, 0, 0, 0, 1, 0, 1, 0⟩]], [.f ⟨23, 0, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨23, 0, 0, 0, 0, 1, 0, 1, 1⟩]⟩,
    ⟨-3, 2, 2, 25, [[.g 9 2, .f ⟨9, 2, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4, .s 4], [.f ⟨23, 24, 0, 0, 0, 0, 0, 1, 0⟩, .f ⟨23, 24, 0, 0, 0, 1, 0, 2, 0⟩], [.g 23 2, .f ⟨23, 2, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 4 1, .s 4 1]⟩,
    ⟨-3, 2, 3, 16, [[.g 9 3, .f ⟨9, 3, 1, 0, 1, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 5, .s 5], [.g 23 3, .f ⟨23, 3, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 1 1, .s 1 1]⟩,
    ⟨-3, 2, 4, 24, [[.g 9 4, .f ⟨9, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2, .s 2], [.s 6, .s 6], [.g 23 4, .f ⟨23, 4, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 6 2, .s 6 2]⟩,
    ⟨-3, 2, 5, 17, [[.g 9 5, .f ⟨9, 5, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3, .s 3], [.s 7, .s 7], [.g 23 5, .f ⟨23, 5, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 3 2, .s 3 2]⟩,
    ⟨-3, 2, 6, 23, [[.g 9 6, .f ⟨9, 6, 1, 0, 1, 0, 0, 0, 0⟩], [.g 9 9, .f ⟨9, 9, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4, .s 4], [.s 9, .s 9], [.g 23 6, .f ⟨23, 6, 0, 0, 0, 1, 0, 1, 0⟩]], [.f ⟨9, 9, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨9, 9, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨-3, 2, 7, 18, [[.g 9 7, .f ⟨9, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.s 5, .s 5], [.s 8, .s 8], [.g 23 7, .f ⟨23, 7, 0, 0, 0, 1, 0, 1, 0⟩], [.g 23 8, .f ⟨23, 8, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 5 2, .s 5 2]⟩,
    ⟨-3, 2, 8, 19, [[.g 9 7, .f ⟨9, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.g 9 8, .f ⟨9, 8, 1, 0, 1, 0, 0, 0, 0⟩], [.s 7, .s 7], [.s 10, .s 10], [.g 23 8, .f ⟨23, 8, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 7 2, .s 7 2]⟩,
    ⟨-3, 2, 9, 22, [[.g 9 9, .f ⟨9, 9, 1, 0, 1, 0, 0, 0, 0⟩], [.s 6, .s 6], [.s 11, .s 11], [.g 23 6, .f ⟨23, 6, 0, 0, 0, 1, 0, 1, 0⟩], [.g 23 9, .f ⟨23, 9, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 11 1, .s 11 1]⟩,
    ⟨-3, 2, 10, 20, [[.g 9 10, .f ⟨9, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.g 9 11, .f ⟨9, 11, 1, 0, 1, 0, 0, 0, 0⟩], [.s 8, .s 8], [.s 11, .s 11], [.g 23 10, .f ⟨23, 10, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 8 3, .s 8 3]⟩,
    ⟨-3, 2, 11, 21, [[.g 9 11, .f ⟨9, 11, 1, 0, 1, 0, 0, 0, 0⟩], [.s 9, .s 9], [.s 10, .s 10], [.g 23 10, .f ⟨23, 10, 0, 0, 0, 1, 0, 1, 0⟩], [.g 23 11, .f ⟨23, 11, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 10 3, .s 10 3]⟩]⟩,
  ⟨2, 1, 1, -2, 1, [(1, 2, 2), (-1, 1, 3)], 1, 2, 2, 3, -1, 1, 3, 3, 12, 12, 1, 1,
   [⟨-2, 2, 0, 14, [[.g 22 0, .s 12, .f ⟨22, 0, 0, 1, 1, 0, 0, 0, 0⟩, .s 12], [.g 22 1, .s 13, .f ⟨22, 1, 0, 1, 1, 0, 0, 0, 0⟩, .s 13], [.g 8 2, .s 26, .f ⟨9, 2, 0, 1, 0, 0, 0, 0, 0⟩, .s 26], [.s 24, .s 24, .s 24, .s 24]], [.f ⟨8, 2, 0, 0, 0, 0, 0, 0, 2⟩, .s 26 2, .f ⟨9, 2, 0, 1, 0, 0, 0, 0, 2⟩, .s 26 2]⟩,
    ⟨-2, 2, 1, 15, [[.g 22 1, .s 13, .f ⟨22, 1, 0, 1, 1, 0, 0, 0, 0⟩, .s 13], [.s 3, .s 3, .s 3, .s 3], [.s 24, .s 24, .s 24, .s 24], [.s 25, .s 25, .s 25, .s 25]], [.s 24 1, .s 24 1, .s 24 1, .s 24 1]⟩,
    ⟨-2, 2, 2, 25, [[.g 22 2, .s 14, .f ⟨22, 2, 0, 1, 1, 0, 0, 0, 0⟩, .s 14], [.s 4, .s 4, .s 4, .s 4], [.s 12, .s 12, .s 12, .s 12], [.s 26, .s 26, .s 26, .s 26]], [.s 4 1, .s 4 1, .s 4 1, .s 4 1]⟩,
    ⟨-2, 2, 3, 16, [[.g 22 3, .s 15, .f ⟨22, 3, 0, 1, 1, 0, 0, 0, 0⟩, .s 15], [.s 1, .s 1, .s 1, .s 1], [.s 5, .s 5, .s 5, .s 5], [.s 27, .s 27, .s 27, .s 27]], [.s 1 1, .s 1 1, .s 1 1, .s 1 1]⟩,
    ⟨-2, 2, 4, 24, [[.g 22 4, .s 16, .f ⟨22, 4, 0, 1, 1, 0, 0, 0, 0⟩, .s 16], [.s 2, .s 2, .s 2, .s 2], [.s 6, .s 6, .s 6, .s 6], [.s 28, .s 28, .s 28, .s 28]], [.s 6 2, .s 6 2, .s 6 2, .s 6 2]⟩,
    ⟨-2, 2, 5, 17, [[.g 22 5, .s 17, .f ⟨22, 5, 0, 1, 1, 0, 0, 0, 0⟩, .s 17], [.s 3, .s 3, .s 3, .s 3], [.s 7, .s 7, .s 7, .s 7], [.s 29, .s 29, .s 29, .s 29]], [.s 3 2, .s 3 2, .s 3 2, .s 3 2]⟩,
    ⟨-2, 2, 6, 23, [[.g 22 6, .s 18, .f ⟨22, 6, 0, 1, 1, 0, 0, 0, 0⟩, .s 18], [.g 22 9, .s 21, .f ⟨22, 9, 0, 1, 1, 0, 0, 0, 0⟩, .s 21], [.s 4, .s 4, .s 4, .s 4], [.s 9, .s 9, .s 9, .s 9], [.s 30, .s 30, .s 30, .s 30]], [.f ⟨22, 9, 0, 0, 0, 0, 0, 0, 3⟩, .s 21 3, .f ⟨22, 9, 0, 1, 1, 0, 0, 0, 3⟩, .s 21 3]⟩,
    ⟨-2, 2, 7, 18, [[.g 22 7, .s 19, .f ⟨22, 7, 0, 1, 1, 0, 0, 0, 0⟩, .s 19], [.s 5, .s 5, .s 5, .s 5], [.s 8, .s 8, .s 8, .s 8], [.s 31, .s 31, .s 31, .s 31], [.s 32, .s 32, .s 32, .s 32]], [.s 5 2, .s 5 2, .s 5 2, .s 5 2]⟩,
    ⟨-2, 2, 8, 19, [[.g 22 7, .s 19, .f ⟨22, 7, 0, 1, 1, 0, 0, 0, 0⟩, .s 19], [.g 22 8, .s 20, .f ⟨22, 8, 0, 1, 1, 0, 0, 0, 0⟩, .s 20], [.s 7, .s 7, .s 7, .s 7], [.s 10, .s 10, .s 10, .s 10], [.s 32, .s 32, .s 32, .s 32]], [.f ⟨22, 7, 0, 0, 0, 0, 0, 0, 4⟩, .s 19 4, .f ⟨22, 7, 0, 1, 1, 0, 0, 0, 4⟩, .s 19 4]⟩,
    ⟨-2, 2, 9, 22, [[.g 22 9, .s 21, .f ⟨22, 9, 0, 1, 1, 0, 0, 0, 0⟩, .s 21], [.s 6, .s 6, .s 6, .s 6], [.s 11, .s 11, .s 11, .s 11], [.s 30, .s 30, .s 30, .s 30], [.s 33, .s 33, .s 33, .s 33]], [.s 11 1, .s 11 1, .s 11 1, .s 11 1]⟩,
    ⟨-2, 2, 10, 20, [[.g 22 10, .s 22, .f ⟨22, 10, 0, 1, 1, 0, 0, 0, 0⟩, .s 22], [.g 22 11, .s 23, .f ⟨22, 11, 0, 1, 1, 0, 0, 0, 0⟩, .s 23], [.s 8, .s 8, .s 8, .s 8], [.s 11, .s 11, .s 11, .s 11], [.s 34, .s 34, .s 34, .s 34]], [.s 8 3, .s 8 3, .s 8 3, .s 8 3]⟩,
    ⟨-2, 2, 11, 21, [[.g 22 11, .s 23, .f ⟨22, 11, 0, 1, 1, 0, 0, 0, 0⟩, .s 23], [.s 9, .s 9, .s 9, .s 9], [.s 10, .s 10, .s 10, .s 10], [.s 34, .s 34, .s 34, .s 34], [.s 35, .s 35, .s 35, .s 35]], [.s 10 3, .s 10 3, .s 10 3, .s 10 3]⟩,
    ⟨-2, 3, 0, 26, [[.s 24, .s 24, .s 24, .s 24], [.s 25, .s 25, .s 25, .s 25], [.s 2, .s 2, .s 2, .s 2], [.s 0, .s 0, .s 0, .s 0]], [.s 2 2, .s 2 2, .s 2 2, .s 2 2]⟩,
    ⟨-2, 3, 1, 27, [[.s 25, .s 25, .s 25, .s 25], [.s 15, .s 15, .s 15, .s 15], [.s 0, .s 0, .s 0, .s 0], [.s 1, .s 1, .s 1, .s 1]], [.s 0 1, .s 0 1, .s 0 1, .s 0 1]⟩,
    ⟨-2, 3, 2, 37, [[.s 26, .s 26, .s 26, .s 26], [.s 16, .s 16, .s 16, .s 16], [.s 24, .s 24, .s 24, .s 24], [.s 2, .s 2, .s 2, .s 2]], [.s 16 1, .s 16 1, .s 16 1, .s 16 1]⟩,
    ⟨-2, 3, 3, 28, [[.s 27, .s 27, .s 27, .s 27], [.s 13, .s 13, .s 13, .s 13], [.s 17, .s 17, .s 17, .s 17], [.s 3, .s 3, .s 3, .s 3]], [.s 13 1, .s 13 1, .s 13 1, .s 13 1]⟩,
    ⟨-2, 3, 4, 36, [[.s 28, .s 28, .s 28, .s 28], [.s 14, .s 14, .s 14, .s 14], [.s 18, .s 18, .s 18, .s 18], [.s 4, .s 4, .s 4, .s 4]], [.s 18 2, .s 18 2, .s 18 2, .s 18 2]⟩,
    ⟨-2, 3, 5, 29, [[.s 29, .s 29, .s 29, .s 29], [.s 15, .s 15, .s 15, .s 15], [.s 19, .s 19, .s 19, .s 19], [.s 5, .s 5, .s 5, .s 5]], [.s 15 2, .s 15 2, .s 15 2, .s 15 2]⟩,
    ⟨-2, 3, 6, 35, [[.s 30, .s 30, .s 30, .s 30], [.s 33, .s 33, .s 33, .s 33], [.s 16, .s 16, .s 16, .s 16], [.s 21, .s 21, .s 21, .s 21], [.s 6, .s 6, .s 6, .s 6]], [.s 33 3, .s 33 3, .s 33 3, .s 33 3]⟩,
    ⟨-2, 3, 7, 30, [[.s 31, .s 31, .s 31, .s 31], [.s 17, .s 17, .s 17, .s 17], [.s 20, .s 20, .s 20, .s 20], [.s 7, .s 7, .s 7, .s 7], [.s 8, .s 8, .s 8, .s 8]], [.s 17 2, .s 17 2, .s 17 2, .s 17 2]⟩,
    ⟨-2, 3, 8, 31, [[.s 31, .s 31, .s 31, .s 31], [.s 32, .s 32, .s 32, .s 32], [.s 19, .s 19, .s 19, .s 19], [.s 22, .s 22, .s 22, .s 22], [.s 8, .s 8, .s 8, .s 8]], [.s 31 4, .s 31 4, .s 31 4, .s 31 4]⟩,
    ⟨-2, 3, 9, 34, [[.s 33, .s 33, .s 33, .s 33], [.s 18, .s 18, .s 18, .s 18], [.s 23, .s 23, .s 23, .s 23], [.s 6, .s 6, .s 6, .s 6], [.s 9, .s 9, .s 9, .s 9]], [.s 23 1, .s 23 1, .s 23 1, .s 23 1]⟩,
    ⟨-2, 3, 10, 32, [[.s 34, .s 34, .s 34, .s 34], [.s 35, .s 35, .s 35, .s 35], [.s 20, .s 20, .s 20, .s 20], [.s 23, .s 23, .s 23, .s 23], [.s 10, .s 10, .s 10, .s 10]], [.s 20 3, .s 20 3, .s 20 3, .s 20 3]⟩,
    ⟨-2, 3, 11, 33, [[.s 35, .s 35, .s 35, .s 35], [.s 21, .s 21, .s 21, .s 21], [.s 22, .s 22, .s 22, .s 22], [.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11]], [.s 22 3, .s 22 3, .s 22 3, .s 22 3]⟩,
    ⟨-1, 2, 0, 14, [[.s 0, .s 0, .s 0, .s 0], [.s 1, .s 1, .s 1, .s 1], [.g 20 2, .f ⟨21, 14, 1, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 2, 0, 1, 0, 0, 0, 0, 0⟩, .s 14], [.g 21 12, .f ⟨21, 12, 1, 0, 1, 0, 0, 0, 0⟩, .s 12, .s 12]], [.f ⟨20, 2, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨21, 14, 1, 0, 0, 0, 0, 0, 2⟩, .f ⟨22, 2, 0, 1, 0, 0, 0, 0, 2⟩, .s 14 2]⟩,
    ⟨-1, 2, 1, 15, [[.s 1, .s 1, .s 1, .s 1], [.s 27, .s 27, .s 27, .s 27], [.g 21 12, .f ⟨21, 12, 1, 0, 1, 0, 0, 0, 0⟩, .s 12, .s 12], [.g 21 13, .f ⟨21, 13, 1, 0, 1, 0, 0, 0, 0⟩, .s 13, .s 13]], [.f ⟨21, 12, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨21, 12, 1, 0, 1, 0, 0, 0, 1⟩, .s 12 1, .s 12 1]⟩,
    ⟨-1, 2, 2, 25, [[.s 2, .s 2, .s 2, .s 2], [.s 28, .s 28, .s 28, .s 28], [.s 0, .s 0, .s 0, .s 0], [.g 21 14, .f ⟨21, 14, 1, 0, 1, 0, 0, 0, 0⟩, .s 14, .s 14]], [.s 28 1, .s 28 1, .s 28 1, .s 28 1]⟩,
    ⟨-1, 2, 3, 16, [[.s 3, .s 3, .s 3, .s 3], [.s 25, .s 25, .s 25, .s 25], [.s 29, .s 29, .s 29, .s 29], [.g 21 15, .f ⟨21, 15, 1, 0, 1, 0, 0, 0, 0⟩, .s 15, .s 15]], [.s 25 1, .s 25 1, .s 25 1, .s 25 1]⟩,
    ⟨-1, 2, 4, 24, [[.s 4, .s 4, .s 4, .s 4], [.s 26, .s 26, .s 26, .s 26], [.s 30, .s 30, .s 30, .s 30], [.g 21 16, .f ⟨21, 16, 1, 0, 1, 0, 0, 0, 0⟩, .s 16, .s 16]], [.s 30 2, .s 30 2, .s 30 2, .s 30 2]⟩,
    ⟨-1, 2, 5, 17, [[.s 5, .s 5, .s 5, .s 5], [.s 27, .s 27, .s 27, .s 27], [.s 31, .s 31, .s 31, .s 31], [.g 21 17, .f ⟨21, 17, 1, 0, 1, 0, 0, 0, 0⟩, .s 17, .s 17]], [.s 27 2, .s 27 2, .s 27 2, .s 27 2]⟩,
    ⟨-1, 2, 6, 23, [[.s 6, .s 6, .s 6, .s 6], [.s 9, .s 9, .s 9, .s 9], [.s 28, .s 28, .s 28, .s 28], [.s 33, .s 33, .s 33, .s 33], [.g 21 18, .f ⟨21, 18, 1, 0, 1, 0, 0, 0, 0⟩, .s 18, .s 18]], [.s 9 3, .s 9 3, .s 9 3, .s 9 3]⟩,
    ⟨-1, 2, 7, 18, [[.s 7, .s 7, .s 7, .s 7], [.s 29, .s 29, .s 29, .s 29], [.s 32, .s 32, .s 32, .s 32], [.g 21 19, .f ⟨21, 19, 1, 0, 1, 0, 0, 0, 0⟩, .s 19, .s 19], [.g 21 20, .f ⟨21, 20, 1, 0, 1, 0, 0, 0, 0⟩, .s 20, .s 20]], [.s 29 2, .s 29 2, .s 29 2, .s 29 2]⟩,
    ⟨-1, 2, 8, 19, [[.s 7, .s 7, .s 7, .s 7], [.s 8, .s 8, .s 8, .s 8], [.s 31, .s 31, .s 31, .s 31], [.s 34, .s 34, .s 34, .s 34], [.g 21 20, .f ⟨21, 20, 1, 0, 1, 0, 0, 0, 0⟩, .s 20, .s 20]], [.s 7 4, .s 7 4, .s 7 4, .s 7 4]⟩,
    ⟨-1, 2, 9, 22, [[.s 9, .s 9, .s 9, .s 9], [.s 30, .s 30, .s 30, .s 30], [.s 35, .s 35, .s 35, .s 35], [.g 21 18, .f ⟨21, 18, 1, 0, 1, 0, 0, 0, 0⟩, .s 18, .s 18], [.g 21 21, .f ⟨21, 21, 1, 0, 1, 0, 0, 0, 0⟩, .s 21, .s 21]], [.s 35 1, .s 35 1, .s 35 1, .s 35 1]⟩,
    ⟨-1, 2, 10, 20, [[.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11], [.s 32, .s 32, .s 32, .s 32], [.s 35, .s 35, .s 35, .s 35], [.g 21 22, .f ⟨21, 22, 1, 0, 1, 0, 0, 0, 0⟩, .s 22, .s 22]], [.s 32 3, .s 32 3, .s 32 3, .s 32 3]⟩,
    ⟨-1, 2, 11, 21, [[.s 11, .s 11, .s 11, .s 11], [.s 33, .s 33, .s 33, .s 33], [.s 34, .s 34, .s 34, .s 34], [.g 21 22, .f ⟨21, 22, 1, 0, 1, 0, 0, 0, 0⟩, .s 22, .s 22], [.g 21 23, .f ⟨21, 23, 1, 0, 1, 0, 0, 0, 0⟩, .s 23, .s 23]], [.s 34 3, .s 34 3, .s 34 3, .s 34 3]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(0, 2, 1), (-1, -2, 1), (0, -2, -2), (1, 2, -1)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-3, 1, 0, 5, [[.g 26 12], [.g 26 13], [.g 11 2], [.g 8 0]], [.f ⟨11, 2, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-3, 1, 1, 5, [[.g 26 13], [.s 3], [.g 8 0], [.g 8 1]], [.f ⟨8, 0, 0, 0, 0, 0, 0, 0, 1⟩]⟩,
    ⟨-3, 1, 2, 14, [[.g 26 14], [.s 4], [.g 22 0], [.g 8 2]], [.s 4 1]⟩,
    ⟨-3, 1, 3, 6, [[.g 26 15], [.s 1], [.s 5], [.g 8 3]], [.s 1 1]⟩,
    ⟨-3, 1, 4, 13, [[.g 26 16], [.s 2], [.s 6], [.g 8 4]], [.s 6 2]⟩,
    ⟨-3, 1, 5, 7, [[.g 26 17], [.s 3], [.s 7], [.g 8 5]], [.s 3 2]⟩,
    ⟨-3, 1, 6, 12, [[.g 26 18], [.g 26 21], [.s 4], [.s 9], [.g 8 6]], [.s 9 1]⟩,
    ⟨-3, 1, 7, 8, [[.g 26 19], [.s 5], [.s 8], [.g 8 7], [.g 8 8]], [.s 5 2]⟩,
    ⟨-3, 1, 8, 9, [[.g 26 19], [.g 26 20], [.s 7], [.s 10], [.g 8 8]], [.s 7 2]⟩,
    ⟨-3, 1, 9, 11, [[.g 26 21], [.s 6], [.s 11], [.g 8 6], [.g 8 9]], [.s 11 1]⟩,
    ⟨-3, 1, 10, 10, [[.g 26 22], [.g 26 23], [.s 8], [.s 11], [.g 8 10]], [.s 8 3]⟩,
    ⟨-3, 1, 11, 10, [[.g 26 23], [.s 9], [.s 10], [.g 8 10], [.g 8 11]], [.f ⟨8, 10, 0, 0, 0, 0, 0, 0, 1⟩]⟩]⟩,
  ⟨1, -2, 1, 0, 0, [(0, 2, 3), (-1, -2, 1), (1, 2, -1)], 0, 2, 3, 2, 0, 0, 0, 0, 12, 0, 0, 0,
   [⟨-5, 2, 0, 17, [[.g 27 12, .f ⟨27, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.g 27 13, .f ⟨27, 13, 1, 0, 1, 0, 0, 0, 0⟩], [.g 26 2, .f ⟨27, 2, 1, 0, 0, 0, 0, 0, 0⟩], [.g 9 0, .f ⟨9, 0, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨26, 2, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨27, 2, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-5, 2, 1, 17, [[.g 27 13, .f ⟨27, 13, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3, .s 3], [.g 9 0, .f ⟨9, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.g 9 1, .f ⟨9, 1, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨9, 0, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨9, 0, 1, 0, 1, 0, 0, 0, 1⟩]⟩,
    ⟨-5, 2, 2, 26, [[.g 27 14, .f ⟨27, 14, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4, .s 4], [.f ⟨22, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨22, 0, 1, 0, 2, 0, 0, 0, 0⟩], [.g 9 2, .f ⟨9, 2, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 4 1, .s 4 1]⟩,
    ⟨-5, 2, 3, 18, [[.g 27 15, .f ⟨27, 15, 1, 0, 1, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 5, .s 5], [.g 9 3, .f ⟨9, 3, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 1 1, .s 1 1]⟩,
    ⟨-5, 2, 4, 25, [[.g 27 16, .f ⟨27, 16, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2, .s 2], [.s 6, .s 6], [.g 9 4, .f ⟨9, 4, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 6 2, .s 6 2]⟩,
    ⟨-5, 2, 5, 19, [[.g 27 17, .f ⟨27, 17, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3, .s 3], [.s 7, .s 7], [.g 9 5, .f ⟨9, 5, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 3 2, .s 3 2]⟩,
    ⟨-5, 2, 6, 24, [[.g 27 18, .f ⟨27, 18, 1, 0, 1, 0, 0, 0, 0⟩], [.g 27 21, .f ⟨27, 21, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4, .s 4], [.s 9, .s 9], [.g 9 6, .f ⟨9, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 9 1, .s 9 1]⟩,
    ⟨-5, 2, 7, 20, [[.g 27 19, .f ⟨27, 19, 1, 0, 1, 0, 0, 0, 0⟩], [.s 5, .s 5], [.s 8, .s 8], [.g 9 7, .f ⟨9, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.g 9 8, .f ⟨9, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 5 2, .s 5 2]⟩,
    ⟨-5, 2, 8, 21, [[.g 27 19, .f ⟨27, 19, 1, 0, 1, 0, 0, 0, 0⟩], [.g 27 20, .f ⟨27, 20, 1, 0, 1, 0, 0, 0, 0⟩], [.s 7, .s 7], [.s 10, .s 10], [.g 9 8, .f ⟨9, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 7 2, .s 7 2]⟩,
    ⟨-5, 2, 9, 23, [[.g 27 21, .f ⟨27, 21, 1, 0, 1, 0, 0, 0, 0⟩], [.s 6, .s 6], [.s 11, .s 11], [.g 9 6, .f ⟨9, 6, 1, 0, 1, 0, 0, 0, 0⟩], [.g 9 9, .f ⟨9, 9, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 11 1, .s 11 1]⟩,
    ⟨-5, 2, 10, 22, [[.g 27 22, .f ⟨27, 22, 1, 0, 1, 0, 0, 0, 0⟩], [.g 27 23, .f ⟨27, 23, 1, 0, 1, 0, 0, 0, 0⟩], [.s 8, .s 8], [.s 11, .s 11], [.g 9 10, .f ⟨9, 10, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 8 3, .s 8 3]⟩,
    ⟨-5, 2, 11, 22, [[.g 27 23, .f ⟨27, 23, 1, 0, 1, 0, 0, 0, 0⟩], [.s 9, .s 9], [.s 10, .s 10], [.g 9 10, .f ⟨9, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.g 9 11, .f ⟨9, 11, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨9, 10, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨9, 10, 1, 0, 1, 0, 0, 0, 1⟩]⟩]⟩,
  ⟨1, -2, 0, 0, 0, [(-1, -2, 2), (0, 2, 1), (0, -2, -2)], -1, -2, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0,
   [⟨-5, 1, 0, 7, [[.s 12, .s 12], [.s 13, .s 13], [.f ⟨11, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨11, 2, 1, 0, 2, 0, 0, 0, 0⟩], [.s 12, .s 12]], [.f ⟨11, 2, 0, 0, 1, 0, 0, 0, 2⟩, .f ⟨11, 2, 1, 0, 2, 0, 0, 0, 2⟩]⟩,
    ⟨-5, 1, 1, 7, [[.s 13, .s 13], [.s 3, .s 3], [.s 12, .s 12], [.s 13, .s 13]], [.s 12 1, .s 12 1]⟩,
    ⟨-5, 1, 2, 16, [[.s 14, .s 14], [.s 4, .s 4], [.g 25 0, .f ⟨27, 0, 0, 0, 0, 1, 0, 0, 0⟩], [.s 14, .s 14]], [.s 4 1, .s 4 1]⟩,
    ⟨-5, 1, 3, 8, [[.s 15, .s 15], [.s 1, .s 1], [.s 5, .s 5], [.s 15, .s 15]], [.s 1 1, .s 1 1]⟩,
    ⟨-5, 1, 4, 15, [[.s 16, .s 16], [.s 2, .s 2], [.s 6, .s 6], [.s 16, .s 16]], [.s 6 2, .s 6 2]⟩,
    ⟨-5, 1, 5, 9, [[.s 17, .s 17], [.s 3, .s 3], [.s 7, .s 7], [.s 17, .s 17]], [.s 3 2, .s 3 2]⟩,
    ⟨-5, 1, 6, 14, [[.s 18, .s 18], [.s 21, .s 21], [.s 4, .s 4], [.s 9, .s 9], [.s 18, .s 18]], [.s 9 1, .s 9 1]⟩,
    ⟨-5, 1, 7, 10, [[.s 19, .s 19], [.s 5, .s 5], [.s 8, .s 8], [.s 19, .s 19], [.s 20, .s 20]], [.s 5 2, .s 5 2]⟩,
    ⟨-5, 1, 8, 11, [[.s 19, .s 19], [.s 20, .s 20], [.s 7, .s 7], [.s 10, .s 10], [.s 20, .s 20]], [.s 7 2, .s 7 2]⟩,
    ⟨-5, 1, 9, 13, [[.s 21, .s 21], [.s 6, .s 6], [.s 11, .s 11], [.s 18, .s 18], [.s 21, .s 21]], [.s 11 1, .s 11 1]⟩,
    ⟨-5, 1, 10, 12, [[.s 22, .s 22], [.s 23, .s 23], [.s 8, .s 8], [.s 11, .s 11], [.s 22, .s 22]], [.s 8 3, .s 8 3]⟩,
    ⟨-5, 1, 11, 12, [[.s 23, .s 23], [.s 9, .s 9], [.s 10, .s 10], [.s 22, .s 22], [.s 23, .s 23]], [.s 22 1, .s 22 1]⟩,
    ⟨-4, 1, 0, 6, [[.s 0, .s 0], [.s 1, .s 1], [.g 11 14, .f ⟨11, 14, 1, 0, 1, 0, 0, 0, 0⟩], [.g 24 0, .s 0]], [.f ⟨11, 14, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨11, 14, 1, 0, 1, 0, 0, 0, 2⟩]⟩,
    ⟨-4, 1, 1, 6, [[.s 1, .s 1], [.s 15, .s 15], [.g 24 0, .s 0], [.g 24 1, .s 1]], [.f ⟨24, 0, 0, 0, 0, 0, 0, 0, 1⟩, .s 0 1]⟩,
    ⟨-4, 1, 2, 15, [[.s 2, .s 2], [.s 16, .s 16], [.g 9 0, .f ⟨27, 12, 0, 0, 0, 1, 0, 0, 0⟩], [.g 24 2, .s 2]], [.s 16 1, .s 16 1]⟩,
    ⟨-4, 1, 3, 7, [[.s 3, .s 3], [.s 13, .s 13], [.s 17, .s 17], [.g 24 3, .s 3]], [.s 13 1, .s 13 1]⟩,
    ⟨-4, 1, 4, 14, [[.s 4, .s 4], [.s 14, .s 14], [.s 18, .s 18], [.g 24 4, .s 4]], [.s 18 2, .s 18 2]⟩,
    ⟨-4, 1, 5, 8, [[.s 5, .s 5], [.s 15, .s 15], [.s 19, .s 19], [.g 24 5, .s 5]], [.s 15 2, .s 15 2]⟩,
    ⟨-4, 1, 6, 13, [[.s 6, .s 6], [.s 9, .s 9], [.s 16, .s 16], [.s 21, .s 21], [.g 24 6, .s 6]], [.s 21 1, .s 21 1]⟩,
    ⟨-4, 1, 7, 9, [[.s 7, .s 7], [.s 17, .s 17], [.s 20, .s 20], [.g 24 7, .s 7], [.g 24 8, .s 8]], [.s 17 2, .s 17 2]⟩,
    ⟨-4, 1, 8, 10, [[.s 7, .s 7], [.s 8, .s 8], [.s 19, .s 19], [.s 22, .s 22], [.g 24 8, .s 8]], [.s 19 2, .s 19 2]⟩,
    ⟨-4, 1, 9, 12, [[.s 9, .s 9], [.s 18, .s 18], [.s 23, .s 23], [.g 24 6, .s 6], [.g 24 9, .s 9]], [.s 23 1, .s 23 1]⟩,
    ⟨-4, 1, 10, 11, [[.s 10, .s 10], [.s 11, .s 11], [.s 20, .s 20], [.s 23, .s 23], [.g 24 10, .s 10]], [.s 20 3, .s 20 3]⟩,
    ⟨-4, 1, 11, 11, [[.s 11, .s 11], [.s 21, .s 21], [.s 22, .s 22], [.g 24 10, .s 10], [.g 24 11, .s 11]], [.f ⟨24, 10, 0, 0, 0, 0, 0, 0, 1⟩, .s 10 1]⟩]⟩,
  ⟨2, -2, 1, -2, 0, [(0, 2, 3), (-1, -2, 2)], 0, 2, 3, 2, -1, -2, 2, 2, 12, 2, 1, 6,
   [⟨-7, 2, 0, 19, [[.s 12, .s 12, .s 12, .s 12], [.s 13, .s 13, .s 13, .s 13], [.f ⟨26, 2, 0, 0, 1, 0, 0, 0, 0⟩, .s 2, .f ⟨26, 2, 0, 1, 2, 0, 0, 0, 0⟩, .s 2], [.s 12, .s 12, .s 12, .s 12]], [.f ⟨26, 2, 0, 0, 1, 0, 0, 0, 2⟩, .s 2 2, .f ⟨26, 2, 0, 1, 2, 0, 0, 0, 2⟩, .s 2 2]⟩,
    ⟨-7, 2, 1, 19, [[.s 13, .s 13, .s 13, .s 13], [.s 3, .s 3, .s 3, .s 3], [.s 12, .s 12, .s 12, .s 12], [.s 13, .s 13, .s 13, .s 13]], [.s 12 1, .s 12 1, .s 12 1, .s 12 1]⟩,
    ⟨-7, 2, 2, 28, [[.s 14, .s 14, .s 14, .s 14], [.s 4, .s 4, .s 4, .s 4], [.f ⟨25, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 0, 1, 0, 2, 0, 0, 0, 0⟩, .s 0, .s 0], [.s 14, .s 14, .s 14, .s 14]], [.s 4 1, .s 4 1, .s 4 1, .s 4 1]⟩,
    ⟨-7, 2, 3, 20, [[.s 15, .s 15, .s 15, .s 15], [.s 1, .s 1, .s 1, .s 1], [.s 5, .s 5, .s 5, .s 5], [.s 15, .s 15, .s 15, .s 15]], [.s 1 1, .s 1 1, .s 1 1, .s 1 1]⟩,
    ⟨-7, 2, 4, 27, [[.s 16, .s 16, .s 16, .s 16], [.s 2, .s 2, .s 2, .s 2], [.s 6, .s 6, .s 6, .s 6], [.s 16, .s 16, .s 16, .s 16]], [.s 6 2, .s 6 2, .s 6 2, .s 6 2]⟩,
    ⟨-7, 2, 5, 21, [[.s 17, .s 17, .s 17, .s 17], [.s 3, .s 3, .s 3, .s 3], [.s 7, .s 7, .s 7, .s 7], [.s 17, .s 17, .s 17, .s 17]], [.s 3 2, .s 3 2, .s 3 2, .s 3 2]⟩,
    ⟨-7, 2, 6, 26, [[.s 18, .s 18, .s 18, .s 18], [.s 21, .s 21, .s 21, .s 21], [.s 4, .s 4, .s 4, .s 4], [.s 9, .s 9, .s 9, .s 9], [.s 18, .s 18, .s 18, .s 18]], [.s 9 1, .s 9 1, .s 9 1, .s 9 1]⟩,
    ⟨-7, 2, 7, 22, [[.s 19, .s 19, .s 19, .s 19], [.s 5, .s 5, .s 5, .s 5], [.s 8, .s 8, .s 8, .s 8], [.s 19, .s 19, .s 19, .s 19], [.s 20, .s 20, .s 20, .s 20]], [.s 5 2, .s 5 2, .s 5 2, .s 5 2]⟩,
    ⟨-7, 2, 8, 23, [[.s 19, .s 19, .s 19, .s 19], [.s 20, .s 20, .s 20, .s 20], [.s 7, .s 7, .s 7, .s 7], [.s 10, .s 10, .s 10, .s 10], [.s 20, .s 20, .s 20, .s 20]], [.s 7 2, .s 7 2, .s 7 2, .s 7 2]⟩,
    ⟨-7, 2, 9, 25, [[.s 21, .s 21, .s 21, .s 21], [.s 6, .s 6, .s 6, .s 6], [.s 11, .s 11, .s 11, .s 11], [.s 18, .s 18, .s 18, .s 18], [.s 21, .s 21, .s 21, .s 21]], [.s 11 1, .s 11 1, .s 11 1, .s 11 1]⟩,
    ⟨-7, 2, 10, 24, [[.s 22, .s 22, .s 22, .s 22], [.s 23, .s 23, .s 23, .s 23], [.s 8, .s 8, .s 8, .s 8], [.s 11, .s 11, .s 11, .s 11], [.s 22, .s 22, .s 22, .s 22]], [.s 8 3, .s 8 3, .s 8 3, .s 8 3]⟩,
    ⟨-7, 2, 11, 24, [[.s 23, .s 23, .s 23, .s 23], [.s 9, .s 9, .s 9, .s 9], [.s 10, .s 10, .s 10, .s 10], [.s 22, .s 22, .s 22, .s 22], [.s 23, .s 23, .s 23, .s 23]], [.s 22 1, .s 22 1, .s 22 1, .s 22 1]⟩,
    ⟨-6, 2, 0, 18, [[.s 0, .s 0, .s 0, .s 0], [.s 1, .s 1, .s 1, .s 1], [.f ⟨26, 14, 0, 0, 1, 0, 0, 0, 0⟩, .s 14, .f ⟨26, 14, 0, 1, 2, 0, 0, 0, 0⟩, .s 14], [.g 25 0, .f ⟨25, 0, 1, 0, 1, 0, 0, 0, 0⟩, .s 0, .s 0]], [.f ⟨26, 14, 0, 0, 1, 0, 0, 0, 2⟩, .s 14 2, .f ⟨26, 14, 0, 1, 2, 0, 0, 0, 2⟩, .s 14 2]⟩,
    ⟨-6, 2, 1, 18, [[.s 1, .s 1, .s 1, .s 1], [.s 15, .s 15, .s 15, .s 15], [.g 25 0, .f ⟨25, 0, 1, 0, 1, 0, 0, 0, 0⟩, .s 0, .s 0], [.g 25 1, .f ⟨25, 1, 1, 0, 1, 0, 0, 0, 0⟩, .s 1, .s 1]], [.f ⟨25, 0, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨25, 0, 1, 0, 1, 0, 0, 0, 1⟩, .s 0 1, .s 0 1]⟩,
    ⟨-6, 2, 2, 27, [[.s 2, .s 2, .s 2, .s 2], [.s 16, .s 16, .s 16, .s 16], [.f ⟨9, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨9, 0, 1, 0, 2, 0, 0, 0, 0⟩, .s 12, .s 12], [.g 25 2, .f ⟨25, 2, 1, 0, 1, 0, 0, 0, 0⟩, .s 2, .s 2]], [.s 16 1, .s 16 1, .s 16 1, .s 16 1]⟩,
    ⟨-6, 2, 3, 19, [[.s 3, .s 3, .s 3, .s 3], [.s 13, .s 13, .s 13, .s 13], [.s 17, .s 17, .s 17, .s 17], [.g 25 3, .f ⟨25, 3, 1, 0, 1, 0, 0, 0, 0⟩, .s 3, .s 3]], [.s 13 1, .s 13 1, .s 13 1, .s 13 1]⟩,
    ⟨-6, 2, 4, 26, [[.s 4, .s 4, .s 4, .s 4], [.s 14, .s 14, .s 14, .s 14], [.s 18, .s 18, .s 18, .s 18], [.g 25 4, .f ⟨25, 4, 1, 0, 1, 0, 0, 0, 0⟩, .s 4, .s 4]], [.s 18 2, .s 18 2, .s 18 2, .s 18 2]⟩,
    ⟨-6, 2, 5, 20, [[.s 5, .s 5, .s 5, .s 5], [.s 15, .s 15, .s 15, .s 15], [.s 19, .s 19, .s 19, .s 19], [.g 25 5, .f ⟨25, 5, 1, 0, 1, 0, 0, 0, 0⟩, .s 5, .s 5]], [.s 15 2, .s 15 2, .s 15 2, .s 15 2]⟩,
    ⟨-6, 2, 6, 25, [[.s 6, .s 6, .s 6, .s 6], [.s 9, .s 9, .s 9, .s 9], [.s 16, .s 16, .s 16, .s 16], [.s 21, .s 21, .s 21, .s 21], [.g 25 6, .f ⟨25, 6, 1, 0, 1, 0, 0, 0, 0⟩, .s 6, .s 6]], [.s 21 1, .s 21 1, .s 21 1, .s 21 1]⟩,
    ⟨-6, 2, 7, 21, [[.s 7, .s 7, .s 7, .s 7], [.s 17, .s 17, .s 17, .s 17], [.s 20, .s 20, .s 20, .s 20], [.g 25 7, .f ⟨25, 7, 1, 0, 1, 0, 0, 0, 0⟩, .s 7, .s 7], [.g 25 8, .f ⟨25, 8, 1, 0, 1, 0, 0, 0, 0⟩, .s 8, .s 8]], [.s 17 2, .s 17 2, .s 17 2, .s 17 2]⟩,
    ⟨-6, 2, 8, 22, [[.s 7, .s 7, .s 7, .s 7], [.s 8, .s 8, .s 8, .s 8], [.s 19, .s 19, .s 19, .s 19], [.s 22, .s 22, .s 22, .s 22], [.g 25 8, .f ⟨25, 8, 1, 0, 1, 0, 0, 0, 0⟩, .s 8, .s 8]], [.s 19 2, .s 19 2, .s 19 2, .s 19 2]⟩,
    ⟨-6, 2, 9, 24, [[.s 9, .s 9, .s 9, .s 9], [.s 18, .s 18, .s 18, .s 18], [.s 23, .s 23, .s 23, .s 23], [.g 25 6, .f ⟨25, 6, 1, 0, 1, 0, 0, 0, 0⟩, .s 6, .s 6], [.g 25 9, .f ⟨25, 9, 1, 0, 1, 0, 0, 0, 0⟩, .s 9, .s 9]], [.s 23 1, .s 23 1, .s 23 1, .s 23 1]⟩,
    ⟨-6, 2, 10, 23, [[.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11], [.s 20, .s 20, .s 20, .s 20], [.s 23, .s 23, .s 23, .s 23], [.g 25 10, .f ⟨25, 10, 1, 0, 1, 0, 0, 0, 0⟩, .s 10, .s 10]], [.s 20 3, .s 20 3, .s 20 3, .s 20 3]⟩,
    ⟨-6, 2, 11, 23, [[.s 11, .s 11, .s 11, .s 11], [.s 21, .s 21, .s 21, .s 21], [.s 22, .s 22, .s 22, .s 22], [.g 25 10, .f ⟨25, 10, 1, 0, 1, 0, 0, 0, 0⟩, .s 10, .s 10], [.g 25 11, .f ⟨25, 11, 1, 0, 1, 0, 0, 0, 0⟩, .s 11, .s 11]], [.f ⟨25, 10, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨25, 10, 1, 0, 1, 0, 0, 0, 1⟩, .s 10 1, .s 10 1]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(-2, 2, 1), (0, -2, 1), (2, -2, -2), (0, 2, -2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-2, -1, 0, 22, [[.g 29 12], [.g 29 13], [.g 2 2], [.g 1 0]], [.f ⟨29, 13, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-2, -1, 1, 21, [[.g 29 13], [.s 3], [.g 1 0], [.g 1 1]], [.s 3 1]⟩,
    ⟨-2, -1, 2, 12, [[.g 29 14], [.s 4], [.g 10 12], [.g 1 2]], [.f ⟨10, 12, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-2, -1, 3, 20, [[.g 29 15], [.s 1], [.s 5], [.g 1 3]], [.s 5 1]⟩,
    ⟨-2, -1, 4, 13, [[.g 29 16], [.s 2], [.s 6], [.g 1 4]], [.s 2 1]⟩,
    ⟨-2, -1, 5, 19, [[.g 29 17], [.s 3], [.s 7], [.g 1 5]], [.s 7 1]⟩,
    ⟨-2, -1, 6, 14, [[.g 29 18], [.g 29 21], [.s 4], [.s 9], [.g 1 6]], [.s 4 2]⟩,
    ⟨-2, -1, 7, 18, [[.g 29 19], [.s 5], [.s 8], [.g 1 7], [.g 1 8]], [.s 8 2]⟩,
    ⟨-2, -1, 8, 17, [[.g 29 19], [.g 29 20], [.s 7], [.s 10], [.g 1 8]], [.s 10 2]⟩,
    ⟨-2, -1, 9, 14, [[.g 29 21], [.s 6], [.s 11], [.g 1 6], [.g 1 9]], [.f ⟨1, 6, 0, 0, 0, 0, 0, 0, 1⟩]⟩,
    ⟨-2, -1, 10, 16, [[.g 29 22], [.g 29 23], [.s 8], [.s 11], [.g 1 10]], [.s 11 2]⟩,
    ⟨-2, -1, 11, 15, [[.g 29 23], [.s 9], [.s 10], [.g 1 10], [.g 1 11]], [.s 9 2]⟩]⟩,
  ⟨1, -2, 0, 0, 0, [(-2, 2, 3), (0, -2, 1), (0, 2, -2)], -2, 2, 3, 4, 0, 0, 0, 0, 2, 0, 0, 0,
   [⟨-4, -1, 0, 24, [[.s 12, .s 12], [.s 13, .s 13], [.g 31 38, .f ⟨31, 38, 1, 0, 1, 0, 0, 0, 0⟩], [.s 12, .s 12]], [.s 13 2, .s 13 2]⟩,
    ⟨-4, -1, 1, 22, [[.s 13, .s 13], [.s 3, .s 3], [.s 12, .s 12], [.s 13, .s 13]], [.s 3 1, .s 3 1]⟩,
    ⟨-4, -1, 2, 14, [[.s 14, .s 14], [.s 4, .s 4], [.g 11 12, .f ⟨11, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.s 14, .s 14]], [.f ⟨11, 12, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨11, 12, 1, 0, 1, 0, 0, 0, 2⟩]⟩,
    ⟨-4, -1, 3, 21, [[.s 15, .s 15], [.s 1, .s 1], [.s 5, .s 5], [.s 15, .s 15]], [.s 5 1, .s 5 1]⟩,
    ⟨-4, -1, 4, 15, [[.s 16, .s 16], [.s 2, .s 2], [.s 6, .s 6], [.s 16, .s 16]], [.s 2 1, .s 2 1]⟩,
    ⟨-4, -1, 5, 20, [[.s 17, .s 17], [.s 3, .s 3], [.s 7, .s 7], [.s 17, .s 17]], [.s 7 1, .s 7 1]⟩,
    ⟨-4, -1, 6, 16, [[.s 18, .s 18], [.s 21, .s 21], [.s 4, .s 4], [.s 9, .s 9], [.s 18, .s 18]], [.s 4 2, .s 4 2]⟩,
    ⟨-4, -1, 7, 19, [[.s 19, .s 19], [.s 5, .s 5], [.s 8, .s 8], [.s 19, .s 19], [.s 20, .s 20]], [.s 19, .s 19]⟩,
    ⟨-4, -1, 8, 19, [[.s 19, .s 19], [.s 20, .s 20], [.s 7, .s 7], [.s 10, .s 10], [.s 20, .s 20]], [.s 10 2, .s 10 2]⟩,
    ⟨-4, -1, 9, 16, [[.s 21, .s 21], [.s 6, .s 6], [.s 11, .s 11], [.s 18, .s 18], [.s 21, .s 21]], [.s 18 1, .s 18 1]⟩,
    ⟨-4, -1, 10, 18, [[.s 22, .s 22], [.s 23, .s 23], [.s 8, .s 8], [.s 11, .s 11], [.s 22, .s 22]], [.s 11 2, .s 11 2]⟩,
    ⟨-4, -1, 11, 17, [[.s 23, .s 23], [.s 9, .s 9], [.s 10, .s 10], [.s 22, .s 22], [.s 23, .s 23]], [.s 9 2, .s 9 2]⟩,
    ⟨-3, -1, 0, 23, [[.s 0, .s 0], [.s 1, .s 1], [.g 30 14, .f ⟨31, 26, 1, 0, 0, 0, 0, 0, 0⟩], [.g 28 0, .s 0]], [.s 1 2, .s 1 2]⟩,
    ⟨-3, -1, 1, 21, [[.s 1, .s 1], [.s 15, .s 15], [.g 28 0, .s 0], [.g 28 1, .s 1]], [.s 15 1, .s 15 1]⟩,
    ⟨-3, -1, 2, 13, [[.s 2, .s 2], [.s 16, .s 16], [.g 11 0, .f ⟨11, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.g 28 2, .s 2]], [.f ⟨11, 0, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨11, 0, 1, 0, 1, 0, 0, 0, 2⟩]⟩,
    ⟨-3, -1, 3, 20, [[.s 3, .s 3], [.s 13, .s 13], [.s 17, .s 17], [.g 28 3, .s 3]], [.s 17 1, .s 17 1]⟩,
    ⟨-3, -1, 4, 14, [[.s 4, .s 4], [.s 14, .s 14], [.s 18, .s 18], [.g 28 4, .s 4]], [.s 14 1, .s 14 1]⟩,
    ⟨-3, -1, 5, 19, [[.s 5, .s 5], [.s 15, .s 15], [.s 19, .s 19], [.g 28 5, .s 5]], [.s 19 1, .s 19 1]⟩,
    ⟨-3, -1, 6, 15, [[.s 6, .s 6], [.s 9, .s 9], [.s 16, .s 16], [.s 21, .s 21], [.g 28 6, .s 6]], [.s 16 2, .s 16 2]⟩,
    ⟨-3, -1, 7, 18, [[.s 7, .s 7], [.s 17, .s 17], [.s 20, .s 20], [.g 28 7, .s 7], [.g 28 8, .s 8]], [.g 28 8, .s 7]⟩,
    ⟨-3, -1, 8, 18, [[.s 7, .s 7], [.s 8, .s 8], [.s 19, .s 19], [.s 22, .s 22], [.g 28 8, .s 8]], [.s 22 2, .s 22 2]⟩,
    ⟨-3, -1, 9, 15, [[.s 9, .s 9], [.s 18, .s 18], [.s 23, .s 23], [.g 28 6, .s 6], [.g 28 9, .s 9]], [.f ⟨28, 6, 0, 0, 0, 0, 0, 0, 1⟩, .s 6 1]⟩,
    ⟨-3, -1, 10, 17, [[.s 10, .s 10], [.s 11, .s 11], [.s 20, .s 20], [.s 23, .s 23], [.g 28 10, .s 10]], [.s 23 2, .s 23 2]⟩,
    ⟨-3, -1, 11, 16, [[.s 11, .s 11], [.s 21, .s 21], [.s 22, .s 22], [.g 28 10, .s 10], [.g 28 11, .s 11]], [.s 21 2, .s 21 2]⟩]⟩,
  ⟨1, -2, -2, 0, 0, [(0, -2, 3), (-2, 2, 1), (2, -2, -2)], 0, -2, 3, 4, 0, 0, 0, 0, 24, 0, 0, 0,
   [⟨-4, -3, 0, 46, [[.g 31 12, .f ⟨31, 12, 0, 0, 0, 1, 0, 1, 0⟩], [.g 31 13, .f ⟨31, 13, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨2, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨2, 2, 1, 0, 2, 0, 0, 0, 0⟩], [.g 2 12, .f ⟨2, 12, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨31, 13, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨31, 13, 0, 0, 0, 1, 0, 1, 2⟩]⟩,
    ⟨-4, -3, 1, 45, [[.g 31 13, .f ⟨31, 13, 0, 0, 0, 1, 0, 1, 0⟩], [.s 3, .s 3], [.g 2 12, .f ⟨2, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.g 2 13, .f ⟨2, 13, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 3 1, .s 3 1]⟩,
    ⟨-4, -3, 2, 36, [[.g 31 14, .f ⟨31, 14, 0, 0, 0, 1, 0, 1, 0⟩], [.s 4, .s 4], [.g 31 36, .f ⟨31, 36, 0, 0, 0, 1, 0, 1, 0⟩], [.g 2 14, .f ⟨2, 14, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨31, 36, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨31, 36, 0, 0, 0, 1, 0, 1, 2⟩]⟩,
    ⟨-4, -3, 3, 44, [[.g 31 15, .f ⟨31, 15, 0, 0, 0, 1, 0, 1, 0⟩], [.s 1, .s 1], [.s 5, .s 5], [.g 2 15, .f ⟨2, 15, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 5 1, .s 5 1]⟩,
    ⟨-4, -3, 4, 37, [[.g 31 16, .f ⟨31, 16, 0, 0, 0, 1, 0, 1, 0⟩], [.s 2, .s 2], [.s 6, .s 6], [.g 2 16, .f ⟨2, 16, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 2 1, .s 2 1]⟩,
    ⟨-4, -3, 5, 43, [[.g 31 17, .f ⟨31, 17, 0, 0, 0, 1, 0, 1, 0⟩], [.s 3, .s 3], [.s 7, .s 7], [.g 2 17, .f ⟨2, 17, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 7 1, .s 7 1]⟩,
    ⟨-4, -3, 6, 38, [[.g 31 18, .f ⟨31, 18, 0, 0, 0, 1, 0, 1, 0⟩], [.g 31 21, .f ⟨31, 21, 0, 0, 0, 1, 0, 1, 0⟩], [.s 4, .s 4], [.s 9, .s 9], [.g 2 18, .f ⟨2, 18, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 4 2, .s 4 2]⟩,
    ⟨-4, -3, 7, 42, [[.g 31 19, .f ⟨31, 19, 0, 0, 0, 1, 0, 1, 0⟩], [.s 5, .s 5], [.s 8, .s 8], [.g 2 19, .f ⟨2, 19, 1, 0, 1, 0, 0, 0, 0⟩], [.g 2 20, .f ⟨2, 20, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 8 2, .s 8 2]⟩,
    ⟨-4, -3, 8, 41, [[.g 31 19, .f ⟨31, 19, 0, 0, 0, 1, 0, 1, 0⟩], [.g 31 20, .f ⟨31, 20, 0, 0, 0, 1, 0, 1, 0⟩], [.s 7, .s 7], [.s 10, .s 10], [.g 2 20, .f ⟨2, 20, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 10 2, .s 10 2]⟩,
    ⟨-4, -3, 9, 38, [[.g 31 21, .f ⟨31, 21, 0, 0, 0, 1, 0, 1, 0⟩], [.s 6, .s 6], [.s 11, .s 11], [.g 2 18, .f ⟨2, 18, 1, 0, 1, 0, 0, 0, 0⟩], [.g 2 21, .f ⟨2, 21, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨2, 18, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨2, 18, 1, 0, 1, 0, 0, 0, 1⟩]⟩,
    ⟨-4, -3, 10, 40, [[.g 31 22, .f ⟨31, 22, 0, 0, 0, 1, 0, 1, 0⟩], [.g 31 23, .f ⟨31, 23, 0, 0, 0, 1, 0, 1, 0⟩], [.s 8, .s 8], [.s 11, .s 11], [.g 2 22, .f ⟨2, 22, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 11 2, .s 11 2]⟩,
    ⟨-4, -3, 11, 39, [[.g 31 23, .f ⟨31, 23, 0, 0, 0, 1, 0, 1, 0⟩], [.s 9, .s 9], [.s 10, .s 10], [.g 2 22, .f ⟨2, 22, 1, 0, 1, 0, 0, 0, 0⟩], [.g 2 23, .f ⟨2, 23, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 9 2, .s 9 2]⟩,
    ⟨-3, -2, 0, 34, [[.g 31 36, .f ⟨31, 36, 0, 0, 0, 1, 0, 1, 0⟩], [.g 31 37, .f ⟨31, 37, 0, 0, 0, 1, 0, 1, 0⟩], [.g 2 14, .f ⟨2, 14, 1, 0, 1, 0, 0, 0, 0⟩], [.g 2 0, .f ⟨2, 0, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨31, 37, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨31, 37, 0, 0, 0, 1, 0, 1, 2⟩]⟩,
    ⟨-3, -2, 1, 33, [[.g 31 37, .f ⟨31, 37, 0, 0, 0, 1, 0, 1, 0⟩], [.s 15, .s 15], [.g 2 0, .f ⟨2, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.g 2 1, .f ⟨2, 1, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 15 1, .s 15 1]⟩,
    ⟨-3, -2, 2, 24, [[.g 31 38, .f ⟨31, 38, 0, 0, 0, 1, 0, 1, 0⟩], [.s 16, .s 16], [.g 29 12, .f ⟨31, 12, 0, 0, 0, 1, 0, 0, 0⟩], [.g 2 2, .f ⟨2, 2, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨29, 12, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨31, 12, 0, 0, 0, 1, 0, 0, 2⟩]⟩,
    ⟨-3, -2, 3, 32, [[.g 31 39, .f ⟨31, 39, 0, 0, 0, 1, 0, 1, 0⟩], [.s 13, .s 13], [.s 17, .s 17], [.g 2 3, .f ⟨2, 3, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 17 1, .s 17 1]⟩,
    ⟨-3, -2, 4, 25, [[.g 31 40, .f ⟨31, 40, 0, 0, 0, 1, 0, 1, 0⟩], [.s 14, .s 14], [.s 18, .s 18], [.g 2 4, .f ⟨2, 4, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 14 1, .s 14 1]⟩,
    ⟨-3, -2, 5, 31, [[.g 31 41, .f ⟨31, 41, 0, 0, 0, 1, 0, 1, 0⟩], [.s 15, .s 15], [.s 19, .s 19], [.g 2 5, .f ⟨2, 5, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 19 1, .s 19 1]⟩,
    ⟨-3, -2, 6, 26, [[.g 31 42, .f ⟨31, 42, 0, 0, 0, 1, 0, 1, 0⟩], [.g 31 45, .f ⟨31, 45, 0, 0, 0, 1, 0, 1, 0⟩], [.s 16, .s 16], [.s 21, .s 21], [.g 2 6, .f ⟨2, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 16 2, .s 16 2]⟩,
    ⟨-3, -2, 7, 30, [[.g 31 43, .f ⟨31, 43, 0, 0, 0, 1, 0, 1, 0⟩], [.s 17, .s 17], [.s 20, .s 20], [.g 2 7, .f ⟨2, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.g 2 8, .f ⟨2, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 20 2, .s 20 2]⟩,
    ⟨-3, -2, 8, 29, [[.g 31 43, .f ⟨31, 43, 0, 0, 0, 1, 0, 1, 0⟩], [.g 31 44, .f ⟨31, 44, 0, 0, 0, 1, 0, 1, 0⟩], [.s 19, .s 19], [.s 22, .s 22], [.g 2 8, .f ⟨2, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 22 2, .s 22 2]⟩,
    ⟨-3, -2, 9, 26, [[.g 31 45, .f ⟨31, 45, 0, 0, 0, 1, 0, 1, 0⟩], [.s 18, .s 18], [.s 23, .s 23], [.g 2 6, .f ⟨2, 6, 1, 0, 1, 0, 0, 0, 0⟩], [.g 2 9, .f ⟨2, 9, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨2, 6, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨2, 6, 1, 0, 1, 0, 0, 0, 1⟩]⟩,
    ⟨-3, -2, 10, 28, [[.g 31 46, .f ⟨31, 46, 0, 0, 0, 1, 0, 1, 0⟩], [.g 31 47, .f ⟨31, 47, 0, 0, 0, 1, 0, 1, 0⟩], [.s 20, .s 20], [.s 23, .s 23], [.g 2 10, .f ⟨2, 10, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 23 2, .s 23 2]⟩,
    ⟨-3, -2, 11, 27, [[.g 31 47, .f ⟨31, 47, 0, 0, 0, 1, 0, 1, 0⟩], [.s 21, .s 21], [.s 22, .s 22], [.g 2 10, .f ⟨2, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.g 2 11, .f ⟨2, 11, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 21 2, .s 21 2]⟩]⟩,
  ⟨2, -2, 0, -2, -2, [(-2, 2, 3), (0, -2, 3)], -2, 2, 3, 4, 0, -2, 3, 4, 2, 24, 12, 1,
   [⟨-6, -3, 0, 48, [[.s 12, .s 12, .s 12, .s 12], [.s 13, .s 13, .s 13, .s 13], [.s 38, .s 38, .s 38, .s 38], [.s 12, .s 12, .s 12, .s 12]], [.s 13 2, .s 13 2, .s 13 2, .s 13 2]⟩,
    ⟨-6, -3, 1, 46, [[.s 13, .s 13, .s 13, .s 13], [.s 3, .s 3, .s 3, .s 3], [.s 12, .s 12, .s 12, .s 12], [.s 13, .s 13, .s 13, .s 13]], [.s 3 1, .s 3 1, .s 3 1, .s 3 1]⟩,
    ⟨-6, -3, 2, 38, [[.s 14, .s 14, .s 14, .s 14], [.s 4, .s 4, .s 4, .s 4], [.s 36, .s 36, .s 36, .s 36], [.s 14, .s 14, .s 14, .s 14]], [.s 36 2, .s 36 2, .s 36 2, .s 36 2]⟩,
    ⟨-6, -3, 3, 45, [[.s 15, .s 15, .s 15, .s 15], [.s 1, .s 1, .s 1, .s 1], [.s 5, .s 5, .s 5, .s 5], [.s 15, .s 15, .s 15, .s 15]], [.s 5 1, .s 5 1, .s 5 1, .s 5 1]⟩,
    ⟨-6, -3, 4, 39, [[.s 16, .s 16, .s 16, .s 16], [.s 2, .s 2, .s 2, .s 2], [.s 6, .s 6, .s 6, .s 6], [.s 16, .s 16, .s 16, .s 16]], [.s 2 1, .s 2 1, .s 2 1, .s 2 1]⟩,
    ⟨-6, -3, 5, 44, [[.s 17, .s 17, .s 17, .s 17], [.s 3, .s 3, .s 3, .s 3], [.s 7, .s 7, .s 7, .s 7], [.s 17, .s 17, .s 17, .s 17]], [.s 7 1, .s 7 1, .s 7 1, .s 7 1]⟩,
    ⟨-6, -3, 6, 40, [[.s 18, .s 18, .s 18, .s 18], [.s 21, .s 21, .s 21, .s 21], [.s 4, .s 4, .s 4, .s 4], [.s 9, .s 9, .s 9, .s 9], [.s 18, .s 18, .s 18, .s 18]], [.s 4 2, .s 4 2, .s 4 2, .s 4 2]⟩,
    ⟨-6, -3, 7, 43, [[.s 19, .s 19, .s 19, .s 19], [.s 5, .s 5, .s 5, .s 5], [.s 8, .s 8, .s 8, .s 8], [.s 19, .s 19, .s 19, .s 19], [.s 20, .s 20, .s 20, .s 20]], [.s 19, .s 19, .s 19, .s 19]⟩,
    ⟨-6, -3, 8, 43, [[.s 19, .s 19, .s 19, .s 19], [.s 20, .s 20, .s 20, .s 20], [.s 7, .s 7, .s 7, .s 7], [.s 10, .s 10, .s 10, .s 10], [.s 20, .s 20, .s 20, .s 20]], [.s 10 2, .s 10 2, .s 10 2, .s 10 2]⟩,
    ⟨-6, -3, 9, 40, [[.s 21, .s 21, .s 21, .s 21], [.s 6, .s 6, .s 6, .s 6], [.s 11, .s 11, .s 11, .s 11], [.s 18, .s 18, .s 18, .s 18], [.s 21, .s 21, .s 21, .s 21]], [.s 18 1, .s 18 1, .s 18 1, .s 18 1]⟩,
    ⟨-6, -3, 10, 42, [[.s 22, .s 22, .s 22, .s 22], [.s 23, .s 23, .s 23, .s 23], [.s 8, .s 8, .s 8, .s 8], [.s 11, .s 11, .s 11, .s 11], [.s 22, .s 22, .s 22, .s 22]], [.s 11 2, .s 11 2, .s 11 2, .s 11 2]⟩,
    ⟨-6, -3, 11, 41, [[.s 23, .s 23, .s 23, .s 23], [.s 9, .s 9, .s 9, .s 9], [.s 10, .s 10, .s 10, .s 10], [.s 22, .s 22, .s 22, .s 22], [.s 23, .s 23, .s 23, .s 23]], [.s 9 2, .s 9 2, .s 9 2, .s 9 2]⟩,
    ⟨-5, -3, 0, 47, [[.s 0, .s 0, .s 0, .s 0], [.s 1, .s 1, .s 1, .s 1], [.f ⟨30, 14, 0, 0, 1, 0, 0, 0, 0⟩, .s 26, .f ⟨30, 14, 0, 1, 2, 0, 0, 0, 0⟩, .s 26], [.g 30 0, .s 0, .f ⟨30, 0, 0, 1, 1, 0, 0, 0, 0⟩, .s 0]], [.s 1 2, .s 1 2, .s 1 2, .s 1 2]⟩,
    ⟨-5, -3, 1, 45, [[.s 1, .s 1, .s 1, .s 1], [.s 15, .s 15, .s 15, .s 15], [.g 30 0, .s 0, .f ⟨30, 0, 0, 1, 1, 0, 0, 0, 0⟩, .s 0], [.g 30 1, .s 1, .f ⟨30, 1, 0, 1, 1, 0, 0, 0, 0⟩, .s 1]], [.s 15 1, .s 15 1, .s 15 1, .s 15 1]⟩,
    ⟨-5, -3, 2, 37, [[.s 2, .s 2, .s 2, .s 2], [.s 16, .s 16, .s 16, .s 16], [.s 24, .s 24, .s 24, .s 24], [.g 30 2, .s 2, .f ⟨30, 2, 0, 1, 1, 0, 0, 0, 0⟩, .s 2]], [.s 24 2, .s 24 2, .s 24 2, .s 24 2]⟩,
    ⟨-5, -3, 3, 44, [[.s 3, .s 3, .s 3, .s 3], [.s 13, .s 13, .s 13, .s 13], [.s 17, .s 17, .s 17, .s 17], [.g 30 3, .s 3, .f ⟨30, 3, 0, 1, 1, 0, 0, 0, 0⟩, .s 3]], [.s 17 1, .s 17 1, .s 17 1, .s 17 1]⟩,
    ⟨-5, -3, 4, 38, [[.s 4, .s 4, .s 4, .s 4], [.s 14, .s 14, .s 14, .s 14], [.s 18, .s 18, .s 18, .s 18], [.g 30 4, .s 4, .f ⟨30, 4, 0, 1, 1, 0, 0, 0, 0⟩, .s 4]], [.s 14 1, .s 14 1, .s 14 1, .s 14 1]⟩,
    ⟨-5, -3, 5, 43, [[.s 5, .s 5, .s 5, .s 5], [.s 15, .s 15, .s 15, .s 15], [.s 19, .s 19, .s 19, .s 19], [.g 30 5, .s 5, .f ⟨30, 5, 0, 1, 1, 0, 0, 0, 0⟩, .s 5]], [.s 19 1, .s 19 1, .s 19 1, .s 19 1]⟩,
    ⟨-5, -3, 6, 39, [[.s 6, .s 6, .s 6, .s 6], [.s 9, .s 9, .s 9, .s 9], [.s 16, .s 16, .s 16, .s 16], [.s 21, .s 21, .s 21, .s 21], [.g 30 6, .s 6, .f ⟨30, 6, 0, 1, 1, 0, 0, 0, 0⟩, .s 6]], [.s 16 2, .s 16 2, .s 16 2, .s 16 2]⟩,
    ⟨-5, -3, 7, 42, [[.s 7, .s 7, .s 7, .s 7], [.s 17, .s 17, .s 17, .s 17], [.s 20, .s 20, .s 20, .s 20], [.g 30 7, .s 7, .f ⟨30, 7, 0, 1, 1, 0, 0, 0, 0⟩, .s 7], [.g 30 8, .s 8, .f ⟨30, 8, 0, 1, 1, 0, 0, 0, 0⟩, .s 8]], [.g 30 8, .s 7, .f ⟨30, 8, 0, 1, 1, 0, 0, 0, 0⟩, .s 7]⟩,
    ⟨-5, -3, 8, 42, [[.s 7, .s 7, .s 7, .s 7], [.s 8, .s 8, .s 8, .s 8], [.s 19, .s 19, .s 19, .s 19], [.s 22, .s 22, .s 22, .s 22], [.g 30 8, .s 8, .f ⟨30, 8, 0, 1, 1, 0, 0, 0, 0⟩, .s 8]], [.s 22 2, .s 22 2, .s 22 2, .s 22 2]⟩,
    ⟨-5, -3, 9, 39, [[.s 9, .s 9, .s 9, .s 9], [.s 18, .s 18, .s 18, .s 18], [.s 23, .s 23, .s 23, .s 23], [.g 30 6, .s 6, .f ⟨30, 6, 0, 1, 1, 0, 0, 0, 0⟩, .s 6], [.g 30 9, .s 9, .f ⟨30, 9, 0, 1, 1, 0, 0, 0, 0⟩, .s 9]], [.f ⟨30, 6, 0, 0, 0, 0, 0, 0, 1⟩, .s 6 1, .f ⟨30, 6, 0, 1, 1, 0, 0, 0, 1⟩, .s 6 1]⟩,
    ⟨-5, -3, 10, 41, [[.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11], [.s 20, .s 20, .s 20, .s 20], [.s 23, .s 23, .s 23, .s 23], [.g 30 10, .s 10, .f ⟨30, 10, 0, 1, 1, 0, 0, 0, 0⟩, .s 10]], [.s 23 2, .s 23 2, .s 23 2, .s 23 2]⟩,
    ⟨-5, -3, 11, 40, [[.s 11, .s 11, .s 11, .s 11], [.s 21, .s 21, .s 21, .s 21], [.s 22, .s 22, .s 22, .s 22], [.g 30 10, .s 10, .f ⟨30, 10, 0, 1, 1, 0, 0, 0, 0⟩, .s 10], [.g 30 11, .s 11, .f ⟨30, 11, 0, 1, 1, 0, 0, 0, 0⟩, .s 11]], [.s 21 2, .s 21 2, .s 21 2, .s 21 2]⟩,
    ⟨-5, -2, 0, 36, [[.s 36, .s 36, .s 36, .s 36], [.s 37, .s 37, .s 37, .s 37], [.s 14, .s 14, .s 14, .s 14], [.s 36, .s 36, .s 36, .s 36]], [.s 37 2, .s 37 2, .s 37 2, .s 37 2]⟩,
    ⟨-5, -2, 1, 34, [[.s 37, .s 37, .s 37, .s 37], [.s 27, .s 27, .s 27, .s 27], [.s 36, .s 36, .s 36, .s 36], [.s 37, .s 37, .s 37, .s 37]], [.s 27 1, .s 27 1, .s 27 1, .s 27 1]⟩,
    ⟨-5, -2, 2, 26, [[.s 38, .s 38, .s 38, .s 38], [.s 28, .s 28, .s 28, .s 28], [.f ⟨29, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨29, 12, 1, 0, 2, 0, 0, 0, 0⟩, .s 12, .s 12], [.s 38, .s 38, .s 38, .s 38]], [.f ⟨29, 12, 0, 0, 1, 0, 0, 0, 2⟩, .f ⟨29, 12, 1, 0, 2, 0, 0, 0, 2⟩, .s 12 2, .s 12 2]⟩,
    ⟨-5, -2, 3, 33, [[.s 39, .s 39, .s 39, .s 39], [.s 25, .s 25, .s 25, .s 25], [.s 29, .s 29, .s 29, .s 29], [.s 39, .s 39, .s 39, .s 39]], [.s 29 1, .s 29 1, .s 29 1, .s 29 1]⟩,
    ⟨-5, -2, 4, 27, [[.s 40, .s 40, .s 40, .s 40], [.s 26, .s 26, .s 26, .s 26], [.s 30, .s 30, .s 30, .s 30], [.s 40, .s 40, .s 40, .s 40]], [.s 26 1, .s 26 1, .s 26 1, .s 26 1]⟩,
    ⟨-5, -2, 5, 32, [[.s 41, .s 41, .s 41, .s 41], [.s 27, .s 27, .s 27, .s 27], [.s 31, .s 31, .s 31, .s 31], [.s 41, .s 41, .s 41, .s 41]], [.s 31 1, .s 31 1, .s 31 1, .s 31 1]⟩,
    ⟨-5, -2, 6, 28, [[.s 42, .s 42, .s 42, .s 42], [.s 45, .s 45, .s 45, .s 45], [.s 28, .s 28, .s 28, .s 28], [.s 33, .s 33, .s 33, .s 33], [.s 42, .s 42, .s 42, .s 42]], [.s 28 2, .s 28 2, .s 28 2, .s 28 2]⟩,
    ⟨-5, -2, 7, 31, [[.s 43, .s 43, .s 43, .s 43], [.s 29, .s 29, .s 29, .s 29], [.s 32, .s 32, .s 32, .s 32], [.s 43, .s 43, .s 43, .s 43], [.s 44, .s 44, .s 44, .s 44]], [.s 43, .s 43, .s 43, .s 43]⟩,
    ⟨-5, -2, 8, 31, [[.s 43, .s 43, .s 43, .s 43], [.s 44, .s 44, .s 44, .s 44], [.s 31, .s 31, .s 31, .s 31], [.s 34, .s 34, .s 34, .s 34], [.s 44, .s 44, .s 44, .s 44]], [.s 34 2, .s 34 2, .s 34 2, .s 34 2]⟩,
    ⟨-5, -2, 9, 28, [[.s 45, .s 45, .s 45, .s 45], [.s 30, .s 30, .s 30, .s 30], [.s 35, .s 35, .s 35, .s 35], [.s 42, .s 42, .s 42, .s 42], [.s 45, .s 45, .s 45, .s 45]], [.s 42 1, .s 42 1, .s 42 1, .s 42 1]⟩,
    ⟨-5, -2, 10, 30, [[.s 46, .s 46, .s 46, .s 46], [.s 47, .s 47, .s 47, .s 47], [.s 32, .s 32, .s 32, .s 32], [.s 35, .s 35, .s 35, .s 35], [.s 46, .s 46, .s 46, .s 46]], [.s 35 2, .s 35 2, .s 35 2, .s 35 2]⟩,
    ⟨-5, -2, 11, 29, [[.s 47, .s 47, .s 47, .s 47], [.s 33, .s 33, .s 33, .s 33], [.s 34, .s 34, .s 34, .s 34], [.s 46, .s 46, .s 46, .s 46], [.s 47, .s 47, .s 47, .s 47]], [.s 33 2, .s 33 2, .s 33 2, .s 33 2]⟩,
    ⟨-4, -2, 0, 35, [[.s 24, .s 24, .s 24, .s 24], [.s 25, .s 25, .s 25, .s 25], [.g 30 2, .s 2, .f ⟨30, 2, 0, 1, 1, 0, 0, 0, 0⟩, .s 2], [.g 30 12, .s 24, .f ⟨30, 12, 0, 1, 1, 0, 0, 0, 0⟩, .s 24]], [.s 25 2, .s 25 2, .s 25 2, .s 25 2]⟩,
    ⟨-4, -2, 1, 33, [[.s 25, .s 25, .s 25, .s 25], [.s 39, .s 39, .s 39, .s 39], [.g 30 12, .s 24, .f ⟨30, 12, 0, 1, 1, 0, 0, 0, 0⟩, .s 24], [.g 30 13, .s 25, .f ⟨30, 13, 0, 1, 1, 0, 0, 0, 0⟩, .s 25]], [.s 39 1, .s 39 1, .s 39 1, .s 39 1]⟩,
    ⟨-4, -2, 2, 25, [[.s 26, .s 26, .s 26, .s 26], [.s 40, .s 40, .s 40, .s 40], [.g 29 0, .f ⟨29, 0, 1, 0, 1, 0, 0, 0, 0⟩, .s 0, .s 0], [.g 30 14, .s 26, .f ⟨30, 14, 0, 1, 1, 0, 0, 0, 0⟩, .s 26]], [.f ⟨29, 0, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨29, 0, 1, 0, 1, 0, 0, 0, 2⟩, .s 0 2, .s 0 2]⟩,
    ⟨-4, -2, 3, 32, [[.s 27, .s 27, .s 27, .s 27], [.s 37, .s 37, .s 37, .s 37], [.s 41, .s 41, .s 41, .s 41], [.g 30 15, .s 27, .f ⟨30, 15, 0, 1, 1, 0, 0, 0, 0⟩, .s 27]], [.s 41 1, .s 41 1, .s 41 1, .s 41 1]⟩,
    ⟨-4, -2, 4, 26, [[.s 28, .s 28, .s 28, .s 28], [.s 38, .s 38, .s 38, .s 38], [.s 42, .s 42, .s 42, .s 42], [.g 30 16, .s 28, .f ⟨30, 16, 0, 1, 1, 0, 0, 0, 0⟩, .s 28]], [.s 38 1, .s 38 1, .s 38 1, .s 38 1]⟩,
    ⟨-4, -2, 5, 31, [[.s 29, .s 29, .s 29, .s 29], [.s 39, .s 39, .s 39, .s 39], [.s 43, .s 43, .s 43, .s 43], [.g 30 17, .s 29, .f ⟨30, 17, 0, 1, 1, 0, 0, 0, 0⟩, .s 29]], [.s 43 1, .s 43 1, .s 43 1, .s 43 1]⟩,
    ⟨-4, -2, 6, 27, [[.s 30, .s 30, .s 30, .s 30], [.s 33, .s 33, .s 33, .s 33], [.s 40, .s 40, .s 40, .s 40], [.s 45, .s 45, .s 45, .s 45], [.g 30 18, .s 30, .f ⟨30, 18, 0, 1, 1, 0, 0, 0, 0⟩, .s 30]], [.s 40 2, .s 40 2, .s 40 2, .s 40 2]⟩,
    ⟨-4, -2, 7, 30, [[.s 31, .s 31, .s 31, .s 31], [.s 41, .s 41, .s 41, .s 41], [.s 44, .s 44, .s 44, .s 44], [.g 30 19, .s 31, .f ⟨30, 19, 0, 1, 1, 0, 0, 0, 0⟩, .s 31], [.g 30 20, .s 32, .f ⟨30, 20, 0, 1, 1, 0, 0, 0, 0⟩, .s 32]], [.g 30 20, .s 31, .f ⟨30, 20, 0, 1, 1, 0, 0, 0, 0⟩, .s 31]⟩,
    ⟨-4, -2, 8, 30, [[.s 31, .s 31, .s 31, .s 31], [.s 32, .s 32, .s 32, .s 32], [.s 43, .s 43, .s 43, .s 43], [.s 46, .s 46, .s 46, .s 46], [.g 30 20, .s 32, .f ⟨30, 20, 0, 1, 1, 0, 0, 0, 0⟩, .s 32]], [.s 46 2, .s 46 2, .s 46 2, .s 46 2]⟩,
    ⟨-4, -2, 9, 27, [[.s 33, .s 33, .s 33, .s 33], [.s 42, .s 42, .s 42, .s 42], [.s 47, .s 47, .s 47, .s 47], [.g 30 18, .s 30, .f ⟨30, 18, 0, 1, 1, 0, 0, 0, 0⟩, .s 30], [.g 30 21, .s 33, .f ⟨30, 21, 0, 1, 1, 0, 0, 0, 0⟩, .s 33]], [.f ⟨30, 18, 0, 0, 0, 0, 0, 0, 1⟩, .s 30 1, .f ⟨30, 18, 0, 1, 1, 0, 0, 0, 1⟩, .s 30 1]⟩,
    ⟨-4, -2, 10, 29, [[.s 34, .s 34, .s 34, .s 34], [.s 35, .s 35, .s 35, .s 35], [.s 44, .s 44, .s 44, .s 44], [.s 47, .s 47, .s 47, .s 47], [.g 30 22, .s 34, .f ⟨30, 22, 0, 1, 1, 0, 0, 0, 0⟩, .s 34]], [.s 47 2, .s 47 2, .s 47 2, .s 47 2]⟩,
    ⟨-4, -2, 11, 28, [[.s 35, .s 35, .s 35, .s 35], [.s 45, .s 45, .s 45, .s 45], [.s 46, .s 46, .s 46, .s 46], [.g 30 22, .s 34, .f ⟨30, 22, 0, 1, 1, 0, 0, 0, 0⟩, .s 34], [.g 30 23, .s 35, .f ⟨30, 23, 0, 1, 1, 0, 0, 0, 0⟩, .s 35]], [.s 45 2, .s 45 2, .s 45 2, .s 45 2]⟩]⟩]

set_option maxRecDepth 100000 in
def F := false
def T := true
def certsData : List (List (List (Bool × ℕ × ℕ))) := [
  [[], [(F, 0, 1), (F, 2, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 1), (T, 2, 1)], [(F, 1, 2), (F, 2, 1), (T, 2, 1)], [(F, 1, 2), (F, 2, 1), (T, 2, 1)], [(F, 1, 1), (T, 2, 1)], [(F, 1, 1), (T, 2, 1)], [(F, 1, 1), (F, 3, 1), (T, 2, 1)], [(F, 0, 2), (F, 3, 1), (T, 2, 1)], [(F, 0, 2), (F, 3, 1), (T, 2, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 0, 2), (F, 2, 4), (T, 0, 1)], [(F, 0, 2), (F, 2, 4), (T, 1, 1)], [(F, 0, 2), (F, 2, 4), (T, 0, 1)], [(F, 2, 2), (T, 0, 1)], [(F, 2, 2), (T, 0, 1)], [(F, 2, 2), (T, 1, 1)], [(F, 2, 2), (T, 0, 1)], [(F, 3, 2), (T, 1, 1)], [(F, 0, 1), (F, 3, 1), (T, 1, 1)], [(F, 0, 1), (F, 3, 1), (T, 1, 1)], [(F, 0, 1), (F, 3, 1), (T, 0, 1)], [(F, 0, 1), (F, 3, 1), (T, 1, 1)], [(F, 3, 2), (T, 0, 1)], [(F, 3, 2), (T, 0, 1)], [(F, 3, 2), (T, 1, 1)], [(F, 3, 2), (T, 0, 1)], [(F, 2, 2), (T, 1, 1)], [(F, 2, 2), (T, 1, 1)], [(F, 2, 2), (T, 0, 1)], [(F, 2, 2), (T, 1, 1)]],
  [[(F, 0, 1), (F, 2, 1), (T, 2, 2)], [], [(F, 3, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 3), (T, 0, 2)], [(F, 0, 1), (F, 2, 3), (T, 0, 2)], [(F, 0, 1), (F, 2, 1), (T, 0, 2)], [(F, 0, 1), (F, 2, 1), (T, 0, 2)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 3), (T, 1, 2)], [(F, 0, 1), (F, 2, 3), (T, 1, 2)], [(F, 0, 1), (F, 2, 1), (T, 1, 2)], [(F, 0, 1), (F, 2, 1), (T, 1, 2)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 0, 1), (F, 2, 3), (T, 1, 1)], [(F, 0, 1), (F, 2, 3), (T, 1, 1)], [(F, 0, 1), (F, 2, 3), (T, 0, 1)], [(F, 0, 1), (F, 2, 3), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (F, 2, 1), (T, 0, 1)], [(F, 0, 1), (F, 2, 1), (T, 0, 1)], [(F, 0, 1), (F, 2, 1), (T, 1, 1)], [(F, 0, 1), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)]],
  [[(F, 0, 1), (F, 2, 1), (T, 2, 2)], [(F, 2, 1), (T, 3, 1)], [], [(F, 0, 1), (F, 2, 3), (T, 0, 2)], [(F, 0, 1), (F, 2, 3), (T, 0, 2)], [(F, 0, 1), (F, 2, 1), (T, 0, 2)], [(F, 0, 1), (F, 2, 1), (T, 0, 2)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 3), (T, 1, 2)], [(F, 0, 1), (F, 2, 3), (T, 1, 2)], [(F, 0, 1), (F, 2, 1), (T, 1, 2)], [(F, 0, 1), (F, 2, 1), (T, 1, 2)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 0, 1), (F, 2, 3), (T, 1, 1)], [(F, 0, 1), (F, 2, 3), (T, 1, 1)], [(F, 0, 1), (F, 2, 3), (T, 0, 1)], [(F, 0, 1), (F, 2, 3), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (F, 2, 1), (T, 0, 1)], [(F, 0, 1), (F, 2, 1), (T, 0, 1)], [(F, 0, 1), (F, 2, 1), (T, 1, 1)], [(F, 0, 1), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)]],
  [[(F, 0, 1), (F, 2, 2), (T, 1, 5)], [(F, 0, 3), (F, 2, 1), (T, 2, 5)], [(F, 0, 3), (F, 2, 1), (T, 2, 5)], [], [(F, 3, 1), (T, 2, 1)], [(F, 1, 2), (F, 2, 1), (T, 0, 5)], [(F, 1, 2), (F, 2, 1), (T, 0, 5)], [(F, 1, 1), (F, 2, 3), (T, 0, 5)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 2), (T, 2, 5)], [(F, 0, 1), (F, 2, 2), (T, 2, 5)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 4), (F, 2, 2), (T, 1, 5)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (T, 0, 1), (T, 1, 3)], [(F, 0, 2), (T, 0, 1), (T, 1, 3)], [(F, 0, 4), (F, 3, 2), (T, 0, 5)], [(F, 0, 4), (F, 3, 2), (T, 1, 5)]],
  [[(F, 0, 1), (F, 2, 2), (T, 1, 5)], [(F, 0, 3), (F, 2, 1), (T, 2, 5)], [(F, 0, 3), (F, 2, 1), (T, 2, 5)], [(F, 2, 1), (T, 3, 1)], [], [(F, 0, 1), (F, 2, 2), (T, 3, 5)], [(F, 1, 2), (F, 2, 1), (T, 0, 5)], [(F, 1, 1), (F, 2, 3), (T, 0, 5)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 2), (T, 2, 5)], [(F, 0, 1), (F, 2, 2), (T, 2, 5)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 4), (F, 2, 2), (T, 1, 5)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (T, 0, 1), (T, 1, 3)], [(F, 0, 2), (T, 0, 1), (T, 1, 3)], [(F, 0, 2), (T, 0, 3), (T, 1, 1)], [(F, 0, 2), (T, 0, 1), (T, 1, 3)]],
  [[(F, 2, 1), (T, 1, 1)], [(F, 0, 1), (F, 2, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 1), (T, 2, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [], [(F, 3, 1), (T, 2, 1)], [(F, 1, 1), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 4), (F, 2, 2), (T, 0, 1)], [(F, 0, 4), (F, 2, 2), (T, 1, 1)], [(F, 0, 4), (F, 2, 2), (T, 0, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 1), (F, 2, 1), (T, 1, 1)], [(F, 1, 1), (F, 2, 1), (T, 1, 1)], [(F, 1, 1), (F, 2, 1), (T, 0, 1)], [(F, 1, 1), (F, 2, 1), (T, 1, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)]],
  [[(F, 2, 1), (T, 1, 1)], [(F, 0, 1), (F, 2, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 1), (T, 2, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [(F, 2, 1), (T, 3, 1)], [], [(F, 1, 1), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 4), (F, 2, 2), (T, 0, 1)], [(F, 0, 4), (F, 2, 2), (T, 1, 1)], [(F, 0, 4), (F, 2, 2), (T, 0, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 2, 1)], [(F, 1, 1), (F, 2, 1), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 2, 1)], [(F, 1, 1), (F, 2, 1), (T, 1, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)]],
  [[(F, 0, 1), (F, 2, 1), (T, 3, 2)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 3), (T, 1, 2)], [(F, 0, 1), (F, 2, 3), (T, 1, 2)], [(F, 0, 1), (F, 2, 1), (T, 1, 2)], [(F, 0, 1), (F, 2, 1), (T, 1, 2)], [], [(F, 0, 1), (F, 2, 3), (T, 0, 2)], [(F, 0, 1), (F, 2, 3), (T, 0, 2)], [(F, 0, 1), (F, 2, 1), (T, 0, 2)], [(F, 0, 1), (F, 2, 1), (T, 0, 2)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 1), (F, 2, 1), (T, 0, 1)], [(F, 0, 1), (F, 2, 1), (T, 0, 1)], [(F, 0, 1), (F, 2, 1), (T, 1, 1)], [(F, 0, 1), (F, 2, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (F, 2, 3), (T, 1, 2)], [(F, 0, 1), (F, 2, 3), (T, 1, 2)], [(F, 0, 1), (F, 2, 3), (T, 0, 2)], [(F, 0, 1), (F, 2, 3), (T, 1, 2)], [(F, 1, 2), (T, 0, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 2), (T, 0, 1)]],
  [[(F, 0, 1), (F, 2, 2), (T, 0, 5)], [(F, 1, 1), (F, 2, 3), (T, 0, 5)], [(F, 1, 1), (F, 2, 3), (T, 0, 5)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 2), (T, 2, 5)], [(F, 0, 1), (F, 2, 2), (T, 2, 5)], [(F, 0, 3), (F, 2, 1), (T, 2, 5)], [], [(F, 3, 1), (T, 2, 1)], [(F, 1, 2), (F, 2, 1), (T, 0, 5)], [(F, 1, 2), (F, 2, 1), (T, 0, 5)], [(F, 1, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 2), (T, 1, 3)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 4), (F, 2, 2), (T, 1, 5)], [(F, 1, 4), (F, 2, 2), (T, 1, 5)], [(F, 1, 4), (F, 2, 2), (T, 0, 5)], [(F, 1, 4), (F, 2, 2), (T, 1, 5)]],
  [[(F, 0, 1), (F, 2, 2), (T, 0, 5)], [(F, 1, 1), (F, 2, 3), (T, 0, 5)], [(F, 1, 1), (F, 2, 3), (T, 0, 5)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 2), (T, 2, 5)], [(F, 0, 1), (F, 2, 2), (T, 2, 5)], [(F, 0, 3), (F, 2, 1), (T, 2, 5)], [(F, 2, 1), (T, 3, 1)], [], [(F, 0, 1), (F, 2, 2), (T, 3, 5)], [(F, 1, 2), (F, 2, 1), (T, 0, 5)], [(F, 1, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 2), (T, 1, 3)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 4), (F, 2, 2), (T, 1, 5)], [(F, 1, 4), (F, 2, 2), (T, 1, 5)], [(F, 1, 4), (F, 2, 2), (T, 0, 5)], [(F, 1, 4), (F, 2, 2), (T, 1, 5)]],
  [[(F, 2, 1), (T, 0, 1)], [(F, 1, 1), (F, 2, 1), (T, 0, 1)], [(F, 1, 1), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 1), (T, 2, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [], [(F, 3, 1), (T, 2, 1)], [(F, 1, 2), (F, 2, 2), (T, 1, 1)], [(F, 1, 2), (F, 2, 2), (T, 0, 1)], [(F, 1, 2), (F, 2, 2), (T, 1, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)]],
  [[(F, 2, 1), (T, 0, 1)], [(F, 0, 1), (F, 2, 1), (T, 3, 1)], [(F, 1, 1), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 1), (T, 2, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [(F, 2, 1), (T, 3, 1)], [], [(F, 1, 2), (F, 2, 2), (T, 1, 1)], [(F, 0, 4), (F, 2, 2), (T, 2, 1)], [(F, 1, 2), (F, 2, 2), (T, 1, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 2), (T, 1, 1)], [(F, 1, 2), (T, 0, 1)], [(F, 1, 2), (T, 1, 1)]],
  [[(F, 0, 1), (F, 1, 1), (T, 2, 6)], [(F, 1, 1), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (F, 1, 1), (T, 0, 6)], [(F, 0, 1), (F, 1, 1), (T, 0, 6)], [(F, 1, 1), (T, 0, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (F, 1, 1), (T, 1, 6)], [(F, 0, 1), (F, 1, 1), (T, 1, 6)], [], [(F, 0, 1), (T, 2, 1)], [(F, 2, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 1), (T, 1, 3)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 3, 2)], [(F, 0, 1), (T, 2, 2)], [(F, 0, 1), (F, 1, 1), (T, 1, 3)], [(F, 0, 1), (F, 1, 1), (T, 0, 3)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)]],
  [[(F, 0, 1), (F, 1, 1), (T, 2, 6)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 0, 1), (F, 1, 1), (T, 0, 6)], [(F, 0, 1), (F, 1, 1), (T, 0, 6)], [(F, 0, 1), (T, 0, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 0, 1), (F, 1, 1), (T, 1, 6)], [(F, 0, 1), (F, 1, 1), (T, 1, 6)], [(F, 0, 1), (T, 2, 1)], [], [(F, 2, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 1), (T, 1, 3)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (F, 1, 1), (T, 0, 3)], [(F, 0, 1), (F, 1, 1), (T, 0, 3)], [(F, 2, 1), (T, 0, 2)], [(F, 2, 1), (T, 1, 2)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)]],
  [[(F, 0, 1), (F, 1, 1), (T, 2, 6)], [(F, 1, 1), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (F, 1, 1), (T, 0, 6)], [(F, 0, 1), (F, 1, 1), (T, 0, 6)], [(F, 1, 1), (T, 0, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (F, 1, 1), (T, 1, 6)], [(F, 0, 1), (F, 1, 1), (T, 1, 6)], [(F, 1, 1), (T, 2, 1)], [(F, 0, 1), (T, 2, 1)], [], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 1), (T, 1, 3)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 3, 2)], [(F, 0, 1), (T, 2, 2)], [(F, 0, 1), (F, 1, 1), (T, 1, 3)], [(F, 0, 1), (F, 1, 1), (T, 0, 3)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)]],
  [[(F, 0, 1), (T, 2, 2)], [(F, 0, 3), (F, 1, 1), (T, 1, 2)], [(F, 0, 3), (F, 1, 1), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 3), (F, 1, 1), (T, 0, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [], [(F, 2, 1), (T, 0, 1)], [(F, 3, 1), (T, 0, 1)], [(F, 2, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 3), (F, 1, 1), (T, 1, 2)], [(F, 3, 1), (T, 0, 2)], [(F, 0, 3), (F, 1, 1), (T, 0, 2)], [(F, 3, 1), (T, 0, 2)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 3), (F, 1, 1), (T, 0, 1)], [(F, 0, 3), (F, 1, 1), (T, 0, 1)], [(F, 2, 1), (T, 0, 1)], [(F, 2, 1), (T, 1, 1)]],
  [[(F, 0, 1), (T, 2, 2)], [(F, 0, 3), (F, 1, 1), (T, 1, 2)], [(F, 0, 3), (F, 1, 1), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 3), (F, 1, 1), (T, 0, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 2, 1)], [], [(F, 0, 1), (T, 2, 1)], [(F, 2, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 3), (F, 1, 1), (T, 1, 2)], [(F, 2, 1), (T, 0, 2)], [(F, 0, 3), (F, 1, 1), (T, 0, 2)], [(F, 2, 1), (T, 0, 2)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 3, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 0, 3), (F, 1, 1), (T, 1, 1)], [(F, 0, 3), (F, 1, 1), (T, 0, 1)]],
  [[(F, 1, 1), (T, 2, 2)], [(F, 0, 1), (F, 1, 3), (T, 1, 2)], [(F, 0, 1), (F, 1, 3), (T, 1, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 0, 1), (F, 1, 3), (T, 0, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 3, 1)], [(F, 0, 1), (T, 2, 1)], [], [(F, 2, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 2, 2)], [(F, 0, 1), (F, 1, 3), (T, 1, 2)], [(F, 0, 1), (T, 2, 2)], [(F, 0, 1), (F, 1, 3), (T, 1, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (F, 1, 3), (T, 0, 1)], [(F, 0, 1), (F, 1, 3), (T, 0, 1)], [(F, 2, 1), (T, 0, 1)], [(F, 2, 1), (T, 1, 1)]],
  [[(F, 0, 1), (T, 2, 2)], [(F, 0, 3), (F, 1, 1), (T, 1, 2)], [(F, 0, 3), (F, 1, 1), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 3), (F, 1, 1), (T, 0, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 1, 1), (T, 2, 1)], [(F, 0, 1), (T, 2, 1)], [], [(F, 0, 1), (T, 1, 1)], [(F, 1, 1), (T, 2, 2)], [(F, 0, 3), (F, 1, 1), (T, 1, 2)], [(F, 1, 1), (T, 2, 2)], [(F, 0, 3), (F, 1, 1), (T, 1, 2)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 3, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 0, 3), (F, 1, 1), (T, 1, 1)], [(F, 0, 3), (F, 1, 1), (T, 0, 1)]],
  [[(F, 1, 1), (T, 3, 2)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (F, 1, 3), (T, 1, 2)], [(F, 0, 2), (F, 1, 3), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 2), (F, 1, 3), (T, 0, 2)], [(F, 0, 2), (F, 1, 3), (T, 0, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 0, 2), (F, 1, 3), (T, 0, 1)], [(F, 0, 2), (F, 1, 3), (T, 1, 1)], [(F, 0, 2), (F, 1, 3), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (F, 1, 3), (T, 1, 2)], [(F, 0, 2), (F, 1, 3), (T, 1, 2)], [(F, 0, 2), (F, 1, 3), (T, 0, 2)], [(F, 0, 2), (F, 1, 3), (T, 1, 2)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)]],
  [[(F, 0, 1), (F, 1, 1), (T, 3, 3)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 1), (T, 1, 3)], [(F, 0, 1), (F, 1, 1), (T, 1, 3)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 1), (T, 0, 3)], [(F, 0, 1), (F, 1, 1), (T, 0, 3)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (F, 1, 2), (T, 0, 3)], [(F, 0, 2), (F, 1, 2), (T, 0, 3)], [(F, 2, 2), (T, 0, 1)], [(F, 2, 2), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [], [(F, 2, 1), (T, 0, 1)], [(F, 3, 1), (T, 0, 1)], [(F, 2, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (F, 1, 2), (T, 1, 3)], [(F, 0, 2), (F, 1, 2), (T, 1, 3)], [(F, 0, 2), (F, 1, 2), (T, 0, 3)], [(F, 0, 2), (F, 1, 2), (T, 1, 3)]],
  [[(F, 0, 1), (F, 1, 1), (T, 3, 3)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 1), (T, 1, 3)], [(F, 0, 1), (F, 1, 1), (T, 1, 3)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 1), (T, 0, 3)], [(F, 0, 1), (F, 1, 1), (T, 0, 3)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 3, 1)], [(F, 0, 2), (T, 2, 1)], [(F, 0, 2), (F, 1, 2), (T, 1, 3)], [(F, 0, 2), (F, 1, 2), (T, 0, 3)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 2, 1)], [], [(F, 0, 1), (T, 2, 1)], [(F, 2, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (F, 1, 2), (T, 1, 3)], [(F, 0, 2), (F, 1, 2), (T, 1, 3)], [(F, 0, 2), (F, 1, 2), (T, 0, 3)], [(F, 0, 2), (F, 1, 2), (T, 1, 3)]],
  [[(F, 0, 1), (F, 1, 1), (T, 3, 3)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 1), (T, 1, 3)], [(F, 0, 1), (F, 1, 1), (T, 1, 3)], [(F, 0, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 1), (T, 0, 3)], [(F, 0, 1), (F, 1, 1), (T, 0, 3)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (F, 1, 2), (T, 0, 3)], [(F, 0, 2), (F, 1, 2), (T, 0, 3)], [(F, 2, 2), (T, 0, 1)], [(F, 2, 2), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 3, 1)], [(F, 0, 1), (T, 2, 1)], [], [(F, 2, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 2), (T, 2, 1)], [(F, 0, 2), (F, 1, 2), (T, 1, 3)], [(F, 0, 2), (T, 2, 1)], [(F, 0, 2), (F, 1, 2), (T, 1, 3)]],
  [[(F, 0, 1), (F, 1, 1), (T, 3, 3)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 1), (T, 1, 3)], [(F, 0, 1), (F, 1, 1), (T, 1, 3)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 1), (T, 0, 3)], [(F, 0, 1), (F, 1, 1), (T, 0, 3)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 3, 1)], [(F, 0, 2), (T, 2, 1)], [(F, 0, 2), (F, 1, 2), (T, 1, 3)], [(F, 0, 2), (F, 1, 2), (T, 0, 3)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 1, 1), (T, 2, 1)], [(F, 0, 1), (T, 2, 1)], [], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 1, 2), (T, 2, 1)], [(F, 0, 2), (F, 1, 2), (T, 1, 3)], [(F, 1, 2), (T, 2, 1)], [(F, 0, 2), (F, 1, 2), (T, 1, 3)]],
  [[(F, 0, 1), (T, 3, 2)], [(F, 0, 3), (F, 1, 2), (T, 0, 2)], [(F, 0, 3), (F, 1, 2), (T, 0, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 3), (F, 1, 2), (T, 1, 2)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 3, 2), (T, 0, 1)], [(F, 0, 3), (F, 1, 2), (T, 0, 1)], [(F, 3, 2), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 3), (F, 1, 2), (T, 0, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [], [(F, 2, 1), (T, 0, 1)], [(F, 3, 1), (T, 0, 1)], [(F, 2, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)]],
  [[(F, 0, 1), (T, 3, 2)], [(F, 0, 3), (F, 1, 2), (T, 0, 2)], [(F, 0, 3), (F, 1, 2), (T, 0, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 3), (F, 1, 2), (T, 1, 2)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 2, 2), (T, 0, 1)], [(F, 0, 3), (F, 1, 2), (T, 0, 1)], [(F, 2, 2), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 3), (F, 1, 2), (T, 0, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 2, 1)], [], [(F, 0, 1), (T, 2, 1)], [(F, 2, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)]],
  [[(F, 1, 1), (T, 3, 2)], [(F, 0, 2), (F, 1, 3), (T, 0, 2)], [(F, 0, 2), (F, 1, 3), (T, 0, 2)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 0, 2), (F, 1, 3), (T, 1, 2)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 0, 2), (F, 1, 3), (T, 1, 1)], [(F, 0, 2), (T, 2, 1)], [(F, 0, 2), (F, 1, 3), (T, 1, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (T, 0, 1)], [(F, 0, 2), (T, 1, 1)], [(F, 0, 2), (F, 1, 3), (T, 0, 2)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 3, 1)], [(F, 0, 1), (T, 2, 1)], [], [(F, 2, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)]],
  [[(F, 0, 1), (T, 3, 2)], [(F, 0, 3), (F, 1, 2), (T, 0, 2)], [(F, 0, 3), (F, 1, 2), (T, 0, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 3), (F, 1, 2), (T, 1, 2)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 3), (F, 1, 2), (T, 1, 1)], [(F, 1, 2), (T, 2, 1)], [(F, 0, 3), (F, 1, 2), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 3), (F, 1, 2), (T, 0, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 1, 1), (T, 2, 1)], [(F, 0, 1), (T, 2, 1)], [], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)]],
  [[(F, 1, 1), (T, 2, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (F, 1, 3), (T, 0, 2)], [(F, 0, 1), (F, 1, 3), (T, 0, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (F, 1, 3), (T, 1, 2)], [(F, 0, 1), (F, 1, 3), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 3), (T, 1, 1)], [(F, 3, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 3), (T, 0, 1)], [(F, 3, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (F, 1, 3), (T, 0, 2)], [(F, 0, 1), (F, 1, 3), (T, 0, 2)], [(F, 2, 1), (T, 0, 2)], [(F, 2, 1), (T, 1, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [], [(F, 2, 1), (T, 0, 1)], [(F, 3, 1), (T, 0, 1)], [(F, 2, 1), (T, 0, 1)]],
  [[(F, 1, 1), (T, 2, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (F, 1, 3), (T, 0, 2)], [(F, 0, 1), (F, 1, 3), (T, 0, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (F, 1, 3), (T, 1, 2)], [(F, 0, 1), (F, 1, 3), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 3), (T, 1, 1)], [(F, 2, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 3), (T, 0, 1)], [(F, 2, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (F, 1, 3), (T, 0, 2)], [(F, 0, 1), (F, 1, 3), (T, 0, 2)], [(F, 0, 1), (F, 1, 3), (T, 1, 2)], [(F, 0, 1), (F, 1, 3), (T, 0, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 2, 1)], [], [(F, 0, 1), (T, 2, 1)], [(F, 2, 1), (T, 1, 1)]],
  [[(F, 0, 1), (T, 2, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 0, 3), (F, 1, 1), (T, 0, 2)], [(F, 0, 3), (F, 1, 1), (T, 0, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 0, 3), (F, 1, 1), (T, 1, 2)], [(F, 0, 3), (F, 1, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 0, 3), (F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 0, 3), (F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 3), (F, 1, 1), (T, 0, 2)], [(F, 0, 3), (F, 1, 1), (T, 0, 2)], [(F, 2, 1), (T, 0, 2)], [(F, 2, 1), (T, 1, 2)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 3, 1)], [(F, 0, 1), (T, 2, 1)], [], [(F, 2, 1), (T, 0, 1)]],
  [[(F, 1, 1), (T, 2, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (F, 1, 3), (T, 0, 2)], [(F, 0, 1), (F, 1, 3), (T, 0, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 1, 1), (T, 0, 2)], [(F, 0, 1), (T, 1, 2)], [(F, 0, 1), (F, 1, 3), (T, 1, 2)], [(F, 0, 1), (F, 1, 3), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 1, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 1, 1), (T, 2, 1)], [(F, 0, 1), (F, 1, 3), (T, 1, 1)], [(F, 1, 1), (T, 2, 1)], [(F, 0, 1), (F, 1, 3), (T, 1, 1)], [(F, 0, 1), (T, 0, 2)], [(F, 0, 1), (F, 1, 3), (T, 0, 2)], [(F, 0, 1), (F, 1, 3), (T, 0, 2)], [(F, 0, 1), (F, 1, 3), (T, 1, 2)], [(F, 0, 1), (F, 1, 3), (T, 0, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 1, 1), (T, 2, 1)], [(F, 0, 1), (T, 2, 1)], []]]

def cfg : GalCert.Cfg 12 := ⟨adj, (0, 0, 4), 24, regsData, certsData, 0, 4⟩

set_option maxRecDepth 100000 in
theorem hc : cfg.check = true := by decide +kernel

theorem hV : cfg.vbound 70 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1, 4, 9, 13, 18, 22, 27, 32, 36, 41, 45, 50, 54, 58, 63, 67, 72, 76, 81, 86, 90, 95, 99, 104, 108, 112, 117, 121, 126, 130, 135, 140, 144, 149, 153, 158, 162, 166, 171, 175, 180, 184, 189, 194, 198, 203, 207, 212, 216, 220, 225, 229, 234, 238, 243, 248, 252, 257, 261, 266, 270, 274, 279, 283, 288, 292, 297, 302, 306, 311, 315, 320, 324, 328, 333, 337, 342, 346, 351, 356, 360, 365, 369, 374, 378, 382, 387, 391, 396, 400, 405, 410, 414, 419, 423, 428, 432, 436, 441, 445, 450, 454, 459, 464, 468, 473, 477, 482, 486, 490, 495, 499, 504, 508, 513, 518, 522, 527, 531, 536, 540, 544, 549, 553, 558, 562, 567, 572]

set_option maxRecDepth 100000 in
theorem hAv : (List.range 128).map cfg.Af = Avals := by decide +kernel

theorem hrec : ∀ k, (([(1, 9), (-2, 8), (1, 7), (1, 3), (-2, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

theorem hgfw : ∀ n < 70 + 2 * cfg.L, ((GalCert.csOf [1, -2, 1, 0, 0, 0, 1, -2, 1] 9).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

theorem hsmall : ∀ n < 9, GalCert.conv a [1, -2, 1, 0, 0, 0, 1, -2, 1] n = ([1, 2, 2, -1, 1, -1, 2, 2, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else if n < 128 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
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

end P312933

open PowerSeries OMA.S_oeis_a312933 in
theorem OMA.solution : type_of% @OMA.S_oeis_a312933.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    have h := P312933.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    simp (disch := omega) only [Nat.reduceSubDiff, P312933.ha]
    linarith
  · have hD : ((X^6 + 1)*(X - 1)^2 : PowerSeries ℤ) = GalCert.polyOf [1, -2, 1, 0, 0, 0, 1, -2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^8 + 2*X^7 + 2*X^6 - X^5 + X^4 - X^3 + 2*X^2 + 2*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 2, 2, -1, 1, -1, 2, 2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P312933.hc P312933.hV a P312933.ha _ _ 9 (by decide) (by decide) P312933.hgfw P312933.hsmall
