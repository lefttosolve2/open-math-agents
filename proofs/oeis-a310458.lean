import OMAStatements.S_oeis_a310458
import Mathlib

/-!
Proof of the conjectured recurrence and generating function for A310458.

Method: an explicit distance certificate. Every vertex outside the origin cell lies on one of the
rays through the vertices of the growth polygon or in one of the cones between them (split into a
finite corner, two boundary strips and an interior), and is written as base + k T + j U with a base
from a finite list. The certificate gives the distance of each code as v + L (k + j). A Boolean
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
def Region.dflt : Region m := ⟨0, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, []⟩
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

def val (r b k j : ℕ) : ℕ := (C.bas r b).v + C.L * (k + j)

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
  decide (C.L * (t.ka + t.ja) ≤ C.L * kk) && decide (C.L * (t.kb + t.jb) ≤ C.L * jj) &&
  decide (B'.v + C.L * (t.kc + t.jc) ≤ B.v + C.L * (kk + jj) + 1)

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
  decide (C.L * (t.ka + t.ja) = C.L * kk) && decide (C.L * (t.kb + t.jb) = C.L * jj) &&
  decide (B'.v + C.L * (t.kc + t.jc) + 1 = B.v + C.L * (kk + jj))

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
  (List.range C.regs.length).all (fun r => okRegCoord (C.reg r) &&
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

theorem aff_le {vB vB' L ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : L * (ka + ja) ≤ L * kk)
    (h2 : L * (kb + jb) ≤ L * jj) (h3 : vB' + L * (kc + jc) ≤ vB + L * (kk + jj) + 1) :
    vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) ≤
      vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) + 1 := by
  have e1 : vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) =
      (vB' + L * (kc + jc)) + K1 * (L * (ka + ja)) + J1 * (L * (kb + jb)) := by ring
  have e2 : vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) + 1 =
      (vB + L * (kk + jj) + 1) + K1 * (L * kk) + J1 * (L * jj) := by ring
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add h3 (Nat.mul_le_mul_left _ h1)) (Nat.mul_le_mul_left _ h2)

theorem aff_eq {vB vB' L ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : L * (ka + ja) = L * kk)
    (h2 : L * (kb + jb) = L * jj) (h3 : vB' + L * (kc + jc) + 1 = vB + L * (kk + jj)) :
    vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) + 1 =
      vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) := by
  have e1 : vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) + 1 =
      (vB' + L * (kc + jc) + 1) + K1 * (L * (ka + ja)) + J1 * (L * (kb + jb)) := by ring
  have e2 : vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) =
      (vB + L * (kk + jj)) + K1 * (L * kk) + J1 * (L * jj) := by ring
  rw [e1, e2, h1, h2, h3]

structure Facts (C : Cfg m) : Prop where
  Lpos : 0 < C.L
  r0 : C.r0 < C.regs.length
  b0 : C.b0 < (C.reg C.r0).bases.length
  v0 : (C.bas C.r0 C.b0).v = 0
  d0 : C.dec C.r0 C.b0 0 0 = C.x0
  reg : ∀ r < C.regs.length, okRegCoord (C.reg r) = true
  base : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.okBase r b = true
  cert : ∀ r1 < C.regs.length, ∀ r2 < C.regs.length, r1 ≠ r2 → C.hasCert r1 r2 = true

theorem facts (hc : C.check = true) : Facts C := by
  unfold check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1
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

theorem val_zero (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (h0 : C.val r b k j = 0) : C.dec r b k j = C.x0 := by
  have F := facts C hc
  obtain ⟨hr, hb, -, -⟩ := hv
  obtain ⟨-, -, -, hz, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  unfold val at h0
  have hv0 : (C.bas r b).v = 0 := by omega
  have hkj : C.L * (k + j) = 0 := by omega
  rcases Nat.mul_eq_zero.mp hkj with h | h
  · exact absurd h (Nat.pos_iff_ne_zero.mp F.Lpos)
  · have hk : k = 0 := by omega
    have hj : j = 0 := by omega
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

def pcard (C : Cfg m) (r b n : ℕ) : ℕ :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then 1 else 0)
  else if (C.bas r b).v ≤ n ∧ C.L ∣ (n - (C.bas r b).v) then
    (if (C.reg r).kind = 1 then 1 else (n - (C.bas r b).v) / C.L + 1) else 0

def A (C : Cfg m) (n : ℕ) : ℕ :=
  ((List.range C.regs.length).map (fun r =>
    ((List.range (C.reg r).bases.length).map (fun b => C.pcard r b n)).sum)).sum

theorem emb_inj (r b : ℕ) : Function.Injective (fun p : ℕ × ℕ => (r, b, p.1, p.2)) := by
  intro p q h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.2.2.1 h.2.2.2

def piece (C : Cfg m) (r b n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then {(r, b, 0, 0)} else ∅)
  else if (C.bas r b).v ≤ n ∧ C.L ∣ (n - (C.bas r b).v) then
    (if (C.reg r).kind = 1 then {(r, b, (n - (C.bas r b).v) / C.L, 0)}
     else (Finset.HasAntidiagonal.antidiagonal ((n - (C.bas r b).v) / C.L) : Finset (ℕ × ℕ)).map ⟨_, emb_inj r b⟩)
  else ∅

def Sph (C : Cfg m) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range C.regs.length).biUnion fun r =>
    (Finset.range (C.reg r).bases.length).biUnion fun b => C.piece r b n

variable {C : Cfg m}

theorem val_iff {v L s n : ℕ} (hL : 0 < L) :
    v + L * s = n ↔ v ≤ n ∧ L ∣ (n - v) ∧ s = (n - v) / L := by
  constructor
  · rintro rfl
    refine ⟨by omega, ⟨s, by omega⟩, ?_⟩
    rw [show v + L * s - v = L * s by omega, Nat.mul_div_cancel_left _ hL]
  · rintro ⟨h1, h2, rfl⟩
    rw [Nat.mul_div_cancel' h2]; omega

theorem mem_piece (hL : 0 < C.L) {r b n r' b' k j : ℕ} :
    (r', b', k, j) ∈ C.piece r b n ↔ r' = r ∧ b' = b ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
      (2 ≤ (C.reg r).kind ∨ j = 0) ∧ C.val r b k j = n := by
  unfold piece val
  by_cases h0 : (C.reg r).kind = 0
  · simp only [h0, if_true]
    by_cases h1 : (C.bas r b).v = n
    · simp only [h1, if_true, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, Or.inr rfl, Or.inr rfl, by simp⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hk' : k = 0 := by omega
        have hj' : j = 0 := by omega
        exact ⟨rfl, rfl, hk', hj'⟩
    · simp only [h1, if_false, Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, hk, hj, hv⟩
      have hk' : k = 0 := by omega
      have hj' : j = 0 := by omega
      subst hk' hj'
      simp at hv
      exact h1 hv
  · simp only [h0, if_false]
    by_cases h1 : (C.bas r b).v ≤ n ∧ C.L ∣ (n - (C.bas r b).v)
    · simp only [h1, and_self, if_true]
      by_cases h2 : (C.reg r).kind = 1
      · simp only [h2, if_true, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨rfl, rfl, Or.inl (by omega), Or.inr rfl, ?_⟩
          rw [add_zero]
          exact (val_iff hL).mpr ⟨h1.1, h1.2, rfl⟩
        · rintro ⟨rfl, rfl, hk, hj, hv⟩
          have hj' : j = 0 := by omega
          subst hj'
          rw [add_zero] at hv
          exact ⟨rfl, rfl, ((val_iff hL).mp hv).2.2, rfl⟩
      · simp only [h2, if_false]
        rw [Finset.mem_map]
        constructor
        · rintro ⟨⟨p1, p2⟩, hp, he⟩
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          simp only [Function.Embedding.coeFn_mk, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl, rfl⟩ := he
          refine ⟨rfl, rfl, Or.inl (by omega), Or.inl (by omega), ?_⟩
          exact (val_iff hL).mpr ⟨h1.1, h1.2, hp⟩
        · rintro ⟨rfl, rfl, -, -, hv⟩
          exact ⟨(k, j), Finset.HasAntidiagonal.mem_antidiagonal.mpr ((val_iff hL).mp hv).2.2, rfl⟩
    · simp only [h1, if_false, Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, -, -, hv⟩
      have := (val_iff hL).mp hv
      exact h1 ⟨this.1, this.2.1⟩

theorem mem_Sph (hL : 0 < C.L) {n r b k j : ℕ} :
    (r, b, k, j) ∈ C.Sph n ↔ C.Valid r b k j ∧ C.val r b k j = n := by
  unfold Sph Valid
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨r', hr', b', hb', h⟩
    obtain ⟨rfl, rfl, hk, hj, hv⟩ := (mem_piece hL).mp h
    exact ⟨⟨hr', hb', hk, hj⟩, hv⟩
  · rintro ⟨⟨hr, hb, hk, hj⟩, hv⟩
    exact ⟨r, hr, b, hb, (mem_piece hL).mpr ⟨rfl, rfl, hk, hj, hv⟩⟩

theorem piece_fst (hL : 0 < C.L) {r b n : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (h : c ∈ C.piece r b n) :
    c.1 = r ∧ c.2.1 = b := by
  obtain ⟨r', b', k, j⟩ := c
  have := (mem_piece hL).mp h
  exact ⟨this.1, this.2.1⟩

theorem card_piece (r b n : ℕ) : (C.piece r b n).card = C.pcard r b n := by
  unfold piece pcard
  split_ifs <;> simp

theorem lsum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

theorem card_Sph (hL : 0 < C.L) (n : ℕ) : (C.Sph n).card = C.A n := by
  unfold Sph A
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro b _
      exact card_piece r b n
    · intro b1 _ b2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      exact hne ((piece_fst hL h1).2.symm.trans (piece_fst hL h2).2)
  · intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_biUnion] at h1 h2
    obtain ⟨b1, -, h1⟩ := h1
    obtain ⟨b2, -, h2⟩ := h2
    exact hne ((piece_fst hL h1).1.symm.trans (piece_fst hL h2).1)

theorem ball_mono (n : ℕ) : ball C.adj C.x0 n ⊆ ball C.adj C.x0 (n + 1) := by
  intro x hx
  simp only [ball, Finset.mem_union]
  exact Or.inl hx

theorem sphere_eq (hc : C.check = true) (n : ℕ) :
    ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n =
      (C.Sph (n + 1)).image (fun c => C.dec c.1 c.2.1 c.2.2.1 c.2.2.2) := by
  have F := facts C hc
  ext x
  rw [Finset.mem_sdiff, Finset.mem_image, ball_iff hc, ball_iff hc]
  constructor
  · rintro ⟨⟨r, b, k, j, hv, hle, rfl⟩, hn⟩
    refine ⟨(r, b, k, j), (mem_Sph F.Lpos).mpr ⟨hv, ?_⟩, rfl⟩
    by_contra hne
    exact hn ⟨r, b, k, j, hv, by omega, rfl⟩
  · rintro ⟨⟨r, b, k, j⟩, hc', rfl⟩
    obtain ⟨hv, hval⟩ := (mem_Sph F.Lpos).mp hc'
    refine ⟨⟨r, b, k, j, hv, hval.le, rfl⟩, ?_⟩
    rintro ⟨r', b', k', j', hv', hle, hd⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv' hv hd
    omega

theorem card_step (hc : C.check = true) (n : ℕ) :
    ((ball C.adj C.x0 (n + 1)).card : ℤ) - (ball C.adj C.x0 n).card = C.A (n + 1) := by
  have F := facts C hc
  have h1 := Finset.card_sdiff_add_card_eq_card (ball_mono (C := C) n)
  have h2 : (ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n).card = C.A (n + 1) := by
    rw [sphere_eq hc, Finset.card_image_of_injOn, card_Sph F.Lpos]
    rintro ⟨r, b, k, j⟩ h1 ⟨r', b', k', j'⟩ h2 hd
    obtain ⟨hv, -⟩ := (mem_Sph F.Lpos).mp h1
    obtain ⟨hv', -⟩ := (mem_Sph F.Lpos).mp h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv hv' hd
    rfl
  omega

theorem pcard_rec (hL : 0 < C.L) {r b n : ℕ} (hv : (C.bas r b).v < n) :
    C.pcard r b (n + 2 * C.L) + C.pcard r b n = 2 * C.pcard r b (n + C.L) := by
  unfold pcard
  set v := (C.bas r b).v
  have e2 : n + 2 * C.L - v = (n - v) + C.L * 2 := by omega
  have e1 : n + C.L - v = (n - v) + C.L * 1 := by omega
  rw [e2, e1]
  have d2 : C.L ∣ (n - v) + C.L * 2 ↔ C.L ∣ (n - v) :=
    (Nat.dvd_add_left (Dvd.intro 2 rfl))
  have d1 : C.L ∣ (n - v) + C.L * 1 ↔ C.L ∣ (n - v) :=
    (Nat.dvd_add_left (Dvd.intro 1 rfl))
  have q2 : ((n - v) + C.L * 2) / C.L = (n - v) / C.L + 2 := by
    rw [Nat.add_mul_div_left _ _ hL]
  have q1 : ((n - v) + C.L * 1) / C.L = (n - v) / C.L + 1 := by
    rw [Nat.add_mul_div_left _ _ hL]
  simp only [d2, d1, q2, q1]
  split_ifs <;> omega

theorem A_rec (hc : C.check = true) {V : ℕ}
    (hV : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, (C.bas r b).v ≤ V) {n : ℕ}
    (hn : V < n) : C.A (n + 2 * C.L) + C.A n = 2 * C.A (n + C.L) := by
  have F := facts C hc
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
  exact pcard_rec F.Lpos (lt_of_le_of_lt (hV r hr b hb) hn)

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
    (List.range (C.reg r).bases.length).all (fun b => decide ((C.bas r b).v ≤ V)))

theorem vbound_spec {V : ℕ} (h : C.vbound V = true) :
    ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, (C.bas r b).v ≤ V := by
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

def csOf (l : List ℤ) : List (ℤ × ℕ) := (List.range l.length).map fun i => (l.getD i 0, l.length - i)

theorem csOf_pos (l : List ℤ) : ∀ p ∈ csOf l, 1 ≤ p.2 := by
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
    (hw : ∀ n < V + 2 * C.L, ((csOf dl).map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0)
    (hsmall : ∀ n < M, conv a dl n = pl.getD n 0) :
    PowerSeries.mk a * polyOf dl = polyOf pl := by
  apply gf_of_conv
  intro n
  rcases Nat.lt_or_ge n M with h | h
  · exact hsmall n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + dl.length := ⟨n - dl.length, by omega⟩
    rw [List.getD_eq_default _ _ (by omega), conv_cs]
    have hz := lin_zero hc hV (csOf dl) (csOf_pos dl) hw k
    unfold csOf at hz
    rw [List.map_map] at hz
    refine Eq.trans ?_ hz
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    rw [ha _ (by omega), show k + dl.length - i = k + (dl.length - i) by omega]

end Cfg
end GalCert

namespace P310458
open OMA.S_oeis_a310458

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 8) := [
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨0, 0, 0, 0, [[.g 11 0], [.g 13 4], [.s 2], [.g 5 0]], [.g 0 0]⟩,
    ⟨0, 0, 1, 3, [[.g 11 1], [.s 3], [.s 5], [.g 5 1]], [.s 3 1]⟩,
    ⟨0, 0, 2, 1, [[.g 11 2], [.g 11 3], [.s 0], [.s 3], [.g 5 2]], [.s 0 2]⟩,
    ⟨0, 0, 3, 2, [[.g 11 3], [.s 1], [.s 2], [.g 5 2], [.g 5 3]], [.s 2 3]⟩,
    ⟨0, 0, 4, 7, [[.g 11 4], [.g 11 7], [.s 7], [.g 21 0], [.g 5 4]], [.f ⟨11, 7, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨0, 0, 5, 4, [[.g 11 5], [.s 1], [.s 6], [.g 5 5], [.g 5 6]], [.s 1 2]⟩,
    ⟨0, 0, 6, 5, [[.g 11 5], [.g 11 6], [.g 11 7], [.s 5], [.s 7], [.g 5 6]], [.f ⟨11, 5, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨0, 0, 7, 6, [[.g 11 7], [.s 4], [.s 6], [.g 5 4], [.g 5 6], [.g 5 7]], [.s 6 4]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(1, -2, 0), (-1, 2, 0), (-2, -1, 1), (2, 1, -5)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-2, -1, 0, 8, [[.g 27 8], [.g 14 4], [.s 2], [.g 14 8]], [.s 2 2]⟩,
    ⟨-2, -1, 1, 5, [[.g 27 9], [.s 3], [.s 5], [.g 14 9]], [.s 5 1]⟩,
    ⟨-2, -1, 2, 7, [[.g 27 10], [.g 27 11], [.s 0], [.s 3], [.g 14 10]], [.s 3 2]⟩,
    ⟨-2, -1, 3, 6, [[.g 27 11], [.s 1], [.s 2], [.g 14 10], [.g 14 11]], [.s 1 1]⟩,
    ⟨-2, -1, 4, 3, [[.g 27 12], [.g 27 15], [.s 7], [.g 12 0], [.g 14 12]], [.f ⟨12, 0, 0, 0, 0, 0, 0, 0, 1⟩]⟩,
    ⟨-2, -1, 5, 4, [[.g 27 13], [.s 1], [.s 6], [.g 14 13], [.g 14 14]], [.g 14 14]⟩,
    ⟨-2, -1, 6, 4, [[.g 27 13], [.g 27 14], [.g 27 15], [.s 5], [.s 7], [.g 14 14]], [.s 7 2]⟩,
    ⟨-2, -1, 7, 3, [[.g 27 15], [.s 4], [.s 6], [.g 14 12], [.g 14 14], [.g 14 15]], [.f ⟨14, 12, 0, 0, 0, 0, 0, 0, 1⟩]⟩]⟩,
  ⟨1, -2, -1, 0, 0, [(1, -2, 0), (-1, 2, 0), (-2, -1, 10)], -2, -1, 10, 5, 0, 0, 0, 0,
   [⟨-4, -2, 0, 16, [[.f ⟨27, 8, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 8, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨14, 4, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨14, 4, 1, 0, 2, 0, 0, 0, 0⟩], [.s 2, .s 2], [.f ⟨14, 8, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨14, 8, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 2 2, .s 2 2]⟩,
    ⟨-4, -2, 1, 13, [[.f ⟨27, 9, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 9, 1, 0, 2, 0, 0, 0, 0⟩], [.s 3, .s 3], [.s 5, .s 5], [.f ⟨14, 9, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨14, 9, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 5 1, .s 5 1]⟩,
    ⟨-4, -2, 2, 15, [[.f ⟨27, 10, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 10, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨27, 11, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 11, 1, 0, 2, 0, 0, 0, 0⟩], [.s 0, .s 0], [.s 3, .s 3], [.f ⟨14, 10, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨14, 10, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 3 2, .s 3 2]⟩,
    ⟨-4, -2, 3, 14, [[.f ⟨27, 11, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 11, 1, 0, 2, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 2, .s 2], [.f ⟨14, 10, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨14, 10, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨14, 11, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨14, 11, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 1 1, .s 1 1]⟩,
    ⟨-4, -2, 4, 11, [[.f ⟨27, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 12, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨27, 15, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 15, 1, 0, 2, 0, 0, 0, 0⟩], [.s 7, .s 7], [.g 27 0, .f ⟨27, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨14, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨14, 12, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨27, 0, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨27, 0, 1, 0, 1, 0, 0, 0, 1⟩]⟩,
    ⟨-4, -2, 5, 12, [[.f ⟨27, 13, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 13, 1, 0, 2, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 6, .s 6], [.f ⟨14, 13, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨14, 13, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨14, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨14, 14, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨14, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨14, 14, 1, 0, 2, 0, 0, 0, 0⟩]⟩,
    ⟨-4, -2, 6, 12, [[.f ⟨27, 13, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 13, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨27, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 14, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨27, 15, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 15, 1, 0, 2, 0, 0, 0, 0⟩], [.s 5, .s 5], [.s 7, .s 7], [.f ⟨14, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨14, 14, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 7 2, .s 7 2]⟩,
    ⟨-4, -2, 7, 11, [[.f ⟨27, 15, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 15, 1, 0, 2, 0, 0, 0, 0⟩], [.s 4, .s 4], [.s 6, .s 6], [.f ⟨14, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨14, 12, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨14, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨14, 14, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨14, 15, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨14, 15, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨14, 12, 0, 0, 1, 0, 0, 0, 1⟩, .f ⟨14, 12, 1, 0, 2, 0, 0, 0, 1⟩]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(1, 2, 0), (-1, -2, 0), (2, -1, 1), (-2, 1, -5)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨2, -1, 0, 8, [[.g 15 0], [.g 15 12], [.s 2], [.g 17 0]], [.s 2 2]⟩,
    ⟨2, -1, 1, 6, [[.g 15 1], [.s 3], [.s 5], [.g 17 1]], [.f ⟨15, 1, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨2, -1, 2, 7, [[.g 15 2], [.g 15 3], [.s 0], [.s 3], [.g 17 2]], [.f ⟨15, 3, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨2, -1, 3, 7, [[.g 15 3], [.s 1], [.s 2], [.g 17 2], [.g 17 3]], [.f ⟨15, 3, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨2, -1, 4, 3, [[.g 15 4], [.g 15 7], [.s 7], [.g 6 0], [.g 17 4]], [.f ⟨15, 4, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨2, -1, 5, 5, [[.g 15 5], [.s 1], [.s 6], [.g 17 5], [.g 17 6]], [.f ⟨15, 5, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨2, -1, 6, 4, [[.g 15 5], [.g 15 6], [.g 15 7], [.s 5], [.s 7], [.g 17 6]], [.f ⟨15, 6, 0, 0, 0, 0, 0, 0, 5⟩]⟩,
    ⟨2, -1, 7, 4, [[.g 15 7], [.s 4], [.s 6], [.g 17 4], [.g 17 6], [.g 17 7]], [.f ⟨15, 7, 0, 0, 0, 0, 0, 0, 5⟩]⟩]⟩,
  ⟨1, 2, -1, 0, 0, [(1, 2, 0), (-1, -2, 0), (2, -1, 10)], 2, -1, 10, 5, 0, 0, 0, 0,
   [⟨4, -2, 0, 16, [[.f ⟨15, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨15, 0, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨15, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨15, 12, 1, 0, 2, 0, 0, 0, 0⟩], [.s 2, .s 2], [.f ⟨17, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 0, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 2 2, .s 2 2]⟩,
    ⟨4, -2, 1, 14, [[.f ⟨15, 1, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨15, 1, 1, 0, 2, 0, 0, 0, 0⟩], [.s 3, .s 3], [.s 5, .s 5], [.f ⟨17, 1, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 1, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨15, 1, 0, 0, 1, 0, 0, 0, 3⟩, .f ⟨15, 1, 1, 0, 2, 0, 0, 0, 3⟩]⟩,
    ⟨4, -2, 2, 15, [[.f ⟨15, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨15, 2, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨15, 3, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨15, 3, 1, 0, 2, 0, 0, 0, 0⟩], [.s 0, .s 0], [.s 3, .s 3], [.f ⟨17, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 2, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨15, 3, 0, 0, 1, 0, 0, 0, 3⟩, .f ⟨15, 3, 1, 0, 2, 0, 0, 0, 3⟩]⟩,
    ⟨4, -2, 3, 15, [[.f ⟨15, 3, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨15, 3, 1, 0, 2, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 2, .s 2], [.f ⟨17, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 2, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨17, 3, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 3, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨15, 3, 0, 0, 1, 0, 0, 0, 4⟩, .f ⟨15, 3, 1, 0, 2, 0, 0, 0, 4⟩]⟩,
    ⟨4, -2, 4, 11, [[.f ⟨15, 4, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨15, 4, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨15, 7, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨15, 7, 1, 0, 2, 0, 0, 0, 0⟩], [.s 7, .s 7], [.g 17 8, .f ⟨17, 8, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨17, 4, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 4, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨15, 4, 0, 0, 1, 0, 0, 0, 4⟩, .f ⟨15, 4, 1, 0, 2, 0, 0, 0, 4⟩]⟩,
    ⟨4, -2, 5, 13, [[.f ⟨15, 5, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨15, 5, 1, 0, 2, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 6, .s 6], [.f ⟨17, 5, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 5, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨17, 6, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 6, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨15, 5, 0, 0, 1, 0, 0, 0, 3⟩, .f ⟨15, 5, 1, 0, 2, 0, 0, 0, 3⟩]⟩,
    ⟨4, -2, 6, 12, [[.f ⟨15, 5, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨15, 5, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨15, 6, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨15, 6, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨15, 7, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨15, 7, 1, 0, 2, 0, 0, 0, 0⟩], [.s 5, .s 5], [.s 7, .s 7], [.f ⟨17, 6, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 6, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨15, 6, 0, 0, 1, 0, 0, 0, 5⟩, .f ⟨15, 6, 1, 0, 2, 0, 0, 0, 5⟩]⟩,
    ⟨4, -2, 7, 12, [[.f ⟨15, 7, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨15, 7, 1, 0, 2, 0, 0, 0, 0⟩], [.s 4, .s 4], [.s 6, .s 6], [.f ⟨17, 4, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 4, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨17, 6, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 6, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨17, 7, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 7, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨15, 7, 0, 0, 1, 0, 0, 0, 5⟩, .f ⟨15, 7, 1, 0, 2, 0, 0, 0, 5⟩]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 1), (-1, 0, -1)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨1, 0, 0, 1, [[.g 0 0], [.g 15 4], [.s 2], [.g 6 0]], [.f ⟨0, 0, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨1, 0, 1, 4, [[.g 0 1], [.s 3], [.s 5], [.g 6 1]], [.f ⟨0, 1, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨1, 0, 2, 2, [[.g 0 2], [.g 0 3], [.s 0], [.s 3], [.g 6 2]], [.f ⟨0, 2, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨1, 0, 3, 3, [[.g 0 3], [.s 1], [.s 2], [.g 6 2], [.g 6 3]], [.f ⟨0, 3, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨1, 0, 4, 7, [[.g 0 4], [.g 0 7], [.s 7], [.g 22 0], [.g 6 4]], [.f ⟨0, 7, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨1, 0, 5, 5, [[.g 0 5], [.s 1], [.s 6], [.g 6 5], [.g 6 6]], [.f ⟨0, 5, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨1, 0, 6, 5, [[.g 0 5], [.g 0 6], [.g 0 7], [.s 5], [.s 7], [.g 6 6]], [.f ⟨0, 5, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨1, 0, 7, 6, [[.g 0 7], [.s 4], [.s 6], [.g 6 4], [.g 6 6], [.g 6 7]], [.s 6 4]⟩]⟩,
  ⟨1, 8, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 2)], 1, 0, 2, 8, 0, 0, 0, 0,
   [⟨2, 0, 0, 2, [[.g 5 0, .s 56], [.g 3 4, .f ⟨18, 44, 0, 0, 0, 1, 0, 0, 0⟩], [.s 2, .s 2], [.s 8, .s 8]], [.f ⟨5, 0, 0, 0, 0, 0, 0, 0, 3⟩, .s 56 3]⟩,
    ⟨2, 0, 1, 5, [[.g 5 1, .s 57], [.s 3, .s 3], [.s 5, .s 5], [.s 9, .s 9]], [.f ⟨5, 1, 0, 0, 0, 0, 0, 0, 3⟩, .s 57 3]⟩,
    ⟨2, 0, 2, 3, [[.g 5 2, .s 58], [.g 5 3, .s 59], [.s 0, .s 0], [.s 3, .s 3], [.s 10, .s 10]], [.f ⟨5, 2, 0, 0, 0, 0, 0, 0, 4⟩, .s 58 4]⟩,
    ⟨2, 0, 3, 4, [[.g 5 3, .s 59], [.s 1, .s 1], [.s 2, .s 2], [.s 10, .s 10], [.s 11, .s 11]], [.f ⟨5, 3, 0, 0, 0, 0, 0, 0, 4⟩, .s 59 4]⟩,
    ⟨2, 0, 4, 7, [[.g 5 4, .s 60], [.g 5 7, .s 63], [.s 7, .s 7], [.g 7 0, .f ⟨20, 40, 1, 0, 0, 0, 0, 0, 0⟩], [.s 12, .s 12]], [.f ⟨5, 7, 0, 0, 0, 0, 0, 0, 3⟩, .s 60 4]⟩,
    ⟨2, 0, 5, 6, [[.g 5 5, .s 61], [.s 1, .s 1], [.s 6, .s 6], [.s 13, .s 13], [.s 14, .s 14]], [.f ⟨5, 5, 0, 0, 0, 0, 0, 0, 3⟩, .s 61 3]⟩,
    ⟨2, 0, 6, 6, [[.g 5 5, .s 61], [.g 5 6, .s 62], [.g 5 7, .s 63], [.s 5, .s 5], [.s 7, .s 7], [.s 14, .s 14]], [.f ⟨5, 5, 0, 0, 0, 0, 0, 0, 4⟩, .s 61 4]⟩,
    ⟨2, 0, 7, 7, [[.g 5 7, .s 63], [.s 4, .s 4], [.s 6, .s 6], [.s 12, .s 12], [.s 14, .s 14], [.s 15, .s 15]], [.f ⟨5, 7, 0, 0, 0, 0, 0, 0, 5⟩, .s 63 5]⟩,
    ⟨3, 0, 0, 3, [[.s 0, .s 0], [.g 17 4, .f ⟨18, 52, 0, 0, 0, 1, 0, 0, 0⟩], [.s 10, .s 10], [.s 16, .s 16]], [.s 0 3, .s 0 3]⟩,
    ⟨3, 0, 1, 6, [[.s 1, .s 1], [.s 11, .s 11], [.s 13, .s 13], [.s 17, .s 17]], [.s 1 3, .s 1 3]⟩,
    ⟨3, 0, 2, 4, [[.s 2, .s 2], [.s 3, .s 3], [.s 8, .s 8], [.s 11, .s 11], [.s 18, .s 18]], [.s 2 4, .s 2 4]⟩,
    ⟨3, 0, 3, 5, [[.s 3, .s 3], [.s 9, .s 9], [.s 10, .s 10], [.s 18, .s 18], [.s 19, .s 19]], [.s 3 4, .s 3 4]⟩,
    ⟨3, 0, 4, 8, [[.s 4, .s 4], [.s 7, .s 7], [.s 15, .s 15], [.g 19 0, .f ⟨20, 48, 1, 0, 0, 0, 0, 0, 0⟩], [.s 20, .s 20]], [.s 4 4, .s 4 4]⟩,
    ⟨3, 0, 5, 7, [[.s 5, .s 5], [.s 9, .s 9], [.s 14, .s 14], [.s 21, .s 21], [.s 22, .s 22]], [.s 5 3, .s 5 3]⟩,
    ⟨3, 0, 6, 7, [[.s 5, .s 5], [.s 6, .s 6], [.s 7, .s 7], [.s 13, .s 13], [.s 15, .s 15], [.s 22, .s 22]], [.s 5 4, .s 5 4]⟩,
    ⟨3, 0, 7, 8, [[.s 7, .s 7], [.s 12, .s 12], [.s 14, .s 14], [.s 20, .s 20], [.s 22, .s 22], [.s 23, .s 23]], [.s 7 5, .s 7 5]⟩,
    ⟨4, 0, 0, 4, [[.s 8, .s 8], [.g 17 12, .f ⟨18, 60, 0, 0, 0, 1, 0, 0, 0⟩], [.s 18, .s 18], [.s 24, .s 24]], [.s 8 3, .s 8 3]⟩,
    ⟨4, 0, 1, 7, [[.s 9, .s 9], [.s 19, .s 19], [.s 21, .s 21], [.s 25, .s 25]], [.s 9 3, .s 9 3]⟩,
    ⟨4, 0, 2, 5, [[.s 10, .s 10], [.s 11, .s 11], [.s 16, .s 16], [.s 19, .s 19], [.s 26, .s 26]], [.s 10 4, .s 10 4]⟩,
    ⟨4, 0, 3, 6, [[.s 11, .s 11], [.s 17, .s 17], [.s 18, .s 18], [.s 26, .s 26], [.s 27, .s 27]], [.s 11 4, .s 11 4]⟩,
    ⟨4, 0, 4, 9, [[.s 12, .s 12], [.s 15, .s 15], [.s 23, .s 23], [.g 19 8, .f ⟨20, 56, 1, 0, 0, 0, 0, 0, 0⟩], [.s 28, .s 28]], [.s 12 4, .s 12 4]⟩,
    ⟨4, 0, 5, 8, [[.s 13, .s 13], [.s 17, .s 17], [.s 22, .s 22], [.s 29, .s 29], [.s 30, .s 30]], [.s 13 3, .s 13 3]⟩,
    ⟨4, 0, 6, 8, [[.s 13, .s 13], [.s 14, .s 14], [.s 15, .s 15], [.s 21, .s 21], [.s 23, .s 23], [.s 30, .s 30]], [.s 13 4, .s 13 4]⟩,
    ⟨4, 0, 7, 9, [[.s 15, .s 15], [.s 20, .s 20], [.s 22, .s 22], [.s 28, .s 28], [.s 30, .s 30], [.s 31, .s 31]], [.s 15 5, .s 15 5]⟩,
    ⟨5, 0, 0, 5, [[.s 16, .s 16], [.g 18 4, .f ⟨18, 4, 0, 0, 0, 1, 0, 1, 0⟩], [.s 26, .s 26], [.s 32, .s 32]], [.s 16 3, .s 16 3]⟩,
    ⟨5, 0, 1, 8, [[.s 17, .s 17], [.s 27, .s 27], [.s 29, .s 29], [.s 33, .s 33]], [.s 17 3, .s 17 3]⟩,
    ⟨5, 0, 2, 6, [[.s 18, .s 18], [.s 19, .s 19], [.s 24, .s 24], [.s 27, .s 27], [.s 34, .s 34]], [.s 18 4, .s 18 4]⟩,
    ⟨5, 0, 3, 7, [[.s 19, .s 19], [.s 25, .s 25], [.s 26, .s 26], [.s 34, .s 34], [.s 35, .s 35]], [.s 19 4, .s 19 4]⟩,
    ⟨5, 0, 4, 10, [[.s 20, .s 20], [.s 23, .s 23], [.s 31, .s 31], [.g 20 0, .f ⟨20, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.s 36, .s 36]], [.s 20 4, .s 20 4]⟩,
    ⟨5, 0, 5, 9, [[.s 21, .s 21], [.s 25, .s 25], [.s 30, .s 30], [.s 37, .s 37], [.s 38, .s 38]], [.s 21 3, .s 21 3]⟩,
    ⟨5, 0, 6, 9, [[.s 21, .s 21], [.s 22, .s 22], [.s 23, .s 23], [.s 29, .s 29], [.s 31, .s 31], [.s 38, .s 38]], [.s 21 4, .s 21 4]⟩,
    ⟨5, 0, 7, 10, [[.s 23, .s 23], [.s 28, .s 28], [.s 30, .s 30], [.s 36, .s 36], [.s 38, .s 38], [.s 39, .s 39]], [.s 23 5, .s 23 5]⟩,
    ⟨6, 0, 0, 6, [[.s 24, .s 24], [.g 18 12, .f ⟨18, 12, 0, 0, 0, 1, 0, 1, 0⟩], [.s 34, .s 34], [.s 40, .s 40]], [.s 24 3, .s 24 3]⟩,
    ⟨6, 0, 1, 9, [[.s 25, .s 25], [.s 35, .s 35], [.s 37, .s 37], [.s 41, .s 41]], [.s 25 3, .s 25 3]⟩,
    ⟨6, 0, 2, 7, [[.s 26, .s 26], [.s 27, .s 27], [.s 32, .s 32], [.s 35, .s 35], [.s 42, .s 42]], [.s 26 4, .s 26 4]⟩,
    ⟨6, 0, 3, 8, [[.s 27, .s 27], [.s 33, .s 33], [.s 34, .s 34], [.s 42, .s 42], [.s 43, .s 43]], [.s 27 4, .s 27 4]⟩,
    ⟨6, 0, 4, 11, [[.s 28, .s 28], [.s 31, .s 31], [.s 39, .s 39], [.g 20 8, .f ⟨20, 8, 1, 0, 1, 0, 0, 0, 0⟩], [.s 44, .s 44]], [.s 28 4, .s 28 4]⟩,
    ⟨6, 0, 5, 10, [[.s 29, .s 29], [.s 33, .s 33], [.s 38, .s 38], [.s 45, .s 45], [.s 46, .s 46]], [.s 29 3, .s 29 3]⟩,
    ⟨6, 0, 6, 10, [[.s 29, .s 29], [.s 30, .s 30], [.s 31, .s 31], [.s 37, .s 37], [.s 39, .s 39], [.s 46, .s 46]], [.s 29 4, .s 29 4]⟩,
    ⟨6, 0, 7, 11, [[.s 31, .s 31], [.s 36, .s 36], [.s 38, .s 38], [.s 44, .s 44], [.s 46, .s 46], [.s 47, .s 47]], [.s 31 5, .s 31 5]⟩,
    ⟨7, 0, 0, 7, [[.s 32, .s 32], [.g 18 20, .f ⟨18, 20, 0, 0, 0, 1, 0, 1, 0⟩], [.s 42, .s 42], [.s 48, .s 48]], [.s 32 3, .s 32 3]⟩,
    ⟨7, 0, 1, 10, [[.s 33, .s 33], [.s 43, .s 43], [.s 45, .s 45], [.s 49, .s 49]], [.s 33 3, .s 33 3]⟩,
    ⟨7, 0, 2, 8, [[.s 34, .s 34], [.s 35, .s 35], [.s 40, .s 40], [.s 43, .s 43], [.s 50, .s 50]], [.s 34 4, .s 34 4]⟩,
    ⟨7, 0, 3, 9, [[.s 35, .s 35], [.s 41, .s 41], [.s 42, .s 42], [.s 50, .s 50], [.s 51, .s 51]], [.s 35 4, .s 35 4]⟩,
    ⟨7, 0, 4, 12, [[.s 36, .s 36], [.s 39, .s 39], [.s 47, .s 47], [.g 20 16, .f ⟨20, 16, 1, 0, 1, 0, 0, 0, 0⟩], [.s 52, .s 52]], [.s 36 4, .s 36 4]⟩,
    ⟨7, 0, 5, 11, [[.s 37, .s 37], [.s 41, .s 41], [.s 46, .s 46], [.s 53, .s 53], [.s 54, .s 54]], [.s 37 3, .s 37 3]⟩,
    ⟨7, 0, 6, 11, [[.s 37, .s 37], [.s 38, .s 38], [.s 39, .s 39], [.s 45, .s 45], [.s 47, .s 47], [.s 54, .s 54]], [.s 37 4, .s 37 4]⟩,
    ⟨7, 0, 7, 12, [[.s 39, .s 39], [.s 44, .s 44], [.s 46, .s 46], [.s 52, .s 52], [.s 54, .s 54], [.s 55, .s 55]], [.s 39 5, .s 39 5]⟩,
    ⟨8, 0, 0, 8, [[.s 40, .s 40], [.g 18 28, .f ⟨18, 28, 0, 0, 0, 1, 0, 1, 0⟩], [.s 50, .s 50], [.s 56, .s 56]], [.s 40 3, .s 40 3]⟩,
    ⟨8, 0, 1, 11, [[.s 41, .s 41], [.s 51, .s 51], [.s 53, .s 53], [.s 57, .s 57]], [.s 41 3, .s 41 3]⟩,
    ⟨8, 0, 2, 9, [[.s 42, .s 42], [.s 43, .s 43], [.s 48, .s 48], [.s 51, .s 51], [.s 58, .s 58]], [.s 42 4, .s 42 4]⟩,
    ⟨8, 0, 3, 10, [[.s 43, .s 43], [.s 49, .s 49], [.s 50, .s 50], [.s 58, .s 58], [.s 59, .s 59]], [.s 43 4, .s 43 4]⟩,
    ⟨8, 0, 4, 13, [[.s 44, .s 44], [.s 47, .s 47], [.s 55, .s 55], [.g 20 24, .f ⟨20, 24, 1, 0, 1, 0, 0, 0, 0⟩], [.s 60, .s 60]], [.s 44 4, .s 44 4]⟩,
    ⟨8, 0, 5, 12, [[.s 45, .s 45], [.s 49, .s 49], [.s 54, .s 54], [.s 61, .s 61], [.s 62, .s 62]], [.s 45 3, .s 45 3]⟩,
    ⟨8, 0, 6, 12, [[.s 45, .s 45], [.s 46, .s 46], [.s 47, .s 47], [.s 53, .s 53], [.s 55, .s 55], [.s 62, .s 62]], [.s 45 4, .s 45 4]⟩,
    ⟨8, 0, 7, 13, [[.s 47, .s 47], [.s 52, .s 52], [.s 54, .s 54], [.s 60, .s 60], [.s 62, .s 62], [.s 63, .s 63]], [.s 47 5, .s 47 5]⟩,
    ⟨9, 0, 0, 9, [[.s 48, .s 48], [.g 18 36, .f ⟨18, 36, 0, 0, 0, 1, 0, 1, 0⟩], [.s 58, .s 58], [.s 0, .s 0]], [.s 48 3, .s 48 3]⟩,
    ⟨9, 0, 1, 12, [[.s 49, .s 49], [.s 59, .s 59], [.s 61, .s 61], [.s 1, .s 1]], [.s 49 3, .s 49 3]⟩,
    ⟨9, 0, 2, 10, [[.s 50, .s 50], [.s 51, .s 51], [.s 56, .s 56], [.s 59, .s 59], [.s 2, .s 2]], [.s 50 4, .s 50 4]⟩,
    ⟨9, 0, 3, 11, [[.s 51, .s 51], [.s 57, .s 57], [.s 58, .s 58], [.s 2, .s 2], [.s 3, .s 3]], [.s 51 4, .s 51 4]⟩,
    ⟨9, 0, 4, 14, [[.s 52, .s 52], [.s 55, .s 55], [.s 63, .s 63], [.g 20 32, .f ⟨20, 32, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4, .s 4]], [.s 52 4, .s 52 4]⟩,
    ⟨9, 0, 5, 13, [[.s 53, .s 53], [.s 57, .s 57], [.s 62, .s 62], [.s 5, .s 5], [.s 6, .s 6]], [.s 53 3, .s 53 3]⟩,
    ⟨9, 0, 6, 13, [[.s 53, .s 53], [.s 54, .s 54], [.s 55, .s 55], [.s 61, .s 61], [.s 63, .s 63], [.s 6, .s 6]], [.s 53 4, .s 53 4]⟩,
    ⟨9, 0, 7, 14, [[.s 55, .s 55], [.s 60, .s 60], [.s 62, .s 62], [.s 4, .s 4], [.s 6, .s 6], [.s 7, .s 7]], [.s 55 5, .s 55 5]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(-1, 2, 0), (1, -2, 0), (2, 1, 1), (-2, -1, -5)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨2, 1, 0, 8, [[.g 22 0], [.g 6 4], [.s 2], [.g 19 0]], [.f ⟨6, 4, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨2, 1, 1, 11, [[.g 22 1], [.s 3], [.s 5], [.g 19 1]], [.s 3 1]⟩,
    ⟨2, 1, 2, 9, [[.g 22 2], [.g 22 3], [.s 0], [.s 3], [.g 19 2]], [.s 0 2]⟩,
    ⟨2, 1, 3, 10, [[.g 22 3], [.s 1], [.s 2], [.g 19 2], [.g 19 3]], [.s 2 3]⟩,
    ⟨2, 1, 4, 15, [[.g 22 4], [.g 22 7], [.s 7], [.g 22 8], [.g 19 4]], [.f ⟨22, 7, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨2, 1, 5, 12, [[.g 22 5], [.s 1], [.s 6], [.g 19 5], [.g 19 6]], [.s 1 2]⟩,
    ⟨2, 1, 6, 13, [[.g 22 5], [.g 22 6], [.g 22 7], [.s 5], [.s 7], [.g 19 6]], [.f ⟨22, 5, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨2, 1, 7, 14, [[.g 22 7], [.s 4], [.s 6], [.g 19 4], [.g 19 6], [.g 19 7]], [.s 6 4]⟩]⟩,
  ⟨1, 2, 1, 0, 0, [(-1, 2, 0), (1, -2, 0), (2, 1, 10)], 2, 1, 10, 5, 0, 0, 0, 0,
   [⟨4, 2, 0, 16, [[.f ⟨22, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨22, 0, 1, 0, 2, 0, 0, 0, 0⟩], [.g 19 12, .f ⟨19, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2, .s 2], [.f ⟨19, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 0, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨19, 12, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨19, 12, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨4, 2, 1, 19, [[.f ⟨22, 1, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨22, 1, 1, 0, 2, 0, 0, 0, 0⟩], [.s 3, .s 3], [.s 5, .s 5], [.f ⟨19, 1, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 1, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 3 1, .s 3 1]⟩,
    ⟨4, 2, 2, 17, [[.f ⟨22, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨22, 2, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨22, 3, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨22, 3, 1, 0, 2, 0, 0, 0, 0⟩], [.s 0, .s 0], [.s 3, .s 3], [.f ⟨19, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 2, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 0 2, .s 0 2]⟩,
    ⟨4, 2, 3, 18, [[.f ⟨22, 3, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨22, 3, 1, 0, 2, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 2, .s 2], [.f ⟨19, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 2, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨19, 3, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 3, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 2 3, .s 2 3]⟩,
    ⟨4, 2, 4, 23, [[.f ⟨22, 4, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨22, 4, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨22, 7, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨22, 7, 1, 0, 2, 0, 0, 0, 0⟩], [.s 7, .s 7], [.f ⟨22, 8, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨22, 8, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨19, 4, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 4, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨22, 7, 0, 0, 1, 0, 0, 0, 3⟩, .f ⟨22, 7, 1, 0, 2, 0, 0, 0, 3⟩]⟩,
    ⟨4, 2, 5, 20, [[.f ⟨22, 5, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨22, 5, 1, 0, 2, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 6, .s 6], [.f ⟨19, 5, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 5, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨19, 6, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 6, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 1 2, .s 1 2]⟩,
    ⟨4, 2, 6, 21, [[.f ⟨22, 5, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨22, 5, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨22, 6, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨22, 6, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨22, 7, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨22, 7, 1, 0, 2, 0, 0, 0, 0⟩], [.s 5, .s 5], [.s 7, .s 7], [.f ⟨19, 6, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 6, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨22, 5, 0, 0, 1, 0, 0, 0, 4⟩, .f ⟨22, 5, 1, 0, 2, 0, 0, 0, 4⟩]⟩,
    ⟨4, 2, 7, 22, [[.f ⟨22, 7, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨22, 7, 1, 0, 2, 0, 0, 0, 0⟩], [.s 4, .s 4], [.s 6, .s 6], [.f ⟨19, 4, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 4, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨19, 6, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 6, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨19, 7, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 7, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 6 4, .s 6 4]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(-1, -2, 0), (1, 2, 0), (-2, 1, 1), (2, -1, -5)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-2, 1, 0, 8, [[.g 25 8], [.g 12 4], [.s 2], [.g 23 8]], [.f ⟨12, 4, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨-2, 1, 1, 11, [[.g 25 9], [.s 3], [.s 5], [.g 23 9]], [.s 3 1]⟩,
    ⟨-2, 1, 2, 9, [[.g 25 10], [.g 25 11], [.s 0], [.s 3], [.g 23 10]], [.s 0 2]⟩,
    ⟨-2, 1, 3, 10, [[.g 25 11], [.s 1], [.s 2], [.g 23 10], [.g 23 11]], [.s 2 3]⟩,
    ⟨-2, 1, 4, 15, [[.g 25 12], [.g 25 15], [.s 7], [.g 23 0], [.g 23 12]], [.f ⟨25, 15, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨-2, 1, 5, 12, [[.g 25 13], [.s 1], [.s 6], [.g 23 13], [.g 23 14]], [.s 1 2]⟩,
    ⟨-2, 1, 6, 13, [[.g 25 13], [.g 25 14], [.g 25 15], [.s 5], [.s 7], [.g 23 14]], [.f ⟨25, 13, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨-2, 1, 7, 14, [[.g 25 15], [.s 4], [.s 6], [.g 23 12], [.g 23 14], [.g 23 15]], [.s 6 4]⟩]⟩,
  ⟨1, -2, 1, 0, 0, [(-1, -2, 0), (1, 2, 0), (-2, 1, 10)], -2, 1, 10, 5, 0, 0, 0, 0,
   [⟨-4, 2, 0, 16, [[.f ⟨25, 8, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 8, 1, 0, 2, 0, 0, 0, 0⟩], [.g 25 4, .f ⟨25, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2, .s 2], [.f ⟨23, 8, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨23, 8, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨25, 4, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨25, 4, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨-4, 2, 1, 19, [[.f ⟨25, 9, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 9, 1, 0, 2, 0, 0, 0, 0⟩], [.s 3, .s 3], [.s 5, .s 5], [.f ⟨23, 9, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨23, 9, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 3 1, .s 3 1]⟩,
    ⟨-4, 2, 2, 17, [[.f ⟨25, 10, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 10, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨25, 11, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 11, 1, 0, 2, 0, 0, 0, 0⟩], [.s 0, .s 0], [.s 3, .s 3], [.f ⟨23, 10, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨23, 10, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 0 2, .s 0 2]⟩,
    ⟨-4, 2, 3, 18, [[.f ⟨25, 11, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 11, 1, 0, 2, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 2, .s 2], [.f ⟨23, 10, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨23, 10, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨23, 11, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨23, 11, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 2 3, .s 2 3]⟩,
    ⟨-4, 2, 4, 23, [[.f ⟨25, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 12, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨25, 15, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 15, 1, 0, 2, 0, 0, 0, 0⟩], [.s 7, .s 7], [.f ⟨23, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨23, 0, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨23, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨23, 12, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨25, 15, 0, 0, 1, 0, 0, 0, 3⟩, .f ⟨25, 15, 1, 0, 2, 0, 0, 0, 3⟩]⟩,
    ⟨-4, 2, 5, 20, [[.f ⟨25, 13, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 13, 1, 0, 2, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 6, .s 6], [.f ⟨23, 13, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨23, 13, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨23, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨23, 14, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 1 2, .s 1 2]⟩,
    ⟨-4, 2, 6, 21, [[.f ⟨25, 13, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 13, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨25, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 14, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨25, 15, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 15, 1, 0, 2, 0, 0, 0, 0⟩], [.s 5, .s 5], [.s 7, .s 7], [.f ⟨23, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨23, 14, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨25, 13, 0, 0, 1, 0, 0, 0, 4⟩, .f ⟨25, 13, 1, 0, 2, 0, 0, 0, 4⟩]⟩,
    ⟨-4, 2, 7, 22, [[.f ⟨25, 15, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 15, 1, 0, 2, 0, 0, 0, 0⟩], [.s 4, .s 4], [.s 6, .s 6], [.f ⟨23, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨23, 12, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨23, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨23, 14, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨23, 15, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨23, 15, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 6 4, .s 6 4]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 1), (1, 0, -1)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-1, 0, 0, 1, [[.g 12 0], [.g 14 12], [.s 2], [.g 0 0]], [.g 0 0]⟩,
    ⟨-1, 0, 1, 3, [[.g 12 1], [.s 3], [.s 5], [.g 0 1]], [.s 3 1]⟩,
    ⟨-1, 0, 2, 2, [[.g 12 2], [.g 12 3], [.s 0], [.s 3], [.g 0 2]], [.s 0 2]⟩,
    ⟨-1, 0, 3, 2, [[.g 12 3], [.s 1], [.s 2], [.g 0 2], [.g 0 3]], [.f ⟨0, 2, 0, 0, 0, 0, 0, 0, 1⟩]⟩,
    ⟨-1, 0, 4, 7, [[.g 12 4], [.g 12 7], [.s 7], [.g 23 8], [.g 0 4]], [.f ⟨12, 7, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨-1, 0, 5, 4, [[.g 12 5], [.s 1], [.s 6], [.g 0 5], [.g 0 6]], [.s 1 2]⟩,
    ⟨-1, 0, 6, 5, [[.g 12 5], [.g 12 6], [.g 12 7], [.s 5], [.s 7], [.g 0 6]], [.s 5 2]⟩,
    ⟨-1, 0, 7, 6, [[.g 12 7], [.s 4], [.s 6], [.g 0 4], [.g 0 6], [.g 0 7]], [.s 6 4]⟩]⟩,
  ⟨1, -8, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 2)], -1, 0, 2, 8, 0, 0, 0, 0,
   [⟨-2, 0, 0, 2, [[.s 8, .s 8], [.g 1 4, .f ⟨28, 20, 1, 0, 0, 0, 0, 0, 0⟩], [.s 2, .s 2], [.g 11 0, .s 56]], [.g 11 0, .s 56]⟩,
    ⟨-2, 0, 1, 4, [[.s 9, .s 9], [.s 3, .s 3], [.s 5, .s 5], [.g 11 1, .s 57]], [.s 3 1, .s 3 1]⟩,
    ⟨-2, 0, 2, 3, [[.s 10, .s 10], [.s 11, .s 11], [.s 0, .s 0], [.s 3, .s 3], [.g 11 2, .s 58]], [.s 0 2, .s 0 2]⟩,
    ⟨-2, 0, 3, 3, [[.s 11, .s 11], [.s 1, .s 1], [.s 2, .s 2], [.g 11 2, .s 58], [.g 11 3, .s 59]], [.f ⟨11, 2, 0, 0, 0, 0, 0, 0, 1⟩, .s 58 1]⟩,
    ⟨-2, 0, 4, 7, [[.s 12, .s 12], [.s 15, .s 15], [.s 7, .s 7], [.g 9 0, .f ⟨26, 16, 0, 0, 0, 1, 0, 0, 0⟩], [.g 11 4, .s 60]], [.s 7 1, .s 7 1]⟩,
    ⟨-2, 0, 5, 5, [[.s 13, .s 13], [.s 1, .s 1], [.s 6, .s 6], [.g 11 5, .s 61], [.g 11 6, .s 62]], [.s 1 2, .s 1 2]⟩,
    ⟨-2, 0, 6, 6, [[.s 13, .s 13], [.s 14, .s 14], [.s 15, .s 15], [.s 5, .s 5], [.s 7, .s 7], [.g 11 6, .s 62]], [.s 5 2, .s 5 2]⟩,
    ⟨-2, 0, 7, 6, [[.s 15, .s 15], [.s 4, .s 4], [.s 6, .s 6], [.g 11 4, .s 60], [.g 11 6, .s 62], [.g 11 7, .s 63]], [.f ⟨11, 6, 0, 0, 0, 0, 0, 0, 2⟩, .s 62 2]⟩,
    ⟨-3, 0, 0, 3, [[.s 16, .s 16], [.g 27 12, .f ⟨28, 12, 1, 0, 0, 0, 0, 0, 0⟩], [.s 10, .s 10], [.s 0, .s 0]], [.s 0, .s 0]⟩,
    ⟨-3, 0, 1, 5, [[.s 17, .s 17], [.s 11, .s 11], [.s 13, .s 13], [.s 1, .s 1]], [.s 11 1, .s 11 1]⟩,
    ⟨-3, 0, 2, 4, [[.s 18, .s 18], [.s 19, .s 19], [.s 8, .s 8], [.s 11, .s 11], [.s 2, .s 2]], [.s 8 2, .s 8 2]⟩,
    ⟨-3, 0, 3, 4, [[.s 19, .s 19], [.s 9, .s 9], [.s 10, .s 10], [.s 2, .s 2], [.s 3, .s 3]], [.s 2 1, .s 2 1]⟩,
    ⟨-3, 0, 4, 8, [[.s 20, .s 20], [.s 23, .s 23], [.s 15, .s 15], [.g 25 8, .f ⟨26, 8, 0, 0, 0, 1, 0, 0, 0⟩], [.s 4, .s 4]], [.s 15 1, .s 15 1]⟩,
    ⟨-3, 0, 5, 6, [[.s 21, .s 21], [.s 9, .s 9], [.s 14, .s 14], [.s 5, .s 5], [.s 6, .s 6]], [.s 9 2, .s 9 2]⟩,
    ⟨-3, 0, 6, 7, [[.s 21, .s 21], [.s 22, .s 22], [.s 23, .s 23], [.s 13, .s 13], [.s 15, .s 15], [.s 6, .s 6]], [.s 13 2, .s 13 2]⟩,
    ⟨-3, 0, 7, 7, [[.s 23, .s 23], [.s 12, .s 12], [.s 14, .s 14], [.s 4, .s 4], [.s 6, .s 6], [.s 7, .s 7]], [.s 6 2, .s 6 2]⟩,
    ⟨-4, 0, 0, 4, [[.s 24, .s 24], [.g 27 4, .f ⟨28, 4, 1, 0, 0, 0, 0, 0, 0⟩], [.s 18, .s 18], [.s 8, .s 8]], [.s 8, .s 8]⟩,
    ⟨-4, 0, 1, 6, [[.s 25, .s 25], [.s 19, .s 19], [.s 21, .s 21], [.s 9, .s 9]], [.s 19 1, .s 19 1]⟩,
    ⟨-4, 0, 2, 5, [[.s 26, .s 26], [.s 27, .s 27], [.s 16, .s 16], [.s 19, .s 19], [.s 10, .s 10]], [.s 16 2, .s 16 2]⟩,
    ⟨-4, 0, 3, 5, [[.s 27, .s 27], [.s 17, .s 17], [.s 18, .s 18], [.s 10, .s 10], [.s 11, .s 11]], [.s 10 1, .s 10 1]⟩,
    ⟨-4, 0, 4, 9, [[.s 28, .s 28], [.s 31, .s 31], [.s 23, .s 23], [.g 25 0, .f ⟨26, 0, 0, 0, 0, 1, 0, 0, 0⟩], [.s 12, .s 12]], [.s 23 1, .s 23 1]⟩,
    ⟨-4, 0, 5, 7, [[.s 29, .s 29], [.s 17, .s 17], [.s 22, .s 22], [.s 13, .s 13], [.s 14, .s 14]], [.s 17 2, .s 17 2]⟩,
    ⟨-4, 0, 6, 8, [[.s 29, .s 29], [.s 30, .s 30], [.s 31, .s 31], [.s 21, .s 21], [.s 23, .s 23], [.s 14, .s 14]], [.s 21 2, .s 21 2]⟩,
    ⟨-4, 0, 7, 8, [[.s 31, .s 31], [.s 20, .s 20], [.s 22, .s 22], [.s 12, .s 12], [.s 14, .s 14], [.s 15, .s 15]], [.s 14 2, .s 14 2]⟩,
    ⟨-5, 0, 0, 5, [[.s 32, .s 32], [.g 28 60, .f ⟨28, 60, 1, 0, 1, 0, 0, 0, 0⟩], [.s 26, .s 26], [.s 16, .s 16]], [.s 16, .s 16]⟩,
    ⟨-5, 0, 1, 7, [[.s 33, .s 33], [.s 27, .s 27], [.s 29, .s 29], [.s 17, .s 17]], [.s 27 1, .s 27 1]⟩,
    ⟨-5, 0, 2, 6, [[.s 34, .s 34], [.s 35, .s 35], [.s 24, .s 24], [.s 27, .s 27], [.s 18, .s 18]], [.s 24 2, .s 24 2]⟩,
    ⟨-5, 0, 3, 6, [[.s 35, .s 35], [.s 25, .s 25], [.s 26, .s 26], [.s 18, .s 18], [.s 19, .s 19]], [.s 18 1, .s 18 1]⟩,
    ⟨-5, 0, 4, 10, [[.s 36, .s 36], [.s 39, .s 39], [.s 31, .s 31], [.g 26 56, .f ⟨26, 56, 0, 0, 0, 1, 0, 1, 0⟩], [.s 20, .s 20]], [.s 31 1, .s 31 1]⟩,
    ⟨-5, 0, 5, 8, [[.s 37, .s 37], [.s 25, .s 25], [.s 30, .s 30], [.s 21, .s 21], [.s 22, .s 22]], [.s 25 2, .s 25 2]⟩,
    ⟨-5, 0, 6, 9, [[.s 37, .s 37], [.s 38, .s 38], [.s 39, .s 39], [.s 29, .s 29], [.s 31, .s 31], [.s 22, .s 22]], [.s 29 2, .s 29 2]⟩,
    ⟨-5, 0, 7, 9, [[.s 39, .s 39], [.s 28, .s 28], [.s 30, .s 30], [.s 20, .s 20], [.s 22, .s 22], [.s 23, .s 23]], [.s 22 2, .s 22 2]⟩,
    ⟨-6, 0, 0, 6, [[.s 40, .s 40], [.g 28 52, .f ⟨28, 52, 1, 0, 1, 0, 0, 0, 0⟩], [.s 34, .s 34], [.s 24, .s 24]], [.s 24, .s 24]⟩,
    ⟨-6, 0, 1, 8, [[.s 41, .s 41], [.s 35, .s 35], [.s 37, .s 37], [.s 25, .s 25]], [.s 35 1, .s 35 1]⟩,
    ⟨-6, 0, 2, 7, [[.s 42, .s 42], [.s 43, .s 43], [.s 32, .s 32], [.s 35, .s 35], [.s 26, .s 26]], [.s 32 2, .s 32 2]⟩,
    ⟨-6, 0, 3, 7, [[.s 43, .s 43], [.s 33, .s 33], [.s 34, .s 34], [.s 26, .s 26], [.s 27, .s 27]], [.s 26 1, .s 26 1]⟩,
    ⟨-6, 0, 4, 11, [[.s 44, .s 44], [.s 47, .s 47], [.s 39, .s 39], [.g 26 48, .f ⟨26, 48, 0, 0, 0, 1, 0, 1, 0⟩], [.s 28, .s 28]], [.s 39 1, .s 39 1]⟩,
    ⟨-6, 0, 5, 9, [[.s 45, .s 45], [.s 33, .s 33], [.s 38, .s 38], [.s 29, .s 29], [.s 30, .s 30]], [.s 33 2, .s 33 2]⟩,
    ⟨-6, 0, 6, 10, [[.s 45, .s 45], [.s 46, .s 46], [.s 47, .s 47], [.s 37, .s 37], [.s 39, .s 39], [.s 30, .s 30]], [.s 37 2, .s 37 2]⟩,
    ⟨-6, 0, 7, 10, [[.s 47, .s 47], [.s 36, .s 36], [.s 38, .s 38], [.s 28, .s 28], [.s 30, .s 30], [.s 31, .s 31]], [.s 30 2, .s 30 2]⟩,
    ⟨-7, 0, 0, 7, [[.s 48, .s 48], [.g 28 44, .f ⟨28, 44, 1, 0, 1, 0, 0, 0, 0⟩], [.s 42, .s 42], [.s 32, .s 32]], [.s 32, .s 32]⟩,
    ⟨-7, 0, 1, 9, [[.s 49, .s 49], [.s 43, .s 43], [.s 45, .s 45], [.s 33, .s 33]], [.s 43 1, .s 43 1]⟩,
    ⟨-7, 0, 2, 8, [[.s 50, .s 50], [.s 51, .s 51], [.s 40, .s 40], [.s 43, .s 43], [.s 34, .s 34]], [.s 40 2, .s 40 2]⟩,
    ⟨-7, 0, 3, 8, [[.s 51, .s 51], [.s 41, .s 41], [.s 42, .s 42], [.s 34, .s 34], [.s 35, .s 35]], [.s 34 1, .s 34 1]⟩,
    ⟨-7, 0, 4, 12, [[.s 52, .s 52], [.s 55, .s 55], [.s 47, .s 47], [.g 26 40, .f ⟨26, 40, 0, 0, 0, 1, 0, 1, 0⟩], [.s 36, .s 36]], [.s 47 1, .s 47 1]⟩,
    ⟨-7, 0, 5, 10, [[.s 53, .s 53], [.s 41, .s 41], [.s 46, .s 46], [.s 37, .s 37], [.s 38, .s 38]], [.s 41 2, .s 41 2]⟩,
    ⟨-7, 0, 6, 11, [[.s 53, .s 53], [.s 54, .s 54], [.s 55, .s 55], [.s 45, .s 45], [.s 47, .s 47], [.s 38, .s 38]], [.s 45 2, .s 45 2]⟩,
    ⟨-7, 0, 7, 11, [[.s 55, .s 55], [.s 44, .s 44], [.s 46, .s 46], [.s 36, .s 36], [.s 38, .s 38], [.s 39, .s 39]], [.s 38 2, .s 38 2]⟩,
    ⟨-8, 0, 0, 8, [[.s 56, .s 56], [.g 28 36, .f ⟨28, 36, 1, 0, 1, 0, 0, 0, 0⟩], [.s 50, .s 50], [.s 40, .s 40]], [.s 40, .s 40]⟩,
    ⟨-8, 0, 1, 10, [[.s 57, .s 57], [.s 51, .s 51], [.s 53, .s 53], [.s 41, .s 41]], [.s 51 1, .s 51 1]⟩,
    ⟨-8, 0, 2, 9, [[.s 58, .s 58], [.s 59, .s 59], [.s 48, .s 48], [.s 51, .s 51], [.s 42, .s 42]], [.s 48 2, .s 48 2]⟩,
    ⟨-8, 0, 3, 9, [[.s 59, .s 59], [.s 49, .s 49], [.s 50, .s 50], [.s 42, .s 42], [.s 43, .s 43]], [.s 42 1, .s 42 1]⟩,
    ⟨-8, 0, 4, 13, [[.s 60, .s 60], [.s 63, .s 63], [.s 55, .s 55], [.g 26 32, .f ⟨26, 32, 0, 0, 0, 1, 0, 1, 0⟩], [.s 44, .s 44]], [.s 55 1, .s 55 1]⟩,
    ⟨-8, 0, 5, 11, [[.s 61, .s 61], [.s 49, .s 49], [.s 54, .s 54], [.s 45, .s 45], [.s 46, .s 46]], [.s 49 2, .s 49 2]⟩,
    ⟨-8, 0, 6, 12, [[.s 61, .s 61], [.s 62, .s 62], [.s 63, .s 63], [.s 53, .s 53], [.s 55, .s 55], [.s 46, .s 46]], [.s 53 2, .s 53 2]⟩,
    ⟨-8, 0, 7, 12, [[.s 63, .s 63], [.s 52, .s 52], [.s 54, .s 54], [.s 44, .s 44], [.s 46, .s 46], [.s 47, .s 47]], [.s 46 2, .s 46 2]⟩,
    ⟨-9, 0, 0, 9, [[.s 0, .s 0], [.g 28 28, .f ⟨28, 28, 1, 0, 1, 0, 0, 0, 0⟩], [.s 58, .s 58], [.s 48, .s 48]], [.s 48, .s 48]⟩,
    ⟨-9, 0, 1, 11, [[.s 1, .s 1], [.s 59, .s 59], [.s 61, .s 61], [.s 49, .s 49]], [.s 59 1, .s 59 1]⟩,
    ⟨-9, 0, 2, 10, [[.s 2, .s 2], [.s 3, .s 3], [.s 56, .s 56], [.s 59, .s 59], [.s 50, .s 50]], [.s 56 2, .s 56 2]⟩,
    ⟨-9, 0, 3, 10, [[.s 3, .s 3], [.s 57, .s 57], [.s 58, .s 58], [.s 50, .s 50], [.s 51, .s 51]], [.s 50 1, .s 50 1]⟩,
    ⟨-9, 0, 4, 14, [[.s 4, .s 4], [.s 7, .s 7], [.s 63, .s 63], [.g 26 24, .f ⟨26, 24, 0, 0, 0, 1, 0, 1, 0⟩], [.s 52, .s 52]], [.s 63 1, .s 63 1]⟩,
    ⟨-9, 0, 5, 12, [[.s 5, .s 5], [.s 57, .s 57], [.s 62, .s 62], [.s 53, .s 53], [.s 54, .s 54]], [.s 57 2, .s 57 2]⟩,
    ⟨-9, 0, 6, 13, [[.s 5, .s 5], [.s 6, .s 6], [.s 7, .s 7], [.s 61, .s 61], [.s 63, .s 63], [.s 54, .s 54]], [.s 61 2, .s 61 2]⟩,
    ⟨-9, 0, 7, 13, [[.s 7, .s 7], [.s 60, .s 60], [.s 62, .s 62], [.s 52, .s 52], [.s 54, .s 54], [.s 55, .s 55]], [.s 54 2, .s 54 2]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(-1, -2, 1), (1, -2, 1), (1, 2, -2), (-1, 2, -2)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨0, -1, 0, 8, [[.g 14 8], [.g 16 20], [.s 2], [.g 15 0]], [.s 2 2]⟩,
    ⟨0, -1, 1, 5, [[.g 14 9], [.s 3], [.s 5], [.g 15 1]], [.s 5 1]⟩,
    ⟨0, -1, 2, 7, [[.g 14 10], [.g 14 11], [.s 0], [.s 3], [.g 15 2]], [.f ⟨14, 11, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨0, -1, 3, 6, [[.g 14 11], [.s 1], [.s 2], [.g 15 2], [.g 15 3]], [.s 1 1]⟩,
    ⟨0, -1, 4, 1, [[.g 14 12], [.g 14 15], [.s 7], [.g 0 0], [.g 15 4]], [.f ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩]⟩,
    ⟨0, -1, 5, 4, [[.g 14 13], [.s 1], [.s 6], [.g 15 5], [.g 15 6]], [.s 6 3]⟩,
    ⟨0, -1, 6, 3, [[.g 14 13], [.g 14 14], [.g 14 15], [.s 5], [.s 7], [.g 15 6]], [.f ⟨14, 15, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨0, -1, 7, 2, [[.g 14 15], [.s 4], [.s 6], [.g 15 4], [.g 15 6], [.g 15 7]], [.s 4 2]⟩]⟩,
  ⟨1, -2, -1, 0, 0, [(-1, -2, 3), (1, -2, 1), (-1, 2, -2)], -1, -2, 3, 4, 0, 0, 0, 0,
   [⟨-2, -2, 0, 16, [[.s 8, .s 8], [.f ⟨16, 20, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨16, 20, 1, 0, 2, 0, 0, 0, 0⟩], [.s 2, .s 2], [.g 16 0, .f ⟨16, 0, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 2 2, .s 2 2]⟩,
    ⟨-2, -2, 1, 13, [[.s 9, .s 9], [.s 3, .s 3], [.s 5, .s 5], [.g 16 1, .f ⟨16, 1, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 5 1, .s 5 1]⟩,
    ⟨-2, -2, 2, 15, [[.s 10, .s 10], [.s 11, .s 11], [.s 0, .s 0], [.s 3, .s 3], [.g 16 2, .f ⟨16, 2, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 11 3, .s 11 3]⟩,
    ⟨-2, -2, 3, 14, [[.s 11, .s 11], [.s 1, .s 1], [.s 2, .s 2], [.g 16 2, .f ⟨16, 2, 1, 0, 1, 0, 0, 0, 0⟩], [.g 16 3, .f ⟨16, 3, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 1 1, .s 1 1]⟩,
    ⟨-2, -2, 4, 9, [[.s 12, .s 12], [.s 15, .s 15], [.s 7, .s 7], [.g 1 0, .f ⟨2, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.g 16 4, .f ⟨16, 4, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨1, 0, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨2, 0, 1, 0, 0, 0, 0, 0, 1⟩]⟩,
    ⟨-2, -2, 5, 12, [[.s 13, .s 13], [.s 1, .s 1], [.s 6, .s 6], [.g 16 5, .f ⟨16, 5, 1, 0, 1, 0, 0, 0, 0⟩], [.g 16 6, .f ⟨16, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 6 3, .s 6 3]⟩,
    ⟨-2, -2, 6, 11, [[.s 13, .s 13], [.s 14, .s 14], [.s 15, .s 15], [.s 5, .s 5], [.s 7, .s 7], [.g 16 6, .f ⟨16, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 15 4, .s 15 4]⟩,
    ⟨-2, -2, 7, 10, [[.s 15, .s 15], [.s 4, .s 4], [.s 6, .s 6], [.g 16 4, .f ⟨16, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.g 16 6, .f ⟨16, 6, 1, 0, 1, 0, 0, 0, 0⟩], [.g 16 7, .f ⟨16, 7, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 4 2, .s 4 2]⟩,
    ⟨-1, -1, 0, 8, [[.g 1 0, .f ⟨2, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.g 16 4, .f ⟨16, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.s 10, .s 10], [.g 13 0, .s 0]], [.s 10 2, .s 10 2]⟩,
    ⟨-1, -1, 1, 5, [[.g 1 1, .f ⟨2, 1, 1, 0, 0, 0, 0, 0, 0⟩], [.s 11, .s 11], [.s 13, .s 13], [.g 13 1, .s 1]], [.s 13 1, .s 13 1]⟩,
    ⟨-1, -1, 2, 7, [[.g 1 2, .f ⟨2, 2, 1, 0, 0, 0, 0, 0, 0⟩], [.g 1 3, .f ⟨2, 3, 1, 0, 0, 0, 0, 0, 0⟩], [.s 8, .s 8], [.s 11, .s 11], [.g 13 2, .s 2]], [.f ⟨1, 3, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨2, 3, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨-1, -1, 3, 6, [[.g 1 3, .f ⟨2, 3, 1, 0, 0, 0, 0, 0, 0⟩], [.s 9, .s 9], [.s 10, .s 10], [.g 13 2, .s 2], [.g 13 3, .s 3]], [.s 9 1, .s 9 1]⟩,
    ⟨-1, -1, 4, 2, [[.g 1 4, .f ⟨2, 4, 1, 0, 0, 0, 0, 0, 0⟩], [.g 1 7, .f ⟨2, 7, 1, 0, 0, 0, 0, 0, 0⟩], [.s 15, .s 15], [.g 11 0, .f ⟨27, 8, 1, 0, 0, 0, 0, 0, 0⟩], [.g 13 4, .s 4]], [.f ⟨11, 0, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨27, 8, 1, 0, 0, 0, 0, 0, 1⟩]⟩,
    ⟨-1, -1, 5, 4, [[.g 1 5, .f ⟨2, 5, 1, 0, 0, 0, 0, 0, 0⟩], [.s 9, .s 9], [.s 14, .s 14], [.g 13 5, .s 5], [.g 13 6, .s 6]], [.s 14 3, .s 14 3]⟩,
    ⟨-1, -1, 6, 3, [[.g 1 5, .f ⟨2, 5, 1, 0, 0, 0, 0, 0, 0⟩], [.g 1 6, .f ⟨2, 6, 1, 0, 0, 0, 0, 0, 0⟩], [.g 1 7, .f ⟨2, 7, 1, 0, 0, 0, 0, 0, 0⟩], [.s 13, .s 13], [.s 15, .s 15], [.g 13 6, .s 6]], [.s 15 2, .s 15 2]⟩,
    ⟨-1, -1, 7, 2, [[.g 1 7, .f ⟨2, 7, 1, 0, 0, 0, 0, 0, 0⟩], [.s 12, .s 12], [.s 14, .s 14], [.g 13 4, .s 4], [.g 13 6, .s 6], [.g 13 7, .s 7]], [.f ⟨13, 4, 0, 0, 0, 0, 0, 0, 1⟩, .s 4 1]⟩]⟩,
  ⟨1, 2, -1, 0, 0, [(1, -2, 3), (-1, -2, 1), (1, 2, -2)], 1, -2, 3, 4, 0, 0, 0, 0,
   [⟨1, -1, 0, 8, [[.g 13 0, .s 8], [.g 16 28, .f ⟨16, 28, 0, 0, 0, 1, 0, 1, 0⟩], [.s 2, .s 2], [.g 3 0, .f ⟨4, 0, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 2 2, .s 2 2]⟩,
    ⟨1, -1, 1, 5, [[.g 13 1, .s 9], [.s 3, .s 3], [.s 5, .s 5], [.g 3 1, .f ⟨4, 1, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 5 1, .s 5 1]⟩,
    ⟨1, -1, 2, 7, [[.g 13 2, .s 10], [.g 13 3, .s 11], [.s 0, .s 0], [.s 3, .s 3], [.g 3 2, .f ⟨4, 2, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨13, 3, 0, 0, 0, 0, 0, 0, 3⟩, .s 11 3]⟩,
    ⟨1, -1, 3, 6, [[.g 13 3, .s 11], [.s 1, .s 1], [.s 2, .s 2], [.g 3 2, .f ⟨4, 2, 1, 0, 0, 0, 0, 0, 0⟩], [.g 3 3, .f ⟨4, 3, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 1 1, .s 1 1]⟩,
    ⟨1, -1, 4, 2, [[.g 13 4, .s 12], [.g 13 7, .s 15], [.s 7, .s 7], [.g 5 0, .f ⟨17, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.g 3 4, .f ⟨4, 4, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨13, 4, 0, 0, 0, 0, 0, 0, 4⟩, .s 12 4]⟩,
    ⟨1, -1, 5, 4, [[.g 13 5, .s 13], [.s 1, .s 1], [.s 6, .s 6], [.g 3 5, .f ⟨4, 5, 1, 0, 0, 0, 0, 0, 0⟩], [.g 3 6, .f ⟨4, 6, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 6 3, .s 6 3]⟩,
    ⟨1, -1, 6, 3, [[.g 13 5, .s 13], [.g 13 6, .s 14], [.g 13 7, .s 15], [.s 5, .s 5], [.s 7, .s 7], [.g 3 6, .f ⟨4, 6, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨13, 7, 0, 0, 0, 0, 0, 0, 4⟩, .s 15 4]⟩,
    ⟨1, -1, 7, 3, [[.g 13 7, .s 15], [.s 4, .s 4], [.s 6, .s 6], [.g 3 4, .f ⟨4, 4, 1, 0, 0, 0, 0, 0, 0⟩], [.g 3 6, .f ⟨4, 6, 1, 0, 0, 0, 0, 0, 0⟩], [.g 3 7, .f ⟨4, 7, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨13, 7, 0, 0, 0, 0, 0, 0, 5⟩, .s 15 5]⟩,
    ⟨2, -2, 0, 16, [[.g 16 24, .f ⟨16, 24, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨16, 20, 0, 0, 0, 0, 0, 1, 0⟩, .f ⟨16, 20, 0, 0, 0, 1, 0, 2, 0⟩], [.s 10, .s 10], [.s 0, .s 0]], [.s 10 2, .s 10 2]⟩,
    ⟨2, -2, 1, 13, [[.g 16 25, .f ⟨16, 25, 0, 0, 0, 1, 0, 1, 0⟩], [.s 11, .s 11], [.s 13, .s 13], [.s 1, .s 1]], [.s 13 1, .s 13 1]⟩,
    ⟨2, -2, 2, 15, [[.g 16 26, .f ⟨16, 26, 0, 0, 0, 1, 0, 1, 0⟩], [.g 16 27, .f ⟨16, 27, 0, 0, 0, 1, 0, 1, 0⟩], [.s 8, .s 8], [.s 11, .s 11], [.s 2, .s 2]], [.f ⟨16, 27, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨16, 27, 0, 0, 0, 1, 0, 1, 3⟩]⟩,
    ⟨2, -2, 3, 14, [[.g 16 27, .f ⟨16, 27, 0, 0, 0, 1, 0, 1, 0⟩], [.s 9, .s 9], [.s 10, .s 10], [.s 2, .s 2], [.s 3, .s 3]], [.s 9 1, .s 9 1]⟩,
    ⟨2, -2, 4, 9, [[.g 16 28, .f ⟨16, 28, 0, 0, 0, 1, 0, 1, 0⟩], [.g 16 31, .f ⟨16, 31, 0, 0, 0, 1, 0, 1, 0⟩], [.s 15, .s 15], [.g 3 0, .f ⟨4, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.s 4, .s 4]], [.f ⟨3, 0, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨4, 0, 1, 0, 0, 0, 0, 0, 1⟩]⟩,
    ⟨2, -2, 5, 12, [[.g 16 29, .f ⟨16, 29, 0, 0, 0, 1, 0, 1, 0⟩], [.s 9, .s 9], [.s 14, .s 14], [.s 5, .s 5], [.s 6, .s 6]], [.s 14 3, .s 14 3]⟩,
    ⟨2, -2, 6, 11, [[.g 16 29, .f ⟨16, 29, 0, 0, 0, 1, 0, 1, 0⟩], [.g 16 30, .f ⟨16, 30, 0, 0, 0, 1, 0, 1, 0⟩], [.g 16 31, .f ⟨16, 31, 0, 0, 0, 1, 0, 1, 0⟩], [.s 13, .s 13], [.s 15, .s 15], [.s 6, .s 6]], [.f ⟨16, 31, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨16, 31, 0, 0, 0, 1, 0, 1, 4⟩]⟩,
    ⟨2, -2, 7, 10, [[.g 16 31, .f ⟨16, 31, 0, 0, 0, 1, 0, 1, 0⟩], [.s 12, .s 12], [.s 14, .s 14], [.s 4, .s 4], [.s 6, .s 6], [.s 7, .s 7]], [.s 12 2, .s 12 2]⟩]⟩,
  ⟨2, -2, -1, 2, -1, [(-1, -2, 3), (1, -2, 3)], -1, -2, 3, 4, 1, -2, 3, 4,
   [⟨-1, -2, 0, 16, [[.g 14 0, .f ⟨14, 0, 1, 0, 1, 0, 0, 0, 0⟩, .s 8, .s 8], [.s 28, .s 28, .s 28, .s 28], [.s 2, .s 2, .s 2, .s 2], [.s 16, .s 16, .s 16, .s 16]], [.s 2 2, .s 2 2, .s 2 2, .s 2 2]⟩,
    ⟨-1, -2, 1, 13, [[.g 14 1, .f ⟨14, 1, 1, 0, 1, 0, 0, 0, 0⟩, .s 9, .s 9], [.s 3, .s 3, .s 3, .s 3], [.s 5, .s 5, .s 5, .s 5], [.s 17, .s 17, .s 17, .s 17]], [.s 5 1, .s 5 1, .s 5 1, .s 5 1]⟩,
    ⟨-1, -2, 2, 15, [[.g 14 2, .f ⟨14, 2, 1, 0, 1, 0, 0, 0, 0⟩, .s 10, .s 10], [.g 14 3, .f ⟨14, 3, 1, 0, 1, 0, 0, 0, 0⟩, .s 11, .s 11], [.s 0, .s 0, .s 0, .s 0], [.s 3, .s 3, .s 3, .s 3], [.s 18, .s 18, .s 18, .s 18]], [.f ⟨14, 3, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨14, 3, 1, 0, 1, 0, 0, 0, 3⟩, .s 11 3, .s 11 3]⟩,
    ⟨-1, -2, 3, 14, [[.g 14 3, .f ⟨14, 3, 1, 0, 1, 0, 0, 0, 0⟩, .s 11, .s 11], [.s 1, .s 1, .s 1, .s 1], [.s 2, .s 2, .s 2, .s 2], [.s 18, .s 18, .s 18, .s 18], [.s 19, .s 19, .s 19, .s 19]], [.s 1 1, .s 1 1, .s 1 1, .s 1 1]⟩,
    ⟨-1, -2, 4, 9, [[.g 14 4, .f ⟨14, 4, 1, 0, 1, 0, 0, 0, 0⟩, .s 12, .s 12], [.g 14 7, .f ⟨14, 7, 1, 0, 1, 0, 0, 0, 0⟩, .s 15, .s 15], [.s 7, .s 7, .s 7, .s 7], [.g 14 8, .f ⟨14, 8, 1, 0, 1, 0, 0, 0, 0⟩, .s 24, .s 24], [.s 20, .s 20, .s 20, .s 20]], [.f ⟨14, 8, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨14, 8, 1, 0, 1, 0, 0, 0, 1⟩, .s 24 1, .s 24 1]⟩,
    ⟨-1, -2, 5, 12, [[.g 14 5, .f ⟨14, 5, 1, 0, 1, 0, 0, 0, 0⟩, .s 13, .s 13], [.s 1, .s 1, .s 1, .s 1], [.s 6, .s 6, .s 6, .s 6], [.s 21, .s 21, .s 21, .s 21], [.s 22, .s 22, .s 22, .s 22]], [.s 6 3, .s 6 3, .s 6 3, .s 6 3]⟩,
    ⟨-1, -2, 6, 11, [[.g 14 5, .f ⟨14, 5, 1, 0, 1, 0, 0, 0, 0⟩, .s 13, .s 13], [.g 14 6, .f ⟨14, 6, 1, 0, 1, 0, 0, 0, 0⟩, .s 14, .s 14], [.g 14 7, .f ⟨14, 7, 1, 0, 1, 0, 0, 0, 0⟩, .s 15, .s 15], [.s 5, .s 5, .s 5, .s 5], [.s 7, .s 7, .s 7, .s 7], [.s 22, .s 22, .s 22, .s 22]], [.f ⟨14, 7, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨14, 7, 1, 0, 1, 0, 0, 0, 4⟩, .s 15 4, .s 15 4]⟩,
    ⟨-1, -2, 7, 10, [[.g 14 7, .f ⟨14, 7, 1, 0, 1, 0, 0, 0, 0⟩, .s 15, .s 15], [.s 4, .s 4, .s 4, .s 4], [.s 6, .s 6, .s 6, .s 6], [.s 20, .s 20, .s 20, .s 20], [.s 22, .s 22, .s 22, .s 22], [.s 23, .s 23, .s 23, .s 23]], [.s 4 2, .s 4 2, .s 4 2, .s 4 2]⟩,
    ⟨0, -3, 0, 24, [[.s 24, .s 24, .s 24, .s 24], [.s 20, .s 20, .s 20, .s 20], [.s 10, .s 10, .s 10, .s 10], [.s 0, .s 0, .s 0, .s 0]], [.s 10 2, .s 10 2, .s 10 2, .s 10 2]⟩,
    ⟨0, -3, 1, 21, [[.s 25, .s 25, .s 25, .s 25], [.s 11, .s 11, .s 11, .s 11], [.s 13, .s 13, .s 13, .s 13], [.s 1, .s 1, .s 1, .s 1]], [.s 13 1, .s 13 1, .s 13 1, .s 13 1]⟩,
    ⟨0, -3, 2, 23, [[.s 26, .s 26, .s 26, .s 26], [.s 27, .s 27, .s 27, .s 27], [.s 8, .s 8, .s 8, .s 8], [.s 11, .s 11, .s 11, .s 11], [.s 2, .s 2, .s 2, .s 2]], [.s 27 3, .s 27 3, .s 27 3, .s 27 3]⟩,
    ⟨0, -3, 3, 22, [[.s 27, .s 27, .s 27, .s 27], [.s 9, .s 9, .s 9, .s 9], [.s 10, .s 10, .s 10, .s 10], [.s 2, .s 2, .s 2, .s 2], [.s 3, .s 3, .s 3, .s 3]], [.s 9 1, .s 9 1, .s 9 1, .s 9 1]⟩,
    ⟨0, -3, 4, 17, [[.s 28, .s 28, .s 28, .s 28], [.s 31, .s 31, .s 31, .s 31], [.s 15, .s 15, .s 15, .s 15], [.s 16, .s 16, .s 16, .s 16], [.s 4, .s 4, .s 4, .s 4]], [.s 16 1, .s 16 1, .s 16 1, .s 16 1]⟩,
    ⟨0, -3, 5, 20, [[.s 29, .s 29, .s 29, .s 29], [.s 9, .s 9, .s 9, .s 9], [.s 14, .s 14, .s 14, .s 14], [.s 5, .s 5, .s 5, .s 5], [.s 6, .s 6, .s 6, .s 6]], [.s 14 3, .s 14 3, .s 14 3, .s 14 3]⟩,
    ⟨0, -3, 6, 19, [[.s 29, .s 29, .s 29, .s 29], [.s 30, .s 30, .s 30, .s 30], [.s 31, .s 31, .s 31, .s 31], [.s 13, .s 13, .s 13, .s 13], [.s 15, .s 15, .s 15, .s 15], [.s 6, .s 6, .s 6, .s 6]], [.s 31 4, .s 31 4, .s 31 4, .s 31 4]⟩,
    ⟨0, -3, 7, 18, [[.s 31, .s 31, .s 31, .s 31], [.s 12, .s 12, .s 12, .s 12], [.s 14, .s 14, .s 14, .s 14], [.s 4, .s 4, .s 4, .s 4], [.s 6, .s 6, .s 6, .s 6], [.s 7, .s 7, .s 7, .s 7]], [.s 12 2, .s 12 2, .s 12 2, .s 12 2]⟩,
    ⟨0, -2, 0, 16, [[.s 0, .s 0, .s 0, .s 0], [.s 12, .s 12, .s 12, .s 12], [.s 18, .s 18, .s 18, .s 18], [.s 24, .s 24, .s 24, .s 24]], [.s 18 2, .s 18 2, .s 18 2, .s 18 2]⟩,
    ⟨0, -2, 1, 13, [[.s 1, .s 1, .s 1, .s 1], [.s 19, .s 19, .s 19, .s 19], [.s 21, .s 21, .s 21, .s 21], [.s 25, .s 25, .s 25, .s 25]], [.s 21 1, .s 21 1, .s 21 1, .s 21 1]⟩,
    ⟨0, -2, 2, 15, [[.s 2, .s 2, .s 2, .s 2], [.s 3, .s 3, .s 3, .s 3], [.s 16, .s 16, .s 16, .s 16], [.s 19, .s 19, .s 19, .s 19], [.s 26, .s 26, .s 26, .s 26]], [.s 3 3, .s 3 3, .s 3 3, .s 3 3]⟩,
    ⟨0, -2, 3, 14, [[.s 3, .s 3, .s 3, .s 3], [.s 17, .s 17, .s 17, .s 17], [.s 18, .s 18, .s 18, .s 18], [.s 26, .s 26, .s 26, .s 26], [.s 27, .s 27, .s 27, .s 27]], [.s 17 1, .s 17 1, .s 17 1, .s 17 1]⟩,
    ⟨0, -2, 4, 9, [[.s 4, .s 4, .s 4, .s 4], [.s 7, .s 7, .s 7, .s 7], [.s 23, .s 23, .s 23, .s 23], [.g 13 0, .f ⟨14, 0, 1, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 8, 0, 1, 0, 0, 0, 0, 0⟩, .s 8], [.s 28, .s 28, .s 28, .s 28]], [.f ⟨13, 0, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨14, 0, 1, 0, 0, 0, 0, 0, 1⟩, .f ⟨15, 8, 0, 1, 0, 0, 0, 0, 1⟩, .s 8 1]⟩,
    ⟨0, -2, 5, 12, [[.s 5, .s 5, .s 5, .s 5], [.s 17, .s 17, .s 17, .s 17], [.s 22, .s 22, .s 22, .s 22], [.s 29, .s 29, .s 29, .s 29], [.s 30, .s 30, .s 30, .s 30]], [.s 22 3, .s 22 3, .s 22 3, .s 22 3]⟩,
    ⟨0, -2, 6, 11, [[.s 5, .s 5, .s 5, .s 5], [.s 6, .s 6, .s 6, .s 6], [.s 7, .s 7, .s 7, .s 7], [.s 21, .s 21, .s 21, .s 21], [.s 23, .s 23, .s 23, .s 23], [.s 30, .s 30, .s 30, .s 30]], [.s 7 4, .s 7 4, .s 7 4, .s 7 4]⟩,
    ⟨0, -2, 7, 10, [[.s 7, .s 7, .s 7, .s 7], [.s 20, .s 20, .s 20, .s 20], [.s 22, .s 22, .s 22, .s 22], [.s 28, .s 28, .s 28, .s 28], [.s 30, .s 30, .s 30, .s 30], [.s 31, .s 31, .s 31, .s 31]], [.s 20 2, .s 20 2, .s 20 2, .s 20 2]⟩,
    ⟨1, -2, 0, 16, [[.s 16, .s 16, .s 16, .s 16], [.s 4, .s 4, .s 4, .s 4], [.s 26, .s 26, .s 26, .s 26], [.g 15 8, .s 8, .f ⟨15, 8, 0, 1, 1, 0, 0, 0, 0⟩, .s 8]], [.s 26 2, .s 26 2, .s 26 2, .s 26 2]⟩,
    ⟨1, -2, 1, 13, [[.s 17, .s 17, .s 17, .s 17], [.s 27, .s 27, .s 27, .s 27], [.s 29, .s 29, .s 29, .s 29], [.g 15 9, .s 9, .f ⟨15, 9, 0, 1, 1, 0, 0, 0, 0⟩, .s 9]], [.s 29 1, .s 29 1, .s 29 1, .s 29 1]⟩,
    ⟨1, -2, 2, 15, [[.s 18, .s 18, .s 18, .s 18], [.s 19, .s 19, .s 19, .s 19], [.s 24, .s 24, .s 24, .s 24], [.s 27, .s 27, .s 27, .s 27], [.g 15 10, .s 10, .f ⟨15, 10, 0, 1, 1, 0, 0, 0, 0⟩, .s 10]], [.s 19 3, .s 19 3, .s 19 3, .s 19 3]⟩,
    ⟨1, -2, 3, 14, [[.s 19, .s 19, .s 19, .s 19], [.s 25, .s 25, .s 25, .s 25], [.s 26, .s 26, .s 26, .s 26], [.g 15 10, .s 10, .f ⟨15, 10, 0, 1, 1, 0, 0, 0, 0⟩, .s 10], [.g 15 11, .s 11, .f ⟨15, 11, 0, 1, 1, 0, 0, 0, 0⟩, .s 11]], [.s 25 1, .s 25 1, .s 25 1, .s 25 1]⟩,
    ⟨1, -2, 4, 9, [[.s 20, .s 20, .s 20, .s 20], [.s 23, .s 23, .s 23, .s 23], [.s 31, .s 31, .s 31, .s 31], [.g 15 0, .s 0, .f ⟨15, 0, 0, 1, 1, 0, 0, 0, 0⟩, .s 0], [.g 15 12, .s 12, .f ⟨15, 12, 0, 1, 1, 0, 0, 0, 0⟩, .s 12]], [.f ⟨15, 0, 0, 0, 0, 0, 0, 0, 1⟩, .s 0 1, .f ⟨15, 0, 0, 1, 1, 0, 0, 0, 1⟩, .s 0 1]⟩,
    ⟨1, -2, 5, 12, [[.s 21, .s 21, .s 21, .s 21], [.s 25, .s 25, .s 25, .s 25], [.s 30, .s 30, .s 30, .s 30], [.g 15 13, .s 13, .f ⟨15, 13, 0, 1, 1, 0, 0, 0, 0⟩, .s 13], [.g 15 14, .s 14, .f ⟨15, 14, 0, 1, 1, 0, 0, 0, 0⟩, .s 14]], [.s 30 3, .s 30 3, .s 30 3, .s 30 3]⟩,
    ⟨1, -2, 6, 11, [[.s 21, .s 21, .s 21, .s 21], [.s 22, .s 22, .s 22, .s 22], [.s 23, .s 23, .s 23, .s 23], [.s 29, .s 29, .s 29, .s 29], [.s 31, .s 31, .s 31, .s 31], [.g 15 14, .s 14, .f ⟨15, 14, 0, 1, 1, 0, 0, 0, 0⟩, .s 14]], [.s 23 4, .s 23 4, .s 23 4, .s 23 4]⟩,
    ⟨1, -2, 7, 10, [[.s 23, .s 23, .s 23, .s 23], [.s 28, .s 28, .s 28, .s 28], [.s 30, .s 30, .s 30, .s 30], [.g 15 12, .s 12, .f ⟨15, 12, 0, 1, 1, 0, 0, 0, 0⟩, .s 12], [.g 15 14, .s 14, .f ⟨15, 14, 0, 1, 1, 0, 0, 0, 0⟩, .s 14], [.g 15 15, .s 15, .f ⟨15, 15, 0, 1, 1, 0, 0, 0, 0⟩, .s 15]], [.s 28 2, .s 28 2, .s 28 2, .s 28 2]⟩]⟩,
  ⟨1, 2, -1, 0, 0, [(0, -8, 3), (1, 2, 1), (-1, -2, -2)], 0, -8, 3, 8, 0, 0, 0, 0,
   [⟨3, -1, 0, 9, [[.g 3 0, .f ⟨4, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨15, 4, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨15, 4, 1, 0, 2, 0, 0, 0, 0⟩], [.s 2, .s 2], [.s 8, .s 8]], [.f ⟨3, 0, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨4, 0, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨3, -1, 1, 7, [[.g 3 1, .f ⟨4, 1, 1, 0, 0, 0, 0, 0, 0⟩], [.s 3, .s 3], [.s 5, .s 5], [.s 9, .s 9]], [.f ⟨3, 1, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨4, 1, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨3, -1, 2, 8, [[.g 3 2, .f ⟨4, 2, 1, 0, 0, 0, 0, 0, 0⟩], [.g 3 3, .f ⟨4, 3, 1, 0, 0, 0, 0, 0, 0⟩], [.s 0, .s 0], [.s 3, .s 3], [.s 10, .s 10]], [.f ⟨3, 2, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨4, 2, 1, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨3, -1, 3, 8, [[.g 3 3, .f ⟨4, 3, 1, 0, 0, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 2, .s 2], [.s 10, .s 10], [.s 11, .s 11]], [.f ⟨3, 3, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨4, 3, 1, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨3, -1, 4, 4, [[.g 3 4, .f ⟨4, 4, 1, 0, 0, 0, 0, 0, 0⟩], [.g 3 7, .f ⟨4, 7, 1, 0, 0, 0, 0, 0, 0⟩], [.s 7, .s 7], [.g 6 8, .f ⟨18, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.s 12, .s 12]], [.f ⟨3, 4, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨4, 4, 1, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨3, -1, 5, 6, [[.g 3 5, .f ⟨4, 5, 1, 0, 0, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 6, .s 6], [.s 13, .s 13], [.s 14, .s 14]], [.f ⟨3, 5, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨4, 5, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨3, -1, 6, 5, [[.g 3 5, .f ⟨4, 5, 1, 0, 0, 0, 0, 0, 0⟩], [.g 3 6, .f ⟨4, 6, 1, 0, 0, 0, 0, 0, 0⟩], [.g 3 7, .f ⟨4, 7, 1, 0, 0, 0, 0, 0, 0⟩], [.s 5, .s 5], [.s 7, .s 7], [.s 14, .s 14]], [.f ⟨3, 6, 0, 0, 0, 0, 0, 0, 5⟩, .f ⟨4, 6, 1, 0, 0, 0, 0, 0, 5⟩]⟩,
    ⟨3, -1, 7, 5, [[.g 3 7, .f ⟨4, 7, 1, 0, 0, 0, 0, 0, 0⟩], [.s 4, .s 4], [.s 6, .s 6], [.s 12, .s 12], [.s 14, .s 14], [.s 15, .s 15]], [.f ⟨3, 7, 0, 0, 0, 0, 0, 0, 5⟩, .f ⟨4, 7, 1, 0, 0, 0, 0, 0, 5⟩]⟩,
    ⟨4, -1, 0, 10, [[.s 0, .s 0], [.g 4 4, .f ⟨4, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.s 10, .s 10], [.g 18 0, .f ⟨18, 0, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 0 3, .s 0 3]⟩,
    ⟨4, -1, 1, 8, [[.s 1, .s 1], [.s 11, .s 11], [.s 13, .s 13], [.g 18 1, .f ⟨18, 1, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 1 3, .s 1 3]⟩,
    ⟨4, -1, 2, 9, [[.s 2, .s 2], [.s 3, .s 3], [.s 8, .s 8], [.s 11, .s 11], [.g 18 2, .f ⟨18, 2, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 2 4, .s 2 4]⟩,
    ⟨4, -1, 3, 9, [[.s 3, .s 3], [.s 9, .s 9], [.s 10, .s 10], [.g 18 2, .f ⟨18, 2, 1, 0, 1, 0, 0, 0, 0⟩], [.g 18 3, .f ⟨18, 3, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 3 4, .s 3 4]⟩,
    ⟨4, -1, 4, 5, [[.s 4, .s 4], [.s 7, .s 7], [.s 15, .s 15], [.g 6 16, .f ⟨18, 8, 1, 0, 0, 0, 0, 0, 0⟩], [.g 18 4, .f ⟨18, 4, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 4 4, .s 4 4]⟩,
    ⟨4, -1, 5, 7, [[.s 5, .s 5], [.s 9, .s 9], [.s 14, .s 14], [.g 18 5, .f ⟨18, 5, 1, 0, 1, 0, 0, 0, 0⟩], [.g 18 6, .f ⟨18, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 5 3, .s 5 3]⟩,
    ⟨4, -1, 6, 6, [[.s 5, .s 5], [.s 6, .s 6], [.s 7, .s 7], [.s 13, .s 13], [.s 15, .s 15], [.g 18 6, .f ⟨18, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 6 5, .s 6 5]⟩,
    ⟨4, -1, 7, 6, [[.s 7, .s 7], [.s 12, .s 12], [.s 14, .s 14], [.g 18 4, .f ⟨18, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.g 18 6, .f ⟨18, 6, 1, 0, 1, 0, 0, 0, 0⟩], [.g 18 7, .f ⟨18, 7, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 7 5, .s 7 5]⟩]⟩,
  ⟨2, 2, -1, 8, 0, [(0, -8, 3), (1, 2, 3)], 0, -8, 3, 8, 1, 2, 3, 8,
   [⟨5, -1, 0, 11, [[.g 17 8, .f ⟨17, 8, 1, 0, 1, 0, 0, 0, 0⟩, .s 56, .s 56], [.f ⟨17, 4, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 4, 1, 0, 2, 0, 0, 0, 0⟩, .s 52, .s 52], [.s 2, .s 2, .s 2, .s 2], [.s 8, .s 8, .s 8, .s 8]], [.f ⟨17, 8, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨17, 8, 1, 0, 1, 0, 0, 0, 3⟩, .s 56 3, .s 56 3]⟩,
    ⟨5, -1, 1, 9, [[.g 17 9, .f ⟨17, 9, 1, 0, 1, 0, 0, 0, 0⟩, .s 57, .s 57], [.s 3, .s 3, .s 3, .s 3], [.s 5, .s 5, .s 5, .s 5], [.s 9, .s 9, .s 9, .s 9]], [.f ⟨17, 9, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨17, 9, 1, 0, 1, 0, 0, 0, 3⟩, .s 57 3, .s 57 3]⟩,
    ⟨5, -1, 2, 10, [[.g 17 10, .f ⟨17, 10, 1, 0, 1, 0, 0, 0, 0⟩, .s 58, .s 58], [.g 17 11, .f ⟨17, 11, 1, 0, 1, 0, 0, 0, 0⟩, .s 59, .s 59], [.s 0, .s 0, .s 0, .s 0], [.s 3, .s 3, .s 3, .s 3], [.s 10, .s 10, .s 10, .s 10]], [.f ⟨17, 10, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨17, 10, 1, 0, 1, 0, 0, 0, 4⟩, .s 58 4, .s 58 4]⟩,
    ⟨5, -1, 3, 10, [[.g 17 11, .f ⟨17, 11, 1, 0, 1, 0, 0, 0, 0⟩, .s 59, .s 59], [.s 1, .s 1, .s 1, .s 1], [.s 2, .s 2, .s 2, .s 2], [.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11]], [.f ⟨17, 11, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨17, 11, 1, 0, 1, 0, 0, 0, 4⟩, .s 59 4, .s 59 4]⟩,
    ⟨5, -1, 4, 6, [[.g 17 12, .f ⟨17, 12, 1, 0, 1, 0, 0, 0, 0⟩, .s 60, .s 60], [.g 17 15, .f ⟨17, 15, 1, 0, 1, 0, 0, 0, 0⟩, .s 63, .s 63], [.s 7, .s 7, .s 7, .s 7], [.g 6 24, .s 16, .f ⟨6, 24, 0, 1, 1, 0, 0, 0, 0⟩, .s 16], [.s 12, .s 12, .s 12, .s 12]], [.f ⟨17, 12, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨17, 12, 1, 0, 1, 0, 0, 0, 4⟩, .s 60 4, .s 60 4]⟩,
    ⟨5, -1, 5, 8, [[.g 17 13, .f ⟨17, 13, 1, 0, 1, 0, 0, 0, 0⟩, .s 61, .s 61], [.s 1, .s 1, .s 1, .s 1], [.s 6, .s 6, .s 6, .s 6], [.s 13, .s 13, .s 13, .s 13], [.s 14, .s 14, .s 14, .s 14]], [.f ⟨17, 13, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨17, 13, 1, 0, 1, 0, 0, 0, 3⟩, .s 61 3, .s 61 3]⟩,
    ⟨5, -1, 6, 7, [[.g 17 13, .f ⟨17, 13, 1, 0, 1, 0, 0, 0, 0⟩, .s 61, .s 61], [.g 17 14, .f ⟨17, 14, 1, 0, 1, 0, 0, 0, 0⟩, .s 62, .s 62], [.g 17 15, .f ⟨17, 15, 1, 0, 1, 0, 0, 0, 0⟩, .s 63, .s 63], [.s 5, .s 5, .s 5, .s 5], [.s 7, .s 7, .s 7, .s 7], [.s 14, .s 14, .s 14, .s 14]], [.f ⟨17, 14, 0, 0, 0, 0, 0, 0, 5⟩, .f ⟨17, 14, 1, 0, 1, 0, 0, 0, 5⟩, .s 62 5, .s 62 5]⟩,
    ⟨5, -1, 7, 7, [[.g 17 15, .f ⟨17, 15, 1, 0, 1, 0, 0, 0, 0⟩, .s 63, .s 63], [.s 4, .s 4, .s 4, .s 4], [.s 6, .s 6, .s 6, .s 6], [.s 12, .s 12, .s 12, .s 12], [.s 14, .s 14, .s 14, .s 14], [.s 15, .s 15, .s 15, .s 15]], [.f ⟨17, 15, 0, 0, 0, 0, 0, 0, 5⟩, .f ⟨17, 15, 1, 0, 1, 0, 0, 0, 5⟩, .s 63 5, .s 63 5]⟩,
    ⟨6, -1, 0, 12, [[.s 0, .s 0, .s 0, .s 0], [.f ⟨17, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 12, 1, 0, 2, 0, 0, 0, 0⟩, .s 60, .s 60], [.s 10, .s 10, .s 10, .s 10], [.s 16, .s 16, .s 16, .s 16]], [.s 0 3, .s 0 3, .s 0 3, .s 0 3]⟩,
    ⟨6, -1, 1, 10, [[.s 1, .s 1, .s 1, .s 1], [.s 11, .s 11, .s 11, .s 11], [.s 13, .s 13, .s 13, .s 13], [.s 17, .s 17, .s 17, .s 17]], [.s 1 3, .s 1 3, .s 1 3, .s 1 3]⟩,
    ⟨6, -1, 2, 11, [[.s 2, .s 2, .s 2, .s 2], [.s 3, .s 3, .s 3, .s 3], [.s 8, .s 8, .s 8, .s 8], [.s 11, .s 11, .s 11, .s 11], [.s 18, .s 18, .s 18, .s 18]], [.s 2 4, .s 2 4, .s 2 4, .s 2 4]⟩,
    ⟨6, -1, 3, 11, [[.s 3, .s 3, .s 3, .s 3], [.s 9, .s 9, .s 9, .s 9], [.s 10, .s 10, .s 10, .s 10], [.s 18, .s 18, .s 18, .s 18], [.s 19, .s 19, .s 19, .s 19]], [.s 3 4, .s 3 4, .s 3 4, .s 3 4]⟩,
    ⟨6, -1, 4, 7, [[.s 4, .s 4, .s 4, .s 4], [.s 7, .s 7, .s 7, .s 7], [.s 15, .s 15, .s 15, .s 15], [.g 6 32, .s 24, .f ⟨6, 32, 0, 1, 1, 0, 0, 0, 0⟩, .s 24], [.s 20, .s 20, .s 20, .s 20]], [.s 4 4, .s 4 4, .s 4 4, .s 4 4]⟩,
    ⟨6, -1, 5, 9, [[.s 5, .s 5, .s 5, .s 5], [.s 9, .s 9, .s 9, .s 9], [.s 14, .s 14, .s 14, .s 14], [.s 21, .s 21, .s 21, .s 21], [.s 22, .s 22, .s 22, .s 22]], [.s 5 3, .s 5 3, .s 5 3, .s 5 3]⟩,
    ⟨6, -1, 6, 8, [[.s 5, .s 5, .s 5, .s 5], [.s 6, .s 6, .s 6, .s 6], [.s 7, .s 7, .s 7, .s 7], [.s 13, .s 13, .s 13, .s 13], [.s 15, .s 15, .s 15, .s 15], [.s 22, .s 22, .s 22, .s 22]], [.s 6 5, .s 6 5, .s 6 5, .s 6 5]⟩,
    ⟨6, -1, 7, 8, [[.s 7, .s 7, .s 7, .s 7], [.s 12, .s 12, .s 12, .s 12], [.s 14, .s 14, .s 14, .s 14], [.s 20, .s 20, .s 20, .s 20], [.s 22, .s 22, .s 22, .s 22], [.s 23, .s 23, .s 23, .s 23]], [.s 7 5, .s 7 5, .s 7 5, .s 7 5]⟩,
    ⟨7, -1, 0, 13, [[.s 8, .s 8, .s 8, .s 8], [.s 4, .s 4, .s 4, .s 4], [.s 18, .s 18, .s 18, .s 18], [.s 24, .s 24, .s 24, .s 24]], [.s 8 3, .s 8 3, .s 8 3, .s 8 3]⟩,
    ⟨7, -1, 1, 11, [[.s 9, .s 9, .s 9, .s 9], [.s 19, .s 19, .s 19, .s 19], [.s 21, .s 21, .s 21, .s 21], [.s 25, .s 25, .s 25, .s 25]], [.s 9 3, .s 9 3, .s 9 3, .s 9 3]⟩,
    ⟨7, -1, 2, 12, [[.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11], [.s 16, .s 16, .s 16, .s 16], [.s 19, .s 19, .s 19, .s 19], [.s 26, .s 26, .s 26, .s 26]], [.s 10 4, .s 10 4, .s 10 4, .s 10 4]⟩,
    ⟨7, -1, 3, 12, [[.s 11, .s 11, .s 11, .s 11], [.s 17, .s 17, .s 17, .s 17], [.s 18, .s 18, .s 18, .s 18], [.s 26, .s 26, .s 26, .s 26], [.s 27, .s 27, .s 27, .s 27]], [.s 11 4, .s 11 4, .s 11 4, .s 11 4]⟩,
    ⟨7, -1, 4, 8, [[.s 12, .s 12, .s 12, .s 12], [.s 15, .s 15, .s 15, .s 15], [.s 23, .s 23, .s 23, .s 23], [.g 6 40, .s 32, .f ⟨6, 40, 0, 1, 1, 0, 0, 0, 0⟩, .s 32], [.s 28, .s 28, .s 28, .s 28]], [.s 12 4, .s 12 4, .s 12 4, .s 12 4]⟩,
    ⟨7, -1, 5, 10, [[.s 13, .s 13, .s 13, .s 13], [.s 17, .s 17, .s 17, .s 17], [.s 22, .s 22, .s 22, .s 22], [.s 29, .s 29, .s 29, .s 29], [.s 30, .s 30, .s 30, .s 30]], [.s 13 3, .s 13 3, .s 13 3, .s 13 3]⟩,
    ⟨7, -1, 6, 9, [[.s 13, .s 13, .s 13, .s 13], [.s 14, .s 14, .s 14, .s 14], [.s 15, .s 15, .s 15, .s 15], [.s 21, .s 21, .s 21, .s 21], [.s 23, .s 23, .s 23, .s 23], [.s 30, .s 30, .s 30, .s 30]], [.s 14 5, .s 14 5, .s 14 5, .s 14 5]⟩,
    ⟨7, -1, 7, 9, [[.s 15, .s 15, .s 15, .s 15], [.s 20, .s 20, .s 20, .s 20], [.s 22, .s 22, .s 22, .s 22], [.s 28, .s 28, .s 28, .s 28], [.s 30, .s 30, .s 30, .s 30], [.s 31, .s 31, .s 31, .s 31]], [.s 15 5, .s 15 5, .s 15 5, .s 15 5]⟩,
    ⟨8, -1, 0, 14, [[.s 16, .s 16, .s 16, .s 16], [.s 12, .s 12, .s 12, .s 12], [.s 26, .s 26, .s 26, .s 26], [.s 32, .s 32, .s 32, .s 32]], [.s 16 3, .s 16 3, .s 16 3, .s 16 3]⟩,
    ⟨8, -1, 1, 12, [[.s 17, .s 17, .s 17, .s 17], [.s 27, .s 27, .s 27, .s 27], [.s 29, .s 29, .s 29, .s 29], [.s 33, .s 33, .s 33, .s 33]], [.s 17 3, .s 17 3, .s 17 3, .s 17 3]⟩,
    ⟨8, -1, 2, 13, [[.s 18, .s 18, .s 18, .s 18], [.s 19, .s 19, .s 19, .s 19], [.s 24, .s 24, .s 24, .s 24], [.s 27, .s 27, .s 27, .s 27], [.s 34, .s 34, .s 34, .s 34]], [.s 18 4, .s 18 4, .s 18 4, .s 18 4]⟩,
    ⟨8, -1, 3, 13, [[.s 19, .s 19, .s 19, .s 19], [.s 25, .s 25, .s 25, .s 25], [.s 26, .s 26, .s 26, .s 26], [.s 34, .s 34, .s 34, .s 34], [.s 35, .s 35, .s 35, .s 35]], [.s 19 4, .s 19 4, .s 19 4, .s 19 4]⟩,
    ⟨8, -1, 4, 9, [[.s 20, .s 20, .s 20, .s 20], [.s 23, .s 23, .s 23, .s 23], [.s 31, .s 31, .s 31, .s 31], [.g 6 48, .s 40, .f ⟨6, 48, 0, 1, 1, 0, 0, 0, 0⟩, .s 40], [.s 36, .s 36, .s 36, .s 36]], [.s 20 4, .s 20 4, .s 20 4, .s 20 4]⟩,
    ⟨8, -1, 5, 11, [[.s 21, .s 21, .s 21, .s 21], [.s 25, .s 25, .s 25, .s 25], [.s 30, .s 30, .s 30, .s 30], [.s 37, .s 37, .s 37, .s 37], [.s 38, .s 38, .s 38, .s 38]], [.s 21 3, .s 21 3, .s 21 3, .s 21 3]⟩,
    ⟨8, -1, 6, 10, [[.s 21, .s 21, .s 21, .s 21], [.s 22, .s 22, .s 22, .s 22], [.s 23, .s 23, .s 23, .s 23], [.s 29, .s 29, .s 29, .s 29], [.s 31, .s 31, .s 31, .s 31], [.s 38, .s 38, .s 38, .s 38]], [.s 22 5, .s 22 5, .s 22 5, .s 22 5]⟩,
    ⟨8, -1, 7, 10, [[.s 23, .s 23, .s 23, .s 23], [.s 28, .s 28, .s 28, .s 28], [.s 30, .s 30, .s 30, .s 30], [.s 36, .s 36, .s 36, .s 36], [.s 38, .s 38, .s 38, .s 38], [.s 39, .s 39, .s 39, .s 39]], [.s 23 5, .s 23 5, .s 23 5, .s 23 5]⟩,
    ⟨9, -1, 0, 15, [[.s 24, .s 24, .s 24, .s 24], [.s 20, .s 20, .s 20, .s 20], [.s 34, .s 34, .s 34, .s 34], [.s 40, .s 40, .s 40, .s 40]], [.s 24 3, .s 24 3, .s 24 3, .s 24 3]⟩,
    ⟨9, -1, 1, 13, [[.s 25, .s 25, .s 25, .s 25], [.s 35, .s 35, .s 35, .s 35], [.s 37, .s 37, .s 37, .s 37], [.s 41, .s 41, .s 41, .s 41]], [.s 25 3, .s 25 3, .s 25 3, .s 25 3]⟩,
    ⟨9, -1, 2, 14, [[.s 26, .s 26, .s 26, .s 26], [.s 27, .s 27, .s 27, .s 27], [.s 32, .s 32, .s 32, .s 32], [.s 35, .s 35, .s 35, .s 35], [.s 42, .s 42, .s 42, .s 42]], [.s 26 4, .s 26 4, .s 26 4, .s 26 4]⟩,
    ⟨9, -1, 3, 14, [[.s 27, .s 27, .s 27, .s 27], [.s 33, .s 33, .s 33, .s 33], [.s 34, .s 34, .s 34, .s 34], [.s 42, .s 42, .s 42, .s 42], [.s 43, .s 43, .s 43, .s 43]], [.s 27 4, .s 27 4, .s 27 4, .s 27 4]⟩,
    ⟨9, -1, 4, 10, [[.s 28, .s 28, .s 28, .s 28], [.s 31, .s 31, .s 31, .s 31], [.s 39, .s 39, .s 39, .s 39], [.g 6 56, .s 48, .f ⟨6, 56, 0, 1, 1, 0, 0, 0, 0⟩, .s 48], [.s 44, .s 44, .s 44, .s 44]], [.s 28 4, .s 28 4, .s 28 4, .s 28 4]⟩,
    ⟨9, -1, 5, 12, [[.s 29, .s 29, .s 29, .s 29], [.s 33, .s 33, .s 33, .s 33], [.s 38, .s 38, .s 38, .s 38], [.s 45, .s 45, .s 45, .s 45], [.s 46, .s 46, .s 46, .s 46]], [.s 29 3, .s 29 3, .s 29 3, .s 29 3]⟩,
    ⟨9, -1, 6, 11, [[.s 29, .s 29, .s 29, .s 29], [.s 30, .s 30, .s 30, .s 30], [.s 31, .s 31, .s 31, .s 31], [.s 37, .s 37, .s 37, .s 37], [.s 39, .s 39, .s 39, .s 39], [.s 46, .s 46, .s 46, .s 46]], [.s 30 5, .s 30 5, .s 30 5, .s 30 5]⟩,
    ⟨9, -1, 7, 11, [[.s 31, .s 31, .s 31, .s 31], [.s 36, .s 36, .s 36, .s 36], [.s 38, .s 38, .s 38, .s 38], [.s 44, .s 44, .s 44, .s 44], [.s 46, .s 46, .s 46, .s 46], [.s 47, .s 47, .s 47, .s 47]], [.s 31 5, .s 31 5, .s 31 5, .s 31 5]⟩,
    ⟨10, -1, 0, 16, [[.s 32, .s 32, .s 32, .s 32], [.s 28, .s 28, .s 28, .s 28], [.s 42, .s 42, .s 42, .s 42], [.s 48, .s 48, .s 48, .s 48]], [.s 32 3, .s 32 3, .s 32 3, .s 32 3]⟩,
    ⟨10, -1, 1, 14, [[.s 33, .s 33, .s 33, .s 33], [.s 43, .s 43, .s 43, .s 43], [.s 45, .s 45, .s 45, .s 45], [.s 49, .s 49, .s 49, .s 49]], [.s 33 3, .s 33 3, .s 33 3, .s 33 3]⟩,
    ⟨10, -1, 2, 15, [[.s 34, .s 34, .s 34, .s 34], [.s 35, .s 35, .s 35, .s 35], [.s 40, .s 40, .s 40, .s 40], [.s 43, .s 43, .s 43, .s 43], [.s 50, .s 50, .s 50, .s 50]], [.s 34 4, .s 34 4, .s 34 4, .s 34 4]⟩,
    ⟨10, -1, 3, 15, [[.s 35, .s 35, .s 35, .s 35], [.s 41, .s 41, .s 41, .s 41], [.s 42, .s 42, .s 42, .s 42], [.s 50, .s 50, .s 50, .s 50], [.s 51, .s 51, .s 51, .s 51]], [.s 35 4, .s 35 4, .s 35 4, .s 35 4]⟩,
    ⟨10, -1, 4, 11, [[.s 36, .s 36, .s 36, .s 36], [.s 39, .s 39, .s 39, .s 39], [.s 47, .s 47, .s 47, .s 47], [.f ⟨6, 0, 0, 0, 1, 0, 0, 0, 0⟩, .s 56, .f ⟨6, 0, 0, 1, 2, 0, 0, 0, 0⟩, .s 56], [.s 52, .s 52, .s 52, .s 52]], [.s 36 4, .s 36 4, .s 36 4, .s 36 4]⟩,
    ⟨10, -1, 5, 13, [[.s 37, .s 37, .s 37, .s 37], [.s 41, .s 41, .s 41, .s 41], [.s 46, .s 46, .s 46, .s 46], [.s 53, .s 53, .s 53, .s 53], [.s 54, .s 54, .s 54, .s 54]], [.s 37 3, .s 37 3, .s 37 3, .s 37 3]⟩,
    ⟨10, -1, 6, 12, [[.s 37, .s 37, .s 37, .s 37], [.s 38, .s 38, .s 38, .s 38], [.s 39, .s 39, .s 39, .s 39], [.s 45, .s 45, .s 45, .s 45], [.s 47, .s 47, .s 47, .s 47], [.s 54, .s 54, .s 54, .s 54]], [.s 38 5, .s 38 5, .s 38 5, .s 38 5]⟩,
    ⟨10, -1, 7, 12, [[.s 39, .s 39, .s 39, .s 39], [.s 44, .s 44, .s 44, .s 44], [.s 46, .s 46, .s 46, .s 46], [.s 52, .s 52, .s 52, .s 52], [.s 54, .s 54, .s 54, .s 54], [.s 55, .s 55, .s 55, .s 55]], [.s 39 5, .s 39 5, .s 39 5, .s 39 5]⟩,
    ⟨11, -1, 0, 17, [[.s 40, .s 40, .s 40, .s 40], [.s 36, .s 36, .s 36, .s 36], [.s 50, .s 50, .s 50, .s 50], [.s 56, .s 56, .s 56, .s 56]], [.s 40 3, .s 40 3, .s 40 3, .s 40 3]⟩,
    ⟨11, -1, 1, 15, [[.s 41, .s 41, .s 41, .s 41], [.s 51, .s 51, .s 51, .s 51], [.s 53, .s 53, .s 53, .s 53], [.s 57, .s 57, .s 57, .s 57]], [.s 41 3, .s 41 3, .s 41 3, .s 41 3]⟩,
    ⟨11, -1, 2, 16, [[.s 42, .s 42, .s 42, .s 42], [.s 43, .s 43, .s 43, .s 43], [.s 48, .s 48, .s 48, .s 48], [.s 51, .s 51, .s 51, .s 51], [.s 58, .s 58, .s 58, .s 58]], [.s 42 4, .s 42 4, .s 42 4, .s 42 4]⟩,
    ⟨11, -1, 3, 16, [[.s 43, .s 43, .s 43, .s 43], [.s 49, .s 49, .s 49, .s 49], [.s 50, .s 50, .s 50, .s 50], [.s 58, .s 58, .s 58, .s 58], [.s 59, .s 59, .s 59, .s 59]], [.s 43 4, .s 43 4, .s 43 4, .s 43 4]⟩,
    ⟨11, -1, 4, 12, [[.s 44, .s 44, .s 44, .s 44], [.s 47, .s 47, .s 47, .s 47], [.s 55, .s 55, .s 55, .s 55], [.f ⟨6, 8, 0, 0, 1, 0, 0, 0, 0⟩, .s 0, .f ⟨6, 8, 0, 1, 2, 0, 0, 0, 0⟩, .s 0], [.s 60, .s 60, .s 60, .s 60]], [.s 44 4, .s 44 4, .s 44 4, .s 44 4]⟩,
    ⟨11, -1, 5, 14, [[.s 45, .s 45, .s 45, .s 45], [.s 49, .s 49, .s 49, .s 49], [.s 54, .s 54, .s 54, .s 54], [.s 61, .s 61, .s 61, .s 61], [.s 62, .s 62, .s 62, .s 62]], [.s 45 3, .s 45 3, .s 45 3, .s 45 3]⟩,
    ⟨11, -1, 6, 13, [[.s 45, .s 45, .s 45, .s 45], [.s 46, .s 46, .s 46, .s 46], [.s 47, .s 47, .s 47, .s 47], [.s 53, .s 53, .s 53, .s 53], [.s 55, .s 55, .s 55, .s 55], [.s 62, .s 62, .s 62, .s 62]], [.s 46 5, .s 46 5, .s 46 5, .s 46 5]⟩,
    ⟨11, -1, 7, 13, [[.s 47, .s 47, .s 47, .s 47], [.s 52, .s 52, .s 52, .s 52], [.s 54, .s 54, .s 54, .s 54], [.s 60, .s 60, .s 60, .s 60], [.s 62, .s 62, .s 62, .s 62], [.s 63, .s 63, .s 63, .s 63]], [.s 47 5, .s 47 5, .s 47 5, .s 47 5]⟩,
    ⟨12, -1, 0, 18, [[.s 48, .s 48, .s 48, .s 48], [.s 44, .s 44, .s 44, .s 44], [.s 58, .s 58, .s 58, .s 58], [.s 0, .s 0, .s 0, .s 0]], [.s 48 3, .s 48 3, .s 48 3, .s 48 3]⟩,
    ⟨12, -1, 1, 16, [[.s 49, .s 49, .s 49, .s 49], [.s 59, .s 59, .s 59, .s 59], [.s 61, .s 61, .s 61, .s 61], [.s 1, .s 1, .s 1, .s 1]], [.s 49 3, .s 49 3, .s 49 3, .s 49 3]⟩,
    ⟨12, -1, 2, 17, [[.s 50, .s 50, .s 50, .s 50], [.s 51, .s 51, .s 51, .s 51], [.s 56, .s 56, .s 56, .s 56], [.s 59, .s 59, .s 59, .s 59], [.s 2, .s 2, .s 2, .s 2]], [.s 50 4, .s 50 4, .s 50 4, .s 50 4]⟩,
    ⟨12, -1, 3, 17, [[.s 51, .s 51, .s 51, .s 51], [.s 57, .s 57, .s 57, .s 57], [.s 58, .s 58, .s 58, .s 58], [.s 2, .s 2, .s 2, .s 2], [.s 3, .s 3, .s 3, .s 3]], [.s 51 4, .s 51 4, .s 51 4, .s 51 4]⟩,
    ⟨12, -1, 4, 13, [[.s 52, .s 52, .s 52, .s 52], [.s 55, .s 55, .s 55, .s 55], [.s 63, .s 63, .s 63, .s 63], [.f ⟨6, 16, 0, 0, 1, 0, 0, 0, 0⟩, .s 8, .f ⟨6, 16, 0, 1, 2, 0, 0, 0, 0⟩, .s 8], [.s 4, .s 4, .s 4, .s 4]], [.s 52 4, .s 52 4, .s 52 4, .s 52 4]⟩,
    ⟨12, -1, 5, 15, [[.s 53, .s 53, .s 53, .s 53], [.s 57, .s 57, .s 57, .s 57], [.s 62, .s 62, .s 62, .s 62], [.s 5, .s 5, .s 5, .s 5], [.s 6, .s 6, .s 6, .s 6]], [.s 53 3, .s 53 3, .s 53 3, .s 53 3]⟩,
    ⟨12, -1, 6, 14, [[.s 53, .s 53, .s 53, .s 53], [.s 54, .s 54, .s 54, .s 54], [.s 55, .s 55, .s 55, .s 55], [.s 61, .s 61, .s 61, .s 61], [.s 63, .s 63, .s 63, .s 63], [.s 6, .s 6, .s 6, .s 6]], [.s 54 5, .s 54 5, .s 54 5, .s 54 5]⟩,
    ⟨12, -1, 7, 14, [[.s 55, .s 55, .s 55, .s 55], [.s 60, .s 60, .s 60, .s 60], [.s 62, .s 62, .s 62, .s 62], [.s 4, .s 4, .s 4, .s 4], [.s 6, .s 6, .s 6, .s 6], [.s 7, .s 7, .s 7, .s 7]], [.s 55 5, .s 55 5, .s 55 5, .s 55 5]⟩]⟩,
  ⟨1, 2, 1, 0, 0, [(0, 8, 3), (1, -2, 1), (-1, 2, -2)], 0, 8, 3, 8, 0, 0, 0, 0,
   [⟨3, 1, 0, 9, [[.g 7 0, .f ⟨8, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.g 6 12, .f ⟨20, 4, 0, 0, 0, 1, 0, 0, 0⟩], [.s 2, .s 2], [.s 8, .s 8]], [.f ⟨7, 0, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨8, 0, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨3, 1, 1, 12, [[.g 7 1, .f ⟨8, 1, 1, 0, 0, 0, 0, 0, 0⟩], [.s 3, .s 3], [.s 5, .s 5], [.s 9, .s 9]], [.f ⟨7, 1, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨8, 1, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨3, 1, 2, 10, [[.g 7 2, .f ⟨8, 2, 1, 0, 0, 0, 0, 0, 0⟩], [.g 7 3, .f ⟨8, 3, 1, 0, 0, 0, 0, 0, 0⟩], [.s 0, .s 0], [.s 3, .s 3], [.s 10, .s 10]], [.f ⟨7, 2, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨8, 2, 1, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨3, 1, 3, 11, [[.g 7 3, .f ⟨8, 3, 1, 0, 0, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 2, .s 2], [.s 10, .s 10], [.s 11, .s 11]], [.f ⟨7, 3, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨8, 3, 1, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨3, 1, 4, 15, [[.g 7 4, .f ⟨8, 4, 1, 0, 0, 0, 0, 0, 0⟩], [.g 7 7, .f ⟨8, 7, 1, 0, 0, 0, 0, 0, 0⟩], [.s 7, .s 7], [.f ⟨22, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨22, 0, 1, 0, 2, 0, 0, 0, 0⟩], [.s 12, .s 12]], [.f ⟨7, 7, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨8, 7, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨3, 1, 5, 13, [[.g 7 5, .f ⟨8, 5, 1, 0, 0, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 6, .s 6], [.s 13, .s 13], [.s 14, .s 14]], [.f ⟨7, 5, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨8, 5, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨3, 1, 6, 13, [[.g 7 5, .f ⟨8, 5, 1, 0, 0, 0, 0, 0, 0⟩], [.g 7 6, .f ⟨8, 6, 1, 0, 0, 0, 0, 0, 0⟩], [.g 7 7, .f ⟨8, 7, 1, 0, 0, 0, 0, 0, 0⟩], [.s 5, .s 5], [.s 7, .s 7], [.s 14, .s 14]], [.f ⟨7, 5, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨8, 5, 1, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨3, 1, 7, 14, [[.g 7 7, .f ⟨8, 7, 1, 0, 0, 0, 0, 0, 0⟩], [.s 4, .s 4], [.s 6, .s 6], [.s 12, .s 12], [.s 14, .s 14], [.s 15, .s 15]], [.s 6 4, .s 6 4]⟩,
    ⟨4, 1, 0, 10, [[.s 0, .s 0], [.g 6 20, .f ⟨20, 12, 0, 0, 0, 1, 0, 0, 0⟩], [.s 10, .s 10], [.g 20 0, .f ⟨20, 0, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 0 3, .s 0 3]⟩,
    ⟨4, 1, 1, 13, [[.s 1, .s 1], [.s 11, .s 11], [.s 13, .s 13], [.g 20 1, .f ⟨20, 1, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 1 3, .s 1 3]⟩,
    ⟨4, 1, 2, 11, [[.s 2, .s 2], [.s 3, .s 3], [.s 8, .s 8], [.s 11, .s 11], [.g 20 2, .f ⟨20, 2, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 2 4, .s 2 4]⟩,
    ⟨4, 1, 3, 12, [[.s 3, .s 3], [.s 9, .s 9], [.s 10, .s 10], [.g 20 2, .f ⟨20, 2, 0, 0, 0, 1, 0, 1, 0⟩], [.g 20 3, .f ⟨20, 3, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 3 4, .s 3 4]⟩,
    ⟨4, 1, 4, 15, [[.s 4, .s 4], [.s 7, .s 7], [.s 15, .s 15], [.g 8 0, .f ⟨8, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.g 20 4, .f ⟨20, 4, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 7 3, .s 7 3]⟩,
    ⟨4, 1, 5, 14, [[.s 5, .s 5], [.s 9, .s 9], [.s 14, .s 14], [.g 20 5, .f ⟨20, 5, 0, 0, 0, 1, 0, 1, 0⟩], [.g 20 6, .f ⟨20, 6, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 5 3, .s 5 3]⟩,
    ⟨4, 1, 6, 14, [[.s 5, .s 5], [.s 6, .s 6], [.s 7, .s 7], [.s 13, .s 13], [.s 15, .s 15], [.g 20 6, .f ⟨20, 6, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 5 4, .s 5 4]⟩,
    ⟨4, 1, 7, 15, [[.s 7, .s 7], [.s 12, .s 12], [.s 14, .s 14], [.g 20 4, .f ⟨20, 4, 0, 0, 0, 1, 0, 1, 0⟩], [.g 20 6, .f ⟨20, 6, 0, 0, 0, 1, 0, 1, 0⟩], [.g 20 7, .f ⟨20, 7, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 7 5, .s 7 5]⟩]⟩,
  ⟨2, 8, 0, 2, 1, [(1, -2, 3), (0, 8, 3)], 1, -2, 3, 8, 0, 8, 3, 8,
   [⟨5, 1, 0, 11, [[.g 19 8, .s 56, .f ⟨19, 8, 0, 1, 1, 0, 0, 0, 0⟩, .s 56], [.g 6 28, .f ⟨6, 28, 1, 0, 1, 0, 0, 0, 0⟩, .s 20, .s 20], [.s 2, .s 2, .s 2, .s 2], [.s 8, .s 8, .s 8, .s 8]], [.f ⟨19, 8, 0, 0, 0, 0, 0, 0, 3⟩, .s 56 3, .f ⟨19, 8, 0, 1, 1, 0, 0, 0, 3⟩, .s 56 3]⟩,
    ⟨5, 1, 1, 14, [[.g 19 9, .s 57, .f ⟨19, 9, 0, 1, 1, 0, 0, 0, 0⟩, .s 57], [.s 3, .s 3, .s 3, .s 3], [.s 5, .s 5, .s 5, .s 5], [.s 9, .s 9, .s 9, .s 9]], [.f ⟨19, 9, 0, 0, 0, 0, 0, 0, 3⟩, .s 57 3, .f ⟨19, 9, 0, 1, 1, 0, 0, 0, 3⟩, .s 57 3]⟩,
    ⟨5, 1, 2, 12, [[.g 19 10, .s 58, .f ⟨19, 10, 0, 1, 1, 0, 0, 0, 0⟩, .s 58], [.g 19 11, .s 59, .f ⟨19, 11, 0, 1, 1, 0, 0, 0, 0⟩, .s 59], [.s 0, .s 0, .s 0, .s 0], [.s 3, .s 3, .s 3, .s 3], [.s 10, .s 10, .s 10, .s 10]], [.f ⟨19, 10, 0, 0, 0, 0, 0, 0, 4⟩, .s 58 4, .f ⟨19, 10, 0, 1, 1, 0, 0, 0, 4⟩, .s 58 4]⟩,
    ⟨5, 1, 3, 13, [[.g 19 11, .s 59, .f ⟨19, 11, 0, 1, 1, 0, 0, 0, 0⟩, .s 59], [.s 1, .s 1, .s 1, .s 1], [.s 2, .s 2, .s 2, .s 2], [.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11]], [.f ⟨19, 11, 0, 0, 0, 0, 0, 0, 4⟩, .s 59 4, .f ⟨19, 11, 0, 1, 1, 0, 0, 0, 4⟩, .s 59 4]⟩,
    ⟨5, 1, 4, 16, [[.g 19 12, .s 60, .f ⟨19, 12, 0, 1, 1, 0, 0, 0, 0⟩, .s 60], [.g 19 15, .s 63, .f ⟨19, 15, 0, 1, 1, 0, 0, 0, 0⟩, .s 63], [.s 7, .s 7, .s 7, .s 7], [.f ⟨19, 0, 0, 0, 1, 0, 0, 0, 0⟩, .s 48, .f ⟨19, 0, 0, 1, 2, 0, 0, 0, 0⟩, .s 48], [.s 12, .s 12, .s 12, .s 12]], [.f ⟨19, 12, 0, 0, 0, 0, 0, 0, 4⟩, .s 60 4, .f ⟨19, 12, 0, 1, 1, 0, 0, 0, 4⟩, .s 60 4]⟩,
    ⟨5, 1, 5, 15, [[.g 19 13, .s 61, .f ⟨19, 13, 0, 1, 1, 0, 0, 0, 0⟩, .s 61], [.s 1, .s 1, .s 1, .s 1], [.s 6, .s 6, .s 6, .s 6], [.s 13, .s 13, .s 13, .s 13], [.s 14, .s 14, .s 14, .s 14]], [.f ⟨19, 13, 0, 0, 0, 0, 0, 0, 3⟩, .s 61 3, .f ⟨19, 13, 0, 1, 1, 0, 0, 0, 3⟩, .s 61 3]⟩,
    ⟨5, 1, 6, 15, [[.g 19 13, .s 61, .f ⟨19, 13, 0, 1, 1, 0, 0, 0, 0⟩, .s 61], [.g 19 14, .s 62, .f ⟨19, 14, 0, 1, 1, 0, 0, 0, 0⟩, .s 62], [.g 19 15, .s 63, .f ⟨19, 15, 0, 1, 1, 0, 0, 0, 0⟩, .s 63], [.s 5, .s 5, .s 5, .s 5], [.s 7, .s 7, .s 7, .s 7], [.s 14, .s 14, .s 14, .s 14]], [.f ⟨19, 13, 0, 0, 0, 0, 0, 0, 4⟩, .s 61 4, .f ⟨19, 13, 0, 1, 1, 0, 0, 0, 4⟩, .s 61 4]⟩,
    ⟨5, 1, 7, 16, [[.g 19 15, .s 63, .f ⟨19, 15, 0, 1, 1, 0, 0, 0, 0⟩, .s 63], [.s 4, .s 4, .s 4, .s 4], [.s 6, .s 6, .s 6, .s 6], [.s 12, .s 12, .s 12, .s 12], [.s 14, .s 14, .s 14, .s 14], [.s 15, .s 15, .s 15, .s 15]], [.f ⟨19, 15, 0, 0, 0, 0, 0, 0, 5⟩, .s 63 5, .f ⟨19, 15, 0, 1, 1, 0, 0, 0, 5⟩, .s 63 5]⟩,
    ⟨6, 1, 0, 12, [[.s 0, .s 0, .s 0, .s 0], [.g 6 36, .f ⟨6, 36, 1, 0, 1, 0, 0, 0, 0⟩, .s 28, .s 28], [.s 10, .s 10, .s 10, .s 10], [.s 16, .s 16, .s 16, .s 16]], [.s 0 3, .s 0 3, .s 0 3, .s 0 3]⟩,
    ⟨6, 1, 1, 15, [[.s 1, .s 1, .s 1, .s 1], [.s 11, .s 11, .s 11, .s 11], [.s 13, .s 13, .s 13, .s 13], [.s 17, .s 17, .s 17, .s 17]], [.s 1 3, .s 1 3, .s 1 3, .s 1 3]⟩,
    ⟨6, 1, 2, 13, [[.s 2, .s 2, .s 2, .s 2], [.s 3, .s 3, .s 3, .s 3], [.s 8, .s 8, .s 8, .s 8], [.s 11, .s 11, .s 11, .s 11], [.s 18, .s 18, .s 18, .s 18]], [.s 2 4, .s 2 4, .s 2 4, .s 2 4]⟩,
    ⟨6, 1, 3, 14, [[.s 3, .s 3, .s 3, .s 3], [.s 9, .s 9, .s 9, .s 9], [.s 10, .s 10, .s 10, .s 10], [.s 18, .s 18, .s 18, .s 18], [.s 19, .s 19, .s 19, .s 19]], [.s 3 4, .s 3 4, .s 3 4, .s 3 4]⟩,
    ⟨6, 1, 4, 17, [[.s 4, .s 4, .s 4, .s 4], [.s 7, .s 7, .s 7, .s 7], [.s 15, .s 15, .s 15, .s 15], [.f ⟨19, 8, 0, 0, 1, 0, 0, 0, 0⟩, .s 56, .f ⟨19, 8, 0, 1, 2, 0, 0, 0, 0⟩, .s 56], [.s 20, .s 20, .s 20, .s 20]], [.s 4 4, .s 4 4, .s 4 4, .s 4 4]⟩,
    ⟨6, 1, 5, 16, [[.s 5, .s 5, .s 5, .s 5], [.s 9, .s 9, .s 9, .s 9], [.s 14, .s 14, .s 14, .s 14], [.s 21, .s 21, .s 21, .s 21], [.s 22, .s 22, .s 22, .s 22]], [.s 5 3, .s 5 3, .s 5 3, .s 5 3]⟩,
    ⟨6, 1, 6, 16, [[.s 5, .s 5, .s 5, .s 5], [.s 6, .s 6, .s 6, .s 6], [.s 7, .s 7, .s 7, .s 7], [.s 13, .s 13, .s 13, .s 13], [.s 15, .s 15, .s 15, .s 15], [.s 22, .s 22, .s 22, .s 22]], [.s 5 4, .s 5 4, .s 5 4, .s 5 4]⟩,
    ⟨6, 1, 7, 17, [[.s 7, .s 7, .s 7, .s 7], [.s 12, .s 12, .s 12, .s 12], [.s 14, .s 14, .s 14, .s 14], [.s 20, .s 20, .s 20, .s 20], [.s 22, .s 22, .s 22, .s 22], [.s 23, .s 23, .s 23, .s 23]], [.s 7 5, .s 7 5, .s 7 5, .s 7 5]⟩,
    ⟨7, 1, 0, 13, [[.s 8, .s 8, .s 8, .s 8], [.g 6 44, .f ⟨6, 44, 1, 0, 1, 0, 0, 0, 0⟩, .s 36, .s 36], [.s 18, .s 18, .s 18, .s 18], [.s 24, .s 24, .s 24, .s 24]], [.s 8 3, .s 8 3, .s 8 3, .s 8 3]⟩,
    ⟨7, 1, 1, 16, [[.s 9, .s 9, .s 9, .s 9], [.s 19, .s 19, .s 19, .s 19], [.s 21, .s 21, .s 21, .s 21], [.s 25, .s 25, .s 25, .s 25]], [.s 9 3, .s 9 3, .s 9 3, .s 9 3]⟩,
    ⟨7, 1, 2, 14, [[.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11], [.s 16, .s 16, .s 16, .s 16], [.s 19, .s 19, .s 19, .s 19], [.s 26, .s 26, .s 26, .s 26]], [.s 10 4, .s 10 4, .s 10 4, .s 10 4]⟩,
    ⟨7, 1, 3, 15, [[.s 11, .s 11, .s 11, .s 11], [.s 17, .s 17, .s 17, .s 17], [.s 18, .s 18, .s 18, .s 18], [.s 26, .s 26, .s 26, .s 26], [.s 27, .s 27, .s 27, .s 27]], [.s 11 4, .s 11 4, .s 11 4, .s 11 4]⟩,
    ⟨7, 1, 4, 18, [[.s 12, .s 12, .s 12, .s 12], [.s 15, .s 15, .s 15, .s 15], [.s 23, .s 23, .s 23, .s 23], [.s 0, .s 0, .s 0, .s 0], [.s 28, .s 28, .s 28, .s 28]], [.s 12 4, .s 12 4, .s 12 4, .s 12 4]⟩,
    ⟨7, 1, 5, 17, [[.s 13, .s 13, .s 13, .s 13], [.s 17, .s 17, .s 17, .s 17], [.s 22, .s 22, .s 22, .s 22], [.s 29, .s 29, .s 29, .s 29], [.s 30, .s 30, .s 30, .s 30]], [.s 13 3, .s 13 3, .s 13 3, .s 13 3]⟩,
    ⟨7, 1, 6, 17, [[.s 13, .s 13, .s 13, .s 13], [.s 14, .s 14, .s 14, .s 14], [.s 15, .s 15, .s 15, .s 15], [.s 21, .s 21, .s 21, .s 21], [.s 23, .s 23, .s 23, .s 23], [.s 30, .s 30, .s 30, .s 30]], [.s 13 4, .s 13 4, .s 13 4, .s 13 4]⟩,
    ⟨7, 1, 7, 18, [[.s 15, .s 15, .s 15, .s 15], [.s 20, .s 20, .s 20, .s 20], [.s 22, .s 22, .s 22, .s 22], [.s 28, .s 28, .s 28, .s 28], [.s 30, .s 30, .s 30, .s 30], [.s 31, .s 31, .s 31, .s 31]], [.s 15 5, .s 15 5, .s 15 5, .s 15 5]⟩,
    ⟨8, 1, 0, 14, [[.s 16, .s 16, .s 16, .s 16], [.g 6 52, .f ⟨6, 52, 1, 0, 1, 0, 0, 0, 0⟩, .s 44, .s 44], [.s 26, .s 26, .s 26, .s 26], [.s 32, .s 32, .s 32, .s 32]], [.s 16 3, .s 16 3, .s 16 3, .s 16 3]⟩,
    ⟨8, 1, 1, 17, [[.s 17, .s 17, .s 17, .s 17], [.s 27, .s 27, .s 27, .s 27], [.s 29, .s 29, .s 29, .s 29], [.s 33, .s 33, .s 33, .s 33]], [.s 17 3, .s 17 3, .s 17 3, .s 17 3]⟩,
    ⟨8, 1, 2, 15, [[.s 18, .s 18, .s 18, .s 18], [.s 19, .s 19, .s 19, .s 19], [.s 24, .s 24, .s 24, .s 24], [.s 27, .s 27, .s 27, .s 27], [.s 34, .s 34, .s 34, .s 34]], [.s 18 4, .s 18 4, .s 18 4, .s 18 4]⟩,
    ⟨8, 1, 3, 16, [[.s 19, .s 19, .s 19, .s 19], [.s 25, .s 25, .s 25, .s 25], [.s 26, .s 26, .s 26, .s 26], [.s 34, .s 34, .s 34, .s 34], [.s 35, .s 35, .s 35, .s 35]], [.s 19 4, .s 19 4, .s 19 4, .s 19 4]⟩,
    ⟨8, 1, 4, 19, [[.s 20, .s 20, .s 20, .s 20], [.s 23, .s 23, .s 23, .s 23], [.s 31, .s 31, .s 31, .s 31], [.s 8, .s 8, .s 8, .s 8], [.s 36, .s 36, .s 36, .s 36]], [.s 20 4, .s 20 4, .s 20 4, .s 20 4]⟩,
    ⟨8, 1, 5, 18, [[.s 21, .s 21, .s 21, .s 21], [.s 25, .s 25, .s 25, .s 25], [.s 30, .s 30, .s 30, .s 30], [.s 37, .s 37, .s 37, .s 37], [.s 38, .s 38, .s 38, .s 38]], [.s 21 3, .s 21 3, .s 21 3, .s 21 3]⟩,
    ⟨8, 1, 6, 18, [[.s 21, .s 21, .s 21, .s 21], [.s 22, .s 22, .s 22, .s 22], [.s 23, .s 23, .s 23, .s 23], [.s 29, .s 29, .s 29, .s 29], [.s 31, .s 31, .s 31, .s 31], [.s 38, .s 38, .s 38, .s 38]], [.s 21 4, .s 21 4, .s 21 4, .s 21 4]⟩,
    ⟨8, 1, 7, 19, [[.s 23, .s 23, .s 23, .s 23], [.s 28, .s 28, .s 28, .s 28], [.s 30, .s 30, .s 30, .s 30], [.s 36, .s 36, .s 36, .s 36], [.s 38, .s 38, .s 38, .s 38], [.s 39, .s 39, .s 39, .s 39]], [.s 23 5, .s 23 5, .s 23 5, .s 23 5]⟩,
    ⟨9, 1, 0, 15, [[.s 24, .s 24, .s 24, .s 24], [.g 6 60, .f ⟨6, 60, 1, 0, 1, 0, 0, 0, 0⟩, .s 52, .s 52], [.s 34, .s 34, .s 34, .s 34], [.s 40, .s 40, .s 40, .s 40]], [.s 24 3, .s 24 3, .s 24 3, .s 24 3]⟩,
    ⟨9, 1, 1, 18, [[.s 25, .s 25, .s 25, .s 25], [.s 35, .s 35, .s 35, .s 35], [.s 37, .s 37, .s 37, .s 37], [.s 41, .s 41, .s 41, .s 41]], [.s 25 3, .s 25 3, .s 25 3, .s 25 3]⟩,
    ⟨9, 1, 2, 16, [[.s 26, .s 26, .s 26, .s 26], [.s 27, .s 27, .s 27, .s 27], [.s 32, .s 32, .s 32, .s 32], [.s 35, .s 35, .s 35, .s 35], [.s 42, .s 42, .s 42, .s 42]], [.s 26 4, .s 26 4, .s 26 4, .s 26 4]⟩,
    ⟨9, 1, 3, 17, [[.s 27, .s 27, .s 27, .s 27], [.s 33, .s 33, .s 33, .s 33], [.s 34, .s 34, .s 34, .s 34], [.s 42, .s 42, .s 42, .s 42], [.s 43, .s 43, .s 43, .s 43]], [.s 27 4, .s 27 4, .s 27 4, .s 27 4]⟩,
    ⟨9, 1, 4, 20, [[.s 28, .s 28, .s 28, .s 28], [.s 31, .s 31, .s 31, .s 31], [.s 39, .s 39, .s 39, .s 39], [.s 16, .s 16, .s 16, .s 16], [.s 44, .s 44, .s 44, .s 44]], [.s 28 4, .s 28 4, .s 28 4, .s 28 4]⟩,
    ⟨9, 1, 5, 19, [[.s 29, .s 29, .s 29, .s 29], [.s 33, .s 33, .s 33, .s 33], [.s 38, .s 38, .s 38, .s 38], [.s 45, .s 45, .s 45, .s 45], [.s 46, .s 46, .s 46, .s 46]], [.s 29 3, .s 29 3, .s 29 3, .s 29 3]⟩,
    ⟨9, 1, 6, 19, [[.s 29, .s 29, .s 29, .s 29], [.s 30, .s 30, .s 30, .s 30], [.s 31, .s 31, .s 31, .s 31], [.s 37, .s 37, .s 37, .s 37], [.s 39, .s 39, .s 39, .s 39], [.s 46, .s 46, .s 46, .s 46]], [.s 29 4, .s 29 4, .s 29 4, .s 29 4]⟩,
    ⟨9, 1, 7, 20, [[.s 31, .s 31, .s 31, .s 31], [.s 36, .s 36, .s 36, .s 36], [.s 38, .s 38, .s 38, .s 38], [.s 44, .s 44, .s 44, .s 44], [.s 46, .s 46, .s 46, .s 46], [.s 47, .s 47, .s 47, .s 47]], [.s 31 5, .s 31 5, .s 31 5, .s 31 5]⟩,
    ⟨10, 1, 0, 16, [[.s 32, .s 32, .s 32, .s 32], [.f ⟨6, 4, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨6, 4, 1, 0, 2, 0, 0, 0, 0⟩, .s 60, .s 60], [.s 42, .s 42, .s 42, .s 42], [.s 48, .s 48, .s 48, .s 48]], [.s 32 3, .s 32 3, .s 32 3, .s 32 3]⟩,
    ⟨10, 1, 1, 19, [[.s 33, .s 33, .s 33, .s 33], [.s 43, .s 43, .s 43, .s 43], [.s 45, .s 45, .s 45, .s 45], [.s 49, .s 49, .s 49, .s 49]], [.s 33 3, .s 33 3, .s 33 3, .s 33 3]⟩,
    ⟨10, 1, 2, 17, [[.s 34, .s 34, .s 34, .s 34], [.s 35, .s 35, .s 35, .s 35], [.s 40, .s 40, .s 40, .s 40], [.s 43, .s 43, .s 43, .s 43], [.s 50, .s 50, .s 50, .s 50]], [.s 34 4, .s 34 4, .s 34 4, .s 34 4]⟩,
    ⟨10, 1, 3, 18, [[.s 35, .s 35, .s 35, .s 35], [.s 41, .s 41, .s 41, .s 41], [.s 42, .s 42, .s 42, .s 42], [.s 50, .s 50, .s 50, .s 50], [.s 51, .s 51, .s 51, .s 51]], [.s 35 4, .s 35 4, .s 35 4, .s 35 4]⟩,
    ⟨10, 1, 4, 21, [[.s 36, .s 36, .s 36, .s 36], [.s 39, .s 39, .s 39, .s 39], [.s 47, .s 47, .s 47, .s 47], [.s 24, .s 24, .s 24, .s 24], [.s 52, .s 52, .s 52, .s 52]], [.s 36 4, .s 36 4, .s 36 4, .s 36 4]⟩,
    ⟨10, 1, 5, 20, [[.s 37, .s 37, .s 37, .s 37], [.s 41, .s 41, .s 41, .s 41], [.s 46, .s 46, .s 46, .s 46], [.s 53, .s 53, .s 53, .s 53], [.s 54, .s 54, .s 54, .s 54]], [.s 37 3, .s 37 3, .s 37 3, .s 37 3]⟩,
    ⟨10, 1, 6, 20, [[.s 37, .s 37, .s 37, .s 37], [.s 38, .s 38, .s 38, .s 38], [.s 39, .s 39, .s 39, .s 39], [.s 45, .s 45, .s 45, .s 45], [.s 47, .s 47, .s 47, .s 47], [.s 54, .s 54, .s 54, .s 54]], [.s 37 4, .s 37 4, .s 37 4, .s 37 4]⟩,
    ⟨10, 1, 7, 21, [[.s 39, .s 39, .s 39, .s 39], [.s 44, .s 44, .s 44, .s 44], [.s 46, .s 46, .s 46, .s 46], [.s 52, .s 52, .s 52, .s 52], [.s 54, .s 54, .s 54, .s 54], [.s 55, .s 55, .s 55, .s 55]], [.s 39 5, .s 39 5, .s 39 5, .s 39 5]⟩,
    ⟨11, 1, 0, 17, [[.s 40, .s 40, .s 40, .s 40], [.f ⟨6, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨6, 12, 1, 0, 2, 0, 0, 0, 0⟩, .s 4, .s 4], [.s 50, .s 50, .s 50, .s 50], [.s 56, .s 56, .s 56, .s 56]], [.s 40 3, .s 40 3, .s 40 3, .s 40 3]⟩,
    ⟨11, 1, 1, 20, [[.s 41, .s 41, .s 41, .s 41], [.s 51, .s 51, .s 51, .s 51], [.s 53, .s 53, .s 53, .s 53], [.s 57, .s 57, .s 57, .s 57]], [.s 41 3, .s 41 3, .s 41 3, .s 41 3]⟩,
    ⟨11, 1, 2, 18, [[.s 42, .s 42, .s 42, .s 42], [.s 43, .s 43, .s 43, .s 43], [.s 48, .s 48, .s 48, .s 48], [.s 51, .s 51, .s 51, .s 51], [.s 58, .s 58, .s 58, .s 58]], [.s 42 4, .s 42 4, .s 42 4, .s 42 4]⟩,
    ⟨11, 1, 3, 19, [[.s 43, .s 43, .s 43, .s 43], [.s 49, .s 49, .s 49, .s 49], [.s 50, .s 50, .s 50, .s 50], [.s 58, .s 58, .s 58, .s 58], [.s 59, .s 59, .s 59, .s 59]], [.s 43 4, .s 43 4, .s 43 4, .s 43 4]⟩,
    ⟨11, 1, 4, 22, [[.s 44, .s 44, .s 44, .s 44], [.s 47, .s 47, .s 47, .s 47], [.s 55, .s 55, .s 55, .s 55], [.s 32, .s 32, .s 32, .s 32], [.s 60, .s 60, .s 60, .s 60]], [.s 44 4, .s 44 4, .s 44 4, .s 44 4]⟩,
    ⟨11, 1, 5, 21, [[.s 45, .s 45, .s 45, .s 45], [.s 49, .s 49, .s 49, .s 49], [.s 54, .s 54, .s 54, .s 54], [.s 61, .s 61, .s 61, .s 61], [.s 62, .s 62, .s 62, .s 62]], [.s 45 3, .s 45 3, .s 45 3, .s 45 3]⟩,
    ⟨11, 1, 6, 21, [[.s 45, .s 45, .s 45, .s 45], [.s 46, .s 46, .s 46, .s 46], [.s 47, .s 47, .s 47, .s 47], [.s 53, .s 53, .s 53, .s 53], [.s 55, .s 55, .s 55, .s 55], [.s 62, .s 62, .s 62, .s 62]], [.s 45 4, .s 45 4, .s 45 4, .s 45 4]⟩,
    ⟨11, 1, 7, 22, [[.s 47, .s 47, .s 47, .s 47], [.s 52, .s 52, .s 52, .s 52], [.s 54, .s 54, .s 54, .s 54], [.s 60, .s 60, .s 60, .s 60], [.s 62, .s 62, .s 62, .s 62], [.s 63, .s 63, .s 63, .s 63]], [.s 47 5, .s 47 5, .s 47 5, .s 47 5]⟩,
    ⟨12, 1, 0, 18, [[.s 48, .s 48, .s 48, .s 48], [.f ⟨6, 20, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨6, 20, 1, 0, 2, 0, 0, 0, 0⟩, .s 12, .s 12], [.s 58, .s 58, .s 58, .s 58], [.s 0, .s 0, .s 0, .s 0]], [.s 48 3, .s 48 3, .s 48 3, .s 48 3]⟩,
    ⟨12, 1, 1, 21, [[.s 49, .s 49, .s 49, .s 49], [.s 59, .s 59, .s 59, .s 59], [.s 61, .s 61, .s 61, .s 61], [.s 1, .s 1, .s 1, .s 1]], [.s 49 3, .s 49 3, .s 49 3, .s 49 3]⟩,
    ⟨12, 1, 2, 19, [[.s 50, .s 50, .s 50, .s 50], [.s 51, .s 51, .s 51, .s 51], [.s 56, .s 56, .s 56, .s 56], [.s 59, .s 59, .s 59, .s 59], [.s 2, .s 2, .s 2, .s 2]], [.s 50 4, .s 50 4, .s 50 4, .s 50 4]⟩,
    ⟨12, 1, 3, 20, [[.s 51, .s 51, .s 51, .s 51], [.s 57, .s 57, .s 57, .s 57], [.s 58, .s 58, .s 58, .s 58], [.s 2, .s 2, .s 2, .s 2], [.s 3, .s 3, .s 3, .s 3]], [.s 51 4, .s 51 4, .s 51 4, .s 51 4]⟩,
    ⟨12, 1, 4, 23, [[.s 52, .s 52, .s 52, .s 52], [.s 55, .s 55, .s 55, .s 55], [.s 63, .s 63, .s 63, .s 63], [.s 40, .s 40, .s 40, .s 40], [.s 4, .s 4, .s 4, .s 4]], [.s 52 4, .s 52 4, .s 52 4, .s 52 4]⟩,
    ⟨12, 1, 5, 22, [[.s 53, .s 53, .s 53, .s 53], [.s 57, .s 57, .s 57, .s 57], [.s 62, .s 62, .s 62, .s 62], [.s 5, .s 5, .s 5, .s 5], [.s 6, .s 6, .s 6, .s 6]], [.s 53 3, .s 53 3, .s 53 3, .s 53 3]⟩,
    ⟨12, 1, 6, 22, [[.s 53, .s 53, .s 53, .s 53], [.s 54, .s 54, .s 54, .s 54], [.s 55, .s 55, .s 55, .s 55], [.s 61, .s 61, .s 61, .s 61], [.s 63, .s 63, .s 63, .s 63], [.s 6, .s 6, .s 6, .s 6]], [.s 53 4, .s 53 4, .s 53 4, .s 53 4]⟩,
    ⟨12, 1, 7, 23, [[.s 55, .s 55, .s 55, .s 55], [.s 60, .s 60, .s 60, .s 60], [.s 62, .s 62, .s 62, .s 62], [.s 4, .s 4, .s 4, .s 4], [.s 6, .s 6, .s 6, .s 6], [.s 7, .s 7, .s 7, .s 7]], [.s 55 5, .s 55 5, .s 55 5, .s 55 5]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(1, 2, 1), (-1, 2, 1), (-1, -2, -2), (1, -2, -2)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨0, 1, 0, 8, [[.g 23 8], [.g 0 4], [.s 2], [.g 22 0]], [.f ⟨0, 4, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨0, 1, 1, 11, [[.g 23 9], [.s 3], [.s 5], [.g 22 1]], [.s 3 1]⟩,
    ⟨0, 1, 2, 9, [[.g 23 10], [.g 23 11], [.s 0], [.s 3], [.g 22 2]], [.s 0 2]⟩,
    ⟨0, 1, 3, 10, [[.g 23 11], [.s 1], [.s 2], [.g 22 2], [.g 22 3]], [.s 2 3]⟩,
    ⟨0, 1, 4, 15, [[.g 23 12], [.g 23 15], [.s 7], [.g 24 8], [.g 22 4]], [.f ⟨23, 15, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨0, 1, 5, 12, [[.g 23 13], [.s 1], [.s 6], [.g 22 5], [.g 22 6]], [.s 1 2]⟩,
    ⟨0, 1, 6, 13, [[.g 23 13], [.g 23 14], [.g 23 15], [.s 5], [.s 7], [.g 22 6]], [.f ⟨23, 13, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨0, 1, 7, 14, [[.g 23 15], [.s 4], [.s 6], [.g 22 4], [.g 22 6], [.g 22 7]], [.s 6 4]⟩]⟩,
  ⟨1, 2, 1, 0, 0, [(1, 2, 3), (-1, 2, 1), (1, -2, -2)], 1, 2, 3, 4, 0, 0, 0, 0,
   [⟨1, 1, 0, 8, [[.g 21 0, .s 8], [.g 5 4, .f ⟨19, 4, 1, 0, 0, 0, 0, 0, 0⟩], [.s 2, .s 2], [.g 7 0, .f ⟨8, 0, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨5, 4, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨19, 4, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨1, 1, 1, 11, [[.g 21 1, .s 9], [.s 3, .s 3], [.s 5, .s 5], [.g 7 1, .f ⟨8, 1, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 3 1, .s 3 1]⟩,
    ⟨1, 1, 2, 9, [[.g 21 2, .s 10], [.g 21 3, .s 11], [.s 0, .s 0], [.s 3, .s 3], [.g 7 2, .f ⟨8, 2, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 0 2, .s 0 2]⟩,
    ⟨1, 1, 3, 10, [[.g 21 3, .s 11], [.s 1, .s 1], [.s 2, .s 2], [.g 7 2, .f ⟨8, 2, 1, 0, 0, 0, 0, 0, 0⟩], [.g 7 3, .f ⟨8, 3, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 2 3, .s 2 3]⟩,
    ⟨1, 1, 4, 15, [[.g 21 4, .s 12], [.g 21 7, .s 15], [.s 7, .s 7], [.g 24 24, .f ⟨24, 24, 1, 0, 1, 0, 0, 0, 0⟩], [.g 7 4, .f ⟨8, 4, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨21, 7, 0, 0, 0, 0, 0, 0, 3⟩, .s 15 3]⟩,
    ⟨1, 1, 5, 12, [[.g 21 5, .s 13], [.s 1, .s 1], [.s 6, .s 6], [.g 7 5, .f ⟨8, 5, 1, 0, 0, 0, 0, 0, 0⟩], [.g 7 6, .f ⟨8, 6, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 1 2, .s 1 2]⟩,
    ⟨1, 1, 6, 13, [[.g 21 5, .s 13], [.g 21 6, .s 14], [.g 21 7, .s 15], [.s 5, .s 5], [.s 7, .s 7], [.g 7 6, .f ⟨8, 6, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨21, 5, 0, 0, 0, 0, 0, 0, 4⟩, .s 13 4]⟩,
    ⟨1, 1, 7, 14, [[.g 21 7, .s 15], [.s 4, .s 4], [.s 6, .s 6], [.g 7 4, .f ⟨8, 4, 1, 0, 0, 0, 0, 0, 0⟩], [.g 7 6, .f ⟨8, 6, 1, 0, 0, 0, 0, 0, 0⟩], [.g 7 7, .f ⟨8, 7, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 6 4, .s 6 4]⟩,
    ⟨2, 2, 0, 16, [[.g 24 24, .f ⟨24, 24, 1, 0, 1, 0, 0, 0, 0⟩], [.g 7 4, .f ⟨8, 4, 1, 0, 0, 0, 0, 0, 0⟩], [.s 10, .s 10], [.s 0, .s 0]], [.f ⟨7, 4, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨8, 4, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨2, 2, 1, 19, [[.g 24 25, .f ⟨24, 25, 1, 0, 1, 0, 0, 0, 0⟩], [.s 11, .s 11], [.s 13, .s 13], [.s 1, .s 1]], [.s 11 1, .s 11 1]⟩,
    ⟨2, 2, 2, 17, [[.g 24 26, .f ⟨24, 26, 1, 0, 1, 0, 0, 0, 0⟩], [.g 24 27, .f ⟨24, 27, 1, 0, 1, 0, 0, 0, 0⟩], [.s 8, .s 8], [.s 11, .s 11], [.s 2, .s 2]], [.s 8 2, .s 8 2]⟩,
    ⟨2, 2, 3, 18, [[.g 24 27, .f ⟨24, 27, 1, 0, 1, 0, 0, 0, 0⟩], [.s 9, .s 9], [.s 10, .s 10], [.s 2, .s 2], [.s 3, .s 3]], [.s 10 3, .s 10 3]⟩,
    ⟨2, 2, 4, 23, [[.g 24 28, .f ⟨24, 28, 1, 0, 1, 0, 0, 0, 0⟩], [.g 24 31, .f ⟨24, 31, 1, 0, 1, 0, 0, 0, 0⟩], [.s 15, .s 15], [.f ⟨24, 8, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨24, 8, 1, 0, 2, 0, 0, 0, 0⟩], [.s 4, .s 4]], [.f ⟨24, 31, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨24, 31, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨2, 2, 5, 20, [[.g 24 29, .f ⟨24, 29, 1, 0, 1, 0, 0, 0, 0⟩], [.s 9, .s 9], [.s 14, .s 14], [.s 5, .s 5], [.s 6, .s 6]], [.s 9 2, .s 9 2]⟩,
    ⟨2, 2, 6, 21, [[.g 24 29, .f ⟨24, 29, 1, 0, 1, 0, 0, 0, 0⟩], [.g 24 30, .f ⟨24, 30, 1, 0, 1, 0, 0, 0, 0⟩], [.g 24 31, .f ⟨24, 31, 1, 0, 1, 0, 0, 0, 0⟩], [.s 13, .s 13], [.s 15, .s 15], [.s 6, .s 6]], [.f ⟨24, 29, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨24, 29, 1, 0, 1, 0, 0, 0, 4⟩]⟩,
    ⟨2, 2, 7, 22, [[.g 24 31, .f ⟨24, 31, 1, 0, 1, 0, 0, 0, 0⟩], [.s 12, .s 12], [.s 14, .s 14], [.s 4, .s 4], [.s 6, .s 6], [.s 7, .s 7]], [.s 14 4, .s 14 4]⟩]⟩,
  ⟨1, -2, 1, 0, 0, [(-1, 2, 3), (1, 2, 1), (-1, -2, -2)], -1, 2, 3, 4, 0, 0, 0, 0,
   [⟨-2, 2, 0, 16, [[.s 8, .s 8], [.g 9 4, .f ⟨10, 4, 1, 0, 0, 0, 0, 0, 0⟩], [.s 2, .s 2], [.g 24 0, .f ⟨24, 0, 0, 0, 0, 1, 0, 1, 0⟩]], [.f ⟨9, 4, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨10, 4, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨-2, 2, 1, 19, [[.s 9, .s 9], [.s 3, .s 3], [.s 5, .s 5], [.g 24 1, .f ⟨24, 1, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 3 1, .s 3 1]⟩,
    ⟨-2, 2, 2, 17, [[.s 10, .s 10], [.s 11, .s 11], [.s 0, .s 0], [.s 3, .s 3], [.g 24 2, .f ⟨24, 2, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 0 2, .s 0 2]⟩,
    ⟨-2, 2, 3, 18, [[.s 11, .s 11], [.s 1, .s 1], [.s 2, .s 2], [.g 24 2, .f ⟨24, 2, 0, 0, 0, 1, 0, 1, 0⟩], [.g 24 3, .f ⟨24, 3, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 2 3, .s 2 3]⟩,
    ⟨-2, 2, 4, 23, [[.s 12, .s 12], [.s 15, .s 15], [.s 7, .s 7], [.f ⟨24, 8, 0, 0, 0, 0, 0, 1, 0⟩, .f ⟨24, 8, 0, 0, 0, 1, 0, 2, 0⟩], [.g 24 4, .f ⟨24, 4, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 15 3, .s 15 3]⟩,
    ⟨-2, 2, 5, 20, [[.s 13, .s 13], [.s 1, .s 1], [.s 6, .s 6], [.g 24 5, .f ⟨24, 5, 0, 0, 0, 1, 0, 1, 0⟩], [.g 24 6, .f ⟨24, 6, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 1 2, .s 1 2]⟩,
    ⟨-2, 2, 6, 21, [[.s 13, .s 13], [.s 14, .s 14], [.s 15, .s 15], [.s 5, .s 5], [.s 7, .s 7], [.g 24 6, .f ⟨24, 6, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 13 4, .s 13 4]⟩,
    ⟨-2, 2, 7, 22, [[.s 15, .s 15], [.s 4, .s 4], [.s 6, .s 6], [.g 24 4, .f ⟨24, 4, 0, 0, 0, 1, 0, 1, 0⟩], [.g 24 6, .f ⟨24, 6, 0, 0, 0, 1, 0, 1, 0⟩], [.g 24 7, .f ⟨24, 7, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 6 4, .s 6 4]⟩,
    ⟨-1, 1, 0, 8, [[.g 9 0, .f ⟨10, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.g 11 4, .f ⟨25, 12, 1, 0, 0, 0, 0, 0, 0⟩], [.s 10, .s 10], [.g 21 0, .s 0]], [.f ⟨11, 4, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨25, 12, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨-1, 1, 1, 11, [[.g 9 1, .f ⟨10, 1, 1, 0, 0, 0, 0, 0, 0⟩], [.s 11, .s 11], [.s 13, .s 13], [.g 21 1, .s 1]], [.s 11 1, .s 11 1]⟩,
    ⟨-1, 1, 2, 9, [[.g 9 2, .f ⟨10, 2, 1, 0, 0, 0, 0, 0, 0⟩], [.g 9 3, .f ⟨10, 3, 1, 0, 0, 0, 0, 0, 0⟩], [.s 8, .s 8], [.s 11, .s 11], [.g 21 2, .s 2]], [.s 8 2, .s 8 2]⟩,
    ⟨-1, 1, 3, 10, [[.g 9 3, .f ⟨10, 3, 1, 0, 0, 0, 0, 0, 0⟩], [.s 9, .s 9], [.s 10, .s 10], [.g 21 2, .s 2], [.g 21 3, .s 3]], [.s 10 3, .s 10 3]⟩,
    ⟨-1, 1, 4, 15, [[.g 9 4, .f ⟨10, 4, 1, 0, 0, 0, 0, 0, 0⟩], [.g 9 7, .f ⟨10, 7, 1, 0, 0, 0, 0, 0, 0⟩], [.s 15, .s 15], [.g 24 0, .f ⟨24, 0, 0, 0, 0, 1, 0, 1, 0⟩], [.g 21 4, .s 4]], [.f ⟨9, 7, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨10, 7, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨-1, 1, 5, 12, [[.g 9 5, .f ⟨10, 5, 1, 0, 0, 0, 0, 0, 0⟩], [.s 9, .s 9], [.s 14, .s 14], [.g 21 5, .s 5], [.g 21 6, .s 6]], [.s 9 2, .s 9 2]⟩,
    ⟨-1, 1, 6, 13, [[.g 9 5, .f ⟨10, 5, 1, 0, 0, 0, 0, 0, 0⟩], [.g 9 6, .f ⟨10, 6, 1, 0, 0, 0, 0, 0, 0⟩], [.g 9 7, .f ⟨10, 7, 1, 0, 0, 0, 0, 0, 0⟩], [.s 13, .s 13], [.s 15, .s 15], [.g 21 6, .s 6]], [.f ⟨9, 5, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨10, 5, 1, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨-1, 1, 7, 14, [[.g 9 7, .f ⟨10, 7, 1, 0, 0, 0, 0, 0, 0⟩], [.s 12, .s 12], [.s 14, .s 14], [.g 21 4, .s 4], [.g 21 6, .s 6], [.g 21 7, .s 7]], [.s 14 4, .s 14 4]⟩]⟩,
  ⟨2, 2, 1, -2, 1, [(1, 2, 3), (-1, 2, 3)], 1, 2, 3, 4, -1, 2, 3, 4,
   [⟨-1, 2, 0, 16, [[.g 23 0, .s 16, .f ⟨23, 0, 0, 1, 1, 0, 0, 0, 0⟩, .s 16], [.g 23 12, .s 28, .f ⟨23, 12, 0, 1, 1, 0, 0, 0, 0⟩, .s 28], [.s 2, .s 2, .s 2, .s 2], [.s 8, .s 8, .s 8, .s 8]], [.f ⟨23, 12, 0, 0, 0, 0, 0, 0, 3⟩, .s 28 3, .f ⟨23, 12, 0, 1, 1, 0, 0, 0, 3⟩, .s 28 3]⟩,
    ⟨-1, 2, 1, 19, [[.g 23 1, .s 17, .f ⟨23, 1, 0, 1, 1, 0, 0, 0, 0⟩, .s 17], [.s 3, .s 3, .s 3, .s 3], [.s 5, .s 5, .s 5, .s 5], [.s 9, .s 9, .s 9, .s 9]], [.s 3 1, .s 3 1, .s 3 1, .s 3 1]⟩,
    ⟨-1, 2, 2, 17, [[.g 23 2, .s 18, .f ⟨23, 2, 0, 1, 1, 0, 0, 0, 0⟩, .s 18], [.g 23 3, .s 19, .f ⟨23, 3, 0, 1, 1, 0, 0, 0, 0⟩, .s 19], [.s 0, .s 0, .s 0, .s 0], [.s 3, .s 3, .s 3, .s 3], [.s 10, .s 10, .s 10, .s 10]], [.s 0 2, .s 0 2, .s 0 2, .s 0 2]⟩,
    ⟨-1, 2, 3, 18, [[.g 23 3, .s 19, .f ⟨23, 3, 0, 1, 1, 0, 0, 0, 0⟩, .s 19], [.s 1, .s 1, .s 1, .s 1], [.s 2, .s 2, .s 2, .s 2], [.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11]], [.s 2 3, .s 2 3, .s 2 3, .s 2 3]⟩,
    ⟨-1, 2, 4, 23, [[.g 23 4, .s 20, .f ⟨23, 4, 0, 1, 1, 0, 0, 0, 0⟩, .s 20], [.g 23 7, .s 23, .f ⟨23, 7, 0, 1, 1, 0, 0, 0, 0⟩, .s 23], [.s 7, .s 7, .s 7, .s 7], [.s 24, .s 24, .s 24, .s 24], [.s 12, .s 12, .s 12, .s 12]], [.f ⟨23, 7, 0, 0, 0, 0, 0, 0, 3⟩, .s 23 3, .f ⟨23, 7, 0, 1, 1, 0, 0, 0, 3⟩, .s 23 3]⟩,
    ⟨-1, 2, 5, 20, [[.g 23 5, .s 21, .f ⟨23, 5, 0, 1, 1, 0, 0, 0, 0⟩, .s 21], [.s 1, .s 1, .s 1, .s 1], [.s 6, .s 6, .s 6, .s 6], [.s 13, .s 13, .s 13, .s 13], [.s 14, .s 14, .s 14, .s 14]], [.s 1 2, .s 1 2, .s 1 2, .s 1 2]⟩,
    ⟨-1, 2, 6, 21, [[.g 23 5, .s 21, .f ⟨23, 5, 0, 1, 1, 0, 0, 0, 0⟩, .s 21], [.g 23 6, .s 22, .f ⟨23, 6, 0, 1, 1, 0, 0, 0, 0⟩, .s 22], [.g 23 7, .s 23, .f ⟨23, 7, 0, 1, 1, 0, 0, 0, 0⟩, .s 23], [.s 5, .s 5, .s 5, .s 5], [.s 7, .s 7, .s 7, .s 7], [.s 14, .s 14, .s 14, .s 14]], [.f ⟨23, 5, 0, 0, 0, 0, 0, 0, 4⟩, .s 21 4, .f ⟨23, 5, 0, 1, 1, 0, 0, 0, 4⟩, .s 21 4]⟩,
    ⟨-1, 2, 7, 22, [[.g 23 7, .s 23, .f ⟨23, 7, 0, 1, 1, 0, 0, 0, 0⟩, .s 23], [.s 4, .s 4, .s 4, .s 4], [.s 6, .s 6, .s 6, .s 6], [.s 12, .s 12, .s 12, .s 12], [.s 14, .s 14, .s 14, .s 14], [.s 15, .s 15, .s 15, .s 15]], [.s 6 4, .s 6 4, .s 6 4, .s 6 4]⟩,
    ⟨0, 2, 0, 16, [[.s 0, .s 0, .s 0, .s 0], [.g 21 4, .f ⟨22, 12, 1, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 4, 0, 1, 0, 0, 0, 0, 0⟩, .s 20], [.s 10, .s 10, .s 10, .s 10], [.s 24, .s 24, .s 24, .s 24]], [.f ⟨21, 4, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨22, 12, 1, 0, 0, 0, 0, 0, 3⟩, .f ⟨23, 4, 0, 1, 0, 0, 0, 0, 3⟩, .s 20 3]⟩,
    ⟨0, 2, 1, 19, [[.s 1, .s 1, .s 1, .s 1], [.s 11, .s 11, .s 11, .s 11], [.s 13, .s 13, .s 13, .s 13], [.s 25, .s 25, .s 25, .s 25]], [.s 11 1, .s 11 1, .s 11 1, .s 11 1]⟩,
    ⟨0, 2, 2, 17, [[.s 2, .s 2, .s 2, .s 2], [.s 3, .s 3, .s 3, .s 3], [.s 8, .s 8, .s 8, .s 8], [.s 11, .s 11, .s 11, .s 11], [.s 26, .s 26, .s 26, .s 26]], [.s 8 2, .s 8 2, .s 8 2, .s 8 2]⟩,
    ⟨0, 2, 3, 18, [[.s 3, .s 3, .s 3, .s 3], [.s 9, .s 9, .s 9, .s 9], [.s 10, .s 10, .s 10, .s 10], [.s 26, .s 26, .s 26, .s 26], [.s 27, .s 27, .s 27, .s 27]], [.s 10 3, .s 10 3, .s 10 3, .s 10 3]⟩,
    ⟨0, 2, 4, 23, [[.s 4, .s 4, .s 4, .s 4], [.s 7, .s 7, .s 7, .s 7], [.s 15, .s 15, .s 15, .s 15], [.s 16, .s 16, .s 16, .s 16], [.s 28, .s 28, .s 28, .s 28]], [.s 7 3, .s 7 3, .s 7 3, .s 7 3]⟩,
    ⟨0, 2, 5, 20, [[.s 5, .s 5, .s 5, .s 5], [.s 9, .s 9, .s 9, .s 9], [.s 14, .s 14, .s 14, .s 14], [.s 29, .s 29, .s 29, .s 29], [.s 30, .s 30, .s 30, .s 30]], [.s 9 2, .s 9 2, .s 9 2, .s 9 2]⟩,
    ⟨0, 2, 6, 21, [[.s 5, .s 5, .s 5, .s 5], [.s 6, .s 6, .s 6, .s 6], [.s 7, .s 7, .s 7, .s 7], [.s 13, .s 13, .s 13, .s 13], [.s 15, .s 15, .s 15, .s 15], [.s 30, .s 30, .s 30, .s 30]], [.s 5 4, .s 5 4, .s 5 4, .s 5 4]⟩,
    ⟨0, 2, 7, 22, [[.s 7, .s 7, .s 7, .s 7], [.s 12, .s 12, .s 12, .s 12], [.s 14, .s 14, .s 14, .s 14], [.s 28, .s 28, .s 28, .s 28], [.s 30, .s 30, .s 30, .s 30], [.s 31, .s 31, .s 31, .s 31]], [.s 14 4, .s 14 4, .s 14 4, .s 14 4]⟩,
    ⟨0, 3, 0, 24, [[.s 24, .s 24, .s 24, .s 24], [.s 12, .s 12, .s 12, .s 12], [.s 18, .s 18, .s 18, .s 18], [.s 0, .s 0, .s 0, .s 0]], [.s 12 3, .s 12 3, .s 12 3, .s 12 3]⟩,
    ⟨0, 3, 1, 27, [[.s 25, .s 25, .s 25, .s 25], [.s 19, .s 19, .s 19, .s 19], [.s 21, .s 21, .s 21, .s 21], [.s 1, .s 1, .s 1, .s 1]], [.s 19 1, .s 19 1, .s 19 1, .s 19 1]⟩,
    ⟨0, 3, 2, 25, [[.s 26, .s 26, .s 26, .s 26], [.s 27, .s 27, .s 27, .s 27], [.s 16, .s 16, .s 16, .s 16], [.s 19, .s 19, .s 19, .s 19], [.s 2, .s 2, .s 2, .s 2]], [.s 16 2, .s 16 2, .s 16 2, .s 16 2]⟩,
    ⟨0, 3, 3, 26, [[.s 27, .s 27, .s 27, .s 27], [.s 17, .s 17, .s 17, .s 17], [.s 18, .s 18, .s 18, .s 18], [.s 2, .s 2, .s 2, .s 2], [.s 3, .s 3, .s 3, .s 3]], [.s 18 3, .s 18 3, .s 18 3, .s 18 3]⟩,
    ⟨0, 3, 4, 31, [[.s 28, .s 28, .s 28, .s 28], [.s 31, .s 31, .s 31, .s 31], [.s 23, .s 23, .s 23, .s 23], [.s 8, .s 8, .s 8, .s 8], [.s 4, .s 4, .s 4, .s 4]], [.s 31 3, .s 31 3, .s 31 3, .s 31 3]⟩,
    ⟨0, 3, 5, 28, [[.s 29, .s 29, .s 29, .s 29], [.s 17, .s 17, .s 17, .s 17], [.s 22, .s 22, .s 22, .s 22], [.s 5, .s 5, .s 5, .s 5], [.s 6, .s 6, .s 6, .s 6]], [.s 17 2, .s 17 2, .s 17 2, .s 17 2]⟩,
    ⟨0, 3, 6, 29, [[.s 29, .s 29, .s 29, .s 29], [.s 30, .s 30, .s 30, .s 30], [.s 31, .s 31, .s 31, .s 31], [.s 21, .s 21, .s 21, .s 21], [.s 23, .s 23, .s 23, .s 23], [.s 6, .s 6, .s 6, .s 6]], [.s 29 4, .s 29 4, .s 29 4, .s 29 4]⟩,
    ⟨0, 3, 7, 30, [[.s 31, .s 31, .s 31, .s 31], [.s 20, .s 20, .s 20, .s 20], [.s 22, .s 22, .s 22, .s 22], [.s 4, .s 4, .s 4, .s 4], [.s 6, .s 6, .s 6, .s 6], [.s 7, .s 7, .s 7, .s 7]], [.s 22 4, .s 22 4, .s 22 4, .s 22 4]⟩,
    ⟨1, 2, 0, 16, [[.s 8, .s 8, .s 8, .s 8], [.g 22 4, .f ⟨22, 4, 1, 0, 1, 0, 0, 0, 0⟩, .s 4, .s 4], [.s 26, .s 26, .s 26, .s 26], [.g 22 8, .f ⟨22, 8, 1, 0, 1, 0, 0, 0, 0⟩, .s 16, .s 16]], [.f ⟨22, 4, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨22, 4, 1, 0, 1, 0, 0, 0, 3⟩, .s 4 3, .s 4 3]⟩,
    ⟨1, 2, 1, 19, [[.s 9, .s 9, .s 9, .s 9], [.s 27, .s 27, .s 27, .s 27], [.s 29, .s 29, .s 29, .s 29], [.g 22 9, .f ⟨22, 9, 1, 0, 1, 0, 0, 0, 0⟩, .s 17, .s 17]], [.s 27 1, .s 27 1, .s 27 1, .s 27 1]⟩,
    ⟨1, 2, 2, 17, [[.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11], [.s 24, .s 24, .s 24, .s 24], [.s 27, .s 27, .s 27, .s 27], [.g 22 10, .f ⟨22, 10, 1, 0, 1, 0, 0, 0, 0⟩, .s 18, .s 18]], [.s 24 2, .s 24 2, .s 24 2, .s 24 2]⟩,
    ⟨1, 2, 3, 18, [[.s 11, .s 11, .s 11, .s 11], [.s 25, .s 25, .s 25, .s 25], [.s 26, .s 26, .s 26, .s 26], [.g 22 10, .f ⟨22, 10, 1, 0, 1, 0, 0, 0, 0⟩, .s 18, .s 18], [.g 22 11, .f ⟨22, 11, 1, 0, 1, 0, 0, 0, 0⟩, .s 19, .s 19]], [.s 26 3, .s 26 3, .s 26 3, .s 26 3]⟩,
    ⟨1, 2, 4, 23, [[.s 12, .s 12, .s 12, .s 12], [.s 15, .s 15, .s 15, .s 15], [.s 31, .s 31, .s 31, .s 31], [.s 0, .s 0, .s 0, .s 0], [.g 22 12, .f ⟨22, 12, 1, 0, 1, 0, 0, 0, 0⟩, .s 20, .s 20]], [.s 15 3, .s 15 3, .s 15 3, .s 15 3]⟩,
    ⟨1, 2, 5, 20, [[.s 13, .s 13, .s 13, .s 13], [.s 25, .s 25, .s 25, .s 25], [.s 30, .s 30, .s 30, .s 30], [.g 22 13, .f ⟨22, 13, 1, 0, 1, 0, 0, 0, 0⟩, .s 21, .s 21], [.g 22 14, .f ⟨22, 14, 1, 0, 1, 0, 0, 0, 0⟩, .s 22, .s 22]], [.s 25 2, .s 25 2, .s 25 2, .s 25 2]⟩,
    ⟨1, 2, 6, 21, [[.s 13, .s 13, .s 13, .s 13], [.s 14, .s 14, .s 14, .s 14], [.s 15, .s 15, .s 15, .s 15], [.s 29, .s 29, .s 29, .s 29], [.s 31, .s 31, .s 31, .s 31], [.g 22 14, .f ⟨22, 14, 1, 0, 1, 0, 0, 0, 0⟩, .s 22, .s 22]], [.s 13 4, .s 13 4, .s 13 4, .s 13 4]⟩,
    ⟨1, 2, 7, 22, [[.s 15, .s 15, .s 15, .s 15], [.s 28, .s 28, .s 28, .s 28], [.s 30, .s 30, .s 30, .s 30], [.g 22 12, .f ⟨22, 12, 1, 0, 1, 0, 0, 0, 0⟩, .s 20, .s 20], [.g 22 14, .f ⟨22, 14, 1, 0, 1, 0, 0, 0, 0⟩, .s 22, .s 22], [.g 22 15, .f ⟨22, 15, 1, 0, 1, 0, 0, 0, 0⟩, .s 23, .s 23]], [.s 30 4, .s 30 4, .s 30 4, .s 30 4]⟩]⟩,
  ⟨1, -2, 1, 0, 0, [(0, 8, 3), (-1, -2, 1), (1, 2, -2)], 0, 8, 3, 8, 0, 0, 0, 0,
   [⟨-4, 1, 0, 10, [[.g 26 56, .f ⟨26, 56, 1, 0, 1, 0, 0, 0, 0⟩], [.g 12 20, .f ⟨26, 52, 1, 0, 0, 0, 0, 0, 0⟩], [.s 2, .s 2], [.s 8, .s 8]], [.f ⟨12, 20, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨26, 52, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨-4, 1, 1, 12, [[.g 26 57, .f ⟨26, 57, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3, .s 3], [.s 5, .s 5], [.s 9, .s 9]], [.s 3 1, .s 3 1]⟩,
    ⟨-4, 1, 2, 11, [[.g 26 58, .f ⟨26, 58, 1, 0, 1, 0, 0, 0, 0⟩], [.g 26 59, .f ⟨26, 59, 1, 0, 1, 0, 0, 0, 0⟩], [.s 0, .s 0], [.s 3, .s 3], [.s 10, .s 10]], [.s 0 2, .s 0 2]⟩,
    ⟨-4, 1, 3, 11, [[.g 26 59, .f ⟨26, 59, 1, 0, 1, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 2, .s 2], [.s 10, .s 10], [.s 11, .s 11]], [.s 10 1, .s 10 1]⟩,
    ⟨-4, 1, 4, 15, [[.g 26 60, .f ⟨26, 60, 1, 0, 1, 0, 0, 0, 0⟩], [.g 26 63, .f ⟨26, 63, 1, 0, 1, 0, 0, 0, 0⟩], [.s 7, .s 7], [.g 10 0, .f ⟨10, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.s 12, .s 12]], [.s 7 1, .s 7 1]⟩,
    ⟨-4, 1, 5, 13, [[.g 26 61, .f ⟨26, 61, 1, 0, 1, 0, 0, 0, 0⟩], [.s 1, .s 1], [.s 6, .s 6], [.s 13, .s 13], [.s 14, .s 14]], [.s 1 2, .s 1 2]⟩,
    ⟨-4, 1, 6, 14, [[.g 26 61, .f ⟨26, 61, 1, 0, 1, 0, 0, 0, 0⟩], [.g 26 62, .f ⟨26, 62, 1, 0, 1, 0, 0, 0, 0⟩], [.g 26 63, .f ⟨26, 63, 1, 0, 1, 0, 0, 0, 0⟩], [.s 5, .s 5], [.s 7, .s 7], [.s 14, .s 14]], [.s 5 2, .s 5 2]⟩,
    ⟨-4, 1, 7, 14, [[.g 26 63, .f ⟨26, 63, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4, .s 4], [.s 6, .s 6], [.s 12, .s 12], [.s 14, .s 14], [.s 15, .s 15]], [.s 14 2, .s 14 2]⟩,
    ⟨-3, 1, 0, 9, [[.s 0, .s 0], [.g 12 12, .f ⟨26, 60, 1, 0, 0, 0, 0, 0, 0⟩], [.s 10, .s 10], [.g 9 0, .f ⟨10, 0, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨12, 12, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨26, 60, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨-3, 1, 1, 11, [[.s 1, .s 1], [.s 11, .s 11], [.s 13, .s 13], [.g 9 1, .f ⟨10, 1, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 11 1, .s 11 1]⟩,
    ⟨-3, 1, 2, 10, [[.s 2, .s 2], [.s 3, .s 3], [.s 8, .s 8], [.s 11, .s 11], [.g 9 2, .f ⟨10, 2, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 8 2, .s 8 2]⟩,
    ⟨-3, 1, 3, 10, [[.s 3, .s 3], [.s 9, .s 9], [.s 10, .s 10], [.g 9 2, .f ⟨10, 2, 1, 0, 0, 0, 0, 0, 0⟩], [.g 9 3, .f ⟨10, 3, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨9, 2, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨10, 2, 1, 0, 0, 0, 0, 0, 1⟩]⟩,
    ⟨-3, 1, 4, 15, [[.s 4, .s 4], [.s 7, .s 7], [.s 15, .s 15], [.f ⟨23, 8, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨23, 8, 1, 0, 2, 0, 0, 0, 0⟩], [.g 9 4, .f ⟨10, 4, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 7 3, .s 7 3]⟩,
    ⟨-3, 1, 5, 12, [[.s 5, .s 5], [.s 9, .s 9], [.s 14, .s 14], [.g 9 5, .f ⟨10, 5, 1, 0, 0, 0, 0, 0, 0⟩], [.g 9 6, .f ⟨10, 6, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 9 2, .s 9 2]⟩,
    ⟨-3, 1, 6, 13, [[.s 5, .s 5], [.s 6, .s 6], [.s 7, .s 7], [.s 13, .s 13], [.s 15, .s 15], [.g 9 6, .f ⟨10, 6, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 13 2, .s 13 2]⟩,
    ⟨-3, 1, 7, 14, [[.s 7, .s 7], [.s 12, .s 12], [.s 14, .s 14], [.g 9 4, .f ⟨10, 4, 1, 0, 0, 0, 0, 0, 0⟩], [.g 9 6, .f ⟨10, 6, 1, 0, 0, 0, 0, 0, 0⟩], [.g 9 7, .f ⟨10, 7, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 14 4, .s 14 4]⟩]⟩,
  ⟨2, -2, 1, -8, 0, [(0, 8, 3), (-1, -2, 3)], 0, 8, 3, 8, -1, -2, 3, 8,
   [⟨-12, 1, 0, 18, [[.s 56, .s 56, .s 56, .s 56], [.f ⟨12, 20, 0, 0, 1, 0, 0, 0, 0⟩, .s 52, .f ⟨12, 20, 0, 1, 2, 0, 0, 0, 0⟩, .s 52], [.s 2, .s 2, .s 2, .s 2], [.s 8, .s 8, .s 8, .s 8]], [.f ⟨12, 20, 0, 0, 1, 0, 0, 0, 3⟩, .s 52 3, .f ⟨12, 20, 0, 1, 2, 0, 0, 0, 3⟩, .s 52 3]⟩,
    ⟨-12, 1, 1, 20, [[.s 57, .s 57, .s 57, .s 57], [.s 3, .s 3, .s 3, .s 3], [.s 5, .s 5, .s 5, .s 5], [.s 9, .s 9, .s 9, .s 9]], [.s 3 1, .s 3 1, .s 3 1, .s 3 1]⟩,
    ⟨-12, 1, 2, 19, [[.s 58, .s 58, .s 58, .s 58], [.s 59, .s 59, .s 59, .s 59], [.s 0, .s 0, .s 0, .s 0], [.s 3, .s 3, .s 3, .s 3], [.s 10, .s 10, .s 10, .s 10]], [.s 0 2, .s 0 2, .s 0 2, .s 0 2]⟩,
    ⟨-12, 1, 3, 19, [[.s 59, .s 59, .s 59, .s 59], [.s 1, .s 1, .s 1, .s 1], [.s 2, .s 2, .s 2, .s 2], [.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11]], [.s 10 1, .s 10 1, .s 10 1, .s 10 1]⟩,
    ⟨-12, 1, 4, 23, [[.s 60, .s 60, .s 60, .s 60], [.s 63, .s 63, .s 63, .s 63], [.s 7, .s 7, .s 7, .s 7], [.s 16, .s 16, .s 16, .s 16], [.s 12, .s 12, .s 12, .s 12]], [.s 7 1, .s 7 1, .s 7 1, .s 7 1]⟩,
    ⟨-12, 1, 5, 21, [[.s 61, .s 61, .s 61, .s 61], [.s 1, .s 1, .s 1, .s 1], [.s 6, .s 6, .s 6, .s 6], [.s 13, .s 13, .s 13, .s 13], [.s 14, .s 14, .s 14, .s 14]], [.s 1 2, .s 1 2, .s 1 2, .s 1 2]⟩,
    ⟨-12, 1, 6, 22, [[.s 61, .s 61, .s 61, .s 61], [.s 62, .s 62, .s 62, .s 62], [.s 63, .s 63, .s 63, .s 63], [.s 5, .s 5, .s 5, .s 5], [.s 7, .s 7, .s 7, .s 7], [.s 14, .s 14, .s 14, .s 14]], [.s 5 2, .s 5 2, .s 5 2, .s 5 2]⟩,
    ⟨-12, 1, 7, 22, [[.s 63, .s 63, .s 63, .s 63], [.s 4, .s 4, .s 4, .s 4], [.s 6, .s 6, .s 6, .s 6], [.s 12, .s 12, .s 12, .s 12], [.s 14, .s 14, .s 14, .s 14], [.s 15, .s 15, .s 15, .s 15]], [.s 14 2, .s 14 2, .s 14 2, .s 14 2]⟩,
    ⟨-11, 1, 0, 17, [[.s 0, .s 0, .s 0, .s 0], [.f ⟨12, 12, 0, 0, 1, 0, 0, 0, 0⟩, .s 60, .f ⟨12, 12, 0, 1, 2, 0, 0, 0, 0⟩, .s 60], [.s 10, .s 10, .s 10, .s 10], [.s 16, .s 16, .s 16, .s 16]], [.f ⟨12, 12, 0, 0, 1, 0, 0, 0, 3⟩, .s 60 3, .f ⟨12, 12, 0, 1, 2, 0, 0, 0, 3⟩, .s 60 3]⟩,
    ⟨-11, 1, 1, 19, [[.s 1, .s 1, .s 1, .s 1], [.s 11, .s 11, .s 11, .s 11], [.s 13, .s 13, .s 13, .s 13], [.s 17, .s 17, .s 17, .s 17]], [.s 11 1, .s 11 1, .s 11 1, .s 11 1]⟩,
    ⟨-11, 1, 2, 18, [[.s 2, .s 2, .s 2, .s 2], [.s 3, .s 3, .s 3, .s 3], [.s 8, .s 8, .s 8, .s 8], [.s 11, .s 11, .s 11, .s 11], [.s 18, .s 18, .s 18, .s 18]], [.s 8 2, .s 8 2, .s 8 2, .s 8 2]⟩,
    ⟨-11, 1, 3, 18, [[.s 3, .s 3, .s 3, .s 3], [.s 9, .s 9, .s 9, .s 9], [.s 10, .s 10, .s 10, .s 10], [.s 18, .s 18, .s 18, .s 18], [.s 19, .s 19, .s 19, .s 19]], [.s 18 1, .s 18 1, .s 18 1, .s 18 1]⟩,
    ⟨-11, 1, 4, 22, [[.s 4, .s 4, .s 4, .s 4], [.s 7, .s 7, .s 7, .s 7], [.s 15, .s 15, .s 15, .s 15], [.s 24, .s 24, .s 24, .s 24], [.s 20, .s 20, .s 20, .s 20]], [.s 15 1, .s 15 1, .s 15 1, .s 15 1]⟩,
    ⟨-11, 1, 5, 20, [[.s 5, .s 5, .s 5, .s 5], [.s 9, .s 9, .s 9, .s 9], [.s 14, .s 14, .s 14, .s 14], [.s 21, .s 21, .s 21, .s 21], [.s 22, .s 22, .s 22, .s 22]], [.s 9 2, .s 9 2, .s 9 2, .s 9 2]⟩,
    ⟨-11, 1, 6, 21, [[.s 5, .s 5, .s 5, .s 5], [.s 6, .s 6, .s 6, .s 6], [.s 7, .s 7, .s 7, .s 7], [.s 13, .s 13, .s 13, .s 13], [.s 15, .s 15, .s 15, .s 15], [.s 22, .s 22, .s 22, .s 22]], [.s 13 2, .s 13 2, .s 13 2, .s 13 2]⟩,
    ⟨-11, 1, 7, 21, [[.s 7, .s 7, .s 7, .s 7], [.s 12, .s 12, .s 12, .s 12], [.s 14, .s 14, .s 14, .s 14], [.s 20, .s 20, .s 20, .s 20], [.s 22, .s 22, .s 22, .s 22], [.s 23, .s 23, .s 23, .s 23]], [.s 22 2, .s 22 2, .s 22 2, .s 22 2]⟩,
    ⟨-10, 1, 0, 16, [[.s 8, .s 8, .s 8, .s 8], [.f ⟨12, 4, 0, 0, 1, 0, 0, 0, 0⟩, .s 4, .f ⟨12, 4, 0, 1, 2, 0, 0, 0, 0⟩, .s 4], [.s 18, .s 18, .s 18, .s 18], [.s 24, .s 24, .s 24, .s 24]], [.f ⟨12, 4, 0, 0, 1, 0, 0, 0, 3⟩, .s 4 3, .f ⟨12, 4, 0, 1, 2, 0, 0, 0, 3⟩, .s 4 3]⟩,
    ⟨-10, 1, 1, 18, [[.s 9, .s 9, .s 9, .s 9], [.s 19, .s 19, .s 19, .s 19], [.s 21, .s 21, .s 21, .s 21], [.s 25, .s 25, .s 25, .s 25]], [.s 19 1, .s 19 1, .s 19 1, .s 19 1]⟩,
    ⟨-10, 1, 2, 17, [[.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11], [.s 16, .s 16, .s 16, .s 16], [.s 19, .s 19, .s 19, .s 19], [.s 26, .s 26, .s 26, .s 26]], [.s 16 2, .s 16 2, .s 16 2, .s 16 2]⟩,
    ⟨-10, 1, 3, 17, [[.s 11, .s 11, .s 11, .s 11], [.s 17, .s 17, .s 17, .s 17], [.s 18, .s 18, .s 18, .s 18], [.s 26, .s 26, .s 26, .s 26], [.s 27, .s 27, .s 27, .s 27]], [.s 26 1, .s 26 1, .s 26 1, .s 26 1]⟩,
    ⟨-10, 1, 4, 21, [[.s 12, .s 12, .s 12, .s 12], [.s 15, .s 15, .s 15, .s 15], [.s 23, .s 23, .s 23, .s 23], [.s 32, .s 32, .s 32, .s 32], [.s 28, .s 28, .s 28, .s 28]], [.s 23 1, .s 23 1, .s 23 1, .s 23 1]⟩,
    ⟨-10, 1, 5, 19, [[.s 13, .s 13, .s 13, .s 13], [.s 17, .s 17, .s 17, .s 17], [.s 22, .s 22, .s 22, .s 22], [.s 29, .s 29, .s 29, .s 29], [.s 30, .s 30, .s 30, .s 30]], [.s 17 2, .s 17 2, .s 17 2, .s 17 2]⟩,
    ⟨-10, 1, 6, 20, [[.s 13, .s 13, .s 13, .s 13], [.s 14, .s 14, .s 14, .s 14], [.s 15, .s 15, .s 15, .s 15], [.s 21, .s 21, .s 21, .s 21], [.s 23, .s 23, .s 23, .s 23], [.s 30, .s 30, .s 30, .s 30]], [.s 21 2, .s 21 2, .s 21 2, .s 21 2]⟩,
    ⟨-10, 1, 7, 20, [[.s 15, .s 15, .s 15, .s 15], [.s 20, .s 20, .s 20, .s 20], [.s 22, .s 22, .s 22, .s 22], [.s 28, .s 28, .s 28, .s 28], [.s 30, .s 30, .s 30, .s 30], [.s 31, .s 31, .s 31, .s 31]], [.s 30 2, .s 30 2, .s 30 2, .s 30 2]⟩,
    ⟨-9, 1, 0, 15, [[.s 16, .s 16, .s 16, .s 16], [.g 12 60, .s 12, .f ⟨12, 60, 0, 1, 1, 0, 0, 0, 0⟩, .s 12], [.s 26, .s 26, .s 26, .s 26], [.s 32, .s 32, .s 32, .s 32]], [.f ⟨12, 60, 0, 0, 0, 0, 0, 0, 3⟩, .s 12 3, .f ⟨12, 60, 0, 1, 1, 0, 0, 0, 3⟩, .s 12 3]⟩,
    ⟨-9, 1, 1, 17, [[.s 17, .s 17, .s 17, .s 17], [.s 27, .s 27, .s 27, .s 27], [.s 29, .s 29, .s 29, .s 29], [.s 33, .s 33, .s 33, .s 33]], [.s 27 1, .s 27 1, .s 27 1, .s 27 1]⟩,
    ⟨-9, 1, 2, 16, [[.s 18, .s 18, .s 18, .s 18], [.s 19, .s 19, .s 19, .s 19], [.s 24, .s 24, .s 24, .s 24], [.s 27, .s 27, .s 27, .s 27], [.s 34, .s 34, .s 34, .s 34]], [.s 24 2, .s 24 2, .s 24 2, .s 24 2]⟩,
    ⟨-9, 1, 3, 16, [[.s 19, .s 19, .s 19, .s 19], [.s 25, .s 25, .s 25, .s 25], [.s 26, .s 26, .s 26, .s 26], [.s 34, .s 34, .s 34, .s 34], [.s 35, .s 35, .s 35, .s 35]], [.s 34 1, .s 34 1, .s 34 1, .s 34 1]⟩,
    ⟨-9, 1, 4, 20, [[.s 20, .s 20, .s 20, .s 20], [.s 23, .s 23, .s 23, .s 23], [.s 31, .s 31, .s 31, .s 31], [.s 40, .s 40, .s 40, .s 40], [.s 36, .s 36, .s 36, .s 36]], [.s 31 1, .s 31 1, .s 31 1, .s 31 1]⟩,
    ⟨-9, 1, 5, 18, [[.s 21, .s 21, .s 21, .s 21], [.s 25, .s 25, .s 25, .s 25], [.s 30, .s 30, .s 30, .s 30], [.s 37, .s 37, .s 37, .s 37], [.s 38, .s 38, .s 38, .s 38]], [.s 25 2, .s 25 2, .s 25 2, .s 25 2]⟩,
    ⟨-9, 1, 6, 19, [[.s 21, .s 21, .s 21, .s 21], [.s 22, .s 22, .s 22, .s 22], [.s 23, .s 23, .s 23, .s 23], [.s 29, .s 29, .s 29, .s 29], [.s 31, .s 31, .s 31, .s 31], [.s 38, .s 38, .s 38, .s 38]], [.s 29 2, .s 29 2, .s 29 2, .s 29 2]⟩,
    ⟨-9, 1, 7, 19, [[.s 23, .s 23, .s 23, .s 23], [.s 28, .s 28, .s 28, .s 28], [.s 30, .s 30, .s 30, .s 30], [.s 36, .s 36, .s 36, .s 36], [.s 38, .s 38, .s 38, .s 38], [.s 39, .s 39, .s 39, .s 39]], [.s 38 2, .s 38 2, .s 38 2, .s 38 2]⟩,
    ⟨-8, 1, 0, 14, [[.s 24, .s 24, .s 24, .s 24], [.g 12 52, .s 20, .f ⟨12, 52, 0, 1, 1, 0, 0, 0, 0⟩, .s 20], [.s 34, .s 34, .s 34, .s 34], [.s 40, .s 40, .s 40, .s 40]], [.f ⟨12, 52, 0, 0, 0, 0, 0, 0, 3⟩, .s 20 3, .f ⟨12, 52, 0, 1, 1, 0, 0, 0, 3⟩, .s 20 3]⟩,
    ⟨-8, 1, 1, 16, [[.s 25, .s 25, .s 25, .s 25], [.s 35, .s 35, .s 35, .s 35], [.s 37, .s 37, .s 37, .s 37], [.s 41, .s 41, .s 41, .s 41]], [.s 35 1, .s 35 1, .s 35 1, .s 35 1]⟩,
    ⟨-8, 1, 2, 15, [[.s 26, .s 26, .s 26, .s 26], [.s 27, .s 27, .s 27, .s 27], [.s 32, .s 32, .s 32, .s 32], [.s 35, .s 35, .s 35, .s 35], [.s 42, .s 42, .s 42, .s 42]], [.s 32 2, .s 32 2, .s 32 2, .s 32 2]⟩,
    ⟨-8, 1, 3, 15, [[.s 27, .s 27, .s 27, .s 27], [.s 33, .s 33, .s 33, .s 33], [.s 34, .s 34, .s 34, .s 34], [.s 42, .s 42, .s 42, .s 42], [.s 43, .s 43, .s 43, .s 43]], [.s 42 1, .s 42 1, .s 42 1, .s 42 1]⟩,
    ⟨-8, 1, 4, 19, [[.s 28, .s 28, .s 28, .s 28], [.s 31, .s 31, .s 31, .s 31], [.s 39, .s 39, .s 39, .s 39], [.s 48, .s 48, .s 48, .s 48], [.s 44, .s 44, .s 44, .s 44]], [.s 39 1, .s 39 1, .s 39 1, .s 39 1]⟩,
    ⟨-8, 1, 5, 17, [[.s 29, .s 29, .s 29, .s 29], [.s 33, .s 33, .s 33, .s 33], [.s 38, .s 38, .s 38, .s 38], [.s 45, .s 45, .s 45, .s 45], [.s 46, .s 46, .s 46, .s 46]], [.s 33 2, .s 33 2, .s 33 2, .s 33 2]⟩,
    ⟨-8, 1, 6, 18, [[.s 29, .s 29, .s 29, .s 29], [.s 30, .s 30, .s 30, .s 30], [.s 31, .s 31, .s 31, .s 31], [.s 37, .s 37, .s 37, .s 37], [.s 39, .s 39, .s 39, .s 39], [.s 46, .s 46, .s 46, .s 46]], [.s 37 2, .s 37 2, .s 37 2, .s 37 2]⟩,
    ⟨-8, 1, 7, 18, [[.s 31, .s 31, .s 31, .s 31], [.s 36, .s 36, .s 36, .s 36], [.s 38, .s 38, .s 38, .s 38], [.s 44, .s 44, .s 44, .s 44], [.s 46, .s 46, .s 46, .s 46], [.s 47, .s 47, .s 47, .s 47]], [.s 46 2, .s 46 2, .s 46 2, .s 46 2]⟩,
    ⟨-7, 1, 0, 13, [[.s 32, .s 32, .s 32, .s 32], [.g 12 44, .s 28, .f ⟨12, 44, 0, 1, 1, 0, 0, 0, 0⟩, .s 28], [.s 42, .s 42, .s 42, .s 42], [.s 48, .s 48, .s 48, .s 48]], [.f ⟨12, 44, 0, 0, 0, 0, 0, 0, 3⟩, .s 28 3, .f ⟨12, 44, 0, 1, 1, 0, 0, 0, 3⟩, .s 28 3]⟩,
    ⟨-7, 1, 1, 15, [[.s 33, .s 33, .s 33, .s 33], [.s 43, .s 43, .s 43, .s 43], [.s 45, .s 45, .s 45, .s 45], [.s 49, .s 49, .s 49, .s 49]], [.s 43 1, .s 43 1, .s 43 1, .s 43 1]⟩,
    ⟨-7, 1, 2, 14, [[.s 34, .s 34, .s 34, .s 34], [.s 35, .s 35, .s 35, .s 35], [.s 40, .s 40, .s 40, .s 40], [.s 43, .s 43, .s 43, .s 43], [.s 50, .s 50, .s 50, .s 50]], [.s 40 2, .s 40 2, .s 40 2, .s 40 2]⟩,
    ⟨-7, 1, 3, 14, [[.s 35, .s 35, .s 35, .s 35], [.s 41, .s 41, .s 41, .s 41], [.s 42, .s 42, .s 42, .s 42], [.s 50, .s 50, .s 50, .s 50], [.s 51, .s 51, .s 51, .s 51]], [.s 50 1, .s 50 1, .s 50 1, .s 50 1]⟩,
    ⟨-7, 1, 4, 18, [[.s 36, .s 36, .s 36, .s 36], [.s 39, .s 39, .s 39, .s 39], [.s 47, .s 47, .s 47, .s 47], [.s 56, .s 56, .s 56, .s 56], [.s 52, .s 52, .s 52, .s 52]], [.s 47 1, .s 47 1, .s 47 1, .s 47 1]⟩,
    ⟨-7, 1, 5, 16, [[.s 37, .s 37, .s 37, .s 37], [.s 41, .s 41, .s 41, .s 41], [.s 46, .s 46, .s 46, .s 46], [.s 53, .s 53, .s 53, .s 53], [.s 54, .s 54, .s 54, .s 54]], [.s 41 2, .s 41 2, .s 41 2, .s 41 2]⟩,
    ⟨-7, 1, 6, 17, [[.s 37, .s 37, .s 37, .s 37], [.s 38, .s 38, .s 38, .s 38], [.s 39, .s 39, .s 39, .s 39], [.s 45, .s 45, .s 45, .s 45], [.s 47, .s 47, .s 47, .s 47], [.s 54, .s 54, .s 54, .s 54]], [.s 45 2, .s 45 2, .s 45 2, .s 45 2]⟩,
    ⟨-7, 1, 7, 17, [[.s 39, .s 39, .s 39, .s 39], [.s 44, .s 44, .s 44, .s 44], [.s 46, .s 46, .s 46, .s 46], [.s 52, .s 52, .s 52, .s 52], [.s 54, .s 54, .s 54, .s 54], [.s 55, .s 55, .s 55, .s 55]], [.s 54 2, .s 54 2, .s 54 2, .s 54 2]⟩,
    ⟨-6, 1, 0, 12, [[.s 40, .s 40, .s 40, .s 40], [.g 12 36, .s 36, .f ⟨12, 36, 0, 1, 1, 0, 0, 0, 0⟩, .s 36], [.s 50, .s 50, .s 50, .s 50], [.s 56, .s 56, .s 56, .s 56]], [.f ⟨12, 36, 0, 0, 0, 0, 0, 0, 3⟩, .s 36 3, .f ⟨12, 36, 0, 1, 1, 0, 0, 0, 3⟩, .s 36 3]⟩,
    ⟨-6, 1, 1, 14, [[.s 41, .s 41, .s 41, .s 41], [.s 51, .s 51, .s 51, .s 51], [.s 53, .s 53, .s 53, .s 53], [.s 57, .s 57, .s 57, .s 57]], [.s 51 1, .s 51 1, .s 51 1, .s 51 1]⟩,
    ⟨-6, 1, 2, 13, [[.s 42, .s 42, .s 42, .s 42], [.s 43, .s 43, .s 43, .s 43], [.s 48, .s 48, .s 48, .s 48], [.s 51, .s 51, .s 51, .s 51], [.s 58, .s 58, .s 58, .s 58]], [.s 48 2, .s 48 2, .s 48 2, .s 48 2]⟩,
    ⟨-6, 1, 3, 13, [[.s 43, .s 43, .s 43, .s 43], [.s 49, .s 49, .s 49, .s 49], [.s 50, .s 50, .s 50, .s 50], [.s 58, .s 58, .s 58, .s 58], [.s 59, .s 59, .s 59, .s 59]], [.s 58 1, .s 58 1, .s 58 1, .s 58 1]⟩,
    ⟨-6, 1, 4, 17, [[.s 44, .s 44, .s 44, .s 44], [.s 47, .s 47, .s 47, .s 47], [.s 55, .s 55, .s 55, .s 55], [.f ⟨25, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 0, 1, 0, 2, 0, 0, 0, 0⟩, .s 0, .s 0], [.s 60, .s 60, .s 60, .s 60]], [.s 55 1, .s 55 1, .s 55 1, .s 55 1]⟩,
    ⟨-6, 1, 5, 15, [[.s 45, .s 45, .s 45, .s 45], [.s 49, .s 49, .s 49, .s 49], [.s 54, .s 54, .s 54, .s 54], [.s 61, .s 61, .s 61, .s 61], [.s 62, .s 62, .s 62, .s 62]], [.s 49 2, .s 49 2, .s 49 2, .s 49 2]⟩,
    ⟨-6, 1, 6, 16, [[.s 45, .s 45, .s 45, .s 45], [.s 46, .s 46, .s 46, .s 46], [.s 47, .s 47, .s 47, .s 47], [.s 53, .s 53, .s 53, .s 53], [.s 55, .s 55, .s 55, .s 55], [.s 62, .s 62, .s 62, .s 62]], [.s 53 2, .s 53 2, .s 53 2, .s 53 2]⟩,
    ⟨-6, 1, 7, 16, [[.s 47, .s 47, .s 47, .s 47], [.s 52, .s 52, .s 52, .s 52], [.s 54, .s 54, .s 54, .s 54], [.s 60, .s 60, .s 60, .s 60], [.s 62, .s 62, .s 62, .s 62], [.s 63, .s 63, .s 63, .s 63]], [.s 62 2, .s 62 2, .s 62 2, .s 62 2]⟩,
    ⟨-5, 1, 0, 11, [[.s 48, .s 48, .s 48, .s 48], [.g 12 28, .s 44, .f ⟨12, 28, 0, 1, 1, 0, 0, 0, 0⟩, .s 44], [.s 58, .s 58, .s 58, .s 58], [.g 25 0, .f ⟨25, 0, 1, 0, 1, 0, 0, 0, 0⟩, .s 0, .s 0]], [.f ⟨12, 28, 0, 0, 0, 0, 0, 0, 3⟩, .s 44 3, .f ⟨12, 28, 0, 1, 1, 0, 0, 0, 3⟩, .s 44 3]⟩,
    ⟨-5, 1, 1, 13, [[.s 49, .s 49, .s 49, .s 49], [.s 59, .s 59, .s 59, .s 59], [.s 61, .s 61, .s 61, .s 61], [.g 25 1, .f ⟨25, 1, 1, 0, 1, 0, 0, 0, 0⟩, .s 1, .s 1]], [.s 59 1, .s 59 1, .s 59 1, .s 59 1]⟩,
    ⟨-5, 1, 2, 12, [[.s 50, .s 50, .s 50, .s 50], [.s 51, .s 51, .s 51, .s 51], [.s 56, .s 56, .s 56, .s 56], [.s 59, .s 59, .s 59, .s 59], [.g 25 2, .f ⟨25, 2, 1, 0, 1, 0, 0, 0, 0⟩, .s 2, .s 2]], [.s 56 2, .s 56 2, .s 56 2, .s 56 2]⟩,
    ⟨-5, 1, 3, 12, [[.s 51, .s 51, .s 51, .s 51], [.s 57, .s 57, .s 57, .s 57], [.s 58, .s 58, .s 58, .s 58], [.g 25 2, .f ⟨25, 2, 1, 0, 1, 0, 0, 0, 0⟩, .s 2, .s 2], [.g 25 3, .f ⟨25, 3, 1, 0, 1, 0, 0, 0, 0⟩, .s 3, .s 3]], [.f ⟨25, 2, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨25, 2, 1, 0, 1, 0, 0, 0, 1⟩, .s 2 1, .s 2 1]⟩,
    ⟨-5, 1, 4, 16, [[.s 52, .s 52, .s 52, .s 52], [.s 55, .s 55, .s 55, .s 55], [.s 63, .s 63, .s 63, .s 63], [.f ⟨25, 8, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 8, 1, 0, 2, 0, 0, 0, 0⟩, .s 8, .s 8], [.g 25 4, .f ⟨25, 4, 1, 0, 1, 0, 0, 0, 0⟩, .s 4, .s 4]], [.s 63 1, .s 63 1, .s 63 1, .s 63 1]⟩,
    ⟨-5, 1, 5, 14, [[.s 53, .s 53, .s 53, .s 53], [.s 57, .s 57, .s 57, .s 57], [.s 62, .s 62, .s 62, .s 62], [.g 25 5, .f ⟨25, 5, 1, 0, 1, 0, 0, 0, 0⟩, .s 5, .s 5], [.g 25 6, .f ⟨25, 6, 1, 0, 1, 0, 0, 0, 0⟩, .s 6, .s 6]], [.s 57 2, .s 57 2, .s 57 2, .s 57 2]⟩,
    ⟨-5, 1, 6, 15, [[.s 53, .s 53, .s 53, .s 53], [.s 54, .s 54, .s 54, .s 54], [.s 55, .s 55, .s 55, .s 55], [.s 61, .s 61, .s 61, .s 61], [.s 63, .s 63, .s 63, .s 63], [.g 25 6, .f ⟨25, 6, 1, 0, 1, 0, 0, 0, 0⟩, .s 6, .s 6]], [.s 61 2, .s 61 2, .s 61 2, .s 61 2]⟩,
    ⟨-5, 1, 7, 15, [[.s 55, .s 55, .s 55, .s 55], [.s 60, .s 60, .s 60, .s 60], [.s 62, .s 62, .s 62, .s 62], [.g 25 4, .f ⟨25, 4, 1, 0, 1, 0, 0, 0, 0⟩, .s 4, .s 4], [.g 25 6, .f ⟨25, 6, 1, 0, 1, 0, 0, 0, 0⟩, .s 6, .s 6], [.g 25 7, .f ⟨25, 7, 1, 0, 1, 0, 0, 0, 0⟩, .s 7, .s 7]], [.f ⟨25, 6, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨25, 6, 1, 0, 1, 0, 0, 0, 2⟩, .s 6 2, .s 6 2]⟩]⟩,
  ⟨1, -2, -1, 0, 0, [(0, -8, 3), (-1, 2, 1), (1, -2, -2)], 0, -8, 3, 8, 0, 0, 0, 0,
   [⟨-4, -1, 0, 10, [[.g 28 56, .f ⟨28, 56, 0, 0, 0, 1, 0, 1, 0⟩], [.g 2 4, .f ⟨2, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2, .s 2], [.s 8, .s 8]], [.s 2 2, .s 2 2]⟩,
    ⟨-4, -1, 1, 7, [[.g 28 57, .f ⟨28, 57, 0, 0, 0, 1, 0, 1, 0⟩], [.s 3, .s 3], [.s 5, .s 5], [.s 9, .s 9]], [.s 5 1, .s 5 1]⟩,
    ⟨-4, -1, 2, 9, [[.g 28 58, .f ⟨28, 58, 0, 0, 0, 1, 0, 1, 0⟩], [.g 28 59, .f ⟨28, 59, 0, 0, 0, 1, 0, 1, 0⟩], [.s 0, .s 0], [.s 3, .s 3], [.s 10, .s 10]], [.s 3 2, .s 3 2]⟩,
    ⟨-4, -1, 3, 8, [[.g 28 59, .f ⟨28, 59, 0, 0, 0, 1, 0, 1, 0⟩], [.s 1, .s 1], [.s 2, .s 2], [.s 10, .s 10], [.s 11, .s 11]], [.s 1 1, .s 1 1]⟩,
    ⟨-4, -1, 4, 5, [[.g 28 60, .f ⟨28, 60, 0, 0, 0, 1, 0, 1, 0⟩], [.g 28 63, .f ⟨28, 63, 0, 0, 0, 1, 0, 1, 0⟩], [.s 7, .s 7], [.g 12 16, .f ⟨28, 48, 0, 0, 0, 1, 0, 0, 0⟩], [.s 12, .s 12]], [.f ⟨12, 16, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨28, 48, 0, 0, 0, 1, 0, 0, 1⟩]⟩,
    ⟨-4, -1, 5, 6, [[.g 28 61, .f ⟨28, 61, 0, 0, 0, 1, 0, 1, 0⟩], [.s 1, .s 1], [.s 6, .s 6], [.s 13, .s 13], [.s 14, .s 14]], [.s 13, .s 13]⟩,
    ⟨-4, -1, 6, 6, [[.g 28 61, .f ⟨28, 61, 0, 0, 0, 1, 0, 1, 0⟩], [.g 28 62, .f ⟨28, 62, 0, 0, 0, 1, 0, 1, 0⟩], [.g 28 63, .f ⟨28, 63, 0, 0, 0, 1, 0, 1, 0⟩], [.s 5, .s 5], [.s 7, .s 7], [.s 14, .s 14]], [.s 7 2, .s 7 2]⟩,
    ⟨-4, -1, 7, 5, [[.g 28 63, .f ⟨28, 63, 0, 0, 0, 1, 0, 1, 0⟩], [.s 4, .s 4], [.s 6, .s 6], [.s 12, .s 12], [.s 14, .s 14], [.s 15, .s 15]], [.s 12 1, .s 12 1]⟩,
    ⟨-3, -1, 0, 9, [[.s 0, .s 0], [.f ⟨14, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨14, 12, 1, 0, 2, 0, 0, 0, 0⟩], [.s 10, .s 10], [.g 1 0, .f ⟨2, 0, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 10 2, .s 10 2]⟩,
    ⟨-3, -1, 1, 6, [[.s 1, .s 1], [.s 11, .s 11], [.s 13, .s 13], [.g 1 1, .f ⟨2, 1, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 13 1, .s 13 1]⟩,
    ⟨-3, -1, 2, 8, [[.s 2, .s 2], [.s 3, .s 3], [.s 8, .s 8], [.s 11, .s 11], [.g 1 2, .f ⟨2, 2, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 11 2, .s 11 2]⟩,
    ⟨-3, -1, 3, 7, [[.s 3, .s 3], [.s 9, .s 9], [.s 10, .s 10], [.g 1 2, .f ⟨2, 2, 1, 0, 0, 0, 0, 0, 0⟩], [.g 1 3, .f ⟨2, 3, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 9 1, .s 9 1]⟩,
    ⟨-3, -1, 4, 4, [[.s 4, .s 4], [.s 7, .s 7], [.s 15, .s 15], [.g 12 8, .f ⟨28, 56, 0, 0, 0, 1, 0, 0, 0⟩], [.g 1 4, .f ⟨2, 4, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨12, 8, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨28, 56, 0, 0, 0, 1, 0, 0, 1⟩]⟩,
    ⟨-3, -1, 5, 5, [[.s 5, .s 5], [.s 9, .s 9], [.s 14, .s 14], [.g 1 5, .f ⟨2, 5, 1, 0, 0, 0, 0, 0, 0⟩], [.g 1 6, .f ⟨2, 6, 1, 0, 0, 0, 0, 0, 0⟩]], [.g 1 5, .f ⟨2, 5, 1, 0, 0, 0, 0, 0, 0⟩]⟩,
    ⟨-3, -1, 6, 5, [[.s 5, .s 5], [.s 6, .s 6], [.s 7, .s 7], [.s 13, .s 13], [.s 15, .s 15], [.g 1 6, .f ⟨2, 6, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 15 2, .s 15 2]⟩,
    ⟨-3, -1, 7, 4, [[.s 7, .s 7], [.s 12, .s 12], [.s 14, .s 14], [.g 1 4, .f ⟨2, 4, 1, 0, 0, 0, 0, 0, 0⟩], [.g 1 6, .f ⟨2, 6, 1, 0, 0, 0, 0, 0, 0⟩], [.g 1 7, .f ⟨2, 7, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨1, 4, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨2, 4, 1, 0, 0, 0, 0, 0, 1⟩]⟩]⟩,
  ⟨2, -8, 0, -2, -1, [(-1, 2, 3), (0, -8, 3)], -1, 2, 3, 8, 0, -8, 3, 8,
   [⟨-12, -1, 0, 18, [[.s 56, .s 56, .s 56, .s 56], [.s 20, .s 20, .s 20, .s 20], [.s 2, .s 2, .s 2, .s 2], [.s 8, .s 8, .s 8, .s 8]], [.s 2 2, .s 2 2, .s 2 2, .s 2 2]⟩,
    ⟨-12, -1, 1, 15, [[.s 57, .s 57, .s 57, .s 57], [.s 3, .s 3, .s 3, .s 3], [.s 5, .s 5, .s 5, .s 5], [.s 9, .s 9, .s 9, .s 9]], [.s 5 1, .s 5 1, .s 5 1, .s 5 1]⟩,
    ⟨-12, -1, 2, 17, [[.s 58, .s 58, .s 58, .s 58], [.s 59, .s 59, .s 59, .s 59], [.s 0, .s 0, .s 0, .s 0], [.s 3, .s 3, .s 3, .s 3], [.s 10, .s 10, .s 10, .s 10]], [.s 3 2, .s 3 2, .s 3 2, .s 3 2]⟩,
    ⟨-12, -1, 3, 16, [[.s 59, .s 59, .s 59, .s 59], [.s 1, .s 1, .s 1, .s 1], [.s 2, .s 2, .s 2, .s 2], [.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11]], [.s 1 1, .s 1 1, .s 1 1, .s 1 1]⟩,
    ⟨-12, -1, 4, 13, [[.s 60, .s 60, .s 60, .s 60], [.s 63, .s 63, .s 63, .s 63], [.s 7, .s 7, .s 7, .s 7], [.f ⟨12, 16, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 16, 1, 0, 2, 0, 0, 0, 0⟩, .s 48, .s 48], [.s 12, .s 12, .s 12, .s 12]], [.f ⟨12, 16, 0, 0, 1, 0, 0, 0, 1⟩, .f ⟨12, 16, 1, 0, 2, 0, 0, 0, 1⟩, .s 48 1, .s 48 1]⟩,
    ⟨-12, -1, 5, 14, [[.s 61, .s 61, .s 61, .s 61], [.s 1, .s 1, .s 1, .s 1], [.s 6, .s 6, .s 6, .s 6], [.s 13, .s 13, .s 13, .s 13], [.s 14, .s 14, .s 14, .s 14]], [.s 13, .s 13, .s 13, .s 13]⟩,
    ⟨-12, -1, 6, 14, [[.s 61, .s 61, .s 61, .s 61], [.s 62, .s 62, .s 62, .s 62], [.s 63, .s 63, .s 63, .s 63], [.s 5, .s 5, .s 5, .s 5], [.s 7, .s 7, .s 7, .s 7], [.s 14, .s 14, .s 14, .s 14]], [.s 7 2, .s 7 2, .s 7 2, .s 7 2]⟩,
    ⟨-12, -1, 7, 13, [[.s 63, .s 63, .s 63, .s 63], [.s 4, .s 4, .s 4, .s 4], [.s 6, .s 6, .s 6, .s 6], [.s 12, .s 12, .s 12, .s 12], [.s 14, .s 14, .s 14, .s 14], [.s 15, .s 15, .s 15, .s 15]], [.s 12 1, .s 12 1, .s 12 1, .s 12 1]⟩,
    ⟨-11, -1, 0, 17, [[.s 0, .s 0, .s 0, .s 0], [.s 28, .s 28, .s 28, .s 28], [.s 10, .s 10, .s 10, .s 10], [.s 16, .s 16, .s 16, .s 16]], [.s 10 2, .s 10 2, .s 10 2, .s 10 2]⟩,
    ⟨-11, -1, 1, 14, [[.s 1, .s 1, .s 1, .s 1], [.s 11, .s 11, .s 11, .s 11], [.s 13, .s 13, .s 13, .s 13], [.s 17, .s 17, .s 17, .s 17]], [.s 13 1, .s 13 1, .s 13 1, .s 13 1]⟩,
    ⟨-11, -1, 2, 16, [[.s 2, .s 2, .s 2, .s 2], [.s 3, .s 3, .s 3, .s 3], [.s 8, .s 8, .s 8, .s 8], [.s 11, .s 11, .s 11, .s 11], [.s 18, .s 18, .s 18, .s 18]], [.s 11 2, .s 11 2, .s 11 2, .s 11 2]⟩,
    ⟨-11, -1, 3, 15, [[.s 3, .s 3, .s 3, .s 3], [.s 9, .s 9, .s 9, .s 9], [.s 10, .s 10, .s 10, .s 10], [.s 18, .s 18, .s 18, .s 18], [.s 19, .s 19, .s 19, .s 19]], [.s 9 1, .s 9 1, .s 9 1, .s 9 1]⟩,
    ⟨-11, -1, 4, 12, [[.s 4, .s 4, .s 4, .s 4], [.s 7, .s 7, .s 7, .s 7], [.s 15, .s 15, .s 15, .s 15], [.f ⟨12, 8, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 8, 1, 0, 2, 0, 0, 0, 0⟩, .s 56, .s 56], [.s 20, .s 20, .s 20, .s 20]], [.f ⟨12, 8, 0, 0, 1, 0, 0, 0, 1⟩, .f ⟨12, 8, 1, 0, 2, 0, 0, 0, 1⟩, .s 56 1, .s 56 1]⟩,
    ⟨-11, -1, 5, 13, [[.s 5, .s 5, .s 5, .s 5], [.s 9, .s 9, .s 9, .s 9], [.s 14, .s 14, .s 14, .s 14], [.s 21, .s 21, .s 21, .s 21], [.s 22, .s 22, .s 22, .s 22]], [.s 21, .s 21, .s 21, .s 21]⟩,
    ⟨-11, -1, 6, 13, [[.s 5, .s 5, .s 5, .s 5], [.s 6, .s 6, .s 6, .s 6], [.s 7, .s 7, .s 7, .s 7], [.s 13, .s 13, .s 13, .s 13], [.s 15, .s 15, .s 15, .s 15], [.s 22, .s 22, .s 22, .s 22]], [.s 15 2, .s 15 2, .s 15 2, .s 15 2]⟩,
    ⟨-11, -1, 7, 12, [[.s 7, .s 7, .s 7, .s 7], [.s 12, .s 12, .s 12, .s 12], [.s 14, .s 14, .s 14, .s 14], [.s 20, .s 20, .s 20, .s 20], [.s 22, .s 22, .s 22, .s 22], [.s 23, .s 23, .s 23, .s 23]], [.s 20 1, .s 20 1, .s 20 1, .s 20 1]⟩,
    ⟨-10, -1, 0, 16, [[.s 8, .s 8, .s 8, .s 8], [.s 36, .s 36, .s 36, .s 36], [.s 18, .s 18, .s 18, .s 18], [.s 24, .s 24, .s 24, .s 24]], [.s 18 2, .s 18 2, .s 18 2, .s 18 2]⟩,
    ⟨-10, -1, 1, 13, [[.s 9, .s 9, .s 9, .s 9], [.s 19, .s 19, .s 19, .s 19], [.s 21, .s 21, .s 21, .s 21], [.s 25, .s 25, .s 25, .s 25]], [.s 21 1, .s 21 1, .s 21 1, .s 21 1]⟩,
    ⟨-10, -1, 2, 15, [[.s 10, .s 10, .s 10, .s 10], [.s 11, .s 11, .s 11, .s 11], [.s 16, .s 16, .s 16, .s 16], [.s 19, .s 19, .s 19, .s 19], [.s 26, .s 26, .s 26, .s 26]], [.s 19 2, .s 19 2, .s 19 2, .s 19 2]⟩,
    ⟨-10, -1, 3, 14, [[.s 11, .s 11, .s 11, .s 11], [.s 17, .s 17, .s 17, .s 17], [.s 18, .s 18, .s 18, .s 18], [.s 26, .s 26, .s 26, .s 26], [.s 27, .s 27, .s 27, .s 27]], [.s 17 1, .s 17 1, .s 17 1, .s 17 1]⟩,
    ⟨-10, -1, 4, 11, [[.s 12, .s 12, .s 12, .s 12], [.s 15, .s 15, .s 15, .s 15], [.s 23, .s 23, .s 23, .s 23], [.f ⟨12, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 0, 1, 0, 2, 0, 0, 0, 0⟩, .s 0, .s 0], [.s 28, .s 28, .s 28, .s 28]], [.f ⟨12, 0, 0, 0, 1, 0, 0, 0, 1⟩, .f ⟨12, 0, 1, 0, 2, 0, 0, 0, 1⟩, .s 0 1, .s 0 1]⟩,
    ⟨-10, -1, 5, 12, [[.s 13, .s 13, .s 13, .s 13], [.s 17, .s 17, .s 17, .s 17], [.s 22, .s 22, .s 22, .s 22], [.s 29, .s 29, .s 29, .s 29], [.s 30, .s 30, .s 30, .s 30]], [.s 29, .s 29, .s 29, .s 29]⟩,
    ⟨-10, -1, 6, 12, [[.s 13, .s 13, .s 13, .s 13], [.s 14, .s 14, .s 14, .s 14], [.s 15, .s 15, .s 15, .s 15], [.s 21, .s 21, .s 21, .s 21], [.s 23, .s 23, .s 23, .s 23], [.s 30, .s 30, .s 30, .s 30]], [.s 23 2, .s 23 2, .s 23 2, .s 23 2]⟩,
    ⟨-10, -1, 7, 11, [[.s 15, .s 15, .s 15, .s 15], [.s 20, .s 20, .s 20, .s 20], [.s 22, .s 22, .s 22, .s 22], [.s 28, .s 28, .s 28, .s 28], [.s 30, .s 30, .s 30, .s 30], [.s 31, .s 31, .s 31, .s 31]], [.s 28 1, .s 28 1, .s 28 1, .s 28 1]⟩,
    ⟨-9, -1, 0, 15, [[.s 16, .s 16, .s 16, .s 16], [.s 44, .s 44, .s 44, .s 44], [.s 26, .s 26, .s 26, .s 26], [.s 32, .s 32, .s 32, .s 32]], [.s 26 2, .s 26 2, .s 26 2, .s 26 2]⟩,
    ⟨-9, -1, 1, 12, [[.s 17, .s 17, .s 17, .s 17], [.s 27, .s 27, .s 27, .s 27], [.s 29, .s 29, .s 29, .s 29], [.s 33, .s 33, .s 33, .s 33]], [.s 29 1, .s 29 1, .s 29 1, .s 29 1]⟩,
    ⟨-9, -1, 2, 14, [[.s 18, .s 18, .s 18, .s 18], [.s 19, .s 19, .s 19, .s 19], [.s 24, .s 24, .s 24, .s 24], [.s 27, .s 27, .s 27, .s 27], [.s 34, .s 34, .s 34, .s 34]], [.s 27 2, .s 27 2, .s 27 2, .s 27 2]⟩,
    ⟨-9, -1, 3, 13, [[.s 19, .s 19, .s 19, .s 19], [.s 25, .s 25, .s 25, .s 25], [.s 26, .s 26, .s 26, .s 26], [.s 34, .s 34, .s 34, .s 34], [.s 35, .s 35, .s 35, .s 35]], [.s 25 1, .s 25 1, .s 25 1, .s 25 1]⟩,
    ⟨-9, -1, 4, 10, [[.s 20, .s 20, .s 20, .s 20], [.s 23, .s 23, .s 23, .s 23], [.s 31, .s 31, .s 31, .s 31], [.g 12 56, .f ⟨12, 56, 1, 0, 1, 0, 0, 0, 0⟩, .s 8, .s 8], [.s 36, .s 36, .s 36, .s 36]], [.f ⟨12, 56, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨12, 56, 1, 0, 1, 0, 0, 0, 1⟩, .s 8 1, .s 8 1]⟩,
    ⟨-9, -1, 5, 11, [[.s 21, .s 21, .s 21, .s 21], [.s 25, .s 25, .s 25, .s 25], [.s 30, .s 30, .s 30, .s 30], [.s 37, .s 37, .s 37, .s 37], [.s 38, .s 38, .s 38, .s 38]], [.s 37, .s 37, .s 37, .s 37]⟩,
    ⟨-9, -1, 6, 11, [[.s 21, .s 21, .s 21, .s 21], [.s 22, .s 22, .s 22, .s 22], [.s 23, .s 23, .s 23, .s 23], [.s 29, .s 29, .s 29, .s 29], [.s 31, .s 31, .s 31, .s 31], [.s 38, .s 38, .s 38, .s 38]], [.s 31 2, .s 31 2, .s 31 2, .s 31 2]⟩,
    ⟨-9, -1, 7, 10, [[.s 23, .s 23, .s 23, .s 23], [.s 28, .s 28, .s 28, .s 28], [.s 30, .s 30, .s 30, .s 30], [.s 36, .s 36, .s 36, .s 36], [.s 38, .s 38, .s 38, .s 38], [.s 39, .s 39, .s 39, .s 39]], [.s 36 1, .s 36 1, .s 36 1, .s 36 1]⟩,
    ⟨-8, -1, 0, 14, [[.s 24, .s 24, .s 24, .s 24], [.s 52, .s 52, .s 52, .s 52], [.s 34, .s 34, .s 34, .s 34], [.s 40, .s 40, .s 40, .s 40]], [.s 34 2, .s 34 2, .s 34 2, .s 34 2]⟩,
    ⟨-8, -1, 1, 11, [[.s 25, .s 25, .s 25, .s 25], [.s 35, .s 35, .s 35, .s 35], [.s 37, .s 37, .s 37, .s 37], [.s 41, .s 41, .s 41, .s 41]], [.s 37 1, .s 37 1, .s 37 1, .s 37 1]⟩,
    ⟨-8, -1, 2, 13, [[.s 26, .s 26, .s 26, .s 26], [.s 27, .s 27, .s 27, .s 27], [.s 32, .s 32, .s 32, .s 32], [.s 35, .s 35, .s 35, .s 35], [.s 42, .s 42, .s 42, .s 42]], [.s 35 2, .s 35 2, .s 35 2, .s 35 2]⟩,
    ⟨-8, -1, 3, 12, [[.s 27, .s 27, .s 27, .s 27], [.s 33, .s 33, .s 33, .s 33], [.s 34, .s 34, .s 34, .s 34], [.s 42, .s 42, .s 42, .s 42], [.s 43, .s 43, .s 43, .s 43]], [.s 33 1, .s 33 1, .s 33 1, .s 33 1]⟩,
    ⟨-8, -1, 4, 9, [[.s 28, .s 28, .s 28, .s 28], [.s 31, .s 31, .s 31, .s 31], [.s 39, .s 39, .s 39, .s 39], [.g 12 48, .f ⟨12, 48, 1, 0, 1, 0, 0, 0, 0⟩, .s 16, .s 16], [.s 44, .s 44, .s 44, .s 44]], [.f ⟨12, 48, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨12, 48, 1, 0, 1, 0, 0, 0, 1⟩, .s 16 1, .s 16 1]⟩,
    ⟨-8, -1, 5, 10, [[.s 29, .s 29, .s 29, .s 29], [.s 33, .s 33, .s 33, .s 33], [.s 38, .s 38, .s 38, .s 38], [.s 45, .s 45, .s 45, .s 45], [.s 46, .s 46, .s 46, .s 46]], [.s 45, .s 45, .s 45, .s 45]⟩,
    ⟨-8, -1, 6, 10, [[.s 29, .s 29, .s 29, .s 29], [.s 30, .s 30, .s 30, .s 30], [.s 31, .s 31, .s 31, .s 31], [.s 37, .s 37, .s 37, .s 37], [.s 39, .s 39, .s 39, .s 39], [.s 46, .s 46, .s 46, .s 46]], [.s 39 2, .s 39 2, .s 39 2, .s 39 2]⟩,
    ⟨-8, -1, 7, 9, [[.s 31, .s 31, .s 31, .s 31], [.s 36, .s 36, .s 36, .s 36], [.s 38, .s 38, .s 38, .s 38], [.s 44, .s 44, .s 44, .s 44], [.s 46, .s 46, .s 46, .s 46], [.s 47, .s 47, .s 47, .s 47]], [.s 44 1, .s 44 1, .s 44 1, .s 44 1]⟩,
    ⟨-7, -1, 0, 13, [[.s 32, .s 32, .s 32, .s 32], [.s 60, .s 60, .s 60, .s 60], [.s 42, .s 42, .s 42, .s 42], [.s 48, .s 48, .s 48, .s 48]], [.s 42 2, .s 42 2, .s 42 2, .s 42 2]⟩,
    ⟨-7, -1, 1, 10, [[.s 33, .s 33, .s 33, .s 33], [.s 43, .s 43, .s 43, .s 43], [.s 45, .s 45, .s 45, .s 45], [.s 49, .s 49, .s 49, .s 49]], [.s 45 1, .s 45 1, .s 45 1, .s 45 1]⟩,
    ⟨-7, -1, 2, 12, [[.s 34, .s 34, .s 34, .s 34], [.s 35, .s 35, .s 35, .s 35], [.s 40, .s 40, .s 40, .s 40], [.s 43, .s 43, .s 43, .s 43], [.s 50, .s 50, .s 50, .s 50]], [.s 43 2, .s 43 2, .s 43 2, .s 43 2]⟩,
    ⟨-7, -1, 3, 11, [[.s 35, .s 35, .s 35, .s 35], [.s 41, .s 41, .s 41, .s 41], [.s 42, .s 42, .s 42, .s 42], [.s 50, .s 50, .s 50, .s 50], [.s 51, .s 51, .s 51, .s 51]], [.s 41 1, .s 41 1, .s 41 1, .s 41 1]⟩,
    ⟨-7, -1, 4, 8, [[.s 36, .s 36, .s 36, .s 36], [.s 39, .s 39, .s 39, .s 39], [.s 47, .s 47, .s 47, .s 47], [.g 12 40, .f ⟨12, 40, 1, 0, 1, 0, 0, 0, 0⟩, .s 24, .s 24], [.s 52, .s 52, .s 52, .s 52]], [.f ⟨12, 40, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨12, 40, 1, 0, 1, 0, 0, 0, 1⟩, .s 24 1, .s 24 1]⟩,
    ⟨-7, -1, 5, 9, [[.s 37, .s 37, .s 37, .s 37], [.s 41, .s 41, .s 41, .s 41], [.s 46, .s 46, .s 46, .s 46], [.s 53, .s 53, .s 53, .s 53], [.s 54, .s 54, .s 54, .s 54]], [.s 53, .s 53, .s 53, .s 53]⟩,
    ⟨-7, -1, 6, 9, [[.s 37, .s 37, .s 37, .s 37], [.s 38, .s 38, .s 38, .s 38], [.s 39, .s 39, .s 39, .s 39], [.s 45, .s 45, .s 45, .s 45], [.s 47, .s 47, .s 47, .s 47], [.s 54, .s 54, .s 54, .s 54]], [.s 47 2, .s 47 2, .s 47 2, .s 47 2]⟩,
    ⟨-7, -1, 7, 8, [[.s 39, .s 39, .s 39, .s 39], [.s 44, .s 44, .s 44, .s 44], [.s 46, .s 46, .s 46, .s 46], [.s 52, .s 52, .s 52, .s 52], [.s 54, .s 54, .s 54, .s 54], [.s 55, .s 55, .s 55, .s 55]], [.s 52 1, .s 52 1, .s 52 1, .s 52 1]⟩,
    ⟨-6, -1, 0, 12, [[.s 40, .s 40, .s 40, .s 40], [.f ⟨27, 4, 0, 0, 1, 0, 0, 0, 0⟩, .s 4, .f ⟨27, 4, 0, 1, 2, 0, 0, 0, 0⟩, .s 4], [.s 50, .s 50, .s 50, .s 50], [.s 56, .s 56, .s 56, .s 56]], [.s 50 2, .s 50 2, .s 50 2, .s 50 2]⟩,
    ⟨-6, -1, 1, 9, [[.s 41, .s 41, .s 41, .s 41], [.s 51, .s 51, .s 51, .s 51], [.s 53, .s 53, .s 53, .s 53], [.s 57, .s 57, .s 57, .s 57]], [.s 53 1, .s 53 1, .s 53 1, .s 53 1]⟩,
    ⟨-6, -1, 2, 11, [[.s 42, .s 42, .s 42, .s 42], [.s 43, .s 43, .s 43, .s 43], [.s 48, .s 48, .s 48, .s 48], [.s 51, .s 51, .s 51, .s 51], [.s 58, .s 58, .s 58, .s 58]], [.s 51 2, .s 51 2, .s 51 2, .s 51 2]⟩,
    ⟨-6, -1, 3, 10, [[.s 43, .s 43, .s 43, .s 43], [.s 49, .s 49, .s 49, .s 49], [.s 50, .s 50, .s 50, .s 50], [.s 58, .s 58, .s 58, .s 58], [.s 59, .s 59, .s 59, .s 59]], [.s 49 1, .s 49 1, .s 49 1, .s 49 1]⟩,
    ⟨-6, -1, 4, 7, [[.s 44, .s 44, .s 44, .s 44], [.s 47, .s 47, .s 47, .s 47], [.s 55, .s 55, .s 55, .s 55], [.g 12 32, .f ⟨12, 32, 1, 0, 1, 0, 0, 0, 0⟩, .s 32, .s 32], [.s 60, .s 60, .s 60, .s 60]], [.f ⟨12, 32, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨12, 32, 1, 0, 1, 0, 0, 0, 1⟩, .s 32 1, .s 32 1]⟩,
    ⟨-6, -1, 5, 8, [[.s 45, .s 45, .s 45, .s 45], [.s 49, .s 49, .s 49, .s 49], [.s 54, .s 54, .s 54, .s 54], [.s 61, .s 61, .s 61, .s 61], [.s 62, .s 62, .s 62, .s 62]], [.s 61, .s 61, .s 61, .s 61]⟩,
    ⟨-6, -1, 6, 8, [[.s 45, .s 45, .s 45, .s 45], [.s 46, .s 46, .s 46, .s 46], [.s 47, .s 47, .s 47, .s 47], [.s 53, .s 53, .s 53, .s 53], [.s 55, .s 55, .s 55, .s 55], [.s 62, .s 62, .s 62, .s 62]], [.s 55 2, .s 55 2, .s 55 2, .s 55 2]⟩,
    ⟨-6, -1, 7, 7, [[.s 47, .s 47, .s 47, .s 47], [.s 52, .s 52, .s 52, .s 52], [.s 54, .s 54, .s 54, .s 54], [.s 60, .s 60, .s 60, .s 60], [.s 62, .s 62, .s 62, .s 62], [.s 63, .s 63, .s 63, .s 63]], [.s 60 1, .s 60 1, .s 60 1, .s 60 1]⟩,
    ⟨-5, -1, 0, 11, [[.s 48, .s 48, .s 48, .s 48], [.f ⟨27, 12, 0, 0, 1, 0, 0, 0, 0⟩, .s 12, .f ⟨27, 12, 0, 1, 2, 0, 0, 0, 0⟩, .s 12], [.s 58, .s 58, .s 58, .s 58], [.g 27 0, .s 0, .f ⟨27, 0, 0, 1, 1, 0, 0, 0, 0⟩, .s 0]], [.s 58 2, .s 58 2, .s 58 2, .s 58 2]⟩,
    ⟨-5, -1, 1, 8, [[.s 49, .s 49, .s 49, .s 49], [.s 59, .s 59, .s 59, .s 59], [.s 61, .s 61, .s 61, .s 61], [.g 27 1, .s 1, .f ⟨27, 1, 0, 1, 1, 0, 0, 0, 0⟩, .s 1]], [.s 61 1, .s 61 1, .s 61 1, .s 61 1]⟩,
    ⟨-5, -1, 2, 10, [[.s 50, .s 50, .s 50, .s 50], [.s 51, .s 51, .s 51, .s 51], [.s 56, .s 56, .s 56, .s 56], [.s 59, .s 59, .s 59, .s 59], [.g 27 2, .s 2, .f ⟨27, 2, 0, 1, 1, 0, 0, 0, 0⟩, .s 2]], [.s 59 2, .s 59 2, .s 59 2, .s 59 2]⟩,
    ⟨-5, -1, 3, 9, [[.s 51, .s 51, .s 51, .s 51], [.s 57, .s 57, .s 57, .s 57], [.s 58, .s 58, .s 58, .s 58], [.g 27 2, .s 2, .f ⟨27, 2, 0, 1, 1, 0, 0, 0, 0⟩, .s 2], [.g 27 3, .s 3, .f ⟨27, 3, 0, 1, 1, 0, 0, 0, 0⟩, .s 3]], [.s 57 1, .s 57 1, .s 57 1, .s 57 1]⟩,
    ⟨-5, -1, 4, 6, [[.s 52, .s 52, .s 52, .s 52], [.s 55, .s 55, .s 55, .s 55], [.s 63, .s 63, .s 63, .s 63], [.g 12 24, .f ⟨12, 24, 1, 0, 1, 0, 0, 0, 0⟩, .s 40, .s 40], [.g 27 4, .s 4, .f ⟨27, 4, 0, 1, 1, 0, 0, 0, 0⟩, .s 4]], [.f ⟨12, 24, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨12, 24, 1, 0, 1, 0, 0, 0, 1⟩, .s 40 1, .s 40 1]⟩,
    ⟨-5, -1, 5, 7, [[.s 53, .s 53, .s 53, .s 53], [.s 57, .s 57, .s 57, .s 57], [.s 62, .s 62, .s 62, .s 62], [.g 27 5, .s 5, .f ⟨27, 5, 0, 1, 1, 0, 0, 0, 0⟩, .s 5], [.g 27 6, .s 6, .f ⟨27, 6, 0, 1, 1, 0, 0, 0, 0⟩, .s 6]], [.g 27 5, .s 5, .f ⟨27, 5, 0, 1, 1, 0, 0, 0, 0⟩, .s 5]⟩,
    ⟨-5, -1, 6, 7, [[.s 53, .s 53, .s 53, .s 53], [.s 54, .s 54, .s 54, .s 54], [.s 55, .s 55, .s 55, .s 55], [.s 61, .s 61, .s 61, .s 61], [.s 63, .s 63, .s 63, .s 63], [.g 27 6, .s 6, .f ⟨27, 6, 0, 1, 1, 0, 0, 0, 0⟩, .s 6]], [.s 63 2, .s 63 2, .s 63 2, .s 63 2]⟩,
    ⟨-5, -1, 7, 6, [[.s 55, .s 55, .s 55, .s 55], [.s 60, .s 60, .s 60, .s 60], [.s 62, .s 62, .s 62, .s 62], [.g 27 4, .s 4, .f ⟨27, 4, 0, 1, 1, 0, 0, 0, 0⟩, .s 4], [.g 27 6, .s 6, .f ⟨27, 6, 0, 1, 1, 0, 0, 0, 0⟩, .s 6], [.g 27 7, .s 7, .f ⟨27, 7, 0, 1, 1, 0, 0, 0, 0⟩, .s 7]], [.f ⟨27, 4, 0, 0, 0, 0, 0, 0, 1⟩, .s 4 1, .f ⟨27, 4, 0, 1, 1, 0, 0, 0, 1⟩, .s 4 1]⟩]⟩]

set_option maxRecDepth 100000 in
def F := false
def T := true
def certsData : List (List (List (Bool × ℕ × ℕ))) := [
  [[], [(F, 0, 2), (F, 2, 1), (T, 2, 1)], [(F, 0, 2), (F, 2, 1), (T, 2, 1)], [(F, 1, 2), (F, 2, 1), (T, 2, 1)], [(F, 1, 2), (F, 2, 1), (T, 2, 1)], [(F, 1, 1), (T, 2, 1)], [(F, 1, 1), (T, 2, 1)], [(F, 1, 2), (F, 3, 1), (T, 2, 1)], [(F, 1, 2), (F, 3, 1), (T, 2, 1)], [(F, 0, 2), (F, 3, 1), (T, 2, 1)], [(F, 0, 2), (F, 3, 1), (T, 2, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 2), (T, 0, 1)], [(F, 0, 1), (F, 2, 2), (T, 0, 1)], [(F, 0, 1), (F, 2, 2), (T, 1, 1)], [(F, 0, 1), (F, 2, 2), (T, 0, 1)], [(F, 2, 8), (T, 0, 1)], [(F, 2, 8), (T, 0, 1)], [(F, 3, 8), (T, 0, 1)], [(F, 3, 8), (T, 1, 1)], [(F, 0, 1), (F, 3, 2), (T, 1, 1)], [(F, 0, 1), (F, 3, 2), (T, 1, 1)], [(F, 0, 1), (F, 3, 2), (T, 0, 1)], [(F, 0, 1), (F, 3, 2), (T, 1, 1)], [(F, 3, 8), (T, 0, 1)], [(F, 3, 8), (T, 0, 1)], [(F, 2, 8), (T, 0, 1)], [(F, 2, 8), (T, 1, 1)]],
  [[(F, 0, 2), (F, 2, 1), (T, 2, 5)], [], [(F, 3, 1), (T, 2, 1)], [(F, 0, 3), (F, 2, 4), (T, 0, 5)], [(F, 0, 3), (F, 2, 4), (T, 0, 5)], [(F, 0, 2), (F, 2, 1), (T, 0, 5)], [(F, 0, 2), (F, 2, 1), (T, 0, 5)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 3), (F, 2, 4), (T, 1, 5)], [(F, 0, 3), (F, 2, 4), (T, 1, 5)], [(F, 0, 2), (F, 2, 1), (T, 1, 5)], [(F, 0, 2), (F, 2, 1), (T, 1, 5)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 3), (F, 2, 4), (T, 1, 5)], [(F, 0, 3), (F, 2, 4), (T, 1, 5)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 16), (F, 2, 8), (T, 0, 5)], [(F, 0, 16), (F, 2, 8), (T, 0, 5)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)]],
  [[(F, 0, 2), (F, 2, 1), (T, 2, 5)], [(F, 2, 1), (T, 3, 1)], [], [(F, 0, 3), (F, 2, 4), (T, 0, 5)], [(F, 0, 3), (F, 2, 4), (T, 0, 5)], [(F, 0, 2), (F, 2, 1), (T, 0, 5)], [(F, 0, 2), (F, 2, 1), (T, 0, 5)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 3), (F, 2, 4), (T, 1, 5)], [(F, 0, 3), (F, 2, 4), (T, 1, 5)], [(F, 0, 2), (F, 2, 1), (T, 1, 5)], [(F, 0, 2), (F, 2, 1), (T, 1, 5)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 3), (F, 2, 4), (T, 1, 5)], [(F, 0, 3), (F, 2, 4), (T, 1, 5)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 16), (F, 2, 8), (T, 0, 5)], [(F, 0, 16), (F, 2, 8), (T, 0, 5)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)]],
  [[(F, 0, 1), (F, 2, 2), (T, 1, 5)], [(F, 0, 4), (F, 2, 3), (T, 2, 5)], [(F, 0, 4), (F, 2, 3), (T, 2, 5)], [], [(F, 3, 1), (T, 2, 1)], [(F, 1, 2), (F, 2, 1), (T, 0, 5)], [(F, 1, 2), (F, 2, 1), (T, 0, 5)], [(F, 1, 3), (F, 2, 4), (T, 0, 5)], [(F, 1, 3), (F, 2, 4), (T, 0, 5)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 2), (T, 2, 5)], [(F, 0, 1), (F, 2, 2), (T, 2, 5)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 16), (F, 2, 8), (T, 0, 5)], [(F, 1, 16), (F, 2, 8), (T, 1, 5)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (T, 0, 1), (T, 1, 2)], [(F, 0, 2), (T, 0, 2), (T, 1, 1)]],
  [[(F, 0, 1), (F, 2, 2), (T, 1, 5)], [(F, 0, 4), (F, 2, 3), (T, 2, 5)], [(F, 0, 4), (F, 2, 3), (T, 2, 5)], [(F, 2, 1), (T, 3, 1)], [], [(F, 0, 1), (F, 2, 2), (T, 3, 5)], [(F, 1, 2), (F, 2, 1), (T, 0, 5)], [(F, 0, 4), (F, 2, 3), (T, 3, 5)], [(F, 1, 3), (F, 2, 4), (T, 0, 5)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 2), (T, 2, 5)], [(F, 0, 1), (F, 2, 2), (T, 2, 5)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 16), (F, 2, 8), (T, 0, 5)], [(F, 1, 16), (F, 2, 8), (T, 1, 5)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (T, 0, 1), (T, 1, 2)], [(F, 0, 2), (T, 0, 2), (T, 1, 1)]],
  [[(F, 2, 1), (T, 1, 1)], [(F, 0, 1), (F, 2, 2), (T, 2, 1)], [(F, 0, 1), (F, 2, 2), (T, 2, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [], [(F, 3, 1), (T, 2, 1)], [(F, 1, 2), (F, 2, 1), (T, 0, 1)], [(F, 1, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 8), (T, 0, 1)], [(F, 0, 8), (T, 0, 1)], [(F, 1, 8), (T, 0, 1)], [(F, 1, 8), (T, 1, 1)], [(F, 1, 2), (F, 2, 1), (T, 1, 1)], [(F, 1, 2), (F, 2, 1), (T, 1, 1)], [(F, 1, 2), (F, 2, 1), (T, 0, 1)], [(F, 1, 2), (F, 2, 1), (T, 1, 1)], [(F, 1, 8), (T, 0, 1)], [(F, 1, 8), (T, 0, 1)], [(F, 0, 8), (T, 0, 1)], [(F, 0, 8), (T, 1, 1)]],
  [[(F, 2, 1), (T, 1, 1)], [(F, 0, 1), (F, 2, 2), (T, 2, 1)], [(F, 0, 1), (F, 2, 2), (T, 2, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [(F, 2, 1), (T, 3, 1)], [], [(F, 1, 2), (F, 2, 1), (T, 0, 1)], [(F, 1, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 8), (T, 0, 1)], [(F, 0, 8), (T, 0, 1)], [(F, 1, 8), (T, 0, 1)], [(F, 1, 8), (T, 1, 1)], [(F, 1, 2), (F, 2, 1), (T, 1, 1)], [(F, 1, 2), (F, 2, 1), (T, 1, 1)], [(F, 1, 2), (F, 2, 1), (T, 0, 1)], [(F, 1, 2), (F, 2, 1), (T, 1, 1)], [(F, 1, 8), (T, 0, 1)], [(F, 1, 8), (T, 0, 1)], [(F, 0, 8), (T, 0, 1)], [(F, 0, 8), (T, 1, 1)]],
  [[(F, 0, 2), (F, 2, 1), (T, 3, 5)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 3), (F, 2, 4), (T, 1, 5)], [(F, 0, 3), (F, 2, 4), (T, 1, 5)], [(F, 0, 2), (F, 2, 1), (T, 1, 5)], [(F, 0, 2), (F, 2, 1), (T, 1, 5)], [], [(F, 3, 1), (T, 2, 1)], [(F, 0, 3), (F, 2, 4), (T, 0, 5)], [(F, 0, 3), (F, 2, 4), (T, 0, 5)], [(F, 0, 2), (F, 2, 1), (T, 0, 5)], [(F, 0, 2), (F, 2, 1), (T, 0, 5)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 16), (F, 2, 8), (T, 0, 5)], [(F, 0, 16), (F, 2, 8), (T, 0, 5)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 3), (F, 2, 4), (T, 1, 5)], [(F, 0, 3), (F, 2, 4), (T, 1, 5)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)]],
  [[(F, 0, 2), (F, 2, 1), (T, 3, 5)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 3), (F, 2, 4), (T, 1, 5)], [(F, 0, 3), (F, 2, 4), (T, 1, 5)], [(F, 0, 2), (F, 2, 1), (T, 1, 5)], [(F, 0, 2), (F, 2, 1), (T, 1, 5)], [(F, 2, 1), (T, 3, 1)], [], [(F, 0, 3), (F, 2, 4), (T, 0, 5)], [(F, 0, 3), (F, 2, 4), (T, 0, 5)], [(F, 0, 2), (F, 2, 1), (T, 0, 5)], [(F, 0, 2), (F, 2, 1), (T, 0, 5)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 16), (F, 2, 8), (T, 0, 5)], [(F, 0, 16), (F, 2, 8), (T, 0, 5)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 3), (F, 2, 4), (T, 1, 5)], [(F, 0, 3), (F, 2, 4), (T, 1, 5)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)]],
  [[(F, 0, 1), (F, 2, 2), (T, 0, 5)], [(F, 1, 3), (F, 2, 4), (T, 0, 5)], [(F, 1, 3), (F, 2, 4), (T, 0, 5)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 2), (T, 2, 5)], [(F, 0, 1), (F, 2, 2), (T, 2, 5)], [(F, 0, 4), (F, 2, 3), (T, 2, 5)], [(F, 0, 4), (F, 2, 3), (T, 2, 5)], [], [(F, 3, 1), (T, 2, 1)], [(F, 1, 2), (F, 2, 1), (T, 0, 5)], [(F, 1, 2), (F, 2, 1), (T, 0, 5)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (T, 0, 1), (T, 1, 2)], [(F, 0, 2), (T, 0, 2), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 16), (F, 2, 8), (T, 0, 5)], [(F, 1, 16), (F, 2, 8), (T, 1, 5)]],
  [[(F, 0, 1), (F, 2, 2), (T, 0, 5)], [(F, 0, 4), (F, 2, 3), (T, 3, 5)], [(F, 1, 3), (F, 2, 4), (T, 0, 5)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 2), (T, 2, 5)], [(F, 0, 1), (F, 2, 2), (T, 2, 5)], [(F, 0, 4), (F, 2, 3), (T, 2, 5)], [(F, 0, 4), (F, 2, 3), (T, 2, 5)], [(F, 2, 1), (T, 3, 1)], [], [(F, 0, 1), (F, 2, 2), (T, 3, 5)], [(F, 1, 2), (F, 2, 1), (T, 0, 5)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (T, 0, 1), (T, 1, 2)], [(F, 0, 2), (T, 0, 2), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 16), (F, 2, 8), (T, 0, 5)], [(F, 1, 16), (F, 2, 8), (T, 1, 5)]],
  [[(F, 2, 1), (T, 0, 1)], [(F, 1, 2), (F, 2, 1), (T, 0, 1)], [(F, 1, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 2), (T, 2, 1)], [(F, 0, 1), (F, 2, 2), (T, 2, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [], [(F, 3, 1), (T, 2, 1)], [(F, 1, 2), (F, 2, 1), (T, 1, 1)], [(F, 1, 2), (F, 2, 1), (T, 1, 1)], [(F, 1, 2), (F, 2, 1), (T, 0, 1)], [(F, 1, 2), (F, 2, 1), (T, 1, 1)], [(F, 1, 8), (T, 0, 1)], [(F, 1, 8), (T, 0, 1)], [(F, 0, 8), (T, 0, 1)], [(F, 0, 8), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 8), (T, 0, 1)], [(F, 0, 8), (T, 0, 1)], [(F, 1, 8), (T, 0, 1)], [(F, 1, 8), (T, 1, 1)]],
  [[(F, 2, 1), (T, 0, 1)], [(F, 1, 2), (F, 2, 1), (T, 0, 1)], [(F, 1, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 2, 1), (T, 2, 1)], [(F, 0, 1), (F, 2, 2), (T, 2, 1)], [(F, 0, 1), (F, 2, 2), (T, 2, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [(F, 2, 1), (T, 3, 1)], [], [(F, 1, 2), (F, 2, 1), (T, 1, 1)], [(F, 1, 2), (F, 2, 1), (T, 1, 1)], [(F, 1, 2), (F, 2, 1), (T, 0, 1)], [(F, 1, 2), (F, 2, 1), (T, 1, 1)], [(F, 1, 8), (T, 0, 1)], [(F, 1, 8), (T, 0, 1)], [(F, 0, 8), (T, 0, 1)], [(F, 0, 8), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 2), (F, 2, 1), (T, 1, 1)], [(F, 0, 2), (F, 2, 1), (T, 0, 1)], [(F, 0, 8), (T, 0, 1)], [(F, 0, 8), (T, 0, 1)], [(F, 1, 8), (T, 0, 1)], [(F, 1, 8), (T, 1, 1)]],
  [[(F, 0, 1), (F, 1, 1), (T, 2, 4)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 1), (T, 0, 4)], [(F, 0, 1), (F, 1, 1), (T, 0, 4)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 1), (T, 1, 4)], [(F, 0, 1), (F, 1, 1), (T, 1, 4)], [], [(F, 2, 1), (T, 0, 1)], [(F, 3, 1), (T, 0, 1)], [(F, 2, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (F, 1, 2), (T, 0, 1)], [(F, 3, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 2), (F, 1, 2), (T, 0, 1)], [(F, 2, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)]],
  [[(F, 0, 1), (F, 1, 1), (T, 2, 4)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 1), (T, 0, 4)], [(F, 0, 1), (F, 1, 1), (T, 0, 4)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 1), (T, 1, 4)], [(F, 0, 1), (F, 1, 1), (T, 1, 4)], [(F, 0, 1), (T, 2, 1)], [], [(F, 0, 1), (T, 2, 1)], [(F, 2, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (F, 1, 2), (T, 0, 1)], [(F, 2, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 0, 2), (F, 1, 2), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)]],
  [[(F, 0, 1), (F, 1, 1), (T, 2, 4)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 1), (T, 0, 4)], [(F, 0, 1), (F, 1, 1), (T, 0, 4)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 1), (T, 1, 4)], [(F, 0, 1), (F, 1, 1), (T, 1, 4)], [(F, 0, 1), (T, 3, 1)], [(F, 0, 1), (T, 2, 1)], [], [(F, 2, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 0, 2), (F, 1, 2), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (F, 1, 2), (T, 0, 1)], [(F, 2, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)]],
  [[(F, 0, 1), (F, 1, 1), (T, 2, 4)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 1), (T, 0, 4)], [(F, 0, 1), (F, 1, 1), (T, 0, 4)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 1), (T, 1, 4)], [(F, 0, 1), (F, 1, 1), (T, 1, 4)], [(F, 0, 1), (T, 2, 1)], [(F, 1, 1), (T, 2, 1)], [(F, 0, 1), (T, 2, 1)], [], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 1, 1), (T, 2, 1)], [(F, 0, 2), (F, 1, 2), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 0, 2), (F, 1, 2), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)]],
  [[(F, 0, 1), (T, 2, 8)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 8)], [(F, 0, 1), (T, 0, 8)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 8)], [(F, 0, 1), (T, 1, 8)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [], [(F, 2, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 2, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 2, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)]],
  [[(F, 0, 1), (T, 2, 8)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 8)], [(F, 0, 1), (T, 0, 8)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 8)], [(F, 0, 1), (T, 1, 8)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 2, 1)], [], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 1, 1), (T, 2, 1)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 1, 1), (T, 2, 1)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)]],
  [[(F, 0, 1), (T, 3, 8)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 0, 1), (T, 1, 8)], [(F, 0, 1), (T, 1, 8)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 0, 1), (T, 0, 8)], [(F, 0, 1), (T, 0, 8)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 2, 1), (T, 0, 1)], [(F, 2, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [], [(F, 2, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)]],
  [[(F, 1, 1), (T, 3, 8)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (F, 1, 1), (T, 1, 2)], [(F, 0, 2), (F, 1, 1), (T, 1, 2)], [(F, 1, 1), (T, 1, 8)], [(F, 1, 1), (T, 1, 8)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 2), (F, 1, 1), (T, 0, 2)], [(F, 0, 2), (F, 1, 1), (T, 0, 2)], [(F, 1, 1), (T, 0, 8)], [(F, 1, 1), (T, 0, 8)], [(F, 0, 1), (T, 3, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 0, 2), (F, 1, 1), (T, 1, 2)], [(F, 0, 2), (F, 1, 1), (T, 0, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 2, 1)], [], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (F, 1, 1), (T, 1, 2)], [(F, 0, 2), (F, 1, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)]],
  [[(F, 0, 1), (F, 1, 1), (T, 3, 4)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 1), (T, 1, 4)], [(F, 0, 1), (F, 1, 1), (T, 1, 4)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 1), (T, 0, 4)], [(F, 0, 1), (F, 1, 1), (T, 0, 4)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 2), (F, 1, 2), (T, 0, 1)], [(F, 2, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [], [(F, 2, 1), (T, 0, 1)], [(F, 3, 1), (T, 0, 1)], [(F, 2, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (F, 1, 2), (T, 0, 1)], [(F, 3, 1), (T, 0, 1)]],
  [[(F, 0, 1), (F, 1, 1), (T, 3, 4)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 1), (T, 1, 4)], [(F, 0, 1), (F, 1, 1), (T, 1, 4)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 1), (T, 0, 4)], [(F, 0, 1), (F, 1, 1), (T, 0, 4)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 0, 2), (F, 1, 2), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 2, 1)], [], [(F, 0, 1), (T, 2, 1)], [(F, 2, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (F, 1, 2), (T, 0, 1)], [(F, 2, 1), (T, 0, 1)]],
  [[(F, 0, 1), (F, 1, 1), (T, 3, 4)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 1), (T, 1, 4)], [(F, 0, 1), (F, 1, 1), (T, 1, 4)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 1), (T, 0, 4)], [(F, 0, 1), (F, 1, 1), (T, 0, 4)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (F, 1, 2), (T, 0, 1)], [(F, 2, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 3, 1)], [(F, 0, 1), (T, 2, 1)], [], [(F, 2, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 0, 2), (F, 1, 2), (T, 1, 1)]],
  [[(F, 0, 1), (F, 1, 1), (T, 3, 4)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 1), (T, 1, 4)], [(F, 0, 1), (F, 1, 1), (T, 1, 4)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 1), (T, 0, 4)], [(F, 0, 1), (F, 1, 1), (T, 0, 4)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 0, 2), (F, 1, 2), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 1, 1), (T, 2, 1)], [(F, 0, 1), (T, 2, 1)], [], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 1, 1), (T, 2, 1)], [(F, 0, 2), (F, 1, 2), (T, 1, 1)]],
  [[(F, 0, 1), (T, 3, 8)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 8)], [(F, 0, 1), (T, 1, 8)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 8)], [(F, 0, 1), (T, 0, 8)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 2, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 2, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [], [(F, 2, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)]],
  [[(F, 0, 1), (T, 3, 8)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 8)], [(F, 0, 1), (T, 1, 8)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 8)], [(F, 0, 1), (T, 0, 8)], [(F, 1, 1), (T, 2, 1)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 1, 1), (T, 2, 1)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 2, 1)], [], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)]],
  [[(F, 0, 1), (T, 2, 8)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 0, 1), (T, 0, 8)], [(F, 0, 1), (T, 0, 8)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 0, 1), (T, 1, 8)], [(F, 0, 1), (T, 1, 8)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 0, 1), (F, 1, 2), (T, 1, 2)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 0, 1), (F, 1, 2), (T, 0, 2)], [(F, 2, 1), (T, 0, 1)], [(F, 2, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [], [(F, 2, 1), (T, 0, 1)]],
  [[(F, 1, 1), (T, 2, 8)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 2), (F, 1, 1), (T, 0, 2)], [(F, 0, 2), (F, 1, 1), (T, 0, 2)], [(F, 1, 1), (T, 0, 8)], [(F, 1, 1), (T, 0, 8)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (F, 1, 1), (T, 1, 2)], [(F, 0, 2), (F, 1, 1), (T, 1, 2)], [(F, 1, 1), (T, 1, 8)], [(F, 1, 1), (T, 1, 8)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 2), (F, 1, 1), (T, 1, 2)], [(F, 0, 2), (F, 1, 1), (T, 1, 2)], [(F, 0, 1), (T, 1, 1)], [(F, 0, 1), (T, 0, 1)], [(F, 0, 1), (T, 3, 1)], [(F, 0, 1), (T, 2, 1)], [(F, 0, 2), (F, 1, 1), (T, 1, 2)], [(F, 0, 2), (F, 1, 1), (T, 0, 2)], [(F, 1, 1), (T, 0, 1)], [(F, 1, 1), (T, 0, 1)], [(F, 0, 1), (T, 2, 1)], []]]

def cfg : GalCert.Cfg 8 := ⟨adj, (0, 0, 0), 8, regsData, certsData, 0, 0⟩

set_option maxRecDepth 100000 in
theorem hc : cfg.check = true := by decide +kernel

theorem hV : cfg.vbound 31 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

theorem hrec : ∀ k, (([(1, 9), (-2, 8), (2, 7), (-2, 6), (2, 5), (-2, 4), (2, 3), (-2, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

theorem hgfw : ∀ n < 31 + 2 * cfg.L, ((GalCert.csOf [1, -2, 2, -2, 2, -2, 2, -2, 1]).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

theorem hsmall : ∀ n < 9, GalCert.conv a [1, -2, 2, -2, 2, -2, 2, -2, 1] n = ([1, 2, 4, 1, 4, 1, 4, 2, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P310458

open PowerSeries OMA.S_oeis_a310458 in
theorem OMA.solution : type_of% @OMA.S_oeis_a310458.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    have h := P310458.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    simp (disch := omega) only [Nat.reduceSubDiff, P310458.ha]
    linarith
  · have hD : ((X - 1)^2*(X^2 + 1)*(X^4 + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -2, 2, -2, 2, -2, 2, -2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^8 + 2*X^7 + 4*X^6 + X^5 + 4*X^4 + X^3 + 4*X^2 + 2*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 2, 4, 1, 4, 1, 4, 2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P310458.hc P310458.hV a P310458.ha _ _ 9 (by decide) (by decide) P310458.hgfw P310458.hsmall
