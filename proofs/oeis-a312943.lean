import OMAStatements.S_oeis_a312943
import Mathlib

/-!
Proof of the conjectured recurrence and generating function for A312943.

Method: an explicit distance certificate. Every vertex outside the origin cell lies on one of the
rays through the vertices of the growth polygon or in one of the open cones between them, and is
written as base + k T + j U with a base from a finite list. The certificate gives the distance of
each code as v + L (k + j). A Boolean checker, evaluated by the kernel, verifies that every
neighbour of a coded vertex has a code of value at most one more, that every coded vertex other
than the base vertex has a neighbour of value exactly one less, and that codes are injective. So
the ball of radius n is the image of the codes of value at most n, and the coordination sequence
is a sum of explicit quasi-linear counts, which satisfies both conjectures.
The certificate data was produced by a script written with the help of an AI agent (Claude Code).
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

structure Base (m : ℕ) where
  x : ℤ
  y : ℤ
  i : Fin m
  v : ℕ
  out : List (List Tgt)
  pred : List Tgt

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

def ci (k j : ℕ) : ℕ := (if k = 0 then 0 else 1) + (if j = 0 then 0 else 2)
def kkOf (c : ℕ) : ℕ := c % 2
def jjOf (c : ℕ) : ℕ := c / 2

def okBase (r b : ℕ) : Bool :=
  let R := C.reg r
  let B := C.bas r b
  okZone R B && okCoord R B && decide (R.kind ≤ 2) &&
  (!decide (B.v = 0) || decide (C.dec r b 0 0 = C.x0)) &&
  (List.range (C.adj B.i).length).all (fun e => (List.range (ncases R.kind)).all (fun c =>
    C.okOut R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c) ((B.out.getD e []).getD c Tgt.dflt))) &&
  (List.range (ncases R.kind)).all (fun c =>
    (decide (kkOf c = 0 ∧ jjOf c = 0 ∧ B.v = 0)) || C.okPred R B (kkOf c) (jjOf c) (B.pred.getD c Tgt.dflt)) &&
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
        (((C.bas r b).out.getD e []).getD c Tgt.dflt) = true) ∧
    (∀ c < ncases (C.reg r).kind, (kkOf c = 0 ∧ jjOf c = 0 ∧ (C.bas r b).v = 0) ∨
      C.okPred (C.reg r) (C.bas r b) (kkOf c) (jjOf c) ((C.bas r b).pred.getD c Tgt.dflt) = true) ∧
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
  set t := ((C.bas r b).out.getD e []).getD (ci k j) Tgt.dflt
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
  rw [kk_ci, jj_ci] at h
  rcases h with ⟨h1, h2, h3⟩ | h
  · exfalso
    unfold val at hpos
    split_ifs at h1 h2 with hk0 hj0 <;> simp_all
  set t := (C.bas r b).pred.getD (ci k j) Tgt.dflt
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
  have := cert_sum x y ((C.certs.getD r1 []).getD r2 []) (fun s i => C.testOf r1 s r2 i) (by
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

namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

end Cfg
end GalCert

namespace GalCert

def csOfS (l : List ℤ) (s : ℕ) : List (ℤ × ℕ) :=
  (List.range l.length).map fun i => (l.getD i 0, l.length - i + s)

theorem csOfS_pos (l : List ℤ) (s : ℕ) : ∀ p ∈ csOfS l s, 1 ≤ p.2 := by
  intro p hp
  unfold csOfS at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  simp only
  omega

namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem gf_from2 (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (a : ℕ → ℤ)
    (ha : ∀ n, 1 ≤ n → a n = C.A n) (dl pl : List ℤ) (s M : ℕ) (hM : dl.length + s ≤ M)
    (hP : pl.length ≤ M)
    (hw : ∀ n < V + 2 * C.L, ((csOfS dl s).map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0)
    (hsmall : ∀ n < M, conv a dl n = pl.getD n 0) :
    PowerSeries.mk a * polyOf dl = polyOf pl := by
  apply gf_of_conv
  intro n
  rcases Nat.lt_or_ge n M with h | h
  · exact hsmall n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = (k + s) + dl.length := ⟨n - s - dl.length, by omega⟩
    rw [List.getD_eq_default _ _ (by omega), conv_cs]
    have hz := lin_zero hc hV (csOfS dl s) (csOfS_pos dl s) hw k
    unfold csOfS at hz
    rw [List.map_map] at hz
    refine Eq.trans ?_ hz
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    rw [ha _ (by omega), show k + s + dl.length - i = k + (dl.length - i + s) by omega]

end Cfg
end GalCert

namespace P312943
open OMA.S_oeis_a312943

/-- A packed target code (mixed radix). -/
def tg (n : ℕ) : GalCert.Tgt := ⟨n % 13, n / 13 % 64, n / 832 % 2, n / 1664 % 2, n / 3328 % 3, n / 9984 % 2, n / 19968 % 2, n / 39936 % 3, n / 119808⟩
instance {n : ℕ} : OfNat GalCert.Tgt n := ⟨tg n⟩

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 8) := [
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨0, 0, 0, 2,
      [[6], [150], [13], [3]],
      [119821]⟩,
    ⟨0, 0, 1, 1,
      [[19], [0], [26], [16]],
      [119834]⟩,
    ⟨0, 0, 2, 0,
      [[32], [13], [52], [29]],
      [0]⟩,
    ⟨0, 0, 3, 5,
      [[45], [65], [10], [42]],
      [239681]⟩,
    ⟨0, 0, 4, 1,
      [[58], [84], [26], [78], [55]],
      [239642]⟩,
    ⟨0, 0, 5, 4,
      [[71], [97], [39], [91], [68]],
      [359521]⟩,
    ⟨0, 0, 6, 2,
      [[84], [52], [91], [55], [81]],
      [359476]⟩,
    ⟨0, 0, 7, 3,
      [[97], [65], [78], [68], [94]],
      [239694]⟩]⟩,
  ⟨1, -1, -1, 0, 0, [(1, -1, 0), (-1, 1, 0), (-1, -1, 2)], -1, -1, 2, 2, 0, 0, 0, 0,
   [⟨-1, -1, 0, 10,
      [[740, 50660], [3478, 7638], [14, 4174], [111, 4271]],
      [119822, 123982]⟩,
    ⟨-1, -1, 1, 9,
      [[753, 50673], [1, 4161], [27, 4187], [124, 4284]],
      [119835, 123995]⟩,
    ⟨-1, -1, 2, 8,
      [[766, 50686], [14, 4174], [53, 4213], [137, 4297]],
      [239669, 243829]⟩,
    ⟨-1, -1, 3, 4,
      [[779, 50699], [66, 4226], [6, 10724], [150, 4310]],
      [119814, 130532]⟩,
    ⟨-1, -1, 4, 7,
      [[792, 50712], [818, 50738], [27, 4187], [79, 4239], [163, 4323]],
      [119887, 124047]⟩,
    ⟨-1, -1, 5, 5,
      [[805, 50725], [831, 50751], [40, 4200], [92, 4252], [176, 4336]],
      [119848, 124008]⟩,
    ⟨-1, -1, 6, 6,
      [[818, 50738], [53, 4213], [92, 4252], [163, 4323], [189, 4349]],
      [239708, 243868]⟩,
    ⟨-1, -1, 7, 5,
      [[831, 50751], [66, 4226], [79, 4239], [176, 4336], [202, 4362]],
      [119984, 124144]⟩]⟩,
  ⟨1, 1, -1, 0, 0, [(1, 1, 0), (-1, -1, 0), (1, -1, 2)], 1, -1, 2, 2, 0, 0, 0, 0,
   [⟨1, -1, 0, 10,
      [[111, 50031], [40086, 90006], [15, 4175], [8, 4168]],
      [119823, 123983]⟩,
    ⟨1, -1, 1, 9,
      [[124, 50044], [2, 4162], [28, 4188], [21, 4181]],
      [119836, 123996]⟩,
    ⟨1, -1, 2, 8,
      [[137, 50057], [15, 4175], [54, 4214], [34, 4194]],
      [239670, 243830]⟩,
    ⟨1, -1, 3, 4,
      [[150, 50070], [67, 4227], [3, 840], [47, 4207]],
      [359574, 409494]⟩,
    ⟨1, -1, 4, 7,
      [[163, 50083], [189, 50109], [28, 4188], [80, 4240], [60, 4220]],
      [359613, 409533]⟩,
    ⟨1, -1, 5, 5,
      [[176, 50096], [202, 50122], [41, 4201], [93, 4253], [73, 4233]],
      [479408, 529328]⟩,
    ⟨1, -1, 6, 7,
      [[189, 50109], [54, 4214], [93, 4253], [60, 4220], [86, 4246]],
      [479421, 529341]⟩,
    ⟨1, -1, 7, 6,
      [[202, 50122], [67, 4227], [80, 4240], [73, 4233], [99, 4259]],
      [479434, 529354]⟩]⟩,
  ⟨1, 8, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 1)], 1, 0, 1, 8, 0, 0, 0, 0,
   [⟨1, 0, 0, 3,
      [[0, 1563], [41, 10759], [16, 4176], [107, 4267]],
      [359424, 360987]⟩,
    ⟨1, 0, 1, 2,
      [[13, 1576], [3, 4163], [29, 4189], [120, 4280]],
      [359437, 361000]⟩,
    ⟨1, 0, 2, 1,
      [[26, 1589], [16, 4176], [55, 4215], [133, 4293]],
      [359450, 361013]⟩,
    ⟨1, 0, 3, 5,
      [[39, 1602], [68, 4228], [4, 1569], [146, 4306]],
      [239684, 361026]⟩,
    ⟨1, 0, 4, 2,
      [[52, 1615], [78, 1641], [29, 4189], [81, 4241], [159, 4319]],
      [479284, 480847]⟩,
    ⟨1, 0, 5, 4,
      [[65, 1628], [91, 1654], [42, 4202], [94, 4254], [172, 4332]],
      [359515, 480860]⟩,
    ⟨1, 0, 6, 3,
      [[78, 1641], [55, 4215], [94, 4254], [159, 4319], [185, 4345]],
      [479310, 480873]⟩,
    ⟨1, 0, 7, 4,
      [[91, 1654], [68, 4228], [81, 4241], [172, 4332], [198, 4358]],
      [479323, 480886]⟩,
    ⟨2, 0, 0, 4,
      [[3, 4163], [47, 49967], [120, 4280], [211, 4371]],
      [359427, 363587]⟩,
    ⟨2, 0, 1, 3,
      [[16, 4176], [107, 4267], [133, 4293], [224, 4384]],
      [359440, 363600]⟩,
    ⟨2, 0, 2, 2,
      [[29, 4189], [120, 4280], [159, 4319], [237, 4397]],
      [359453, 363613]⟩,
    ⟨2, 0, 3, 6,
      [[42, 4202], [172, 4332], [9, 4169], [250, 4410]],
      [359466, 363626]⟩,
    ⟨2, 0, 4, 3,
      [[55, 4215], [81, 4241], [133, 4293], [185, 4345], [263, 4423]],
      [479287, 483447]⟩,
    ⟨2, 0, 5, 5,
      [[68, 4228], [94, 4254], [146, 4306], [198, 4358], [276, 4436]],
      [479300, 483460]⟩,
    ⟨2, 0, 6, 4,
      [[81, 4241], [159, 4319], [198, 4358], [263, 4423], [289, 4449]],
      [479313, 483473]⟩,
    ⟨2, 0, 7, 5,
      [[94, 4254], [172, 4332], [185, 4345], [276, 4436], [302, 4462]],
      [479326, 483486]⟩,
    ⟨3, 0, 0, 5,
      [[107, 4267], [151, 50071], [224, 4384], [315, 4475]],
      [359531, 363691]⟩,
    ⟨3, 0, 1, 4,
      [[120, 4280], [211, 4371], [237, 4397], [328, 4488]],
      [359544, 363704]⟩,
    ⟨3, 0, 2, 3,
      [[133, 4293], [224, 4384], [263, 4423], [341, 4501]],
      [359557, 363717]⟩,
    ⟨3, 0, 3, 7,
      [[146, 4306], [276, 4436], [113, 4273], [354, 4514]],
      [359570, 363730]⟩,
    ⟨3, 0, 4, 4,
      [[159, 4319], [185, 4345], [237, 4397], [289, 4449], [367, 4527]],
      [479391, 483551]⟩,
    ⟨3, 0, 5, 6,
      [[172, 4332], [198, 4358], [250, 4410], [302, 4462], [380, 4540]],
      [479404, 483564]⟩,
    ⟨3, 0, 6, 5,
      [[185, 4345], [263, 4423], [302, 4462], [367, 4527], [393, 4553]],
      [479417, 483577]⟩,
    ⟨3, 0, 7, 6,
      [[198, 4358], [276, 4436], [289, 4449], [380, 4540], [406, 4566]],
      [479430, 483590]⟩,
    ⟨4, 0, 0, 6,
      [[211, 4371], [255, 50175], [328, 4488], [419, 4579]],
      [359635, 363795]⟩,
    ⟨4, 0, 1, 5,
      [[224, 4384], [315, 4475], [341, 4501], [432, 4592]],
      [359648, 363808]⟩,
    ⟨4, 0, 2, 4,
      [[237, 4397], [328, 4488], [367, 4527], [445, 4605]],
      [359661, 363821]⟩,
    ⟨4, 0, 3, 8,
      [[250, 4410], [380, 4540], [217, 4377], [458, 4618]],
      [359674, 363834]⟩,
    ⟨4, 0, 4, 5,
      [[263, 4423], [289, 4449], [341, 4501], [393, 4553], [471, 4631]],
      [479495, 483655]⟩,
    ⟨4, 0, 5, 7,
      [[276, 4436], [302, 4462], [354, 4514], [406, 4566], [484, 4644]],
      [479508, 483668]⟩,
    ⟨4, 0, 6, 6,
      [[289, 4449], [367, 4527], [406, 4566], [471, 4631], [497, 4657]],
      [479521, 483681]⟩,
    ⟨4, 0, 7, 7,
      [[302, 4462], [380, 4540], [393, 4553], [484, 4644], [510, 4670]],
      [479534, 483694]⟩,
    ⟨5, 0, 0, 7,
      [[315, 4475], [359, 50279], [432, 4592], [523, 4683]],
      [359739, 363899]⟩,
    ⟨5, 0, 1, 6,
      [[328, 4488], [419, 4579], [445, 4605], [536, 4696]],
      [359752, 363912]⟩,
    ⟨5, 0, 2, 5,
      [[341, 4501], [432, 4592], [471, 4631], [549, 4709]],
      [359765, 363925]⟩,
    ⟨5, 0, 3, 9,
      [[354, 4514], [484, 4644], [321, 4481], [562, 4722]],
      [359778, 363938]⟩,
    ⟨5, 0, 4, 6,
      [[367, 4527], [393, 4553], [445, 4605], [497, 4657], [575, 4735]],
      [479599, 483759]⟩,
    ⟨5, 0, 5, 8,
      [[380, 4540], [406, 4566], [458, 4618], [510, 4670], [588, 4748]],
      [479612, 483772]⟩,
    ⟨5, 0, 6, 7,
      [[393, 4553], [471, 4631], [510, 4670], [575, 4735], [601, 4761]],
      [479625, 483785]⟩,
    ⟨5, 0, 7, 8,
      [[406, 4566], [484, 4644], [497, 4657], [588, 4748], [614, 4774]],
      [479638, 483798]⟩,
    ⟨6, 0, 0, 8,
      [[419, 4579], [463, 50383], [536, 4696], [627, 4787]],
      [359843, 364003]⟩,
    ⟨6, 0, 1, 7,
      [[432, 4592], [523, 4683], [549, 4709], [640, 4800]],
      [359856, 364016]⟩,
    ⟨6, 0, 2, 6,
      [[445, 4605], [536, 4696], [575, 4735], [653, 4813]],
      [359869, 364029]⟩,
    ⟨6, 0, 3, 10,
      [[458, 4618], [588, 4748], [425, 4585], [666, 4826]],
      [359882, 364042]⟩,
    ⟨6, 0, 4, 7,
      [[471, 4631], [497, 4657], [549, 4709], [601, 4761], [679, 4839]],
      [479703, 483863]⟩,
    ⟨6, 0, 5, 9,
      [[484, 4644], [510, 4670], [562, 4722], [614, 4774], [692, 4852]],
      [479716, 483876]⟩,
    ⟨6, 0, 6, 8,
      [[497, 4657], [575, 4735], [614, 4774], [679, 4839], [705, 4865]],
      [479729, 483889]⟩,
    ⟨6, 0, 7, 9,
      [[510, 4670], [588, 4748], [601, 4761], [692, 4852], [718, 4878]],
      [479742, 483902]⟩,
    ⟨7, 0, 0, 9,
      [[523, 4683], [567, 50487], [640, 4800], [731, 4891]],
      [359947, 364107]⟩,
    ⟨7, 0, 1, 8,
      [[536, 4696], [627, 4787], [653, 4813], [744, 4904]],
      [359960, 364120]⟩,
    ⟨7, 0, 2, 7,
      [[549, 4709], [640, 4800], [679, 4839], [757, 4917]],
      [359973, 364133]⟩,
    ⟨7, 0, 3, 11,
      [[562, 4722], [692, 4852], [529, 4689], [770, 4930]],
      [359986, 364146]⟩,
    ⟨7, 0, 4, 8,
      [[575, 4735], [601, 4761], [653, 4813], [705, 4865], [783, 4943]],
      [479807, 483967]⟩,
    ⟨7, 0, 5, 10,
      [[588, 4748], [614, 4774], [666, 4826], [718, 4878], [796, 4956]],
      [479820, 483980]⟩,
    ⟨7, 0, 6, 9,
      [[601, 4761], [679, 4839], [718, 4878], [783, 4943], [809, 4969]],
      [479833, 483993]⟩,
    ⟨7, 0, 7, 10,
      [[614, 4774], [692, 4852], [705, 4865], [796, 4956], [822, 4982]],
      [479846, 484006]⟩,
    ⟨8, 0, 0, 10,
      [[627, 4787], [671, 50591], [744, 4904], [3331, 7491]],
      [360051, 364211]⟩,
    ⟨8, 0, 1, 9,
      [[640, 4800], [731, 4891], [757, 4917], [3344, 7504]],
      [360064, 364224]⟩,
    ⟨8, 0, 2, 8,
      [[653, 4813], [744, 4904], [783, 4943], [3357, 7517]],
      [360077, 364237]⟩,
    ⟨8, 0, 3, 12,
      [[666, 4826], [796, 4956], [633, 4793], [3370, 7530]],
      [360090, 364250]⟩,
    ⟨8, 0, 4, 9,
      [[679, 4839], [705, 4865], [757, 4917], [809, 4969], [3383, 7543]],
      [479911, 484071]⟩,
    ⟨8, 0, 5, 11,
      [[692, 4852], [718, 4878], [770, 4930], [822, 4982], [3396, 7556]],
      [479924, 484084]⟩,
    ⟨8, 0, 6, 10,
      [[705, 4865], [783, 4943], [822, 4982], [3383, 7543], [3409, 7569]],
      [479937, 484097]⟩,
    ⟨8, 0, 7, 11,
      [[718, 4878], [796, 4956], [809, 4969], [3396, 7556], [3422, 7582]],
      [479950, 484110]⟩]⟩,
  ⟨1, 1, 1, 0, 0, [(-1, 1, 0), (1, -1, 0), (1, 1, 2)], 1, 1, 2, 2, 0, 0, 0, 0,
   [⟨1, 1, 0, 6,
      [[10, 4170], [42, 10032], [17, 4177], [9, 49929]],
      [239658, 249648]⟩,
    ⟨1, 1, 1, 7,
      [[23, 4183], [4, 4164], [30, 4190], [22, 49942]],
      [239620, 243780]⟩,
    ⟨1, 1, 2, 8,
      [[36, 4196], [17, 4177], [56, 4216], [35, 49955]],
      [239633, 243793]⟩,
    ⟨1, 1, 3, 13,
      [[49, 4209], [69, 4229], [3338, 7498], [48, 49968]],
      [239685, 243845]⟩,
    ⟨1, 1, 4, 9,
      [[62, 4222], [88, 4248], [30, 4190], [82, 4242], [61, 49981]],
      [239646, 243806]⟩,
    ⟨1, 1, 5, 12,
      [[75, 4235], [101, 4261], [43, 4203], [95, 4255], [74, 49994]],
      [359525, 363685]⟩,
    ⟨1, 1, 6, 10,
      [[88, 4248], [56, 4216], [95, 4255], [61, 49981], [87, 50007]],
      [359480, 363640]⟩,
    ⟨1, 1, 7, 11,
      [[101, 4261], [69, 4229], [82, 4242], [74, 49994], [100, 50020]],
      [239698, 243858]⟩]⟩,
  ⟨1, -1, 1, 0, 0, [(-1, -1, 0), (1, 1, 0), (-1, 1, 2)], -1, 1, 2, 2, 0, 0, 0, 0,
   [⟨-1, 1, 0, 6,
      [[739, 4899], [45, 1610], [18, 4178], [10, 49930]],
      [239661, 241226]⟩,
    ⟨-1, 1, 1, 7,
      [[752, 4912], [5, 4165], [31, 4191], [23, 49943]],
      [239621, 243781]⟩,
    ⟨-1, 1, 2, 8,
      [[765, 4925], [18, 4178], [57, 4217], [36, 49956]],
      [239634, 243794]⟩,
    ⟨-1, 1, 3, 13,
      [[778, 4938], [70, 4230], [39946, 89866], [49, 49969]],
      [239686, 243846]⟩,
    ⟨-1, 1, 4, 9,
      [[791, 4951], [817, 4977], [31, 4191], [83, 4243], [62, 49982]],
      [239647, 243807]⟩,
    ⟨-1, 1, 5, 12,
      [[804, 4964], [830, 4990], [44, 4204], [96, 4256], [75, 49995]],
      [360254, 364414]⟩,
    ⟨-1, 1, 6, 10,
      [[817, 4977], [57, 4217], [96, 4256], [62, 49982], [88, 50008]],
      [359481, 363641]⟩,
    ⟨-1, 1, 7, 11,
      [[830, 4990], [70, 4230], [83, 4243], [75, 49995], [101, 50021]],
      [239699, 243859]⟩]⟩,
  ⟨1, -8, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 1)], -1, 0, 1, 8, 0, 0, 0, 0,
   [⟨-1, 0, 0, 3,
      [[110, 4270], [40, 883], [19, 4179], [0, 1566]],
      [119827, 123987]⟩,
    ⟨-1, 0, 1, 2,
      [[123, 4283], [6, 4166], [32, 4192], [13, 1579]],
      [119840, 124000]⟩,
    ⟨-1, 0, 2, 1,
      [[136, 4296], [19, 4179], [58, 4218], [26, 1592]],
      [26, 1592]⟩,
    ⟨-1, 0, 3, 5,
      [[149, 4309], [71, 4231], [5, 9995], [39, 1605]],
      [239687, 243847]⟩,
    ⟨-1, 0, 4, 2,
      [[162, 4322], [188, 4348], [32, 4192], [84, 4244], [52, 1618]],
      [239648, 243808]⟩,
    ⟨-1, 0, 5, 4,
      [[175, 4335], [201, 4361], [45, 4205], [97, 4257], [65, 1631]],
      [119905, 124065]⟩,
    ⟨-1, 0, 6, 2,
      [[188, 4348], [58, 4218], [97, 4257], [52, 1618], [78, 1644]],
      [119860, 121426]⟩,
    ⟨-1, 0, 7, 3,
      [[201, 4361], [71, 4231], [84, 4244], [65, 1631], [91, 1657]],
      [239700, 243860]⟩,
    ⟨-2, 0, 0, 4,
      [[214, 4374], [779, 4939], [123, 4283], [6, 4166]],
      [119931, 124091]⟩,
    ⟨-2, 0, 1, 3,
      [[227, 4387], [110, 4270], [136, 4296], [19, 4179]],
      [119944, 124104]⟩,
    ⟨-2, 0, 2, 2,
      [[240, 4400], [123, 4283], [162, 4322], [32, 4192]],
      [32, 4192]⟩,
    ⟨-2, 0, 3, 6,
      [[253, 4413], [175, 4335], [739, 50659], [45, 4205]],
      [239791, 243951]⟩,
    ⟨-2, 0, 4, 3,
      [[266, 4426], [292, 4452], [136, 4296], [188, 4348], [58, 4218]],
      [239752, 243912]⟩,
    ⟨-2, 0, 5, 5,
      [[279, 4439], [305, 4465], [149, 4309], [201, 4361], [71, 4231]],
      [120009, 124169]⟩,
    ⟨-2, 0, 6, 3,
      [[292, 4452], [162, 4322], [201, 4361], [58, 4218], [84, 4244]],
      [119866, 124026]⟩,
    ⟨-2, 0, 7, 4,
      [[305, 4465], [175, 4335], [188, 4348], [71, 4231], [97, 4257]],
      [239804, 243964]⟩,
    ⟨-3, 0, 0, 5,
      [[318, 4478], [675, 4835], [227, 4387], [110, 4270]],
      [120035, 124195]⟩,
    ⟨-3, 0, 1, 4,
      [[331, 4491], [214, 4374], [240, 4400], [123, 4283]],
      [120048, 124208]⟩,
    ⟨-3, 0, 2, 3,
      [[344, 4504], [227, 4387], [266, 4426], [136, 4296]],
      [136, 4296]⟩,
    ⟨-3, 0, 3, 7,
      [[357, 4517], [279, 4439], [635, 50555], [149, 4309]],
      [239895, 244055]⟩,
    ⟨-3, 0, 4, 4,
      [[370, 4530], [396, 4556], [240, 4400], [292, 4452], [162, 4322]],
      [239856, 244016]⟩,
    ⟨-3, 0, 5, 6,
      [[383, 4543], [409, 4569], [253, 4413], [305, 4465], [175, 4335]],
      [120113, 124273]⟩,
    ⟨-3, 0, 6, 4,
      [[396, 4556], [266, 4426], [305, 4465], [162, 4322], [188, 4348]],
      [119970, 124130]⟩,
    ⟨-3, 0, 7, 5,
      [[409, 4569], [279, 4439], [292, 4452], [175, 4335], [201, 4361]],
      [239908, 244068]⟩,
    ⟨-4, 0, 0, 6,
      [[422, 4582], [571, 4731], [331, 4491], [214, 4374]],
      [120139, 124299]⟩,
    ⟨-4, 0, 1, 5,
      [[435, 4595], [318, 4478], [344, 4504], [227, 4387]],
      [120152, 124312]⟩,
    ⟨-4, 0, 2, 4,
      [[448, 4608], [331, 4491], [370, 4530], [240, 4400]],
      [240, 4400]⟩,
    ⟨-4, 0, 3, 8,
      [[461, 4621], [383, 4543], [531, 50451], [253, 4413]],
      [239999, 244159]⟩,
    ⟨-4, 0, 4, 5,
      [[474, 4634], [500, 4660], [344, 4504], [396, 4556], [266, 4426]],
      [239960, 244120]⟩,
    ⟨-4, 0, 5, 7,
      [[487, 4647], [513, 4673], [357, 4517], [409, 4569], [279, 4439]],
      [120217, 124377]⟩,
    ⟨-4, 0, 6, 5,
      [[500, 4660], [370, 4530], [409, 4569], [266, 4426], [292, 4452]],
      [120074, 124234]⟩,
    ⟨-4, 0, 7, 6,
      [[513, 4673], [383, 4543], [396, 4556], [279, 4439], [305, 4465]],
      [240012, 244172]⟩,
    ⟨-5, 0, 0, 7,
      [[526, 4686], [467, 4627], [435, 4595], [318, 4478]],
      [120243, 124403]⟩,
    ⟨-5, 0, 1, 6,
      [[539, 4699], [422, 4582], [448, 4608], [331, 4491]],
      [120256, 124416]⟩,
    ⟨-5, 0, 2, 5,
      [[552, 4712], [435, 4595], [474, 4634], [344, 4504]],
      [344, 4504]⟩,
    ⟨-5, 0, 3, 9,
      [[565, 4725], [487, 4647], [427, 50347], [357, 4517]],
      [240103, 244263]⟩,
    ⟨-5, 0, 4, 6,
      [[578, 4738], [604, 4764], [448, 4608], [500, 4660], [370, 4530]],
      [240064, 244224]⟩,
    ⟨-5, 0, 5, 8,
      [[591, 4751], [617, 4777], [461, 4621], [513, 4673], [383, 4543]],
      [120321, 124481]⟩,
    ⟨-5, 0, 6, 6,
      [[604, 4764], [474, 4634], [513, 4673], [370, 4530], [396, 4556]],
      [120178, 124338]⟩,
    ⟨-5, 0, 7, 7,
      [[617, 4777], [487, 4647], [500, 4660], [383, 4543], [409, 4569]],
      [240116, 244276]⟩,
    ⟨-6, 0, 0, 8,
      [[630, 4790], [363, 4523], [539, 4699], [422, 4582]],
      [120347, 124507]⟩,
    ⟨-6, 0, 1, 7,
      [[643, 4803], [526, 4686], [552, 4712], [435, 4595]],
      [120360, 124520]⟩,
    ⟨-6, 0, 2, 6,
      [[656, 4816], [539, 4699], [578, 4738], [448, 4608]],
      [448, 4608]⟩,
    ⟨-6, 0, 3, 10,
      [[669, 4829], [591, 4751], [323, 50243], [461, 4621]],
      [240207, 244367]⟩,
    ⟨-6, 0, 4, 7,
      [[682, 4842], [708, 4868], [552, 4712], [604, 4764], [474, 4634]],
      [240168, 244328]⟩,
    ⟨-6, 0, 5, 9,
      [[695, 4855], [721, 4881], [565, 4725], [617, 4777], [487, 4647]],
      [120425, 124585]⟩,
    ⟨-6, 0, 6, 7,
      [[708, 4868], [578, 4738], [617, 4777], [474, 4634], [500, 4660]],
      [120282, 124442]⟩,
    ⟨-6, 0, 7, 8,
      [[721, 4881], [591, 4751], [604, 4764], [487, 4647], [513, 4673]],
      [240220, 244380]⟩,
    ⟨-7, 0, 0, 9,
      [[734, 4894], [259, 4419], [643, 4803], [526, 4686]],
      [120451, 124611]⟩,
    ⟨-7, 0, 1, 8,
      [[747, 4907], [630, 4790], [656, 4816], [539, 4699]],
      [120464, 124624]⟩,
    ⟨-7, 0, 2, 7,
      [[760, 4920], [643, 4803], [682, 4842], [552, 4712]],
      [552, 4712]⟩,
    ⟨-7, 0, 3, 11,
      [[773, 4933], [695, 4855], [219, 50139], [565, 4725]],
      [240311, 244471]⟩,
    ⟨-7, 0, 4, 8,
      [[786, 4946], [812, 4972], [656, 4816], [708, 4868], [578, 4738]],
      [240272, 244432]⟩,
    ⟨-7, 0, 5, 10,
      [[799, 4959], [825, 4985], [669, 4829], [721, 4881], [591, 4751]],
      [120529, 124689]⟩,
    ⟨-7, 0, 6, 8,
      [[812, 4972], [682, 4842], [721, 4881], [578, 4738], [604, 4764]],
      [120386, 124546]⟩,
    ⟨-7, 0, 7, 9,
      [[825, 4985], [695, 4855], [708, 4868], [591, 4751], [617, 4777]],
      [240324, 244484]⟩,
    ⟨-8, 0, 0, 10,
      [[3334, 7494], [155, 4315], [747, 4907], [630, 4790]],
      [120555, 124715]⟩,
    ⟨-8, 0, 1, 9,
      [[3347, 7507], [734, 4894], [760, 4920], [643, 4803]],
      [120568, 124728]⟩,
    ⟨-8, 0, 2, 8,
      [[3360, 7520], [747, 4907], [786, 4946], [656, 4816]],
      [656, 4816]⟩,
    ⟨-8, 0, 3, 12,
      [[3373, 7533], [799, 4959], [115, 50035], [669, 4829]],
      [240415, 244575]⟩,
    ⟨-8, 0, 4, 9,
      [[3386, 7546], [3412, 7572], [760, 4920], [812, 4972], [682, 4842]],
      [240376, 244536]⟩,
    ⟨-8, 0, 5, 11,
      [[3399, 7559], [3425, 7585], [773, 4933], [825, 4985], [695, 4855]],
      [120633, 124793]⟩,
    ⟨-8, 0, 6, 9,
      [[3412, 7572], [786, 4946], [825, 4985], [682, 4842], [708, 4868]],
      [120490, 124650]⟩,
    ⟨-8, 0, 7, 10,
      [[3425, 7585], [799, 4959], [812, 4972], [695, 4855], [721, 4881]],
      [240428, 244588]⟩]⟩,
  ⟨2, -1, -1, 1, -1, [(-1, -1, 1), (1, -1, 1)], -1, -1, 1, 2, 1, -1, 1, 2,
   [⟨0, -2, 0, 18,
      [[3439, 7599, 63343, 67503], [43414, 47574, 103318, 107478], [20, 4180, 59924, 64084], [40047, 44207, 99951, 104111]],
      [119828, 123988, 179732, 183892]⟩,
    ⟨0, -2, 1, 17,
      [[3452, 7612, 63356, 67516], [7, 4167, 59911, 64071], [33, 4193, 59937, 64097], [40060, 44220, 99964, 104124]],
      [119841, 124001, 179745, 183905]⟩,
    ⟨0, -2, 2, 16,
      [[3465, 7625, 63369, 67529], [20, 4180, 59924, 64084], [59, 4219, 59963, 64123], [40073, 44233, 99977, 104137]],
      [239675, 243835, 299579, 303739]⟩,
    ⟨0, -2, 3, 11,
      [[3478, 7638, 63382, 67542], [72, 4232, 59976, 64136], [111, 4271, 60015, 64175], [40086, 44246, 99990, 104150]],
      [119919, 124079, 179823, 183983]⟩,
    ⟨0, -2, 4, 15,
      [[3491, 7651, 63395, 67555], [3517, 7677, 63421, 67581], [33, 4193, 59937, 64097], [85, 4245, 59989, 64149], [40099, 44259, 100003, 104163]],
      [362941, 367101, 422845, 427005]⟩,
    ⟨0, -2, 5, 12,
      [[3504, 7664, 63408, 67568], [3530, 7690, 63434, 67594], [46, 4206, 59950, 64110], [98, 4258, 60002, 64162], [40112, 44272, 100016, 104176]],
      [119854, 124014, 179758, 183918]⟩,
    ⟨0, -2, 6, 14,
      [[3517, 7677, 63421, 67581], [59, 4219, 59963, 64123], [98, 4258, 60002, 64162], [40099, 44259, 100003, 104163], [40125, 44285, 100029, 104189]],
      [239714, 243874, 299618, 303778]⟩,
    ⟨0, -2, 7, 13,
      [[3530, 7690, 63434, 67594], [72, 4232, 59976, 64136], [85, 4245, 59989, 64149], [40112, 44272, 100016, 104176], [40138, 44298, 100042, 104202]],
      [359496, 363656, 419400, 423560]⟩,
    ⟨0, -1, 0, 10,
      [[1, 4161, 19975, 24135], [46, 4206, 59950, 64110], [124, 4284, 60028, 64188], [2, 839, 4994, 60743]],
      [119932, 124092, 179836, 183996]⟩,
    ⟨0, -1, 1, 9,
      [[14, 4174, 19988, 24148], [111, 4271, 60015, 64175], [137, 4297, 60041, 64201], [15, 852, 5007, 60756]],
      [119945, 124105, 179849, 184009]⟩,
    ⟨0, -1, 2, 8,
      [[27, 4187, 20001, 24161], [124, 4284, 60028, 64188], [163, 4323, 60067, 64227], [28, 865, 5020, 60769]],
      [239779, 243939, 299683, 303843]⟩,
    ⟨0, -1, 3, 3,
      [[40, 4200, 20014, 24174], [176, 4336, 60080, 64240], [0, 833, 1666, 20807], [41, 878, 5033, 60782]],
      [119808, 120641, 121474, 140615]⟩,
    ⟨0, -1, 4, 7,
      [[53, 4213, 20027, 24187], [79, 4239, 20053, 24213], [137, 4297, 60041, 64201], [189, 4349, 60093, 64253], [54, 891, 5046, 60795]],
      [359503, 363663, 379477, 383637]⟩,
    ⟨0, -1, 5, 4,
      [[66, 4226, 20040, 24200], [92, 4252, 20066, 24226], [150, 4310, 60054, 64214], [202, 4362, 60106, 64266], [67, 904, 5059, 60808]],
      [119958, 124118, 179862, 184022]⟩,
    ⟨0, -1, 6, 6,
      [[79, 4239, 20053, 24213], [163, 4323, 60067, 64227], [202, 4362, 60106, 64266], [54, 891, 5046, 60795], [80, 917, 5072, 60821]],
      [239818, 243978, 299722, 303882]⟩,
    ⟨0, -1, 7, 5,
      [[92, 4252, 20066, 24226], [176, 4336, 60080, 64240], [189, 4349, 60093, 64253], [67, 904, 5059, 60808], [93, 930, 5085, 60834]],
      [359600, 363760, 419504, 423664]⟩]⟩,
  ⟨2, 1, -1, 8, 0, [(0, -8, 1), (1, 1, 1)], 0, -8, 1, 8, 1, 1, 1, 8,
   [⟨2, -1, 0, 11,
      [[2, 4162, 20704, 24864], [3369, 7529, 24071, 28231], [21, 4181, 59925, 64085], [112, 4272, 60016, 64176]],
      [359426, 363586, 380128, 384288]⟩,
    ⟨2, -1, 1, 10,
      [[15, 4175, 20717, 24877], [8, 4168, 59912, 64072], [34, 4194, 59938, 64098], [125, 4285, 60029, 64189]],
      [359439, 363599, 380141, 384301]⟩,
    ⟨2, -1, 2, 9,
      [[28, 4188, 20730, 24890], [21, 4181, 59925, 64085], [60, 4220, 59964, 64124], [138, 4298, 60042, 64202]],
      [359452, 363612, 380154, 384314]⟩,
    ⟨2, -1, 3, 5,
      [[41, 4201, 20743, 24903], [73, 4233, 59977, 64137], [107, 944, 5099, 60848], [151, 4311, 60055, 64215]],
      [359465, 363625, 380167, 384327]⟩,
    ⟨2, -1, 4, 8,
      [[54, 4214, 20756, 24916], [80, 4240, 20782, 24942], [34, 4194, 59938, 64098], [86, 4246, 59990, 64150], [164, 4324, 60068, 64228]],
      [479286, 483446, 499988, 504148]⟩,
    ⟨2, -1, 5, 6,
      [[67, 4227, 20769, 24929], [93, 4253, 20795, 24955], [47, 4207, 59951, 64111], [99, 4259, 60003, 64163], [177, 4337, 60081, 64241]],
      [479299, 483459, 500001, 504161]⟩,
    ⟨2, -1, 6, 8,
      [[80, 4240, 20782, 24942], [60, 4220, 59964, 64124], [99, 4259, 60003, 64163], [164, 4324, 60068, 64228], [190, 4350, 60094, 64254]],
      [479312, 483472, 500014, 504174]⟩,
    ⟨2, -1, 7, 7,
      [[93, 4253, 20795, 24955], [73, 4233, 59977, 64137], [86, 4246, 59990, 64150], [177, 4337, 60081, 64241], [203, 4363, 60107, 64267]],
      [479325, 483485, 500027, 504187]⟩,
    ⟨3, -1, 0, 12,
      [[8, 4168, 59912, 64072], [3375, 7535, 63279, 67439], [125, 4285, 60029, 64189], [216, 4376, 60120, 64280]],
      [359432, 363592, 419336, 423496]⟩,
    ⟨3, -1, 1, 11,
      [[21, 4181, 59925, 64085], [112, 4272, 60016, 64176], [138, 4298, 60042, 64202], [229, 4389, 60133, 64293]],
      [359445, 363605, 419349, 423509]⟩,
    ⟨3, -1, 2, 10,
      [[34, 4194, 59938, 64098], [125, 4285, 60029, 64189], [164, 4324, 60068, 64228], [242, 4402, 60146, 64306]],
      [359458, 363618, 419362, 423522]⟩,
    ⟨3, -1, 3, 6,
      [[47, 4207, 59951, 64111], [177, 4337, 60081, 64241], [211, 1048, 5203, 60952], [255, 4415, 60159, 64319]],
      [359471, 363631, 419375, 423535]⟩,
    ⟨3, -1, 4, 9,
      [[60, 4220, 59964, 64124], [86, 4246, 59990, 64150], [138, 4298, 60042, 64202], [190, 4350, 60094, 64254], [268, 4428, 60172, 64332]],
      [479292, 483452, 539196, 543356]⟩,
    ⟨3, -1, 5, 7,
      [[73, 4233, 59977, 64137], [99, 4259, 60003, 64163], [151, 4311, 60055, 64215], [203, 4363, 60107, 64267], [281, 4441, 60185, 64345]],
      [479305, 483465, 539209, 543369]⟩,
    ⟨3, -1, 6, 9,
      [[86, 4246, 59990, 64150], [164, 4324, 60068, 64228], [203, 4363, 60107, 64267], [268, 4428, 60172, 64332], [294, 4454, 60198, 64358]],
      [479318, 483478, 539222, 543382]⟩,
    ⟨3, -1, 7, 8,
      [[99, 4259, 60003, 64163], [177, 4337, 60081, 64241], [190, 4350, 60094, 64254], [281, 4441, 60185, 64345], [307, 4467, 60211, 64371]],
      [479331, 483491, 539235, 543395]⟩,
    ⟨4, -1, 0, 13,
      [[112, 4272, 60016, 64176], [3479, 7639, 63383, 67543], [229, 4389, 60133, 64293], [320, 4480, 60224, 64384]],
      [359536, 363696, 419440, 423600]⟩,
    ⟨4, -1, 1, 12,
      [[125, 4285, 60029, 64189], [216, 4376, 60120, 64280], [242, 4402, 60146, 64306], [333, 4493, 60237, 64397]],
      [359549, 363709, 419453, 423613]⟩,
    ⟨4, -1, 2, 11,
      [[138, 4298, 60042, 64202], [229, 4389, 60133, 64293], [268, 4428, 60172, 64332], [346, 4506, 60250, 64410]],
      [359562, 363722, 419466, 423626]⟩,
    ⟨4, -1, 3, 7,
      [[151, 4311, 60055, 64215], [281, 4441, 60185, 64345], [315, 1152, 5307, 61056], [359, 4519, 60263, 64423]],
      [359575, 363735, 419479, 423639]⟩,
    ⟨4, -1, 4, 10,
      [[164, 4324, 60068, 64228], [190, 4350, 60094, 64254], [242, 4402, 60146, 64306], [294, 4454, 60198, 64358], [372, 4532, 60276, 64436]],
      [479396, 483556, 539300, 543460]⟩,
    ⟨4, -1, 5, 8,
      [[177, 4337, 60081, 64241], [203, 4363, 60107, 64267], [255, 4415, 60159, 64319], [307, 4467, 60211, 64371], [385, 4545, 60289, 64449]],
      [479409, 483569, 539313, 543473]⟩,
    ⟨4, -1, 6, 10,
      [[190, 4350, 60094, 64254], [268, 4428, 60172, 64332], [307, 4467, 60211, 64371], [372, 4532, 60276, 64436], [398, 4558, 60302, 64462]],
      [479422, 483582, 539326, 543486]⟩,
    ⟨4, -1, 7, 9,
      [[203, 4363, 60107, 64267], [281, 4441, 60185, 64345], [294, 4454, 60198, 64358], [385, 4545, 60289, 64449], [411, 4571, 60315, 64475]],
      [479435, 483595, 539339, 543499]⟩,
    ⟨5, -1, 0, 14,
      [[216, 4376, 60120, 64280], [3583, 7743, 63487, 67647], [333, 4493, 60237, 64397], [424, 4584, 60328, 64488]],
      [359640, 363800, 419544, 423704]⟩,
    ⟨5, -1, 1, 13,
      [[229, 4389, 60133, 64293], [320, 4480, 60224, 64384], [346, 4506, 60250, 64410], [437, 4597, 60341, 64501]],
      [359653, 363813, 419557, 423717]⟩,
    ⟨5, -1, 2, 12,
      [[242, 4402, 60146, 64306], [333, 4493, 60237, 64397], [372, 4532, 60276, 64436], [450, 4610, 60354, 64514]],
      [359666, 363826, 419570, 423730]⟩,
    ⟨5, -1, 3, 8,
      [[255, 4415, 60159, 64319], [385, 4545, 60289, 64449], [419, 1256, 5411, 61160], [463, 4623, 60367, 64527]],
      [359679, 363839, 419583, 423743]⟩,
    ⟨5, -1, 4, 11,
      [[268, 4428, 60172, 64332], [294, 4454, 60198, 64358], [346, 4506, 60250, 64410], [398, 4558, 60302, 64462], [476, 4636, 60380, 64540]],
      [479500, 483660, 539404, 543564]⟩,
    ⟨5, -1, 5, 9,
      [[281, 4441, 60185, 64345], [307, 4467, 60211, 64371], [359, 4519, 60263, 64423], [411, 4571, 60315, 64475], [489, 4649, 60393, 64553]],
      [479513, 483673, 539417, 543577]⟩,
    ⟨5, -1, 6, 11,
      [[294, 4454, 60198, 64358], [372, 4532, 60276, 64436], [411, 4571, 60315, 64475], [476, 4636, 60380, 64540], [502, 4662, 60406, 64566]],
      [479526, 483686, 539430, 543590]⟩,
    ⟨5, -1, 7, 10,
      [[307, 4467, 60211, 64371], [385, 4545, 60289, 64449], [398, 4558, 60302, 64462], [489, 4649, 60393, 64553], [515, 4675, 60419, 64579]],
      [479539, 483699, 539443, 543603]⟩,
    ⟨6, -1, 0, 15,
      [[320, 4480, 60224, 64384], [3687, 7847, 63591, 67751], [437, 4597, 60341, 64501], [528, 4688, 60432, 64592]],
      [359744, 363904, 419648, 423808]⟩,
    ⟨6, -1, 1, 14,
      [[333, 4493, 60237, 64397], [424, 4584, 60328, 64488], [450, 4610, 60354, 64514], [541, 4701, 60445, 64605]],
      [359757, 363917, 419661, 423821]⟩,
    ⟨6, -1, 2, 13,
      [[346, 4506, 60250, 64410], [437, 4597, 60341, 64501], [476, 4636, 60380, 64540], [554, 4714, 60458, 64618]],
      [359770, 363930, 419674, 423834]⟩,
    ⟨6, -1, 3, 9,
      [[359, 4519, 60263, 64423], [489, 4649, 60393, 64553], [523, 1360, 5515, 61264], [567, 4727, 60471, 64631]],
      [359783, 363943, 419687, 423847]⟩,
    ⟨6, -1, 4, 12,
      [[372, 4532, 60276, 64436], [398, 4558, 60302, 64462], [450, 4610, 60354, 64514], [502, 4662, 60406, 64566], [580, 4740, 60484, 64644]],
      [479604, 483764, 539508, 543668]⟩,
    ⟨6, -1, 5, 10,
      [[385, 4545, 60289, 64449], [411, 4571, 60315, 64475], [463, 4623, 60367, 64527], [515, 4675, 60419, 64579], [593, 4753, 60497, 64657]],
      [479617, 483777, 539521, 543681]⟩,
    ⟨6, -1, 6, 12,
      [[398, 4558, 60302, 64462], [476, 4636, 60380, 64540], [515, 4675, 60419, 64579], [580, 4740, 60484, 64644], [606, 4766, 60510, 64670]],
      [479630, 483790, 539534, 543694]⟩,
    ⟨6, -1, 7, 11,
      [[411, 4571, 60315, 64475], [489, 4649, 60393, 64553], [502, 4662, 60406, 64566], [593, 4753, 60497, 64657], [619, 4779, 60523, 64683]],
      [479643, 483803, 539547, 543707]⟩,
    ⟨7, -1, 0, 16,
      [[424, 4584, 60328, 64488], [3791, 7951, 63695, 67855], [541, 4701, 60445, 64605], [632, 4792, 60536, 64696]],
      [359848, 364008, 419752, 423912]⟩,
    ⟨7, -1, 1, 15,
      [[437, 4597, 60341, 64501], [528, 4688, 60432, 64592], [554, 4714, 60458, 64618], [645, 4805, 60549, 64709]],
      [359861, 364021, 419765, 423925]⟩,
    ⟨7, -1, 2, 14,
      [[450, 4610, 60354, 64514], [541, 4701, 60445, 64605], [580, 4740, 60484, 64644], [658, 4818, 60562, 64722]],
      [359874, 364034, 419778, 423938]⟩,
    ⟨7, -1, 3, 10,
      [[463, 4623, 60367, 64527], [593, 4753, 60497, 64657], [627, 1464, 5619, 61368], [671, 4831, 60575, 64735]],
      [359887, 364047, 419791, 423951]⟩,
    ⟨7, -1, 4, 13,
      [[476, 4636, 60380, 64540], [502, 4662, 60406, 64566], [554, 4714, 60458, 64618], [606, 4766, 60510, 64670], [684, 4844, 60588, 64748]],
      [479708, 483868, 539612, 543772]⟩,
    ⟨7, -1, 5, 11,
      [[489, 4649, 60393, 64553], [515, 4675, 60419, 64579], [567, 4727, 60471, 64631], [619, 4779, 60523, 64683], [697, 4857, 60601, 64761]],
      [479721, 483881, 539625, 543785]⟩,
    ⟨7, -1, 6, 13,
      [[502, 4662, 60406, 64566], [580, 4740, 60484, 64644], [619, 4779, 60523, 64683], [684, 4844, 60588, 64748], [710, 4870, 60614, 64774]],
      [479734, 483894, 539638, 543798]⟩,
    ⟨7, -1, 7, 12,
      [[515, 4675, 60419, 64579], [593, 4753, 60497, 64657], [606, 4766, 60510, 64670], [697, 4857, 60601, 64761], [723, 4883, 60627, 64787]],
      [479747, 483907, 539651, 543811]⟩,
    ⟨8, -1, 0, 17,
      [[528, 4688, 60432, 64592], [3895, 8055, 63799, 67959], [645, 4805, 60549, 64709], [736, 4896, 60640, 64800]],
      [359952, 364112, 419856, 424016]⟩,
    ⟨8, -1, 1, 16,
      [[541, 4701, 60445, 64605], [632, 4792, 60536, 64696], [658, 4818, 60562, 64722], [749, 4909, 60653, 64813]],
      [359965, 364125, 419869, 424029]⟩,
    ⟨8, -1, 2, 15,
      [[554, 4714, 60458, 64618], [645, 4805, 60549, 64709], [684, 4844, 60588, 64748], [762, 4922, 60666, 64826]],
      [359978, 364138, 419882, 424042]⟩,
    ⟨8, -1, 3, 11,
      [[567, 4727, 60471, 64631], [697, 4857, 60601, 64761], [731, 1568, 5723, 61472], [775, 4935, 60679, 64839]],
      [359991, 364151, 419895, 424055]⟩,
    ⟨8, -1, 4, 14,
      [[580, 4740, 60484, 64644], [606, 4766, 60510, 64670], [658, 4818, 60562, 64722], [710, 4870, 60614, 64774], [788, 4948, 60692, 64852]],
      [479812, 483972, 539716, 543876]⟩,
    ⟨8, -1, 5, 12,
      [[593, 4753, 60497, 64657], [619, 4779, 60523, 64683], [671, 4831, 60575, 64735], [723, 4883, 60627, 64787], [801, 4961, 60705, 64865]],
      [479825, 483985, 539729, 543889]⟩,
    ⟨8, -1, 6, 14,
      [[606, 4766, 60510, 64670], [684, 4844, 60588, 64748], [723, 4883, 60627, 64787], [788, 4948, 60692, 64852], [814, 4974, 60718, 64878]],
      [479838, 483998, 539742, 543902]⟩,
    ⟨8, -1, 7, 13,
      [[619, 4779, 60523, 64683], [697, 4857, 60601, 64761], [710, 4870, 60614, 64774], [801, 4961, 60705, 64865], [827, 4987, 60731, 64891]],
      [479851, 484011, 539755, 543915]⟩,
    ⟨9, -1, 0, 18,
      [[632, 4792, 60536, 64696], [3999, 8159, 63903, 68063], [749, 4909, 60653, 64813], [39944, 44104, 99848, 104008]],
      [360056, 364216, 419960, 424120]⟩,
    ⟨9, -1, 1, 17,
      [[645, 4805, 60549, 64709], [736, 4896, 60640, 64800], [762, 4922, 60666, 64826], [39957, 44117, 99861, 104021]],
      [360069, 364229, 419973, 424133]⟩,
    ⟨9, -1, 2, 16,
      [[658, 4818, 60562, 64722], [749, 4909, 60653, 64813], [788, 4948, 60692, 64852], [39970, 44130, 99874, 104034]],
      [360082, 364242, 419986, 424146]⟩,
    ⟨9, -1, 3, 12,
      [[671, 4831, 60575, 64735], [801, 4961, 60705, 64865], [3331, 40776, 8323, 100680], [39983, 44143, 99887, 104047]],
      [360095, 364255, 419999, 424159]⟩,
    ⟨9, -1, 4, 15,
      [[684, 4844, 60588, 64748], [710, 4870, 60614, 64774], [762, 4922, 60666, 64826], [814, 4974, 60718, 64878], [39996, 44156, 99900, 104060]],
      [479916, 484076, 539820, 543980]⟩,
    ⟨9, -1, 5, 13,
      [[697, 4857, 60601, 64761], [723, 4883, 60627, 64787], [775, 4935, 60679, 64839], [827, 4987, 60731, 64891], [40009, 44169, 99913, 104073]],
      [479929, 484089, 539833, 543993]⟩,
    ⟨9, -1, 6, 15,
      [[710, 4870, 60614, 64774], [788, 4948, 60692, 64852], [827, 4987, 60731, 64891], [39996, 44156, 99900, 104060], [40022, 44182, 99926, 104086]],
      [479942, 484102, 539846, 544006]⟩,
    ⟨9, -1, 7, 14,
      [[723, 4883, 60627, 64787], [801, 4961, 60705, 64865], [814, 4974, 60718, 64878], [40009, 44169, 99913, 104073], [40035, 44195, 99939, 104099]],
      [479955, 484115, 539859, 544019]⟩]⟩,
  ⟨2, 8, 0, 1, 1, [(1, -1, 1), (0, 8, 1)], 1, -1, 1, 8, 0, 8, 1, 8,
   [⟨2, 1, 0, 7,
      [[4, 1569, 4996, 61473], [146, 4306, 20120, 24280], [22, 4182, 59926, 64086], [113, 4273, 60017, 64177]],
      [359428, 360993, 364420, 420897]⟩,
    ⟨2, 1, 1, 8,
      [[17, 1582, 5009, 61486], [9, 4169, 59913, 64073], [35, 4195, 59939, 64099], [126, 4286, 60030, 64190]],
      [359441, 361006, 364433, 420910]⟩,
    ⟨2, 1, 2, 9,
      [[30, 1595, 5022, 61499], [22, 4182, 59926, 64086], [61, 4221, 59965, 64125], [139, 4299, 60043, 64203]],
      [359454, 361019, 364446, 420923]⟩,
    ⟨2, 1, 3, 13,
      [[43, 1608, 5035, 61512], [74, 4234, 59978, 64138], [3332, 41505, 8324, 101409], [152, 4312, 60056, 64216]],
      [239690, 361032, 299594, 420936]⟩,
    ⟨2, 1, 4, 10,
      [[56, 1621, 5048, 61525], [82, 1647, 5074, 61551], [35, 4195, 59939, 64099], [87, 4247, 59991, 64151], [165, 4325, 60069, 64229]],
      [479288, 480853, 484280, 540757]⟩,
    ⟨2, 1, 5, 12,
      [[69, 1634, 5061, 61538], [95, 1660, 5087, 61564], [48, 4208, 59952, 64112], [100, 4260, 60004, 64164], [178, 4338, 60082, 64242]],
      [359519, 480866, 364511, 540770]⟩,
    ⟨2, 1, 6, 11,
      [[82, 1647, 5074, 61551], [61, 4221, 59965, 64125], [100, 4260, 60004, 64164], [165, 4325, 60069, 64229], [191, 4351, 60095, 64255]],
      [479314, 480879, 484306, 540783]⟩,
    ⟨2, 1, 7, 12,
      [[95, 1660, 5087, 61564], [74, 4234, 59978, 64138], [87, 4247, 59991, 64151], [178, 4338, 60082, 64242], [204, 4364, 60108, 64268]],
      [479327, 480892, 484319, 540796]⟩,
    ⟨3, 1, 0, 8,
      [[9, 4169, 59913, 64073], [250, 4410, 20224, 24384], [126, 4286, 60030, 64190], [217, 4377, 60121, 64281]],
      [359433, 363593, 419337, 423497]⟩,
    ⟨3, 1, 1, 9,
      [[22, 4182, 59926, 64086], [113, 4273, 60017, 64177], [139, 4299, 60043, 64203], [230, 4390, 60134, 64294]],
      [359446, 363606, 419350, 423510]⟩,
    ⟨3, 1, 2, 10,
      [[35, 4195, 59939, 64099], [126, 4286, 60030, 64190], [165, 4325, 60069, 64229], [243, 4403, 60147, 64307]],
      [359459, 363619, 419363, 423523]⟩,
    ⟨3, 1, 3, 14,
      [[48, 4208, 59952, 64112], [178, 4338, 60082, 64242], [39945, 44105, 99849, 104009], [256, 4416, 60160, 64320]],
      [359472, 363632, 419376, 423536]⟩,
    ⟨3, 1, 4, 11,
      [[61, 4221, 59965, 64125], [87, 4247, 59991, 64151], [139, 4299, 60043, 64203], [191, 4351, 60095, 64255], [269, 4429, 60173, 64333]],
      [479293, 483453, 539197, 543357]⟩,
    ⟨3, 1, 5, 13,
      [[74, 4234, 59978, 64138], [100, 4260, 60004, 64164], [152, 4312, 60056, 64216], [204, 4364, 60108, 64268], [282, 4442, 60186, 64346]],
      [479306, 483466, 539210, 543370]⟩,
    ⟨3, 1, 6, 12,
      [[87, 4247, 59991, 64151], [165, 4325, 60069, 64229], [204, 4364, 60108, 64268], [269, 4429, 60173, 64333], [295, 4455, 60199, 64359]],
      [479319, 483479, 539223, 543383]⟩,
    ⟨3, 1, 7, 13,
      [[100, 4260, 60004, 64164], [178, 4338, 60082, 64242], [191, 4351, 60095, 64255], [282, 4442, 60186, 64346], [308, 4468, 60212, 64372]],
      [479332, 483492, 539236, 543396]⟩,
    ⟨4, 1, 0, 9,
      [[113, 4273, 60017, 64177], [354, 4514, 20328, 24488], [230, 4390, 60134, 64294], [321, 4481, 60225, 64385]],
      [359537, 363697, 419441, 423601]⟩,
    ⟨4, 1, 1, 10,
      [[126, 4286, 60030, 64190], [217, 4377, 60121, 64281], [243, 4403, 60147, 64307], [334, 4494, 60238, 64398]],
      [359550, 363710, 419454, 423614]⟩,
    ⟨4, 1, 2, 11,
      [[139, 4299, 60043, 64203], [230, 4390, 60134, 64294], [269, 4429, 60173, 64333], [347, 4507, 60251, 64411]],
      [359563, 363723, 419467, 423627]⟩,
    ⟨4, 1, 3, 15,
      [[152, 4312, 60056, 64216], [282, 4442, 60186, 64346], [40049, 44209, 99953, 104113], [360, 4520, 60264, 64424]],
      [359576, 363736, 419480, 423640]⟩,
    ⟨4, 1, 4, 12,
      [[165, 4325, 60069, 64229], [191, 4351, 60095, 64255], [243, 4403, 60147, 64307], [295, 4455, 60199, 64359], [373, 4533, 60277, 64437]],
      [479397, 483557, 539301, 543461]⟩,
    ⟨4, 1, 5, 14,
      [[178, 4338, 60082, 64242], [204, 4364, 60108, 64268], [256, 4416, 60160, 64320], [308, 4468, 60212, 64372], [386, 4546, 60290, 64450]],
      [479410, 483570, 539314, 543474]⟩,
    ⟨4, 1, 6, 13,
      [[191, 4351, 60095, 64255], [269, 4429, 60173, 64333], [308, 4468, 60212, 64372], [373, 4533, 60277, 64437], [399, 4559, 60303, 64463]],
      [479423, 483583, 539327, 543487]⟩,
    ⟨4, 1, 7, 14,
      [[204, 4364, 60108, 64268], [282, 4442, 60186, 64346], [295, 4455, 60199, 64359], [386, 4546, 60290, 64450], [412, 4572, 60316, 64476]],
      [479436, 483596, 539340, 543500]⟩,
    ⟨5, 1, 0, 10,
      [[217, 4377, 60121, 64281], [458, 4618, 20432, 24592], [334, 4494, 60238, 64398], [425, 4585, 60329, 64489]],
      [359641, 363801, 419545, 423705]⟩,
    ⟨5, 1, 1, 11,
      [[230, 4390, 60134, 64294], [321, 4481, 60225, 64385], [347, 4507, 60251, 64411], [438, 4598, 60342, 64502]],
      [359654, 363814, 419558, 423718]⟩,
    ⟨5, 1, 2, 12,
      [[243, 4403, 60147, 64307], [334, 4494, 60238, 64398], [373, 4533, 60277, 64437], [451, 4611, 60355, 64515]],
      [359667, 363827, 419571, 423731]⟩,
    ⟨5, 1, 3, 16,
      [[256, 4416, 60160, 64320], [386, 4546, 60290, 64450], [40153, 44313, 100057, 104217], [464, 4624, 60368, 64528]],
      [359680, 363840, 419584, 423744]⟩,
    ⟨5, 1, 4, 13,
      [[269, 4429, 60173, 64333], [295, 4455, 60199, 64359], [347, 4507, 60251, 64411], [399, 4559, 60303, 64463], [477, 4637, 60381, 64541]],
      [479501, 483661, 539405, 543565]⟩,
    ⟨5, 1, 5, 15,
      [[282, 4442, 60186, 64346], [308, 4468, 60212, 64372], [360, 4520, 60264, 64424], [412, 4572, 60316, 64476], [490, 4650, 60394, 64554]],
      [479514, 483674, 539418, 543578]⟩,
    ⟨5, 1, 6, 14,
      [[295, 4455, 60199, 64359], [373, 4533, 60277, 64437], [412, 4572, 60316, 64476], [477, 4637, 60381, 64541], [503, 4663, 60407, 64567]],
      [479527, 483687, 539431, 543591]⟩,
    ⟨5, 1, 7, 15,
      [[308, 4468, 60212, 64372], [386, 4546, 60290, 64450], [399, 4559, 60303, 64463], [490, 4650, 60394, 64554], [516, 4676, 60420, 64580]],
      [479540, 483700, 539444, 543604]⟩,
    ⟨6, 1, 0, 11,
      [[321, 4481, 60225, 64385], [562, 4722, 20536, 24696], [438, 4598, 60342, 64502], [529, 4689, 60433, 64593]],
      [359745, 363905, 419649, 423809]⟩,
    ⟨6, 1, 1, 12,
      [[334, 4494, 60238, 64398], [425, 4585, 60329, 64489], [451, 4611, 60355, 64515], [542, 4702, 60446, 64606]],
      [359758, 363918, 419662, 423822]⟩,
    ⟨6, 1, 2, 13,
      [[347, 4507, 60251, 64411], [438, 4598, 60342, 64502], [477, 4637, 60381, 64541], [555, 4715, 60459, 64619]],
      [359771, 363931, 419675, 423835]⟩,
    ⟨6, 1, 3, 17,
      [[360, 4520, 60264, 64424], [490, 4650, 60394, 64554], [40257, 44417, 100161, 104321], [568, 4728, 60472, 64632]],
      [359784, 363944, 419688, 423848]⟩,
    ⟨6, 1, 4, 14,
      [[373, 4533, 60277, 64437], [399, 4559, 60303, 64463], [451, 4611, 60355, 64515], [503, 4663, 60407, 64567], [581, 4741, 60485, 64645]],
      [479605, 483765, 539509, 543669]⟩,
    ⟨6, 1, 5, 16,
      [[386, 4546, 60290, 64450], [412, 4572, 60316, 64476], [464, 4624, 60368, 64528], [516, 4676, 60420, 64580], [594, 4754, 60498, 64658]],
      [479618, 483778, 539522, 543682]⟩,
    ⟨6, 1, 6, 15,
      [[399, 4559, 60303, 64463], [477, 4637, 60381, 64541], [516, 4676, 60420, 64580], [581, 4741, 60485, 64645], [607, 4767, 60511, 64671]],
      [479631, 483791, 539535, 543695]⟩,
    ⟨6, 1, 7, 16,
      [[412, 4572, 60316, 64476], [490, 4650, 60394, 64554], [503, 4663, 60407, 64567], [594, 4754, 60498, 64658], [620, 4780, 60524, 64684]],
      [479644, 483804, 539548, 543708]⟩,
    ⟨7, 1, 0, 12,
      [[425, 4585, 60329, 64489], [666, 4826, 20640, 24800], [542, 4702, 60446, 64606], [633, 4793, 60537, 64697]],
      [359849, 364009, 419753, 423913]⟩,
    ⟨7, 1, 1, 13,
      [[438, 4598, 60342, 64502], [529, 4689, 60433, 64593], [555, 4715, 60459, 64619], [646, 4806, 60550, 64710]],
      [359862, 364022, 419766, 423926]⟩,
    ⟨7, 1, 2, 14,
      [[451, 4611, 60355, 64515], [542, 4702, 60446, 64606], [581, 4741, 60485, 64645], [659, 4819, 60563, 64723]],
      [359875, 364035, 419779, 423939]⟩,
    ⟨7, 1, 3, 18,
      [[464, 4624, 60368, 64528], [594, 4754, 60498, 64658], [40361, 44521, 100265, 104425], [672, 4832, 60576, 64736]],
      [359888, 364048, 419792, 423952]⟩,
    ⟨7, 1, 4, 15,
      [[477, 4637, 60381, 64541], [503, 4663, 60407, 64567], [555, 4715, 60459, 64619], [607, 4767, 60511, 64671], [685, 4845, 60589, 64749]],
      [479709, 483869, 539613, 543773]⟩,
    ⟨7, 1, 5, 17,
      [[490, 4650, 60394, 64554], [516, 4676, 60420, 64580], [568, 4728, 60472, 64632], [620, 4780, 60524, 64684], [698, 4858, 60602, 64762]],
      [479722, 483882, 539626, 543786]⟩,
    ⟨7, 1, 6, 16,
      [[503, 4663, 60407, 64567], [581, 4741, 60485, 64645], [620, 4780, 60524, 64684], [685, 4845, 60589, 64749], [711, 4871, 60615, 64775]],
      [479735, 483895, 539639, 543799]⟩,
    ⟨7, 1, 7, 17,
      [[516, 4676, 60420, 64580], [594, 4754, 60498, 64658], [607, 4767, 60511, 64671], [698, 4858, 60602, 64762], [724, 4884, 60628, 64788]],
      [479748, 483908, 539652, 543812]⟩,
    ⟨8, 1, 0, 13,
      [[529, 4689, 60433, 64593], [770, 4930, 20744, 24904], [646, 4806, 60550, 64710], [737, 4897, 60641, 64801]],
      [359953, 364113, 419857, 424017]⟩,
    ⟨8, 1, 1, 14,
      [[542, 4702, 60446, 64606], [633, 4793, 60537, 64697], [659, 4819, 60563, 64723], [750, 4910, 60654, 64814]],
      [359966, 364126, 419870, 424030]⟩,
    ⟨8, 1, 2, 15,
      [[555, 4715, 60459, 64619], [646, 4806, 60550, 64710], [685, 4845, 60589, 64749], [763, 4923, 60667, 64827]],
      [359979, 364139, 419883, 424043]⟩,
    ⟨8, 1, 3, 19,
      [[568, 4728, 60472, 64632], [698, 4858, 60602, 64762], [40465, 44625, 100369, 104529], [776, 4936, 60680, 64840]],
      [359992, 364152, 419896, 424056]⟩,
    ⟨8, 1, 4, 16,
      [[581, 4741, 60485, 64645], [607, 4767, 60511, 64671], [659, 4819, 60563, 64723], [711, 4871, 60615, 64775], [789, 4949, 60693, 64853]],
      [479813, 483973, 539717, 543877]⟩,
    ⟨8, 1, 5, 18,
      [[594, 4754, 60498, 64658], [620, 4780, 60524, 64684], [672, 4832, 60576, 64736], [724, 4884, 60628, 64788], [802, 4962, 60706, 64866]],
      [479826, 483986, 539730, 543890]⟩,
    ⟨8, 1, 6, 17,
      [[607, 4767, 60511, 64671], [685, 4845, 60589, 64749], [724, 4884, 60628, 64788], [789, 4949, 60693, 64853], [815, 4975, 60719, 64879]],
      [479839, 483999, 539743, 543903]⟩,
    ⟨8, 1, 7, 18,
      [[620, 4780, 60524, 64684], [698, 4858, 60602, 64762], [711, 4871, 60615, 64775], [802, 4962, 60706, 64866], [828, 4988, 60732, 64892]],
      [479852, 484012, 539756, 543916]⟩,
    ⟨9, 1, 0, 14,
      [[633, 4793, 60537, 64697], [3370, 7530, 23344, 27504], [750, 4910, 60654, 64814], [3337, 7497, 63241, 67401]],
      [360057, 364217, 419961, 424121]⟩,
    ⟨9, 1, 1, 15,
      [[646, 4806, 60550, 64710], [737, 4897, 60641, 64801], [763, 4923, 60667, 64827], [3350, 7510, 63254, 67414]],
      [360070, 364230, 419974, 424134]⟩,
    ⟨9, 1, 2, 16,
      [[659, 4819, 60563, 64723], [750, 4910, 60654, 64814], [789, 4949, 60693, 64853], [3363, 7523, 63267, 67427]],
      [360083, 364243, 419987, 424147]⟩,
    ⟨9, 1, 3, 20,
      [[672, 4832, 60576, 64736], [802, 4962, 60706, 64866], [40569, 44729, 100473, 104633], [3376, 7536, 63280, 67440]],
      [360096, 364256, 420000, 424160]⟩,
    ⟨9, 1, 4, 17,
      [[685, 4845, 60589, 64749], [711, 4871, 60615, 64775], [763, 4923, 60667, 64827], [815, 4975, 60719, 64879], [3389, 7549, 63293, 67453]],
      [479917, 484077, 539821, 543981]⟩,
    ⟨9, 1, 5, 19,
      [[698, 4858, 60602, 64762], [724, 4884, 60628, 64788], [776, 4936, 60680, 64840], [828, 4988, 60732, 64892], [3402, 7562, 63306, 67466]],
      [479930, 484090, 539834, 543994]⟩,
    ⟨9, 1, 6, 18,
      [[711, 4871, 60615, 64775], [789, 4949, 60693, 64853], [828, 4988, 60732, 64892], [3389, 7549, 63293, 67453], [3415, 7575, 63319, 67479]],
      [479943, 484103, 539847, 544007]⟩,
    ⟨9, 1, 7, 19,
      [[724, 4884, 60628, 64788], [802, 4962, 60706, 64866], [815, 4975, 60719, 64879], [3402, 7562, 63306, 67466], [3428, 7588, 63332, 67492]],
      [479956, 484116, 539860, 544020]⟩]⟩,
  ⟨2, 1, 1, -1, 1, [(1, 1, 1), (-1, 1, 1)], 1, 1, 1, 2, -1, 1, 1, 2,
   [⟨0, 1, 0, 6,
      [[5, 946, 4997, 60850], [39, 875, 1708, 20953], [23, 4183, 59927, 64087], [4, 4164, 20082, 24242]],
      [239655, 240491, 241324, 260569]⟩,
    ⟨0, 1, 1, 7,
      [[18, 959, 5010, 60863], [10, 4170, 59914, 64074], [36, 4196, 59940, 64100], [17, 4177, 20095, 24255]],
      [239626, 243786, 299530, 303690]⟩,
    ⟨0, 1, 2, 8,
      [[31, 972, 5023, 60876], [23, 4183, 59927, 64087], [62, 4222, 59966, 64126], [30, 4190, 20108, 24268]],
      [239639, 243799, 299543, 303703]⟩,
    ⟨0, 1, 3, 13,
      [[44, 985, 5036, 60889], [75, 4235, 59979, 64139], [114, 4274, 60018, 64178], [43, 4203, 20121, 24281]],
      [239691, 243851, 299595, 303755]⟩,
    ⟨0, 1, 4, 9,
      [[57, 998, 5049, 60902], [83, 1024, 5075, 60928], [36, 4196, 59940, 64100], [88, 4248, 59992, 64152], [56, 4216, 20134, 24294]],
      [239652, 243812, 299556, 303716]⟩,
    ⟨0, 1, 5, 12,
      [[70, 1011, 5062, 60915], [96, 1037, 5088, 60941], [49, 4209, 59953, 64113], [101, 4261, 60005, 64165], [69, 4229, 20147, 24307]],
      [359520, 360461, 364512, 420365]⟩,
    ⟨0, 1, 6, 10,
      [[83, 1024, 5075, 60928], [62, 4222, 59966, 64126], [101, 4261, 60005, 64165], [56, 4216, 20134, 24294], [82, 4242, 20160, 24320]],
      [359486, 363646, 419390, 423550]⟩,
    ⟨0, 1, 7, 11,
      [[96, 1037, 5088, 60941], [75, 4235, 59979, 64139], [88, 4248, 59992, 64152], [69, 4229, 20147, 24307], [95, 4255, 20173, 24333]],
      [239704, 243864, 299608, 303768]⟩,
    ⟨0, 2, 0, 14,
      [[39946, 44106, 99850, 104010], [49, 4209, 59953, 64113], [127, 4287, 60031, 64191], [3338, 7498, 63242, 67402]],
      [239665, 243825, 299569, 303729]⟩,
    ⟨0, 2, 1, 15,
      [[39959, 44119, 99863, 104023], [114, 4274, 60018, 64178], [140, 4300, 60044, 64204], [3351, 7511, 63255, 67415]],
      [239730, 243890, 299634, 303794]⟩,
    ⟨0, 2, 2, 16,
      [[39972, 44132, 99876, 104036], [127, 4287, 60031, 64191], [166, 4326, 60070, 64230], [3364, 7524, 63268, 67428]],
      [239743, 243903, 299647, 303807]⟩,
    ⟨0, 2, 3, 21,
      [[39985, 44145, 99889, 104049], [179, 4339, 60083, 64243], [43274, 47434, 103178, 107338], [3377, 7537, 63281, 67441]],
      [239795, 243955, 299699, 303859]⟩,
    ⟨0, 2, 4, 17,
      [[39998, 44158, 99902, 104062], [40024, 44184, 99928, 104088], [140, 4300, 60044, 64204], [192, 4352, 60096, 64256], [3390, 7550, 63294, 67454]],
      [239756, 243916, 299660, 303820]⟩,
    ⟨0, 2, 5, 20,
      [[40011, 44171, 99915, 104075], [40037, 44197, 99941, 104101], [153, 4313, 60057, 64217], [205, 4365, 60109, 64269], [3403, 7563, 63307, 67467]],
      [399461, 403621, 459365, 463525]⟩,
    ⟨0, 2, 6, 18,
      [[40024, 44184, 99928, 104088], [166, 4326, 60070, 64230], [205, 4365, 60109, 64269], [3390, 7550, 63294, 67454], [3416, 7576, 63320, 67480]],
      [359590, 363750, 419494, 423654]⟩,
    ⟨0, 2, 7, 19,
      [[40037, 44197, 99941, 104101], [179, 4339, 60083, 64243], [192, 4352, 60096, 64256], [3403, 7563, 63307, 67467], [3429, 7589, 63333, 67493]],
      [239808, 243968, 299712, 303872]⟩]⟩,
  ⟨2, -1, 1, -8, 0, [(0, 8, 1), (-1, -1, 1)], 0, 8, 1, 8, -1, -1, 1, 8,
   [⟨-9, 1, 0, 14,
      [[40675, 44835, 100579, 104739], [3373, 41546, 8365, 101450], [24, 4184, 59928, 64088], [115, 4275, 60019, 64179]],
      [242989, 281162, 247981, 341066]⟩,
    ⟨-9, 1, 1, 15,
      [[40688, 44848, 100592, 104752], [11, 4171, 59915, 64075], [37, 4197, 59941, 64101], [128, 4288, 60032, 64192]],
      [239627, 243787, 299531, 303691]⟩,
    ⟨-9, 1, 2, 16,
      [[40701, 44861, 100605, 104765], [24, 4184, 59928, 64088], [63, 4223, 59967, 64127], [141, 4301, 60045, 64205]],
      [239640, 243800, 299544, 303704]⟩,
    ⟨-9, 1, 3, 20,
      [[40714, 44874, 100618, 104778], [76, 4236, 59980, 64140], [3443, 7603, 63347, 67507], [154, 4314, 60058, 64218]],
      [239692, 243852, 299596, 303756]⟩,
    ⟨-9, 1, 4, 17,
      [[40727, 44887, 100631, 104791], [40753, 44913, 100657, 104817], [37, 4197, 59941, 64101], [89, 4249, 59993, 64153], [167, 4327, 60071, 64231]],
      [239653, 243813, 299557, 303717]⟩,
    ⟨-9, 1, 5, 19,
      [[40740, 44900, 100644, 104804], [40766, 44926, 100670, 104830], [50, 4210, 59954, 64114], [102, 4262, 60006, 64166], [180, 4340, 60084, 64244]],
      [119910, 124070, 179814, 183974]⟩,
    ⟨-9, 1, 6, 17,
      [[40753, 44913, 100657, 104817], [63, 4223, 59967, 64127], [102, 4262, 60006, 64166], [167, 4327, 60071, 64231], [193, 4353, 60097, 64257]],
      [119975, 124135, 179879, 184039]⟩,
    ⟨-9, 1, 7, 18,
      [[40766, 44926, 100670, 104830], [76, 4236, 59980, 64140], [89, 4249, 59993, 64153], [180, 4340, 60084, 64244], [206, 4366, 60110, 64270]],
      [239705, 243865, 299609, 303769]⟩,
    ⟨-8, 1, 0, 13,
      [[11, 4171, 59915, 64075], [773, 882, 5765, 60786], [128, 4288, 60032, 64192], [219, 4379, 60123, 64283]],
      [240389, 240498, 245381, 300402]⟩,
    ⟨-8, 1, 1, 14,
      [[24, 4184, 59928, 64088], [115, 4275, 60019, 64179], [141, 4301, 60045, 64205], [232, 4392, 60136, 64296]],
      [239731, 243891, 299635, 303795]⟩,
    ⟨-8, 1, 2, 15,
      [[37, 4197, 59941, 64101], [128, 4288, 60032, 64192], [167, 4327, 60071, 64231], [245, 4405, 60149, 64309]],
      [239744, 243904, 299648, 303808]⟩,
    ⟨-8, 1, 3, 19,
      [[50, 4210, 59954, 64114], [180, 4340, 60084, 64244], [3547, 7707, 63451, 67611], [258, 4418, 60162, 64322]],
      [239796, 243956, 299700, 303860]⟩,
    ⟨-8, 1, 4, 16,
      [[63, 4223, 59967, 64127], [89, 4249, 59993, 64153], [141, 4301, 60045, 64205], [193, 4353, 60097, 64257], [271, 4431, 60175, 64335]],
      [239757, 243917, 299661, 303821]⟩,
    ⟨-8, 1, 5, 18,
      [[76, 4236, 59980, 64140], [102, 4262, 60006, 64166], [154, 4314, 60058, 64218], [206, 4366, 60110, 64270], [284, 4444, 60188, 64348]],
      [120014, 124174, 179918, 184078]⟩,
    ⟨-8, 1, 6, 16,
      [[89, 4249, 59993, 64153], [167, 4327, 60071, 64231], [206, 4366, 60110, 64270], [271, 4431, 60175, 64335], [297, 4457, 60201, 64361]],
      [120079, 124239, 179983, 184143]⟩,
    ⟨-8, 1, 7, 17,
      [[102, 4262, 60006, 64166], [180, 4340, 60084, 64244], [193, 4353, 60097, 64257], [284, 4444, 60188, 64348], [310, 4470, 60214, 64374]],
      [239809, 243969, 299713, 303873]⟩,
    ⟨-7, 1, 0, 12,
      [[115, 4275, 60019, 64179], [669, 986, 5661, 60890], [232, 4392, 60136, 64296], [323, 4483, 60227, 64387]],
      [240285, 240602, 245277, 300506]⟩,
    ⟨-7, 1, 1, 13,
      [[128, 4288, 60032, 64192], [219, 4379, 60123, 64283], [245, 4405, 60149, 64309], [336, 4496, 60240, 64400]],
      [239835, 243995, 299739, 303899]⟩,
    ⟨-7, 1, 2, 14,
      [[141, 4301, 60045, 64205], [232, 4392, 60136, 64296], [271, 4431, 60175, 64335], [349, 4509, 60253, 64413]],
      [239848, 244008, 299752, 303912]⟩,
    ⟨-7, 1, 3, 18,
      [[154, 4314, 60058, 64218], [284, 4444, 60188, 64348], [3651, 7811, 63555, 67715], [362, 4522, 60266, 64426]],
      [239900, 244060, 299804, 303964]⟩,
    ⟨-7, 1, 4, 15,
      [[167, 4327, 60071, 64231], [193, 4353, 60097, 64257], [245, 4405, 60149, 64309], [297, 4457, 60201, 64361], [375, 4535, 60279, 64439]],
      [239861, 244021, 299765, 303925]⟩,
    ⟨-7, 1, 5, 17,
      [[180, 4340, 60084, 64244], [206, 4366, 60110, 64270], [258, 4418, 60162, 64322], [310, 4470, 60214, 64374], [388, 4548, 60292, 64452]],
      [120118, 124278, 180022, 184182]⟩,
    ⟨-7, 1, 6, 15,
      [[193, 4353, 60097, 64257], [271, 4431, 60175, 64335], [310, 4470, 60214, 64374], [375, 4535, 60279, 64439], [401, 4561, 60305, 64465]],
      [120183, 124343, 180087, 184247]⟩,
    ⟨-7, 1, 7, 16,
      [[206, 4366, 60110, 64270], [284, 4444, 60188, 64348], [297, 4457, 60201, 64361], [388, 4548, 60292, 64452], [414, 4574, 60318, 64478]],
      [239913, 244073, 299817, 303977]⟩,
    ⟨-6, 1, 0, 11,
      [[219, 4379, 60123, 64283], [565, 1090, 5557, 60994], [336, 4496, 60240, 64400], [427, 4587, 60331, 64491]],
      [240181, 240706, 245173, 300610]⟩,
    ⟨-6, 1, 1, 12,
      [[232, 4392, 60136, 64296], [323, 4483, 60227, 64387], [349, 4509, 60253, 64413], [440, 4600, 60344, 64504]],
      [239939, 244099, 299843, 304003]⟩,
    ⟨-6, 1, 2, 13,
      [[245, 4405, 60149, 64309], [336, 4496, 60240, 64400], [375, 4535, 60279, 64439], [453, 4613, 60357, 64517]],
      [239952, 244112, 299856, 304016]⟩,
    ⟨-6, 1, 3, 17,
      [[258, 4418, 60162, 64322], [388, 4548, 60292, 64452], [3755, 7915, 63659, 67819], [466, 4626, 60370, 64530]],
      [240004, 244164, 299908, 304068]⟩,
    ⟨-6, 1, 4, 14,
      [[271, 4431, 60175, 64335], [297, 4457, 60201, 64361], [349, 4509, 60253, 64413], [401, 4561, 60305, 64465], [479, 4639, 60383, 64543]],
      [239965, 244125, 299869, 304029]⟩,
    ⟨-6, 1, 5, 16,
      [[284, 4444, 60188, 64348], [310, 4470, 60214, 64374], [362, 4522, 60266, 64426], [414, 4574, 60318, 64478], [492, 4652, 60396, 64556]],
      [120222, 124382, 180126, 184286]⟩,
    ⟨-6, 1, 6, 14,
      [[297, 4457, 60201, 64361], [375, 4535, 60279, 64439], [414, 4574, 60318, 64478], [479, 4639, 60383, 64543], [505, 4665, 60409, 64569]],
      [120287, 124447, 180191, 184351]⟩,
    ⟨-6, 1, 7, 15,
      [[310, 4470, 60214, 64374], [388, 4548, 60292, 64452], [401, 4561, 60305, 64465], [492, 4652, 60396, 64556], [518, 4678, 60422, 64582]],
      [240017, 244177, 299921, 304081]⟩,
    ⟨-5, 1, 0, 10,
      [[323, 4483, 60227, 64387], [461, 1194, 5453, 61098], [440, 4600, 60344, 64504], [531, 4691, 60435, 64595]],
      [240077, 240810, 245069, 300714]⟩,
    ⟨-5, 1, 1, 11,
      [[336, 4496, 60240, 64400], [427, 4587, 60331, 64491], [453, 4613, 60357, 64517], [544, 4704, 60448, 64608]],
      [240043, 244203, 299947, 304107]⟩,
    ⟨-5, 1, 2, 12,
      [[349, 4509, 60253, 64413], [440, 4600, 60344, 64504], [479, 4639, 60383, 64543], [557, 4717, 60461, 64621]],
      [240056, 244216, 299960, 304120]⟩,
    ⟨-5, 1, 3, 16,
      [[362, 4522, 60266, 64426], [492, 4652, 60396, 64556], [3859, 8019, 63763, 67923], [570, 4730, 60474, 64634]],
      [240108, 244268, 300012, 304172]⟩,
    ⟨-5, 1, 4, 13,
      [[375, 4535, 60279, 64439], [401, 4561, 60305, 64465], [453, 4613, 60357, 64517], [505, 4665, 60409, 64569], [583, 4743, 60487, 64647]],
      [240069, 244229, 299973, 304133]⟩,
    ⟨-5, 1, 5, 15,
      [[388, 4548, 60292, 64452], [414, 4574, 60318, 64478], [466, 4626, 60370, 64530], [518, 4678, 60422, 64582], [596, 4756, 60500, 64660]],
      [120326, 124486, 180230, 184390]⟩,
    ⟨-5, 1, 6, 13,
      [[401, 4561, 60305, 64465], [479, 4639, 60383, 64543], [518, 4678, 60422, 64582], [583, 4743, 60487, 64647], [609, 4769, 60513, 64673]],
      [120391, 124551, 180295, 184455]⟩,
    ⟨-5, 1, 7, 14,
      [[414, 4574, 60318, 64478], [492, 4652, 60396, 64556], [505, 4665, 60409, 64569], [596, 4756, 60500, 64660], [622, 4782, 60526, 64686]],
      [240121, 244281, 300025, 304185]⟩,
    ⟨-4, 1, 0, 9,
      [[427, 4587, 60331, 64491], [357, 1298, 5349, 61202], [544, 4704, 60448, 64608], [635, 4795, 60539, 64699]],
      [239973, 240914, 244965, 300818]⟩,
    ⟨-4, 1, 1, 10,
      [[440, 4600, 60344, 64504], [531, 4691, 60435, 64595], [557, 4717, 60461, 64621], [648, 4808, 60552, 64712]],
      [240147, 244307, 300051, 304211]⟩,
    ⟨-4, 1, 2, 11,
      [[453, 4613, 60357, 64517], [544, 4704, 60448, 64608], [583, 4743, 60487, 64647], [661, 4821, 60565, 64725]],
      [240160, 244320, 300064, 304224]⟩,
    ⟨-4, 1, 3, 15,
      [[466, 4626, 60370, 64530], [596, 4756, 60500, 64660], [3963, 8123, 63867, 68027], [674, 4834, 60578, 64738]],
      [240212, 244372, 300116, 304276]⟩,
    ⟨-4, 1, 4, 12,
      [[479, 4639, 60383, 64543], [505, 4665, 60409, 64569], [557, 4717, 60461, 64621], [609, 4769, 60513, 64673], [687, 4847, 60591, 64751]],
      [240173, 244333, 300077, 304237]⟩,
    ⟨-4, 1, 5, 14,
      [[492, 4652, 60396, 64556], [518, 4678, 60422, 64582], [570, 4730, 60474, 64634], [622, 4782, 60526, 64686], [700, 4860, 60604, 64764]],
      [120430, 124590, 180334, 184494]⟩,
    ⟨-4, 1, 6, 12,
      [[505, 4665, 60409, 64569], [583, 4743, 60487, 64647], [622, 4782, 60526, 64686], [687, 4847, 60591, 64751], [713, 4873, 60617, 64777]],
      [120495, 124655, 180399, 184559]⟩,
    ⟨-4, 1, 7, 13,
      [[518, 4678, 60422, 64582], [596, 4756, 60500, 64660], [609, 4769, 60513, 64673], [700, 4860, 60604, 64764], [726, 4886, 60630, 64790]],
      [240225, 244385, 300129, 304289]⟩,
    ⟨-3, 1, 0, 8,
      [[531, 4691, 60435, 64595], [253, 1402, 5245, 61306], [648, 4808, 60552, 64712], [739, 4899, 60643, 64803]],
      [239869, 241018, 244861, 300922]⟩,
    ⟨-3, 1, 1, 9,
      [[544, 4704, 60448, 64608], [635, 4795, 60539, 64699], [661, 4821, 60565, 64725], [752, 4912, 60656, 64816]],
      [240251, 244411, 300155, 304315]⟩,
    ⟨-3, 1, 2, 10,
      [[557, 4717, 60461, 64621], [648, 4808, 60552, 64712], [687, 4847, 60591, 64751], [765, 4925, 60669, 64829]],
      [240264, 244424, 300168, 304328]⟩,
    ⟨-3, 1, 3, 14,
      [[570, 4730, 60474, 64634], [700, 4860, 60604, 64764], [4067, 8227, 63971, 68131], [778, 4938, 60682, 64842]],
      [240316, 244476, 300220, 304380]⟩,
    ⟨-3, 1, 4, 11,
      [[583, 4743, 60487, 64647], [609, 4769, 60513, 64673], [661, 4821, 60565, 64725], [713, 4873, 60617, 64777], [791, 4951, 60695, 64855]],
      [240277, 244437, 300181, 304341]⟩,
    ⟨-3, 1, 5, 13,
      [[596, 4756, 60500, 64660], [622, 4782, 60526, 64686], [674, 4834, 60578, 64738], [726, 4886, 60630, 64790], [804, 4964, 60708, 64868]],
      [120534, 124694, 180438, 184598]⟩,
    ⟨-3, 1, 6, 11,
      [[609, 4769, 60513, 64673], [687, 4847, 60591, 64751], [726, 4886, 60630, 64790], [791, 4951, 60695, 64855], [817, 4977, 60721, 64881]],
      [120599, 124759, 180503, 184663]⟩,
    ⟨-3, 1, 7, 12,
      [[622, 4782, 60526, 64686], [700, 4860, 60604, 64764], [713, 4873, 60617, 64777], [804, 4964, 60708, 64868], [830, 4990, 60734, 64894]],
      [240329, 244489, 300233, 304393]⟩,
    ⟨-2, 1, 0, 7,
      [[635, 4795, 60539, 64699], [149, 1506, 5141, 61410], [752, 4912, 60656, 64816], [5, 4165, 19979, 24139]],
      [239765, 241122, 244757, 301026]⟩,
    ⟨-2, 1, 1, 8,
      [[648, 4808, 60552, 64712], [739, 4899, 60643, 64803], [765, 4925, 60669, 64829], [18, 4178, 19992, 24152]],
      [240355, 244515, 300259, 304419]⟩,
    ⟨-2, 1, 2, 9,
      [[661, 4821, 60565, 64725], [752, 4912, 60656, 64816], [791, 4951, 60695, 64855], [31, 4191, 20005, 24165]],
      [240368, 244528, 300272, 304432]⟩,
    ⟨-2, 1, 3, 13,
      [[674, 4834, 60578, 64738], [804, 4964, 60708, 64868], [3333, 7493, 23307, 27467], [44, 4204, 20018, 24178]],
      [240420, 244580, 300324, 304484]⟩,
    ⟨-2, 1, 4, 10,
      [[687, 4847, 60591, 64751], [713, 4873, 60617, 64777], [765, 4925, 60669, 64829], [817, 4977, 60721, 64881], [57, 4217, 20031, 24191]],
      [240381, 244541, 300285, 304445]⟩,
    ⟨-2, 1, 5, 12,
      [[700, 4860, 60604, 64764], [726, 4886, 60630, 64790], [778, 4938, 60682, 64842], [830, 4990, 60734, 64894], [70, 4230, 20044, 24204]],
      [120638, 124798, 180542, 184702]⟩,
    ⟨-2, 1, 6, 10,
      [[713, 4873, 60617, 64777], [791, 4951, 60695, 64855], [830, 4990, 60734, 64894], [57, 4217, 20031, 24191], [83, 4243, 20057, 24217]],
      [119865, 124025, 139839, 143999]⟩,
    ⟨-2, 1, 7, 11,
      [[726, 4886, 60630, 64790], [804, 4964, 60708, 64868], [817, 4977, 60721, 64881], [70, 4230, 20044, 24204], [96, 4256, 20070, 24230]],
      [240433, 244593, 300337, 304497]⟩]⟩,
  ⟨2, -8, 0, -1, -1, [(-1, 1, 1), (0, -8, 1)], -1, 1, 1, 8, 0, -8, 1, 8,
   [⟨-9, -1, 0, 18,
      [[4068, 8228, 63972, 68132], [40091, 44251, 99995, 104155], [25, 4185, 59929, 64089], [116, 4276, 60020, 64180]],
      [119833, 123993, 179737, 183897]⟩,
    ⟨-9, -1, 1, 17,
      [[4081, 8241, 63985, 68145], [12, 4172, 59916, 64076], [38, 4198, 59942, 64102], [129, 4289, 60033, 64193]],
      [119846, 124006, 179750, 183910]⟩,
    ⟨-9, -1, 2, 16,
      [[4094, 8254, 63998, 68158], [25, 4185, 59929, 64089], [64, 4224, 59968, 64128], [142, 4302, 60046, 64206]],
      [239680, 243840, 299584, 303744]⟩,
    ⟨-9, -1, 3, 12,
      [[4107, 8267, 64011, 68171], [77, 4237, 59981, 64141], [3334, 7494, 24036, 28196], [155, 4315, 60059, 64219]],
      [123142, 127302, 143844, 148004]⟩,
    ⟨-9, -1, 4, 15,
      [[4120, 8280, 64024, 68184], [4146, 8306, 64050, 68210], [38, 4198, 59942, 64102], [90, 4250, 59994, 64154], [168, 4328, 60072, 64232]],
      [119898, 124058, 179802, 183962]⟩,
    ⟨-9, -1, 5, 13,
      [[4133, 8293, 64037, 68197], [4159, 8319, 64063, 68223], [51, 4211, 59955, 64115], [103, 4263, 60007, 64167], [181, 4341, 60085, 64245]],
      [119859, 124019, 179763, 183923]⟩,
    ⟨-9, -1, 6, 14,
      [[4146, 8306, 64050, 68210], [64, 4224, 59968, 64128], [103, 4263, 60007, 64167], [168, 4328, 60072, 64232], [194, 4354, 60098, 64258]],
      [239719, 243879, 299623, 303783]⟩,
    ⟨-9, -1, 7, 13,
      [[4159, 8319, 64063, 68223], [77, 4237, 59981, 64141], [90, 4250, 59994, 64154], [181, 4341, 60085, 64245], [207, 4367, 60111, 64271]],
      [119989, 124149, 179893, 184053]⟩,
    ⟨-8, -1, 0, 17,
      [[12, 4172, 59916, 64076], [40195, 44355, 100099, 104259], [129, 4289, 60033, 64193], [220, 4380, 60124, 64284]],
      [119937, 124097, 179841, 184001]⟩,
    ⟨-8, -1, 1, 16,
      [[25, 4185, 59929, 64089], [116, 4276, 60020, 64180], [142, 4302, 60046, 64206], [233, 4393, 60137, 64297]],
      [119950, 124110, 179854, 184014]⟩,
    ⟨-8, -1, 2, 15,
      [[38, 4198, 59942, 64102], [129, 4289, 60033, 64193], [168, 4328, 60072, 64232], [246, 4406, 60150, 64310]],
      [239784, 243944, 299688, 303848]⟩,
    ⟨-8, -1, 3, 11,
      [[51, 4211, 59955, 64115], [181, 4341, 60085, 64245], [734, 4894, 19980, 24140], [259, 4419, 60163, 64323]],
      [120542, 124702, 139788, 143948]⟩,
    ⟨-8, -1, 4, 14,
      [[64, 4224, 59968, 64128], [90, 4250, 59994, 64154], [142, 4302, 60046, 64206], [194, 4354, 60098, 64258], [272, 4432, 60176, 64336]],
      [120002, 124162, 179906, 184066]⟩,
    ⟨-8, -1, 5, 12,
      [[77, 4237, 59981, 64141], [103, 4263, 60007, 64167], [155, 4315, 60059, 64219], [207, 4367, 60111, 64271], [285, 4445, 60189, 64349]],
      [119963, 124123, 179867, 184027]⟩,
    ⟨-8, -1, 6, 13,
      [[90, 4250, 59994, 64154], [168, 4328, 60072, 64232], [207, 4367, 60111, 64271], [272, 4432, 60176, 64336], [298, 4458, 60202, 64362]],
      [239823, 243983, 299727, 303887]⟩,
    ⟨-8, -1, 7, 12,
      [[103, 4263, 60007, 64167], [181, 4341, 60085, 64245], [194, 4354, 60098, 64258], [285, 4445, 60189, 64349], [311, 4471, 60215, 64375]],
      [120093, 124253, 179997, 184157]⟩,
    ⟨-7, -1, 0, 16,
      [[116, 4276, 60020, 64180], [40299, 44459, 100203, 104363], [233, 4393, 60137, 64297], [324, 4484, 60228, 64388]],
      [120041, 124201, 179945, 184105]⟩,
    ⟨-7, -1, 1, 15,
      [[129, 4289, 60033, 64193], [220, 4380, 60124, 64284], [246, 4406, 60150, 64310], [337, 4497, 60241, 64401]],
      [120054, 124214, 179958, 184118]⟩,
    ⟨-7, -1, 2, 14,
      [[142, 4302, 60046, 64206], [233, 4393, 60137, 64297], [272, 4432, 60176, 64336], [350, 4510, 60254, 64414]],
      [239888, 244048, 299792, 303952]⟩,
    ⟨-7, -1, 3, 10,
      [[155, 4315, 60059, 64219], [285, 4445, 60189, 64349], [630, 4790, 20084, 24244], [363, 4523, 60267, 64427]],
      [120438, 124598, 139892, 144052]⟩,
    ⟨-7, -1, 4, 13,
      [[168, 4328, 60072, 64232], [194, 4354, 60098, 64258], [246, 4406, 60150, 64310], [298, 4458, 60202, 64362], [376, 4536, 60280, 64440]],
      [120106, 124266, 180010, 184170]⟩,
    ⟨-7, -1, 5, 11,
      [[181, 4341, 60085, 64245], [207, 4367, 60111, 64271], [259, 4419, 60163, 64323], [311, 4471, 60215, 64375], [389, 4549, 60293, 64453]],
      [120067, 124227, 179971, 184131]⟩,
    ⟨-7, -1, 6, 12,
      [[194, 4354, 60098, 64258], [272, 4432, 60176, 64336], [311, 4471, 60215, 64375], [376, 4536, 60280, 64440], [402, 4562, 60306, 64466]],
      [239927, 244087, 299831, 303991]⟩,
    ⟨-7, -1, 7, 11,
      [[207, 4367, 60111, 64271], [285, 4445, 60189, 64349], [298, 4458, 60202, 64362], [389, 4549, 60293, 64453], [415, 4575, 60319, 64479]],
      [120197, 124357, 180101, 184261]⟩,
    ⟨-6, -1, 0, 15,
      [[220, 4380, 60124, 64284], [40403, 44563, 100307, 104467], [337, 4497, 60241, 64401], [428, 4588, 60332, 64492]],
      [120145, 124305, 180049, 184209]⟩,
    ⟨-6, -1, 1, 14,
      [[233, 4393, 60137, 64297], [324, 4484, 60228, 64388], [350, 4510, 60254, 64414], [441, 4601, 60345, 64505]],
      [120158, 124318, 180062, 184222]⟩,
    ⟨-6, -1, 2, 13,
      [[246, 4406, 60150, 64310], [337, 4497, 60241, 64401], [376, 4536, 60280, 64440], [454, 4614, 60358, 64518]],
      [239992, 244152, 299896, 304056]⟩,
    ⟨-6, -1, 3, 9,
      [[259, 4419, 60163, 64323], [389, 4549, 60293, 64453], [526, 4686, 20188, 24348], [467, 4627, 60371, 64531]],
      [120334, 124494, 139996, 144156]⟩,
    ⟨-6, -1, 4, 12,
      [[272, 4432, 60176, 64336], [298, 4458, 60202, 64362], [350, 4510, 60254, 64414], [402, 4562, 60306, 64466], [480, 4640, 60384, 64544]],
      [120210, 124370, 180114, 184274]⟩,
    ⟨-6, -1, 5, 10,
      [[285, 4445, 60189, 64349], [311, 4471, 60215, 64375], [363, 4523, 60267, 64427], [415, 4575, 60319, 64479], [493, 4653, 60397, 64557]],
      [120171, 124331, 180075, 184235]⟩,
    ⟨-6, -1, 6, 11,
      [[298, 4458, 60202, 64362], [376, 4536, 60280, 64440], [415, 4575, 60319, 64479], [480, 4640, 60384, 64544], [506, 4666, 60410, 64570]],
      [240031, 244191, 299935, 304095]⟩,
    ⟨-6, -1, 7, 10,
      [[311, 4471, 60215, 64375], [389, 4549, 60293, 64453], [402, 4562, 60306, 64466], [493, 4653, 60397, 64557], [519, 4679, 60423, 64583]],
      [120301, 124461, 180205, 184365]⟩,
    ⟨-5, -1, 0, 14,
      [[324, 4484, 60228, 64388], [40507, 44667, 100411, 104571], [441, 4601, 60345, 64505], [532, 4692, 60436, 64596]],
      [120249, 124409, 180153, 184313]⟩,
    ⟨-5, -1, 1, 13,
      [[337, 4497, 60241, 64401], [428, 4588, 60332, 64492], [454, 4614, 60358, 64518], [545, 4705, 60449, 64609]],
      [120262, 124422, 180166, 184326]⟩,
    ⟨-5, -1, 2, 12,
      [[350, 4510, 60254, 64414], [441, 4601, 60345, 64505], [480, 4640, 60384, 64544], [558, 4718, 60462, 64622]],
      [240096, 244256, 300000, 304160]⟩,
    ⟨-5, -1, 3, 8,
      [[363, 4523, 60267, 64427], [493, 4653, 60397, 64557], [422, 4582, 20292, 24452], [571, 4731, 60475, 64635]],
      [120230, 124390, 140100, 144260]⟩,
    ⟨-5, -1, 4, 11,
      [[376, 4536, 60280, 64440], [402, 4562, 60306, 64466], [454, 4614, 60358, 64518], [506, 4666, 60410, 64570], [584, 4744, 60488, 64648]],
      [120314, 124474, 180218, 184378]⟩,
    ⟨-5, -1, 5, 9,
      [[389, 4549, 60293, 64453], [415, 4575, 60319, 64479], [467, 4627, 60371, 64531], [519, 4679, 60423, 64583], [597, 4757, 60501, 64661]],
      [120275, 124435, 180179, 184339]⟩,
    ⟨-5, -1, 6, 10,
      [[402, 4562, 60306, 64466], [480, 4640, 60384, 64544], [519, 4679, 60423, 64583], [584, 4744, 60488, 64648], [610, 4770, 60514, 64674]],
      [240135, 244295, 300039, 304199]⟩,
    ⟨-5, -1, 7, 9,
      [[415, 4575, 60319, 64479], [493, 4653, 60397, 64557], [506, 4666, 60410, 64570], [597, 4757, 60501, 64661], [623, 4783, 60527, 64687]],
      [120405, 124565, 180309, 184469]⟩,
    ⟨-4, -1, 0, 13,
      [[428, 4588, 60332, 64492], [40611, 44771, 100515, 104675], [545, 4705, 60449, 64609], [636, 4796, 60540, 64700]],
      [120353, 124513, 180257, 184417]⟩,
    ⟨-4, -1, 1, 12,
      [[441, 4601, 60345, 64505], [532, 4692, 60436, 64596], [558, 4718, 60462, 64622], [649, 4809, 60553, 64713]],
      [120366, 124526, 180270, 184430]⟩,
    ⟨-4, -1, 2, 11,
      [[454, 4614, 60358, 64518], [545, 4705, 60449, 64609], [584, 4744, 60488, 64648], [662, 4822, 60566, 64726]],
      [240200, 244360, 300104, 304264]⟩,
    ⟨-4, -1, 3, 7,
      [[467, 4627, 60371, 64531], [597, 4757, 60501, 64661], [318, 4478, 20396, 24556], [675, 4835, 60579, 64739]],
      [120126, 124286, 140204, 144364]⟩,
    ⟨-4, -1, 4, 10,
      [[480, 4640, 60384, 64544], [506, 4666, 60410, 64570], [558, 4718, 60462, 64622], [610, 4770, 60514, 64674], [688, 4848, 60592, 64752]],
      [120418, 124578, 180322, 184482]⟩,
    ⟨-4, -1, 5, 8,
      [[493, 4653, 60397, 64557], [519, 4679, 60423, 64583], [571, 4731, 60475, 64635], [623, 4783, 60527, 64687], [701, 4861, 60605, 64765]],
      [120379, 124539, 180283, 184443]⟩,
    ⟨-4, -1, 6, 9,
      [[506, 4666, 60410, 64570], [584, 4744, 60488, 64648], [623, 4783, 60527, 64687], [688, 4848, 60592, 64752], [714, 4874, 60618, 64778]],
      [240239, 244399, 300143, 304303]⟩,
    ⟨-4, -1, 7, 8,
      [[519, 4679, 60423, 64583], [597, 4757, 60501, 64661], [610, 4770, 60514, 64674], [701, 4861, 60605, 64765], [727, 4887, 60631, 64791]],
      [120509, 124669, 180413, 184573]⟩,
    ⟨-3, -1, 0, 12,
      [[532, 4692, 60436, 64596], [40715, 44875, 100619, 104779], [649, 4809, 60553, 64713], [740, 4900, 60644, 64804]],
      [120457, 124617, 180361, 184521]⟩,
    ⟨-3, -1, 1, 11,
      [[545, 4705, 60449, 64609], [636, 4796, 60540, 64700], [662, 4822, 60566, 64726], [753, 4913, 60657, 64817]],
      [120470, 124630, 180374, 184534]⟩,
    ⟨-3, -1, 2, 10,
      [[558, 4718, 60462, 64622], [649, 4809, 60553, 64713], [688, 4848, 60592, 64752], [766, 4926, 60670, 64830]],
      [240304, 244464, 300208, 304368]⟩,
    ⟨-3, -1, 3, 6,
      [[571, 4731, 60475, 64635], [701, 4861, 60605, 64765], [214, 4374, 20500, 24660], [779, 4939, 60683, 64843]],
      [120022, 124182, 140308, 144468]⟩,
    ⟨-3, -1, 4, 9,
      [[584, 4744, 60488, 64648], [610, 4770, 60514, 64674], [662, 4822, 60566, 64726], [714, 4874, 60618, 64778], [792, 4952, 60696, 64856]],
      [120522, 124682, 180426, 184586]⟩,
    ⟨-3, -1, 5, 7,
      [[597, 4757, 60501, 64661], [623, 4783, 60527, 64687], [675, 4835, 60579, 64739], [727, 4887, 60631, 64791], [805, 4965, 60709, 64869]],
      [120483, 124643, 180387, 184547]⟩,
    ⟨-3, -1, 6, 8,
      [[610, 4770, 60514, 64674], [688, 4848, 60592, 64752], [727, 4887, 60631, 64791], [792, 4952, 60696, 64856], [818, 4978, 60722, 64882]],
      [240343, 244503, 300247, 304407]⟩,
    ⟨-3, -1, 7, 7,
      [[623, 4783, 60527, 64687], [701, 4861, 60605, 64765], [714, 4874, 60618, 64778], [805, 4965, 60709, 64869], [831, 4991, 60735, 64895]],
      [120613, 124773, 180517, 184677]⟩,
    ⟨-2, -1, 0, 11,
      [[636, 4796, 60540, 64700], [3368, 40819, 8360, 100723], [753, 4913, 60657, 64817], [1, 844, 4993, 60748]],
      [120561, 124721, 180465, 184625]⟩,
    ⟨-2, -1, 1, 10,
      [[649, 4809, 60553, 64713], [740, 4900, 60644, 64804], [766, 4926, 60670, 64830], [14, 857, 5006, 60761]],
      [120574, 124734, 180478, 184638]⟩,
    ⟨-2, -1, 2, 9,
      [[662, 4822, 60566, 64726], [753, 4913, 60657, 64817], [792, 4952, 60696, 64856], [27, 870, 5019, 60774]],
      [240408, 244568, 300312, 304472]⟩,
    ⟨-2, -1, 3, 5,
      [[675, 4835, 60579, 64739], [805, 4965, 60709, 64869], [110, 4270, 20604, 24764], [40, 883, 5032, 60787]],
      [119918, 124078, 140412, 144572]⟩,
    ⟨-2, -1, 4, 8,
      [[688, 4848, 60592, 64752], [714, 4874, 60618, 64778], [766, 4926, 60670, 64830], [818, 4978, 60722, 64882], [53, 896, 5045, 60800]],
      [120626, 124786, 180530, 184690]⟩,
    ⟨-2, -1, 5, 6,
      [[701, 4861, 60605, 64765], [727, 4887, 60631, 64791], [779, 4939, 60683, 64843], [831, 4991, 60735, 64895], [66, 909, 5058, 60813]],
      [120587, 124747, 180491, 184651]⟩,
    ⟨-2, -1, 6, 7,
      [[714, 4874, 60618, 64778], [792, 4952, 60696, 64856], [831, 4991, 60735, 64895], [53, 896, 5045, 60800], [79, 922, 5071, 60826]],
      [240447, 244607, 300351, 304511]⟩,
    ⟨-2, -1, 7, 6,
      [[727, 4887, 60631, 64791], [805, 4965, 60709, 64869], [818, 4978, 60722, 64882], [66, 909, 5058, 60813], [92, 935, 5084, 60839]],
      [119874, 120717, 124866, 180621]⟩]⟩]

/-- A packed certificate entry: side bit, test index, coefficient. -/
def cc (n : ℕ) : Bool × ℕ × ℕ := (n % 2 == 1, n / 2 % 8, n / 16)

set_option maxRecDepth 100000 in
def certsData : List (List (List (Bool × ℕ × ℕ))) := [
  [[],[cc 16,cc 20,cc 21],[cc 18,cc 20,cc 21],[cc 18,cc 21],[cc 18,cc 22,cc 21],[cc 16,cc 22,cc 21],[cc 16,cc 21],[cc 16,cc 20,cc 17],[cc 132,cc 17],[cc 134,cc 19],[cc 16,cc 22,cc 19],[cc 134,cc 17],[cc 132,cc 19]],
  [[cc 16,cc 20,cc 37],[],[cc 18,cc 21],[cc 16,cc 20,cc 33],[cc 20,cc 21],[cc 16,cc 21],[cc 16,cc 20,cc 35],[cc 18,cc 19],[cc 20,cc 19],[cc 18,cc 17],[cc 16,cc 19],[cc 64,cc 68,cc 17],[cc 16,cc 17]],
  [[cc 16,cc 20,cc 35],[cc 16,cc 21],[],[cc 18,cc 20,cc 33],[cc 18,cc 21],[cc 20,cc 21],[cc 16,cc 20,cc 37],[cc 16,cc 17],[cc 18,cc 19],[cc 66,cc 68,cc 19],[cc 18,cc 17],[cc 16,cc 19],[cc 20,cc 17]],
  [[cc 20,cc 19],[cc 16,cc 20,cc 21],[cc 16,cc 20,cc 19],[],[cc 18,cc 20,cc 17],[cc 16,cc 20,cc 17],[cc 20,cc 21],[cc 16,cc 20,cc 17],[cc 128,cc 17],[cc 130,cc 19],[cc 18,cc 20,cc 19],[cc 130,cc 17],[cc 128,cc 19]],
  [[cc 16,cc 20,cc 39],[cc 20,cc 21],[cc 16,cc 21],[cc 16,cc 20,cc 35],[],[cc 18,cc 21],[cc 16,cc 20,cc 33],[cc 16,cc 19],[cc 64,cc 68,cc 17],[cc 16,cc 17],[cc 18,cc 19],[cc 20,cc 19],[cc 18,cc 17]],
  [[cc 16,cc 20,cc 33],[cc 18,cc 21],[cc 20,cc 21],[cc 16,cc 20,cc 37],[cc 16,cc 21],[],[cc 18,cc 20,cc 33],[cc 18,cc 17],[cc 16,cc 19],[cc 20,cc 17],[cc 16,cc 17],[cc 18,cc 19],[cc 66,cc 68,cc 19]],
  [[cc 20,cc 17],[cc 18,cc 20,cc 17],[cc 16,cc 20,cc 17],[cc 20,cc 21],[cc 16,cc 20,cc 21],[cc 16,cc 20,cc 19],[],[cc 18,cc 20,cc 19],[cc 130,cc 17],[cc 128,cc 19],[cc 16,cc 20,cc 17],[cc 128,cc 17],[cc 130,cc 19]],
  [[cc 16,cc 18,cc 37],[cc 18,cc 19],[cc 16,cc 17],[cc 16,cc 18,cc 33],[cc 16,cc 21],[cc 16,cc 19],[cc 16,cc 18,cc 35],[],[cc 16,cc 19],[cc 64,cc 66,cc 19],[cc 16,cc 17],[cc 64,cc 66,cc 17],[cc 18,cc 17]],
  [[cc 16,cc 133],[cc 18,cc 21],[cc 18,cc 19],[cc 16,cc 129],[cc 16,cc 66,cc 65],[cc 18,cc 17],[cc 16,cc 131],[cc 18,cc 17],[],[cc 16,cc 19],[cc 16,cc 66,cc 67],[cc 16,cc 17],[cc 16,cc 66,cc 65]],
  [[cc 18,cc 135],[cc 16,cc 19],[cc 64,cc 18,cc 67],[cc 18,cc 131],[cc 16,cc 17],[cc 16,cc 21],[cc 18,cc 129],[cc 64,cc 18,cc 65],[cc 18,cc 17],[],[cc 16,cc 19],[cc 64,cc 18,cc 67],[cc 16,cc 17]],
  [[cc 16,cc 18,cc 39],[cc 16,cc 21],[cc 16,cc 19],[cc 16,cc 18,cc 35],[cc 18,cc 19],[cc 16,cc 17],[cc 16,cc 18,cc 33],[cc 16,cc 17],[cc 64,cc 66,cc 17],[cc 18,cc 17],[],[cc 16,cc 19],[cc 64,cc 66,cc 19]],
  [[cc 16,cc 135],[cc 16,cc 66,cc 65],[cc 18,cc 17],[cc 16,cc 131],[cc 18,cc 21],[cc 18,cc 19],[cc 16,cc 129],[cc 16,cc 66,cc 67],[cc 16,cc 17],[cc 16,cc 66,cc 65],[cc 18,cc 17],[],[cc 16,cc 19]],
  [[cc 18,cc 133],[cc 16,cc 17],[cc 16,cc 21],[cc 18,cc 129],[cc 16,cc 19],[cc 64,cc 18,cc 67],[cc 18,cc 131],[cc 16,cc 19],[cc 64,cc 18,cc 67],[cc 16,cc 17],[cc 64,cc 18,cc 65],[cc 18,cc 17],[]]]

def cfg : GalCert.Cfg 8 := ⟨adj, (0, 0, 2), 8, regsData, certsData, 0, 2⟩

theorem hc : cfg.check = true := by decide +kernel

theorem hV : cfg.vbound 21 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

theorem hrec : ∀ k, (([(1, 7), (-2, 6), (1, 5), (1, 3), (-2, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

theorem hgfw : ∀ n < 21 + 2 * cfg.L, ((GalCert.csOfS [1, -2, 1, 0, 1, -2, 1] 0).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

theorem hsmall : ∀ n < 7, GalCert.conv a [1, -2, 1, 0, 1, -2, 1] n = ([1, 2, 2, -1, 2, 2, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P312943

open PowerSeries OMA.S_oeis_a312943 in
theorem OMA.solution : type_of% @OMA.S_oeis_a312943.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    have h := P312943.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    simp (disch := omega) only [Nat.reduceSubDiff, P312943.ha]
    linarith
  · have hD : ((X - 1)^2*(X^4 + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -2, 1, 0, 1, -2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^6 + 2*X^5 + 2*X^4 - X^3 + 2*X^2 + 2*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 2, 2, -1, 2, 2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from2 P312943.hc P312943.hV a P312943.ha _ _ 0 7 (by decide) (by decide) P312943.hgfw P312943.hsmall
