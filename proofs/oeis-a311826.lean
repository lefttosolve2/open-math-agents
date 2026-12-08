import OMAStatements.S_oeis_a311826
import Mathlib

/-!
Proof of the conjectured recurrence and generating function for A311826.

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

namespace P311826
open OMA.S_oeis_a311826

/-- A packed target code (mixed radix). -/
def tg (n : ℕ) : GalCert.Tgt := ⟨n % 29, n / 29 % 32, n / 928 % 2, n / 1856 % 2, n / 3712 % 3, n / 11136 % 2, n / 22272 % 2, n / 44544 % 3, n / 133632⟩
instance {n : ℕ} : OfNat GalCert.Tgt n := ⟨tg n⟩

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 16) := [
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨0, 0, 0, 5,
      [[99], [128], [205], [29]],
      [267363]⟩,
    ⟨0, 0, 1, 4,
      [[234], [0], [58], [116]],
      [133690]⟩,
    ⟨0, 0, 2, 3,
      [[99], [29], [145], [174]],
      [133806]⟩,
    ⟨0, 0, 3, 4,
      [[145], [261], [6], [64]],
      [133777]⟩,
    ⟨0, 0, 4, 4,
      [[321], [29], [145], [6]],
      [267409]⟩,
    ⟨0, 0, 5, 3,
      [[58], [87], [116], [290]],
      [290]⟩,
    ⟨0, 0, 6, 2,
      [[273], [58], [290], [377]],
      [377]⟩,
    ⟨0, 0, 7, 1,
      [[331], [232], [348], [8]],
      [267612]⟩,
    ⟨0, 0, 8, 2,
      [[203], [319], [435], [37]],
      [133835]⟩,
    ⟨0, 0, 9, 3,
      [[87], [290], [406], [180]],
      [267554]⟩,
    ⟨0, 0, 10, 2,
      [[145], [174], [261], [377], [406]],
      [134009]⟩,
    ⟨0, 0, 11, 3,
      [[232], [435], [124], [209], [354]],
      [133864]⟩,
    ⟨0, 0, 12, 0,
      [[331], [447], [203], [377]],
      [0]⟩,
    ⟨0, 0, 13, 1,
      [[174], [290], [348], [406]],
      [401244]⟩,
    ⟨0, 0, 14, 2,
      [[261], [290], [377], [435]],
      [401273]⟩,
    ⟨0, 0, 15, 3,
      [[232], [319], [406], [354]],
      [267496]⟩]⟩,
  ⟨1, 0, -1, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, -1, 2)], 0, -1, 2, 1, 0, 0, 0, 0,
   [⟨0, -2, 0, 17,
      [[3827, 8467], [3856, 8496], [3916, 8556], [30, 4670]],
      [271091, 275731]⟩,
    ⟨0, -2, 1, 17,
      [[3945, 8585], [1, 4641], [59, 4699], [117, 4757]],
      [133691, 138331]⟩,
    ⟨0, -2, 2, 16,
      [[3827, 8467], [30, 4670], [146, 4786], [175, 4815]],
      [146, 4786]⟩,
    ⟨0, -2, 3, 15,
      [[146, 4786], [262, 4902], [16, 942], [74, 1000]],
      [262, 4902]⟩,
    ⟨0, -2, 4, 16,
      [[4032, 8672], [30, 4670], [146, 4786], [16, 942]],
      [267410, 272050]⟩,
    ⟨0, -2, 5, 15,
      [[59, 4699], [88, 4728], [117, 4757], [291, 4931]],
      [291, 4931]⟩,
    ⟨0, -2, 6, 15,
      [[4001, 8641], [59, 4699], [291, 4931], [378, 5018]],
      [133923, 138563]⟩,
    ⟨0, -2, 7, 12,
      [[4059, 8699], [233, 4873], [349, 4989], [2, 929]],
      [267266, 268193]⟩,
    ⟨0, -2, 8, 12,
      [[204, 4844], [320, 4960], [436, 5076], [31, 958]],
      [320, 4960]⟩,
    ⟨0, -2, 9, 14,
      [[88, 4728], [291, 4931], [407, 5047], [190, 1116]],
      [407, 5047]⟩,
    ⟨0, -2, 10, 14,
      [[146, 4786], [175, 4815], [262, 4902], [378, 5018], [407, 5047]],
      [134039, 138679]⟩,
    ⟨0, -2, 11, 11,
      [[233, 4873], [436, 5076], [118, 1045], [219, 1145], [364, 1290]],
      [118, 1045]⟩,
    ⟨0, -2, 12, 13,
      [[4059, 8699], [4175, 8815], [204, 4844], [378, 5018]],
      [538587, 543227]⟩,
    ⟨0, -2, 13, 14,
      [[175, 4815], [291, 4931], [349, 4989], [407, 5047]],
      [401245, 405885]⟩,
    ⟨0, -2, 14, 13,
      [[262, 4902], [291, 4931], [378, 5018], [436, 5076]],
      [267700, 272340]⟩,
    ⟨0, -2, 15, 12,
      [[233, 4873], [320, 4960], [407, 5047], [364, 1290]],
      [133952, 138592]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, -1, 1), (0, 1, -1)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨0, -1, 0, 11,
      [[115], [144], [204], [31]],
      [267379]⟩,
    ⟨0, -1, 1, 11,
      [[233], [2], [60], [118]],
      [133692]⟩,
    ⟨0, -1, 2, 10,
      [[115], [31], [147], [176]],
      [147]⟩,
    ⟨0, -1, 3, 9,
      [[147], [263], [4], [62]],
      [263]⟩,
    ⟨0, -1, 4, 10,
      [[320], [31], [147], [4]],
      [267411]⟩,
    ⟨0, -1, 5, 9,
      [[60], [89], [118], [292]],
      [292]⟩,
    ⟨0, -1, 6, 9,
      [[289], [60], [292], [379]],
      [133924]⟩,
    ⟨0, -1, 7, 6,
      [[347], [234], [350], [0]],
      [234]⟩,
    ⟨0, -1, 8, 5,
      [[205], [321], [437], [29]],
      [29]⟩,
    ⟨0, -1, 9, 8,
      [[89], [292], [408], [178]],
      [408]⟩,
    ⟨0, -1, 10, 8,
      [[147], [176], [263], [379], [408]],
      [134040]⟩,
    ⟨0, -1, 11, 5,
      [[234], [437], [116], [207], [352]],
      [116]⟩,
    ⟨0, -1, 12, 7,
      [[347], [463], [205], [379]],
      [534875]⟩,
    ⟨0, -1, 13, 8,
      [[176], [292], [350], [408]],
      [401246]⟩,
    ⟨0, -1, 14, 7,
      [[263], [292], [379], [437]],
      [267701]⟩,
    ⟨0, -1, 15, 6,
      [[234], [321], [408], [352]],
      [267498]⟩]⟩,
  ⟨1, 1, -1, 0, 0, [(1, 1, 0), (-1, -1, 0), (1, -1, 4)], 1, -1, 4, 2, 0, 0, 0, 0,
   [⟨2, -2, 0, 16,
      [[103, 1030], [132, 1059], [218, 4858], [32, 4672]],
      [267367, 268294]⟩,
    ⟨2, -2, 1, 16,
      [[247, 4887], [3, 4643], [61, 4701], [119, 4759]],
      [133693, 138333]⟩,
    ⟨2, -2, 2, 15,
      [[103, 1030], [32, 4672], [148, 4788], [177, 4817]],
      [133809, 138449]⟩,
    ⟨2, -2, 3, 16,
      [[148, 4788], [264, 4904], [3730, 8370], [3788, 8428]],
      [133780, 138420]⟩,
    ⟨2, -2, 4, 16,
      [[334, 4974], [32, 4672], [148, 4788], [3730, 8370]],
      [267412, 272052]⟩,
    ⟨2, -2, 5, 15,
      [[61, 4701], [90, 4730], [119, 4759], [293, 4933]],
      [293, 4933]⟩,
    ⟨2, -2, 6, 14,
      [[277, 1204], [61, 4701], [293, 4933], [380, 5020]],
      [380, 5020]⟩,
    ⟨2, -2, 7, 12,
      [[335, 1262], [235, 4875], [351, 4991], [18, 4658]],
      [401231, 402158]⟩,
    ⟨2, -2, 8, 13,
      [[206, 4846], [322, 4962], [438, 5078], [47, 4687]],
      [133838, 138478]⟩,
    ⟨2, -2, 9, 15,
      [[90, 4730], [293, 4933], [409, 5049], [3904, 8544]],
      [267557, 272197]⟩,
    ⟨2, -2, 10, 14,
      [[148, 4788], [177, 4817], [264, 4904], [380, 5020], [409, 5049]],
      [134012, 138652]⟩,
    ⟨2, -2, 11, 14,
      [[235, 4875], [438, 5078], [134, 4774], [3933, 8573], [4078, 8718]],
      [133867, 138507]⟩,
    ⟨2, -2, 12, 12,
      [[335, 1262], [451, 1378], [206, 4846], [380, 5020]],
      [534863, 535790]⟩,
    ⟨2, -2, 13, 13,
      [[177, 4817], [293, 4933], [351, 4991], [409, 5049]],
      [401247, 405887]⟩,
    ⟨2, -2, 14, 14,
      [[264, 4904], [293, 4933], [380, 5020], [438, 5078]],
      [401276, 405916]⟩,
    ⟨2, -2, 15, 14,
      [[235, 4875], [322, 4962], [409, 5049], [4078, 8718]],
      [267499, 272139]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(1, 1, 0), (-1, -1, 0), (1, -1, 2), (-1, 1, -2)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨1, -1, 0, 10,
      [[89], [118], [219], [33]],
      [267353]⟩,
    ⟨1, -1, 1, 10,
      [[248], [4], [62], [120]],
      [133694]⟩,
    ⟨1, -1, 2, 9,
      [[89], [33], [149], [178]],
      [133810]⟩,
    ⟨1, -1, 3, 10,
      [[149], [265], [18], [76]],
      [133781]⟩,
    ⟨1, -1, 4, 10,
      [[335], [33], [149], [18]],
      [267413]⟩,
    ⟨1, -1, 5, 9,
      [[62], [91], [120], [294]],
      [294]⟩,
    ⟨1, -1, 6, 8,
      [[263], [62], [294], [381]],
      [381]⟩,
    ⟨1, -1, 7, 6,
      [[321], [236], [352], [6]],
      [401217]⟩,
    ⟨1, -1, 8, 7,
      [[207], [323], [439], [35]],
      [133839]⟩,
    ⟨1, -1, 9, 9,
      [[91], [294], [410], [192]],
      [267558]⟩,
    ⟨1, -1, 10, 8,
      [[149], [178], [265], [381], [410]],
      [134013]⟩,
    ⟨1, -1, 11, 8,
      [[236], [439], [122], [221], [366]],
      [133868]⟩,
    ⟨1, -1, 12, 6,
      [[321], [437], [207], [381]],
      [534849]⟩,
    ⟨1, -1, 13, 7,
      [[178], [294], [352], [410]],
      [401248]⟩,
    ⟨1, -1, 14, 8,
      [[265], [294], [381], [439]],
      [401277]⟩,
    ⟨1, -1, 15, 8,
      [[236], [323], [410], [366]],
      [267500]⟩]⟩,
  ⟨1, 2, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 3)], 1, 0, 3, 2, 0, 0, 0, 0,
   [⟨3, 0, 0, 11,
      [[557, 1484], [586, 1513], [220, 55900], [34, 4674]],
      [267821, 268748]⟩,
    ⟨3, 0, 1, 12,
      [[249, 55929], [5, 4645], [63, 4703], [121, 4761]],
      [400901, 405541]⟩,
    ⟨3, 0, 2, 11,
      [[557, 1484], [34, 4674], [150, 4790], [179, 4819]],
      [401453, 402380]⟩,
    ⟨3, 0, 3, 13,
      [[150, 4790], [266, 4906], [469, 5109], [527, 5167]],
      [133782, 138422]⟩,
    ⟨3, 0, 4, 13,
      [[336, 56016], [34, 4674], [150, 4790], [469, 5109]],
      [400930, 405570]⟩,
    ⟨3, 0, 5, 12,
      [[63, 4703], [92, 4732], [121, 4761], [295, 4935]],
      [267327, 271967]⟩,
    ⟨3, 0, 6, 10,
      [[731, 1658], [63, 4703], [295, 4935], [382, 5022]],
      [401627, 402554]⟩,
    ⟨3, 0, 7, 10,
      [[789, 1716], [237, 4877], [353, 4993], [483, 5123]],
      [401685, 402612]⟩,
    ⟨3, 0, 8, 11,
      [[208, 4848], [324, 4964], [440, 5080], [512, 5152]],
      [133840, 138480]⟩,
    ⟨3, 0, 9, 12,
      [[92, 4732], [295, 4935], [411, 5051], [643, 5283]],
      [267559, 272199]⟩,
    ⟨3, 0, 10, 11,
      [[150, 4790], [179, 4819], [266, 4906], [382, 5022], [411, 5051]],
      [267443, 272083]⟩,
    ⟨3, 0, 11, 12,
      [[237, 4877], [440, 5080], [599, 5239], [672, 5312], [817, 5457]],
      [133869, 138509]⟩,
    ⟨3, 0, 12, 10,
      [[789, 1716], [905, 1832], [208, 4848], [382, 5022]],
      [535317, 536244]⟩,
    ⟨3, 0, 13, 11,
      [[179, 4819], [295, 4935], [353, 4993], [411, 5051]],
      [401075, 405715]⟩,
    ⟨3, 0, 14, 12,
      [[266, 4906], [295, 4935], [382, 5022], [440, 5080]],
      [534823, 539463]⟩,
    ⟨3, 0, 15, 12,
      [[237, 4877], [324, 4964], [411, 5051], [817, 5457]],
      [267501, 272141]⟩,
    ⟨4, 0, 0, 14,
      [[92, 4732], [121, 4761], [684, 56364], [498, 5138]],
      [267356, 271996]⟩,
    ⟨4, 0, 1, 15,
      [[713, 56393], [469, 5109], [527, 5167], [585, 5225]],
      [401365, 406005]⟩,
    ⟨4, 0, 2, 14,
      [[92, 4732], [498, 5138], [614, 5254], [643, 5283]],
      [400988, 405628]⟩,
    ⟨4, 0, 3, 16,
      [[614, 5254], [730, 5370], [3717, 8357], [3775, 8415]],
      [134246, 138886]⟩,
    ⟨4, 0, 4, 16,
      [[800, 56480], [498, 5138], [614, 5254], [3717, 8357]],
      [401394, 406034]⟩,
    ⟨4, 0, 5, 15,
      [[527, 5167], [556, 5196], [585, 5225], [759, 5399]],
      [267791, 272431]⟩,
    ⟨4, 0, 6, 13,
      [[266, 4906], [527, 5167], [759, 5399], [846, 5486]],
      [401162, 405802]⟩,
    ⟨4, 0, 7, 13,
      [[324, 4964], [701, 5341], [817, 5457], [3731, 8371]],
      [401220, 405860]⟩,
    ⟨4, 0, 8, 14,
      [[672, 5312], [788, 5428], [904, 5544], [3760, 8400]],
      [134304, 138944]⟩,
    ⟨4, 0, 9, 15,
      [[556, 5196], [759, 5399], [875, 5515], [3891, 8531]],
      [268023, 272663]⟩,
    ⟨4, 0, 10, 14,
      [[614, 5254], [643, 5283], [730, 5370], [846, 5486], [875, 5515]],
      [267907, 272547]⟩,
    ⟨4, 0, 11, 15,
      [[701, 5341], [904, 5544], [3847, 8487], [3920, 8560], [4065, 8705]],
      [134333, 138973]⟩,
    ⟨4, 0, 12, 13,
      [[324, 4964], [440, 5080], [672, 5312], [846, 5486]],
      [534852, 539492]⟩,
    ⟨4, 0, 13, 14,
      [[643, 5283], [759, 5399], [817, 5457], [875, 5515]],
      [401539, 406179]⟩,
    ⟨4, 0, 14, 15,
      [[730, 5370], [759, 5399], [846, 5486], [904, 5544]],
      [535287, 539927]⟩,
    ⟨4, 0, 15, 15,
      [[701, 5341], [788, 5428], [875, 5515], [4065, 8705]],
      [267965, 272605]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 1), (-1, 0, -2)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨1, 0, 0, 5,
      [[87], [116], [207], [35]],
      [267351]⟩,
    ⟨1, 0, 1, 6,
      [[236], [6], [64], [122]],
      [400902]⟩,
    ⟨1, 0, 2, 5,
      [[87], [35], [151], [180]],
      [400983]⟩,
    ⟨1, 0, 3, 7,
      [[151], [267], [470], [528]],
      [133783]⟩,
    ⟨1, 0, 4, 7,
      [[323], [35], [151], [470]],
      [400931]⟩,
    ⟨1, 0, 5, 6,
      [[64], [93], [122], [296]],
      [267328]⟩,
    ⟨1, 0, 6, 4,
      [[261], [64], [296], [383]],
      [401157]⟩,
    ⟨1, 0, 7, 4,
      [[319], [238], [354], [20]],
      [401215]⟩,
    ⟨1, 0, 8, 5,
      [[209], [325], [441], [49]],
      [133841]⟩,
    ⟨1, 0, 9, 6,
      [[93], [296], [412], [644]],
      [267560]⟩,
    ⟨1, 0, 10, 5,
      [[151], [180], [267], [383], [412]],
      [267444]⟩,
    ⟨1, 0, 11, 6,
      [[238], [441], [136], [673], [818]],
      [133870]⟩,
    ⟨1, 0, 12, 4,
      [[319], [435], [209], [383]],
      [534847]⟩,
    ⟨1, 0, 13, 5,
      [[180], [296], [354], [412]],
      [401076]⟩,
    ⟨1, 0, 14, 6,
      [[267], [296], [383], [441]],
      [534824]⟩,
    ⟨1, 0, 15, 6,
      [[238], [325], [412], [818]],
      [267502]⟩,
    ⟨2, 0, 0, 8,
      [[93], [122], [221], [499]],
      [267357]⟩,
    ⟨2, 0, 1, 9,
      [[250], [470], [528], [586]],
      [401366]⟩,
    ⟨2, 0, 2, 8,
      [[93], [499], [615], [644]],
      [400989]⟩,
    ⟨2, 0, 3, 10,
      [[615], [731], [5], [63]],
      [134247]⟩,
    ⟨2, 0, 4, 10,
      [[337], [499], [615], [5]],
      [401395]⟩,
    ⟨2, 0, 5, 9,
      [[528], [557], [586], [760]],
      [267792]⟩,
    ⟨2, 0, 6, 7,
      [[267], [528], [760], [847]],
      [401163]⟩,
    ⟨2, 0, 7, 7,
      [[325], [702], [818], [19]],
      [401221]⟩,
    ⟨2, 0, 8, 8,
      [[673], [789], [905], [48]],
      [134305]⟩,
    ⟨2, 0, 9, 9,
      [[557], [760], [876], [179]],
      [268024]⟩,
    ⟨2, 0, 10, 8,
      [[615], [644], [731], [847], [876]],
      [267908]⟩,
    ⟨2, 0, 11, 9,
      [[702], [905], [135], [208], [353]],
      [134334]⟩,
    ⟨2, 0, 12, 7,
      [[325], [441], [673], [847]],
      [534853]⟩,
    ⟨2, 0, 13, 8,
      [[644], [760], [818], [876]],
      [401540]⟩,
    ⟨2, 0, 14, 9,
      [[731], [760], [847], [905]],
      [535288]⟩,
    ⟨2, 0, 15, 9,
      [[702], [789], [876], [353]],
      [267966]⟩]⟩,
  ⟨1, 0, 1, 0, 0, [(-1, 0, 0), (1, 0, 0), (0, 1, 2)], 0, 1, 2, 1, 0, 0, 0, 0,
   [⟨0, 2, 0, 9,
      [[111, 1037], [140, 1066], [211, 1138], [36, 4676]],
      [401036, 401962]⟩,
    ⟨0, 2, 1, 10,
      [[240, 1167], [7, 4647], [65, 4705], [123, 4763]],
      [401136, 402063]⟩,
    ⟨0, 2, 2, 11,
      [[111, 1037], [36, 4676], [152, 4792], [181, 4821]],
      [401007, 401933]⟩,
    ⟨0, 2, 3, 12,
      [[152, 4792], [268, 4908], [3732, 8372], [3790, 8430]],
      [133784, 138424]⟩,
    ⟨0, 2, 4, 10,
      [[327, 1254], [36, 4676], [152, 4792], [3732, 8372]],
      [267591, 268518]⟩,
    ⟨0, 2, 5, 11,
      [[65, 4705], [94, 4734], [123, 4763], [297, 4937]],
      [267387, 272027]⟩,
    ⟨0, 2, 6, 12,
      [[285, 1211], [65, 4705], [297, 4937], [384, 5024]],
      [401181, 402107]⟩,
    ⟨0, 2, 7, 14,
      [[343, 1269], [239, 4879], [355, 4995], [3719, 8359]],
      [401239, 402165]⟩,
    ⟨0, 2, 8, 15,
      [[210, 4850], [326, 4966], [442, 5082], [3748, 8388]],
      [133842, 138482]⟩,
    ⟨0, 2, 9, 13,
      [[94, 4734], [297, 4937], [413, 5053], [3906, 8546]],
      [133726, 138366]⟩,
    ⟨0, 2, 10, 12,
      [[152, 4792], [181, 4821], [268, 4908], [384, 5024], [413, 5053]],
      [401048, 405688]⟩,
    ⟨0, 2, 11, 15,
      [[239, 4879], [442, 5082], [3835, 8475], [3935, 8575], [4080, 8720]],
      [134074, 138714]⟩,
    ⟨0, 2, 12, 13,
      [[343, 1269], [459, 1385], [210, 4850], [384, 5024]],
      [401355, 402281]⟩,
    ⟨0, 2, 13, 13,
      [[181, 4821], [297, 4937], [355, 4995], [413, 5053]],
      [401077, 405717]⟩,
    ⟨0, 2, 14, 13,
      [[268, 4908], [297, 4937], [384, 5024], [442, 5082]],
      [534825, 539465]⟩,
    ⟨0, 2, 15, 14,
      [[239, 4879], [326, 4966], [413, 5053], [4080, 8720]],
      [401309, 405949]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(-1, 0, 0), (1, 0, 0), (0, 1, 1), (0, -1, -1)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨0, 1, 0, 2,
      [[97], [126], [203], [37]],
      [401099]⟩,
    ⟨0, 1, 1, 3,
      [[232], [8], [66], [124]],
      [401128]⟩,
    ⟨0, 1, 2, 4,
      [[97], [37], [153], [182]],
      [400993]⟩,
    ⟨0, 1, 3, 6,
      [[153], [269], [20], [78]],
      [133785]⟩,
    ⟨0, 1, 4, 4,
      [[319], [37], [153], [20]],
      [267583]⟩,
    ⟨0, 1, 5, 5,
      [[66], [95], [124], [298]],
      [267330]⟩,
    ⟨0, 1, 6, 5,
      [[271], [66], [298], [385]],
      [401167]⟩,
    ⟨0, 1, 7, 8,
      [[329], [240], [356], [7]],
      [401225]⟩,
    ⟨0, 1, 8, 9,
      [[211], [327], [443], [36]],
      [133843]⟩,
    ⟨0, 1, 9, 7,
      [[95], [298], [414], [194]],
      [133727]⟩,
    ⟨0, 1, 10, 6,
      [[153], [182], [269], [385], [414]],
      [401049]⟩,
    ⟨0, 1, 11, 9,
      [[240], [443], [123], [223], [368]],
      [134075]⟩,
    ⟨0, 1, 12, 7,
      [[329], [445], [211], [385]],
      [401341]⟩,
    ⟨0, 1, 13, 6,
      [[182], [298], [356], [414]],
      [401078]⟩,
    ⟨0, 1, 14, 7,
      [[269], [298], [385], [443]],
      [534826]⟩,
    ⟨0, 1, 15, 8,
      [[240], [327], [414], [368]],
      [401310]⟩]⟩,
  ⟨1, -1, 1, 0, 0, [(-1, -1, 0), (1, 1, 0), (-1, 1, 4)], -1, 1, 4, 2, 0, 0, 0, 0,
   [⟨-2, 2, 0, 10,
      [[3825, 8465], [3854, 8494], [229, 4869], [38, 4678]],
      [401125, 405765]⟩,
    ⟨-2, 2, 1, 9,
      [[258, 4898], [9, 4649], [67, 4707], [125, 4765]],
      [401154, 405794]⟩,
    ⟨-2, 2, 2, 10,
      [[3825, 8465], [38, 4678], [154, 4794], [183, 4823]],
      [267302, 271942]⟩,
    ⟨-2, 2, 3, 9,
      [[154, 4794], [270, 4910], [24, 951], [82, 1009]],
      [24, 951]⟩,
    ⟨-2, 2, 4, 8,
      [[345, 4985], [38, 4678], [154, 4794], [24, 951]],
      [267609, 272249]⟩,
    ⟨-2, 2, 5, 9,
      [[67, 4707], [96, 4736], [125, 4765], [299, 4939]],
      [267389, 272029]⟩,
    ⟨-2, 2, 6, 11,
      [[3999, 8639], [67, 4707], [299, 4939], [386, 5026]],
      [400963, 405603]⟩,
    ⟨-2, 2, 7, 13,
      [[4057, 8697], [241, 4881], [357, 4997], [23, 4663]],
      [267621, 272261]⟩,
    ⟨-2, 2, 8, 13,
      [[212, 4852], [328, 4968], [444, 5084], [52, 4692]],
      [444, 5084]⟩,
    ⟨-2, 2, 9, 10,
      [[96, 4736], [299, 4939], [415, 5055], [198, 1125]],
      [133728, 138368]⟩,
    ⟨-2, 2, 10, 10,
      [[154, 4794], [183, 4823], [270, 4910], [386, 5026], [415, 5055]],
      [401050, 405690]⟩,
    ⟨-2, 2, 11, 13,
      [[241, 4881], [444, 5084], [139, 4779], [227, 1154], [372, 1299]],
      [134076, 138716]⟩,
    ⟨-2, 2, 12, 12,
      [[4057, 8697], [4173, 8813], [212, 4852], [386, 5026]],
      [267650, 272290]⟩,
    ⟨-2, 2, 13, 11,
      [[183, 4823], [299, 4939], [357, 4997], [415, 5055]],
      [401195, 405835]⟩,
    ⟨-2, 2, 14, 11,
      [[270, 4910], [299, 4939], [386, 5026], [444, 5084]],
      [267534, 272174]⟩,
    ⟨-2, 2, 15, 12,
      [[241, 4881], [328, 4968], [415, 5055], [372, 1299]],
      [401311, 405951]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(-1, -1, 0), (1, 1, 0), (-1, 1, 2), (1, -1, -2)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-1, 1, 0, 4,
      [[113], [142], [215], [39]],
      [401111]⟩,
    ⟨-1, 1, 1, 3,
      [[244], [10], [68], [126]],
      [401140]⟩,
    ⟨-1, 1, 2, 4,
      [[113], [39], [155], [184]],
      [267303]⟩,
    ⟨-1, 1, 3, 3,
      [[155], [271], [8], [66]],
      [8]⟩,
    ⟨-1, 1, 4, 2,
      [[331], [39], [155], [8]],
      [267595]⟩,
    ⟨-1, 1, 5, 3,
      [[68], [97], [126], [300]],
      [267390]⟩,
    ⟨-1, 1, 6, 5,
      [[287], [68], [300], [387]],
      [400964]⟩,
    ⟨-1, 1, 7, 7,
      [[345], [242], [358], [24]],
      [267622]⟩,
    ⟨-1, 1, 8, 7,
      [[213], [329], [445], [53]],
      [445]⟩,
    ⟨-1, 1, 9, 4,
      [[97], [300], [416], [182]],
      [133729]⟩,
    ⟨-1, 1, 10, 4,
      [[155], [184], [271], [387], [416]],
      [401051]⟩,
    ⟨-1, 1, 11, 7,
      [[242], [445], [140], [211], [356]],
      [134077]⟩,
    ⟨-1, 1, 12, 6,
      [[345], [461], [213], [387]],
      [267651]⟩,
    ⟨-1, 1, 13, 5,
      [[184], [300], [358], [416]],
      [401196]⟩,
    ⟨-1, 1, 14, 5,
      [[271], [300], [387], [445]],
      [267535]⟩,
    ⟨-1, 1, 15, 6,
      [[242], [329], [416], [356]],
      [401312]⟩]⟩,
  ⟨1, -2, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 3)], -1, 0, 3, 2, 0, 0, 0, 0,
   [⟨-3, 0, 0, 13,
      [[562, 5202], [591, 5231], [230, 4870], [40, 4680]],
      [267826, 272466]⟩,
    ⟨-3, 0, 1, 12,
      [[259, 4899], [11, 4651], [69, 4709], [127, 4767]],
      [133701, 138341]⟩,
    ⟨-3, 0, 2, 11,
      [[562, 5202], [40, 4680], [156, 4796], [185, 4825]],
      [156, 4796]⟩,
    ⟨-3, 0, 3, 9,
      [[156, 4796], [272, 4912], [476, 1403], [534, 1461]],
      [272, 4912]⟩,
    ⟨-3, 0, 4, 11,
      [[346, 4986], [40, 4680], [156, 4796], [476, 1403]],
      [267420, 272060]⟩,
    ⟨-3, 0, 5, 10,
      [[69, 4709], [98, 4738], [127, 4767], [301, 4941]],
      [98, 4738]⟩,
    ⟨-3, 0, 6, 10,
      [[736, 5376], [69, 4709], [301, 4941], [388, 5028]],
      [133933, 138573]⟩,
    ⟨-3, 0, 7, 9,
      [[794, 5434], [243, 4883], [359, 4999], [489, 56169]],
      [243, 4883]⟩,
    ⟨-3, 0, 8, 8,
      [[214, 4854], [330, 4970], [446, 5086], [518, 56198]],
      [330, 4970]⟩,
    ⟨-3, 0, 9, 8,
      [[98, 4738], [301, 4941], [417, 5057], [650, 1577]],
      [650, 1577]⟩,
    ⟨-3, 0, 10, 9,
      [[156, 4796], [185, 4825], [272, 4912], [388, 5028], [417, 5057]],
      [133904, 138544]⟩,
    ⟨-3, 0, 11, 7,
      [[243, 4883], [446, 5086], [605, 56285], [679, 1606], [824, 1751]],
      [679, 1606]⟩,
    ⟨-3, 0, 12, 10,
      [[794, 5434], [910, 5550], [214, 4854], [388, 5028]],
      [267478, 272118]⟩,
    ⟨-3, 0, 13, 10,
      [[185, 4825], [301, 4941], [359, 4999], [417, 5057]],
      [401197, 405837]⟩,
    ⟨-3, 0, 14, 9,
      [[272, 4912], [301, 4941], [388, 5028], [446, 5086]],
      [267536, 272176]⟩,
    ⟨-3, 0, 15, 8,
      [[243, 4883], [330, 4970], [417, 5057], [824, 1751]],
      [133962, 138602]⟩,
    ⟨-4, 0, 0, 16,
      [[3810, 8450], [3839, 8479], [4406, 9046], [504, 5144]],
      [271074, 275714]⟩,
    ⟨-4, 0, 1, 15,
      [[4435, 9075], [475, 5115], [533, 5173], [591, 5231]],
      [134165, 138805]⟩,
    ⟨-4, 0, 2, 14,
      [[3810, 8450], [504, 5144], [620, 5260], [649, 5289]],
      [620, 5260]⟩,
    ⟨-4, 0, 3, 12,
      [[620, 5260], [736, 5376], [11, 4651], [69, 4709]],
      [736, 5376]⟩,
    ⟨-4, 0, 4, 14,
      [[4522, 9162], [504, 5144], [620, 5260], [11, 4651]],
      [267884, 272524]⟩,
    ⟨-4, 0, 5, 13,
      [[533, 5173], [562, 5202], [591, 5231], [765, 5405]],
      [562, 5202]⟩,
    ⟨-4, 0, 6, 13,
      [[3984, 8624], [533, 5173], [765, 5405], [852, 5492]],
      [134397, 139037]⟩,
    ⟨-4, 0, 7, 12,
      [[4042, 8682], [707, 5347], [823, 5463], [25, 55705]],
      [707, 5347]⟩,
    ⟨-4, 0, 8, 11,
      [[678, 5318], [794, 5434], [910, 5550], [54, 55734]],
      [794, 5434]⟩,
    ⟨-4, 0, 9, 11,
      [[562, 5202], [765, 5405], [881, 5521], [185, 4825]],
      [185, 4825]⟩,
    ⟨-4, 0, 10, 12,
      [[620, 5260], [649, 5289], [736, 5376], [852, 5492], [881, 5521]],
      [134368, 139008]⟩,
    ⟨-4, 0, 11, 10,
      [[707, 5347], [910, 5550], [141, 55821], [214, 4854], [359, 4999]],
      [214, 4854]⟩,
    ⟨-4, 0, 12, 13,
      [[4042, 8682], [4158, 8798], [678, 5318], [852, 5492]],
      [267942, 272582]⟩,
    ⟨-4, 0, 13, 13,
      [[649, 5289], [765, 5405], [823, 5463], [881, 5521]],
      [401661, 406301]⟩,
    ⟨-4, 0, 14, 12,
      [[736, 5376], [765, 5405], [852, 5492], [910, 5550]],
      [268000, 272640]⟩,
    ⟨-4, 0, 15, 11,
      [[707, 5347], [794, 5434], [881, 5521], [359, 4999]],
      [134426, 139066]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 1), (1, 0, -2)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-1, 0, 0, 7,
      [[563], [592], [231], [41]],
      [267827]⟩,
    ⟨-1, 0, 1, 6,
      [[260], [12], [70], [128]],
      [133702]⟩,
    ⟨-1, 0, 2, 5,
      [[563], [41], [157], [186]],
      [157]⟩,
    ⟨-1, 0, 3, 4,
      [[157], [273], [0], [58]],
      [273]⟩,
    ⟨-1, 0, 4, 5,
      [[347], [41], [157], [0]],
      [267421]⟩,
    ⟨-1, 0, 5, 4,
      [[70], [99], [128], [302]],
      [302]⟩,
    ⟨-1, 0, 6, 4,
      [[737], [70], [302], [389]],
      [133934]⟩,
    ⟨-1, 0, 7, 3,
      [[795], [244], [360], [10]],
      [244]⟩,
    ⟨-1, 0, 8, 2,
      [[215], [331], [447], [39]],
      [331]⟩,
    ⟨-1, 0, 9, 3,
      [[99], [302], [418], [174]],
      [418]⟩,
    ⟨-1, 0, 10, 3,
      [[157], [186], [273], [389], [418]],
      [134050]⟩,
    ⟨-1, 0, 11, 1,
      [[244], [447], [126], [203], [348]],
      [348]⟩,
    ⟨-1, 0, 12, 4,
      [[795], [911], [215], [389]],
      [267479]⟩,
    ⟨-1, 0, 13, 3,
      [[186], [302], [360], [418]],
      [267682]⟩,
    ⟨-1, 0, 14, 2,
      [[273], [302], [389], [447]],
      [267711]⟩,
    ⟨-1, 0, 15, 1,
      [[244], [331], [418], [348]],
      [133980]⟩,
    ⟨-2, 0, 0, 10,
      [[98], [127], [694], [505]],
      [267362]⟩,
    ⟨-2, 0, 1, 9,
      [[723], [476], [534], [592]],
      [134166]⟩,
    ⟨-2, 0, 2, 8,
      [[98], [505], [621], [650]],
      [621]⟩,
    ⟨-2, 0, 3, 6,
      [[621], [737], [12], [70]],
      [737]⟩,
    ⟨-2, 0, 4, 8,
      [[810], [505], [621], [12]],
      [267885]⟩,
    ⟨-2, 0, 5, 7,
      [[534], [563], [592], [766]],
      [563]⟩,
    ⟨-2, 0, 6, 7,
      [[272], [534], [766], [853]],
      [134398]⟩,
    ⟨-2, 0, 7, 6,
      [[330], [708], [824], [26]],
      [708]⟩,
    ⟨-2, 0, 8, 5,
      [[679], [795], [911], [55]],
      [795]⟩,
    ⟨-2, 0, 9, 5,
      [[563], [766], [882], [186]],
      [186]⟩,
    ⟨-2, 0, 10, 6,
      [[621], [650], [737], [853], [882]],
      [134369]⟩,
    ⟨-2, 0, 11, 4,
      [[708], [911], [142], [215], [360]],
      [215]⟩,
    ⟨-2, 0, 12, 7,
      [[330], [446], [679], [853]],
      [267943]⟩,
    ⟨-2, 0, 13, 7,
      [[650], [766], [824], [882]],
      [401662]⟩,
    ⟨-2, 0, 14, 6,
      [[737], [766], [853], [911]],
      [268001]⟩,
    ⟨-2, 0, 15, 5,
      [[708], [795], [882], [360]],
      [134427]⟩]⟩,
  ⟨2, 0, -1, 1, -1, [(-1, -1, 2), (1, 0, 2)], -1, -1, 2, 1, 1, 0, 2, 1,
   [⟨2, -4, 0, 28,
      [[3813, 8453, 26084, 30724], [3842, 8482, 26113, 30753], [3928, 8568, 70744, 75384], [42, 4682, 66858, 71498]],
      [271077, 275717, 293348, 297988]⟩,
    ⟨2, -4, 1, 28,
      [[3957, 8597, 70773, 75413], [13, 4653, 66829, 71469], [71, 4711, 66887, 71527], [129, 4769, 66945, 71585]],
      [133703, 138343, 200519, 205159]⟩,
    ⟨2, -4, 2, 27,
      [[3813, 8453, 26084, 30724], [42, 4682, 66858, 71498], [158, 4798, 66974, 71614], [187, 4827, 67003, 71643]],
      [133819, 138459, 200635, 205275]⟩,
    ⟨2, -4, 3, 27,
      [[158, 4798, 66974, 71614], [274, 4914, 67090, 71730], [3727, 45485, 9295, 112301], [3785, 45543, 9353, 112359]],
      [274, 4914, 67090, 71730]⟩,
    ⟨2, -4, 4, 28,
      [[4044, 8684, 70860, 75500], [42, 4682, 66858, 71498], [158, 4798, 66974, 71614], [3727, 45485, 9295, 112301]],
      [267422, 272062, 334238, 338878]⟩,
    ⟨2, -4, 5, 27,
      [[71, 4711, 66887, 71527], [100, 4740, 66916, 71556], [129, 4769, 66945, 71585], [303, 4943, 67119, 71759]],
      [303, 4943, 67119, 71759]⟩,
    ⟨2, -4, 6, 26,
      [[3987, 8627, 26258, 30898], [71, 4711, 66887, 71527], [303, 4943, 67119, 71759], [390, 5030, 67206, 71846]],
      [390, 5030, 67206, 71846]⟩,
    ⟨2, -4, 7, 23,
      [[4045, 8685, 26316, 30956], [245, 4885, 67061, 71701], [361, 5001, 67177, 71817], [15, 941, 5583, 67757]],
      [267279, 268205, 272847, 335021]⟩,
    ⟨2, -4, 8, 23,
      [[216, 4856, 67032, 71672], [332, 4972, 67148, 71788], [448, 5088, 67264, 71904], [44, 970, 5612, 67786]],
      [44, 970, 5612, 67786]⟩,
    ⟨2, -4, 9, 26,
      [[100, 4740, 66916, 71556], [303, 4943, 67119, 71759], [419, 5059, 67235, 71875], [3901, 45659, 9469, 112475]],
      [419, 5059, 67235, 71875]⟩,
    ⟨2, -4, 10, 26,
      [[158, 4798, 66974, 71614], [187, 4827, 67003, 71643], [274, 4914, 67090, 71730], [390, 5030, 67206, 71846], [419, 5059, 67235, 71875]],
      [134022, 138662, 200838, 205478]⟩,
    ⟨2, -4, 11, 23,
      [[245, 4885, 67061, 71701], [448, 5088, 67264, 71904], [131, 1057, 5699, 67873], [3930, 45688, 9498, 112504], [4075, 45833, 9643, 112649]],
      [131, 1057, 5699, 67873]⟩,
    ⟨2, -4, 12, 24,
      [[4045, 8685, 26316, 30956], [4161, 8801, 26432, 31072], [216, 4856, 67032, 71672], [390, 5030, 67206, 71846]],
      [538573, 543213, 560844, 565484]⟩,
    ⟨2, -4, 13, 25,
      [[187, 4827, 67003, 71643], [303, 4943, 67119, 71759], [361, 5001, 67177, 71817], [419, 5059, 67235, 71875]],
      [401257, 405897, 468073, 472713]⟩,
    ⟨2, -4, 14, 25,
      [[274, 4914, 67090, 71730], [303, 4943, 67119, 71759], [390, 5030, 67206, 71846], [448, 5088, 67264, 71904]],
      [267712, 272352, 334528, 339168]⟩,
    ⟨2, -4, 15, 24,
      [[245, 4885, 67061, 71701], [332, 4972, 67148, 71788], [419, 5059, 67235, 71875], [4075, 45833, 9643, 112649]],
      [267509, 272149, 334325, 338965]⟩]⟩,
  ⟨1, 0, -1, 0, 0, [(-1, -1, 2), (1, 0, 1), (-1, 0, -1)], -1, -1, 2, 1, 0, 0, 0, 0,
   [⟨1, -3, 0, 22,
      [[3800, 8440], [3829, 8469], [3929, 8569], [43, 4683]],
      [271064, 275704]⟩,
    ⟨1, -3, 1, 22,
      [[3958, 8598], [14, 4654], [72, 4712], [130, 4770]],
      [133704, 138344]⟩,
    ⟨1, -3, 2, 21,
      [[3800, 8440], [43, 4683], [159, 4799], [188, 4828]],
      [133820, 138460]⟩,
    ⟨1, -3, 3, 21,
      [[159, 4799], [275, 4915], [15, 941], [73, 999]],
      [275, 4915]⟩,
    ⟨1, -3, 4, 22,
      [[4045, 8685], [43, 4683], [159, 4799], [15, 941]],
      [267423, 272063]⟩,
    ⟨1, -3, 5, 21,
      [[72, 4712], [101, 4741], [130, 4770], [304, 4944]],
      [304, 4944]⟩,
    ⟨1, -3, 6, 20,
      [[3974, 8614], [72, 4712], [304, 4944], [391, 5031]],
      [391, 5031]⟩,
    ⟨1, -3, 7, 17,
      [[4032, 8672], [246, 4886], [362, 5002], [16, 942]],
      [267280, 268206]⟩,
    ⟨1, -3, 8, 17,
      [[217, 4857], [333, 4973], [449, 5089], [45, 971]],
      [45, 971]⟩,
    ⟨1, -3, 9, 20,
      [[101, 4741], [304, 4944], [420, 5060], [189, 1115]],
      [420, 5060]⟩,
    ⟨1, -3, 10, 20,
      [[159, 4799], [188, 4828], [275, 4915], [391, 5031], [420, 5060]],
      [134023, 138663]⟩,
    ⟨1, -3, 11, 17,
      [[246, 4886], [449, 5089], [132, 1058], [218, 1144], [363, 1289]],
      [132, 1058]⟩,
    ⟨1, -3, 12, 18,
      [[4032, 8672], [4148, 8788], [217, 4857], [391, 5031]],
      [538560, 543200]⟩,
    ⟨1, -3, 13, 19,
      [[188, 4828], [304, 4944], [362, 5002], [420, 5060]],
      [401258, 405898]⟩,
    ⟨1, -3, 14, 19,
      [[275, 4915], [304, 4944], [391, 5031], [449, 5089]],
      [267713, 272353]⟩,
    ⟨1, -3, 15, 18,
      [[246, 4886], [333, 4973], [420, 5060], [363, 1289]],
      [267510, 272150]⟩]⟩,
  ⟨1, 1, -1, 0, 0, [(1, 0, 2), (-1, -1, 1), (1, 1, -1)], 1, 0, 2, 1, 0, 0, 0, 0,
   [⟨2, -3, 0, 22,
      [[101, 11236], [130, 11265], [216, 55896], [44, 4684]],
      [267365, 278500]⟩,
    ⟨2, -3, 1, 22,
      [[245, 55925], [15, 4655], [73, 4713], [131, 4771]],
      [133705, 138345]⟩,
    ⟨2, -3, 2, 21,
      [[101, 11236], [44, 4684], [160, 4800], [189, 4829]],
      [133821, 138461]⟩,
    ⟨2, -3, 3, 21,
      [[160, 4800], [276, 4916], [3715, 8355], [3773, 8413]],
      [276, 4916]⟩,
    ⟨2, -3, 4, 22,
      [[332, 56012], [44, 4684], [160, 4800], [3715, 8355]],
      [267424, 272064]⟩,
    ⟨2, -3, 5, 21,
      [[73, 4713], [102, 4742], [131, 4771], [305, 4945]],
      [305, 4945]⟩,
    ⟨2, -3, 6, 20,
      [[275, 11410], [73, 4713], [305, 4945], [392, 5032]],
      [392, 5032]⟩,
    ⟨2, -3, 7, 17,
      [[333, 11468], [247, 4887], [363, 5003], [3, 4643]],
      [267267, 271907]⟩,
    ⟨2, -3, 8, 17,
      [[218, 4858], [334, 4974], [450, 5090], [32, 4672]],
      [32, 4672]⟩,
    ⟨2, -3, 9, 20,
      [[102, 4742], [305, 4945], [421, 5061], [3889, 8529]],
      [421, 5061]⟩,
    ⟨2, -3, 10, 20,
      [[160, 4800], [189, 4829], [276, 4916], [392, 5032], [421, 5061]],
      [134024, 138664]⟩,
    ⟨2, -3, 11, 17,
      [[247, 4887], [450, 5090], [119, 4759], [3918, 8558], [4063, 8703]],
      [119, 4759]⟩,
    ⟨2, -3, 12, 18,
      [[333, 11468], [449, 11584], [218, 4858], [392, 5032]],
      [534861, 545996]⟩,
    ⟨2, -3, 13, 19,
      [[189, 4829], [305, 4945], [363, 5003], [421, 5061]],
      [401259, 405899]⟩,
    ⟨2, -3, 14, 19,
      [[276, 4916], [305, 4945], [392, 5032], [450, 5090]],
      [267714, 272354]⟩,
    ⟨2, -3, 15, 18,
      [[247, 4887], [334, 4974], [421, 5061], [4063, 8703]],
      [267511, 272151]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(-1, -1, 1), (1, 1, -1), (1, 0, 1), (-1, 0, -1)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨1, -2, 0, 16,
      [[88], [117], [217], [45]],
      [267352]⟩,
    ⟨1, -2, 1, 16,
      [[246], [16], [74], [132]],
      [133706]⟩,
    ⟨1, -2, 2, 15,
      [[88], [45], [161], [190]],
      [133822]⟩,
    ⟨1, -2, 3, 15,
      [[161], [277], [3], [61]],
      [277]⟩,
    ⟨1, -2, 4, 16,
      [[333], [45], [161], [3]],
      [267425]⟩,
    ⟨1, -2, 5, 15,
      [[74], [103], [132], [306]],
      [306]⟩,
    ⟨1, -2, 6, 14,
      [[262], [74], [306], [393]],
      [393]⟩,
    ⟨1, -2, 7, 11,
      [[320], [248], [364], [4]],
      [267268]⟩,
    ⟨1, -2, 8, 11,
      [[219], [335], [451], [33]],
      [33]⟩,
    ⟨1, -2, 9, 14,
      [[103], [306], [422], [177]],
      [422]⟩,
    ⟨1, -2, 10, 14,
      [[161], [190], [277], [393], [422]],
      [134025]⟩,
    ⟨1, -2, 11, 11,
      [[248], [451], [120], [206], [351]],
      [120]⟩,
    ⟨1, -2, 12, 12,
      [[320], [436], [219], [393]],
      [534848]⟩,
    ⟨1, -2, 13, 13,
      [[190], [306], [364], [422]],
      [401260]⟩,
    ⟨1, -2, 14, 13,
      [[277], [306], [393], [451]],
      [267715]⟩,
    ⟨1, -2, 15, 12,
      [[248], [335], [422], [351]],
      [267512]⟩]⟩,
  ⟨2, 1, -1, 2, 0, [(0, -2, 2), (1, 1, 2)], 0, -2, 2, 2, 1, 1, 2, 2,
   [⟨3, -1, 0, 14,
      [[105, 4745, 22840, 27480], [134, 4774, 22869, 27509], [3933, 8573, 26668, 31308], [46, 4686, 66862, 71502]],
      [267369, 272009, 290104, 294744]⟩,
    ⟨3, -1, 1, 15,
      [[3962, 8602, 26697, 31337], [17, 4657, 66833, 71473], [75, 4715, 66891, 71531], [133, 4773, 66949, 71589]],
      [400913, 405553, 467729, 472369]⟩,
    ⟨3, -1, 2, 14,
      [[105, 4745, 22840, 27480], [46, 4686, 66862, 71502], [162, 4802, 66978, 71618], [191, 4831, 67007, 71647]],
      [401001, 405641, 423736, 428376]⟩,
    ⟨3, -1, 3, 16,
      [[162, 4802, 66978, 71618], [278, 4918, 67094, 71734], [481, 5121, 67297, 71937], [539, 5179, 67355, 71995]],
      [133794, 138434, 200610, 205250]⟩,
    ⟨3, -1, 4, 16,
      [[4049, 8689, 26784, 31424], [46, 4686, 66862, 71502], [162, 4802, 66978, 71618], [481, 5121, 67297, 71937]],
      [400942, 405582, 467758, 472398]⟩,
    ⟨3, -1, 5, 15,
      [[75, 4715, 66891, 71531], [104, 4744, 66920, 71560], [133, 4773, 66949, 71589], [307, 4947, 67123, 71763]],
      [267339, 271979, 334155, 338795]⟩,
    ⟨3, -1, 6, 13,
      [[279, 4919, 23014, 27654], [75, 4715, 66891, 71531], [307, 4947, 67123, 71763], [394, 5034, 67210, 71850]],
      [401175, 405815, 423910, 428550]⟩,
    ⟨3, -1, 7, 12,
      [[337, 4977, 23072, 27712], [249, 4889, 67065, 71705], [365, 5005, 67181, 71821], [5, 1409, 5573, 68225]],
      [401233, 405873, 423968, 428608]⟩,
    ⟨3, -1, 8, 13,
      [[220, 4860, 67036, 71676], [336, 4976, 67152, 71792], [452, 5092, 67268, 71908], [34, 1438, 5602, 68254]],
      [133852, 138492, 200668, 205308]⟩,
    ⟨3, -1, 9, 15,
      [[104, 4744, 66920, 71560], [307, 4947, 67123, 71763], [423, 5063, 67239, 71879], [655, 5295, 67471, 72111]],
      [267571, 272211, 334387, 339027]⟩,
    ⟨3, -1, 10, 14,
      [[162, 4802, 66978, 71618], [191, 4831, 67007, 71647], [278, 4918, 67094, 71734], [394, 5034, 67210, 71850], [423, 5063, 67239, 71879]],
      [267455, 272095, 334271, 338911]⟩,
    ⟨3, -1, 11, 14,
      [[249, 4889, 67065, 71705], [452, 5092, 67268, 71908], [121, 1525, 5689, 68341], [684, 5324, 67500, 72140], [829, 5469, 67645, 72285]],
      [133881, 138521, 200697, 205337]⟩,
    ⟨3, -1, 12, 12,
      [[337, 4977, 23072, 27712], [453, 5093, 23188, 27828], [220, 4860, 67036, 71676], [394, 5034, 67210, 71850]],
      [534865, 539505, 557600, 562240]⟩,
    ⟨3, -1, 13, 13,
      [[191, 4831, 67007, 71647], [307, 4947, 67123, 71763], [365, 5005, 67181, 71821], [423, 5063, 67239, 71879]],
      [401261, 405901, 468077, 472717]⟩,
    ⟨3, -1, 14, 14,
      [[278, 4918, 67094, 71734], [307, 4947, 67123, 71763], [394, 5034, 67210, 71850], [452, 5092, 67268, 71908]],
      [401290, 405930, 468106, 472746]⟩,
    ⟨3, -1, 15, 14,
      [[249, 4889, 67065, 71705], [336, 4976, 67152, 71792], [423, 5063, 67239, 71879], [829, 5469, 67645, 72285]],
      [267513, 272153, 334329, 338969]⟩,
    ⟨4, -1, 0, 17,
      [[104, 4744, 66920, 71560], [133, 4773, 66949, 71589], [3932, 8572, 70748, 75388], [510, 5150, 67326, 71966]],
      [267368, 272008, 334184, 338824]⟩,
    ⟨4, -1, 1, 18,
      [[3961, 8601, 70777, 75417], [481, 5121, 67297, 71937], [539, 5179, 67355, 71995], [597, 5237, 67413, 72053]],
      [401377, 406017, 468193, 472833]⟩,
    ⟨4, -1, 2, 17,
      [[104, 4744, 66920, 71560], [510, 5150, 67326, 71966], [626, 5266, 67442, 72082], [655, 5295, 67471, 72111]],
      [401000, 405640, 467816, 472456]⟩,
    ⟨4, -1, 3, 19,
      [[626, 5266, 67442, 72082], [742, 5382, 67558, 72198], [44561, 49201, 111377, 116017], [44619, 49259, 111435, 116075]],
      [134258, 138898, 201074, 205714]⟩,
    ⟨4, -1, 4, 19,
      [[4048, 8688, 70864, 75504], [510, 5150, 67326, 71966], [626, 5266, 67442, 72082], [44561, 49201, 111377, 116017]],
      [401406, 406046, 468222, 472862]⟩,
    ⟨4, -1, 5, 18,
      [[539, 5179, 67355, 71995], [568, 5208, 67384, 72024], [597, 5237, 67413, 72053], [771, 5411, 67587, 72227]],
      [267803, 272443, 334619, 339259]⟩,
    ⟨4, -1, 6, 16,
      [[278, 4918, 67094, 71734], [539, 5179, 67355, 71995], [771, 5411, 67587, 72227], [858, 5498, 67674, 72314]],
      [401174, 405814, 467990, 472630]⟩,
    ⟨4, -1, 7, 15,
      [[336, 4976, 67152, 71792], [713, 5353, 67529, 72169], [829, 5469, 67645, 72285], [469, 45489, 6037, 112305]],
      [401232, 405872, 468048, 472688]⟩,
    ⟨4, -1, 8, 16,
      [[684, 5324, 67500, 72140], [800, 5440, 67616, 72256], [916, 5556, 67732, 72372], [498, 45518, 6066, 112334]],
      [134316, 138956, 201132, 205772]⟩,
    ⟨4, -1, 9, 18,
      [[568, 5208, 67384, 72024], [771, 5411, 67587, 72227], [887, 5527, 67703, 72343], [44735, 49375, 111551, 116191]],
      [268035, 272675, 334851, 339491]⟩,
    ⟨4, -1, 10, 17,
      [[626, 5266, 67442, 72082], [655, 5295, 67471, 72111], [742, 5382, 67558, 72198], [858, 5498, 67674, 72314], [887, 5527, 67703, 72343]],
      [267919, 272559, 334735, 339375]⟩,
    ⟨4, -1, 11, 17,
      [[713, 5353, 67529, 72169], [916, 5556, 67732, 72372], [585, 45605, 6153, 112421], [44764, 49404, 111580, 116220], [44909, 49549, 111725, 116365]],
      [134345, 138985, 201161, 205801]⟩,
    ⟨4, -1, 12, 15,
      [[336, 4976, 67152, 71792], [452, 5092, 67268, 71908], [684, 5324, 67500, 72140], [858, 5498, 67674, 72314]],
      [534864, 539504, 601680, 606320]⟩,
    ⟨4, -1, 13, 16,
      [[655, 5295, 67471, 72111], [771, 5411, 67587, 72227], [829, 5469, 67645, 72285], [887, 5527, 67703, 72343]],
      [401725, 406365, 468541, 473181]⟩,
    ⟨4, -1, 14, 17,
      [[742, 5382, 67558, 72198], [771, 5411, 67587, 72227], [858, 5498, 67674, 72314], [916, 5556, 67732, 72372]],
      [401754, 406394, 468570, 473210]⟩,
    ⟨4, -1, 15, 17,
      [[713, 5353, 67529, 72169], [800, 5440, 67616, 72256], [887, 5527, 67703, 72343], [44909, 49549, 111725, 116365]],
      [267977, 272617, 334793, 339433]⟩]⟩,
  ⟨1, 1, -1, 0, 0, [(0, -2, 2), (1, 1, 1), (-1, -1, -1)], 0, -2, 2, 2, 0, 0, 0, 0,
   [⟨2, -1, 0, 11,
      [[91, 1018], [120, 1047], [206, 4846], [47, 4687]],
      [267355, 268282]⟩,
    ⟨2, -1, 1, 12,
      [[235, 4875], [18, 4658], [76, 4716], [134, 4774]],
      [400914, 405554]⟩,
    ⟨2, -1, 2, 11,
      [[91, 1018], [47, 4687], [163, 4803], [192, 4832]],
      [400987, 401914]⟩,
    ⟨2, -1, 3, 13,
      [[163, 4803], [279, 4919], [17, 4657], [75, 4715]],
      [133795, 138435]⟩,
    ⟨2, -1, 4, 13,
      [[322, 4962], [47, 4687], [163, 4803], [17, 4657]],
      [400943, 405583]⟩,
    ⟨2, -1, 5, 12,
      [[76, 4716], [105, 4745], [134, 4774], [308, 4948]],
      [267340, 271980]⟩,
    ⟨2, -1, 6, 10,
      [[265, 1192], [76, 4716], [308, 4948], [395, 5035]],
      [401161, 402088]⟩,
    ⟨2, -1, 7, 9,
      [[323, 1250], [250, 4890], [366, 5006], [470, 945]],
      [401219, 402146]⟩,
    ⟨2, -1, 8, 10,
      [[221, 4861], [337, 4977], [453, 5093], [499, 974]],
      [133853, 138493]⟩,
    ⟨2, -1, 9, 12,
      [[105, 4745], [308, 4948], [424, 5064], [191, 4831]],
      [267572, 272212]⟩,
    ⟨2, -1, 10, 11,
      [[163, 4803], [192, 4832], [279, 4919], [395, 5035], [424, 5064]],
      [267456, 272096]⟩,
    ⟨2, -1, 11, 11,
      [[250, 4890], [453, 5093], [586, 1061], [220, 4860], [365, 5005]],
      [133882, 138522]⟩,
    ⟨2, -1, 12, 9,
      [[323, 1250], [439, 1366], [221, 4861], [395, 5035]],
      [534851, 535778]⟩,
    ⟨2, -1, 13, 10,
      [[192, 4832], [308, 4948], [366, 5006], [424, 5064]],
      [401262, 405902]⟩,
    ⟨2, -1, 14, 11,
      [[279, 4919], [308, 4948], [395, 5035], [453, 5093]],
      [401291, 405931]⟩,
    ⟨2, -1, 15, 11,
      [[250, 4890], [337, 4977], [424, 5064], [365, 5005]],
      [267514, 272154]⟩]⟩,
  ⟨2, 2, 0, 0, 1, [(1, 0, 2), (0, 2, 2)], 1, 0, 2, 2, 0, 2, 2, 2,
   [⟨2, 1, 0, 8,
      [[107, 1498, 5675, 68314], [136, 1527, 5704, 68343], [673, 1600, 22494, 27134], [48, 4688, 66864, 71504]],
      [401032, 402423, 406600, 469239]⟩,
    ⟨2, 1, 1, 9,
      [[702, 1629, 22523, 27163], [19, 4659, 66835, 71475], [77, 4717, 66893, 71533], [135, 4775, 66951, 71591]],
      [401598, 402525, 423419, 428059]⟩,
    ⟨2, 1, 2, 10,
      [[107, 1498, 5675, 68314], [48, 4688, 66864, 71504], [164, 4804, 66980, 71620], [193, 4833, 67009, 71649]],
      [401003, 402394, 406571, 469210]⟩,
    ⟨2, 1, 3, 12,
      [[164, 4804, 66980, 71620], [280, 4920, 67096, 71736], [483, 5123, 67299, 71939], [541, 5181, 67357, 71997]],
      [133796, 138436, 200612, 205252]⟩,
    ⟨2, 1, 4, 10,
      [[789, 1716, 22610, 27250], [48, 4688, 66864, 71504], [164, 4804, 66980, 71620], [483, 5123, 67299, 71939]],
      [268053, 268980, 289874, 294514]⟩,
    ⟨2, 1, 5, 11,
      [[77, 4717, 66893, 71533], [106, 4746, 66922, 71562], [135, 4775, 66951, 71591], [309, 4949, 67125, 71765]],
      [267341, 271981, 334157, 338797]⟩,
    ⟨2, 1, 6, 11,
      [[281, 1672, 5849, 68488], [77, 4717, 66893, 71533], [309, 4949, 67125, 71765], [396, 5036, 67212, 71852]],
      [401177, 402568, 406745, 469384]⟩,
    ⟨2, 1, 7, 13,
      [[339, 1730, 5907, 68546], [251, 4891, 67067, 71707], [367, 5007, 67183, 71823], [44563, 49203, 111379, 116019]],
      [401235, 402626, 406803, 469442]⟩,
    ⟨2, 1, 8, 14,
      [[222, 4862, 67038, 71678], [338, 4978, 67154, 71794], [454, 5094, 67270, 71910], [44592, 49232, 111408, 116048]],
      [133854, 138494, 200670, 205310]⟩,
    ⟨2, 1, 9, 13,
      [[106, 4746, 66922, 71562], [309, 4949, 67125, 71765], [425, 5065, 67241, 71881], [657, 5297, 67473, 72113]],
      [133738, 138378, 200554, 205194]⟩,
    ⟨2, 1, 10, 12,
      [[164, 4804, 66980, 71620], [193, 4833, 67009, 71649], [280, 4920, 67096, 71736], [396, 5036, 67212, 71852], [425, 5065, 67241, 71881]],
      [401060, 405700, 467876, 472516]⟩,
    ⟨2, 1, 11, 15,
      [[251, 4891, 67067, 71707], [454, 5094, 67270, 71910], [44679, 49319, 111495, 116135], [686, 5326, 67502, 72142], [831, 5471, 67647, 72287]],
      [133883, 138523, 200699, 205339]⟩,
    ⟨2, 1, 12, 12,
      [[339, 1730, 5907, 68546], [455, 1846, 6023, 68662], [222, 4862, 67038, 71678], [396, 5036, 67212, 71852]],
      [401351, 402742, 406919, 469558]⟩,
    ⟨2, 1, 13, 12,
      [[193, 4833, 67009, 71649], [309, 4949, 67125, 71765], [367, 5007, 67183, 71823], [425, 5065, 67241, 71881]],
      [401089, 405729, 467905, 472545]⟩,
    ⟨2, 1, 14, 13,
      [[280, 4920, 67096, 71736], [309, 4949, 67125, 71765], [396, 5036, 67212, 71852], [454, 5094, 67270, 71910]],
      [534837, 539477, 601653, 606293]⟩,
    ⟨2, 1, 15, 14,
      [[251, 4891, 67067, 71707], [338, 4978, 67154, 71794], [425, 5065, 67241, 71881], [831, 5471, 67647, 72287]],
      [401321, 405961, 468137, 472777]⟩,
    ⟨3, 1, 0, 11,
      [[106, 4746, 66922, 71562], [135, 4775, 66951, 71591], [208, 4848, 22958, 27598], [512, 5152, 67328, 71968]],
      [401031, 405671, 467847, 472487]⟩,
    ⟨3, 1, 1, 12,
      [[237, 4877, 22987, 27627], [483, 5123, 67299, 71939], [541, 5181, 67357, 71997], [599, 5239, 67415, 72055]],
      [401133, 405773, 423883, 428523]⟩,
    ⟨3, 1, 2, 13,
      [[106, 4746, 66922, 71562], [512, 5152, 67328, 71968], [628, 5268, 67444, 72084], [657, 5297, 67473, 72113]],
      [401002, 405642, 467818, 472458]⟩,
    ⟨3, 1, 3, 15,
      [[628, 5268, 67444, 72084], [744, 5384, 67560, 72200], [3731, 8371, 70547, 75187], [3789, 8429, 70605, 75245]],
      [134260, 138900, 201076, 205716]⟩,
    ⟨3, 1, 4, 13,
      [[324, 4964, 23074, 27714], [512, 5152, 67328, 71968], [628, 5268, 67444, 72084], [3731, 8371, 70547, 75187]],
      [267588, 272228, 290338, 294978]⟩,
    ⟨3, 1, 5, 14,
      [[541, 5181, 67357, 71997], [570, 5210, 67386, 72026], [599, 5239, 67415, 72055], [773, 5413, 67589, 72229]],
      [267805, 272445, 334621, 339261]⟩,
    ⟨3, 1, 6, 14,
      [[280, 4920, 67096, 71736], [541, 5181, 67357, 71997], [773, 5413, 67589, 72229], [860, 5500, 67676, 72316]],
      [401176, 405816, 467992, 472632]⟩,
    ⟨3, 1, 7, 16,
      [[338, 4978, 67154, 71794], [715, 5355, 67531, 72171], [831, 5471, 67647, 72287], [45027, 49667, 111843, 116483]],
      [401234, 405874, 468050, 472690]⟩,
    ⟨3, 1, 8, 17,
      [[686, 5326, 67502, 72142], [802, 5442, 67618, 72258], [918, 5558, 67734, 72374], [45056, 49696, 111872, 116512]],
      [134318, 138958, 201134, 205774]⟩,
    ⟨3, 1, 9, 16,
      [[570, 5210, 67386, 72026], [773, 5413, 67589, 72229], [889, 5529, 67705, 72345], [3905, 8545, 70721, 75361]],
      [134202, 138842, 201018, 205658]⟩,
    ⟨3, 1, 10, 15,
      [[628, 5268, 67444, 72084], [657, 5297, 67473, 72113], [744, 5384, 67560, 72200], [860, 5500, 67676, 72316], [889, 5529, 67705, 72345]],
      [401524, 406164, 468340, 472980]⟩,
    ⟨3, 1, 11, 18,
      [[715, 5355, 67531, 72171], [918, 5558, 67734, 72374], [45143, 49783, 111959, 116599], [3934, 8574, 70750, 75390], [4079, 8719, 70895, 75535]],
      [134347, 138987, 201163, 205803]⟩,
    ⟨3, 1, 12, 15,
      [[338, 4978, 67154, 71794], [454, 5094, 67270, 71910], [686, 5326, 67502, 72142], [860, 5500, 67676, 72316]],
      [401350, 405990, 468166, 472806]⟩,
    ⟨3, 1, 13, 15,
      [[657, 5297, 67473, 72113], [773, 5413, 67589, 72229], [831, 5471, 67647, 72287], [889, 5529, 67705, 72345]],
      [401553, 406193, 468369, 473009]⟩,
    ⟨3, 1, 14, 16,
      [[744, 5384, 67560, 72200], [773, 5413, 67589, 72229], [860, 5500, 67676, 72316], [918, 5558, 67734, 72374]],
      [535301, 539941, 602117, 606757]⟩,
    ⟨3, 1, 15, 17,
      [[715, 5355, 67531, 72171], [802, 5442, 67618, 72258], [889, 5529, 67705, 72345], [4079, 8719, 70895, 75535]],
      [401785, 406425, 468601, 473241]⟩]⟩,
  ⟨1, 0, 1, 0, 0, [(0, 2, 2), (1, 0, 1), (-1, 0, -1)], 0, 2, 2, 2, 0, 0, 0, 0,
   [⟨1, 1, 0, 5,
      [[95, 1022], [124, 1051], [209, 1151], [49, 4689]],
      [401020, 401947]⟩,
    ⟨1, 1, 1, 6,
      [[238, 1180], [20, 4660], [78, 4718], [136, 4776]],
      [401134, 402076]⟩,
    ⟨1, 1, 2, 7,
      [[95, 1022], [49, 4689], [165, 4805], [194, 4834]],
      [400991, 401918]⟩,
    ⟨1, 1, 3, 9,
      [[165, 4805], [281, 4921], [19, 55699], [77, 55757]],
      [133797, 138437]⟩,
    ⟨1, 1, 4, 7,
      [[325, 1267], [49, 4689], [165, 4805], [19, 55699]],
      [267589, 268531]⟩,
    ⟨1, 1, 5, 8,
      [[78, 4718], [107, 4747], [136, 4776], [310, 4950]],
      [267342, 271982]⟩,
    ⟨1, 1, 6, 8,
      [[269, 1196], [78, 4718], [310, 4950], [397, 5037]],
      [401165, 402092]⟩,
    ⟨1, 1, 7, 10,
      [[327, 1254], [252, 4892], [368, 5008], [3732, 8372]],
      [401223, 402150]⟩,
    ⟨1, 1, 8, 11,
      [[223, 4863], [339, 4979], [455, 5095], [3761, 8401]],
      [133855, 138495]⟩,
    ⟨1, 1, 9, 10,
      [[107, 4747], [310, 4950], [426, 5066], [193, 55873]],
      [133739, 138379]⟩,
    ⟨1, 1, 10, 9,
      [[165, 4805], [194, 4834], [281, 4921], [397, 5037], [426, 5066]],
      [401061, 405701]⟩,
    ⟨1, 1, 11, 12,
      [[252, 4892], [455, 5095], [3848, 8488], [222, 55902], [367, 56047]],
      [133884, 138524]⟩,
    ⟨1, 1, 12, 9,
      [[327, 1254], [443, 1370], [223, 4863], [397, 5037]],
      [401339, 402266]⟩,
    ⟨1, 1, 13, 9,
      [[194, 4834], [310, 4950], [368, 5008], [426, 5066]],
      [401090, 405730]⟩,
    ⟨1, 1, 14, 10,
      [[281, 4921], [310, 4950], [397, 5037], [455, 5095]],
      [534838, 539478]⟩,
    ⟨1, 1, 15, 11,
      [[252, 4892], [339, 4979], [426, 5066], [367, 56047]],
      [401322, 405962]⟩]⟩,
  ⟨2, 0, 1, -1, 1, [(1, 1, 2), (-1, 0, 2)], 1, 1, 2, 1, -1, 0, 2, 1,
   [⟨-2, 4, 0, 20,
      [[3822, 45580, 9390, 112396], [3851, 45609, 9419, 112425], [226, 1152, 5794, 67968], [50, 4690, 66866, 71506]],
      [401122, 402048, 406690, 468864]⟩,
    ⟨-2, 4, 1, 20,
      [[255, 1181, 5823, 67997], [21, 4661, 66837, 71477], [79, 4719, 66895, 71535], [137, 4777, 66953, 71593]],
      [401151, 402077, 406719, 468893]⟩,
    ⟨-2, 4, 2, 21,
      [[3822, 45580, 9390, 112396], [50, 4690, 66866, 71506], [166, 4806, 66982, 71622], [195, 4835, 67011, 71651]],
      [267314, 271954, 334130, 338770]⟩,
    ⟨-2, 4, 3, 21,
      [[166, 4806, 66982, 71622], [282, 4922, 67098, 71738], [3734, 8374, 26005, 30645], [3792, 8432, 26063, 30703]],
      [3734, 8374, 26005, 30645]⟩,
    ⟨-2, 4, 4, 20,
      [[342, 1268, 5910, 68084], [50, 4690, 66866, 71506], [166, 4806, 66982, 71622], [3734, 8374, 26005, 30645]],
      [267606, 268532, 273174, 335348]⟩,
    ⟨-2, 4, 5, 21,
      [[79, 4719, 66895, 71535], [108, 4748, 66924, 71564], [137, 4777, 66953, 71593], [311, 4951, 67127, 71767]],
      [267401, 272041, 334217, 338857]⟩,
    ⟨-2, 4, 6, 22,
      [[3996, 45754, 9564, 112570], [79, 4719, 66895, 71535], [311, 4951, 67127, 71767], [398, 5038, 67214, 71854]],
      [400975, 405615, 467791, 472431]⟩,
    ⟨-2, 4, 7, 25,
      [[4054, 45812, 9622, 112628], [253, 4893, 67069, 71709], [369, 5009, 67185, 71825], [3733, 8373, 70549, 75189]],
      [267633, 272273, 334449, 339089]⟩,
    ⟨-2, 4, 8, 25,
      [[224, 4864, 67040, 71680], [340, 4980, 67156, 71796], [456, 5096, 67272, 71912], [3762, 8402, 70578, 75218]],
      [456, 5096, 67272, 71912]⟩,
    ⟨-2, 4, 9, 22,
      [[108, 4748, 66924, 71564], [311, 4951, 67127, 71767], [427, 5067, 67243, 71883], [3908, 8548, 26179, 30819]],
      [133740, 138380, 200556, 205196]⟩,
    ⟨-2, 4, 10, 22,
      [[166, 4806, 66982, 71622], [195, 4835, 67011, 71651], [282, 4922, 67098, 71738], [398, 5038, 67214, 71854], [427, 5067, 67243, 71883]],
      [401062, 405702, 467878, 472518]⟩,
    ⟨-2, 4, 11, 25,
      [[253, 4893, 67069, 71709], [456, 5096, 67272, 71912], [3849, 8489, 70665, 75305], [3937, 8577, 26208, 30848], [4082, 8722, 26353, 30993]],
      [134088, 138728, 200904, 205544]⟩,
    ⟨-2, 4, 12, 24,
      [[4054, 45812, 9622, 112628], [4170, 45928, 9738, 112744], [224, 4864, 67040, 71680], [398, 5038, 67214, 71854]],
      [267662, 272302, 334478, 339118]⟩,
    ⟨-2, 4, 13, 23,
      [[195, 4835, 67011, 71651], [311, 4951, 67127, 71767], [369, 5009, 67185, 71825], [427, 5067, 67243, 71883]],
      [401091, 405731, 467907, 472547]⟩,
    ⟨-2, 4, 14, 23,
      [[282, 4922, 67098, 71738], [311, 4951, 67127, 71767], [398, 5038, 67214, 71854], [456, 5096, 67272, 71912]],
      [267546, 272186, 334362, 339002]⟩,
    ⟨-2, 4, 15, 24,
      [[253, 4893, 67069, 71709], [340, 4980, 67156, 71796], [427, 5067, 67243, 71883], [4082, 8722, 26353, 30993]],
      [401323, 405963, 468139, 472779]⟩]⟩,
  ⟨1, 0, 1, 0, 0, [(1, 1, 2), (-1, 0, 1), (1, 0, -1)], 1, 1, 2, 1, 0, 0, 0, 0,
   [⟨-1, 3, 0, 14,
      [[110, 1036], [139, 1065], [227, 1153], [51, 4691]],
      [401123, 402049]⟩,
    ⟨-1, 3, 1, 14,
      [[256, 1182], [22, 4662], [80, 4720], [138, 4778]],
      [401152, 402078]⟩,
    ⟨-1, 3, 2, 15,
      [[110, 1036], [51, 4691], [167, 4807], [196, 4836]],
      [267315, 271955]⟩,
    ⟨-1, 3, 3, 16,
      [[167, 4807], [283, 4923], [3719, 8359], [3777, 8417]],
      [133799, 138439]⟩,
    ⟨-1, 3, 4, 14,
      [[343, 1269], [51, 4691], [167, 4807], [3719, 8359]],
      [267607, 268533]⟩,
    ⟨-1, 3, 5, 15,
      [[80, 4720], [109, 4749], [138, 4778], [312, 4952]],
      [267402, 272042]⟩,
    ⟨-1, 3, 6, 16,
      [[284, 1210], [80, 4720], [312, 4952], [399, 5039]],
      [400976, 405616]⟩,
    ⟨-1, 3, 7, 19,
      [[342, 1268], [254, 4894], [370, 5010], [3734, 8374]],
      [267634, 272274]⟩,
    ⟨-1, 3, 8, 19,
      [[225, 4865], [341, 4981], [457, 5097], [3763, 8403]],
      [457, 5097]⟩,
    ⟨-1, 3, 9, 17,
      [[109, 4749], [312, 4952], [428, 5068], [3893, 8533]],
      [133741, 138381]⟩,
    ⟨-1, 3, 10, 16,
      [[167, 4807], [196, 4836], [283, 4923], [399, 5039], [428, 5068]],
      [401063, 405703]⟩,
    ⟨-1, 3, 11, 19,
      [[254, 4894], [457, 5097], [3850, 8490], [3922, 8562], [4067, 8707]],
      [134089, 138729]⟩,
    ⟨-1, 3, 12, 18,
      [[342, 1268], [458, 1384], [225, 4865], [399, 5039]],
      [267663, 272303]⟩,
    ⟨-1, 3, 13, 17,
      [[196, 4836], [312, 4952], [370, 5010], [428, 5068]],
      [401092, 405732]⟩,
    ⟨-1, 3, 14, 17,
      [[283, 4923], [312, 4952], [399, 5039], [457, 5097]],
      [534840, 539480]⟩,
    ⟨-1, 3, 15, 18,
      [[254, 4894], [341, 4981], [428, 5068], [4067, 8707]],
      [401324, 405964]⟩]⟩,
  ⟨1, -1, 1, 0, 0, [(-1, 0, 2), (1, 1, 1), (-1, -1, -1)], -1, 0, 2, 1, 0, 0, 0, 0,
   [⟨-2, 3, 0, 14,
      [[3808, 8448], [3837, 8477], [212, 4852], [52, 4692]],
      [401108, 405748]⟩,
    ⟨-2, 3, 1, 14,
      [[241, 4881], [23, 4663], [81, 4721], [139, 4779]],
      [401137, 405777]⟩,
    ⟨-2, 3, 2, 15,
      [[3808, 8448], [52, 4692], [168, 4808], [197, 4837]],
      [267316, 271956]⟩,
    ⟨-2, 3, 3, 15,
      [[168, 4808], [284, 4924], [22, 11157], [80, 11215]],
      [22, 11157]⟩,
    ⟨-2, 3, 4, 14,
      [[328, 4968], [52, 4692], [168, 4808], [22, 11157]],
      [267592, 272232]⟩,
    ⟨-2, 3, 5, 15,
      [[81, 4721], [110, 4750], [139, 4779], [313, 4953]],
      [267403, 272043]⟩,
    ⟨-2, 3, 6, 16,
      [[3982, 8622], [81, 4721], [313, 4953], [400, 5040]],
      [400977, 405617]⟩,
    ⟨-2, 3, 7, 19,
      [[4040, 8680], [255, 4895], [371, 5011], [21, 55701]],
      [267635, 272275]⟩,
    ⟨-2, 3, 8, 19,
      [[226, 4866], [342, 4982], [458, 5098], [50, 55730]],
      [458, 5098]⟩,
    ⟨-2, 3, 9, 16,
      [[110, 4750], [313, 4953], [429, 5069], [196, 11331]],
      [133742, 138382]⟩,
    ⟨-2, 3, 10, 16,
      [[168, 4808], [197, 4837], [284, 4924], [400, 5040], [429, 5069]],
      [401064, 405704]⟩,
    ⟨-2, 3, 11, 19,
      [[255, 4895], [458, 5098], [137, 55817], [225, 11360], [370, 11505]],
      [134090, 138730]⟩,
    ⟨-2, 3, 12, 18,
      [[4040, 8680], [4156, 8796], [226, 4866], [400, 5040]],
      [267664, 272304]⟩,
    ⟨-2, 3, 13, 17,
      [[197, 4837], [313, 4953], [371, 5011], [429, 5069]],
      [401093, 405733]⟩,
    ⟨-2, 3, 14, 17,
      [[284, 4924], [313, 4953], [400, 5040], [458, 5098]],
      [267548, 272188]⟩,
    ⟨-2, 3, 15, 18,
      [[255, 4895], [342, 4982], [429, 5069], [370, 11505]],
      [401325, 405965]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(1, 1, 1), (-1, -1, -1), (-1, 0, 1), (1, 0, -1)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-1, 2, 0, 8,
      [[96], [125], [213], [53]],
      [401109]⟩,
    ⟨-1, 2, 1, 8,
      [[242], [24], [82], [140]],
      [401138]⟩,
    ⟨-1, 2, 2, 9,
      [[96], [53], [169], [198]],
      [267317]⟩,
    ⟨-1, 2, 3, 10,
      [[169], [285], [7], [65]],
      [133801]⟩,
    ⟨-1, 2, 4, 8,
      [[329], [53], [169], [7]],
      [267593]⟩,
    ⟨-1, 2, 5, 9,
      [[82], [111], [140], [314]],
      [267404]⟩,
    ⟨-1, 2, 6, 10,
      [[270], [82], [314], [401]],
      [400978]⟩,
    ⟨-1, 2, 7, 13,
      [[328], [256], [372], [22]],
      [267636]⟩,
    ⟨-1, 2, 8, 13,
      [[227], [343], [459], [51]],
      [459]⟩,
    ⟨-1, 2, 9, 11,
      [[111], [314], [430], [181]],
      [133743]⟩,
    ⟨-1, 2, 10, 10,
      [[169], [198], [285], [401], [430]],
      [401065]⟩,
    ⟨-1, 2, 11, 13,
      [[256], [459], [138], [210], [355]],
      [134091]⟩,
    ⟨-1, 2, 12, 12,
      [[328], [444], [227], [401]],
      [267665]⟩,
    ⟨-1, 2, 13, 11,
      [[198], [314], [372], [430]],
      [401094]⟩,
    ⟨-1, 2, 14, 11,
      [[285], [314], [401], [459]],
      [534842]⟩,
    ⟨-1, 2, 15, 12,
      [[256], [343], [430], [355]],
      [401326]⟩]⟩,
  ⟨2, -1, 1, -2, 0, [(0, 2, 2), (-1, -1, 2)], 0, 2, 2, 2, -1, -1, 2, 2,
   [⟨-4, 1, 0, 13,
      [[45120, 49760, 111936, 116576], [45149, 49789, 111965, 116605], [678, 46164, 6246, 112980], [54, 4694, 66870, 71510]],
      [401574, 447060, 407142, 513876]⟩,
    ⟨-4, 1, 1, 12,
      [[707, 46193, 6275, 113009], [25, 4665, 66841, 71481], [83, 4723, 66899, 71539], [141, 4781, 66957, 71597]],
      [401603, 447089, 407171, 513905]⟩,
    ⟨-4, 1, 2, 13,
      [[45120, 49760, 111936, 116576], [54, 4694, 66870, 71510], [170, 4810, 66986, 71626], [199, 4839, 67015, 71655]],
      [267318, 271958, 334134, 338774]⟩,
    ⟨-4, 1, 3, 11,
      [[170, 4810, 66986, 71626], [286, 4926, 67102, 71742], [489, 5129, 67305, 71945], [547, 5187, 67363, 72003]],
      [489, 5129, 67305, 71945]⟩,
    ⟨-4, 1, 4, 11,
      [[794, 46280, 6362, 113096], [54, 4694, 66870, 71510], [170, 4810, 66986, 71626], [489, 5129, 67305, 71945]],
      [268058, 313544, 273626, 380360]⟩,
    ⟨-4, 1, 5, 12,
      [[83, 4723, 66899, 71539], [112, 4752, 66928, 71568], [141, 4781, 66957, 71597], [315, 4955, 67131, 71771]],
      [112, 4752, 66928, 71568]⟩,
    ⟨-4, 1, 6, 14,
      [[45294, 49934, 112110, 116750], [83, 4723, 66899, 71539], [315, 4955, 67131, 71771], [402, 5042, 67218, 71858]],
      [400979, 405619, 467795, 472435]⟩,
    ⟨-4, 1, 7, 15,
      [[45352, 49992, 112168, 116808], [257, 4897, 67073, 71713], [373, 5013, 67189, 71829], [4201, 8841, 71017, 75657]],
      [257, 4897, 67073, 71713]⟩,
    ⟨-4, 1, 8, 14,
      [[228, 4868, 67044, 71684], [344, 4984, 67160, 71800], [460, 5100, 67276, 71916], [4230, 8870, 71046, 75686]],
      [344, 4984, 67160, 71800]⟩,
    ⟨-4, 1, 9, 12,
      [[112, 4752, 66928, 71568], [315, 4955, 67131, 71771], [431, 5071, 67247, 71887], [663, 5303, 67479, 72119]],
      [133744, 138384, 200560, 205200]⟩,
    ⟨-4, 1, 10, 13,
      [[170, 4810, 66986, 71626], [199, 4839, 67015, 71655], [286, 4926, 67102, 71742], [402, 5042, 67218, 71858], [431, 5071, 67247, 71887]],
      [401066, 405706, 467882, 472522]⟩,
    ⟨-4, 1, 11, 13,
      [[257, 4897, 67073, 71713], [460, 5100, 67276, 71916], [4317, 8957, 71133, 75773], [692, 5332, 67508, 72148], [837, 5477, 67653, 72293]],
      [692, 5332, 67508, 72148]⟩,
    ⟨-4, 1, 12, 15,
      [[45352, 49992, 112168, 116808], [45468, 50108, 112284, 116924], [228, 4868, 67044, 71684], [402, 5042, 67218, 71858]],
      [267666, 272306, 334482, 339122]⟩,
    ⟨-4, 1, 13, 14,
      [[199, 4839, 67015, 71655], [315, 4955, 67131, 71771], [373, 5013, 67189, 71829], [431, 5071, 67247, 71887]],
      [401211, 405851, 468027, 472667]⟩,
    ⟨-4, 1, 14, 13,
      [[286, 4926, 67102, 71742], [315, 4955, 67131, 71771], [402, 5042, 67218, 71858], [460, 5100, 67276, 71916]],
      [267550, 272190, 334366, 339006]⟩,
    ⟨-4, 1, 15, 13,
      [[257, 4897, 67073, 71713], [344, 4984, 67160, 71800], [431, 5071, 67247, 71887], [837, 5477, 67653, 72293]],
      [134469, 139109, 201285, 205925]⟩,
    ⟨-3, 1, 0, 10,
      [[112, 4752, 66928, 71568], [141, 4781, 66957, 71597], [214, 1156, 5782, 67972], [518, 5158, 67334, 71974]],
      [401110, 402052, 406678, 468868]⟩,
    ⟨-3, 1, 1, 9,
      [[243, 1185, 5811, 68001], [489, 5129, 67305, 71945], [547, 5187, 67363, 72003], [605, 5245, 67421, 72061]],
      [401139, 402081, 406707, 468897]⟩,
    ⟨-3, 1, 2, 10,
      [[112, 4752, 66928, 71568], [518, 5158, 67334, 71974], [634, 5274, 67450, 72090], [663, 5303, 67479, 72119]],
      [267782, 272422, 334598, 339238]⟩,
    ⟨-3, 1, 3, 8,
      [[634, 5274, 67450, 72090], [750, 5390, 67566, 72206], [26, 4666, 22297, 26937], [84, 4724, 22355, 26995]],
      [26, 4666, 22297, 26937]⟩,
    ⟨-3, 1, 4, 8,
      [[330, 1272, 5898, 68088], [518, 5158, 67334, 71974], [634, 5274, 67450, 72090], [26, 4666, 22297, 26937]],
      [267594, 268536, 273162, 335352]⟩,
    ⟨-3, 1, 5, 9,
      [[547, 5187, 67363, 72003], [576, 5216, 67392, 72032], [605, 5245, 67421, 72061], [779, 5419, 67595, 72235]],
      [576, 5216, 67392, 72032]⟩,
    ⟨-3, 1, 6, 11,
      [[286, 4926, 67102, 71742], [547, 5187, 67363, 72003], [779, 5419, 67595, 72235], [866, 5506, 67682, 72322]],
      [401443, 406083, 468259, 472899]⟩,
    ⟨-3, 1, 7, 12,
      [[344, 4984, 67160, 71800], [721, 5361, 67537, 72177], [837, 5477, 67653, 72293], [3738, 8378, 26009, 30649]],
      [721, 5361, 67537, 72177]⟩,
    ⟨-3, 1, 8, 11,
      [[692, 5332, 67508, 72148], [808, 5448, 67624, 72264], [924, 5564, 67740, 72380], [3767, 8407, 26038, 30678]],
      [808, 5448, 67624, 72264]⟩,
    ⟨-3, 1, 9, 9,
      [[576, 5216, 67392, 72032], [779, 5419, 67595, 72235], [895, 5535, 67711, 72351], [200, 4840, 22471, 27111]],
      [134208, 138848, 201024, 205664]⟩,
    ⟨-3, 1, 10, 10,
      [[634, 5274, 67450, 72090], [663, 5303, 67479, 72119], [750, 5390, 67566, 72206], [866, 5506, 67682, 72322], [895, 5535, 67711, 72351]],
      [401530, 406170, 468346, 472986]⟩,
    ⟨-3, 1, 11, 10,
      [[721, 5361, 67537, 72177], [924, 5564, 67740, 72380], [3854, 8494, 26125, 30765], [229, 4869, 22500, 27140], [374, 5014, 22645, 27285]],
      [229, 4869, 22500, 27140]⟩,
    ⟨-3, 1, 12, 12,
      [[344, 4984, 67160, 71800], [460, 5100, 67276, 71916], [692, 5332, 67508, 72148], [866, 5506, 67682, 72322]],
      [268130, 272770, 334946, 339586]⟩,
    ⟨-3, 1, 13, 11,
      [[663, 5303, 67479, 72119], [779, 5419, 67595, 72235], [837, 5477, 67653, 72293], [895, 5535, 67711, 72351]],
      [401675, 406315, 468491, 473131]⟩,
    ⟨-3, 1, 14, 10,
      [[750, 5390, 67566, 72206], [779, 5419, 67595, 72235], [866, 5506, 67682, 72322], [924, 5564, 67740, 72380]],
      [268014, 272654, 334830, 339470]⟩,
    ⟨-3, 1, 15, 10,
      [[721, 5361, 67537, 72177], [808, 5448, 67624, 72264], [895, 5535, 67711, 72351], [374, 5014, 22645, 27285]],
      [134006, 138646, 156277, 160917]⟩]⟩,
  ⟨1, -1, 1, 0, 0, [(0, 2, 2), (-1, -1, 1), (1, 1, -1)], 0, 2, 2, 2, 0, 0, 0, 0,
   [⟨-2, 1, 0, 7,
      [[576, 5216], [605, 5245], [679, 1620], [55, 4695]],
      [401575, 402516]⟩,
    ⟨-2, 1, 1, 6,
      [[708, 1649], [26, 4666], [84, 4724], [142, 4782]],
      [401604, 402545]⟩,
    ⟨-2, 1, 2, 7,
      [[576, 5216], [55, 4695], [171, 4811], [200, 4840]],
      [267319, 271959]⟩,
    ⟨-2, 1, 3, 5,
      [[171, 4811], [287, 4927], [10, 937], [68, 995]],
      [10, 937]⟩,
    ⟨-2, 1, 4, 5,
      [[795, 1736], [55, 4695], [171, 4811], [10, 937]],
      [268059, 269000]⟩,
    ⟨-2, 1, 5, 6,
      [[84, 4724], [113, 4753], [142, 4782], [316, 4956]],
      [113, 4753]⟩,
    ⟨-2, 1, 6, 8,
      [[750, 5390], [84, 4724], [316, 4956], [403, 5043]],
      [400980, 405620]⟩,
    ⟨-2, 1, 7, 9,
      [[808, 5448], [258, 4898], [374, 5014], [9, 4649]],
      [258, 4898]⟩,
    ⟨-2, 1, 8, 8,
      [[229, 4869], [345, 4985], [461, 5101], [38, 4678]],
      [345, 4985]⟩,
    ⟨-2, 1, 9, 6,
      [[113, 4753], [316, 4956], [432, 5072], [184, 1111]],
      [133745, 138385]⟩,
    ⟨-2, 1, 10, 7,
      [[171, 4811], [200, 4840], [287, 4927], [403, 5043], [432, 5072]],
      [401067, 405707]⟩,
    ⟨-2, 1, 11, 7,
      [[258, 4898], [461, 5101], [125, 4765], [213, 1140], [358, 1285]],
      [358, 1285]⟩,
    ⟨-2, 1, 12, 9,
      [[808, 5448], [924, 5564], [229, 4869], [403, 5043]],
      [267667, 272307]⟩,
    ⟨-2, 1, 13, 8,
      [[200, 4840], [316, 4956], [374, 5014], [432, 5072]],
      [401212, 405852]⟩,
    ⟨-2, 1, 14, 7,
      [[287, 4927], [316, 4956], [403, 5043], [461, 5101]],
      [267551, 272191]⟩,
    ⟨-2, 1, 15, 7,
      [[258, 4898], [345, 4985], [432, 5072], [358, 1285]],
      [133990, 134917]⟩]⟩,
  ⟨2, -2, 0, 0, -1, [(-1, 0, 2), (0, -2, 2)], -1, 0, 2, 2, 0, -2, 2, 2,
   [⟨-3, -1, 0, 19,
      [[4290, 8930, 71106, 75746], [4319, 8959, 71135, 75775], [44774, 49414, 111590, 116230], [56, 4696, 66872, 71512]],
      [271554, 276194, 338370, 343010]⟩,
    ⟨-3, -1, 1, 18,
      [[44803, 49443, 111619, 116259], [27, 4667, 66843, 71483], [85, 4725, 66901, 71541], [143, 4783, 66959, 71599]],
      [133717, 138357, 200533, 205173]⟩,
    ⟨-3, -1, 2, 17,
      [[4290, 8930, 71106, 75746], [56, 4696, 66872, 71512], [172, 4812, 66988, 71628], [201, 4841, 67017, 71657]],
      [172, 4812, 66988, 71628]⟩,
    ⟨-3, -1, 3, 15,
      [[172, 4812, 66988, 71628], [288, 4928, 67104, 71744], [491, 5131, 67307, 71947], [549, 5189, 67365, 72005]],
      [288, 4928, 67104, 71744]⟩,
    ⟨-3, -1, 4, 17,
      [[44890, 49530, 111706, 116346], [56, 4696, 66872, 71512], [172, 4812, 66988, 71628], [491, 5131, 67307, 71947]],
      [267436, 272076, 334252, 338892]⟩,
    ⟨-3, -1, 5, 16,
      [[85, 4725, 66901, 71541], [114, 4754, 66930, 71570], [143, 4783, 66959, 71599], [317, 4957, 67133, 71773]],
      [114, 4754, 66930, 71570]⟩,
    ⟨-3, -1, 6, 16,
      [[4464, 9104, 71280, 75920], [85, 4725, 66901, 71541], [317, 4957, 67133, 71773], [404, 5044, 67220, 71860]],
      [133949, 138589, 200765, 205405]⟩,
    ⟨-3, -1, 7, 14,
      [[4522, 9162, 71338, 75978], [259, 4899, 67075, 71715], [375, 5015, 67191, 71831], [11, 4651, 22299, 26939]],
      [259, 4899, 67075, 71715]⟩,
    ⟨-3, -1, 8, 13,
      [[230, 4870, 67046, 71686], [346, 4986, 67162, 71802], [462, 5102, 67278, 71918], [40, 4680, 22328, 26968]],
      [346, 4986, 67162, 71802]⟩,
    ⟨-3, -1, 9, 14,
      [[114, 4754, 66930, 71570], [317, 4957, 67133, 71773], [433, 5073, 67249, 71889], [665, 5305, 67481, 72121]],
      [665, 5305, 67481, 72121]⟩,
    ⟨-3, -1, 10, 15,
      [[172, 4812, 66988, 71628], [201, 4841, 67017, 71657], [288, 4928, 67104, 71744], [404, 5044, 67220, 71860], [433, 5073, 67249, 71889]],
      [133920, 138560, 200736, 205376]⟩,
    ⟨-3, -1, 11, 12,
      [[259, 4899, 67075, 71715], [462, 5102, 67278, 71918], [127, 4767, 22415, 27055], [694, 5334, 67510, 72150], [839, 5479, 67655, 72295]],
      [127, 4767, 22415, 27055]⟩,
    ⟨-3, -1, 12, 15,
      [[4522, 9162, 71338, 75978], [4638, 9278, 71454, 76094], [230, 4870, 67046, 71686], [404, 5044, 67220, 71860]],
      [267494, 272134, 334310, 338950]⟩,
    ⟨-3, -1, 13, 15,
      [[201, 4841, 67017, 71657], [317, 4957, 67133, 71773], [375, 5015, 67191, 71831], [433, 5073, 67249, 71889]],
      [267697, 272337, 334513, 339153]⟩,
    ⟨-3, -1, 14, 14,
      [[288, 4928, 67104, 71744], [317, 4957, 67133, 71773], [404, 5044, 67220, 71860], [462, 5102, 67278, 71918]],
      [267726, 272366, 334542, 339182]⟩,
    ⟨-3, -1, 15, 13,
      [[259, 4899, 67075, 71715], [346, 4986, 67162, 71802], [433, 5073, 67249, 71889], [839, 5479, 67655, 72295]],
      [133978, 138618, 200794, 205434]⟩,
    ⟨-2, -1, 0, 16,
      [[114, 4754, 66930, 71570], [143, 4783, 66959, 71599], [45238, 49878, 112054, 116694], [520, 5160, 67336, 71976]],
      [267378, 272018, 334194, 338834]⟩,
    ⟨-2, -1, 1, 15,
      [[45267, 49907, 112083, 116723], [491, 5131, 67307, 71947], [549, 5189, 67365, 72005], [607, 5247, 67423, 72063]],
      [134181, 138821, 200997, 205637]⟩,
    ⟨-2, -1, 2, 14,
      [[114, 4754, 66930, 71570], [520, 5160, 67336, 71976], [636, 5276, 67452, 72092], [665, 5305, 67481, 72121]],
      [636, 5276, 67452, 72092]⟩,
    ⟨-2, -1, 3, 12,
      [[636, 5276, 67452, 72092], [752, 5392, 67568, 72208], [28, 955, 5596, 67771], [86, 1013, 5654, 67829]],
      [752, 5392, 67568, 72208]⟩,
    ⟨-2, -1, 4, 14,
      [[45354, 49994, 112170, 116810], [520, 5160, 67336, 71976], [636, 5276, 67452, 72092], [28, 955, 5596, 67771]],
      [267900, 272540, 334716, 339356]⟩,
    ⟨-2, -1, 5, 13,
      [[549, 5189, 67365, 72005], [578, 5218, 67394, 72034], [607, 5247, 67423, 72063], [781, 5421, 67597, 72237]],
      [578, 5218, 67394, 72034]⟩,
    ⟨-2, -1, 6, 13,
      [[288, 4928, 67104, 71744], [549, 5189, 67365, 72005], [781, 5421, 67597, 72237], [868, 5508, 67684, 72324]],
      [134413, 139053, 201229, 205869]⟩,
    ⟨-2, -1, 7, 11,
      [[346, 4986, 67162, 71802], [723, 5363, 67539, 72179], [839, 5479, 67655, 72295], [476, 1403, 22763, 27403]],
      [723, 5363, 67539, 72179]⟩,
    ⟨-2, -1, 8, 10,
      [[694, 5334, 67510, 72150], [810, 5450, 67626, 72266], [926, 5566, 67742, 72382], [505, 1432, 22792, 27432]],
      [810, 5450, 67626, 72266]⟩,
    ⟨-2, -1, 9, 11,
      [[578, 5218, 67394, 72034], [781, 5421, 67597, 72237], [897, 5537, 67713, 72353], [202, 1129, 5770, 67945]],
      [202, 1129, 5770, 67945]⟩,
    ⟨-2, -1, 10, 12,
      [[636, 5276, 67452, 72092], [665, 5305, 67481, 72121], [752, 5392, 67568, 72208], [868, 5508, 67684, 72324], [897, 5537, 67713, 72353]],
      [134384, 139024, 201200, 205840]⟩,
    ⟨-2, -1, 11, 9,
      [[723, 5363, 67539, 72179], [926, 5566, 67742, 72382], [592, 1519, 22879, 27519], [231, 1158, 5799, 67974], [376, 1303, 5944, 68119]],
      [592, 1519, 22879, 27519]⟩,
    ⟨-2, -1, 12, 12,
      [[346, 4986, 67162, 71802], [462, 5102, 67278, 71918], [694, 5334, 67510, 72150], [868, 5508, 67684, 72324]],
      [267958, 272598, 334774, 339414]⟩,
    ⟨-2, -1, 13, 12,
      [[665, 5305, 67481, 72121], [781, 5421, 67597, 72237], [839, 5479, 67655, 72295], [897, 5537, 67713, 72353]],
      [268161, 272801, 334977, 339617]⟩,
    ⟨-2, -1, 14, 11,
      [[752, 5392, 67568, 72208], [781, 5421, 67597, 72237], [868, 5508, 67684, 72324], [926, 5566, 67742, 72382]],
      [268190, 272830, 335006, 339646]⟩,
    ⟨-2, -1, 15, 10,
      [[723, 5363, 67539, 72179], [810, 5450, 67626, 72266], [897, 5537, 67713, 72353], [376, 1303, 5944, 68119]],
      [134442, 139082, 201258, 205898]⟩]⟩,
  ⟨1, 0, -1, 0, 0, [(0, -2, 2), (-1, 0, 1), (1, 0, -1)], 0, -2, 2, 2, 0, 0, 0, 0,
   [⟨-1, -1, 0, 13,
      [[578, 56258], [607, 56287], [3943, 8583], [57, 4697]],
      [267842, 323522]⟩,
    ⟨-1, -1, 1, 12,
      [[3972, 8612], [28, 4668], [86, 4726], [144, 4784]],
      [133718, 138358]⟩,
    ⟨-1, -1, 2, 11,
      [[578, 56258], [57, 4697], [173, 4813], [202, 4842]],
      [173, 4813]⟩,
    ⟨-1, -1, 3, 10,
      [[173, 4813], [289, 4929], [2, 929], [60, 987]],
      [289, 4929]⟩,
    ⟨-1, -1, 4, 11,
      [[4059, 8699], [57, 4697], [173, 4813], [2, 929]],
      [267437, 272077]⟩,
    ⟨-1, -1, 5, 10,
      [[86, 4726], [115, 4755], [144, 4784], [318, 4958]],
      [318, 4958]⟩,
    ⟨-1, -1, 6, 10,
      [[752, 56432], [86, 4726], [318, 4958], [405, 5045]],
      [133950, 138590]⟩,
    ⟨-1, -1, 7, 8,
      [[810, 56490], [260, 4900], [376, 5016], [12, 956]],
      [260, 4900]⟩,
    ⟨-1, -1, 8, 7,
      [[231, 4871], [347, 4987], [463, 5103], [41, 985]],
      [347, 4987]⟩,
    ⟨-1, -1, 9, 9,
      [[115, 4755], [318, 4958], [434, 5074], [176, 1103]],
      [434, 5074]⟩,
    ⟨-1, -1, 10, 9,
      [[173, 4813], [202, 4842], [289, 4929], [405, 5045], [434, 5074]],
      [134066, 138706]⟩,
    ⟨-1, -1, 11, 6,
      [[260, 4900], [463, 5103], [128, 1072], [205, 1132], [350, 1277]],
      [128, 1072]⟩,
    ⟨-1, -1, 12, 9,
      [[810, 56490], [926, 56606], [231, 4871], [405, 5045]],
      [267495, 272135]⟩,
    ⟨-1, -1, 13, 9,
      [[202, 4842], [318, 4958], [376, 5016], [434, 5074]],
      [267698, 272338]⟩,
    ⟨-1, -1, 14, 8,
      [[289, 4929], [318, 4958], [405, 5045], [463, 5103]],
      [267727, 272367]⟩,
    ⟨-1, -1, 15, 7,
      [[260, 4900], [347, 4987], [434, 5074], [350, 1277]],
      [133979, 138619]⟩]⟩]

/-- A packed certificate entry: side bit, test index, coefficient. -/
def cc (n : ℕ) : Bool × ℕ × ℕ := (n % 2 == 1, n / 2 % 8, n / 16)

set_option maxRecDepth 100000 in
def certsData : List (List (List (Bool × ℕ × ℕ))) := [
  [[],[cc 20,cc 21],[cc 20,cc 21],[cc 18,cc 20,cc 21],[cc 18,cc 20,cc 21],[cc 18,cc 21],[cc 18,cc 21],[cc 22,cc 21],[cc 22,cc 21],[cc 16,cc 22,cc 21],[cc 16,cc 22,cc 21],[cc 16,cc 21],[cc 16,cc 21],[cc 18,cc 19],[cc 18,cc 19],[cc 18,cc 17],[cc 18,cc 21],[cc 36,cc 17],[cc 36,cc 17],[cc 18,cc 17],[cc 18,cc 19],[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 17],[cc 16,cc 21],[cc 38,cc 17],[cc 38,cc 17],[cc 16,cc 17],[cc 16,cc 19]],
  [[cc 20,cc 21],[],[cc 20,cc 23],[cc 18,cc 20,cc 17],[cc 18,cc 20,cc 17],[cc 18,cc 21],[cc 18,cc 21],[cc 20,cc 21],[cc 20,cc 21],[cc 16,cc 20,cc 21],[cc 16,cc 20,cc 21],[cc 16,cc 21],[cc 16,cc 21],[cc 18,cc 19],[cc 18,cc 19],[cc 18,cc 17],[cc 18,cc 21],[cc 18,cc 20,cc 19],[cc 18,cc 20,cc 19],[cc 18,cc 17],[cc 18,cc 19],[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 17],[cc 16,cc 21],[cc 36,cc 17],[cc 36,cc 17],[cc 16,cc 17],[cc 16,cc 19]],
  [[cc 20,cc 21],[cc 22,cc 21],[],[cc 18,cc 20,cc 17],[cc 18,cc 20,cc 17],[cc 18,cc 21],[cc 18,cc 21],[cc 20,cc 21],[cc 20,cc 21],[cc 16,cc 20,cc 21],[cc 16,cc 20,cc 21],[cc 16,cc 21],[cc 16,cc 21],[cc 18,cc 19],[cc 18,cc 19],[cc 18,cc 17],[cc 18,cc 21],[cc 18,cc 20,cc 19],[cc 18,cc 20,cc 19],[cc 18,cc 17],[cc 18,cc 19],[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 17],[cc 16,cc 21],[cc 36,cc 17],[cc 36,cc 17],[cc 16,cc 17],[cc 16,cc 19]],
  [[cc 16,cc 20,cc 35],[cc 16,cc 20,cc 35],[cc 16,cc 20,cc 35],[],[cc 20,cc 23],[cc 18,cc 20,cc 33],[cc 18,cc 20,cc 33],[cc 16,cc 20,cc 33],[cc 16,cc 20,cc 33],[cc 20,cc 21],[cc 20,cc 21],[cc 16,cc 20,cc 37],[cc 16,cc 20,cc 37],[cc 16,cc 17],[cc 16,cc 17],[cc 16,cc 19],[cc 16,cc 17],[cc 18,cc 19],[cc 18,cc 19],[cc 18,cc 20,cc 19],[cc 16,cc 20,cc 37],[cc 18,cc 17],[cc 18,cc 17],[cc 18,cc 19],[cc 18,cc 17],[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 20,cc 33],[cc 16,cc 20,cc 35]],
  [[cc 16,cc 20,cc 35],[cc 16,cc 20,cc 35],[cc 16,cc 20,cc 35],[cc 22,cc 21],[],[cc 18,cc 20,cc 33],[cc 18,cc 20,cc 33],[cc 16,cc 20,cc 33],[cc 16,cc 20,cc 33],[cc 20,cc 21],[cc 20,cc 21],[cc 16,cc 20,cc 37],[cc 16,cc 20,cc 37],[cc 16,cc 17],[cc 16,cc 17],[cc 16,cc 19],[cc 16,cc 17],[cc 18,cc 19],[cc 18,cc 19],[cc 18,cc 20,cc 19],[cc 18,cc 20,cc 17],[cc 18,cc 17],[cc 18,cc 17],[cc 18,cc 19],[cc 18,cc 17],[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 20,cc 33],[cc 16,cc 20,cc 35]],
  [[cc 20,cc 19],[cc 16,cc 21],[cc 16,cc 21],[cc 16,cc 20,cc 19],[cc 16,cc 20,cc 19],[],[cc 20,cc 23],[cc 18,cc 21],[cc 18,cc 21],[cc 16,cc 20,cc 17],[cc 16,cc 20,cc 17],[cc 20,cc 21],[cc 20,cc 21],[cc 16,cc 20,cc 17],[cc 20,cc 21],[cc 16,cc 20,cc 19],[cc 20,cc 23],[cc 32,cc 17],[cc 32,cc 17],[cc 34,cc 19],[cc 34,cc 17],[cc 20,cc 19],[cc 20,cc 19],[cc 20,cc 17],[cc 20,cc 21],[cc 34,cc 17],[cc 34,cc 17],[cc 32,cc 19],[cc 32,cc 17]],
  [[cc 20,cc 19],[cc 16,cc 21],[cc 16,cc 21],[cc 16,cc 20,cc 19],[cc 16,cc 20,cc 19],[cc 22,cc 21],[],[cc 18,cc 21],[cc 18,cc 21],[cc 16,cc 20,cc 17],[cc 16,cc 20,cc 17],[cc 20,cc 21],[cc 20,cc 21],[cc 16,cc 20,cc 17],[cc 16,cc 20,cc 17],[cc 16,cc 20,cc 19],[cc 16,cc 20,cc 17],[cc 32,cc 17],[cc 32,cc 17],[cc 34,cc 19],[cc 34,cc 17],[cc 20,cc 19],[cc 20,cc 19],[cc 20,cc 17],[cc 20,cc 21],[cc 34,cc 17],[cc 34,cc 17],[cc 32,cc 19],[cc 32,cc 17]],
  [[cc 20,cc 23],[cc 20,cc 21],[cc 20,cc 21],[cc 16,cc 20,cc 21],[cc 16,cc 20,cc 21],[cc 16,cc 21],[cc 16,cc 21],[],[cc 20,cc 23],[cc 18,cc 20,cc 17],[cc 18,cc 20,cc 17],[cc 18,cc 21],[cc 18,cc 21],[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 17],[cc 16,cc 21],[cc 36,cc 17],[cc 36,cc 17],[cc 16,cc 17],[cc 16,cc 19],[cc 18,cc 19],[cc 18,cc 19],[cc 18,cc 17],[cc 18,cc 21],[cc 18,cc 20,cc 19],[cc 18,cc 20,cc 19],[cc 18,cc 17],[cc 18,cc 19]],
  [[cc 20,cc 23],[cc 20,cc 21],[cc 20,cc 21],[cc 16,cc 20,cc 21],[cc 16,cc 20,cc 21],[cc 16,cc 21],[cc 16,cc 21],[cc 22,cc 21],[],[cc 18,cc 20,cc 17],[cc 18,cc 20,cc 17],[cc 18,cc 21],[cc 18,cc 21],[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 17],[cc 16,cc 21],[cc 36,cc 17],[cc 36,cc 17],[cc 16,cc 17],[cc 16,cc 19],[cc 18,cc 19],[cc 18,cc 19],[cc 18,cc 17],[cc 18,cc 21],[cc 18,cc 20,cc 19],[cc 18,cc 20,cc 19],[cc 18,cc 17],[cc 18,cc 19]],
  [[cc 16,cc 20,cc 33],[cc 16,cc 20,cc 33],[cc 16,cc 20,cc 33],[cc 20,cc 21],[cc 20,cc 21],[cc 16,cc 20,cc 37],[cc 16,cc 20,cc 37],[cc 16,cc 20,cc 35],[cc 16,cc 20,cc 35],[],[cc 20,cc 23],[cc 18,cc 20,cc 33],[cc 18,cc 20,cc 33],[cc 18,cc 17],[cc 18,cc 17],[cc 18,cc 19],[cc 18,cc 17],[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 20,cc 33],[cc 16,cc 20,cc 35],[cc 16,cc 17],[cc 16,cc 17],[cc 16,cc 19],[cc 16,cc 17],[cc 18,cc 19],[cc 18,cc 19],[cc 18,cc 20,cc 19],[cc 16,cc 20,cc 37]],
  [[cc 16,cc 20,cc 33],[cc 16,cc 20,cc 33],[cc 16,cc 20,cc 33],[cc 20,cc 21],[cc 20,cc 21],[cc 16,cc 20,cc 37],[cc 16,cc 20,cc 37],[cc 16,cc 20,cc 35],[cc 16,cc 20,cc 35],[cc 22,cc 21],[],[cc 18,cc 20,cc 33],[cc 18,cc 20,cc 33],[cc 18,cc 17],[cc 18,cc 17],[cc 18,cc 19],[cc 18,cc 17],[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 20,cc 33],[cc 16,cc 20,cc 35],[cc 16,cc 17],[cc 16,cc 17],[cc 16,cc 19],[cc 16,cc 17],[cc 18,cc 19],[cc 18,cc 19],[cc 18,cc 20,cc 19],[cc 18,cc 20,cc 17]],
  [[cc 20,cc 17],[cc 18,cc 21],[cc 18,cc 21],[cc 16,cc 20,cc 17],[cc 16,cc 20,cc 17],[cc 20,cc 21],[cc 20,cc 21],[cc 16,cc 21],[cc 16,cc 21],[cc 16,cc 20,cc 19],[cc 16,cc 20,cc 19],[],[cc 20,cc 23],[cc 20,cc 19],[cc 20,cc 19],[cc 20,cc 17],[cc 20,cc 21],[cc 34,cc 17],[cc 34,cc 17],[cc 32,cc 19],[cc 32,cc 17],[cc 16,cc 20,cc 17],[cc 20,cc 21],[cc 16,cc 20,cc 19],[cc 20,cc 23],[cc 32,cc 17],[cc 32,cc 17],[cc 34,cc 19],[cc 34,cc 17]],
  [[cc 20,cc 17],[cc 18,cc 21],[cc 18,cc 21],[cc 16,cc 20,cc 17],[cc 16,cc 20,cc 17],[cc 20,cc 21],[cc 20,cc 21],[cc 16,cc 21],[cc 16,cc 21],[cc 16,cc 20,cc 19],[cc 16,cc 20,cc 19],[cc 22,cc 21],[],[cc 20,cc 19],[cc 20,cc 19],[cc 20,cc 17],[cc 20,cc 21],[cc 34,cc 17],[cc 34,cc 17],[cc 32,cc 19],[cc 32,cc 17],[cc 16,cc 20,cc 17],[cc 16,cc 20,cc 17],[cc 16,cc 20,cc 19],[cc 16,cc 20,cc 17],[cc 32,cc 17],[cc 32,cc 17],[cc 34,cc 19],[cc 34,cc 17]],
  [[cc 18,cc 19],[cc 18,cc 19],[cc 18,cc 19],[cc 16,cc 17],[cc 16,cc 17],[cc 16,cc 18,cc 17],[cc 16,cc 18,cc 17],[cc 18,cc 17],[cc 18,cc 17],[cc 16,cc 19],[cc 16,cc 19],[cc 18,cc 21],[cc 18,cc 21],[],[cc 18,cc 21],[cc 16,cc 21],[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 19],[cc 32,cc 34,cc 19],[cc 18,cc 21],[cc 16,cc 17],[cc 16,cc 17],[cc 16,cc 19],[cc 16,cc 17],[cc 32,cc 34,cc 17],[cc 16,cc 21],[cc 18,cc 17],[cc 18,cc 19]],
  [[cc 18,cc 19],[cc 18,cc 19],[cc 18,cc 19],[cc 16,cc 17],[cc 16,cc 17],[cc 20,cc 21],[cc 16,cc 18,cc 17],[cc 18,cc 17],[cc 18,cc 17],[cc 16,cc 19],[cc 16,cc 19],[cc 18,cc 21],[cc 18,cc 21],[cc 20,cc 19],[],[cc 16,cc 21],[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 19],[cc 20,cc 17],[cc 32,cc 34,cc 17],[cc 16,cc 17],[cc 16,cc 17],[cc 16,cc 19],[cc 16,cc 17],[cc 32,cc 34,cc 17],[cc 16,cc 21],[cc 18,cc 17],[cc 18,cc 19]],
  [[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 19],[cc 18,cc 17],[cc 18,cc 17],[cc 16,cc 18,cc 17],[cc 16,cc 18,cc 17],[cc 16,cc 17],[cc 16,cc 17],[cc 18,cc 19],[cc 18,cc 19],[cc 16,cc 21],[cc 16,cc 21],[cc 20,cc 17],[cc 16,cc 21],[],[cc 16,cc 23],[cc 18,cc 19],[cc 18,cc 19],[cc 32,cc 34,cc 19],[cc 16,cc 21],[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 17],[cc 16,cc 21],[cc 20,cc 19],[cc 32,cc 34,cc 17],[cc 16,cc 17],[cc 16,cc 19]],
  [[cc 20,cc 19],[cc 20,cc 19],[cc 20,cc 19],[cc 16,cc 17],[cc 16,cc 17],[cc 22,cc 21],[cc 16,cc 20,cc 17],[cc 20,cc 17],[cc 20,cc 17],[cc 16,cc 19],[cc 16,cc 19],[cc 20,cc 21],[cc 20,cc 21],[cc 18,cc 17],[cc 18,cc 17],[cc 22,cc 17],[],[cc 16,cc 19],[cc 16,cc 19],[cc 22,cc 17],[cc 32,cc 36,cc 17],[cc 16,cc 17],[cc 16,cc 17],[cc 16,cc 19],[cc 16,cc 17],[cc 18,cc 19],[cc 32,cc 36,cc 17],[cc 20,cc 17],[cc 20,cc 19]],
  [[cc 16,cc 37],[cc 16,cc 34,cc 35],[cc 16,cc 34,cc 35],[cc 18,cc 19],[cc 18,cc 19],[cc 16,cc 33],[cc 16,cc 33],[cc 16,cc 37],[cc 16,cc 37],[cc 18,cc 17],[cc 18,cc 17],[cc 16,cc 35],[cc 16,cc 35],[cc 18,cc 17],[cc 18,cc 17],[cc 18,cc 19],[cc 18,cc 17],[],[cc 18,cc 21],[cc 16,cc 19],[cc 16,cc 17],[cc 16,cc 34,cc 35],[cc 16,cc 34,cc 35],[cc 18,cc 21],[cc 18,cc 19],[cc 16,cc 17],[cc 16,cc 17],[cc 16,cc 34,cc 33],[cc 16,cc 34,cc 35]],
  [[cc 16,cc 37],[cc 16,cc 34,cc 35],[cc 16,cc 34,cc 35],[cc 18,cc 19],[cc 18,cc 19],[cc 16,cc 33],[cc 16,cc 33],[cc 16,cc 37],[cc 16,cc 37],[cc 18,cc 17],[cc 18,cc 17],[cc 16,cc 35],[cc 16,cc 35],[cc 18,cc 17],[cc 18,cc 17],[cc 18,cc 19],[cc 18,cc 17],[cc 20,cc 19],[],[cc 16,cc 19],[cc 16,cc 17],[cc 20,cc 17],[cc 20,cc 17],[cc 16,cc 34,cc 33],[cc 16,cc 34,cc 37],[cc 16,cc 17],[cc 16,cc 17],[cc 16,cc 34,cc 33],[cc 16,cc 34,cc 35]],
  [[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 19],[cc 32,cc 18,cc 35],[cc 32,cc 18,cc 35],[cc 18,cc 35],[cc 18,cc 35],[cc 16,cc 17],[cc 16,cc 17],[cc 32,cc 18,cc 33],[cc 32,cc 18,cc 33],[cc 16,cc 21],[cc 16,cc 21],[cc 32,cc 18,cc 33],[cc 16,cc 21],[cc 32,cc 18,cc 35],[cc 16,cc 23],[cc 18,cc 17],[cc 18,cc 17],[],[cc 16,cc 21],[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 17],[cc 16,cc 21],[cc 32,cc 18,cc 35],[cc 32,cc 18,cc 35],[cc 16,cc 17],[cc 16,cc 19]],
  [[cc 16,cc 39],[cc 16,cc 37],[cc 16,cc 37],[cc 16,cc 34,cc 35],[cc 16,cc 34,cc 35],[cc 16,cc 35],[cc 16,cc 35],[cc 18,cc 17],[cc 18,cc 17],[cc 16,cc 34,cc 33],[cc 16,cc 34,cc 33],[cc 16,cc 33],[cc 16,cc 33],[cc 20,cc 19],[cc 16,cc 34,cc 33],[cc 20,cc 17],[cc 16,cc 34,cc 33],[cc 16,cc 17],[cc 16,cc 17],[cc 20,cc 17],[],[cc 18,cc 19],[cc 18,cc 19],[cc 18,cc 17],[cc 18,cc 21],[cc 16,cc 34,cc 35],[cc 16,cc 34,cc 35],[cc 16,cc 19],[cc 16,cc 17]],
  [[cc 18,cc 17],[cc 18,cc 17],[cc 18,cc 17],[cc 16,cc 19],[cc 16,cc 19],[cc 18,cc 21],[cc 18,cc 21],[cc 18,cc 19],[cc 18,cc 19],[cc 16,cc 17],[cc 16,cc 17],[cc 16,cc 18,cc 17],[cc 16,cc 18,cc 17],[cc 16,cc 17],[cc 16,cc 17],[cc 16,cc 19],[cc 16,cc 17],[cc 32,cc 34,cc 17],[cc 16,cc 21],[cc 18,cc 17],[cc 18,cc 19],[],[cc 18,cc 21],[cc 16,cc 21],[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 19],[cc 32,cc 34,cc 19],[cc 18,cc 21]],
  [[cc 18,cc 17],[cc 18,cc 17],[cc 18,cc 17],[cc 16,cc 19],[cc 16,cc 19],[cc 18,cc 21],[cc 18,cc 21],[cc 18,cc 19],[cc 18,cc 19],[cc 16,cc 17],[cc 16,cc 17],[cc 20,cc 21],[cc 16,cc 18,cc 17],[cc 16,cc 17],[cc 16,cc 17],[cc 16,cc 19],[cc 16,cc 17],[cc 32,cc 34,cc 17],[cc 16,cc 21],[cc 18,cc 17],[cc 18,cc 19],[cc 20,cc 19],[],[cc 16,cc 21],[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 19],[cc 20,cc 17],[cc 32,cc 34,cc 17]],
  [[cc 16,cc 17],[cc 16,cc 17],[cc 16,cc 17],[cc 18,cc 19],[cc 18,cc 19],[cc 16,cc 21],[cc 16,cc 21],[cc 16,cc 19],[cc 16,cc 19],[cc 18,cc 17],[cc 18,cc 17],[cc 16,cc 18,cc 17],[cc 16,cc 18,cc 17],[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 17],[cc 16,cc 21],[cc 20,cc 19],[cc 32,cc 34,cc 17],[cc 16,cc 17],[cc 16,cc 19],[cc 20,cc 17],[cc 16,cc 21],[],[cc 16,cc 23],[cc 18,cc 19],[cc 18,cc 19],[cc 32,cc 34,cc 19],[cc 16,cc 21]],
  [[cc 20,cc 17],[cc 20,cc 17],[cc 20,cc 17],[cc 16,cc 19],[cc 16,cc 19],[cc 20,cc 21],[cc 20,cc 21],[cc 20,cc 19],[cc 20,cc 19],[cc 16,cc 17],[cc 16,cc 17],[cc 22,cc 21],[cc 16,cc 20,cc 17],[cc 16,cc 17],[cc 16,cc 17],[cc 16,cc 19],[cc 16,cc 17],[cc 18,cc 19],[cc 32,cc 36,cc 17],[cc 20,cc 17],[cc 20,cc 19],[cc 18,cc 17],[cc 18,cc 17],[cc 22,cc 17],[],[cc 16,cc 19],[cc 16,cc 19],[cc 22,cc 17],[cc 32,cc 36,cc 17]],
  [[cc 16,cc 39],[cc 16,cc 37],[cc 16,cc 37],[cc 18,cc 17],[cc 18,cc 17],[cc 16,cc 35],[cc 16,cc 35],[cc 16,cc 34,cc 35],[cc 16,cc 34,cc 35],[cc 18,cc 19],[cc 18,cc 19],[cc 16,cc 33],[cc 16,cc 33],[cc 16,cc 34,cc 35],[cc 16,cc 34,cc 35],[cc 18,cc 21],[cc 18,cc 19],[cc 16,cc 17],[cc 16,cc 17],[cc 16,cc 34,cc 33],[cc 16,cc 34,cc 35],[cc 18,cc 17],[cc 18,cc 17],[cc 18,cc 19],[cc 18,cc 17],[],[cc 18,cc 21],[cc 16,cc 19],[cc 16,cc 17]],
  [[cc 16,cc 39],[cc 16,cc 37],[cc 16,cc 37],[cc 18,cc 17],[cc 18,cc 17],[cc 16,cc 35],[cc 16,cc 35],[cc 16,cc 34,cc 35],[cc 16,cc 34,cc 35],[cc 18,cc 19],[cc 18,cc 19],[cc 16,cc 33],[cc 16,cc 33],[cc 20,cc 17],[cc 20,cc 17],[cc 16,cc 34,cc 33],[cc 16,cc 34,cc 37],[cc 16,cc 17],[cc 16,cc 17],[cc 16,cc 34,cc 33],[cc 16,cc 34,cc 35],[cc 18,cc 17],[cc 18,cc 17],[cc 18,cc 19],[cc 18,cc 17],[cc 20,cc 19],[],[cc 16,cc 19],[cc 16,cc 17]],
  [[cc 16,cc 17],[cc 16,cc 17],[cc 16,cc 17],[cc 32,cc 18,cc 33],[cc 32,cc 18,cc 33],[cc 16,cc 21],[cc 16,cc 21],[cc 16,cc 19],[cc 16,cc 19],[cc 32,cc 18,cc 35],[cc 32,cc 18,cc 35],[cc 18,cc 35],[cc 18,cc 35],[cc 16,cc 19],[cc 16,cc 19],[cc 16,cc 17],[cc 16,cc 21],[cc 32,cc 18,cc 35],[cc 32,cc 18,cc 35],[cc 16,cc 17],[cc 16,cc 19],[cc 32,cc 18,cc 33],[cc 16,cc 21],[cc 32,cc 18,cc 35],[cc 16,cc 23],[cc 18,cc 17],[cc 18,cc 17],[],[cc 16,cc 21]],
  [[cc 16,cc 37],[cc 18,cc 17],[cc 18,cc 17],[cc 16,cc 34,cc 33],[cc 16,cc 34,cc 33],[cc 16,cc 33],[cc 16,cc 33],[cc 16,cc 37],[cc 16,cc 37],[cc 16,cc 34,cc 35],[cc 16,cc 34,cc 35],[cc 16,cc 35],[cc 16,cc 35],[cc 18,cc 19],[cc 18,cc 19],[cc 18,cc 17],[cc 18,cc 21],[cc 16,cc 34,cc 35],[cc 16,cc 34,cc 35],[cc 16,cc 19],[cc 16,cc 17],[cc 20,cc 19],[cc 16,cc 34,cc 33],[cc 20,cc 17],[cc 16,cc 34,cc 33],[cc 16,cc 17],[cc 16,cc 17],[cc 20,cc 17],[]]]

def cfg : GalCert.Cfg 16 := ⟨adj, (0, 0, 12), 6, regsData, certsData, 0, 12⟩

set_option maxHeartbeats 4000000 in
theorem hc : cfg.check = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem hV : cfg.vbound 28 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxHeartbeats 4000000 in
theorem hrec : ∀ k, (([(1, 19), (-1, 18), (1, 17), (-1, 16), (1, 15), (-1, 14), (-1, 13), (1, 12), (-1, 11), (1, 10), (-1, 9), (1, 8)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem hgfw : ∀ n < 28 + 2 * cfg.L, ((GalCert.csOfS [1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1] 7).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem hsmall : ∀ n < 19, GalCert.conv a [1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1] n = ([1, 3, 5, 8, 9, 12, 11, 12, 6, 10, 1, 5, -2, 2, -1, 0, -1, 0, -1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P311826

open PowerSeries OMA.S_oeis_a311826 in
theorem OMA.solution : type_of% @OMA.S_oeis_a311826.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 19 := ⟨n - 19, by omega⟩
    have h := P311826.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    simp (disch := omega) only [Nat.reduceSubDiff, P311826.ha]
    linarith
  · have hD : ((X - 1)^2*(X + 1)*(X^2 - X + 1)^2*(X^2 + X + 1)^2 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (-X^18 - X^16 - X^14 + 2*X^13 - 2*X^12 + 5*X^11 + X^10 + 10*X^9 + 6*X^8 + 12*X^7 + 11*X^6 + 12*X^5 + 9*X^4 + 8*X^3 + 5*X^2 + 3*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 3, 5, 8, 9, 12, 11, 12, 6, 10, 1, 5, -2, 2, -1, 0, -1, 0, -1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from2 P311826.hc P311826.hV a P311826.ha _ _ 7 19 (by decide) (by decide) P311826.hgfw P311826.hsmall
