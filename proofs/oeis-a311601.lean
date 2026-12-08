import OMAStatements.S_oeis_a311601
import Mathlib

/-!
Proof of the conjectured recurrence and generating function for A311601.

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

namespace P311601
open OMA.S_oeis_a311601

/-- A packed target code (mixed radix). -/
def tg (n : ℕ) : GalCert.Tgt := ⟨n % 13, n / 13 % 100, n / 1300 % 2, n / 2600 % 2, n / 5200 % 3, n / 15600 % 2, n / 31200 % 2, n / 62400 % 3, n / 187200⟩
instance {n : ℕ} : OfNat GalCert.Tgt n := ⟨tg n⟩

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 10) := [
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨0, 0, 0, 0,
      [[6], [163], [13], [3]],
      [0]⟩,
    ⟨0, 0, 1, 1,
      [[19], [0], [39], [16]],
      [374400]⟩,
    ⟨0, 0, 2, 9,
      [[32], [52], [10], [29]],
      [187252]⟩,
    ⟨0, 0, 3, 2,
      [[45], [13], [65], [42]],
      [374413]⟩,
    ⟨0, 0, 4, 8,
      [[58], [26], [78], [55]],
      [374478]⟩,
    ⟨0, 0, 5, 3,
      [[71], [97], [39], [91], [68]],
      [374439]⟩,
    ⟨0, 0, 6, 7,
      [[84], [110], [52], [104], [81]],
      [561710]⟩,
    ⟨0, 0, 7, 4,
      [[97], [65], [117], [68], [94]],
      [561665]⟩,
    ⟨0, 0, 8, 6,
      [[110], [78], [117], [81], [107]],
      [374517]⟩,
    ⟨0, 0, 9, 5,
      [[123], [91], [104], [120]],
      [374491]⟩]⟩,
  ⟨1, -1, -1, 0, 0, [(1, -1, 0), (-1, 1, 0), (-1, -1, 2)], -1, -1, 2, 2, 0, 0, 0, 0,
   [⟨-1, -1, 0, 10,
      [[1182, 79182], [5363, 11863], [14, 6514], [137, 6637]],
      [187214, 193714]⟩,
    ⟨-1, -1, 1, 9,
      [[1195, 79195], [1, 6501], [40, 6540], [150, 6650]],
      [187240, 193740]⟩,
    ⟨-1, -1, 2, 2,
      [[1208, 79208], [53, 6553], [6, 16782], [163, 6663]],
      [187206, 203982]⟩,
    ⟨-1, -1, 3, 8,
      [[1221, 79221], [14, 6514], [66, 6566], [176, 6676]],
      [374466, 380966]⟩,
    ⟨-1, -1, 4, 3,
      [[1234, 79234], [27, 6527], [79, 6579], [189, 6689]],
      [187227, 193727]⟩,
    ⟨-1, -1, 5, 7,
      [[1247, 79247], [1273, 79273], [40, 6540], [92, 6592], [202, 6702]],
      [187292, 193792]⟩,
    ⟨-1, -1, 6, 4,
      [[1260, 79260], [1286, 79286], [53, 6553], [105, 6605], [215, 6715]],
      [374453, 380953]⟩,
    ⟨-1, -1, 7, 6,
      [[1273, 79273], [66, 6566], [118, 6618], [202, 6702], [228, 6728]],
      [187318, 193818]⟩,
    ⟨-1, -1, 8, 4,
      [[1286, 79286], [79, 6579], [118, 6618], [215, 6715], [241, 6741]],
      [187415, 193915]⟩,
    ⟨-1, -1, 9, 5,
      [[1299, 79299], [92, 6592], [105, 6605], [254, 6754]],
      [374505, 381005]⟩]⟩,
  ⟨1, 1, -1, 0, 0, [(1, 1, 0), (-1, -1, 0), (1, -1, 2)], 1, -1, 2, 2, 0, 0, 0, 0,
   [⟨1, -1, 0, 10,
      [[137, 78137], [62563, 140563], [15, 6515], [8, 6508]],
      [187215, 193715]⟩,
    ⟨1, -1, 1, 9,
      [[150, 78150], [2, 6502], [41, 6541], [21, 6521]],
      [187241, 193741]⟩,
    ⟨1, -1, 2, 2,
      [[163, 78163], [54, 6554], [3, 1308], [34, 6534]],
      [561763, 639763]⟩,
    ⟨1, -1, 3, 8,
      [[176, 78176], [15, 6515], [67, 6567], [47, 6547]],
      [374467, 380967]⟩,
    ⟨1, -1, 4, 3,
      [[189, 78189], [28, 6528], [80, 6580], [60, 6560]],
      [561789, 639789]⟩,
    ⟨1, -1, 5, 7,
      [[202, 78202], [228, 78228], [41, 6541], [93, 6593], [73, 6573]],
      [561828, 639828]⟩,
    ⟨1, -1, 6, 4,
      [[215, 78215], [241, 78241], [54, 6554], [106, 6606], [86, 6586]],
      [749015, 827015]⟩,
    ⟨1, -1, 7, 7,
      [[228, 78228], [67, 6567], [119, 6619], [73, 6573], [99, 6599]],
      [749028, 827028]⟩,
    ⟨1, -1, 8, 5,
      [[241, 78241], [80, 6580], [119, 6619], [86, 6586], [112, 6612]],
      [749041, 827041]⟩,
    ⟨1, -1, 9, 6,
      [[254, 78254], [93, 6593], [106, 6606], [125, 6625]],
      [561854, 639854]⟩]⟩,
  ⟨1, 10, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 1)], 1, 0, 1, 10, 0, 0, 0, 0,
   [⟨1, 0, 0, 1,
      [[0, 2473], [28, 16804], [16, 6516], [133, 6633]],
      [561600, 564073]⟩,
    ⟨1, 0, 1, 2,
      [[13, 2486], [3, 6503], [42, 6542], [146, 6646]],
      [561613, 564086]⟩,
    ⟨1, 0, 2, 9,
      [[26, 2499], [55, 6555], [4, 2479], [159, 6659]],
      [187255, 564099]⟩,
    ⟨1, 0, 3, 3,
      [[39, 2512], [16, 6516], [68, 6568], [172, 6672]],
      [561639, 564112]⟩,
    ⟨1, 0, 4, 8,
      [[52, 2525], [29, 6529], [81, 6581], [185, 6685]],
      [374481, 564125]⟩,
    ⟨1, 0, 5, 4,
      [[65, 2538], [91, 2564], [42, 6542], [94, 6594], [198, 6698]],
      [748865, 751338]⟩,
    ⟨1, 0, 6, 7,
      [[78, 2551], [104, 2577], [55, 6555], [107, 6607], [211, 6711]],
      [561704, 751351]⟩,
    ⟨1, 0, 7, 5,
      [[91, 2564], [68, 6568], [120, 6620], [198, 6698], [224, 6724]],
      [748891, 751364]⟩,
    ⟨1, 0, 8, 7,
      [[104, 2577], [81, 6581], [120, 6620], [211, 6711], [237, 6737]],
      [748904, 751377]⟩,
    ⟨1, 0, 9, 6,
      [[117, 2590], [94, 6594], [107, 6607], [250, 6750]],
      [561717, 564190]⟩,
    ⟨2, 0, 0, 2,
      [[3, 6503], [34, 78034], [146, 6646], [263, 6763]],
      [561603, 568103]⟩,
    ⟨2, 0, 1, 3,
      [[16, 6516], [133, 6633], [172, 6672], [276, 6776]],
      [561616, 568116]⟩,
    ⟨2, 0, 2, 10,
      [[29, 6529], [185, 6685], [9, 6509], [289, 6789]],
      [561629, 568129]⟩,
    ⟨2, 0, 3, 4,
      [[42, 6542], [146, 6646], [198, 6698], [302, 6802]],
      [561642, 568142]⟩,
    ⟨2, 0, 4, 9,
      [[55, 6555], [159, 6659], [211, 6711], [315, 6815]],
      [561655, 568155]⟩,
    ⟨2, 0, 5, 5,
      [[68, 6568], [94, 6594], [172, 6672], [224, 6724], [328, 6828]],
      [748868, 755368]⟩,
    ⟨2, 0, 6, 8,
      [[81, 6581], [107, 6607], [185, 6685], [237, 6737], [341, 6841]],
      [748881, 755381]⟩,
    ⟨2, 0, 7, 6,
      [[94, 6594], [198, 6698], [250, 6750], [328, 6828], [354, 6854]],
      [748894, 755394]⟩,
    ⟨2, 0, 8, 8,
      [[107, 6607], [211, 6711], [250, 6750], [341, 6841], [367, 6867]],
      [748907, 755407]⟩,
    ⟨2, 0, 9, 7,
      [[120, 6620], [224, 6724], [237, 6737], [380, 6880]],
      [561720, 568220]⟩,
    ⟨3, 0, 0, 3,
      [[133, 6633], [164, 78164], [276, 6776], [393, 6893]],
      [561733, 568233]⟩,
    ⟨3, 0, 1, 4,
      [[146, 6646], [263, 6763], [302, 6802], [406, 6906]],
      [561746, 568246]⟩,
    ⟨3, 0, 2, 11,
      [[159, 6659], [315, 6815], [139, 6639], [419, 6919]],
      [561759, 568259]⟩,
    ⟨3, 0, 3, 5,
      [[172, 6672], [276, 6776], [328, 6828], [432, 6932]],
      [561772, 568272]⟩,
    ⟨3, 0, 4, 10,
      [[185, 6685], [289, 6789], [341, 6841], [445, 6945]],
      [561785, 568285]⟩,
    ⟨3, 0, 5, 6,
      [[198, 6698], [224, 6724], [302, 6802], [354, 6854], [458, 6958]],
      [748998, 755498]⟩,
    ⟨3, 0, 6, 9,
      [[211, 6711], [237, 6737], [315, 6815], [367, 6867], [471, 6971]],
      [749011, 755511]⟩,
    ⟨3, 0, 7, 7,
      [[224, 6724], [328, 6828], [380, 6880], [458, 6958], [484, 6984]],
      [749024, 755524]⟩,
    ⟨3, 0, 8, 9,
      [[237, 6737], [341, 6841], [380, 6880], [471, 6971], [497, 6997]],
      [749037, 755537]⟩,
    ⟨3, 0, 9, 8,
      [[250, 6750], [354, 6854], [367, 6867], [510, 7010]],
      [561850, 568350]⟩,
    ⟨4, 0, 0, 4,
      [[263, 6763], [294, 78294], [406, 6906], [523, 7023]],
      [561863, 568363]⟩,
    ⟨4, 0, 1, 5,
      [[276, 6776], [393, 6893], [432, 6932], [536, 7036]],
      [561876, 568376]⟩,
    ⟨4, 0, 2, 12,
      [[289, 6789], [445, 6945], [269, 6769], [549, 7049]],
      [561889, 568389]⟩,
    ⟨4, 0, 3, 6,
      [[302, 6802], [406, 6906], [458, 6958], [562, 7062]],
      [561902, 568402]⟩,
    ⟨4, 0, 4, 11,
      [[315, 6815], [419, 6919], [471, 6971], [575, 7075]],
      [561915, 568415]⟩,
    ⟨4, 0, 5, 7,
      [[328, 6828], [354, 6854], [432, 6932], [484, 6984], [588, 7088]],
      [749128, 755628]⟩,
    ⟨4, 0, 6, 10,
      [[341, 6841], [367, 6867], [445, 6945], [497, 6997], [601, 7101]],
      [749141, 755641]⟩,
    ⟨4, 0, 7, 8,
      [[354, 6854], [458, 6958], [510, 7010], [588, 7088], [614, 7114]],
      [749154, 755654]⟩,
    ⟨4, 0, 8, 10,
      [[367, 6867], [471, 6971], [510, 7010], [601, 7101], [627, 7127]],
      [749167, 755667]⟩,
    ⟨4, 0, 9, 9,
      [[380, 6880], [484, 6984], [497, 6997], [640, 7140]],
      [561980, 568480]⟩,
    ⟨5, 0, 0, 5,
      [[393, 6893], [424, 78424], [536, 7036], [653, 7153]],
      [561993, 568493]⟩,
    ⟨5, 0, 1, 6,
      [[406, 6906], [523, 7023], [562, 7062], [666, 7166]],
      [562006, 568506]⟩,
    ⟨5, 0, 2, 13,
      [[419, 6919], [575, 7075], [399, 6899], [679, 7179]],
      [562019, 568519]⟩,
    ⟨5, 0, 3, 7,
      [[432, 6932], [536, 7036], [588, 7088], [692, 7192]],
      [562032, 568532]⟩,
    ⟨5, 0, 4, 12,
      [[445, 6945], [549, 7049], [601, 7101], [705, 7205]],
      [562045, 568545]⟩,
    ⟨5, 0, 5, 8,
      [[458, 6958], [484, 6984], [562, 7062], [614, 7114], [718, 7218]],
      [749258, 755758]⟩,
    ⟨5, 0, 6, 11,
      [[471, 6971], [497, 6997], [575, 7075], [627, 7127], [731, 7231]],
      [749271, 755771]⟩,
    ⟨5, 0, 7, 9,
      [[484, 6984], [588, 7088], [640, 7140], [718, 7218], [744, 7244]],
      [749284, 755784]⟩,
    ⟨5, 0, 8, 11,
      [[497, 6997], [601, 7101], [640, 7140], [731, 7231], [757, 7257]],
      [749297, 755797]⟩,
    ⟨5, 0, 9, 10,
      [[510, 7010], [614, 7114], [627, 7127], [770, 7270]],
      [562110, 568610]⟩,
    ⟨6, 0, 0, 6,
      [[523, 7023], [554, 78554], [666, 7166], [783, 7283]],
      [562123, 568623]⟩,
    ⟨6, 0, 1, 7,
      [[536, 7036], [653, 7153], [692, 7192], [796, 7296]],
      [562136, 568636]⟩,
    ⟨6, 0, 2, 14,
      [[549, 7049], [705, 7205], [529, 7029], [809, 7309]],
      [562149, 568649]⟩,
    ⟨6, 0, 3, 8,
      [[562, 7062], [666, 7166], [718, 7218], [822, 7322]],
      [562162, 568662]⟩,
    ⟨6, 0, 4, 13,
      [[575, 7075], [679, 7179], [731, 7231], [835, 7335]],
      [562175, 568675]⟩,
    ⟨6, 0, 5, 9,
      [[588, 7088], [614, 7114], [692, 7192], [744, 7244], [848, 7348]],
      [749388, 755888]⟩,
    ⟨6, 0, 6, 12,
      [[601, 7101], [627, 7127], [705, 7205], [757, 7257], [861, 7361]],
      [749401, 755901]⟩,
    ⟨6, 0, 7, 10,
      [[614, 7114], [718, 7218], [770, 7270], [848, 7348], [874, 7374]],
      [749414, 755914]⟩,
    ⟨6, 0, 8, 12,
      [[627, 7127], [731, 7231], [770, 7270], [861, 7361], [887, 7387]],
      [749427, 755927]⟩,
    ⟨6, 0, 9, 11,
      [[640, 7140], [744, 7244], [757, 7257], [900, 7400]],
      [562240, 568740]⟩,
    ⟨7, 0, 0, 7,
      [[653, 7153], [684, 78684], [796, 7296], [913, 7413]],
      [562253, 568753]⟩,
    ⟨7, 0, 1, 8,
      [[666, 7166], [783, 7283], [822, 7322], [926, 7426]],
      [562266, 568766]⟩,
    ⟨7, 0, 2, 15,
      [[679, 7179], [835, 7335], [659, 7159], [939, 7439]],
      [562279, 568779]⟩,
    ⟨7, 0, 3, 9,
      [[692, 7192], [796, 7296], [848, 7348], [952, 7452]],
      [562292, 568792]⟩,
    ⟨7, 0, 4, 14,
      [[705, 7205], [809, 7309], [861, 7361], [965, 7465]],
      [562305, 568805]⟩,
    ⟨7, 0, 5, 10,
      [[718, 7218], [744, 7244], [822, 7322], [874, 7374], [978, 7478]],
      [749518, 756018]⟩,
    ⟨7, 0, 6, 13,
      [[731, 7231], [757, 7257], [835, 7335], [887, 7387], [991, 7491]],
      [749531, 756031]⟩,
    ⟨7, 0, 7, 11,
      [[744, 7244], [848, 7348], [900, 7400], [978, 7478], [1004, 7504]],
      [749544, 756044]⟩,
    ⟨7, 0, 8, 13,
      [[757, 7257], [861, 7361], [900, 7400], [991, 7491], [1017, 7517]],
      [749557, 756057]⟩,
    ⟨7, 0, 9, 12,
      [[770, 7270], [874, 7374], [887, 7387], [1030, 7530]],
      [562370, 568870]⟩,
    ⟨8, 0, 0, 8,
      [[783, 7283], [814, 78814], [926, 7426], [1043, 7543]],
      [562383, 568883]⟩,
    ⟨8, 0, 1, 9,
      [[796, 7296], [913, 7413], [952, 7452], [1056, 7556]],
      [562396, 568896]⟩,
    ⟨8, 0, 2, 16,
      [[809, 7309], [965, 7465], [789, 7289], [1069, 7569]],
      [562409, 568909]⟩,
    ⟨8, 0, 3, 10,
      [[822, 7322], [926, 7426], [978, 7478], [1082, 7582]],
      [562422, 568922]⟩,
    ⟨8, 0, 4, 15,
      [[835, 7335], [939, 7439], [991, 7491], [1095, 7595]],
      [562435, 568935]⟩,
    ⟨8, 0, 5, 11,
      [[848, 7348], [874, 7374], [952, 7452], [1004, 7504], [1108, 7608]],
      [749648, 756148]⟩,
    ⟨8, 0, 6, 14,
      [[861, 7361], [887, 7387], [965, 7465], [1017, 7517], [1121, 7621]],
      [749661, 756161]⟩,
    ⟨8, 0, 7, 12,
      [[874, 7374], [978, 7478], [1030, 7530], [1108, 7608], [1134, 7634]],
      [749674, 756174]⟩,
    ⟨8, 0, 8, 14,
      [[887, 7387], [991, 7491], [1030, 7530], [1121, 7621], [1147, 7647]],
      [749687, 756187]⟩,
    ⟨8, 0, 9, 13,
      [[900, 7400], [1004, 7504], [1017, 7517], [1160, 7660]],
      [562500, 569000]⟩,
    ⟨9, 0, 0, 9,
      [[913, 7413], [944, 78944], [1056, 7556], [1173, 7673]],
      [562513, 569013]⟩,
    ⟨9, 0, 1, 10,
      [[926, 7426], [1043, 7543], [1082, 7582], [1186, 7686]],
      [562526, 569026]⟩,
    ⟨9, 0, 2, 17,
      [[939, 7439], [1095, 7595], [919, 7419], [1199, 7699]],
      [562539, 569039]⟩,
    ⟨9, 0, 3, 11,
      [[952, 7452], [1056, 7556], [1108, 7608], [1212, 7712]],
      [562552, 569052]⟩,
    ⟨9, 0, 4, 16,
      [[965, 7465], [1069, 7569], [1121, 7621], [1225, 7725]],
      [562565, 569065]⟩,
    ⟨9, 0, 5, 12,
      [[978, 7478], [1004, 7504], [1082, 7582], [1134, 7634], [1238, 7738]],
      [749778, 756278]⟩,
    ⟨9, 0, 6, 15,
      [[991, 7491], [1017, 7517], [1095, 7595], [1147, 7647], [1251, 7751]],
      [749791, 756291]⟩,
    ⟨9, 0, 7, 13,
      [[1004, 7504], [1108, 7608], [1160, 7660], [1238, 7738], [1264, 7764]],
      [749804, 756304]⟩,
    ⟨9, 0, 8, 15,
      [[1017, 7517], [1121, 7621], [1160, 7660], [1251, 7751], [1277, 7777]],
      [749817, 756317]⟩,
    ⟨9, 0, 9, 14,
      [[1030, 7530], [1134, 7634], [1147, 7647], [1290, 7790]],
      [562630, 569130]⟩,
    ⟨10, 0, 0, 10,
      [[1043, 7543], [1074, 79074], [1186, 7686], [5203, 11703]],
      [562643, 569143]⟩,
    ⟨10, 0, 1, 11,
      [[1056, 7556], [1173, 7673], [1212, 7712], [5216, 11716]],
      [562656, 569156]⟩,
    ⟨10, 0, 2, 18,
      [[1069, 7569], [1225, 7725], [1049, 7549], [5229, 11729]],
      [562669, 569169]⟩,
    ⟨10, 0, 3, 12,
      [[1082, 7582], [1186, 7686], [1238, 7738], [5242, 11742]],
      [562682, 569182]⟩,
    ⟨10, 0, 4, 17,
      [[1095, 7595], [1199, 7699], [1251, 7751], [5255, 11755]],
      [562695, 569195]⟩,
    ⟨10, 0, 5, 13,
      [[1108, 7608], [1134, 7634], [1212, 7712], [1264, 7764], [5268, 11768]],
      [749908, 756408]⟩,
    ⟨10, 0, 6, 16,
      [[1121, 7621], [1147, 7647], [1225, 7725], [1277, 7777], [5281, 11781]],
      [749921, 756421]⟩,
    ⟨10, 0, 7, 14,
      [[1134, 7634], [1238, 7738], [1290, 7790], [5268, 11768], [5294, 11794]],
      [749934, 756434]⟩,
    ⟨10, 0, 8, 16,
      [[1147, 7647], [1251, 7751], [1290, 7790], [5281, 11781], [5307, 11807]],
      [749947, 756447]⟩,
    ⟨10, 0, 9, 15,
      [[1160, 7660], [1264, 7764], [1277, 7777], [5320, 11820]],
      [562760, 569260]⟩]⟩,
  ⟨1, 1, 1, 0, 0, [(-1, 1, 0), (1, -1, 0), (1, 1, 2)], 1, 1, 2, 2, 0, 0, 0, 0,
   [⟨1, 1, 0, 10,
      [[10, 6510], [29, 15635], [17, 6517], [9, 78009]],
      [374429, 390035]⟩,
    ⟨1, 1, 1, 11,
      [[23, 6523], [4, 6504], [43, 6543], [22, 78022]],
      [374404, 380904]⟩,
    ⟨1, 1, 2, 19,
      [[36, 6536], [56, 6556], [5210, 11710], [35, 78035]],
      [187256, 193756]⟩,
    ⟨1, 1, 3, 12,
      [[49, 6549], [17, 6517], [69, 6569], [48, 78048]],
      [374417, 380917]⟩,
    ⟨1, 1, 4, 18,
      [[62, 6562], [30, 6530], [82, 6582], [61, 78061]],
      [374482, 380982]⟩,
    ⟨1, 1, 5, 13,
      [[75, 6575], [101, 6601], [43, 6543], [95, 6595], [74, 78074]],
      [374443, 380943]⟩,
    ⟨1, 1, 6, 17,
      [[88, 6588], [114, 6614], [56, 6556], [108, 6608], [87, 78087]],
      [561714, 568214]⟩,
    ⟨1, 1, 7, 14,
      [[101, 6601], [69, 6569], [121, 6621], [74, 78074], [100, 78100]],
      [561669, 568169]⟩,
    ⟨1, 1, 8, 16,
      [[114, 6614], [82, 6582], [121, 6621], [87, 78087], [113, 78113]],
      [374521, 381021]⟩,
    ⟨1, 1, 9, 15,
      [[127, 6627], [95, 6595], [108, 6608], [126, 78126]],
      [374495, 380995]⟩]⟩,
  ⟨1, -1, 1, 0, 0, [(-1, -1, 0), (1, 1, 0), (-1, 1, 2)], -1, 1, 2, 2, 0, 0, 0, 0,
   [⟨-1, 1, 0, 10,
      [[1181, 7681], [32, 2507], [18, 6518], [10, 78010]],
      [374432, 376907]⟩,
    ⟨-1, 1, 1, 11,
      [[1194, 7694], [5, 6505], [44, 6544], [23, 78023]],
      [374405, 380905]⟩,
    ⟨-1, 1, 2, 19,
      [[1207, 7707], [57, 6557], [62410, 140410], [36, 78036]],
      [187257, 193757]⟩,
    ⟨-1, 1, 3, 12,
      [[1220, 7720], [18, 6518], [70, 6570], [49, 78049]],
      [374418, 380918]⟩,
    ⟨-1, 1, 4, 18,
      [[1233, 7733], [31, 6531], [83, 6583], [62, 78062]],
      [374483, 380983]⟩,
    ⟨-1, 1, 5, 13,
      [[1246, 7746], [1272, 7772], [44, 6544], [96, 6596], [75, 78075]],
      [374444, 380944]⟩,
    ⟨-1, 1, 6, 17,
      [[1259, 7759], [1285, 7785], [57, 6557], [109, 6609], [88, 78088]],
      [562885, 569385]⟩,
    ⟨-1, 1, 7, 14,
      [[1272, 7772], [70, 6570], [122, 6622], [75, 78075], [101, 78101]],
      [561670, 568170]⟩,
    ⟨-1, 1, 8, 16,
      [[1285, 7785], [83, 6583], [122, 6622], [88, 78088], [114, 78114]],
      [374522, 381022]⟩,
    ⟨-1, 1, 9, 15,
      [[1298, 7798], [96, 6596], [109, 6609], [127, 78127]],
      [374496, 380996]⟩]⟩,
  ⟨1, -10, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 1)], -1, 0, 1, 10, 0, 0, 0, 0,
   [⟨-1, 0, 0, 1,
      [[136, 6636], [27, 1338], [19, 6519], [0, 2476]],
      [0, 2476]⟩,
    ⟨-1, 0, 1, 2,
      [[149, 6649], [6, 6506], [45, 6545], [13, 2489]],
      [374406, 380906]⟩,
    ⟨-1, 0, 2, 9,
      [[162, 6662], [58, 6558], [5, 15611], [26, 2502]],
      [187258, 193758]⟩,
    ⟨-1, 0, 3, 3,
      [[175, 6675], [19, 6519], [71, 6571], [39, 2515]],
      [374419, 380919]⟩,
    ⟨-1, 0, 4, 8,
      [[188, 6688], [32, 6532], [84, 6584], [52, 2528]],
      [374484, 380984]⟩,
    ⟨-1, 0, 5, 4,
      [[201, 6701], [227, 6727], [45, 6545], [97, 6597], [65, 2541]],
      [374445, 380945]⟩,
    ⟨-1, 0, 6, 7,
      [[214, 6714], [240, 6740], [58, 6558], [110, 6610], [78, 2554]],
      [187310, 193810]⟩,
    ⟨-1, 0, 7, 4,
      [[227, 6727], [71, 6571], [123, 6623], [65, 2541], [91, 2567]],
      [187265, 189741]⟩,
    ⟨-1, 0, 8, 6,
      [[240, 6740], [84, 6584], [123, 6623], [78, 2554], [104, 2580]],
      [374523, 381023]⟩,
    ⟨-1, 0, 9, 5,
      [[253, 6753], [97, 6597], [110, 6610], [117, 2593]],
      [374497, 380997]⟩,
    ⟨-2, 0, 0, 2,
      [[266, 6766], [1208, 7708], [149, 6649], [6, 6506]],
      [6, 6506]⟩,
    ⟨-2, 0, 1, 3,
      [[279, 6779], [136, 6636], [175, 6675], [19, 6519]],
      [374536, 381036]⟩,
    ⟨-2, 0, 2, 10,
      [[292, 6792], [188, 6688], [1181, 79181], [32, 6532]],
      [187388, 193888]⟩,
    ⟨-2, 0, 3, 4,
      [[305, 6805], [149, 6649], [201, 6701], [45, 6545]],
      [374549, 381049]⟩,
    ⟨-2, 0, 4, 9,
      [[318, 6818], [162, 6662], [214, 6714], [58, 6558]],
      [374614, 381114]⟩,
    ⟨-2, 0, 5, 5,
      [[331, 6831], [357, 6857], [175, 6675], [227, 6727], [71, 6571]],
      [374575, 381075]⟩,
    ⟨-2, 0, 6, 8,
      [[344, 6844], [370, 6870], [188, 6688], [240, 6740], [84, 6584]],
      [187440, 193940]⟩,
    ⟨-2, 0, 7, 5,
      [[357, 6857], [201, 6701], [253, 6753], [71, 6571], [97, 6597]],
      [187271, 193771]⟩,
    ⟨-2, 0, 8, 7,
      [[370, 6870], [214, 6714], [253, 6753], [84, 6584], [110, 6610]],
      [374653, 381153]⟩,
    ⟨-2, 0, 9, 6,
      [[383, 6883], [227, 6727], [240, 6740], [123, 6623]],
      [374627, 381127]⟩,
    ⟨-3, 0, 0, 3,
      [[396, 6896], [1078, 7578], [279, 6779], [136, 6636]],
      [136, 6636]⟩,
    ⟨-3, 0, 1, 4,
      [[409, 6909], [266, 6766], [305, 6805], [149, 6649]],
      [374666, 381166]⟩,
    ⟨-3, 0, 2, 11,
      [[422, 6922], [318, 6818], [1051, 79051], [162, 6662]],
      [187518, 194018]⟩,
    ⟨-3, 0, 3, 5,
      [[435, 6935], [279, 6779], [331, 6831], [175, 6675]],
      [374679, 381179]⟩,
    ⟨-3, 0, 4, 10,
      [[448, 6948], [292, 6792], [344, 6844], [188, 6688]],
      [374744, 381244]⟩,
    ⟨-3, 0, 5, 6,
      [[461, 6961], [487, 6987], [305, 6805], [357, 6857], [201, 6701]],
      [374705, 381205]⟩,
    ⟨-3, 0, 6, 9,
      [[474, 6974], [500, 7000], [318, 6818], [370, 6870], [214, 6714]],
      [187570, 194070]⟩,
    ⟨-3, 0, 7, 6,
      [[487, 6987], [331, 6831], [383, 6883], [201, 6701], [227, 6727]],
      [187401, 193901]⟩,
    ⟨-3, 0, 8, 8,
      [[500, 7000], [344, 6844], [383, 6883], [214, 6714], [240, 6740]],
      [374783, 381283]⟩,
    ⟨-3, 0, 9, 7,
      [[513, 7013], [357, 6857], [370, 6870], [253, 6753]],
      [374757, 381257]⟩,
    ⟨-4, 0, 0, 4,
      [[526, 7026], [948, 7448], [409, 6909], [266, 6766]],
      [266, 6766]⟩,
    ⟨-4, 0, 1, 5,
      [[539, 7039], [396, 6896], [435, 6935], [279, 6779]],
      [374796, 381296]⟩,
    ⟨-4, 0, 2, 12,
      [[552, 7052], [448, 6948], [921, 78921], [292, 6792]],
      [187648, 194148]⟩,
    ⟨-4, 0, 3, 6,
      [[565, 7065], [409, 6909], [461, 6961], [305, 6805]],
      [374809, 381309]⟩,
    ⟨-4, 0, 4, 11,
      [[578, 7078], [422, 6922], [474, 6974], [318, 6818]],
      [374874, 381374]⟩,
    ⟨-4, 0, 5, 7,
      [[591, 7091], [617, 7117], [435, 6935], [487, 6987], [331, 6831]],
      [374835, 381335]⟩,
    ⟨-4, 0, 6, 10,
      [[604, 7104], [630, 7130], [448, 6948], [500, 7000], [344, 6844]],
      [187700, 194200]⟩,
    ⟨-4, 0, 7, 7,
      [[617, 7117], [461, 6961], [513, 7013], [331, 6831], [357, 6857]],
      [187531, 194031]⟩,
    ⟨-4, 0, 8, 9,
      [[630, 7130], [474, 6974], [513, 7013], [344, 6844], [370, 6870]],
      [374913, 381413]⟩,
    ⟨-4, 0, 9, 8,
      [[643, 7143], [487, 6987], [500, 7000], [383, 6883]],
      [374887, 381387]⟩,
    ⟨-5, 0, 0, 5,
      [[656, 7156], [818, 7318], [539, 7039], [396, 6896]],
      [396, 6896]⟩,
    ⟨-5, 0, 1, 6,
      [[669, 7169], [526, 7026], [565, 7065], [409, 6909]],
      [374926, 381426]⟩,
    ⟨-5, 0, 2, 13,
      [[682, 7182], [578, 7078], [791, 78791], [422, 6922]],
      [187778, 194278]⟩,
    ⟨-5, 0, 3, 7,
      [[695, 7195], [539, 7039], [591, 7091], [435, 6935]],
      [374939, 381439]⟩,
    ⟨-5, 0, 4, 12,
      [[708, 7208], [552, 7052], [604, 7104], [448, 6948]],
      [375004, 381504]⟩,
    ⟨-5, 0, 5, 8,
      [[721, 7221], [747, 7247], [565, 7065], [617, 7117], [461, 6961]],
      [374965, 381465]⟩,
    ⟨-5, 0, 6, 11,
      [[734, 7234], [760, 7260], [578, 7078], [630, 7130], [474, 6974]],
      [187830, 194330]⟩,
    ⟨-5, 0, 7, 8,
      [[747, 7247], [591, 7091], [643, 7143], [461, 6961], [487, 6987]],
      [187661, 194161]⟩,
    ⟨-5, 0, 8, 10,
      [[760, 7260], [604, 7104], [643, 7143], [474, 6974], [500, 7000]],
      [375043, 381543]⟩,
    ⟨-5, 0, 9, 9,
      [[773, 7273], [617, 7117], [630, 7130], [513, 7013]],
      [375017, 381517]⟩,
    ⟨-6, 0, 0, 6,
      [[786, 7286], [688, 7188], [669, 7169], [526, 7026]],
      [526, 7026]⟩,
    ⟨-6, 0, 1, 7,
      [[799, 7299], [656, 7156], [695, 7195], [539, 7039]],
      [375056, 381556]⟩,
    ⟨-6, 0, 2, 14,
      [[812, 7312], [708, 7208], [661, 78661], [552, 7052]],
      [187908, 194408]⟩,
    ⟨-6, 0, 3, 8,
      [[825, 7325], [669, 7169], [721, 7221], [565, 7065]],
      [375069, 381569]⟩,
    ⟨-6, 0, 4, 13,
      [[838, 7338], [682, 7182], [734, 7234], [578, 7078]],
      [375134, 381634]⟩,
    ⟨-6, 0, 5, 9,
      [[851, 7351], [877, 7377], [695, 7195], [747, 7247], [591, 7091]],
      [375095, 381595]⟩,
    ⟨-6, 0, 6, 12,
      [[864, 7364], [890, 7390], [708, 7208], [760, 7260], [604, 7104]],
      [187960, 194460]⟩,
    ⟨-6, 0, 7, 9,
      [[877, 7377], [721, 7221], [773, 7273], [591, 7091], [617, 7117]],
      [187791, 194291]⟩,
    ⟨-6, 0, 8, 11,
      [[890, 7390], [734, 7234], [773, 7273], [604, 7104], [630, 7130]],
      [375173, 381673]⟩,
    ⟨-6, 0, 9, 10,
      [[903, 7403], [747, 7247], [760, 7260], [643, 7143]],
      [375147, 381647]⟩,
    ⟨-7, 0, 0, 7,
      [[916, 7416], [558, 7058], [799, 7299], [656, 7156]],
      [656, 7156]⟩,
    ⟨-7, 0, 1, 8,
      [[929, 7429], [786, 7286], [825, 7325], [669, 7169]],
      [375186, 381686]⟩,
    ⟨-7, 0, 2, 15,
      [[942, 7442], [838, 7338], [531, 78531], [682, 7182]],
      [188038, 194538]⟩,
    ⟨-7, 0, 3, 9,
      [[955, 7455], [799, 7299], [851, 7351], [695, 7195]],
      [375199, 381699]⟩,
    ⟨-7, 0, 4, 14,
      [[968, 7468], [812, 7312], [864, 7364], [708, 7208]],
      [375264, 381764]⟩,
    ⟨-7, 0, 5, 10,
      [[981, 7481], [1007, 7507], [825, 7325], [877, 7377], [721, 7221]],
      [375225, 381725]⟩,
    ⟨-7, 0, 6, 13,
      [[994, 7494], [1020, 7520], [838, 7338], [890, 7390], [734, 7234]],
      [188090, 194590]⟩,
    ⟨-7, 0, 7, 10,
      [[1007, 7507], [851, 7351], [903, 7403], [721, 7221], [747, 7247]],
      [187921, 194421]⟩,
    ⟨-7, 0, 8, 12,
      [[1020, 7520], [864, 7364], [903, 7403], [734, 7234], [760, 7260]],
      [375303, 381803]⟩,
    ⟨-7, 0, 9, 11,
      [[1033, 7533], [877, 7377], [890, 7390], [773, 7273]],
      [375277, 381777]⟩,
    ⟨-8, 0, 0, 8,
      [[1046, 7546], [428, 6928], [929, 7429], [786, 7286]],
      [786, 7286]⟩,
    ⟨-8, 0, 1, 9,
      [[1059, 7559], [916, 7416], [955, 7455], [799, 7299]],
      [375316, 381816]⟩,
    ⟨-8, 0, 2, 16,
      [[1072, 7572], [968, 7468], [401, 78401], [812, 7312]],
      [188168, 194668]⟩,
    ⟨-8, 0, 3, 10,
      [[1085, 7585], [929, 7429], [981, 7481], [825, 7325]],
      [375329, 381829]⟩,
    ⟨-8, 0, 4, 15,
      [[1098, 7598], [942, 7442], [994, 7494], [838, 7338]],
      [375394, 381894]⟩,
    ⟨-8, 0, 5, 11,
      [[1111, 7611], [1137, 7637], [955, 7455], [1007, 7507], [851, 7351]],
      [375355, 381855]⟩,
    ⟨-8, 0, 6, 14,
      [[1124, 7624], [1150, 7650], [968, 7468], [1020, 7520], [864, 7364]],
      [188220, 194720]⟩,
    ⟨-8, 0, 7, 11,
      [[1137, 7637], [981, 7481], [1033, 7533], [851, 7351], [877, 7377]],
      [188051, 194551]⟩,
    ⟨-8, 0, 8, 13,
      [[1150, 7650], [994, 7494], [1033, 7533], [864, 7364], [890, 7390]],
      [375433, 381933]⟩,
    ⟨-8, 0, 9, 12,
      [[1163, 7663], [1007, 7507], [1020, 7520], [903, 7403]],
      [375407, 381907]⟩,
    ⟨-9, 0, 0, 9,
      [[1176, 7676], [298, 6798], [1059, 7559], [916, 7416]],
      [916, 7416]⟩,
    ⟨-9, 0, 1, 10,
      [[1189, 7689], [1046, 7546], [1085, 7585], [929, 7429]],
      [375446, 381946]⟩,
    ⟨-9, 0, 2, 17,
      [[1202, 7702], [1098, 7598], [271, 78271], [942, 7442]],
      [188298, 194798]⟩,
    ⟨-9, 0, 3, 11,
      [[1215, 7715], [1059, 7559], [1111, 7611], [955, 7455]],
      [375459, 381959]⟩,
    ⟨-9, 0, 4, 16,
      [[1228, 7728], [1072, 7572], [1124, 7624], [968, 7468]],
      [375524, 382024]⟩,
    ⟨-9, 0, 5, 12,
      [[1241, 7741], [1267, 7767], [1085, 7585], [1137, 7637], [981, 7481]],
      [375485, 381985]⟩,
    ⟨-9, 0, 6, 15,
      [[1254, 7754], [1280, 7780], [1098, 7598], [1150, 7650], [994, 7494]],
      [188350, 194850]⟩,
    ⟨-9, 0, 7, 12,
      [[1267, 7767], [1111, 7611], [1163, 7663], [981, 7481], [1007, 7507]],
      [188181, 194681]⟩,
    ⟨-9, 0, 8, 14,
      [[1280, 7780], [1124, 7624], [1163, 7663], [994, 7494], [1020, 7520]],
      [375563, 382063]⟩,
    ⟨-9, 0, 9, 13,
      [[1293, 7793], [1137, 7637], [1150, 7650], [1033, 7533]],
      [375537, 382037]⟩,
    ⟨-10, 0, 0, 10,
      [[5206, 11706], [168, 6668], [1189, 7689], [1046, 7546]],
      [1046, 7546]⟩,
    ⟨-10, 0, 1, 11,
      [[5219, 11719], [1176, 7676], [1215, 7715], [1059, 7559]],
      [375576, 382076]⟩,
    ⟨-10, 0, 2, 18,
      [[5232, 11732], [1228, 7728], [141, 78141], [1072, 7572]],
      [188428, 194928]⟩,
    ⟨-10, 0, 3, 12,
      [[5245, 11745], [1189, 7689], [1241, 7741], [1085, 7585]],
      [375589, 382089]⟩,
    ⟨-10, 0, 4, 17,
      [[5258, 11758], [1202, 7702], [1254, 7754], [1098, 7598]],
      [375654, 382154]⟩,
    ⟨-10, 0, 5, 13,
      [[5271, 11771], [5297, 11797], [1215, 7715], [1267, 7767], [1111, 7611]],
      [375615, 382115]⟩,
    ⟨-10, 0, 6, 16,
      [[5284, 11784], [5310, 11810], [1228, 7728], [1280, 7780], [1124, 7624]],
      [188480, 194980]⟩,
    ⟨-10, 0, 7, 13,
      [[5297, 11797], [1241, 7741], [1293, 7793], [1111, 7611], [1137, 7637]],
      [188311, 194811]⟩,
    ⟨-10, 0, 8, 15,
      [[5310, 11810], [1254, 7754], [1293, 7793], [1124, 7624], [1150, 7650]],
      [375693, 382193]⟩,
    ⟨-10, 0, 9, 14,
      [[5323, 11823], [1267, 7767], [1280, 7780], [1163, 7663]],
      [375667, 382167]⟩]⟩,
  ⟨2, -1, -1, 1, -1, [(-1, -1, 1), (1, -1, 1)], -1, -1, 1, 2, 1, -1, 1, 2,
   [⟨0, -2, 0, 20,
      [[5337, 11837, 98937, 105437], [67763, 74263, 161363, 167863], [20, 6520, 93620, 100120], [62537, 69037, 156137, 162637]],
      [187220, 193720, 280820, 287320]⟩,
    ⟨0, -2, 1, 19,
      [[5350, 11850, 98950, 105450], [7, 6507, 93607, 100107], [46, 6546, 93646, 100146], [62550, 69050, 156150, 162650]],
      [187246, 193746, 280846, 287346]⟩,
    ⟨0, -2, 2, 11,
      [[5363, 11863, 98963, 105463], [59, 6559, 93659, 100159], [137, 6637, 93737, 100237], [62563, 69063, 156163, 162663]],
      [187337, 193837, 280937, 287437]⟩,
    ⟨0, -2, 3, 18,
      [[5376, 11876, 98976, 105476], [20, 6520, 93620, 100120], [72, 6572, 93672, 100172], [62576, 69076, 156176, 162676]],
      [374472, 380972, 468072, 474572]⟩,
    ⟨0, -2, 4, 12,
      [[5389, 11889, 98989, 105489], [33, 6533, 93633, 100133], [85, 6585, 93685, 100185], [62589, 69089, 156189, 162689]],
      [187233, 193733, 280833, 287333]⟩,
    ⟨0, -2, 5, 17,
      [[5402, 11902, 99002, 105502], [5428, 11928, 99028, 105528], [46, 6546, 93646, 100146], [98, 6598, 93698, 100198], [62602, 69102, 156202, 162702]],
      [567028, 573528, 660628, 667128]⟩,
    ⟨0, -2, 6, 13,
      [[5415, 11915, 99015, 105515], [5441, 11941, 99041, 105541], [59, 6559, 93659, 100159], [111, 6611, 93711, 100211], [62615, 69115, 156215, 162715]],
      [374459, 380959, 468059, 474559]⟩,
    ⟨0, -2, 7, 16,
      [[5428, 11928, 99028, 105528], [72, 6572, 93672, 100172], [124, 6624, 93724, 100224], [62602, 69102, 156202, 162702], [62628, 69128, 156228, 162728]],
      [187324, 193824, 280924, 287424]⟩,
    ⟨0, -2, 8, 14,
      [[5441, 11941, 99041, 105541], [85, 6585, 93685, 100185], [124, 6624, 93724, 100224], [62615, 69115, 156215, 162715], [62641, 69141, 156241, 162741]],
      [561685, 568185, 655285, 661785]⟩,
    ⟨0, -2, 9, 15,
      [[5454, 11954, 99054, 105554], [98, 6598, 93698, 100198], [111, 6611, 93711, 100211], [62654, 69154, 156254, 162754]],
      [374511, 381011, 468111, 474611]⟩,
    ⟨0, -1, 0, 10,
      [[1, 6501, 31207, 37707], [33, 6533, 93633, 100133], [150, 6650, 93750, 100250], [2, 1307, 7802, 94907]],
      [187350, 193850, 280950, 287450]⟩,
    ⟨0, -1, 1, 9,
      [[14, 6514, 31220, 37720], [137, 6637, 93737, 100237], [176, 6676, 93776, 100276], [15, 1320, 7815, 94920]],
      [187376, 193876, 280976, 287476]⟩,
    ⟨0, -1, 2, 1,
      [[27, 6527, 31233, 37733], [189, 6689, 93789, 100289], [0, 1301, 2602, 32507], [28, 1333, 7828, 94933]],
      [187200, 188501, 189802, 219707]⟩,
    ⟨0, -1, 3, 8,
      [[40, 6540, 31246, 37746], [150, 6650, 93750, 100250], [202, 6702, 93802, 100302], [41, 1346, 7841, 94946]],
      [374602, 381102, 468202, 474702]⟩,
    ⟨0, -1, 4, 2,
      [[53, 6553, 31259, 37759], [163, 6663, 93763, 100263], [215, 6715, 93815, 100315], [54, 1359, 7854, 94959]],
      [187363, 193863, 280963, 287463]⟩,
    ⟨0, -1, 5, 7,
      [[66, 6566, 31272, 37772], [92, 6592, 31298, 37798], [176, 6676, 93776, 100276], [228, 6728, 93828, 100328], [67, 1372, 7867, 94972]],
      [561692, 568192, 592898, 599398]⟩,
    ⟨0, -1, 6, 3,
      [[79, 6579, 31285, 37785], [105, 6605, 31311, 37811], [189, 6689, 93789, 100289], [241, 6741, 93841, 100341], [80, 1385, 7880, 94985]],
      [374589, 381089, 468189, 474689]⟩,
    ⟨0, -1, 7, 6,
      [[92, 6592, 31298, 37798], [202, 6702, 93802, 100302], [254, 6754, 93854, 100354], [67, 1372, 7867, 94972], [93, 1398, 7893, 94998]],
      [187454, 193954, 281054, 287554]⟩,
    ⟨0, -1, 8, 4,
      [[105, 6605, 31311, 37811], [215, 6715, 93815, 100315], [254, 6754, 93854, 100354], [80, 1385, 7880, 94985], [106, 1411, 7906, 95011]],
      [561815, 568315, 655415, 661915]⟩,
    ⟨0, -1, 9, 5,
      [[118, 6618, 31324, 37824], [228, 6728, 93828, 100328], [241, 6741, 93841, 100341], [119, 1424, 7919, 95024]],
      [374641, 381141, 468241, 474741]⟩]⟩,
  ⟨2, 1, -1, 10, 0, [(0, -10, 1), (1, 1, 1)], 0, -10, 1, 10, 1, 1, 1, 10,
   [⟨2, -1, 0, 11,
      [[2, 6502, 32378, 38878], [5228, 11728, 37604, 44104], [21, 6521, 93621, 100121], [138, 6638, 93738, 100238]],
      [561602, 568102, 593978, 600478]⟩,
    ⟨2, -1, 1, 10,
      [[15, 6515, 32391, 38891], [8, 6508, 93608, 100108], [47, 6547, 93647, 100147], [151, 6651, 93751, 100251]],
      [561615, 568115, 593991, 600491]⟩,
    ⟨2, -1, 2, 3,
      [[28, 6528, 32404, 38904], [60, 6560, 93660, 100160], [133, 1438, 7933, 95038], [164, 6664, 93764, 100264]],
      [561628, 568128, 594004, 600504]⟩,
    ⟨2, -1, 3, 9,
      [[41, 6541, 32417, 38917], [21, 6521, 93621, 100121], [73, 6573, 93673, 100173], [177, 6677, 93777, 100277]],
      [561641, 568141, 594017, 600517]⟩,
    ⟨2, -1, 4, 4,
      [[54, 6554, 32430, 38930], [34, 6534, 93634, 100134], [86, 6586, 93686, 100186], [190, 6690, 93790, 100290]],
      [561654, 568154, 594030, 600530]⟩,
    ⟨2, -1, 5, 8,
      [[67, 6567, 32443, 38943], [93, 6593, 32469, 38969], [47, 6547, 93647, 100147], [99, 6599, 93699, 100199], [203, 6703, 93803, 100303]],
      [748867, 755367, 781243, 787743]⟩,
    ⟨2, -1, 6, 5,
      [[80, 6580, 32456, 38956], [106, 6606, 32482, 38982], [60, 6560, 93660, 100160], [112, 6612, 93712, 100212], [216, 6716, 93816, 100316]],
      [748880, 755380, 781256, 787756]⟩,
    ⟨2, -1, 7, 8,
      [[93, 6593, 32469, 38969], [73, 6573, 93673, 100173], [125, 6625, 93725, 100225], [203, 6703, 93803, 100303], [229, 6729, 93829, 100329]],
      [748893, 755393, 781269, 787769]⟩,
    ⟨2, -1, 8, 6,
      [[106, 6606, 32482, 38982], [86, 6586, 93686, 100186], [125, 6625, 93725, 100225], [216, 6716, 93816, 100316], [242, 6742, 93842, 100342]],
      [748906, 755406, 781282, 787782]⟩,
    ⟨2, -1, 9, 7,
      [[119, 6619, 32495, 38995], [99, 6599, 93699, 100199], [112, 6612, 93712, 100212], [255, 6755, 93855, 100355]],
      [561719, 568219, 594095, 600595]⟩,
    ⟨3, -1, 0, 12,
      [[8, 6508, 93608, 100108], [5234, 11734, 98834, 105334], [151, 6651, 93751, 100251], [268, 6768, 93868, 100368]],
      [561608, 568108, 655208, 661708]⟩,
    ⟨3, -1, 1, 11,
      [[21, 6521, 93621, 100121], [138, 6638, 93738, 100238], [177, 6677, 93777, 100277], [281, 6781, 93881, 100381]],
      [561621, 568121, 655221, 661721]⟩,
    ⟨3, -1, 2, 4,
      [[34, 6534, 93634, 100134], [190, 6690, 93790, 100290], [263, 1568, 8063, 95168], [294, 6794, 93894, 100394]],
      [561634, 568134, 655234, 661734]⟩,
    ⟨3, -1, 3, 10,
      [[47, 6547, 93647, 100147], [151, 6651, 93751, 100251], [203, 6703, 93803, 100303], [307, 6807, 93907, 100407]],
      [561647, 568147, 655247, 661747]⟩,
    ⟨3, -1, 4, 5,
      [[60, 6560, 93660, 100160], [164, 6664, 93764, 100264], [216, 6716, 93816, 100316], [320, 6820, 93920, 100420]],
      [561660, 568160, 655260, 661760]⟩,
    ⟨3, -1, 5, 9,
      [[73, 6573, 93673, 100173], [99, 6599, 93699, 100199], [177, 6677, 93777, 100277], [229, 6729, 93829, 100329], [333, 6833, 93933, 100433]],
      [748873, 755373, 842473, 848973]⟩,
    ⟨3, -1, 6, 6,
      [[86, 6586, 93686, 100186], [112, 6612, 93712, 100212], [190, 6690, 93790, 100290], [242, 6742, 93842, 100342], [346, 6846, 93946, 100446]],
      [748886, 755386, 842486, 848986]⟩,
    ⟨3, -1, 7, 9,
      [[99, 6599, 93699, 100199], [203, 6703, 93803, 100303], [255, 6755, 93855, 100355], [333, 6833, 93933, 100433], [359, 6859, 93959, 100459]],
      [748899, 755399, 842499, 848999]⟩,
    ⟨3, -1, 8, 7,
      [[112, 6612, 93712, 100212], [216, 6716, 93816, 100316], [255, 6755, 93855, 100355], [346, 6846, 93946, 100446], [372, 6872, 93972, 100472]],
      [748912, 755412, 842512, 849012]⟩,
    ⟨3, -1, 9, 8,
      [[125, 6625, 93725, 100225], [229, 6729, 93829, 100329], [242, 6742, 93842, 100342], [385, 6885, 93985, 100485]],
      [561725, 568225, 655325, 661825]⟩,
    ⟨4, -1, 0, 13,
      [[138, 6638, 93738, 100238], [5364, 11864, 98964, 105464], [281, 6781, 93881, 100381], [398, 6898, 93998, 100498]],
      [561738, 568238, 655338, 661838]⟩,
    ⟨4, -1, 1, 12,
      [[151, 6651, 93751, 100251], [268, 6768, 93868, 100368], [307, 6807, 93907, 100407], [411, 6911, 94011, 100511]],
      [561751, 568251, 655351, 661851]⟩,
    ⟨4, -1, 2, 5,
      [[164, 6664, 93764, 100264], [320, 6820, 93920, 100420], [393, 1698, 8193, 95298], [424, 6924, 94024, 100524]],
      [561764, 568264, 655364, 661864]⟩,
    ⟨4, -1, 3, 11,
      [[177, 6677, 93777, 100277], [281, 6781, 93881, 100381], [333, 6833, 93933, 100433], [437, 6937, 94037, 100537]],
      [561777, 568277, 655377, 661877]⟩,
    ⟨4, -1, 4, 6,
      [[190, 6690, 93790, 100290], [294, 6794, 93894, 100394], [346, 6846, 93946, 100446], [450, 6950, 94050, 100550]],
      [561790, 568290, 655390, 661890]⟩,
    ⟨4, -1, 5, 10,
      [[203, 6703, 93803, 100303], [229, 6729, 93829, 100329], [307, 6807, 93907, 100407], [359, 6859, 93959, 100459], [463, 6963, 94063, 100563]],
      [749003, 755503, 842603, 849103]⟩,
    ⟨4, -1, 6, 7,
      [[216, 6716, 93816, 100316], [242, 6742, 93842, 100342], [320, 6820, 93920, 100420], [372, 6872, 93972, 100472], [476, 6976, 94076, 100576]],
      [749016, 755516, 842616, 849116]⟩,
    ⟨4, -1, 7, 10,
      [[229, 6729, 93829, 100329], [333, 6833, 93933, 100433], [385, 6885, 93985, 100485], [463, 6963, 94063, 100563], [489, 6989, 94089, 100589]],
      [749029, 755529, 842629, 849129]⟩,
    ⟨4, -1, 8, 8,
      [[242, 6742, 93842, 100342], [346, 6846, 93946, 100446], [385, 6885, 93985, 100485], [476, 6976, 94076, 100576], [502, 7002, 94102, 100602]],
      [749042, 755542, 842642, 849142]⟩,
    ⟨4, -1, 9, 9,
      [[255, 6755, 93855, 100355], [359, 6859, 93959, 100459], [372, 6872, 93972, 100472], [515, 7015, 94115, 100615]],
      [561855, 568355, 655455, 661955]⟩,
    ⟨5, -1, 0, 14,
      [[268, 6768, 93868, 100368], [5494, 11994, 99094, 105594], [411, 6911, 94011, 100511], [528, 7028, 94128, 100628]],
      [561868, 568368, 655468, 661968]⟩,
    ⟨5, -1, 1, 13,
      [[281, 6781, 93881, 100381], [398, 6898, 93998, 100498], [437, 6937, 94037, 100537], [541, 7041, 94141, 100641]],
      [561881, 568381, 655481, 661981]⟩,
    ⟨5, -1, 2, 6,
      [[294, 6794, 93894, 100394], [450, 6950, 94050, 100550], [523, 1828, 8323, 95428], [554, 7054, 94154, 100654]],
      [561894, 568394, 655494, 661994]⟩,
    ⟨5, -1, 3, 12,
      [[307, 6807, 93907, 100407], [411, 6911, 94011, 100511], [463, 6963, 94063, 100563], [567, 7067, 94167, 100667]],
      [561907, 568407, 655507, 662007]⟩,
    ⟨5, -1, 4, 7,
      [[320, 6820, 93920, 100420], [424, 6924, 94024, 100524], [476, 6976, 94076, 100576], [580, 7080, 94180, 100680]],
      [561920, 568420, 655520, 662020]⟩,
    ⟨5, -1, 5, 11,
      [[333, 6833, 93933, 100433], [359, 6859, 93959, 100459], [437, 6937, 94037, 100537], [489, 6989, 94089, 100589], [593, 7093, 94193, 100693]],
      [749133, 755633, 842733, 849233]⟩,
    ⟨5, -1, 6, 8,
      [[346, 6846, 93946, 100446], [372, 6872, 93972, 100472], [450, 6950, 94050, 100550], [502, 7002, 94102, 100602], [606, 7106, 94206, 100706]],
      [749146, 755646, 842746, 849246]⟩,
    ⟨5, -1, 7, 11,
      [[359, 6859, 93959, 100459], [463, 6963, 94063, 100563], [515, 7015, 94115, 100615], [593, 7093, 94193, 100693], [619, 7119, 94219, 100719]],
      [749159, 755659, 842759, 849259]⟩,
    ⟨5, -1, 8, 9,
      [[372, 6872, 93972, 100472], [476, 6976, 94076, 100576], [515, 7015, 94115, 100615], [606, 7106, 94206, 100706], [632, 7132, 94232, 100732]],
      [749172, 755672, 842772, 849272]⟩,
    ⟨5, -1, 9, 10,
      [[385, 6885, 93985, 100485], [489, 6989, 94089, 100589], [502, 7002, 94102, 100602], [645, 7145, 94245, 100745]],
      [561985, 568485, 655585, 662085]⟩,
    ⟨6, -1, 0, 15,
      [[398, 6898, 93998, 100498], [5624, 12124, 99224, 105724], [541, 7041, 94141, 100641], [658, 7158, 94258, 100758]],
      [561998, 568498, 655598, 662098]⟩,
    ⟨6, -1, 1, 14,
      [[411, 6911, 94011, 100511], [528, 7028, 94128, 100628], [567, 7067, 94167, 100667], [671, 7171, 94271, 100771]],
      [562011, 568511, 655611, 662111]⟩,
    ⟨6, -1, 2, 7,
      [[424, 6924, 94024, 100524], [580, 7080, 94180, 100680], [653, 1958, 8453, 95558], [684, 7184, 94284, 100784]],
      [562024, 568524, 655624, 662124]⟩,
    ⟨6, -1, 3, 13,
      [[437, 6937, 94037, 100537], [541, 7041, 94141, 100641], [593, 7093, 94193, 100693], [697, 7197, 94297, 100797]],
      [562037, 568537, 655637, 662137]⟩,
    ⟨6, -1, 4, 8,
      [[450, 6950, 94050, 100550], [554, 7054, 94154, 100654], [606, 7106, 94206, 100706], [710, 7210, 94310, 100810]],
      [562050, 568550, 655650, 662150]⟩,
    ⟨6, -1, 5, 12,
      [[463, 6963, 94063, 100563], [489, 6989, 94089, 100589], [567, 7067, 94167, 100667], [619, 7119, 94219, 100719], [723, 7223, 94323, 100823]],
      [749263, 755763, 842863, 849363]⟩,
    ⟨6, -1, 6, 9,
      [[476, 6976, 94076, 100576], [502, 7002, 94102, 100602], [580, 7080, 94180, 100680], [632, 7132, 94232, 100732], [736, 7236, 94336, 100836]],
      [749276, 755776, 842876, 849376]⟩,
    ⟨6, -1, 7, 12,
      [[489, 6989, 94089, 100589], [593, 7093, 94193, 100693], [645, 7145, 94245, 100745], [723, 7223, 94323, 100823], [749, 7249, 94349, 100849]],
      [749289, 755789, 842889, 849389]⟩,
    ⟨6, -1, 8, 10,
      [[502, 7002, 94102, 100602], [606, 7106, 94206, 100706], [645, 7145, 94245, 100745], [736, 7236, 94336, 100836], [762, 7262, 94362, 100862]],
      [749302, 755802, 842902, 849402]⟩,
    ⟨6, -1, 9, 11,
      [[515, 7015, 94115, 100615], [619, 7119, 94219, 100719], [632, 7132, 94232, 100732], [775, 7275, 94375, 100875]],
      [562115, 568615, 655715, 662215]⟩,
    ⟨7, -1, 0, 16,
      [[528, 7028, 94128, 100628], [5754, 12254, 99354, 105854], [671, 7171, 94271, 100771], [788, 7288, 94388, 100888]],
      [562128, 568628, 655728, 662228]⟩,
    ⟨7, -1, 1, 15,
      [[541, 7041, 94141, 100641], [658, 7158, 94258, 100758], [697, 7197, 94297, 100797], [801, 7301, 94401, 100901]],
      [562141, 568641, 655741, 662241]⟩,
    ⟨7, -1, 2, 8,
      [[554, 7054, 94154, 100654], [710, 7210, 94310, 100810], [783, 2088, 8583, 95688], [814, 7314, 94414, 100914]],
      [562154, 568654, 655754, 662254]⟩,
    ⟨7, -1, 3, 14,
      [[567, 7067, 94167, 100667], [671, 7171, 94271, 100771], [723, 7223, 94323, 100823], [827, 7327, 94427, 100927]],
      [562167, 568667, 655767, 662267]⟩,
    ⟨7, -1, 4, 9,
      [[580, 7080, 94180, 100680], [684, 7184, 94284, 100784], [736, 7236, 94336, 100836], [840, 7340, 94440, 100940]],
      [562180, 568680, 655780, 662280]⟩,
    ⟨7, -1, 5, 13,
      [[593, 7093, 94193, 100693], [619, 7119, 94219, 100719], [697, 7197, 94297, 100797], [749, 7249, 94349, 100849], [853, 7353, 94453, 100953]],
      [749393, 755893, 842993, 849493]⟩,
    ⟨7, -1, 6, 10,
      [[606, 7106, 94206, 100706], [632, 7132, 94232, 100732], [710, 7210, 94310, 100810], [762, 7262, 94362, 100862], [866, 7366, 94466, 100966]],
      [749406, 755906, 843006, 849506]⟩,
    ⟨7, -1, 7, 13,
      [[619, 7119, 94219, 100719], [723, 7223, 94323, 100823], [775, 7275, 94375, 100875], [853, 7353, 94453, 100953], [879, 7379, 94479, 100979]],
      [749419, 755919, 843019, 849519]⟩,
    ⟨7, -1, 8, 11,
      [[632, 7132, 94232, 100732], [736, 7236, 94336, 100836], [775, 7275, 94375, 100875], [866, 7366, 94466, 100966], [892, 7392, 94492, 100992]],
      [749432, 755932, 843032, 849532]⟩,
    ⟨7, -1, 9, 12,
      [[645, 7145, 94245, 100745], [749, 7249, 94349, 100849], [762, 7262, 94362, 100862], [905, 7405, 94505, 101005]],
      [562245, 568745, 655845, 662345]⟩,
    ⟨8, -1, 0, 17,
      [[658, 7158, 94258, 100758], [5884, 12384, 99484, 105984], [801, 7301, 94401, 100901], [918, 7418, 94518, 101018]],
      [562258, 568758, 655858, 662358]⟩,
    ⟨8, -1, 1, 16,
      [[671, 7171, 94271, 100771], [788, 7288, 94388, 100888], [827, 7327, 94427, 100927], [931, 7431, 94531, 101031]],
      [562271, 568771, 655871, 662371]⟩,
    ⟨8, -1, 2, 9,
      [[684, 7184, 94284, 100784], [840, 7340, 94440, 100940], [913, 2218, 8713, 95818], [944, 7444, 94544, 101044]],
      [562284, 568784, 655884, 662384]⟩,
    ⟨8, -1, 3, 15,
      [[697, 7197, 94297, 100797], [801, 7301, 94401, 100901], [853, 7353, 94453, 100953], [957, 7457, 94557, 101057]],
      [562297, 568797, 655897, 662397]⟩,
    ⟨8, -1, 4, 10,
      [[710, 7210, 94310, 100810], [814, 7314, 94414, 100914], [866, 7366, 94466, 100966], [970, 7470, 94570, 101070]],
      [562310, 568810, 655910, 662410]⟩,
    ⟨8, -1, 5, 14,
      [[723, 7223, 94323, 100823], [749, 7249, 94349, 100849], [827, 7327, 94427, 100927], [879, 7379, 94479, 100979], [983, 7483, 94583, 101083]],
      [749523, 756023, 843123, 849623]⟩,
    ⟨8, -1, 6, 11,
      [[736, 7236, 94336, 100836], [762, 7262, 94362, 100862], [840, 7340, 94440, 100940], [892, 7392, 94492, 100992], [996, 7496, 94596, 101096]],
      [749536, 756036, 843136, 849636]⟩,
    ⟨8, -1, 7, 14,
      [[749, 7249, 94349, 100849], [853, 7353, 94453, 100953], [905, 7405, 94505, 101005], [983, 7483, 94583, 101083], [1009, 7509, 94609, 101109]],
      [749549, 756049, 843149, 849649]⟩,
    ⟨8, -1, 8, 12,
      [[762, 7262, 94362, 100862], [866, 7366, 94466, 100966], [905, 7405, 94505, 101005], [996, 7496, 94596, 101096], [1022, 7522, 94622, 101122]],
      [749562, 756062, 843162, 849662]⟩,
    ⟨8, -1, 9, 13,
      [[775, 7275, 94375, 100875], [879, 7379, 94479, 100979], [892, 7392, 94492, 100992], [1035, 7535, 94635, 101135]],
      [562375, 568875, 655975, 662475]⟩,
    ⟨9, -1, 0, 18,
      [[788, 7288, 94388, 100888], [6014, 12514, 99614, 106114], [931, 7431, 94531, 101031], [1048, 7548, 94648, 101148]],
      [562388, 568888, 655988, 662488]⟩,
    ⟨9, -1, 1, 17,
      [[801, 7301, 94401, 100901], [918, 7418, 94518, 101018], [957, 7457, 94557, 101057], [1061, 7561, 94661, 101161]],
      [562401, 568901, 656001, 662501]⟩,
    ⟨9, -1, 2, 10,
      [[814, 7314, 94414, 100914], [970, 7470, 94570, 101070], [1043, 2348, 8843, 95948], [1074, 7574, 94674, 101174]],
      [562414, 568914, 656014, 662514]⟩,
    ⟨9, -1, 3, 16,
      [[827, 7327, 94427, 100927], [931, 7431, 94531, 101031], [983, 7483, 94583, 101083], [1087, 7587, 94687, 101187]],
      [562427, 568927, 656027, 662527]⟩,
    ⟨9, -1, 4, 11,
      [[840, 7340, 94440, 100940], [944, 7444, 94544, 101044], [996, 7496, 94596, 101096], [1100, 7600, 94700, 101200]],
      [562440, 568940, 656040, 662540]⟩,
    ⟨9, -1, 5, 15,
      [[853, 7353, 94453, 100953], [879, 7379, 94479, 100979], [957, 7457, 94557, 101057], [1009, 7509, 94609, 101109], [1113, 7613, 94713, 101213]],
      [749653, 756153, 843253, 849753]⟩,
    ⟨9, -1, 6, 12,
      [[866, 7366, 94466, 100966], [892, 7392, 94492, 100992], [970, 7470, 94570, 101070], [1022, 7522, 94622, 101122], [1126, 7626, 94726, 101226]],
      [749666, 756166, 843266, 849766]⟩,
    ⟨9, -1, 7, 15,
      [[879, 7379, 94479, 100979], [983, 7483, 94583, 101083], [1035, 7535, 94635, 101135], [1113, 7613, 94713, 101213], [1139, 7639, 94739, 101239]],
      [749679, 756179, 843279, 849779]⟩,
    ⟨9, -1, 8, 13,
      [[892, 7392, 94492, 100992], [996, 7496, 94596, 101096], [1035, 7535, 94635, 101135], [1126, 7626, 94726, 101226], [1152, 7652, 94752, 101252]],
      [749692, 756192, 843292, 849792]⟩,
    ⟨9, -1, 9, 14,
      [[905, 7405, 94505, 101005], [1009, 7509, 94609, 101109], [1022, 7522, 94622, 101122], [1165, 7665, 94765, 101265]],
      [562505, 569005, 656105, 662605]⟩,
    ⟨10, -1, 0, 19,
      [[918, 7418, 94518, 101018], [6144, 12644, 99744, 106244], [1061, 7561, 94661, 101161], [1178, 7678, 94778, 101278]],
      [562518, 569018, 656118, 662618]⟩,
    ⟨10, -1, 1, 18,
      [[931, 7431, 94531, 101031], [1048, 7548, 94648, 101148], [1087, 7587, 94687, 101187], [1191, 7691, 94791, 101291]],
      [562531, 569031, 656131, 662631]⟩,
    ⟨10, -1, 2, 11,
      [[944, 7444, 94544, 101044], [1100, 7600, 94700, 101200], [1173, 2478, 8973, 96078], [1204, 7704, 94804, 101304]],
      [562544, 569044, 656144, 662644]⟩,
    ⟨10, -1, 3, 17,
      [[957, 7457, 94557, 101057], [1061, 7561, 94661, 101161], [1113, 7613, 94713, 101213], [1217, 7717, 94817, 101317]],
      [562557, 569057, 656157, 662657]⟩,
    ⟨10, -1, 4, 12,
      [[970, 7470, 94570, 101070], [1074, 7574, 94674, 101174], [1126, 7626, 94726, 101226], [1230, 7730, 94830, 101330]],
      [562570, 569070, 656170, 662670]⟩,
    ⟨10, -1, 5, 16,
      [[983, 7483, 94583, 101083], [1009, 7509, 94609, 101109], [1087, 7587, 94687, 101187], [1139, 7639, 94739, 101239], [1243, 7743, 94843, 101343]],
      [749783, 756283, 843383, 849883]⟩,
    ⟨10, -1, 6, 13,
      [[996, 7496, 94596, 101096], [1022, 7522, 94622, 101122], [1100, 7600, 94700, 101200], [1152, 7652, 94752, 101252], [1256, 7756, 94856, 101356]],
      [749796, 756296, 843396, 849896]⟩,
    ⟨10, -1, 7, 16,
      [[1009, 7509, 94609, 101109], [1113, 7613, 94713, 101213], [1165, 7665, 94765, 101265], [1243, 7743, 94843, 101343], [1269, 7769, 94869, 101369]],
      [749809, 756309, 843409, 849909]⟩,
    ⟨10, -1, 8, 14,
      [[1022, 7522, 94622, 101122], [1126, 7626, 94726, 101226], [1165, 7665, 94765, 101265], [1256, 7756, 94856, 101356], [1282, 7782, 94882, 101382]],
      [749822, 756322, 843422, 849922]⟩,
    ⟨10, -1, 9, 15,
      [[1035, 7535, 94635, 101135], [1139, 7639, 94739, 101239], [1152, 7652, 94752, 101252], [1295, 7795, 94895, 101395]],
      [562635, 569135, 656235, 662735]⟩,
    ⟨11, -1, 0, 20,
      [[1048, 7548, 94648, 101148], [6274, 12774, 99874, 106374], [1191, 7691, 94791, 101291], [62408, 68908, 156008, 162508]],
      [562648, 569148, 656248, 662748]⟩,
    ⟨11, -1, 1, 19,
      [[1061, 7561, 94661, 101161], [1178, 7678, 94778, 101278], [1217, 7717, 94817, 101317], [62421, 68921, 156021, 162521]],
      [562661, 569161, 656261, 662761]⟩,
    ⟨11, -1, 2, 12,
      [[1074, 7574, 94674, 101174], [1230, 7730, 94830, 101330], [5203, 63708, 13003, 157308], [62434, 68934, 156034, 162534]],
      [562674, 569174, 656274, 662774]⟩,
    ⟨11, -1, 3, 18,
      [[1087, 7587, 94687, 101187], [1191, 7691, 94791, 101291], [1243, 7743, 94843, 101343], [62447, 68947, 156047, 162547]],
      [562687, 569187, 656287, 662787]⟩,
    ⟨11, -1, 4, 13,
      [[1100, 7600, 94700, 101200], [1204, 7704, 94804, 101304], [1256, 7756, 94856, 101356], [62460, 68960, 156060, 162560]],
      [562700, 569200, 656300, 662800]⟩,
    ⟨11, -1, 5, 17,
      [[1113, 7613, 94713, 101213], [1139, 7639, 94739, 101239], [1217, 7717, 94817, 101317], [1269, 7769, 94869, 101369], [62473, 68973, 156073, 162573]],
      [749913, 756413, 843513, 850013]⟩,
    ⟨11, -1, 6, 14,
      [[1126, 7626, 94726, 101226], [1152, 7652, 94752, 101252], [1230, 7730, 94830, 101330], [1282, 7782, 94882, 101382], [62486, 68986, 156086, 162586]],
      [749926, 756426, 843526, 850026]⟩,
    ⟨11, -1, 7, 17,
      [[1139, 7639, 94739, 101239], [1243, 7743, 94843, 101343], [1295, 7795, 94895, 101395], [62473, 68973, 156073, 162573], [62499, 68999, 156099, 162599]],
      [749939, 756439, 843539, 850039]⟩,
    ⟨11, -1, 8, 15,
      [[1152, 7652, 94752, 101252], [1256, 7756, 94856, 101356], [1295, 7795, 94895, 101395], [62486, 68986, 156086, 162586], [62512, 69012, 156112, 162612]],
      [749952, 756452, 843552, 850052]⟩,
    ⟨11, -1, 9, 16,
      [[1165, 7665, 94765, 101265], [1269, 7769, 94869, 101369], [1282, 7782, 94882, 101382], [62525, 69025, 156125, 162625]],
      [562765, 569265, 656365, 662865]⟩]⟩,
  ⟨2, 10, 0, 1, 1, [(1, -1, 1), (0, 10, 1)], 1, -1, 1, 10, 0, 10, 1, 10,
   [⟨2, 1, 0, 11,
      [[4, 2479, 7804, 96079], [159, 6659, 31365, 37865], [22, 6522, 93622, 100122], [139, 6639, 93739, 100239]],
      [561604, 564079, 569404, 657679]⟩,
    ⟨2, 1, 1, 12,
      [[17, 2492, 7817, 96092], [9, 6509, 93609, 100109], [48, 6548, 93648, 100148], [152, 6652, 93752, 100252]],
      [561617, 564092, 569417, 657692]⟩,
    ⟨2, 1, 2, 19,
      [[30, 2505, 7830, 96105], [61, 6561, 93661, 100161], [5204, 64879, 13004, 158479], [165, 6665, 93765, 100265]],
      [187261, 564105, 280861, 657705]⟩,
    ⟨2, 1, 3, 13,
      [[43, 2518, 7843, 96118], [22, 6522, 93622, 100122], [74, 6574, 93674, 100174], [178, 6678, 93778, 100278]],
      [561643, 564118, 569443, 657718]⟩,
    ⟨2, 1, 4, 18,
      [[56, 2531, 7856, 96131], [35, 6535, 93635, 100135], [87, 6587, 93687, 100187], [191, 6691, 93791, 100291]],
      [374487, 564131, 468087, 657731]⟩,
    ⟨2, 1, 5, 14,
      [[69, 2544, 7869, 96144], [95, 2570, 7895, 96170], [48, 6548, 93648, 100148], [100, 6600, 93700, 100200], [204, 6704, 93804, 100304]],
      [748869, 751344, 756669, 844944]⟩,
    ⟨2, 1, 6, 17,
      [[82, 2557, 7882, 96157], [108, 2583, 7908, 96183], [61, 6561, 93661, 100161], [113, 6613, 93713, 100213], [217, 6717, 93817, 100317]],
      [561708, 751357, 569508, 844957]⟩,
    ⟨2, 1, 7, 15,
      [[95, 2570, 7895, 96170], [74, 6574, 93674, 100174], [126, 6626, 93726, 100226], [204, 6704, 93804, 100304], [230, 6730, 93830, 100330]],
      [748895, 751370, 756695, 844970]⟩,
    ⟨2, 1, 8, 17,
      [[108, 2583, 7908, 96183], [87, 6587, 93687, 100187], [126, 6626, 93726, 100226], [217, 6717, 93817, 100317], [243, 6743, 93843, 100343]],
      [748908, 751383, 756708, 844983]⟩,
    ⟨2, 1, 9, 16,
      [[121, 2596, 7921, 96196], [100, 6600, 93700, 100200], [113, 6613, 93713, 100213], [256, 6756, 93856, 100356]],
      [561721, 564196, 569521, 657796]⟩,
    ⟨3, 1, 0, 12,
      [[9, 6509, 93609, 100109], [289, 6789, 31495, 37995], [152, 6652, 93752, 100252], [269, 6769, 93869, 100369]],
      [561609, 568109, 655209, 661709]⟩,
    ⟨3, 1, 1, 13,
      [[22, 6522, 93622, 100122], [139, 6639, 93739, 100239], [178, 6678, 93778, 100278], [282, 6782, 93882, 100382]],
      [561622, 568122, 655222, 661722]⟩,
    ⟨3, 1, 2, 20,
      [[35, 6535, 93635, 100135], [191, 6691, 93791, 100291], [62409, 68909, 156009, 162509], [295, 6795, 93895, 100395]],
      [561635, 568135, 655235, 661735]⟩,
    ⟨3, 1, 3, 14,
      [[48, 6548, 93648, 100148], [152, 6652, 93752, 100252], [204, 6704, 93804, 100304], [308, 6808, 93908, 100408]],
      [561648, 568148, 655248, 661748]⟩,
    ⟨3, 1, 4, 19,
      [[61, 6561, 93661, 100161], [165, 6665, 93765, 100265], [217, 6717, 93817, 100317], [321, 6821, 93921, 100421]],
      [561661, 568161, 655261, 661761]⟩,
    ⟨3, 1, 5, 15,
      [[74, 6574, 93674, 100174], [100, 6600, 93700, 100200], [178, 6678, 93778, 100278], [230, 6730, 93830, 100330], [334, 6834, 93934, 100434]],
      [748874, 755374, 842474, 848974]⟩,
    ⟨3, 1, 6, 18,
      [[87, 6587, 93687, 100187], [113, 6613, 93713, 100213], [191, 6691, 93791, 100291], [243, 6743, 93843, 100343], [347, 6847, 93947, 100447]],
      [748887, 755387, 842487, 848987]⟩,
    ⟨3, 1, 7, 16,
      [[100, 6600, 93700, 100200], [204, 6704, 93804, 100304], [256, 6756, 93856, 100356], [334, 6834, 93934, 100434], [360, 6860, 93960, 100460]],
      [748900, 755400, 842500, 849000]⟩,
    ⟨3, 1, 8, 18,
      [[113, 6613, 93713, 100213], [217, 6717, 93817, 100317], [256, 6756, 93856, 100356], [347, 6847, 93947, 100447], [373, 6873, 93973, 100473]],
      [748913, 755413, 842513, 849013]⟩,
    ⟨3, 1, 9, 17,
      [[126, 6626, 93726, 100226], [230, 6730, 93830, 100330], [243, 6743, 93843, 100343], [386, 6886, 93986, 100486]],
      [561726, 568226, 655326, 661826]⟩,
    ⟨4, 1, 0, 13,
      [[139, 6639, 93739, 100239], [419, 6919, 31625, 38125], [282, 6782, 93882, 100382], [399, 6899, 93999, 100499]],
      [561739, 568239, 655339, 661839]⟩,
    ⟨4, 1, 1, 14,
      [[152, 6652, 93752, 100252], [269, 6769, 93869, 100369], [308, 6808, 93908, 100408], [412, 6912, 94012, 100512]],
      [561752, 568252, 655352, 661852]⟩,
    ⟨4, 1, 2, 21,
      [[165, 6665, 93765, 100265], [321, 6821, 93921, 100421], [62539, 69039, 156139, 162639], [425, 6925, 94025, 100525]],
      [561765, 568265, 655365, 661865]⟩,
    ⟨4, 1, 3, 15,
      [[178, 6678, 93778, 100278], [282, 6782, 93882, 100382], [334, 6834, 93934, 100434], [438, 6938, 94038, 100538]],
      [561778, 568278, 655378, 661878]⟩,
    ⟨4, 1, 4, 20,
      [[191, 6691, 93791, 100291], [295, 6795, 93895, 100395], [347, 6847, 93947, 100447], [451, 6951, 94051, 100551]],
      [561791, 568291, 655391, 661891]⟩,
    ⟨4, 1, 5, 16,
      [[204, 6704, 93804, 100304], [230, 6730, 93830, 100330], [308, 6808, 93908, 100408], [360, 6860, 93960, 100460], [464, 6964, 94064, 100564]],
      [749004, 755504, 842604, 849104]⟩,
    ⟨4, 1, 6, 19,
      [[217, 6717, 93817, 100317], [243, 6743, 93843, 100343], [321, 6821, 93921, 100421], [373, 6873, 93973, 100473], [477, 6977, 94077, 100577]],
      [749017, 755517, 842617, 849117]⟩,
    ⟨4, 1, 7, 17,
      [[230, 6730, 93830, 100330], [334, 6834, 93934, 100434], [386, 6886, 93986, 100486], [464, 6964, 94064, 100564], [490, 6990, 94090, 100590]],
      [749030, 755530, 842630, 849130]⟩,
    ⟨4, 1, 8, 19,
      [[243, 6743, 93843, 100343], [347, 6847, 93947, 100447], [386, 6886, 93986, 100486], [477, 6977, 94077, 100577], [503, 7003, 94103, 100603]],
      [749043, 755543, 842643, 849143]⟩,
    ⟨4, 1, 9, 18,
      [[256, 6756, 93856, 100356], [360, 6860, 93960, 100460], [373, 6873, 93973, 100473], [516, 7016, 94116, 100616]],
      [561856, 568356, 655456, 661956]⟩,
    ⟨5, 1, 0, 14,
      [[269, 6769, 93869, 100369], [549, 7049, 31755, 38255], [412, 6912, 94012, 100512], [529, 7029, 94129, 100629]],
      [561869, 568369, 655469, 661969]⟩,
    ⟨5, 1, 1, 15,
      [[282, 6782, 93882, 100382], [399, 6899, 93999, 100499], [438, 6938, 94038, 100538], [542, 7042, 94142, 100642]],
      [561882, 568382, 655482, 661982]⟩,
    ⟨5, 1, 2, 22,
      [[295, 6795, 93895, 100395], [451, 6951, 94051, 100551], [62669, 69169, 156269, 162769], [555, 7055, 94155, 100655]],
      [561895, 568395, 655495, 661995]⟩,
    ⟨5, 1, 3, 16,
      [[308, 6808, 93908, 100408], [412, 6912, 94012, 100512], [464, 6964, 94064, 100564], [568, 7068, 94168, 100668]],
      [561908, 568408, 655508, 662008]⟩,
    ⟨5, 1, 4, 21,
      [[321, 6821, 93921, 100421], [425, 6925, 94025, 100525], [477, 6977, 94077, 100577], [581, 7081, 94181, 100681]],
      [561921, 568421, 655521, 662021]⟩,
    ⟨5, 1, 5, 17,
      [[334, 6834, 93934, 100434], [360, 6860, 93960, 100460], [438, 6938, 94038, 100538], [490, 6990, 94090, 100590], [594, 7094, 94194, 100694]],
      [749134, 755634, 842734, 849234]⟩,
    ⟨5, 1, 6, 20,
      [[347, 6847, 93947, 100447], [373, 6873, 93973, 100473], [451, 6951, 94051, 100551], [503, 7003, 94103, 100603], [607, 7107, 94207, 100707]],
      [749147, 755647, 842747, 849247]⟩,
    ⟨5, 1, 7, 18,
      [[360, 6860, 93960, 100460], [464, 6964, 94064, 100564], [516, 7016, 94116, 100616], [594, 7094, 94194, 100694], [620, 7120, 94220, 100720]],
      [749160, 755660, 842760, 849260]⟩,
    ⟨5, 1, 8, 20,
      [[373, 6873, 93973, 100473], [477, 6977, 94077, 100577], [516, 7016, 94116, 100616], [607, 7107, 94207, 100707], [633, 7133, 94233, 100733]],
      [749173, 755673, 842773, 849273]⟩,
    ⟨5, 1, 9, 19,
      [[386, 6886, 93986, 100486], [490, 6990, 94090, 100590], [503, 7003, 94103, 100603], [646, 7146, 94246, 100746]],
      [561986, 568486, 655586, 662086]⟩,
    ⟨6, 1, 0, 15,
      [[399, 6899, 93999, 100499], [679, 7179, 31885, 38385], [542, 7042, 94142, 100642], [659, 7159, 94259, 100759]],
      [561999, 568499, 655599, 662099]⟩,
    ⟨6, 1, 1, 16,
      [[412, 6912, 94012, 100512], [529, 7029, 94129, 100629], [568, 7068, 94168, 100668], [672, 7172, 94272, 100772]],
      [562012, 568512, 655612, 662112]⟩,
    ⟨6, 1, 2, 23,
      [[425, 6925, 94025, 100525], [581, 7081, 94181, 100681], [62799, 69299, 156399, 162899], [685, 7185, 94285, 100785]],
      [562025, 568525, 655625, 662125]⟩,
    ⟨6, 1, 3, 17,
      [[438, 6938, 94038, 100538], [542, 7042, 94142, 100642], [594, 7094, 94194, 100694], [698, 7198, 94298, 100798]],
      [562038, 568538, 655638, 662138]⟩,
    ⟨6, 1, 4, 22,
      [[451, 6951, 94051, 100551], [555, 7055, 94155, 100655], [607, 7107, 94207, 100707], [711, 7211, 94311, 100811]],
      [562051, 568551, 655651, 662151]⟩,
    ⟨6, 1, 5, 18,
      [[464, 6964, 94064, 100564], [490, 6990, 94090, 100590], [568, 7068, 94168, 100668], [620, 7120, 94220, 100720], [724, 7224, 94324, 100824]],
      [749264, 755764, 842864, 849364]⟩,
    ⟨6, 1, 6, 21,
      [[477, 6977, 94077, 100577], [503, 7003, 94103, 100603], [581, 7081, 94181, 100681], [633, 7133, 94233, 100733], [737, 7237, 94337, 100837]],
      [749277, 755777, 842877, 849377]⟩,
    ⟨6, 1, 7, 19,
      [[490, 6990, 94090, 100590], [594, 7094, 94194, 100694], [646, 7146, 94246, 100746], [724, 7224, 94324, 100824], [750, 7250, 94350, 100850]],
      [749290, 755790, 842890, 849390]⟩,
    ⟨6, 1, 8, 21,
      [[503, 7003, 94103, 100603], [607, 7107, 94207, 100707], [646, 7146, 94246, 100746], [737, 7237, 94337, 100837], [763, 7263, 94363, 100863]],
      [749303, 755803, 842903, 849403]⟩,
    ⟨6, 1, 9, 20,
      [[516, 7016, 94116, 100616], [620, 7120, 94220, 100720], [633, 7133, 94233, 100733], [776, 7276, 94376, 100876]],
      [562116, 568616, 655716, 662216]⟩,
    ⟨7, 1, 0, 16,
      [[529, 7029, 94129, 100629], [809, 7309, 32015, 38515], [672, 7172, 94272, 100772], [789, 7289, 94389, 100889]],
      [562129, 568629, 655729, 662229]⟩,
    ⟨7, 1, 1, 17,
      [[542, 7042, 94142, 100642], [659, 7159, 94259, 100759], [698, 7198, 94298, 100798], [802, 7302, 94402, 100902]],
      [562142, 568642, 655742, 662242]⟩,
    ⟨7, 1, 2, 24,
      [[555, 7055, 94155, 100655], [711, 7211, 94311, 100811], [62929, 69429, 156529, 163029], [815, 7315, 94415, 100915]],
      [562155, 568655, 655755, 662255]⟩,
    ⟨7, 1, 3, 18,
      [[568, 7068, 94168, 100668], [672, 7172, 94272, 100772], [724, 7224, 94324, 100824], [828, 7328, 94428, 100928]],
      [562168, 568668, 655768, 662268]⟩,
    ⟨7, 1, 4, 23,
      [[581, 7081, 94181, 100681], [685, 7185, 94285, 100785], [737, 7237, 94337, 100837], [841, 7341, 94441, 100941]],
      [562181, 568681, 655781, 662281]⟩,
    ⟨7, 1, 5, 19,
      [[594, 7094, 94194, 100694], [620, 7120, 94220, 100720], [698, 7198, 94298, 100798], [750, 7250, 94350, 100850], [854, 7354, 94454, 100954]],
      [749394, 755894, 842994, 849494]⟩,
    ⟨7, 1, 6, 22,
      [[607, 7107, 94207, 100707], [633, 7133, 94233, 100733], [711, 7211, 94311, 100811], [763, 7263, 94363, 100863], [867, 7367, 94467, 100967]],
      [749407, 755907, 843007, 849507]⟩,
    ⟨7, 1, 7, 20,
      [[620, 7120, 94220, 100720], [724, 7224, 94324, 100824], [776, 7276, 94376, 100876], [854, 7354, 94454, 100954], [880, 7380, 94480, 100980]],
      [749420, 755920, 843020, 849520]⟩,
    ⟨7, 1, 8, 22,
      [[633, 7133, 94233, 100733], [737, 7237, 94337, 100837], [776, 7276, 94376, 100876], [867, 7367, 94467, 100967], [893, 7393, 94493, 100993]],
      [749433, 755933, 843033, 849533]⟩,
    ⟨7, 1, 9, 21,
      [[646, 7146, 94246, 100746], [750, 7250, 94350, 100850], [763, 7263, 94363, 100863], [906, 7406, 94506, 101006]],
      [562246, 568746, 655846, 662346]⟩,
    ⟨8, 1, 0, 17,
      [[659, 7159, 94259, 100759], [939, 7439, 32145, 38645], [802, 7302, 94402, 100902], [919, 7419, 94519, 101019]],
      [562259, 568759, 655859, 662359]⟩,
    ⟨8, 1, 1, 18,
      [[672, 7172, 94272, 100772], [789, 7289, 94389, 100889], [828, 7328, 94428, 100928], [932, 7432, 94532, 101032]],
      [562272, 568772, 655872, 662372]⟩,
    ⟨8, 1, 2, 25,
      [[685, 7185, 94285, 100785], [841, 7341, 94441, 100941], [63059, 69559, 156659, 163159], [945, 7445, 94545, 101045]],
      [562285, 568785, 655885, 662385]⟩,
    ⟨8, 1, 3, 19,
      [[698, 7198, 94298, 100798], [802, 7302, 94402, 100902], [854, 7354, 94454, 100954], [958, 7458, 94558, 101058]],
      [562298, 568798, 655898, 662398]⟩,
    ⟨8, 1, 4, 24,
      [[711, 7211, 94311, 100811], [815, 7315, 94415, 100915], [867, 7367, 94467, 100967], [971, 7471, 94571, 101071]],
      [562311, 568811, 655911, 662411]⟩,
    ⟨8, 1, 5, 20,
      [[724, 7224, 94324, 100824], [750, 7250, 94350, 100850], [828, 7328, 94428, 100928], [880, 7380, 94480, 100980], [984, 7484, 94584, 101084]],
      [749524, 756024, 843124, 849624]⟩,
    ⟨8, 1, 6, 23,
      [[737, 7237, 94337, 100837], [763, 7263, 94363, 100863], [841, 7341, 94441, 100941], [893, 7393, 94493, 100993], [997, 7497, 94597, 101097]],
      [749537, 756037, 843137, 849637]⟩,
    ⟨8, 1, 7, 21,
      [[750, 7250, 94350, 100850], [854, 7354, 94454, 100954], [906, 7406, 94506, 101006], [984, 7484, 94584, 101084], [1010, 7510, 94610, 101110]],
      [749550, 756050, 843150, 849650]⟩,
    ⟨8, 1, 8, 23,
      [[763, 7263, 94363, 100863], [867, 7367, 94467, 100967], [906, 7406, 94506, 101006], [997, 7497, 94597, 101097], [1023, 7523, 94623, 101123]],
      [749563, 756063, 843163, 849663]⟩,
    ⟨8, 1, 9, 22,
      [[776, 7276, 94376, 100876], [880, 7380, 94480, 100980], [893, 7393, 94493, 100993], [1036, 7536, 94636, 101136]],
      [562376, 568876, 655976, 662476]⟩,
    ⟨9, 1, 0, 18,
      [[789, 7289, 94389, 100889], [1069, 7569, 32275, 38775], [932, 7432, 94532, 101032], [1049, 7549, 94649, 101149]],
      [562389, 568889, 655989, 662489]⟩,
    ⟨9, 1, 1, 19,
      [[802, 7302, 94402, 100902], [919, 7419, 94519, 101019], [958, 7458, 94558, 101058], [1062, 7562, 94662, 101162]],
      [562402, 568902, 656002, 662502]⟩,
    ⟨9, 1, 2, 26,
      [[815, 7315, 94415, 100915], [971, 7471, 94571, 101071], [63189, 69689, 156789, 163289], [1075, 7575, 94675, 101175]],
      [562415, 568915, 656015, 662515]⟩,
    ⟨9, 1, 3, 20,
      [[828, 7328, 94428, 100928], [932, 7432, 94532, 101032], [984, 7484, 94584, 101084], [1088, 7588, 94688, 101188]],
      [562428, 568928, 656028, 662528]⟩,
    ⟨9, 1, 4, 25,
      [[841, 7341, 94441, 100941], [945, 7445, 94545, 101045], [997, 7497, 94597, 101097], [1101, 7601, 94701, 101201]],
      [562441, 568941, 656041, 662541]⟩,
    ⟨9, 1, 5, 21,
      [[854, 7354, 94454, 100954], [880, 7380, 94480, 100980], [958, 7458, 94558, 101058], [1010, 7510, 94610, 101110], [1114, 7614, 94714, 101214]],
      [749654, 756154, 843254, 849754]⟩,
    ⟨9, 1, 6, 24,
      [[867, 7367, 94467, 100967], [893, 7393, 94493, 100993], [971, 7471, 94571, 101071], [1023, 7523, 94623, 101123], [1127, 7627, 94727, 101227]],
      [749667, 756167, 843267, 849767]⟩,
    ⟨9, 1, 7, 22,
      [[880, 7380, 94480, 100980], [984, 7484, 94584, 101084], [1036, 7536, 94636, 101136], [1114, 7614, 94714, 101214], [1140, 7640, 94740, 101240]],
      [749680, 756180, 843280, 849780]⟩,
    ⟨9, 1, 8, 24,
      [[893, 7393, 94493, 100993], [997, 7497, 94597, 101097], [1036, 7536, 94636, 101136], [1127, 7627, 94727, 101227], [1153, 7653, 94753, 101253]],
      [749693, 756193, 843293, 849793]⟩,
    ⟨9, 1, 9, 23,
      [[906, 7406, 94506, 101006], [1010, 7510, 94610, 101110], [1023, 7523, 94623, 101123], [1166, 7666, 94766, 101266]],
      [562506, 569006, 656106, 662606]⟩,
    ⟨10, 1, 0, 19,
      [[919, 7419, 94519, 101019], [1199, 7699, 32405, 38905], [1062, 7562, 94662, 101162], [1179, 7679, 94779, 101279]],
      [562519, 569019, 656119, 662619]⟩,
    ⟨10, 1, 1, 20,
      [[932, 7432, 94532, 101032], [1049, 7549, 94649, 101149], [1088, 7588, 94688, 101188], [1192, 7692, 94792, 101292]],
      [562532, 569032, 656132, 662632]⟩,
    ⟨10, 1, 2, 27,
      [[945, 7445, 94545, 101045], [1101, 7601, 94701, 101201], [63319, 69819, 156919, 163419], [1205, 7705, 94805, 101305]],
      [562545, 569045, 656145, 662645]⟩,
    ⟨10, 1, 3, 21,
      [[958, 7458, 94558, 101058], [1062, 7562, 94662, 101162], [1114, 7614, 94714, 101214], [1218, 7718, 94818, 101318]],
      [562558, 569058, 656158, 662658]⟩,
    ⟨10, 1, 4, 26,
      [[971, 7471, 94571, 101071], [1075, 7575, 94675, 101175], [1127, 7627, 94727, 101227], [1231, 7731, 94831, 101331]],
      [562571, 569071, 656171, 662671]⟩,
    ⟨10, 1, 5, 22,
      [[984, 7484, 94584, 101084], [1010, 7510, 94610, 101110], [1088, 7588, 94688, 101188], [1140, 7640, 94740, 101240], [1244, 7744, 94844, 101344]],
      [749784, 756284, 843384, 849884]⟩,
    ⟨10, 1, 6, 25,
      [[997, 7497, 94597, 101097], [1023, 7523, 94623, 101123], [1101, 7601, 94701, 101201], [1153, 7653, 94753, 101253], [1257, 7757, 94857, 101357]],
      [749797, 756297, 843397, 849897]⟩,
    ⟨10, 1, 7, 23,
      [[1010, 7510, 94610, 101110], [1114, 7614, 94714, 101214], [1166, 7666, 94766, 101266], [1244, 7744, 94844, 101344], [1270, 7770, 94870, 101370]],
      [749810, 756310, 843410, 849910]⟩,
    ⟨10, 1, 8, 25,
      [[1023, 7523, 94623, 101123], [1127, 7627, 94727, 101227], [1166, 7666, 94766, 101266], [1257, 7757, 94857, 101357], [1283, 7783, 94883, 101383]],
      [749823, 756323, 843423, 849923]⟩,
    ⟨10, 1, 9, 24,
      [[1036, 7536, 94636, 101136], [1140, 7640, 94740, 101240], [1153, 7653, 94753, 101253], [1296, 7796, 94896, 101396]],
      [562636, 569136, 656236, 662736]⟩,
    ⟨11, 1, 0, 20,
      [[1049, 7549, 94649, 101149], [5229, 11729, 36435, 42935], [1192, 7692, 94792, 101292], [5209, 11709, 98809, 105309]],
      [562649, 569149, 656249, 662749]⟩,
    ⟨11, 1, 1, 21,
      [[1062, 7562, 94662, 101162], [1179, 7679, 94779, 101279], [1218, 7718, 94818, 101318], [5222, 11722, 98822, 105322]],
      [562662, 569162, 656262, 662762]⟩,
    ⟨11, 1, 2, 28,
      [[1075, 7575, 94675, 101175], [1231, 7731, 94831, 101331], [63449, 69949, 157049, 163549], [5235, 11735, 98835, 105335]],
      [562675, 569175, 656275, 662775]⟩,
    ⟨11, 1, 3, 22,
      [[1088, 7588, 94688, 101188], [1192, 7692, 94792, 101292], [1244, 7744, 94844, 101344], [5248, 11748, 98848, 105348]],
      [562688, 569188, 656288, 662788]⟩,
    ⟨11, 1, 4, 27,
      [[1101, 7601, 94701, 101201], [1205, 7705, 94805, 101305], [1257, 7757, 94857, 101357], [5261, 11761, 98861, 105361]],
      [562701, 569201, 656301, 662801]⟩,
    ⟨11, 1, 5, 23,
      [[1114, 7614, 94714, 101214], [1140, 7640, 94740, 101240], [1218, 7718, 94818, 101318], [1270, 7770, 94870, 101370], [5274, 11774, 98874, 105374]],
      [749914, 756414, 843514, 850014]⟩,
    ⟨11, 1, 6, 26,
      [[1127, 7627, 94727, 101227], [1153, 7653, 94753, 101253], [1231, 7731, 94831, 101331], [1283, 7783, 94883, 101383], [5287, 11787, 98887, 105387]],
      [749927, 756427, 843527, 850027]⟩,
    ⟨11, 1, 7, 24,
      [[1140, 7640, 94740, 101240], [1244, 7744, 94844, 101344], [1296, 7796, 94896, 101396], [5274, 11774, 98874, 105374], [5300, 11800, 98900, 105400]],
      [749940, 756440, 843540, 850040]⟩,
    ⟨11, 1, 8, 26,
      [[1153, 7653, 94753, 101253], [1257, 7757, 94857, 101357], [1296, 7796, 94896, 101396], [5287, 11787, 98887, 105387], [5313, 11813, 98913, 105413]],
      [749953, 756453, 843553, 850053]⟩,
    ⟨11, 1, 9, 25,
      [[1166, 7666, 94766, 101266], [1270, 7770, 94870, 101370], [1283, 7783, 94883, 101383], [5326, 11826, 98926, 105426]],
      [562766, 569266, 656366, 662866]⟩]⟩,
  ⟨2, 1, 1, -1, 1, [(1, 1, 1), (-1, 1, 1)], 1, 1, 1, 2, -1, 1, 1, 2,
   [⟨0, 1, 0, 10,
      [[5, 1440, 7805, 95040], [26, 1330, 2631, 32666], [23, 6523, 93623, 100123], [4, 6504, 31340, 37840]],
      [374426, 375730, 377031, 407066]⟩,
    ⟨0, 1, 1, 11,
      [[18, 1453, 7818, 95053], [10, 6510, 93610, 100110], [49, 6549, 93649, 100149], [17, 6517, 31353, 37853]],
      [374410, 380910, 468010, 474510]⟩,
    ⟨0, 1, 2, 19,
      [[31, 1466, 7831, 95066], [62, 6562, 93662, 100162], [140, 6640, 93740, 100240], [30, 6530, 31366, 37866]],
      [187262, 193762, 280862, 287362]⟩,
    ⟨0, 1, 3, 12,
      [[44, 1479, 7844, 95079], [23, 6523, 93623, 100123], [75, 6575, 93675, 100175], [43, 6543, 31379, 37879]],
      [374423, 380923, 468023, 474523]⟩,
    ⟨0, 1, 4, 18,
      [[57, 1492, 7857, 95092], [36, 6536, 93636, 100136], [88, 6588, 93688, 100188], [56, 6556, 31392, 37892]],
      [374488, 380988, 468088, 474588]⟩,
    ⟨0, 1, 5, 13,
      [[70, 1505, 7870, 95105], [96, 1531, 7896, 95131], [49, 6549, 93649, 100149], [101, 6601, 93701, 100201], [69, 6569, 31405, 37905]],
      [374449, 380949, 468049, 474549]⟩,
    ⟨0, 1, 6, 17,
      [[83, 1518, 7883, 95118], [109, 1544, 7909, 95144], [62, 6562, 93662, 100162], [114, 6614, 93714, 100214], [82, 6582, 31418, 37918]],
      [561709, 563144, 569509, 656744]⟩,
    ⟨0, 1, 7, 14,
      [[96, 1531, 7896, 95131], [75, 6575, 93675, 100175], [127, 6627, 93727, 100227], [69, 6569, 31405, 37905], [95, 6595, 31431, 37931]],
      [561675, 568175, 655275, 661775]⟩,
    ⟨0, 1, 8, 16,
      [[109, 1544, 7909, 95144], [88, 6588, 93688, 100188], [127, 6627, 93727, 100227], [82, 6582, 31418, 37918], [108, 6608, 31444, 37944]],
      [374527, 381027, 468127, 474627]⟩,
    ⟨0, 1, 9, 15,
      [[122, 1557, 7922, 95157], [101, 6601, 93701, 100201], [114, 6614, 93714, 100214], [121, 6621, 31457, 37957]],
      [374501, 381001, 468101, 474601]⟩,
    ⟨0, 2, 0, 20,
      [[62410, 68910, 156010, 162510], [36, 6536, 93636, 100136], [153, 6653, 93753, 100253], [5210, 11710, 98810, 105310]],
      [374436, 380936, 468036, 474536]⟩,
    ⟨0, 2, 1, 21,
      [[62423, 68923, 156023, 162523], [140, 6640, 93740, 100240], [179, 6679, 93779, 100279], [5223, 11723, 98823, 105323]],
      [374540, 381040, 468140, 474640]⟩,
    ⟨0, 2, 2, 29,
      [[62436, 68936, 156036, 162536], [192, 6692, 93792, 100292], [67610, 74110, 161210, 167710], [5236, 11736, 98836, 105336]],
      [187392, 193892, 280992, 287492]⟩,
    ⟨0, 2, 3, 22,
      [[62449, 68949, 156049, 162549], [153, 6653, 93753, 100253], [205, 6705, 93805, 100305], [5249, 11749, 98849, 105349]],
      [374553, 381053, 468153, 474653]⟩,
    ⟨0, 2, 4, 28,
      [[62462, 68962, 156062, 162562], [166, 6666, 93766, 100266], [218, 6718, 93818, 100318], [5262, 11762, 98862, 105362]],
      [374618, 381118, 468218, 474718]⟩,
    ⟨0, 2, 5, 23,
      [[62475, 68975, 156075, 162575], [62501, 69001, 156101, 162601], [179, 6679, 93779, 100279], [231, 6731, 93831, 100331], [5275, 11775, 98875, 105375]],
      [374579, 381079, 468179, 474679]⟩,
    ⟨0, 2, 6, 27,
      [[62488, 68988, 156088, 162588], [62514, 69014, 156114, 162614], [192, 6692, 93792, 100292], [244, 6744, 93844, 100344], [5288, 11788, 98888, 105388]],
      [624114, 630614, 717714, 724214]⟩,
    ⟨0, 2, 7, 24,
      [[62501, 69001, 156101, 162601], [205, 6705, 93805, 100305], [257, 6757, 93857, 100357], [5275, 11775, 98875, 105375], [5301, 11801, 98901, 105401]],
      [561805, 568305, 655405, 661905]⟩,
    ⟨0, 2, 8, 26,
      [[62514, 69014, 156114, 162614], [218, 6718, 93818, 100318], [257, 6757, 93857, 100357], [5288, 11788, 98888, 105388], [5314, 11814, 98914, 105414]],
      [374657, 381157, 468257, 474757]⟩,
    ⟨0, 2, 9, 25,
      [[62527, 69027, 156127, 162627], [231, 6731, 93831, 100331], [244, 6744, 93844, 100344], [5327, 11827, 98927, 105427]],
      [374631, 381131, 468231, 474731]⟩]⟩,
  ⟨2, -1, 1, -10, 0, [(0, 10, 1), (-1, -1, 1)], 0, 10, 1, 10, -1, -1, 1, 10,
   [⟨-11, 1, 0, 20,
      [[63581, 70081, 157181, 163681], [5232, 64907, 13032, 158507], [24, 6524, 93624, 100124], [141, 6641, 93741, 100241]],
      [379632, 439307, 387432, 532907]⟩,
    ⟨-11, 1, 1, 21,
      [[63594, 70094, 157194, 163694], [11, 6511, 93611, 100111], [50, 6550, 93650, 100150], [154, 6654, 93754, 100254]],
      [374411, 380911, 468011, 474511]⟩,
    ⟨-11, 1, 2, 28,
      [[63607, 70107, 157207, 163707], [63, 6563, 93663, 100163], [5341, 11841, 98941, 105441], [167, 6667, 93767, 100267]],
      [187263, 193763, 280863, 287363]⟩,
    ⟨-11, 1, 3, 22,
      [[63620, 70120, 157220, 163720], [24, 6524, 93624, 100124], [76, 6576, 93676, 100176], [180, 6680, 93780, 100280]],
      [374424, 380924, 468024, 474524]⟩,
    ⟨-11, 1, 4, 27,
      [[63633, 70133, 157233, 163733], [37, 6537, 93637, 100137], [89, 6589, 93689, 100189], [193, 6693, 93793, 100293]],
      [374489, 380989, 468089, 474589]⟩,
    ⟨-11, 1, 5, 23,
      [[63646, 70146, 157246, 163746], [63672, 70172, 157272, 163772], [50, 6550, 93650, 100150], [102, 6602, 93702, 100202], [206, 6706, 93806, 100306]],
      [374450, 380950, 468050, 474550]⟩,
    ⟨-11, 1, 6, 26,
      [[63659, 70159, 157259, 163759], [63685, 70185, 157285, 163785], [63, 6563, 93663, 100163], [115, 6615, 93715, 100215], [219, 6719, 93819, 100319]],
      [187315, 193815, 280915, 287415]⟩,
    ⟨-11, 1, 7, 23,
      [[63672, 70172, 157272, 163772], [76, 6576, 93676, 100176], [128, 6628, 93728, 100228], [206, 6706, 93806, 100306], [232, 6732, 93832, 100332]],
      [187406, 193906, 281006, 287506]⟩,
    ⟨-11, 1, 8, 25,
      [[63685, 70185, 157285, 163785], [89, 6589, 93689, 100189], [128, 6628, 93728, 100228], [219, 6719, 93819, 100319], [245, 6745, 93845, 100345]],
      [374528, 381028, 468128, 474628]⟩,
    ⟨-11, 1, 9, 24,
      [[63698, 70198, 157298, 163798], [102, 6602, 93702, 100202], [115, 6615, 93715, 100215], [258, 6758, 93858, 100358]],
      [374502, 381002, 468102, 474602]⟩,
    ⟨-10, 1, 0, 19,
      [[11, 6511, 93611, 100111], [1202, 1337, 9002, 94937], [154, 6654, 93754, 100254], [271, 6771, 93871, 100371]],
      [375602, 375737, 383402, 469337]⟩,
    ⟨-10, 1, 1, 20,
      [[24, 6524, 93624, 100124], [141, 6641, 93741, 100241], [180, 6680, 93780, 100280], [284, 6784, 93884, 100384]],
      [374541, 381041, 468141, 474641]⟩,
    ⟨-10, 1, 2, 27,
      [[37, 6537, 93637, 100137], [193, 6693, 93793, 100293], [5471, 11971, 99071, 105571], [297, 6797, 93897, 100397]],
      [187393, 193893, 280993, 287493]⟩,
    ⟨-10, 1, 3, 21,
      [[50, 6550, 93650, 100150], [154, 6654, 93754, 100254], [206, 6706, 93806, 100306], [310, 6810, 93910, 100410]],
      [374554, 381054, 468154, 474654]⟩,
    ⟨-10, 1, 4, 26,
      [[63, 6563, 93663, 100163], [167, 6667, 93767, 100267], [219, 6719, 93819, 100319], [323, 6823, 93923, 100423]],
      [374619, 381119, 468219, 474719]⟩,
    ⟨-10, 1, 5, 22,
      [[76, 6576, 93676, 100176], [102, 6602, 93702, 100202], [180, 6680, 93780, 100280], [232, 6732, 93832, 100332], [336, 6836, 93936, 100436]],
      [374580, 381080, 468180, 474680]⟩,
    ⟨-10, 1, 6, 25,
      [[89, 6589, 93689, 100189], [115, 6615, 93715, 100215], [193, 6693, 93793, 100293], [245, 6745, 93845, 100345], [349, 6849, 93949, 100449]],
      [187445, 193945, 281045, 287545]⟩,
    ⟨-10, 1, 7, 22,
      [[102, 6602, 93702, 100202], [206, 6706, 93806, 100306], [258, 6758, 93858, 100358], [336, 6836, 93936, 100436], [362, 6862, 93962, 100462]],
      [187536, 194036, 281136, 287636]⟩,
    ⟨-10, 1, 8, 24,
      [[115, 6615, 93715, 100215], [219, 6719, 93819, 100319], [258, 6758, 93858, 100358], [349, 6849, 93949, 100449], [375, 6875, 93975, 100475]],
      [374658, 381158, 468258, 474758]⟩,
    ⟨-10, 1, 9, 23,
      [[128, 6628, 93728, 100228], [232, 6732, 93832, 100332], [245, 6745, 93845, 100345], [388, 6888, 93988, 100488]],
      [374632, 381132, 468232, 474732]⟩,
    ⟨-9, 1, 0, 18,
      [[141, 6641, 93741, 100241], [1072, 1467, 8872, 95067], [284, 6784, 93884, 100384], [401, 6901, 94001, 100501]],
      [375472, 375867, 383272, 469467]⟩,
    ⟨-9, 1, 1, 19,
      [[154, 6654, 93754, 100254], [271, 6771, 93871, 100371], [310, 6810, 93910, 100410], [414, 6914, 94014, 100514]],
      [374671, 381171, 468271, 474771]⟩,
    ⟨-9, 1, 2, 26,
      [[167, 6667, 93767, 100267], [323, 6823, 93923, 100423], [5601, 12101, 99201, 105701], [427, 6927, 94027, 100527]],
      [187523, 194023, 281123, 287623]⟩,
    ⟨-9, 1, 3, 20,
      [[180, 6680, 93780, 100280], [284, 6784, 93884, 100384], [336, 6836, 93936, 100436], [440, 6940, 94040, 100540]],
      [374684, 381184, 468284, 474784]⟩,
    ⟨-9, 1, 4, 25,
      [[193, 6693, 93793, 100293], [297, 6797, 93897, 100397], [349, 6849, 93949, 100449], [453, 6953, 94053, 100553]],
      [374749, 381249, 468349, 474849]⟩,
    ⟨-9, 1, 5, 21,
      [[206, 6706, 93806, 100306], [232, 6732, 93832, 100332], [310, 6810, 93910, 100410], [362, 6862, 93962, 100462], [466, 6966, 94066, 100566]],
      [374710, 381210, 468310, 474810]⟩,
    ⟨-9, 1, 6, 24,
      [[219, 6719, 93819, 100319], [245, 6745, 93845, 100345], [323, 6823, 93923, 100423], [375, 6875, 93975, 100475], [479, 6979, 94079, 100579]],
      [187575, 194075, 281175, 287675]⟩,
    ⟨-9, 1, 7, 21,
      [[232, 6732, 93832, 100332], [336, 6836, 93936, 100436], [388, 6888, 93988, 100488], [466, 6966, 94066, 100566], [492, 6992, 94092, 100592]],
      [187666, 194166, 281266, 287766]⟩,
    ⟨-9, 1, 8, 23,
      [[245, 6745, 93845, 100345], [349, 6849, 93949, 100449], [388, 6888, 93988, 100488], [479, 6979, 94079, 100579], [505, 7005, 94105, 100605]],
      [374788, 381288, 468388, 474888]⟩,
    ⟨-9, 1, 9, 22,
      [[258, 6758, 93858, 100358], [362, 6862, 93962, 100462], [375, 6875, 93975, 100475], [518, 7018, 94118, 100618]],
      [374762, 381262, 468362, 474862]⟩,
    ⟨-8, 1, 0, 17,
      [[271, 6771, 93871, 100371], [942, 1597, 8742, 95197], [414, 6914, 94014, 100514], [531, 7031, 94131, 100631]],
      [375342, 375997, 383142, 469597]⟩,
    ⟨-8, 1, 1, 18,
      [[284, 6784, 93884, 100384], [401, 6901, 94001, 100501], [440, 6940, 94040, 100540], [544, 7044, 94144, 100644]],
      [374801, 381301, 468401, 474901]⟩,
    ⟨-8, 1, 2, 25,
      [[297, 6797, 93897, 100397], [453, 6953, 94053, 100553], [5731, 12231, 99331, 105831], [557, 7057, 94157, 100657]],
      [187653, 194153, 281253, 287753]⟩,
    ⟨-8, 1, 3, 19,
      [[310, 6810, 93910, 100410], [414, 6914, 94014, 100514], [466, 6966, 94066, 100566], [570, 7070, 94170, 100670]],
      [374814, 381314, 468414, 474914]⟩,
    ⟨-8, 1, 4, 24,
      [[323, 6823, 93923, 100423], [427, 6927, 94027, 100527], [479, 6979, 94079, 100579], [583, 7083, 94183, 100683]],
      [374879, 381379, 468479, 474979]⟩,
    ⟨-8, 1, 5, 20,
      [[336, 6836, 93936, 100436], [362, 6862, 93962, 100462], [440, 6940, 94040, 100540], [492, 6992, 94092, 100592], [596, 7096, 94196, 100696]],
      [374840, 381340, 468440, 474940]⟩,
    ⟨-8, 1, 6, 23,
      [[349, 6849, 93949, 100449], [375, 6875, 93975, 100475], [453, 6953, 94053, 100553], [505, 7005, 94105, 100605], [609, 7109, 94209, 100709]],
      [187705, 194205, 281305, 287805]⟩,
    ⟨-8, 1, 7, 20,
      [[362, 6862, 93962, 100462], [466, 6966, 94066, 100566], [518, 7018, 94118, 100618], [596, 7096, 94196, 100696], [622, 7122, 94222, 100722]],
      [187796, 194296, 281396, 287896]⟩,
    ⟨-8, 1, 8, 22,
      [[375, 6875, 93975, 100475], [479, 6979, 94079, 100579], [518, 7018, 94118, 100618], [609, 7109, 94209, 100709], [635, 7135, 94235, 100735]],
      [374918, 381418, 468518, 475018]⟩,
    ⟨-8, 1, 9, 21,
      [[388, 6888, 93988, 100488], [492, 6992, 94092, 100592], [505, 7005, 94105, 100605], [648, 7148, 94248, 100748]],
      [374892, 381392, 468492, 474992]⟩,
    ⟨-7, 1, 0, 16,
      [[401, 6901, 94001, 100501], [812, 1727, 8612, 95327], [544, 7044, 94144, 100644], [661, 7161, 94261, 100761]],
      [375212, 376127, 383012, 469727]⟩,
    ⟨-7, 1, 1, 17,
      [[414, 6914, 94014, 100514], [531, 7031, 94131, 100631], [570, 7070, 94170, 100670], [674, 7174, 94274, 100774]],
      [374931, 381431, 468531, 475031]⟩,
    ⟨-7, 1, 2, 24,
      [[427, 6927, 94027, 100527], [583, 7083, 94183, 100683], [5861, 12361, 99461, 105961], [687, 7187, 94287, 100787]],
      [187783, 194283, 281383, 287883]⟩,
    ⟨-7, 1, 3, 18,
      [[440, 6940, 94040, 100540], [544, 7044, 94144, 100644], [596, 7096, 94196, 100696], [700, 7200, 94300, 100800]],
      [374944, 381444, 468544, 475044]⟩,
    ⟨-7, 1, 4, 23,
      [[453, 6953, 94053, 100553], [557, 7057, 94157, 100657], [609, 7109, 94209, 100709], [713, 7213, 94313, 100813]],
      [375009, 381509, 468609, 475109]⟩,
    ⟨-7, 1, 5, 19,
      [[466, 6966, 94066, 100566], [492, 6992, 94092, 100592], [570, 7070, 94170, 100670], [622, 7122, 94222, 100722], [726, 7226, 94326, 100826]],
      [374970, 381470, 468570, 475070]⟩,
    ⟨-7, 1, 6, 22,
      [[479, 6979, 94079, 100579], [505, 7005, 94105, 100605], [583, 7083, 94183, 100683], [635, 7135, 94235, 100735], [739, 7239, 94339, 100839]],
      [187835, 194335, 281435, 287935]⟩,
    ⟨-7, 1, 7, 19,
      [[492, 6992, 94092, 100592], [596, 7096, 94196, 100696], [648, 7148, 94248, 100748], [726, 7226, 94326, 100826], [752, 7252, 94352, 100852]],
      [187926, 194426, 281526, 288026]⟩,
    ⟨-7, 1, 8, 21,
      [[505, 7005, 94105, 100605], [609, 7109, 94209, 100709], [648, 7148, 94248, 100748], [739, 7239, 94339, 100839], [765, 7265, 94365, 100865]],
      [375048, 381548, 468648, 475148]⟩,
    ⟨-7, 1, 9, 20,
      [[518, 7018, 94118, 100618], [622, 7122, 94222, 100722], [635, 7135, 94235, 100735], [778, 7278, 94378, 100878]],
      [375022, 381522, 468622, 475122]⟩,
    ⟨-6, 1, 0, 15,
      [[531, 7031, 94131, 100631], [682, 1857, 8482, 95457], [674, 7174, 94274, 100774], [791, 7291, 94391, 100891]],
      [375082, 376257, 382882, 469857]⟩,
    ⟨-6, 1, 1, 16,
      [[544, 7044, 94144, 100644], [661, 7161, 94261, 100761], [700, 7200, 94300, 100800], [804, 7304, 94404, 100904]],
      [375061, 381561, 468661, 475161]⟩,
    ⟨-6, 1, 2, 23,
      [[557, 7057, 94157, 100657], [713, 7213, 94313, 100813], [5991, 12491, 99591, 106091], [817, 7317, 94417, 100917]],
      [187913, 194413, 281513, 288013]⟩,
    ⟨-6, 1, 3, 17,
      [[570, 7070, 94170, 100670], [674, 7174, 94274, 100774], [726, 7226, 94326, 100826], [830, 7330, 94430, 100930]],
      [375074, 381574, 468674, 475174]⟩,
    ⟨-6, 1, 4, 22,
      [[583, 7083, 94183, 100683], [687, 7187, 94287, 100787], [739, 7239, 94339, 100839], [843, 7343, 94443, 100943]],
      [375139, 381639, 468739, 475239]⟩,
    ⟨-6, 1, 5, 18,
      [[596, 7096, 94196, 100696], [622, 7122, 94222, 100722], [700, 7200, 94300, 100800], [752, 7252, 94352, 100852], [856, 7356, 94456, 100956]],
      [375100, 381600, 468700, 475200]⟩,
    ⟨-6, 1, 6, 21,
      [[609, 7109, 94209, 100709], [635, 7135, 94235, 100735], [713, 7213, 94313, 100813], [765, 7265, 94365, 100865], [869, 7369, 94469, 100969]],
      [187965, 194465, 281565, 288065]⟩,
    ⟨-6, 1, 7, 18,
      [[622, 7122, 94222, 100722], [726, 7226, 94326, 100826], [778, 7278, 94378, 100878], [856, 7356, 94456, 100956], [882, 7382, 94482, 100982]],
      [188056, 194556, 281656, 288156]⟩,
    ⟨-6, 1, 8, 20,
      [[635, 7135, 94235, 100735], [739, 7239, 94339, 100839], [778, 7278, 94378, 100878], [869, 7369, 94469, 100969], [895, 7395, 94495, 100995]],
      [375178, 381678, 468778, 475278]⟩,
    ⟨-6, 1, 9, 19,
      [[648, 7148, 94248, 100748], [752, 7252, 94352, 100852], [765, 7265, 94365, 100865], [908, 7408, 94508, 101008]],
      [375152, 381652, 468752, 475252]⟩,
    ⟨-5, 1, 0, 14,
      [[661, 7161, 94261, 100761], [552, 1987, 8352, 95587], [804, 7304, 94404, 100904], [921, 7421, 94521, 101021]],
      [374952, 376387, 382752, 469987]⟩,
    ⟨-5, 1, 1, 15,
      [[674, 7174, 94274, 100774], [791, 7291, 94391, 100891], [830, 7330, 94430, 100930], [934, 7434, 94534, 101034]],
      [375191, 381691, 468791, 475291]⟩,
    ⟨-5, 1, 2, 22,
      [[687, 7187, 94287, 100787], [843, 7343, 94443, 100943], [6121, 12621, 99721, 106221], [947, 7447, 94547, 101047]],
      [188043, 194543, 281643, 288143]⟩,
    ⟨-5, 1, 3, 16,
      [[700, 7200, 94300, 100800], [804, 7304, 94404, 100904], [856, 7356, 94456, 100956], [960, 7460, 94560, 101060]],
      [375204, 381704, 468804, 475304]⟩,
    ⟨-5, 1, 4, 21,
      [[713, 7213, 94313, 100813], [817, 7317, 94417, 100917], [869, 7369, 94469, 100969], [973, 7473, 94573, 101073]],
      [375269, 381769, 468869, 475369]⟩,
    ⟨-5, 1, 5, 17,
      [[726, 7226, 94326, 100826], [752, 7252, 94352, 100852], [830, 7330, 94430, 100930], [882, 7382, 94482, 100982], [986, 7486, 94586, 101086]],
      [375230, 381730, 468830, 475330]⟩,
    ⟨-5, 1, 6, 20,
      [[739, 7239, 94339, 100839], [765, 7265, 94365, 100865], [843, 7343, 94443, 100943], [895, 7395, 94495, 100995], [999, 7499, 94599, 101099]],
      [188095, 194595, 281695, 288195]⟩,
    ⟨-5, 1, 7, 17,
      [[752, 7252, 94352, 100852], [856, 7356, 94456, 100956], [908, 7408, 94508, 101008], [986, 7486, 94586, 101086], [1012, 7512, 94612, 101112]],
      [188186, 194686, 281786, 288286]⟩,
    ⟨-5, 1, 8, 19,
      [[765, 7265, 94365, 100865], [869, 7369, 94469, 100969], [908, 7408, 94508, 101008], [999, 7499, 94599, 101099], [1025, 7525, 94625, 101125]],
      [375308, 381808, 468908, 475408]⟩,
    ⟨-5, 1, 9, 18,
      [[778, 7278, 94378, 100878], [882, 7382, 94482, 100982], [895, 7395, 94495, 100995], [1038, 7538, 94638, 101138]],
      [375282, 381782, 468882, 475382]⟩,
    ⟨-4, 1, 0, 13,
      [[791, 7291, 94391, 100891], [422, 2117, 8222, 95717], [934, 7434, 94534, 101034], [1051, 7551, 94651, 101151]],
      [374822, 376517, 382622, 470117]⟩,
    ⟨-4, 1, 1, 14,
      [[804, 7304, 94404, 100904], [921, 7421, 94521, 101021], [960, 7460, 94560, 101060], [1064, 7564, 94664, 101164]],
      [375321, 381821, 468921, 475421]⟩,
    ⟨-4, 1, 2, 21,
      [[817, 7317, 94417, 100917], [973, 7473, 94573, 101073], [6251, 12751, 99851, 106351], [1077, 7577, 94677, 101177]],
      [188173, 194673, 281773, 288273]⟩,
    ⟨-4, 1, 3, 15,
      [[830, 7330, 94430, 100930], [934, 7434, 94534, 101034], [986, 7486, 94586, 101086], [1090, 7590, 94690, 101190]],
      [375334, 381834, 468934, 475434]⟩,
    ⟨-4, 1, 4, 20,
      [[843, 7343, 94443, 100943], [947, 7447, 94547, 101047], [999, 7499, 94599, 101099], [1103, 7603, 94703, 101203]],
      [375399, 381899, 468999, 475499]⟩,
    ⟨-4, 1, 5, 16,
      [[856, 7356, 94456, 100956], [882, 7382, 94482, 100982], [960, 7460, 94560, 101060], [1012, 7512, 94612, 101112], [1116, 7616, 94716, 101216]],
      [375360, 381860, 468960, 475460]⟩,
    ⟨-4, 1, 6, 19,
      [[869, 7369, 94469, 100969], [895, 7395, 94495, 100995], [973, 7473, 94573, 101073], [1025, 7525, 94625, 101125], [1129, 7629, 94729, 101229]],
      [188225, 194725, 281825, 288325]⟩,
    ⟨-4, 1, 7, 16,
      [[882, 7382, 94482, 100982], [986, 7486, 94586, 101086], [1038, 7538, 94638, 101138], [1116, 7616, 94716, 101216], [1142, 7642, 94742, 101242]],
      [188316, 194816, 281916, 288416]⟩,
    ⟨-4, 1, 8, 18,
      [[895, 7395, 94495, 100995], [999, 7499, 94599, 101099], [1038, 7538, 94638, 101138], [1129, 7629, 94729, 101229], [1155, 7655, 94755, 101255]],
      [375438, 381938, 469038, 475538]⟩,
    ⟨-4, 1, 9, 17,
      [[908, 7408, 94508, 101008], [1012, 7512, 94612, 101112], [1025, 7525, 94625, 101125], [1168, 7668, 94768, 101268]],
      [375412, 381912, 469012, 475512]⟩,
    ⟨-3, 1, 0, 12,
      [[921, 7421, 94521, 101021], [292, 2247, 8092, 95847], [1064, 7564, 94664, 101164], [1181, 7681, 94781, 101281]],
      [374692, 376647, 382492, 470247]⟩,
    ⟨-3, 1, 1, 13,
      [[934, 7434, 94534, 101034], [1051, 7551, 94651, 101151], [1090, 7590, 94690, 101190], [1194, 7694, 94794, 101294]],
      [375451, 381951, 469051, 475551]⟩,
    ⟨-3, 1, 2, 20,
      [[947, 7447, 94547, 101047], [1103, 7603, 94703, 101203], [6381, 12881, 99981, 106481], [1207, 7707, 94807, 101307]],
      [188303, 194803, 281903, 288403]⟩,
    ⟨-3, 1, 3, 14,
      [[960, 7460, 94560, 101060], [1064, 7564, 94664, 101164], [1116, 7616, 94716, 101216], [1220, 7720, 94820, 101320]],
      [375464, 381964, 469064, 475564]⟩,
    ⟨-3, 1, 4, 19,
      [[973, 7473, 94573, 101073], [1077, 7577, 94677, 101177], [1129, 7629, 94729, 101229], [1233, 7733, 94833, 101333]],
      [375529, 382029, 469129, 475629]⟩,
    ⟨-3, 1, 5, 15,
      [[986, 7486, 94586, 101086], [1012, 7512, 94612, 101112], [1090, 7590, 94690, 101190], [1142, 7642, 94742, 101242], [1246, 7746, 94846, 101346]],
      [375490, 381990, 469090, 475590]⟩,
    ⟨-3, 1, 6, 18,
      [[999, 7499, 94599, 101099], [1025, 7525, 94625, 101125], [1103, 7603, 94703, 101203], [1155, 7655, 94755, 101255], [1259, 7759, 94859, 101359]],
      [188355, 194855, 281955, 288455]⟩,
    ⟨-3, 1, 7, 15,
      [[1012, 7512, 94612, 101112], [1116, 7616, 94716, 101216], [1168, 7668, 94768, 101268], [1246, 7746, 94846, 101346], [1272, 7772, 94872, 101372]],
      [188446, 194946, 282046, 288546]⟩,
    ⟨-3, 1, 8, 17,
      [[1025, 7525, 94625, 101125], [1129, 7629, 94729, 101229], [1168, 7668, 94768, 101268], [1259, 7759, 94859, 101359], [1285, 7785, 94885, 101385]],
      [375568, 382068, 469168, 475668]⟩,
    ⟨-3, 1, 9, 16,
      [[1038, 7538, 94638, 101138], [1142, 7642, 94742, 101242], [1155, 7655, 94755, 101255], [1298, 7798, 94898, 101398]],
      [375542, 382042, 469142, 475642]⟩,
    ⟨-2, 1, 0, 11,
      [[1051, 7551, 94651, 101151], [162, 2377, 7962, 95977], [1194, 7694, 94794, 101294], [5, 6505, 31211, 37711]],
      [374562, 376777, 382362, 470377]⟩,
    ⟨-2, 1, 1, 12,
      [[1064, 7564, 94664, 101164], [1181, 7681, 94781, 101281], [1220, 7720, 94820, 101320], [18, 6518, 31224, 37724]],
      [375581, 382081, 469181, 475681]⟩,
    ⟨-2, 1, 2, 19,
      [[1077, 7577, 94677, 101177], [1233, 7733, 94833, 101333], [5205, 11705, 36411, 42911], [31, 6531, 31237, 37737]],
      [188433, 194933, 282033, 288533]⟩,
    ⟨-2, 1, 3, 13,
      [[1090, 7590, 94690, 101190], [1194, 7694, 94794, 101294], [1246, 7746, 94846, 101346], [44, 6544, 31250, 37750]],
      [375594, 382094, 469194, 475694]⟩,
    ⟨-2, 1, 4, 18,
      [[1103, 7603, 94703, 101203], [1207, 7707, 94807, 101307], [1259, 7759, 94859, 101359], [57, 6557, 31263, 37763]],
      [375659, 382159, 469259, 475759]⟩,
    ⟨-2, 1, 5, 14,
      [[1116, 7616, 94716, 101216], [1142, 7642, 94742, 101242], [1220, 7720, 94820, 101320], [1272, 7772, 94872, 101372], [70, 6570, 31276, 37776]],
      [375620, 382120, 469220, 475720]⟩,
    ⟨-2, 1, 6, 17,
      [[1129, 7629, 94729, 101229], [1155, 7655, 94755, 101255], [1233, 7733, 94833, 101333], [1285, 7785, 94885, 101385], [83, 6583, 31289, 37789]],
      [188485, 194985, 282085, 288585]⟩,
    ⟨-2, 1, 7, 14,
      [[1142, 7642, 94742, 101242], [1246, 7746, 94846, 101346], [1298, 7798, 94898, 101398], [70, 6570, 31276, 37776], [96, 6596, 31302, 37802]],
      [187270, 193770, 218476, 224976]⟩,
    ⟨-2, 1, 8, 16,
      [[1155, 7655, 94755, 101255], [1259, 7759, 94859, 101359], [1298, 7798, 94898, 101398], [83, 6583, 31289, 37789], [109, 6609, 31315, 37815]],
      [375698, 382198, 469298, 475798]⟩,
    ⟨-2, 1, 9, 15,
      [[1168, 7668, 94768, 101268], [1272, 7772, 94872, 101372], [1285, 7785, 94885, 101385], [122, 6622, 31328, 37828]],
      [375672, 382172, 469272, 475772]⟩]⟩,
  ⟨2, -10, 0, -1, -1, [(-1, 1, 1), (0, -10, 1)], -1, 1, 1, 10, 0, -10, 1, 10,
   [⟨-11, -1, 0, 20,
      [[6382, 12882, 99982, 106482], [62568, 69068, 156168, 162668], [25, 6525, 93625, 100125], [142, 6642, 93742, 100242]],
      [187225, 193725, 280825, 287325]⟩,
    ⟨-11, -1, 1, 19,
      [[6395, 12895, 99995, 106495], [12, 6512, 93612, 100112], [51, 6551, 93651, 100151], [155, 6655, 93755, 100255]],
      [187251, 193751, 280851, 287351]⟩,
    ⟨-11, -1, 2, 12,
      [[6408, 12908, 100008, 106508], [64, 6564, 93664, 100164], [5206, 11706, 37582, 44082], [168, 6668, 93768, 100268]],
      [192406, 198906, 224782, 231282]⟩,
    ⟨-11, -1, 3, 18,
      [[6421, 12921, 100021, 106521], [25, 6525, 93625, 100125], [77, 6577, 93677, 100177], [181, 6681, 93781, 100281]],
      [374477, 380977, 468077, 474577]⟩,
    ⟨-11, -1, 4, 13,
      [[6434, 12934, 100034, 106534], [38, 6538, 93638, 100138], [90, 6590, 93690, 100190], [194, 6694, 93794, 100294]],
      [187238, 193738, 280838, 287338]⟩,
    ⟨-11, -1, 5, 17,
      [[6447, 12947, 100047, 106547], [6473, 12973, 100073, 106573], [51, 6551, 93651, 100151], [103, 6603, 93703, 100203], [207, 6707, 93807, 100307]],
      [187303, 193803, 280903, 287403]⟩,
    ⟨-11, -1, 6, 14,
      [[6460, 12960, 100060, 106560], [6486, 12986, 100086, 106586], [64, 6564, 93664, 100164], [116, 6616, 93716, 100216], [220, 6720, 93820, 100320]],
      [374464, 380964, 468064, 474564]⟩,
    ⟨-11, -1, 7, 16,
      [[6473, 12973, 100073, 106573], [77, 6577, 93677, 100177], [129, 6629, 93729, 100229], [207, 6707, 93807, 100307], [233, 6733, 93833, 100333]],
      [187329, 193829, 280929, 287429]⟩,
    ⟨-11, -1, 8, 14,
      [[6486, 12986, 100086, 106586], [90, 6590, 93690, 100190], [129, 6629, 93729, 100229], [220, 6720, 93820, 100320], [246, 6746, 93846, 100346]],
      [187420, 193920, 281020, 287520]⟩,
    ⟨-11, -1, 9, 15,
      [[6499, 12999, 100099, 106599], [103, 6603, 93703, 100203], [116, 6616, 93716, 100216], [259, 6759, 93859, 100359]],
      [374516, 381016, 468116, 474616]⟩,
    ⟨-10, -1, 0, 19,
      [[12, 6512, 93612, 100112], [62698, 69198, 156298, 162798], [155, 6655, 93755, 100255], [272, 6772, 93872, 100372]],
      [187355, 193855, 280955, 287455]⟩,
    ⟨-10, -1, 1, 18,
      [[25, 6525, 93625, 100125], [142, 6642, 93742, 100242], [181, 6681, 93781, 100281], [285, 6785, 93885, 100385]],
      [187381, 193881, 280981, 287481]⟩,
    ⟨-10, -1, 2, 11,
      [[38, 6538, 93638, 100138], [194, 6694, 93794, 100294], [1176, 7676, 31212, 37712], [298, 6798, 93898, 100398]],
      [188376, 194876, 218412, 224912]⟩,
    ⟨-10, -1, 3, 17,
      [[51, 6551, 93651, 100151], [155, 6655, 93755, 100255], [207, 6707, 93807, 100307], [311, 6811, 93911, 100411]],
      [374607, 381107, 468207, 474707]⟩,
    ⟨-10, -1, 4, 12,
      [[64, 6564, 93664, 100164], [168, 6668, 93768, 100268], [220, 6720, 93820, 100320], [324, 6824, 93924, 100424]],
      [187368, 193868, 280968, 287468]⟩,
    ⟨-10, -1, 5, 16,
      [[77, 6577, 93677, 100177], [103, 6603, 93703, 100203], [181, 6681, 93781, 100281], [233, 6733, 93833, 100333], [337, 6837, 93937, 100437]],
      [187433, 193933, 281033, 287533]⟩,
    ⟨-10, -1, 6, 13,
      [[90, 6590, 93690, 100190], [116, 6616, 93716, 100216], [194, 6694, 93794, 100294], [246, 6746, 93846, 100346], [350, 6850, 93950, 100450]],
      [374594, 381094, 468194, 474694]⟩,
    ⟨-10, -1, 7, 15,
      [[103, 6603, 93703, 100203], [207, 6707, 93807, 100307], [259, 6759, 93859, 100359], [337, 6837, 93937, 100437], [363, 6863, 93963, 100463]],
      [187459, 193959, 281059, 287559]⟩,
    ⟨-10, -1, 8, 13,
      [[116, 6616, 93716, 100216], [220, 6720, 93820, 100320], [259, 6759, 93859, 100359], [350, 6850, 93950, 100450], [376, 6876, 93976, 100476]],
      [187550, 194050, 281150, 287650]⟩,
    ⟨-10, -1, 9, 14,
      [[129, 6629, 93729, 100229], [233, 6733, 93833, 100333], [246, 6746, 93846, 100346], [389, 6889, 93989, 100489]],
      [374646, 381146, 468246, 474746]⟩,
    ⟨-9, -1, 0, 18,
      [[142, 6642, 93742, 100242], [62828, 69328, 156428, 162928], [285, 6785, 93885, 100385], [402, 6902, 94002, 100502]],
      [187485, 193985, 281085, 287585]⟩,
    ⟨-9, -1, 1, 17,
      [[155, 6655, 93755, 100255], [272, 6772, 93872, 100372], [311, 6811, 93911, 100411], [415, 6915, 94015, 100515]],
      [187511, 194011, 281111, 287611]⟩,
    ⟨-9, -1, 2, 10,
      [[168, 6668, 93768, 100268], [324, 6824, 93924, 100424], [1046, 7546, 31342, 37842], [428, 6928, 94028, 100528]],
      [188246, 194746, 218542, 225042]⟩,
    ⟨-9, -1, 3, 16,
      [[181, 6681, 93781, 100281], [285, 6785, 93885, 100385], [337, 6837, 93937, 100437], [441, 6941, 94041, 100541]],
      [374737, 381237, 468337, 474837]⟩,
    ⟨-9, -1, 4, 11,
      [[194, 6694, 93794, 100294], [298, 6798, 93898, 100398], [350, 6850, 93950, 100450], [454, 6954, 94054, 100554]],
      [187498, 193998, 281098, 287598]⟩,
    ⟨-9, -1, 5, 15,
      [[207, 6707, 93807, 100307], [233, 6733, 93833, 100333], [311, 6811, 93911, 100411], [363, 6863, 93963, 100463], [467, 6967, 94067, 100567]],
      [187563, 194063, 281163, 287663]⟩,
    ⟨-9, -1, 6, 12,
      [[220, 6720, 93820, 100320], [246, 6746, 93846, 100346], [324, 6824, 93924, 100424], [376, 6876, 93976, 100476], [480, 6980, 94080, 100580]],
      [374724, 381224, 468324, 474824]⟩,
    ⟨-9, -1, 7, 14,
      [[233, 6733, 93833, 100333], [337, 6837, 93937, 100437], [389, 6889, 93989, 100489], [467, 6967, 94067, 100567], [493, 6993, 94093, 100593]],
      [187589, 194089, 281189, 287689]⟩,
    ⟨-9, -1, 8, 12,
      [[246, 6746, 93846, 100346], [350, 6850, 93950, 100450], [389, 6889, 93989, 100489], [480, 6980, 94080, 100580], [506, 7006, 94106, 100606]],
      [187680, 194180, 281280, 287780]⟩,
    ⟨-9, -1, 9, 13,
      [[259, 6759, 93859, 100359], [363, 6863, 93963, 100463], [376, 6876, 93976, 100476], [519, 7019, 94119, 100619]],
      [374776, 381276, 468376, 474876]⟩,
    ⟨-8, -1, 0, 17,
      [[272, 6772, 93872, 100372], [62958, 69458, 156558, 163058], [415, 6915, 94015, 100515], [532, 7032, 94132, 100632]],
      [187615, 194115, 281215, 287715]⟩,
    ⟨-8, -1, 1, 16,
      [[285, 6785, 93885, 100385], [402, 6902, 94002, 100502], [441, 6941, 94041, 100541], [545, 7045, 94145, 100645]],
      [187641, 194141, 281241, 287741]⟩,
    ⟨-8, -1, 2, 9,
      [[298, 6798, 93898, 100398], [454, 6954, 94054, 100554], [916, 7416, 31472, 37972], [558, 7058, 94158, 100658]],
      [188116, 194616, 218672, 225172]⟩,
    ⟨-8, -1, 3, 15,
      [[311, 6811, 93911, 100411], [415, 6915, 94015, 100515], [467, 6967, 94067, 100567], [571, 7071, 94171, 100671]],
      [374867, 381367, 468467, 474967]⟩,
    ⟨-8, -1, 4, 10,
      [[324, 6824, 93924, 100424], [428, 6928, 94028, 100528], [480, 6980, 94080, 100580], [584, 7084, 94184, 100684]],
      [187628, 194128, 281228, 287728]⟩,
    ⟨-8, -1, 5, 14,
      [[337, 6837, 93937, 100437], [363, 6863, 93963, 100463], [441, 6941, 94041, 100541], [493, 6993, 94093, 100593], [597, 7097, 94197, 100697]],
      [187693, 194193, 281293, 287793]⟩,
    ⟨-8, -1, 6, 11,
      [[350, 6850, 93950, 100450], [376, 6876, 93976, 100476], [454, 6954, 94054, 100554], [506, 7006, 94106, 100606], [610, 7110, 94210, 100710]],
      [374854, 381354, 468454, 474954]⟩,
    ⟨-8, -1, 7, 13,
      [[363, 6863, 93963, 100463], [467, 6967, 94067, 100567], [519, 7019, 94119, 100619], [597, 7097, 94197, 100697], [623, 7123, 94223, 100723]],
      [187719, 194219, 281319, 287819]⟩,
    ⟨-8, -1, 8, 11,
      [[376, 6876, 93976, 100476], [480, 6980, 94080, 100580], [519, 7019, 94119, 100619], [610, 7110, 94210, 100710], [636, 7136, 94236, 100736]],
      [187810, 194310, 281410, 287910]⟩,
    ⟨-8, -1, 9, 12,
      [[389, 6889, 93989, 100489], [493, 6993, 94093, 100593], [506, 7006, 94106, 100606], [649, 7149, 94249, 100749]],
      [374906, 381406, 468506, 475006]⟩,
    ⟨-7, -1, 0, 16,
      [[402, 6902, 94002, 100502], [63088, 69588, 156688, 163188], [545, 7045, 94145, 100645], [662, 7162, 94262, 100762]],
      [187745, 194245, 281345, 287845]⟩,
    ⟨-7, -1, 1, 15,
      [[415, 6915, 94015, 100515], [532, 7032, 94132, 100632], [571, 7071, 94171, 100671], [675, 7175, 94275, 100775]],
      [187771, 194271, 281371, 287871]⟩,
    ⟨-7, -1, 2, 8,
      [[428, 6928, 94028, 100528], [584, 7084, 94184, 100684], [786, 7286, 31602, 38102], [688, 7188, 94288, 100788]],
      [187986, 194486, 218802, 225302]⟩,
    ⟨-7, -1, 3, 14,
      [[441, 6941, 94041, 100541], [545, 7045, 94145, 100645], [597, 7097, 94197, 100697], [701, 7201, 94301, 100801]],
      [374997, 381497, 468597, 475097]⟩,
    ⟨-7, -1, 4, 9,
      [[454, 6954, 94054, 100554], [558, 7058, 94158, 100658], [610, 7110, 94210, 100710], [714, 7214, 94314, 100814]],
      [187758, 194258, 281358, 287858]⟩,
    ⟨-7, -1, 5, 13,
      [[467, 6967, 94067, 100567], [493, 6993, 94093, 100593], [571, 7071, 94171, 100671], [623, 7123, 94223, 100723], [727, 7227, 94327, 100827]],
      [187823, 194323, 281423, 287923]⟩,
    ⟨-7, -1, 6, 10,
      [[480, 6980, 94080, 100580], [506, 7006, 94106, 100606], [584, 7084, 94184, 100684], [636, 7136, 94236, 100736], [740, 7240, 94340, 100840]],
      [374984, 381484, 468584, 475084]⟩,
    ⟨-7, -1, 7, 12,
      [[493, 6993, 94093, 100593], [597, 7097, 94197, 100697], [649, 7149, 94249, 100749], [727, 7227, 94327, 100827], [753, 7253, 94353, 100853]],
      [187849, 194349, 281449, 287949]⟩,
    ⟨-7, -1, 8, 10,
      [[506, 7006, 94106, 100606], [610, 7110, 94210, 100710], [649, 7149, 94249, 100749], [740, 7240, 94340, 100840], [766, 7266, 94366, 100866]],
      [187940, 194440, 281540, 288040]⟩,
    ⟨-7, -1, 9, 11,
      [[519, 7019, 94119, 100619], [623, 7123, 94223, 100723], [636, 7136, 94236, 100736], [779, 7279, 94379, 100879]],
      [375036, 381536, 468636, 475136]⟩,
    ⟨-6, -1, 0, 15,
      [[532, 7032, 94132, 100632], [63218, 69718, 156818, 163318], [675, 7175, 94275, 100775], [792, 7292, 94392, 100892]],
      [187875, 194375, 281475, 287975]⟩,
    ⟨-6, -1, 1, 14,
      [[545, 7045, 94145, 100645], [662, 7162, 94262, 100762], [701, 7201, 94301, 100801], [805, 7305, 94405, 100905]],
      [187901, 194401, 281501, 288001]⟩,
    ⟨-6, -1, 2, 7,
      [[558, 7058, 94158, 100658], [714, 7214, 94314, 100814], [656, 7156, 31732, 38232], [818, 7318, 94418, 100918]],
      [187856, 194356, 218932, 225432]⟩,
    ⟨-6, -1, 3, 13,
      [[571, 7071, 94171, 100671], [675, 7175, 94275, 100775], [727, 7227, 94327, 100827], [831, 7331, 94431, 100931]],
      [375127, 381627, 468727, 475227]⟩,
    ⟨-6, -1, 4, 8,
      [[584, 7084, 94184, 100684], [688, 7188, 94288, 100788], [740, 7240, 94340, 100840], [844, 7344, 94444, 100944]],
      [187888, 194388, 281488, 287988]⟩,
    ⟨-6, -1, 5, 12,
      [[597, 7097, 94197, 100697], [623, 7123, 94223, 100723], [701, 7201, 94301, 100801], [753, 7253, 94353, 100853], [857, 7357, 94457, 100957]],
      [187953, 194453, 281553, 288053]⟩,
    ⟨-6, -1, 6, 9,
      [[610, 7110, 94210, 100710], [636, 7136, 94236, 100736], [714, 7214, 94314, 100814], [766, 7266, 94366, 100866], [870, 7370, 94470, 100970]],
      [375114, 381614, 468714, 475214]⟩,
    ⟨-6, -1, 7, 11,
      [[623, 7123, 94223, 100723], [727, 7227, 94327, 100827], [779, 7279, 94379, 100879], [857, 7357, 94457, 100957], [883, 7383, 94483, 100983]],
      [187979, 194479, 281579, 288079]⟩,
    ⟨-6, -1, 8, 9,
      [[636, 7136, 94236, 100736], [740, 7240, 94340, 100840], [779, 7279, 94379, 100879], [870, 7370, 94470, 100970], [896, 7396, 94496, 100996]],
      [188070, 194570, 281670, 288170]⟩,
    ⟨-6, -1, 9, 10,
      [[649, 7149, 94249, 100749], [753, 7253, 94353, 100853], [766, 7266, 94366, 100866], [909, 7409, 94509, 101009]],
      [375166, 381666, 468766, 475266]⟩,
    ⟨-5, -1, 0, 14,
      [[662, 7162, 94262, 100762], [63348, 69848, 156948, 163448], [805, 7305, 94405, 100905], [922, 7422, 94522, 101022]],
      [188005, 194505, 281605, 288105]⟩,
    ⟨-5, -1, 1, 13,
      [[675, 7175, 94275, 100775], [792, 7292, 94392, 100892], [831, 7331, 94431, 100931], [935, 7435, 94535, 101035]],
      [188031, 194531, 281631, 288131]⟩,
    ⟨-5, -1, 2, 6,
      [[688, 7188, 94288, 100788], [844, 7344, 94444, 100944], [526, 7026, 31862, 38362], [948, 7448, 94548, 101048]],
      [187726, 194226, 219062, 225562]⟩,
    ⟨-5, -1, 3, 12,
      [[701, 7201, 94301, 100801], [805, 7305, 94405, 100905], [857, 7357, 94457, 100957], [961, 7461, 94561, 101061]],
      [375257, 381757, 468857, 475357]⟩,
    ⟨-5, -1, 4, 7,
      [[714, 7214, 94314, 100814], [818, 7318, 94418, 100918], [870, 7370, 94470, 100970], [974, 7474, 94574, 101074]],
      [188018, 194518, 281618, 288118]⟩,
    ⟨-5, -1, 5, 11,
      [[727, 7227, 94327, 100827], [753, 7253, 94353, 100853], [831, 7331, 94431, 100931], [883, 7383, 94483, 100983], [987, 7487, 94587, 101087]],
      [188083, 194583, 281683, 288183]⟩,
    ⟨-5, -1, 6, 8,
      [[740, 7240, 94340, 100840], [766, 7266, 94366, 100866], [844, 7344, 94444, 100944], [896, 7396, 94496, 100996], [1000, 7500, 94600, 101100]],
      [375244, 381744, 468844, 475344]⟩,
    ⟨-5, -1, 7, 10,
      [[753, 7253, 94353, 100853], [857, 7357, 94457, 100957], [909, 7409, 94509, 101009], [987, 7487, 94587, 101087], [1013, 7513, 94613, 101113]],
      [188109, 194609, 281709, 288209]⟩,
    ⟨-5, -1, 8, 8,
      [[766, 7266, 94366, 100866], [870, 7370, 94470, 100970], [909, 7409, 94509, 101009], [1000, 7500, 94600, 101100], [1026, 7526, 94626, 101126]],
      [188200, 194700, 281800, 288300]⟩,
    ⟨-5, -1, 9, 9,
      [[779, 7279, 94379, 100879], [883, 7383, 94483, 100983], [896, 7396, 94496, 100996], [1039, 7539, 94639, 101139]],
      [375296, 381796, 468896, 475396]⟩,
    ⟨-4, -1, 0, 13,
      [[792, 7292, 94392, 100892], [63478, 69978, 157078, 163578], [935, 7435, 94535, 101035], [1052, 7552, 94652, 101152]],
      [188135, 194635, 281735, 288235]⟩,
    ⟨-4, -1, 1, 12,
      [[805, 7305, 94405, 100905], [922, 7422, 94522, 101022], [961, 7461, 94561, 101061], [1065, 7565, 94665, 101165]],
      [188161, 194661, 281761, 288261]⟩,
    ⟨-4, -1, 2, 5,
      [[818, 7318, 94418, 100918], [974, 7474, 94574, 101074], [396, 6896, 31992, 38492], [1078, 7578, 94678, 101178]],
      [187596, 194096, 219192, 225692]⟩,
    ⟨-4, -1, 3, 11,
      [[831, 7331, 94431, 100931], [935, 7435, 94535, 101035], [987, 7487, 94587, 101087], [1091, 7591, 94691, 101191]],
      [375387, 381887, 468987, 475487]⟩,
    ⟨-4, -1, 4, 6,
      [[844, 7344, 94444, 100944], [948, 7448, 94548, 101048], [1000, 7500, 94600, 101100], [1104, 7604, 94704, 101204]],
      [188148, 194648, 281748, 288248]⟩,
    ⟨-4, -1, 5, 10,
      [[857, 7357, 94457, 100957], [883, 7383, 94483, 100983], [961, 7461, 94561, 101061], [1013, 7513, 94613, 101113], [1117, 7617, 94717, 101217]],
      [188213, 194713, 281813, 288313]⟩,
    ⟨-4, -1, 6, 7,
      [[870, 7370, 94470, 100970], [896, 7396, 94496, 100996], [974, 7474, 94574, 101074], [1026, 7526, 94626, 101126], [1130, 7630, 94730, 101230]],
      [375374, 381874, 468974, 475474]⟩,
    ⟨-4, -1, 7, 9,
      [[883, 7383, 94483, 100983], [987, 7487, 94587, 101087], [1039, 7539, 94639, 101139], [1117, 7617, 94717, 101217], [1143, 7643, 94743, 101243]],
      [188239, 194739, 281839, 288339]⟩,
    ⟨-4, -1, 8, 7,
      [[896, 7396, 94496, 100996], [1000, 7500, 94600, 101100], [1039, 7539, 94639, 101139], [1130, 7630, 94730, 101230], [1156, 7656, 94756, 101256]],
      [188330, 194830, 281930, 288430]⟩,
    ⟨-4, -1, 9, 8,
      [[909, 7409, 94509, 101009], [1013, 7513, 94613, 101113], [1026, 7526, 94626, 101126], [1169, 7669, 94769, 101269]],
      [375426, 381926, 469026, 475526]⟩,
    ⟨-3, -1, 0, 12,
      [[922, 7422, 94522, 101022], [63608, 70108, 157208, 163708], [1065, 7565, 94665, 101165], [1182, 7682, 94782, 101282]],
      [188265, 194765, 281865, 288365]⟩,
    ⟨-3, -1, 1, 11,
      [[935, 7435, 94535, 101035], [1052, 7552, 94652, 101152], [1091, 7591, 94691, 101191], [1195, 7695, 94795, 101295]],
      [188291, 194791, 281891, 288391]⟩,
    ⟨-3, -1, 2, 4,
      [[948, 7448, 94548, 101048], [1104, 7604, 94704, 101204], [266, 6766, 32122, 38622], [1208, 7708, 94808, 101308]],
      [187466, 193966, 219322, 225822]⟩,
    ⟨-3, -1, 3, 10,
      [[961, 7461, 94561, 101061], [1065, 7565, 94665, 101165], [1117, 7617, 94717, 101217], [1221, 7721, 94821, 101321]],
      [375517, 382017, 469117, 475617]⟩,
    ⟨-3, -1, 4, 5,
      [[974, 7474, 94574, 101074], [1078, 7578, 94678, 101178], [1130, 7630, 94730, 101230], [1234, 7734, 94834, 101334]],
      [188278, 194778, 281878, 288378]⟩,
    ⟨-3, -1, 5, 9,
      [[987, 7487, 94587, 101087], [1013, 7513, 94613, 101113], [1091, 7591, 94691, 101191], [1143, 7643, 94743, 101243], [1247, 7747, 94847, 101347]],
      [188343, 194843, 281943, 288443]⟩,
    ⟨-3, -1, 6, 6,
      [[1000, 7500, 94600, 101100], [1026, 7526, 94626, 101126], [1104, 7604, 94704, 101204], [1156, 7656, 94756, 101256], [1260, 7760, 94860, 101360]],
      [375504, 382004, 469104, 475604]⟩,
    ⟨-3, -1, 7, 8,
      [[1013, 7513, 94613, 101113], [1117, 7617, 94717, 101217], [1169, 7669, 94769, 101269], [1247, 7747, 94847, 101347], [1273, 7773, 94873, 101373]],
      [188369, 194869, 281969, 288469]⟩,
    ⟨-3, -1, 8, 6,
      [[1026, 7526, 94626, 101126], [1130, 7630, 94730, 101230], [1169, 7669, 94769, 101269], [1260, 7760, 94860, 101360], [1286, 7786, 94886, 101386]],
      [188460, 194960, 282060, 288560]⟩,
    ⟨-3, -1, 9, 7,
      [[1039, 7539, 94639, 101139], [1143, 7643, 94743, 101243], [1156, 7656, 94756, 101256], [1299, 7799, 94899, 101399]],
      [375556, 382056, 469156, 475656]⟩,
    ⟨-2, -1, 0, 11,
      [[1052, 7552, 94652, 101152], [5227, 63738, 13027, 157338], [1195, 7695, 94795, 101295], [1, 1312, 7801, 94912]],
      [188395, 194895, 281995, 288495]⟩,
    ⟨-2, -1, 1, 10,
      [[1065, 7565, 94665, 101165], [1182, 7682, 94782, 101282], [1221, 7721, 94821, 101321], [14, 1325, 7814, 94925]],
      [188421, 194921, 282021, 288521]⟩,
    ⟨-2, -1, 2, 3,
      [[1078, 7578, 94678, 101178], [1234, 7734, 94834, 101334], [136, 6636, 32252, 38752], [27, 1338, 7827, 94938]],
      [187336, 193836, 219452, 225952]⟩,
    ⟨-2, -1, 3, 9,
      [[1091, 7591, 94691, 101191], [1195, 7695, 94795, 101295], [1247, 7747, 94847, 101347], [40, 1351, 7840, 94951]],
      [375647, 382147, 469247, 475747]⟩,
    ⟨-2, -1, 4, 4,
      [[1104, 7604, 94704, 101204], [1208, 7708, 94808, 101308], [1260, 7760, 94860, 101360], [53, 1364, 7853, 94964]],
      [188408, 194908, 282008, 288508]⟩,
    ⟨-2, -1, 5, 8,
      [[1117, 7617, 94717, 101217], [1143, 7643, 94743, 101243], [1221, 7721, 94821, 101321], [1273, 7773, 94873, 101373], [66, 1377, 7866, 94977]],
      [188473, 194973, 282073, 288573]⟩,
    ⟨-2, -1, 6, 5,
      [[1130, 7630, 94730, 101230], [1156, 7656, 94756, 101256], [1234, 7734, 94834, 101334], [1286, 7786, 94886, 101386], [79, 1390, 7879, 94990]],
      [375634, 382134, 469234, 475734]⟩,
    ⟨-2, -1, 7, 7,
      [[1143, 7643, 94743, 101243], [1247, 7747, 94847, 101347], [1299, 7799, 94899, 101399], [66, 1377, 7866, 94977], [92, 1403, 7892, 95003]],
      [188499, 194999, 282099, 288599]⟩,
    ⟨-2, -1, 8, 5,
      [[1156, 7656, 94756, 101256], [1260, 7760, 94860, 101360], [1299, 7799, 94899, 101399], [79, 1390, 7879, 94990], [105, 1416, 7905, 95016]],
      [187279, 188590, 195079, 282190]⟩,
    ⟨-2, -1, 9, 6,
      [[1169, 7669, 94769, 101269], [1273, 7773, 94873, 101373], [1286, 7786, 94886, 101386], [118, 1429, 7918, 95029]],
      [375686, 382186, 469286, 475786]⟩]⟩]

/-- A packed certificate entry: side bit, test index, coefficient. -/
def cc (n : ℕ) : Bool × ℕ × ℕ := (n % 2 == 1, n / 2 % 8, n / 16)

set_option maxRecDepth 100000 in
def certsData : List (List (List (Bool × ℕ × ℕ))) := [
  [[],[cc 16,cc 20,cc 21],[cc 18,cc 20,cc 21],[cc 18,cc 21],[cc 18,cc 22,cc 21],[cc 16,cc 22,cc 21],[cc 16,cc 21],[cc 16,cc 20,cc 17],[cc 164,cc 17],[cc 166,cc 19],[cc 16,cc 22,cc 19],[cc 166,cc 17],[cc 164,cc 19]],
  [[cc 16,cc 20,cc 37],[],[cc 18,cc 21],[cc 16,cc 20,cc 33],[cc 20,cc 21],[cc 16,cc 21],[cc 16,cc 20,cc 35],[cc 18,cc 19],[cc 20,cc 19],[cc 18,cc 17],[cc 16,cc 19],[cc 80,cc 84,cc 17],[cc 16,cc 17]],
  [[cc 16,cc 20,cc 35],[cc 16,cc 21],[],[cc 18,cc 20,cc 33],[cc 18,cc 21],[cc 20,cc 21],[cc 16,cc 20,cc 37],[cc 16,cc 17],[cc 18,cc 19],[cc 82,cc 84,cc 19],[cc 18,cc 17],[cc 16,cc 19],[cc 20,cc 17]],
  [[cc 20,cc 19],[cc 16,cc 20,cc 21],[cc 16,cc 20,cc 19],[],[cc 18,cc 20,cc 17],[cc 16,cc 20,cc 17],[cc 20,cc 21],[cc 16,cc 20,cc 17],[cc 160,cc 17],[cc 162,cc 19],[cc 18,cc 20,cc 19],[cc 162,cc 17],[cc 160,cc 19]],
  [[cc 16,cc 20,cc 39],[cc 20,cc 21],[cc 16,cc 21],[cc 16,cc 20,cc 35],[],[cc 18,cc 21],[cc 16,cc 20,cc 33],[cc 16,cc 19],[cc 80,cc 84,cc 17],[cc 16,cc 17],[cc 18,cc 19],[cc 20,cc 19],[cc 18,cc 17]],
  [[cc 16,cc 20,cc 33],[cc 18,cc 21],[cc 20,cc 21],[cc 16,cc 20,cc 37],[cc 16,cc 21],[],[cc 18,cc 20,cc 33],[cc 18,cc 17],[cc 16,cc 19],[cc 20,cc 17],[cc 16,cc 17],[cc 18,cc 19],[cc 82,cc 84,cc 19]],
  [[cc 20,cc 17],[cc 18,cc 20,cc 17],[cc 16,cc 20,cc 17],[cc 20,cc 21],[cc 16,cc 20,cc 21],[cc 16,cc 20,cc 19],[],[cc 18,cc 20,cc 19],[cc 162,cc 17],[cc 160,cc 19],[cc 16,cc 20,cc 17],[cc 160,cc 17],[cc 162,cc 19]],
  [[cc 16,cc 18,cc 37],[cc 18,cc 19],[cc 16,cc 17],[cc 16,cc 18,cc 33],[cc 16,cc 21],[cc 16,cc 19],[cc 16,cc 18,cc 35],[],[cc 16,cc 19],[cc 80,cc 82,cc 19],[cc 16,cc 17],[cc 80,cc 82,cc 17],[cc 18,cc 17]],
  [[cc 16,cc 165],[cc 18,cc 21],[cc 18,cc 19],[cc 16,cc 161],[cc 16,cc 82,cc 81],[cc 18,cc 17],[cc 16,cc 163],[cc 18,cc 17],[],[cc 16,cc 19],[cc 16,cc 82,cc 83],[cc 16,cc 17],[cc 16,cc 82,cc 81]],
  [[cc 18,cc 167],[cc 16,cc 19],[cc 80,cc 18,cc 83],[cc 18,cc 163],[cc 16,cc 17],[cc 16,cc 21],[cc 18,cc 161],[cc 80,cc 18,cc 81],[cc 18,cc 17],[],[cc 16,cc 19],[cc 80,cc 18,cc 83],[cc 16,cc 17]],
  [[cc 16,cc 18,cc 39],[cc 16,cc 21],[cc 16,cc 19],[cc 16,cc 18,cc 35],[cc 18,cc 19],[cc 16,cc 17],[cc 16,cc 18,cc 33],[cc 16,cc 17],[cc 80,cc 82,cc 17],[cc 18,cc 17],[],[cc 16,cc 19],[cc 80,cc 82,cc 19]],
  [[cc 16,cc 167],[cc 16,cc 82,cc 81],[cc 18,cc 17],[cc 16,cc 163],[cc 18,cc 21],[cc 18,cc 19],[cc 16,cc 161],[cc 16,cc 82,cc 83],[cc 16,cc 17],[cc 16,cc 82,cc 81],[cc 18,cc 17],[],[cc 16,cc 19]],
  [[cc 18,cc 165],[cc 16,cc 17],[cc 16,cc 21],[cc 18,cc 161],[cc 16,cc 19],[cc 80,cc 18,cc 83],[cc 18,cc 163],[cc 16,cc 19],[cc 80,cc 18,cc 83],[cc 16,cc 17],[cc 80,cc 18,cc 81],[cc 18,cc 17],[]]]

def cfg : GalCert.Cfg 10 := ⟨adj, (0, 0, 0), 10, regsData, certsData, 0, 0⟩

set_option maxHeartbeats 4000000 in
theorem hc : cfg.check = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem hV : cfg.vbound 29 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxHeartbeats 4000000 in
theorem hrec : ∀ k, (([(1, 11), (-2, 10), (2, 9), (-2, 8), (2, 7), (-2, 6), (2, 5), (-2, 4), (2, 3), (-2, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem hgfw : ∀ n < 29 + 2 * cfg.L, ((GalCert.csOfS [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] 0).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem hsmall : ∀ n < 11, GalCert.conv a [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] n = ([1, 2, 2, 2, 4, 0, 4, 2, 2, 2, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P311601

open PowerSeries OMA.S_oeis_a311601 in
theorem OMA.solution : type_of% @OMA.S_oeis_a311601.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    have h := P311601.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    simp (disch := omega) only [Nat.reduceSubDiff, P311601.ha]
    linarith
  · have hD : ((X - 1)^2*(X^4 - X^3 + X^2 - X + 1)*(X^4 + X^3 + X^2 + X + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : ((X^2 + 1)*(X^8 + 2*X^7 + X^6 + 3*X^4 + X^2 + 2*X + 1) : PowerSeries ℤ) = GalCert.polyOf [1, 2, 2, 2, 4, 0, 4, 2, 2, 2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from2 P311601.hc P311601.hV a P311601.ha _ _ 0 11 (by decide) (by decide) P311601.hgfw P311601.hsmall
