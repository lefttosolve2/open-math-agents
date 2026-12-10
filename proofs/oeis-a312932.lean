import OMAStatements.S_oeis_a312932
import Mathlib

/-!
Proof of the conjectured recurrence and generating function for A312932.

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

namespace P312932
open OMA.S_oeis_a312932

/-- A packed target code (mixed radix). -/
def tg (n : ℕ) : GalCert.Tgt := ⟨n % 13, n / 13 % 81, n / 1053 % 2, n / 2106 % 2, n / 4212 % 3, n / 12636 % 2, n / 25272 % 2, n / 50544 % 3, n / 151632⟩
instance {n : ℕ} : OfNat GalCert.Tgt n := ⟨tg n⟩

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 9) := [
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨0, 0, 0, 4,
      [[6], [163], [13], [3]],
      [151645]⟩,
    ⟨0, 0, 1, 3,
      [[19], [0], [26], [16]],
      [303290]⟩,
    ⟨0, 0, 2, 2,
      [[32], [58], [13], [52], [29]],
      [151684]⟩,
    ⟨0, 0, 3, 4,
      [[45], [71], [65], [10], [42]],
      [151697]⟩,
    ⟨0, 0, 4, 1,
      [[58], [26], [78], [29], [55]],
      [151710]⟩,
    ⟨0, 0, 5, 3,
      [[71], [39], [91], [42], [68]],
      [151723]⟩,
    ⟨0, 0, 6, 0,
      [[84], [52], [104], [81]],
      [0]⟩,
    ⟨0, 0, 7, 2,
      [[97], [65], [104], [94]],
      [303368]⟩,
    ⟨0, 0, 8, 1,
      [[110], [78], [91], [107]],
      [303342]⟩]⟩,
  ⟨1, -1, -1, 0, 0, [(1, -1, 0), (-1, 1, 0), (-1, -1, 2)], -1, -1, 2, 2, 0, 0, 0, 0,
   [⟨-1, -1, 0, 13,
      [[948, 64128], [4375, 9640], [14, 5279], [124, 5389]],
      [151646, 156911]⟩,
    ⟨-1, -1, 1, 12,
      [[961, 64141], [1, 5266], [27, 5292], [137, 5402]],
      [303291, 308556]⟩,
    ⟨-1, -1, 2, 11,
      [[974, 64154], [1000, 64180], [14, 5279], [53, 5318], [150, 5415]],
      [151685, 156950]⟩,
    ⟨-1, -1, 3, 6,
      [[987, 64167], [1013, 64193], [66, 5331], [6, 13584], [163, 5428]],
      [151638, 165216]⟩,
    ⟨-1, -1, 4, 10,
      [[1000, 64180], [27, 5292], [79, 5344], [150, 5415], [176, 5441]],
      [151711, 156976]⟩,
    ⟨-1, -1, 5, 6,
      [[1013, 64193], [40, 5305], [92, 5357], [163, 5428], [189, 5454]],
      [151795, 157060]⟩,
    ⟨-1, -1, 6, 9,
      [[1026, 64206], [53, 5318], [105, 5370], [202, 5467]],
      [151737, 157002]⟩,
    ⟨-1, -1, 7, 7,
      [[1039, 64219], [66, 5331], [105, 5370], [215, 5480]],
      [303330, 308595]⟩,
    ⟨-1, -1, 8, 8,
      [[1052, 64232], [79, 5344], [92, 5357], [228, 5493]],
      [303356, 308621]⟩]⟩,
  ⟨1, 1, -1, 0, 0, [(1, 1, 0), (-1, -1, 0), (1, -1, 2)], 1, -1, 2, 2, 0, 0, 0, 0,
   [⟨1, -1, 0, 13,
      [[124, 63304], [50707, 113887], [15, 5280], [8, 5273]],
      [151647, 156912]⟩,
    ⟨1, -1, 1, 12,
      [[137, 63317], [2, 5267], [28, 5293], [21, 5286]],
      [303292, 308557]⟩,
    ⟨1, -1, 2, 11,
      [[150, 63330], [176, 63356], [15, 5280], [54, 5319], [34, 5299]],
      [455072, 518252]⟩,
    ⟨1, -1, 3, 5,
      [[163, 63343], [189, 63369], [67, 5332], [3, 1061], [47, 5312]],
      [151635, 152693]⟩,
    ⟨1, -1, 4, 10,
      [[176, 63356], [28, 5293], [80, 5345], [34, 5299], [60, 5325]],
      [151712, 156977]⟩,
    ⟨1, -1, 5, 6,
      [[189, 63369], [41, 5306], [93, 5358], [47, 5312], [73, 5338]],
      [303305, 308570]⟩,
    ⟨1, -1, 6, 9,
      [[202, 63382], [54, 5319], [106, 5371], [86, 5351]],
      [151738, 157003]⟩,
    ⟨1, -1, 7, 7,
      [[215, 63395], [67, 5332], [106, 5371], [99, 5364]],
      [303331, 308596]⟩,
    ⟨1, -1, 8, 8,
      [[228, 63408], [80, 5345], [93, 5358], [112, 5377]],
      [303357, 308622]⟩]⟩,
  ⟨1, 9, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 1)], 1, 0, 1, 9, 0, 0, 0, 0,
   [⟨1, 0, 0, 4,
      [[0, 1992], [41, 13619], [16, 5281], [120, 5385]],
      [151648, 456888]⟩,
    ⟨1, 0, 1, 3,
      [[13, 2005], [3, 5268], [29, 5294], [133, 5398]],
      [303293, 456901]⟩,
    ⟨1, 0, 2, 2,
      [[26, 2018], [52, 2044], [16, 5281], [55, 5320], [146, 5411]],
      [454948, 608546]⟩,
    ⟨1, 0, 3, 4,
      [[39, 2031], [65, 2057], [68, 5333], [4, 1998], [159, 5424]],
      [454961, 608559]⟩,
    ⟨1, 0, 4, 2,
      [[52, 2044], [29, 5294], [81, 5346], [146, 5411], [172, 5437]],
      [606580, 608572]⟩,
    ⟨1, 0, 5, 4,
      [[65, 2057], [42, 5307], [94, 5359], [159, 5424], [185, 5450]],
      [606593, 608585]⟩,
    ⟨1, 0, 6, 1,
      [[78, 2070], [55, 5320], [107, 5372], [198, 5463]],
      [454974, 456966]⟩,
    ⟨1, 0, 7, 3,
      [[91, 2083], [68, 5333], [107, 5372], [211, 5476]],
      [454987, 456979]⟩,
    ⟨1, 0, 8, 2,
      [[104, 2096], [81, 5346], [94, 5359], [224, 5489]],
      [455000, 456992]⟩,
    ⟨2, 0, 0, 5,
      [[3, 5268], [47, 63227], [133, 5398], [237, 5502]],
      [454899, 460164]⟩,
    ⟨2, 0, 1, 4,
      [[16, 5281], [120, 5385], [146, 5411], [250, 5515]],
      [454912, 460177]⟩,
    ⟨2, 0, 2, 3,
      [[29, 5294], [55, 5320], [133, 5398], [172, 5437], [263, 5528]],
      [606557, 611822]⟩,
    ⟨2, 0, 3, 5,
      [[42, 5307], [68, 5333], [185, 5450], [9, 5274], [276, 5541]],
      [606570, 611835]⟩,
    ⟨2, 0, 4, 3,
      [[55, 5320], [146, 5411], [198, 5463], [263, 5528], [289, 5554]],
      [606583, 611848]⟩,
    ⟨2, 0, 5, 5,
      [[68, 5333], [159, 5424], [211, 5476], [276, 5541], [302, 5567]],
      [606596, 611861]⟩,
    ⟨2, 0, 6, 2,
      [[81, 5346], [172, 5437], [224, 5489], [315, 5580]],
      [454977, 460242]⟩,
    ⟨2, 0, 7, 4,
      [[94, 5359], [185, 5450], [224, 5489], [328, 5593]],
      [454990, 460255]⟩,
    ⟨2, 0, 8, 3,
      [[107, 5372], [198, 5463], [211, 5476], [341, 5606]],
      [455003, 460268]⟩,
    ⟨3, 0, 0, 6,
      [[120, 5385], [164, 63344], [250, 5515], [354, 5619]],
      [455016, 460281]⟩,
    ⟨3, 0, 1, 5,
      [[133, 5398], [237, 5502], [263, 5528], [367, 5632]],
      [455029, 460294]⟩,
    ⟨3, 0, 2, 4,
      [[146, 5411], [172, 5437], [250, 5515], [289, 5554], [380, 5645]],
      [606674, 611939]⟩,
    ⟨3, 0, 3, 6,
      [[159, 5424], [185, 5450], [302, 5567], [126, 5391], [393, 5658]],
      [606687, 611952]⟩,
    ⟨3, 0, 4, 4,
      [[172, 5437], [263, 5528], [315, 5580], [380, 5645], [406, 5671]],
      [606700, 611965]⟩,
    ⟨3, 0, 5, 6,
      [[185, 5450], [276, 5541], [328, 5593], [393, 5658], [419, 5684]],
      [606713, 611978]⟩,
    ⟨3, 0, 6, 3,
      [[198, 5463], [289, 5554], [341, 5606], [432, 5697]],
      [455094, 460359]⟩,
    ⟨3, 0, 7, 5,
      [[211, 5476], [302, 5567], [341, 5606], [445, 5710]],
      [455107, 460372]⟩,
    ⟨3, 0, 8, 4,
      [[224, 5489], [315, 5580], [328, 5593], [458, 5723]],
      [455120, 460385]⟩,
    ⟨4, 0, 0, 7,
      [[237, 5502], [281, 63461], [367, 5632], [471, 5736]],
      [455133, 460398]⟩,
    ⟨4, 0, 1, 6,
      [[250, 5515], [354, 5619], [380, 5645], [484, 5749]],
      [455146, 460411]⟩,
    ⟨4, 0, 2, 5,
      [[263, 5528], [289, 5554], [367, 5632], [406, 5671], [497, 5762]],
      [606791, 612056]⟩,
    ⟨4, 0, 3, 7,
      [[276, 5541], [302, 5567], [419, 5684], [243, 5508], [510, 5775]],
      [606804, 612069]⟩,
    ⟨4, 0, 4, 5,
      [[289, 5554], [380, 5645], [432, 5697], [497, 5762], [523, 5788]],
      [606817, 612082]⟩,
    ⟨4, 0, 5, 7,
      [[302, 5567], [393, 5658], [445, 5710], [510, 5775], [536, 5801]],
      [606830, 612095]⟩,
    ⟨4, 0, 6, 4,
      [[315, 5580], [406, 5671], [458, 5723], [549, 5814]],
      [455211, 460476]⟩,
    ⟨4, 0, 7, 6,
      [[328, 5593], [419, 5684], [458, 5723], [562, 5827]],
      [455224, 460489]⟩,
    ⟨4, 0, 8, 5,
      [[341, 5606], [432, 5697], [445, 5710], [575, 5840]],
      [455237, 460502]⟩,
    ⟨5, 0, 0, 8,
      [[354, 5619], [398, 63578], [484, 5749], [588, 5853]],
      [455250, 460515]⟩,
    ⟨5, 0, 1, 7,
      [[367, 5632], [471, 5736], [497, 5762], [601, 5866]],
      [455263, 460528]⟩,
    ⟨5, 0, 2, 6,
      [[380, 5645], [406, 5671], [484, 5749], [523, 5788], [614, 5879]],
      [606908, 612173]⟩,
    ⟨5, 0, 3, 8,
      [[393, 5658], [419, 5684], [536, 5801], [360, 5625], [627, 5892]],
      [606921, 612186]⟩,
    ⟨5, 0, 4, 6,
      [[406, 5671], [497, 5762], [549, 5814], [614, 5879], [640, 5905]],
      [606934, 612199]⟩,
    ⟨5, 0, 5, 8,
      [[419, 5684], [510, 5775], [562, 5827], [627, 5892], [653, 5918]],
      [606947, 612212]⟩,
    ⟨5, 0, 6, 5,
      [[432, 5697], [523, 5788], [575, 5840], [666, 5931]],
      [455328, 460593]⟩,
    ⟨5, 0, 7, 7,
      [[445, 5710], [536, 5801], [575, 5840], [679, 5944]],
      [455341, 460606]⟩,
    ⟨5, 0, 8, 6,
      [[458, 5723], [549, 5814], [562, 5827], [692, 5957]],
      [455354, 460619]⟩,
    ⟨6, 0, 0, 9,
      [[471, 5736], [515, 63695], [601, 5866], [705, 5970]],
      [455367, 460632]⟩,
    ⟨6, 0, 1, 8,
      [[484, 5749], [588, 5853], [614, 5879], [718, 5983]],
      [455380, 460645]⟩,
    ⟨6, 0, 2, 7,
      [[497, 5762], [523, 5788], [601, 5866], [640, 5905], [731, 5996]],
      [607025, 612290]⟩,
    ⟨6, 0, 3, 9,
      [[510, 5775], [536, 5801], [653, 5918], [477, 5742], [744, 6009]],
      [607038, 612303]⟩,
    ⟨6, 0, 4, 7,
      [[523, 5788], [614, 5879], [666, 5931], [731, 5996], [757, 6022]],
      [607051, 612316]⟩,
    ⟨6, 0, 5, 9,
      [[536, 5801], [627, 5892], [679, 5944], [744, 6009], [770, 6035]],
      [607064, 612329]⟩,
    ⟨6, 0, 6, 6,
      [[549, 5814], [640, 5905], [692, 5957], [783, 6048]],
      [455445, 460710]⟩,
    ⟨6, 0, 7, 8,
      [[562, 5827], [653, 5918], [692, 5957], [796, 6061]],
      [455458, 460723]⟩,
    ⟨6, 0, 8, 7,
      [[575, 5840], [666, 5931], [679, 5944], [809, 6074]],
      [455471, 460736]⟩,
    ⟨7, 0, 0, 10,
      [[588, 5853], [632, 63812], [718, 5983], [822, 6087]],
      [455484, 460749]⟩,
    ⟨7, 0, 1, 9,
      [[601, 5866], [705, 5970], [731, 5996], [835, 6100]],
      [455497, 460762]⟩,
    ⟨7, 0, 2, 8,
      [[614, 5879], [640, 5905], [718, 5983], [757, 6022], [848, 6113]],
      [607142, 612407]⟩,
    ⟨7, 0, 3, 10,
      [[627, 5892], [653, 5918], [770, 6035], [594, 5859], [861, 6126]],
      [607155, 612420]⟩,
    ⟨7, 0, 4, 8,
      [[640, 5905], [731, 5996], [783, 6048], [848, 6113], [874, 6139]],
      [607168, 612433]⟩,
    ⟨7, 0, 5, 10,
      [[653, 5918], [744, 6009], [796, 6061], [861, 6126], [887, 6152]],
      [607181, 612446]⟩,
    ⟨7, 0, 6, 7,
      [[666, 5931], [757, 6022], [809, 6074], [900, 6165]],
      [455562, 460827]⟩,
    ⟨7, 0, 7, 9,
      [[679, 5944], [770, 6035], [809, 6074], [913, 6178]],
      [455575, 460840]⟩,
    ⟨7, 0, 8, 8,
      [[692, 5957], [783, 6048], [796, 6061], [926, 6191]],
      [455588, 460853]⟩,
    ⟨8, 0, 0, 11,
      [[705, 5970], [749, 63929], [835, 6100], [939, 6204]],
      [455601, 460866]⟩,
    ⟨8, 0, 1, 10,
      [[718, 5983], [822, 6087], [848, 6113], [952, 6217]],
      [455614, 460879]⟩,
    ⟨8, 0, 2, 9,
      [[731, 5996], [757, 6022], [835, 6100], [874, 6139], [965, 6230]],
      [607259, 612524]⟩,
    ⟨8, 0, 3, 11,
      [[744, 6009], [770, 6035], [887, 6152], [711, 5976], [978, 6243]],
      [607272, 612537]⟩,
    ⟨8, 0, 4, 9,
      [[757, 6022], [848, 6113], [900, 6165], [965, 6230], [991, 6256]],
      [607285, 612550]⟩,
    ⟨8, 0, 5, 11,
      [[770, 6035], [861, 6126], [913, 6178], [978, 6243], [1004, 6269]],
      [607298, 612563]⟩,
    ⟨8, 0, 6, 8,
      [[783, 6048], [874, 6139], [926, 6191], [1017, 6282]],
      [455679, 460944]⟩,
    ⟨8, 0, 7, 10,
      [[796, 6061], [887, 6152], [926, 6191], [1030, 6295]],
      [455692, 460957]⟩,
    ⟨8, 0, 8, 9,
      [[809, 6074], [900, 6165], [913, 6178], [1043, 6308]],
      [455705, 460970]⟩,
    ⟨9, 0, 0, 12,
      [[822, 6087], [866, 64046], [952, 6217], [4215, 9480]],
      [455718, 460983]⟩,
    ⟨9, 0, 1, 11,
      [[835, 6100], [939, 6204], [965, 6230], [4228, 9493]],
      [455731, 460996]⟩,
    ⟨9, 0, 2, 10,
      [[848, 6113], [874, 6139], [952, 6217], [991, 6256], [4241, 9506]],
      [607376, 612641]⟩,
    ⟨9, 0, 3, 12,
      [[861, 6126], [887, 6152], [1004, 6269], [828, 6093], [4254, 9519]],
      [607389, 612654]⟩,
    ⟨9, 0, 4, 10,
      [[874, 6139], [965, 6230], [1017, 6282], [4241, 9506], [4267, 9532]],
      [607402, 612667]⟩,
    ⟨9, 0, 5, 12,
      [[887, 6152], [978, 6243], [1030, 6295], [4254, 9519], [4280, 9545]],
      [607415, 612680]⟩,
    ⟨9, 0, 6, 9,
      [[900, 6165], [991, 6256], [1043, 6308], [4293, 9558]],
      [455796, 461061]⟩,
    ⟨9, 0, 7, 11,
      [[913, 6178], [1004, 6269], [1043, 6308], [4306, 9571]],
      [455809, 461074]⟩,
    ⟨9, 0, 8, 10,
      [[926, 6191], [1017, 6282], [1030, 6295], [4319, 9584]],
      [455822, 461087]⟩]⟩,
  ⟨1, 1, 1, 0, 0, [(-1, 1, 0), (1, -1, 0), (1, 1, 2)], 1, 1, 2, 2, 0, 0, 0, 0,
   [⟨1, 1, 0, 5,
      [[10, 5275], [42, 12684], [17, 5282], [9, 63189]],
      [454938, 467580]⟩,
    ⟨1, 1, 1, 6,
      [[23, 5288], [4, 5269], [30, 5295], [22, 63202]],
      [303268, 308533]⟩,
    ⟨1, 1, 2, 7,
      [[36, 5301], [62, 5327], [17, 5282], [56, 5321], [35, 63215]],
      [303281, 308546]⟩,
    ⟨1, 1, 3, 13,
      [[49, 5314], [75, 5340], [69, 5334], [4222, 9487], [48, 63228]],
      [454971, 460236]⟩,
    ⟨1, 1, 4, 8,
      [[62, 5327], [30, 5295], [82, 5347], [35, 63215], [61, 63241]],
      [454926, 460191]⟩,
    ⟨1, 1, 5, 12,
      [[75, 5340], [43, 5308], [95, 5360], [48, 63228], [74, 63254]],
      [151727, 156992]⟩,
    ⟨1, 1, 6, 9,
      [[88, 5353], [56, 5321], [108, 5373], [87, 63267]],
      [303320, 308585]⟩,
    ⟨1, 1, 7, 11,
      [[101, 5366], [69, 5334], [108, 5373], [100, 63280]],
      [303372, 308637]⟩,
    ⟨1, 1, 8, 10,
      [[114, 5379], [82, 5347], [95, 5360], [113, 63293]],
      [303346, 308611]⟩]⟩,
  ⟨1, -1, 1, 0, 0, [(-1, -1, 0), (1, 1, 0), (-1, 1, 2)], -1, 1, 2, 2, 0, 0, 0, 0,
   [⟨-1, 1, 0, 6,
      [[947, 6212], [45, 2039], [18, 5283], [10, 63190]],
      [454941, 456935]⟩,
    ⟨-1, 1, 1, 7,
      [[960, 6225], [5, 5270], [31, 5296], [23, 63203]],
      [303269, 308534]⟩,
    ⟨-1, 1, 2, 8,
      [[973, 6238], [999, 6264], [18, 5283], [57, 5322], [36, 63216]],
      [303282, 308547]⟩,
    ⟨-1, 1, 3, 13,
      [[986, 6251], [1012, 6277], [70, 5335], [50554, 113734], [49, 63229]],
      [151702, 156967]⟩,
    ⟨-1, 1, 4, 8,
      [[999, 6264], [31, 5296], [83, 5348], [36, 63216], [62, 63242]],
      [151668, 214848]⟩,
    ⟨-1, 1, 5, 12,
      [[1012, 6277], [44, 5309], [96, 5361], [49, 63229], [75, 63255]],
      [151728, 156993]⟩,
    ⟨-1, 1, 6, 9,
      [[1025, 6290], [57, 5322], [109, 5374], [88, 63268]],
      [303321, 308586]⟩,
    ⟨-1, 1, 7, 11,
      [[1038, 6303], [70, 5335], [109, 5374], [101, 63281]],
      [303373, 308638]⟩,
    ⟨-1, 1, 8, 10,
      [[1051, 6316], [83, 5348], [96, 5361], [114, 63294]],
      [303347, 308612]⟩]⟩,
  ⟨1, -9, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 1)], -1, 0, 1, 9, 0, 0, 0, 0,
   [⟨-1, 0, 0, 5,
      [[123, 5388], [40, 1104], [19, 5284], [0, 1995]],
      [151651, 156916]⟩,
    ⟨-1, 0, 1, 4,
      [[136, 5401], [6, 5271], [32, 5297], [13, 2008]],
      [303296, 308561]⟩,
    ⟨-1, 0, 2, 3,
      [[149, 5414], [175, 5440], [19, 5284], [58, 5323], [26, 2021]],
      [151690, 156955]⟩,
    ⟨-1, 0, 3, 5,
      [[162, 5427], [188, 5453], [71, 5336], [5, 12647], [39, 2034]],
      [151703, 156968]⟩,
    ⟨-1, 0, 4, 2,
      [[175, 5440], [32, 5297], [84, 5349], [26, 2021], [52, 2047]],
      [151716, 156981]⟩,
    ⟨-1, 0, 5, 4,
      [[188, 5453], [45, 5310], [97, 5362], [39, 2034], [65, 2060]],
      [151729, 156994]⟩,
    ⟨-1, 0, 6, 1,
      [[201, 5466], [58, 5323], [110, 5375], [78, 2073]],
      [78, 2073]⟩,
    ⟨-1, 0, 7, 3,
      [[214, 5479], [71, 5336], [110, 5375], [91, 2086]],
      [303374, 308639]⟩,
    ⟨-1, 0, 8, 2,
      [[227, 5492], [84, 5349], [97, 5362], [104, 2099]],
      [303348, 308613]⟩,
    ⟨-2, 0, 0, 6,
      [[240, 5505], [987, 6252], [136, 5401], [6, 5271]],
      [151768, 157033]⟩,
    ⟨-2, 0, 1, 5,
      [[253, 5518], [123, 5388], [149, 5414], [19, 5284]],
      [303413, 308678]⟩,
    ⟨-2, 0, 2, 4,
      [[266, 5531], [292, 5557], [136, 5401], [175, 5440], [32, 5297]],
      [151807, 157072]⟩,
    ⟨-2, 0, 3, 6,
      [[279, 5544], [305, 5570], [188, 5453], [947, 64127], [45, 5310]],
      [151820, 157085]⟩,
    ⟨-2, 0, 4, 3,
      [[292, 5557], [149, 5414], [201, 5466], [32, 5297], [58, 5323]],
      [151833, 157098]⟩,
    ⟨-2, 0, 5, 5,
      [[305, 5570], [162, 5427], [214, 5479], [45, 5310], [71, 5336]],
      [151846, 157111]⟩,
    ⟨-2, 0, 6, 2,
      [[318, 5583], [175, 5440], [227, 5492], [84, 5349]],
      [84, 5349]⟩,
    ⟨-2, 0, 7, 4,
      [[331, 5596], [188, 5453], [227, 5492], [97, 5362]],
      [303491, 308756]⟩,
    ⟨-2, 0, 8, 3,
      [[344, 5609], [201, 5466], [214, 5479], [110, 5375]],
      [303465, 308730]⟩,
    ⟨-3, 0, 0, 7,
      [[357, 5622], [870, 6135], [253, 5518], [123, 5388]],
      [151885, 157150]⟩,
    ⟨-3, 0, 1, 6,
      [[370, 5635], [240, 5505], [266, 5531], [136, 5401]],
      [303530, 308795]⟩,
    ⟨-3, 0, 2, 5,
      [[383, 5648], [409, 5674], [253, 5518], [292, 5557], [149, 5414]],
      [151924, 157189]⟩,
    ⟨-3, 0, 3, 7,
      [[396, 5661], [422, 5687], [305, 5570], [830, 64010], [162, 5427]],
      [151937, 157202]⟩,
    ⟨-3, 0, 4, 4,
      [[409, 5674], [266, 5531], [318, 5583], [149, 5414], [175, 5440]],
      [151950, 157215]⟩,
    ⟨-3, 0, 5, 6,
      [[422, 5687], [279, 5544], [331, 5596], [162, 5427], [188, 5453]],
      [151963, 157228]⟩,
    ⟨-3, 0, 6, 3,
      [[435, 5700], [292, 5557], [344, 5609], [201, 5466]],
      [201, 5466]⟩,
    ⟨-3, 0, 7, 5,
      [[448, 5713], [305, 5570], [344, 5609], [214, 5479]],
      [303608, 308873]⟩,
    ⟨-3, 0, 8, 4,
      [[461, 5726], [318, 5583], [331, 5596], [227, 5492]],
      [303582, 308847]⟩,
    ⟨-4, 0, 0, 8,
      [[474, 5739], [753, 6018], [370, 5635], [240, 5505]],
      [152002, 157267]⟩,
    ⟨-4, 0, 1, 7,
      [[487, 5752], [357, 5622], [383, 5648], [253, 5518]],
      [303647, 308912]⟩,
    ⟨-4, 0, 2, 6,
      [[500, 5765], [526, 5791], [370, 5635], [409, 5674], [266, 5531]],
      [152041, 157306]⟩,
    ⟨-4, 0, 3, 8,
      [[513, 5778], [539, 5804], [422, 5687], [713, 63893], [279, 5544]],
      [152054, 157319]⟩,
    ⟨-4, 0, 4, 5,
      [[526, 5791], [383, 5648], [435, 5700], [266, 5531], [292, 5557]],
      [152067, 157332]⟩,
    ⟨-4, 0, 5, 7,
      [[539, 5804], [396, 5661], [448, 5713], [279, 5544], [305, 5570]],
      [152080, 157345]⟩,
    ⟨-4, 0, 6, 4,
      [[552, 5817], [409, 5674], [461, 5726], [318, 5583]],
      [318, 5583]⟩,
    ⟨-4, 0, 7, 6,
      [[565, 5830], [422, 5687], [461, 5726], [331, 5596]],
      [303725, 308990]⟩,
    ⟨-4, 0, 8, 5,
      [[578, 5843], [435, 5700], [448, 5713], [344, 5609]],
      [303699, 308964]⟩,
    ⟨-5, 0, 0, 9,
      [[591, 5856], [636, 5901], [487, 5752], [357, 5622]],
      [152119, 157384]⟩,
    ⟨-5, 0, 1, 8,
      [[604, 5869], [474, 5739], [500, 5765], [370, 5635]],
      [303764, 309029]⟩,
    ⟨-5, 0, 2, 7,
      [[617, 5882], [643, 5908], [487, 5752], [526, 5791], [383, 5648]],
      [152158, 157423]⟩,
    ⟨-5, 0, 3, 9,
      [[630, 5895], [656, 5921], [539, 5804], [596, 63776], [396, 5661]],
      [152171, 157436]⟩,
    ⟨-5, 0, 4, 6,
      [[643, 5908], [500, 5765], [552, 5817], [383, 5648], [409, 5674]],
      [152184, 157449]⟩,
    ⟨-5, 0, 5, 8,
      [[656, 5921], [513, 5778], [565, 5830], [396, 5661], [422, 5687]],
      [152197, 157462]⟩,
    ⟨-5, 0, 6, 5,
      [[669, 5934], [526, 5791], [578, 5843], [435, 5700]],
      [435, 5700]⟩,
    ⟨-5, 0, 7, 7,
      [[682, 5947], [539, 5804], [578, 5843], [448, 5713]],
      [303842, 309107]⟩,
    ⟨-5, 0, 8, 6,
      [[695, 5960], [552, 5817], [565, 5830], [461, 5726]],
      [303816, 309081]⟩,
    ⟨-6, 0, 0, 10,
      [[708, 5973], [519, 5784], [604, 5869], [474, 5739]],
      [152236, 157501]⟩,
    ⟨-6, 0, 1, 9,
      [[721, 5986], [591, 5856], [617, 5882], [487, 5752]],
      [303881, 309146]⟩,
    ⟨-6, 0, 2, 8,
      [[734, 5999], [760, 6025], [604, 5869], [643, 5908], [500, 5765]],
      [152275, 157540]⟩,
    ⟨-6, 0, 3, 10,
      [[747, 6012], [773, 6038], [656, 5921], [479, 63659], [513, 5778]],
      [152288, 157553]⟩,
    ⟨-6, 0, 4, 7,
      [[760, 6025], [617, 5882], [669, 5934], [500, 5765], [526, 5791]],
      [152301, 157566]⟩,
    ⟨-6, 0, 5, 9,
      [[773, 6038], [630, 5895], [682, 5947], [513, 5778], [539, 5804]],
      [152314, 157579]⟩,
    ⟨-6, 0, 6, 6,
      [[786, 6051], [643, 5908], [695, 5960], [552, 5817]],
      [552, 5817]⟩,
    ⟨-6, 0, 7, 8,
      [[799, 6064], [656, 5921], [695, 5960], [565, 5830]],
      [303959, 309224]⟩,
    ⟨-6, 0, 8, 7,
      [[812, 6077], [669, 5934], [682, 5947], [578, 5843]],
      [303933, 309198]⟩,
    ⟨-7, 0, 0, 11,
      [[825, 6090], [402, 5667], [721, 5986], [591, 5856]],
      [152353, 157618]⟩,
    ⟨-7, 0, 1, 10,
      [[838, 6103], [708, 5973], [734, 5999], [604, 5869]],
      [303998, 309263]⟩,
    ⟨-7, 0, 2, 9,
      [[851, 6116], [877, 6142], [721, 5986], [760, 6025], [617, 5882]],
      [152392, 157657]⟩,
    ⟨-7, 0, 3, 11,
      [[864, 6129], [890, 6155], [773, 6038], [362, 63542], [630, 5895]],
      [152405, 157670]⟩,
    ⟨-7, 0, 4, 8,
      [[877, 6142], [734, 5999], [786, 6051], [617, 5882], [643, 5908]],
      [152418, 157683]⟩,
    ⟨-7, 0, 5, 10,
      [[890, 6155], [747, 6012], [799, 6064], [630, 5895], [656, 5921]],
      [152431, 157696]⟩,
    ⟨-7, 0, 6, 7,
      [[903, 6168], [760, 6025], [812, 6077], [669, 5934]],
      [669, 5934]⟩,
    ⟨-7, 0, 7, 9,
      [[916, 6181], [773, 6038], [812, 6077], [682, 5947]],
      [304076, 309341]⟩,
    ⟨-7, 0, 8, 8,
      [[929, 6194], [786, 6051], [799, 6064], [695, 5960]],
      [304050, 309315]⟩,
    ⟨-8, 0, 0, 12,
      [[942, 6207], [285, 5550], [838, 6103], [708, 5973]],
      [152470, 157735]⟩,
    ⟨-8, 0, 1, 11,
      [[955, 6220], [825, 6090], [851, 6116], [721, 5986]],
      [304115, 309380]⟩,
    ⟨-8, 0, 2, 10,
      [[968, 6233], [994, 6259], [838, 6103], [877, 6142], [734, 5999]],
      [152509, 157774]⟩,
    ⟨-8, 0, 3, 12,
      [[981, 6246], [1007, 6272], [890, 6155], [245, 63425], [747, 6012]],
      [152522, 157787]⟩,
    ⟨-8, 0, 4, 9,
      [[994, 6259], [851, 6116], [903, 6168], [734, 5999], [760, 6025]],
      [152535, 157800]⟩,
    ⟨-8, 0, 5, 11,
      [[1007, 6272], [864, 6129], [916, 6181], [747, 6012], [773, 6038]],
      [152548, 157813]⟩,
    ⟨-8, 0, 6, 8,
      [[1020, 6285], [877, 6142], [929, 6194], [786, 6051]],
      [786, 6051]⟩,
    ⟨-8, 0, 7, 10,
      [[1033, 6298], [890, 6155], [929, 6194], [799, 6064]],
      [304193, 309458]⟩,
    ⟨-8, 0, 8, 9,
      [[1046, 6311], [903, 6168], [916, 6181], [812, 6077]],
      [304167, 309432]⟩,
    ⟨-9, 0, 0, 13,
      [[4218, 9483], [168, 5433], [955, 6220], [825, 6090]],
      [152587, 157852]⟩,
    ⟨-9, 0, 1, 12,
      [[4231, 9496], [942, 6207], [968, 6233], [838, 6103]],
      [304232, 309497]⟩,
    ⟨-9, 0, 2, 11,
      [[4244, 9509], [4270, 9535], [955, 6220], [994, 6259], [851, 6116]],
      [152626, 157891]⟩,
    ⟨-9, 0, 3, 13,
      [[4257, 9522], [4283, 9548], [1007, 6272], [128, 63308], [864, 6129]],
      [152639, 157904]⟩,
    ⟨-9, 0, 4, 10,
      [[4270, 9535], [968, 6233], [1020, 6285], [851, 6116], [877, 6142]],
      [152652, 157917]⟩,
    ⟨-9, 0, 5, 12,
      [[4283, 9548], [981, 6246], [1033, 6298], [864, 6129], [890, 6155]],
      [152665, 157930]⟩,
    ⟨-9, 0, 6, 9,
      [[4296, 9561], [994, 6259], [1046, 6311], [903, 6168]],
      [903, 6168]⟩,
    ⟨-9, 0, 7, 11,
      [[4309, 9574], [1007, 6272], [1046, 6311], [916, 6181]],
      [304310, 309575]⟩,
    ⟨-9, 0, 8, 10,
      [[4322, 9587], [1020, 6285], [1033, 6298], [929, 6194]],
      [304284, 309549]⟩]⟩,
  ⟨2, -1, -1, 1, -1, [(-1, -1, 1), (1, -1, 1)], -1, -1, 1, 2, 1, -1, 1, 2,
   [⟨0, -2, 0, 22,
      [[4336, 9601, 80152, 85417], [54919, 60184, 130735, 136000], [20, 5285, 75836, 81101], [50668, 55933, 126484, 131749]],
      [151652, 156917, 227468, 232733]⟩,
    ⟨0, -2, 1, 21,
      [[4349, 9614, 80165, 85430], [7, 5272, 75823, 81088], [33, 5298, 75849, 81114], [50681, 55946, 126497, 131762]],
      [303297, 308562, 379113, 384378]⟩,
    ⟨0, -2, 2, 20,
      [[4362, 9627, 80178, 85443], [4388, 9653, 80204, 85469], [20, 5285, 75836, 81101], [59, 5324, 75875, 81140], [50694, 55959, 126510, 131775]],
      [459284, 464549, 535100, 540365]⟩,
    ⟨0, -2, 3, 14,
      [[4375, 9640, 80191, 85456], [4401, 9666, 80217, 85482], [72, 5337, 75888, 81153], [124, 5389, 75940, 81205], [50707, 55972, 126523, 131788]],
      [151756, 157021, 227572, 232837]⟩,
    ⟨0, -2, 4, 19,
      [[4388, 9653, 80204, 85469], [33, 5298, 75849, 81114], [85, 5350, 75901, 81166], [50694, 55959, 126510, 131775], [50720, 55985, 126536, 131801]],
      [151717, 156982, 227533, 232798]⟩,
    ⟨0, -2, 5, 15,
      [[4401, 9666, 80217, 85482], [46, 5311, 75862, 81127], [98, 5363, 75914, 81179], [50707, 55972, 126523, 131788], [50733, 55998, 126549, 131814]],
      [303310, 308575, 379126, 384391]⟩,
    ⟨0, -2, 6, 18,
      [[4414, 9679, 80230, 85495], [59, 5324, 75875, 81140], [111, 5376, 75927, 81192], [50746, 56011, 126562, 131827]],
      [151743, 157008, 227559, 232824]⟩,
    ⟨0, -2, 7, 16,
      [[4427, 9692, 80243, 85508], [72, 5337, 75888, 81153], [111, 5376, 75927, 81192], [50759, 56024, 126575, 131840]],
      [303336, 308601, 379152, 384417]⟩,
    ⟨0, -2, 8, 17,
      [[4440, 9705, 80256, 85521], [85, 5350, 75901, 81166], [98, 5363, 75914, 81179], [50772, 56037, 126588, 131853]],
      [303362, 308627, 379178, 384443]⟩,
    ⟨0, -1, 0, 13,
      [[1, 5266, 25279, 30544], [46, 5311, 75862, 81127], [137, 5402, 75953, 81218], [2, 1060, 6320, 76876]],
      [151769, 157034, 227585, 232850]⟩,
    ⟨0, -1, 1, 12,
      [[14, 5279, 25292, 30557], [124, 5389, 75940, 81205], [150, 5415, 75966, 81231], [15, 1073, 6333, 76889]],
      [303414, 308679, 379230, 384495]⟩,
    ⟨0, -1, 2, 11,
      [[27, 5292, 25305, 30570], [53, 5318, 25331, 30596], [137, 5402, 75953, 81218], [176, 5441, 75992, 81257], [28, 1086, 6346, 76902]],
      [454949, 460214, 480227, 485492]⟩,
    ⟨0, -1, 3, 5,
      [[40, 5305, 25318, 30583], [66, 5331, 25344, 30609], [189, 5454, 76005, 81270], [0, 1054, 2108, 26332], [41, 1099, 6359, 76915]],
      [151632, 152686, 153740, 177964]⟩,
    ⟨0, -1, 4, 10,
      [[53, 5318, 25331, 30596], [150, 5415, 75966, 81231], [202, 5467, 76018, 81283], [28, 1086, 6346, 76902], [54, 1112, 6372, 76928]],
      [151834, 157099, 227650, 232915]⟩,
    ⟨0, -1, 5, 6,
      [[66, 5331, 25344, 30609], [163, 5428, 75979, 81244], [215, 5480, 76031, 81296], [41, 1099, 6359, 76915], [67, 1125, 6385, 76941]],
      [303427, 308692, 379243, 384508]⟩,
    ⟨0, -1, 6, 9,
      [[79, 5344, 25357, 30622], [176, 5441, 75992, 81257], [228, 5493, 76044, 81309], [80, 1138, 6398, 76954]],
      [151860, 157125, 227676, 232941]⟩,
    ⟨0, -1, 7, 7,
      [[92, 5357, 25370, 30635], [189, 5454, 76005, 81270], [228, 5493, 76044, 81309], [93, 1151, 6411, 76967]],
      [303453, 308718, 379269, 384534]⟩,
    ⟨0, -1, 8, 8,
      [[105, 5370, 25383, 30648], [202, 5467, 76018, 81283], [215, 5480, 76031, 81296], [106, 1164, 6424, 76980]],
      [303479, 308744, 379295, 384560]⟩]⟩,
  ⟨2, 1, -1, 9, 0, [(0, -9, 1), (1, 1, 1)], 0, -9, 1, 9, 1, 1, 1, 9,
   [⟨2, -1, 0, 13,
      [[2, 5267, 26216, 31481], [4253, 9518, 30467, 35732], [21, 5286, 75837, 81102], [125, 5390, 75941, 81206]],
      [151653, 156918, 481112, 486377]⟩,
    ⟨2, -1, 1, 12,
      [[15, 5280, 26229, 31494], [8, 5273, 75824, 81089], [34, 5299, 75850, 81115], [138, 5403, 75954, 81219]],
      [303298, 308563, 481125, 486390]⟩,
    ⟨2, -1, 2, 11,
      [[28, 5293, 26242, 31507], [54, 5319, 26268, 31533], [21, 5286, 75837, 81102], [60, 5325, 75876, 81141], [151, 5416, 75967, 81232]],
      [454950, 460215, 632770, 638035]⟩,
    ⟨2, -1, 3, 6,
      [[41, 5306, 26255, 31520], [67, 5332, 26281, 31546], [73, 5338, 75889, 81154], [120, 1178, 6438, 76994], [164, 5429, 75980, 81245]],
      [606569, 611834, 632783, 638048]⟩,
    ⟨2, -1, 4, 11,
      [[54, 5319, 26268, 31533], [34, 5299, 75850, 81115], [86, 5351, 75902, 81167], [151, 5416, 75967, 81232], [177, 5442, 75993, 81258]],
      [606582, 611847, 632796, 638061]⟩,
    ⟨2, -1, 5, 7,
      [[67, 5332, 26281, 31546], [47, 5312, 75863, 81128], [99, 5364, 75915, 81180], [164, 5429, 75980, 81245], [190, 5455, 76006, 81271]],
      [606595, 611860, 632809, 638074]⟩,
    ⟨2, -1, 6, 10,
      [[80, 5345, 26294, 31559], [60, 5325, 75876, 81141], [112, 5377, 75928, 81193], [203, 5468, 76019, 81284]],
      [454976, 460241, 481190, 486455]⟩,
    ⟨2, -1, 7, 8,
      [[93, 5358, 26307, 31572], [73, 5338, 75889, 81154], [112, 5377, 75928, 81193], [216, 5481, 76032, 81297]],
      [454989, 460254, 481203, 486468]⟩,
    ⟨2, -1, 8, 9,
      [[106, 5371, 26320, 31585], [86, 5351, 75902, 81167], [99, 5364, 75915, 81180], [229, 5494, 76045, 81310]],
      [455002, 460267, 481216, 486481]⟩,
    ⟨3, -1, 0, 14,
      [[8, 5273, 75824, 81089], [4259, 9524, 80075, 85340], [138, 5403, 75954, 81219], [242, 5507, 76058, 81323]],
      [454904, 460169, 530720, 535985]⟩,
    ⟨3, -1, 1, 13,
      [[21, 5286, 75837, 81102], [125, 5390, 75941, 81206], [151, 5416, 75967, 81232], [255, 5520, 76071, 81336]],
      [454917, 460182, 530733, 535998]⟩,
    ⟨3, -1, 2, 12,
      [[34, 5299, 75850, 81115], [60, 5325, 75876, 81141], [138, 5403, 75954, 81219], [177, 5442, 75993, 81258], [268, 5533, 76084, 81349]],
      [606562, 611827, 682378, 687643]⟩,
    ⟨3, -1, 3, 7,
      [[47, 5312, 75863, 81128], [73, 5338, 75889, 81154], [190, 5455, 76006, 81271], [237, 1295, 6555, 77111], [281, 5546, 76097, 81362]],
      [606575, 611840, 682391, 687656]⟩,
    ⟨3, -1, 4, 12,
      [[60, 5325, 75876, 81141], [151, 5416, 75967, 81232], [203, 5468, 76019, 81284], [268, 5533, 76084, 81349], [294, 5559, 76110, 81375]],
      [606588, 611853, 682404, 687669]⟩,
    ⟨3, -1, 5, 8,
      [[73, 5338, 75889, 81154], [164, 5429, 75980, 81245], [216, 5481, 76032, 81297], [281, 5546, 76097, 81362], [307, 5572, 76123, 81388]],
      [606601, 611866, 682417, 687682]⟩,
    ⟨3, -1, 6, 11,
      [[86, 5351, 75902, 81167], [177, 5442, 75993, 81258], [229, 5494, 76045, 81310], [320, 5585, 76136, 81401]],
      [454982, 460247, 530798, 536063]⟩,
    ⟨3, -1, 7, 9,
      [[99, 5364, 75915, 81180], [190, 5455, 76006, 81271], [229, 5494, 76045, 81310], [333, 5598, 76149, 81414]],
      [454995, 460260, 530811, 536076]⟩,
    ⟨3, -1, 8, 10,
      [[112, 5377, 75928, 81193], [203, 5468, 76019, 81284], [216, 5481, 76032, 81297], [346, 5611, 76162, 81427]],
      [455008, 460273, 530824, 536089]⟩,
    ⟨4, -1, 0, 15,
      [[125, 5390, 75941, 81206], [4376, 9641, 80192, 85457], [255, 5520, 76071, 81336], [359, 5624, 76175, 81440]],
      [455021, 460286, 530837, 536102]⟩,
    ⟨4, -1, 1, 14,
      [[138, 5403, 75954, 81219], [242, 5507, 76058, 81323], [268, 5533, 76084, 81349], [372, 5637, 76188, 81453]],
      [455034, 460299, 530850, 536115]⟩,
    ⟨4, -1, 2, 13,
      [[151, 5416, 75967, 81232], [177, 5442, 75993, 81258], [255, 5520, 76071, 81336], [294, 5559, 76110, 81375], [385, 5650, 76201, 81466]],
      [606679, 611944, 682495, 687760]⟩,
    ⟨4, -1, 3, 8,
      [[164, 5429, 75980, 81245], [190, 5455, 76006, 81271], [307, 5572, 76123, 81388], [354, 1412, 6672, 77228], [398, 5663, 76214, 81479]],
      [606692, 611957, 682508, 687773]⟩,
    ⟨4, -1, 4, 13,
      [[177, 5442, 75993, 81258], [268, 5533, 76084, 81349], [320, 5585, 76136, 81401], [385, 5650, 76201, 81466], [411, 5676, 76227, 81492]],
      [606705, 611970, 682521, 687786]⟩,
    ⟨4, -1, 5, 9,
      [[190, 5455, 76006, 81271], [281, 5546, 76097, 81362], [333, 5598, 76149, 81414], [398, 5663, 76214, 81479], [424, 5689, 76240, 81505]],
      [606718, 611983, 682534, 687799]⟩,
    ⟨4, -1, 6, 12,
      [[203, 5468, 76019, 81284], [294, 5559, 76110, 81375], [346, 5611, 76162, 81427], [437, 5702, 76253, 81518]],
      [455099, 460364, 530915, 536180]⟩,
    ⟨4, -1, 7, 10,
      [[216, 5481, 76032, 81297], [307, 5572, 76123, 81388], [346, 5611, 76162, 81427], [450, 5715, 76266, 81531]],
      [455112, 460377, 530928, 536193]⟩,
    ⟨4, -1, 8, 11,
      [[229, 5494, 76045, 81310], [320, 5585, 76136, 81401], [333, 5598, 76149, 81414], [463, 5728, 76279, 81544]],
      [455125, 460390, 530941, 536206]⟩,
    ⟨5, -1, 0, 16,
      [[242, 5507, 76058, 81323], [4493, 9758, 80309, 85574], [372, 5637, 76188, 81453], [476, 5741, 76292, 81557]],
      [455138, 460403, 530954, 536219]⟩,
    ⟨5, -1, 1, 15,
      [[255, 5520, 76071, 81336], [359, 5624, 76175, 81440], [385, 5650, 76201, 81466], [489, 5754, 76305, 81570]],
      [455151, 460416, 530967, 536232]⟩,
    ⟨5, -1, 2, 14,
      [[268, 5533, 76084, 81349], [294, 5559, 76110, 81375], [372, 5637, 76188, 81453], [411, 5676, 76227, 81492], [502, 5767, 76318, 81583]],
      [606796, 612061, 682612, 687877]⟩,
    ⟨5, -1, 3, 9,
      [[281, 5546, 76097, 81362], [307, 5572, 76123, 81388], [424, 5689, 76240, 81505], [471, 1529, 6789, 77345], [515, 5780, 76331, 81596]],
      [606809, 612074, 682625, 687890]⟩,
    ⟨5, -1, 4, 14,
      [[294, 5559, 76110, 81375], [385, 5650, 76201, 81466], [437, 5702, 76253, 81518], [502, 5767, 76318, 81583], [528, 5793, 76344, 81609]],
      [606822, 612087, 682638, 687903]⟩,
    ⟨5, -1, 5, 10,
      [[307, 5572, 76123, 81388], [398, 5663, 76214, 81479], [450, 5715, 76266, 81531], [515, 5780, 76331, 81596], [541, 5806, 76357, 81622]],
      [606835, 612100, 682651, 687916]⟩,
    ⟨5, -1, 6, 13,
      [[320, 5585, 76136, 81401], [411, 5676, 76227, 81492], [463, 5728, 76279, 81544], [554, 5819, 76370, 81635]],
      [455216, 460481, 531032, 536297]⟩,
    ⟨5, -1, 7, 11,
      [[333, 5598, 76149, 81414], [424, 5689, 76240, 81505], [463, 5728, 76279, 81544], [567, 5832, 76383, 81648]],
      [455229, 460494, 531045, 536310]⟩,
    ⟨5, -1, 8, 12,
      [[346, 5611, 76162, 81427], [437, 5702, 76253, 81518], [450, 5715, 76266, 81531], [580, 5845, 76396, 81661]],
      [455242, 460507, 531058, 536323]⟩,
    ⟨6, -1, 0, 17,
      [[359, 5624, 76175, 81440], [4610, 9875, 80426, 85691], [489, 5754, 76305, 81570], [593, 5858, 76409, 81674]],
      [455255, 460520, 531071, 536336]⟩,
    ⟨6, -1, 1, 16,
      [[372, 5637, 76188, 81453], [476, 5741, 76292, 81557], [502, 5767, 76318, 81583], [606, 5871, 76422, 81687]],
      [455268, 460533, 531084, 536349]⟩,
    ⟨6, -1, 2, 15,
      [[385, 5650, 76201, 81466], [411, 5676, 76227, 81492], [489, 5754, 76305, 81570], [528, 5793, 76344, 81609], [619, 5884, 76435, 81700]],
      [606913, 612178, 682729, 687994]⟩,
    ⟨6, -1, 3, 10,
      [[398, 5663, 76214, 81479], [424, 5689, 76240, 81505], [541, 5806, 76357, 81622], [588, 1646, 6906, 77462], [632, 5897, 76448, 81713]],
      [606926, 612191, 682742, 688007]⟩,
    ⟨6, -1, 4, 15,
      [[411, 5676, 76227, 81492], [502, 5767, 76318, 81583], [554, 5819, 76370, 81635], [619, 5884, 76435, 81700], [645, 5910, 76461, 81726]],
      [606939, 612204, 682755, 688020]⟩,
    ⟨6, -1, 5, 11,
      [[424, 5689, 76240, 81505], [515, 5780, 76331, 81596], [567, 5832, 76383, 81648], [632, 5897, 76448, 81713], [658, 5923, 76474, 81739]],
      [606952, 612217, 682768, 688033]⟩,
    ⟨6, -1, 6, 14,
      [[437, 5702, 76253, 81518], [528, 5793, 76344, 81609], [580, 5845, 76396, 81661], [671, 5936, 76487, 81752]],
      [455333, 460598, 531149, 536414]⟩,
    ⟨6, -1, 7, 12,
      [[450, 5715, 76266, 81531], [541, 5806, 76357, 81622], [580, 5845, 76396, 81661], [684, 5949, 76500, 81765]],
      [455346, 460611, 531162, 536427]⟩,
    ⟨6, -1, 8, 13,
      [[463, 5728, 76279, 81544], [554, 5819, 76370, 81635], [567, 5832, 76383, 81648], [697, 5962, 76513, 81778]],
      [455359, 460624, 531175, 536440]⟩,
    ⟨7, -1, 0, 18,
      [[476, 5741, 76292, 81557], [4727, 9992, 80543, 85808], [606, 5871, 76422, 81687], [710, 5975, 76526, 81791]],
      [455372, 460637, 531188, 536453]⟩,
    ⟨7, -1, 1, 17,
      [[489, 5754, 76305, 81570], [593, 5858, 76409, 81674], [619, 5884, 76435, 81700], [723, 5988, 76539, 81804]],
      [455385, 460650, 531201, 536466]⟩,
    ⟨7, -1, 2, 16,
      [[502, 5767, 76318, 81583], [528, 5793, 76344, 81609], [606, 5871, 76422, 81687], [645, 5910, 76461, 81726], [736, 6001, 76552, 81817]],
      [607030, 612295, 682846, 688111]⟩,
    ⟨7, -1, 3, 11,
      [[515, 5780, 76331, 81596], [541, 5806, 76357, 81622], [658, 5923, 76474, 81739], [705, 1763, 7023, 77579], [749, 6014, 76565, 81830]],
      [607043, 612308, 682859, 688124]⟩,
    ⟨7, -1, 4, 16,
      [[528, 5793, 76344, 81609], [619, 5884, 76435, 81700], [671, 5936, 76487, 81752], [736, 6001, 76552, 81817], [762, 6027, 76578, 81843]],
      [607056, 612321, 682872, 688137]⟩,
    ⟨7, -1, 5, 12,
      [[541, 5806, 76357, 81622], [632, 5897, 76448, 81713], [684, 5949, 76500, 81765], [749, 6014, 76565, 81830], [775, 6040, 76591, 81856]],
      [607069, 612334, 682885, 688150]⟩,
    ⟨7, -1, 6, 15,
      [[554, 5819, 76370, 81635], [645, 5910, 76461, 81726], [697, 5962, 76513, 81778], [788, 6053, 76604, 81869]],
      [455450, 460715, 531266, 536531]⟩,
    ⟨7, -1, 7, 13,
      [[567, 5832, 76383, 81648], [658, 5923, 76474, 81739], [697, 5962, 76513, 81778], [801, 6066, 76617, 81882]],
      [455463, 460728, 531279, 536544]⟩,
    ⟨7, -1, 8, 14,
      [[580, 5845, 76396, 81661], [671, 5936, 76487, 81752], [684, 5949, 76500, 81765], [814, 6079, 76630, 81895]],
      [455476, 460741, 531292, 536557]⟩,
    ⟨8, -1, 0, 19,
      [[593, 5858, 76409, 81674], [4844, 10109, 80660, 85925], [723, 5988, 76539, 81804], [827, 6092, 76643, 81908]],
      [455489, 460754, 531305, 536570]⟩,
    ⟨8, -1, 1, 18,
      [[606, 5871, 76422, 81687], [710, 5975, 76526, 81791], [736, 6001, 76552, 81817], [840, 6105, 76656, 81921]],
      [455502, 460767, 531318, 536583]⟩,
    ⟨8, -1, 2, 17,
      [[619, 5884, 76435, 81700], [645, 5910, 76461, 81726], [723, 5988, 76539, 81804], [762, 6027, 76578, 81843], [853, 6118, 76669, 81934]],
      [607147, 612412, 682963, 688228]⟩,
    ⟨8, -1, 3, 12,
      [[632, 5897, 76448, 81713], [658, 5923, 76474, 81739], [775, 6040, 76591, 81856], [822, 1880, 7140, 77696], [866, 6131, 76682, 81947]],
      [607160, 612425, 682976, 688241]⟩,
    ⟨8, -1, 4, 17,
      [[645, 5910, 76461, 81726], [736, 6001, 76552, 81817], [788, 6053, 76604, 81869], [853, 6118, 76669, 81934], [879, 6144, 76695, 81960]],
      [607173, 612438, 682989, 688254]⟩,
    ⟨8, -1, 5, 13,
      [[658, 5923, 76474, 81739], [749, 6014, 76565, 81830], [801, 6066, 76617, 81882], [866, 6131, 76682, 81947], [892, 6157, 76708, 81973]],
      [607186, 612451, 683002, 688267]⟩,
    ⟨8, -1, 6, 16,
      [[671, 5936, 76487, 81752], [762, 6027, 76578, 81843], [814, 6079, 76630, 81895], [905, 6170, 76721, 81986]],
      [455567, 460832, 531383, 536648]⟩,
    ⟨8, -1, 7, 14,
      [[684, 5949, 76500, 81765], [775, 6040, 76591, 81856], [814, 6079, 76630, 81895], [918, 6183, 76734, 81999]],
      [455580, 460845, 531396, 536661]⟩,
    ⟨8, -1, 8, 15,
      [[697, 5962, 76513, 81778], [788, 6053, 76604, 81869], [801, 6066, 76617, 81882], [931, 6196, 76747, 82012]],
      [455593, 460858, 531409, 536674]⟩,
    ⟨9, -1, 0, 20,
      [[710, 5975, 76526, 81791], [4961, 10226, 80777, 86042], [840, 6105, 76656, 81921], [944, 6209, 76760, 82025]],
      [455606, 460871, 531422, 536687]⟩,
    ⟨9, -1, 1, 19,
      [[723, 5988, 76539, 81804], [827, 6092, 76643, 81908], [853, 6118, 76669, 81934], [957, 6222, 76773, 82038]],
      [455619, 460884, 531435, 536700]⟩,
    ⟨9, -1, 2, 18,
      [[736, 6001, 76552, 81817], [762, 6027, 76578, 81843], [840, 6105, 76656, 81921], [879, 6144, 76695, 81960], [970, 6235, 76786, 82051]],
      [607264, 612529, 683080, 688345]⟩,
    ⟨9, -1, 3, 13,
      [[749, 6014, 76565, 81830], [775, 6040, 76591, 81856], [892, 6157, 76708, 81973], [939, 1997, 7257, 77813], [983, 6248, 76799, 82064]],
      [607277, 612542, 683093, 688358]⟩,
    ⟨9, -1, 4, 18,
      [[762, 6027, 76578, 81843], [853, 6118, 76669, 81934], [905, 6170, 76721, 81986], [970, 6235, 76786, 82051], [996, 6261, 76812, 82077]],
      [607290, 612555, 683106, 688371]⟩,
    ⟨9, -1, 5, 14,
      [[775, 6040, 76591, 81856], [866, 6131, 76682, 81947], [918, 6183, 76734, 81999], [983, 6248, 76799, 82064], [1009, 6274, 76825, 82090]],
      [607303, 612568, 683119, 688384]⟩,
    ⟨9, -1, 6, 17,
      [[788, 6053, 76604, 81869], [879, 6144, 76695, 81960], [931, 6196, 76747, 82012], [1022, 6287, 76838, 82103]],
      [455684, 460949, 531500, 536765]⟩,
    ⟨9, -1, 7, 15,
      [[801, 6066, 76617, 81882], [892, 6157, 76708, 81973], [931, 6196, 76747, 82012], [1035, 6300, 76851, 82116]],
      [455697, 460962, 531513, 536778]⟩,
    ⟨9, -1, 8, 16,
      [[814, 6079, 76630, 81895], [905, 6170, 76721, 81986], [918, 6183, 76734, 81999], [1048, 6313, 76864, 82129]],
      [455710, 460975, 531526, 536791]⟩,
    ⟨10, -1, 0, 21,
      [[827, 6092, 76643, 81908], [5078, 10343, 80894, 86159], [957, 6222, 76773, 82038], [50552, 55817, 126368, 131633]],
      [455723, 460988, 531539, 536804]⟩,
    ⟨10, -1, 1, 20,
      [[840, 6105, 76656, 81921], [944, 6209, 76760, 82025], [970, 6235, 76786, 82051], [50565, 55830, 126381, 131646]],
      [455736, 461001, 531552, 536817]⟩,
    ⟨10, -1, 2, 19,
      [[853, 6118, 76669, 81934], [879, 6144, 76695, 81960], [957, 6222, 76773, 82038], [996, 6261, 76812, 82077], [50578, 55843, 126394, 131659]],
      [607381, 612646, 683197, 688462]⟩,
    ⟨10, -1, 3, 14,
      [[866, 6131, 76682, 81947], [892, 6157, 76708, 81973], [1009, 6274, 76825, 82090], [4215, 51605, 10533, 127421], [50591, 55856, 126407, 131672]],
      [607394, 612659, 683210, 688475]⟩,
    ⟨10, -1, 4, 19,
      [[879, 6144, 76695, 81960], [970, 6235, 76786, 82051], [1022, 6287, 76838, 82103], [50578, 55843, 126394, 131659], [50604, 55869, 126420, 131685]],
      [607407, 612672, 683223, 688488]⟩,
    ⟨10, -1, 5, 15,
      [[892, 6157, 76708, 81973], [983, 6248, 76799, 82064], [1035, 6300, 76851, 82116], [50591, 55856, 126407, 131672], [50617, 55882, 126433, 131698]],
      [607420, 612685, 683236, 688501]⟩,
    ⟨10, -1, 6, 18,
      [[905, 6170, 76721, 81986], [996, 6261, 76812, 82077], [1048, 6313, 76864, 82129], [50630, 55895, 126446, 131711]],
      [455801, 461066, 531617, 536882]⟩,
    ⟨10, -1, 7, 16,
      [[918, 6183, 76734, 81999], [1009, 6274, 76825, 82090], [1048, 6313, 76864, 82129], [50643, 55908, 126459, 131724]],
      [455814, 461079, 531630, 536895]⟩,
    ⟨10, -1, 8, 17,
      [[931, 6196, 76747, 82012], [1022, 6287, 76838, 82103], [1035, 6300, 76851, 82116], [50656, 55921, 126472, 131737]],
      [455827, 461092, 531643, 536908]⟩]⟩,
  ⟨2, 9, 0, 1, 1, [(1, -1, 1), (0, 9, 1)], 1, -1, 1, 9, 0, 9, 1, 9,
   [⟨2, 1, 0, 6,
      [[4, 1998, 6322, 77814], [159, 5424, 25437, 30702], [22, 5287, 75838, 81103], [126, 5391, 75942, 81207]],
      [454900, 456894, 461218, 532710]⟩,
    ⟨2, 1, 1, 7,
      [[17, 2011, 6335, 77827], [9, 5274, 75825, 81090], [35, 5300, 75851, 81116], [139, 5404, 75955, 81220]],
      [454913, 456907, 461231, 532723]⟩,
    ⟨2, 1, 2, 8,
      [[30, 2024, 6348, 77840], [56, 2050, 6374, 77866], [22, 5287, 75838, 81103], [61, 5326, 75877, 81142], [152, 5417, 75968, 81233]],
      [606558, 608552, 612876, 684368]⟩,
    ⟨2, 1, 3, 13,
      [[43, 2037, 6361, 77853], [69, 2063, 6387, 77879], [74, 5339, 75890, 81155], [4216, 52542, 10534, 128358], [165, 5430, 75981, 81246]],
      [454965, 608565, 461283, 684381]⟩,
    ⟨2, 1, 4, 9,
      [[56, 2050, 6374, 77866], [35, 5300, 75851, 81116], [87, 5352, 75903, 81168], [152, 5417, 75968, 81233], [178, 5443, 75994, 81259]],
      [606584, 608578, 612902, 684394]⟩,
    ⟨2, 1, 5, 13,
      [[69, 2063, 6387, 77879], [48, 5313, 75864, 81129], [100, 5365, 75916, 81181], [165, 5430, 75981, 81246], [191, 5456, 76007, 81272]],
      [606597, 608591, 612915, 684407]⟩,
    ⟨2, 1, 6, 10,
      [[82, 2076, 6400, 77892], [61, 5326, 75877, 81142], [113, 5378, 75929, 81194], [204, 5469, 76020, 81285]],
      [454978, 456972, 461296, 532788]⟩,
    ⟨2, 1, 7, 12,
      [[95, 2089, 6413, 77905], [74, 5339, 75890, 81155], [113, 5378, 75929, 81194], [217, 5482, 76033, 81298]],
      [454991, 456985, 461309, 532801]⟩,
    ⟨2, 1, 8, 11,
      [[108, 2102, 6426, 77918], [87, 5352, 75903, 81168], [100, 5365, 75916, 81181], [230, 5495, 76046, 81311]],
      [455004, 456998, 461322, 532814]⟩,
    ⟨3, 1, 0, 7,
      [[9, 5274, 75825, 81090], [276, 5541, 25554, 30819], [139, 5404, 75955, 81220], [243, 5508, 76059, 81324]],
      [454905, 460170, 530721, 535986]⟩,
    ⟨3, 1, 1, 8,
      [[22, 5287, 75838, 81103], [126, 5391, 75942, 81207], [152, 5417, 75968, 81233], [256, 5521, 76072, 81337]],
      [454918, 460183, 530734, 535999]⟩,
    ⟨3, 1, 2, 9,
      [[35, 5300, 75851, 81116], [61, 5326, 75877, 81142], [139, 5404, 75955, 81220], [178, 5443, 75994, 81259], [269, 5534, 76085, 81350]],
      [606563, 611828, 682379, 687644]⟩,
    ⟨3, 1, 3, 14,
      [[48, 5313, 75864, 81129], [74, 5339, 75890, 81155], [191, 5456, 76007, 81272], [50553, 55818, 126369, 131634], [282, 5547, 76098, 81363]],
      [606576, 611841, 682392, 687657]⟩,
    ⟨3, 1, 4, 10,
      [[61, 5326, 75877, 81142], [152, 5417, 75968, 81233], [204, 5469, 76020, 81285], [269, 5534, 76085, 81350], [295, 5560, 76111, 81376]],
      [606589, 611854, 682405, 687670]⟩,
    ⟨3, 1, 5, 14,
      [[74, 5339, 75890, 81155], [165, 5430, 75981, 81246], [217, 5482, 76033, 81298], [282, 5547, 76098, 81363], [308, 5573, 76124, 81389]],
      [606602, 611867, 682418, 687683]⟩,
    ⟨3, 1, 6, 11,
      [[87, 5352, 75903, 81168], [178, 5443, 75994, 81259], [230, 5495, 76046, 81311], [321, 5586, 76137, 81402]],
      [454983, 460248, 530799, 536064]⟩,
    ⟨3, 1, 7, 13,
      [[100, 5365, 75916, 81181], [191, 5456, 76007, 81272], [230, 5495, 76046, 81311], [334, 5599, 76150, 81415]],
      [454996, 460261, 530812, 536077]⟩,
    ⟨3, 1, 8, 12,
      [[113, 5378, 75929, 81194], [204, 5469, 76020, 81285], [217, 5482, 76033, 81298], [347, 5612, 76163, 81428]],
      [455009, 460274, 530825, 536090]⟩,
    ⟨4, 1, 0, 8,
      [[126, 5391, 75942, 81207], [393, 5658, 25671, 30936], [256, 5521, 76072, 81337], [360, 5625, 76176, 81441]],
      [455022, 460287, 530838, 536103]⟩,
    ⟨4, 1, 1, 9,
      [[139, 5404, 75955, 81220], [243, 5508, 76059, 81324], [269, 5534, 76085, 81350], [373, 5638, 76189, 81454]],
      [455035, 460300, 530851, 536116]⟩,
    ⟨4, 1, 2, 10,
      [[152, 5417, 75968, 81233], [178, 5443, 75994, 81259], [256, 5521, 76072, 81337], [295, 5560, 76111, 81376], [386, 5651, 76202, 81467]],
      [606680, 611945, 682496, 687761]⟩,
    ⟨4, 1, 3, 15,
      [[165, 5430, 75981, 81246], [191, 5456, 76007, 81272], [308, 5573, 76124, 81389], [50670, 55935, 126486, 131751], [399, 5664, 76215, 81480]],
      [606693, 611958, 682509, 687774]⟩,
    ⟨4, 1, 4, 11,
      [[178, 5443, 75994, 81259], [269, 5534, 76085, 81350], [321, 5586, 76137, 81402], [386, 5651, 76202, 81467], [412, 5677, 76228, 81493]],
      [606706, 611971, 682522, 687787]⟩,
    ⟨4, 1, 5, 15,
      [[191, 5456, 76007, 81272], [282, 5547, 76098, 81363], [334, 5599, 76150, 81415], [399, 5664, 76215, 81480], [425, 5690, 76241, 81506]],
      [606719, 611984, 682535, 687800]⟩,
    ⟨4, 1, 6, 12,
      [[204, 5469, 76020, 81285], [295, 5560, 76111, 81376], [347, 5612, 76163, 81428], [438, 5703, 76254, 81519]],
      [455100, 460365, 530916, 536181]⟩,
    ⟨4, 1, 7, 14,
      [[217, 5482, 76033, 81298], [308, 5573, 76124, 81389], [347, 5612, 76163, 81428], [451, 5716, 76267, 81532]],
      [455113, 460378, 530929, 536194]⟩,
    ⟨4, 1, 8, 13,
      [[230, 5495, 76046, 81311], [321, 5586, 76137, 81402], [334, 5599, 76150, 81415], [464, 5729, 76280, 81545]],
      [455126, 460391, 530942, 536207]⟩,
    ⟨5, 1, 0, 9,
      [[243, 5508, 76059, 81324], [510, 5775, 25788, 31053], [373, 5638, 76189, 81454], [477, 5742, 76293, 81558]],
      [455139, 460404, 530955, 536220]⟩,
    ⟨5, 1, 1, 10,
      [[256, 5521, 76072, 81337], [360, 5625, 76176, 81441], [386, 5651, 76202, 81467], [490, 5755, 76306, 81571]],
      [455152, 460417, 530968, 536233]⟩,
    ⟨5, 1, 2, 11,
      [[269, 5534, 76085, 81350], [295, 5560, 76111, 81376], [373, 5638, 76189, 81454], [412, 5677, 76228, 81493], [503, 5768, 76319, 81584]],
      [606797, 612062, 682613, 687878]⟩,
    ⟨5, 1, 3, 16,
      [[282, 5547, 76098, 81363], [308, 5573, 76124, 81389], [425, 5690, 76241, 81506], [50787, 56052, 126603, 131868], [516, 5781, 76332, 81597]],
      [606810, 612075, 682626, 687891]⟩,
    ⟨5, 1, 4, 12,
      [[295, 5560, 76111, 81376], [386, 5651, 76202, 81467], [438, 5703, 76254, 81519], [503, 5768, 76319, 81584], [529, 5794, 76345, 81610]],
      [606823, 612088, 682639, 687904]⟩,
    ⟨5, 1, 5, 16,
      [[308, 5573, 76124, 81389], [399, 5664, 76215, 81480], [451, 5716, 76267, 81532], [516, 5781, 76332, 81597], [542, 5807, 76358, 81623]],
      [606836, 612101, 682652, 687917]⟩,
    ⟨5, 1, 6, 13,
      [[321, 5586, 76137, 81402], [412, 5677, 76228, 81493], [464, 5729, 76280, 81545], [555, 5820, 76371, 81636]],
      [455217, 460482, 531033, 536298]⟩,
    ⟨5, 1, 7, 15,
      [[334, 5599, 76150, 81415], [425, 5690, 76241, 81506], [464, 5729, 76280, 81545], [568, 5833, 76384, 81649]],
      [455230, 460495, 531046, 536311]⟩,
    ⟨5, 1, 8, 14,
      [[347, 5612, 76163, 81428], [438, 5703, 76254, 81519], [451, 5716, 76267, 81532], [581, 5846, 76397, 81662]],
      [455243, 460508, 531059, 536324]⟩,
    ⟨6, 1, 0, 10,
      [[360, 5625, 76176, 81441], [627, 5892, 25905, 31170], [490, 5755, 76306, 81571], [594, 5859, 76410, 81675]],
      [455256, 460521, 531072, 536337]⟩,
    ⟨6, 1, 1, 11,
      [[373, 5638, 76189, 81454], [477, 5742, 76293, 81558], [503, 5768, 76319, 81584], [607, 5872, 76423, 81688]],
      [455269, 460534, 531085, 536350]⟩,
    ⟨6, 1, 2, 12,
      [[386, 5651, 76202, 81467], [412, 5677, 76228, 81493], [490, 5755, 76306, 81571], [529, 5794, 76345, 81610], [620, 5885, 76436, 81701]],
      [606914, 612179, 682730, 687995]⟩,
    ⟨6, 1, 3, 17,
      [[399, 5664, 76215, 81480], [425, 5690, 76241, 81506], [542, 5807, 76358, 81623], [50904, 56169, 126720, 131985], [633, 5898, 76449, 81714]],
      [606927, 612192, 682743, 688008]⟩,
    ⟨6, 1, 4, 13,
      [[412, 5677, 76228, 81493], [503, 5768, 76319, 81584], [555, 5820, 76371, 81636], [620, 5885, 76436, 81701], [646, 5911, 76462, 81727]],
      [606940, 612205, 682756, 688021]⟩,
    ⟨6, 1, 5, 17,
      [[425, 5690, 76241, 81506], [516, 5781, 76332, 81597], [568, 5833, 76384, 81649], [633, 5898, 76449, 81714], [659, 5924, 76475, 81740]],
      [606953, 612218, 682769, 688034]⟩,
    ⟨6, 1, 6, 14,
      [[438, 5703, 76254, 81519], [529, 5794, 76345, 81610], [581, 5846, 76397, 81662], [672, 5937, 76488, 81753]],
      [455334, 460599, 531150, 536415]⟩,
    ⟨6, 1, 7, 16,
      [[451, 5716, 76267, 81532], [542, 5807, 76358, 81623], [581, 5846, 76397, 81662], [685, 5950, 76501, 81766]],
      [455347, 460612, 531163, 536428]⟩,
    ⟨6, 1, 8, 15,
      [[464, 5729, 76280, 81545], [555, 5820, 76371, 81636], [568, 5833, 76384, 81649], [698, 5963, 76514, 81779]],
      [455360, 460625, 531176, 536441]⟩,
    ⟨7, 1, 0, 11,
      [[477, 5742, 76293, 81558], [744, 6009, 26022, 31287], [607, 5872, 76423, 81688], [711, 5976, 76527, 81792]],
      [455373, 460638, 531189, 536454]⟩,
    ⟨7, 1, 1, 12,
      [[490, 5755, 76306, 81571], [594, 5859, 76410, 81675], [620, 5885, 76436, 81701], [724, 5989, 76540, 81805]],
      [455386, 460651, 531202, 536467]⟩,
    ⟨7, 1, 2, 13,
      [[503, 5768, 76319, 81584], [529, 5794, 76345, 81610], [607, 5872, 76423, 81688], [646, 5911, 76462, 81727], [737, 6002, 76553, 81818]],
      [607031, 612296, 682847, 688112]⟩,
    ⟨7, 1, 3, 18,
      [[516, 5781, 76332, 81597], [542, 5807, 76358, 81623], [659, 5924, 76475, 81740], [51021, 56286, 126837, 132102], [750, 6015, 76566, 81831]],
      [607044, 612309, 682860, 688125]⟩,
    ⟨7, 1, 4, 14,
      [[529, 5794, 76345, 81610], [620, 5885, 76436, 81701], [672, 5937, 76488, 81753], [737, 6002, 76553, 81818], [763, 6028, 76579, 81844]],
      [607057, 612322, 682873, 688138]⟩,
    ⟨7, 1, 5, 18,
      [[542, 5807, 76358, 81623], [633, 5898, 76449, 81714], [685, 5950, 76501, 81766], [750, 6015, 76566, 81831], [776, 6041, 76592, 81857]],
      [607070, 612335, 682886, 688151]⟩,
    ⟨7, 1, 6, 15,
      [[555, 5820, 76371, 81636], [646, 5911, 76462, 81727], [698, 5963, 76514, 81779], [789, 6054, 76605, 81870]],
      [455451, 460716, 531267, 536532]⟩,
    ⟨7, 1, 7, 17,
      [[568, 5833, 76384, 81649], [659, 5924, 76475, 81740], [698, 5963, 76514, 81779], [802, 6067, 76618, 81883]],
      [455464, 460729, 531280, 536545]⟩,
    ⟨7, 1, 8, 16,
      [[581, 5846, 76397, 81662], [672, 5937, 76488, 81753], [685, 5950, 76501, 81766], [815, 6080, 76631, 81896]],
      [455477, 460742, 531293, 536558]⟩,
    ⟨8, 1, 0, 12,
      [[594, 5859, 76410, 81675], [861, 6126, 26139, 31404], [724, 5989, 76540, 81805], [828, 6093, 76644, 81909]],
      [455490, 460755, 531306, 536571]⟩,
    ⟨8, 1, 1, 13,
      [[607, 5872, 76423, 81688], [711, 5976, 76527, 81792], [737, 6002, 76553, 81818], [841, 6106, 76657, 81922]],
      [455503, 460768, 531319, 536584]⟩,
    ⟨8, 1, 2, 14,
      [[620, 5885, 76436, 81701], [646, 5911, 76462, 81727], [724, 5989, 76540, 81805], [763, 6028, 76579, 81844], [854, 6119, 76670, 81935]],
      [607148, 612413, 682964, 688229]⟩,
    ⟨8, 1, 3, 19,
      [[633, 5898, 76449, 81714], [659, 5924, 76475, 81740], [776, 6041, 76592, 81857], [51138, 56403, 126954, 132219], [867, 6132, 76683, 81948]],
      [607161, 612426, 682977, 688242]⟩,
    ⟨8, 1, 4, 15,
      [[646, 5911, 76462, 81727], [737, 6002, 76553, 81818], [789, 6054, 76605, 81870], [854, 6119, 76670, 81935], [880, 6145, 76696, 81961]],
      [607174, 612439, 682990, 688255]⟩,
    ⟨8, 1, 5, 19,
      [[659, 5924, 76475, 81740], [750, 6015, 76566, 81831], [802, 6067, 76618, 81883], [867, 6132, 76683, 81948], [893, 6158, 76709, 81974]],
      [607187, 612452, 683003, 688268]⟩,
    ⟨8, 1, 6, 16,
      [[672, 5937, 76488, 81753], [763, 6028, 76579, 81844], [815, 6080, 76631, 81896], [906, 6171, 76722, 81987]],
      [455568, 460833, 531384, 536649]⟩,
    ⟨8, 1, 7, 18,
      [[685, 5950, 76501, 81766], [776, 6041, 76592, 81857], [815, 6080, 76631, 81896], [919, 6184, 76735, 82000]],
      [455581, 460846, 531397, 536662]⟩,
    ⟨8, 1, 8, 17,
      [[698, 5963, 76514, 81779], [789, 6054, 76605, 81870], [802, 6067, 76618, 81883], [932, 6197, 76748, 82013]],
      [455594, 460859, 531410, 536675]⟩,
    ⟨9, 1, 0, 13,
      [[711, 5976, 76527, 81792], [978, 6243, 26256, 31521], [841, 6106, 76657, 81922], [945, 6210, 76761, 82026]],
      [455607, 460872, 531423, 536688]⟩,
    ⟨9, 1, 1, 14,
      [[724, 5989, 76540, 81805], [828, 6093, 76644, 81909], [854, 6119, 76670, 81935], [958, 6223, 76774, 82039]],
      [455620, 460885, 531436, 536701]⟩,
    ⟨9, 1, 2, 15,
      [[737, 6002, 76553, 81818], [763, 6028, 76579, 81844], [841, 6106, 76657, 81922], [880, 6145, 76696, 81961], [971, 6236, 76787, 82052]],
      [607265, 612530, 683081, 688346]⟩,
    ⟨9, 1, 3, 20,
      [[750, 6015, 76566, 81831], [776, 6041, 76592, 81857], [893, 6158, 76709, 81974], [51255, 56520, 127071, 132336], [984, 6249, 76800, 82065]],
      [607278, 612543, 683094, 688359]⟩,
    ⟨9, 1, 4, 16,
      [[763, 6028, 76579, 81844], [854, 6119, 76670, 81935], [906, 6171, 76722, 81987], [971, 6236, 76787, 82052], [997, 6262, 76813, 82078]],
      [607291, 612556, 683107, 688372]⟩,
    ⟨9, 1, 5, 20,
      [[776, 6041, 76592, 81857], [867, 6132, 76683, 81948], [919, 6184, 76735, 82000], [984, 6249, 76800, 82065], [1010, 6275, 76826, 82091]],
      [607304, 612569, 683120, 688385]⟩,
    ⟨9, 1, 6, 17,
      [[789, 6054, 76605, 81870], [880, 6145, 76696, 81961], [932, 6197, 76748, 82013], [1023, 6288, 76839, 82104]],
      [455685, 460950, 531501, 536766]⟩,
    ⟨9, 1, 7, 19,
      [[802, 6067, 76618, 81883], [893, 6158, 76709, 81974], [932, 6197, 76748, 82013], [1036, 6301, 76852, 82117]],
      [455698, 460963, 531514, 536779]⟩,
    ⟨9, 1, 8, 18,
      [[815, 6080, 76631, 81896], [906, 6171, 76722, 81987], [919, 6184, 76735, 82000], [1049, 6314, 76865, 82130]],
      [455711, 460976, 531527, 536792]⟩,
    ⟨10, 1, 0, 14,
      [[828, 6093, 76644, 81909], [4254, 9519, 29532, 34797], [958, 6223, 76774, 82039], [4221, 9486, 80037, 85302]],
      [455724, 460989, 531540, 536805]⟩,
    ⟨10, 1, 1, 15,
      [[841, 6106, 76657, 81922], [945, 6210, 76761, 82026], [971, 6236, 76787, 82052], [4234, 9499, 80050, 85315]],
      [455737, 461002, 531553, 536818]⟩,
    ⟨10, 1, 2, 16,
      [[854, 6119, 76670, 81935], [880, 6145, 76696, 81961], [958, 6223, 76774, 82039], [997, 6262, 76813, 82078], [4247, 9512, 80063, 85328]],
      [607382, 612647, 683198, 688463]⟩,
    ⟨10, 1, 3, 21,
      [[867, 6132, 76683, 81948], [893, 6158, 76709, 81974], [1010, 6275, 76826, 82091], [51372, 56637, 127188, 132453], [4260, 9525, 80076, 85341]],
      [607395, 612660, 683211, 688476]⟩,
    ⟨10, 1, 4, 17,
      [[880, 6145, 76696, 81961], [971, 6236, 76787, 82052], [1023, 6288, 76839, 82104], [4247, 9512, 80063, 85328], [4273, 9538, 80089, 85354]],
      [607408, 612673, 683224, 688489]⟩,
    ⟨10, 1, 5, 21,
      [[893, 6158, 76709, 81974], [984, 6249, 76800, 82065], [1036, 6301, 76852, 82117], [4260, 9525, 80076, 85341], [4286, 9551, 80102, 85367]],
      [607421, 612686, 683237, 688502]⟩,
    ⟨10, 1, 6, 18,
      [[906, 6171, 76722, 81987], [997, 6262, 76813, 82078], [1049, 6314, 76865, 82130], [4299, 9564, 80115, 85380]],
      [455802, 461067, 531618, 536883]⟩,
    ⟨10, 1, 7, 20,
      [[919, 6184, 76735, 82000], [1010, 6275, 76826, 82091], [1049, 6314, 76865, 82130], [4312, 9577, 80128, 85393]],
      [455815, 461080, 531631, 536896]⟩,
    ⟨10, 1, 8, 19,
      [[932, 6197, 76748, 82013], [1023, 6288, 76839, 82104], [1036, 6301, 76852, 82117], [4325, 9590, 80141, 85406]],
      [455828, 461093, 531644, 536909]⟩]⟩,
  ⟨2, 1, 1, -1, 1, [(1, 1, 1), (-1, 1, 1)], 1, 1, 1, 2, -1, 1, 1, 2,
   [⟨0, 1, 0, 5,
      [[5, 1180, 6323, 76996], [39, 1096, 2150, 26491], [23, 5288, 75839, 81104], [4, 5269, 25399, 30664]],
      [454935, 455992, 457046, 481387]⟩,
    ⟨0, 1, 1, 6,
      [[18, 1193, 6336, 77009], [10, 5275, 75826, 81091], [36, 5301, 75852, 81117], [17, 5282, 25412, 30677]],
      [303274, 308539, 379090, 384355]⟩,
    ⟨0, 1, 2, 7,
      [[31, 1206, 6349, 77022], [57, 1232, 6375, 77048], [23, 5288, 75839, 81104], [62, 5327, 75878, 81143], [30, 5295, 25425, 30690]],
      [303287, 308552, 379103, 384368]⟩,
    ⟨0, 1, 3, 13,
      [[44, 1219, 6362, 77035], [70, 1245, 6388, 77061], [75, 5340, 75891, 81156], [127, 5392, 75943, 81208], [43, 5308, 25438, 30703]],
      [454966, 456141, 461284, 531957]⟩,
    ⟨0, 1, 4, 8,
      [[57, 1232, 6375, 77048], [36, 5301, 75852, 81117], [88, 5353, 75904, 81169], [30, 5295, 25425, 30690], [56, 5321, 25451, 30716]],
      [454932, 460197, 530748, 536013]⟩,
    ⟨0, 1, 5, 12,
      [[70, 1245, 6388, 77061], [49, 5314, 75865, 81130], [101, 5366, 75917, 81182], [43, 5308, 25438, 30703], [69, 5334, 25464, 30729]],
      [151733, 156998, 227549, 232814]⟩,
    ⟨0, 1, 6, 9,
      [[83, 1258, 6401, 77074], [62, 5327, 75878, 81143], [114, 5379, 75930, 81195], [82, 5347, 25477, 30742]],
      [303326, 308591, 379142, 384407]⟩,
    ⟨0, 1, 7, 11,
      [[96, 1271, 6414, 77087], [75, 5340, 75891, 81156], [114, 5379, 75930, 81195], [95, 5360, 25490, 30755]],
      [303378, 308643, 379194, 384459]⟩,
    ⟨0, 1, 8, 10,
      [[109, 1284, 6427, 77100], [88, 5353, 75904, 81169], [101, 5366, 75917, 81182], [108, 5373, 25503, 30768]],
      [303352, 308617, 379168, 384433]⟩,
    ⟨0, 2, 0, 14,
      [[50554, 55819, 126370, 131635], [49, 5314, 75865, 81130], [140, 5405, 75956, 81221], [4222, 9487, 80038, 85303]],
      [454945, 460210, 530761, 536026]⟩,
    ⟨0, 2, 1, 15,
      [[50567, 55832, 126383, 131648], [127, 5392, 75943, 81208], [153, 5418, 75969, 81234], [4235, 9500, 80051, 85316]],
      [303391, 308656, 379207, 384472]⟩,
    ⟨0, 2, 2, 16,
      [[50580, 55845, 126396, 131661], [50606, 55871, 126422, 131687], [140, 5405, 75956, 81221], [179, 5444, 75995, 81260], [4248, 9513, 80064, 85329]],
      [303404, 308669, 379220, 384485]⟩,
    ⟨0, 2, 3, 22,
      [[50593, 55858, 126409, 131674], [50619, 55884, 126435, 131700], [192, 5457, 76008, 81273], [54766, 60031, 130582, 135847], [4261, 9526, 80077, 85342]],
      [505515, 510780, 581331, 586596]⟩,
    ⟨0, 2, 4, 17,
      [[50606, 55871, 126422, 131687], [153, 5418, 75969, 81234], [205, 5470, 76021, 81286], [4248, 9513, 80064, 85329], [4274, 9539, 80090, 85355]],
      [455049, 460314, 530865, 536130]⟩,
    ⟨0, 2, 5, 21,
      [[50619, 55884, 126435, 131700], [166, 5431, 75982, 81247], [218, 5483, 76034, 81299], [4261, 9526, 80077, 85342], [4287, 9552, 80103, 85368]],
      [151850, 157115, 227666, 232931]⟩,
    ⟨0, 2, 6, 18,
      [[50632, 55897, 126448, 131713], [179, 5444, 75995, 81260], [231, 5496, 76047, 81312], [4300, 9565, 80116, 85381]],
      [303443, 308708, 379259, 384524]⟩,
    ⟨0, 2, 7, 20,
      [[50645, 55910, 126461, 131726], [192, 5457, 76008, 81273], [231, 5496, 76047, 81312], [4313, 9578, 80129, 85394]],
      [303495, 308760, 379311, 384576]⟩,
    ⟨0, 2, 8, 19,
      [[50658, 55923, 126474, 131739], [205, 5470, 76021, 81286], [218, 5483, 76034, 81299], [4326, 9591, 80142, 85407]],
      [303469, 308734, 379285, 384550]⟩]⟩,
  ⟨2, -1, 1, -9, 0, [(0, 9, 1), (-1, -1, 1)], 0, 9, 1, 9, -1, -1, 1, 9,
   [⟨-10, 1, 0, 15,
      [[51491, 56756, 127307, 132572], [4257, 52583, 10575, 128399], [24, 5289, 75840, 81105], [128, 5393, 75944, 81209]],
      [459153, 507479, 465471, 583295]⟩,
    ⟨-10, 1, 1, 16,
      [[51504, 56769, 127320, 132585], [11, 5276, 75827, 81092], [37, 5302, 75853, 81118], [141, 5406, 75957, 81222]],
      [303275, 308540, 379091, 384356]⟩,
    ⟨-10, 1, 2, 17,
      [[51517, 56782, 127333, 132598], [51543, 56808, 127359, 132624], [24, 5289, 75840, 81105], [63, 5328, 75879, 81144], [154, 5419, 75970, 81235]],
      [303288, 308553, 379104, 384369]⟩,
    ⟨-10, 1, 3, 22,
      [[51530, 56795, 127346, 132611], [51556, 56821, 127372, 132637], [76, 5341, 75892, 81157], [4340, 9605, 80156, 85421], [167, 5432, 75983, 81248]],
      [151708, 156973, 227524, 232789]⟩,
    ⟨-10, 1, 4, 17,
      [[51543, 56808, 127359, 132624], [37, 5302, 75853, 81118], [89, 5354, 75905, 81170], [154, 5419, 75970, 81235], [180, 5445, 75996, 81261]],
      [151786, 157051, 227602, 232867]⟩,
    ⟨-10, 1, 5, 21,
      [[51556, 56821, 127372, 132637], [50, 5315, 75866, 81131], [102, 5367, 75918, 81183], [167, 5432, 75983, 81248], [193, 5458, 76009, 81274]],
      [151734, 156999, 227550, 232815]⟩,
    ⟨-10, 1, 6, 18,
      [[51569, 56834, 127385, 132650], [63, 5328, 75879, 81144], [115, 5380, 75931, 81196], [206, 5471, 76022, 81287]],
      [303327, 308592, 379143, 384408]⟩,
    ⟨-10, 1, 7, 20,
      [[51582, 56847, 127398, 132663], [76, 5341, 75892, 81157], [115, 5380, 75931, 81196], [219, 5484, 76035, 81300]],
      [303379, 308644, 379195, 384460]⟩,
    ⟨-10, 1, 8, 19,
      [[51595, 56860, 127411, 132676], [89, 5354, 75905, 81170], [102, 5367, 75918, 81183], [232, 5497, 76048, 81313]],
      [303353, 308618, 379169, 384434]⟩,
    ⟨-9, 1, 0, 14,
      [[11, 5276, 75827, 81092], [981, 1103, 7299, 76919], [141, 5406, 75957, 81222], [245, 5510, 76061, 81326]],
      [455877, 455999, 462195, 531815]⟩,
    ⟨-9, 1, 1, 15,
      [[24, 5289, 75840, 81105], [128, 5393, 75944, 81209], [154, 5419, 75970, 81235], [258, 5523, 76074, 81339]],
      [303392, 308657, 379208, 384473]⟩,
    ⟨-9, 1, 2, 16,
      [[37, 5302, 75853, 81118], [63, 5328, 75879, 81144], [141, 5406, 75957, 81222], [180, 5445, 75996, 81261], [271, 5536, 76087, 81352]],
      [303405, 308670, 379221, 384486]⟩,
    ⟨-9, 1, 3, 21,
      [[50, 5315, 75866, 81131], [76, 5341, 75892, 81157], [193, 5458, 76009, 81274], [4457, 9722, 80273, 85538], [284, 5549, 76100, 81365]],
      [151825, 157090, 227641, 232906]⟩,
    ⟨-9, 1, 4, 16,
      [[63, 5328, 75879, 81144], [154, 5419, 75970, 81235], [206, 5471, 76022, 81287], [271, 5536, 76087, 81352], [297, 5562, 76113, 81378]],
      [151903, 157168, 227719, 232984]⟩,
    ⟨-9, 1, 5, 20,
      [[76, 5341, 75892, 81157], [167, 5432, 75983, 81248], [219, 5484, 76035, 81300], [284, 5549, 76100, 81365], [310, 5575, 76126, 81391]],
      [151851, 157116, 227667, 232932]⟩,
    ⟨-9, 1, 6, 17,
      [[89, 5354, 75905, 81170], [180, 5445, 75996, 81261], [232, 5497, 76048, 81313], [323, 5588, 76139, 81404]],
      [303444, 308709, 379260, 384525]⟩,
    ⟨-9, 1, 7, 19,
      [[102, 5367, 75918, 81183], [193, 5458, 76009, 81274], [232, 5497, 76048, 81313], [336, 5601, 76152, 81417]],
      [303496, 308761, 379312, 384577]⟩,
    ⟨-9, 1, 8, 18,
      [[115, 5380, 75931, 81196], [206, 5471, 76022, 81287], [219, 5484, 76035, 81300], [349, 5614, 76165, 81430]],
      [303470, 308735, 379286, 384551]⟩,
    ⟨-8, 1, 0, 13,
      [[128, 5393, 75944, 81209], [864, 1220, 7182, 77036], [258, 5523, 76074, 81339], [362, 5627, 76178, 81443]],
      [455760, 456116, 462078, 531932]⟩,
    ⟨-8, 1, 1, 14,
      [[141, 5406, 75957, 81222], [245, 5510, 76061, 81326], [271, 5536, 76087, 81352], [375, 5640, 76191, 81456]],
      [303509, 308774, 379325, 384590]⟩,
    ⟨-8, 1, 2, 15,
      [[154, 5419, 75970, 81235], [180, 5445, 75996, 81261], [258, 5523, 76074, 81339], [297, 5562, 76113, 81378], [388, 5653, 76204, 81469]],
      [303522, 308787, 379338, 384603]⟩,
    ⟨-8, 1, 3, 20,
      [[167, 5432, 75983, 81248], [193, 5458, 76009, 81274], [310, 5575, 76126, 81391], [4574, 9839, 80390, 85655], [401, 5666, 76217, 81482]],
      [151942, 157207, 227758, 233023]⟩,
    ⟨-8, 1, 4, 15,
      [[180, 5445, 75996, 81261], [271, 5536, 76087, 81352], [323, 5588, 76139, 81404], [388, 5653, 76204, 81469], [414, 5679, 76230, 81495]],
      [152020, 157285, 227836, 233101]⟩,
    ⟨-8, 1, 5, 19,
      [[193, 5458, 76009, 81274], [284, 5549, 76100, 81365], [336, 5601, 76152, 81417], [401, 5666, 76217, 81482], [427, 5692, 76243, 81508]],
      [151968, 157233, 227784, 233049]⟩,
    ⟨-8, 1, 6, 16,
      [[206, 5471, 76022, 81287], [297, 5562, 76113, 81378], [349, 5614, 76165, 81430], [440, 5705, 76256, 81521]],
      [303561, 308826, 379377, 384642]⟩,
    ⟨-8, 1, 7, 18,
      [[219, 5484, 76035, 81300], [310, 5575, 76126, 81391], [349, 5614, 76165, 81430], [453, 5718, 76269, 81534]],
      [303613, 308878, 379429, 384694]⟩,
    ⟨-8, 1, 8, 17,
      [[232, 5497, 76048, 81313], [323, 5588, 76139, 81404], [336, 5601, 76152, 81417], [466, 5731, 76282, 81547]],
      [303587, 308852, 379403, 384668]⟩,
    ⟨-7, 1, 0, 12,
      [[245, 5510, 76061, 81326], [747, 1337, 7065, 77153], [375, 5640, 76191, 81456], [479, 5744, 76295, 81560]],
      [455643, 456233, 461961, 532049]⟩,
    ⟨-7, 1, 1, 13,
      [[258, 5523, 76074, 81339], [362, 5627, 76178, 81443], [388, 5653, 76204, 81469], [492, 5757, 76308, 81573]],
      [303626, 308891, 379442, 384707]⟩,
    ⟨-7, 1, 2, 14,
      [[271, 5536, 76087, 81352], [297, 5562, 76113, 81378], [375, 5640, 76191, 81456], [414, 5679, 76230, 81495], [505, 5770, 76321, 81586]],
      [303639, 308904, 379455, 384720]⟩,
    ⟨-7, 1, 3, 19,
      [[284, 5549, 76100, 81365], [310, 5575, 76126, 81391], [427, 5692, 76243, 81508], [4691, 9956, 80507, 85772], [518, 5783, 76334, 81599]],
      [152059, 157324, 227875, 233140]⟩,
    ⟨-7, 1, 4, 14,
      [[297, 5562, 76113, 81378], [388, 5653, 76204, 81469], [440, 5705, 76256, 81521], [505, 5770, 76321, 81586], [531, 5796, 76347, 81612]],
      [152137, 157402, 227953, 233218]⟩,
    ⟨-7, 1, 5, 18,
      [[310, 5575, 76126, 81391], [401, 5666, 76217, 81482], [453, 5718, 76269, 81534], [518, 5783, 76334, 81599], [544, 5809, 76360, 81625]],
      [152085, 157350, 227901, 233166]⟩,
    ⟨-7, 1, 6, 15,
      [[323, 5588, 76139, 81404], [414, 5679, 76230, 81495], [466, 5731, 76282, 81547], [557, 5822, 76373, 81638]],
      [303678, 308943, 379494, 384759]⟩,
    ⟨-7, 1, 7, 17,
      [[336, 5601, 76152, 81417], [427, 5692, 76243, 81508], [466, 5731, 76282, 81547], [570, 5835, 76386, 81651]],
      [303730, 308995, 379546, 384811]⟩,
    ⟨-7, 1, 8, 16,
      [[349, 5614, 76165, 81430], [440, 5705, 76256, 81521], [453, 5718, 76269, 81534], [583, 5848, 76399, 81664]],
      [303704, 308969, 379520, 384785]⟩,
    ⟨-6, 1, 0, 11,
      [[362, 5627, 76178, 81443], [630, 1454, 6948, 77270], [492, 5757, 76308, 81573], [596, 5861, 76412, 81677]],
      [455526, 456350, 461844, 532166]⟩,
    ⟨-6, 1, 1, 12,
      [[375, 5640, 76191, 81456], [479, 5744, 76295, 81560], [505, 5770, 76321, 81586], [609, 5874, 76425, 81690]],
      [303743, 309008, 379559, 384824]⟩,
    ⟨-6, 1, 2, 13,
      [[388, 5653, 76204, 81469], [414, 5679, 76230, 81495], [492, 5757, 76308, 81573], [531, 5796, 76347, 81612], [622, 5887, 76438, 81703]],
      [303756, 309021, 379572, 384837]⟩,
    ⟨-6, 1, 3, 18,
      [[401, 5666, 76217, 81482], [427, 5692, 76243, 81508], [544, 5809, 76360, 81625], [4808, 10073, 80624, 85889], [635, 5900, 76451, 81716]],
      [152176, 157441, 227992, 233257]⟩,
    ⟨-6, 1, 4, 13,
      [[414, 5679, 76230, 81495], [505, 5770, 76321, 81586], [557, 5822, 76373, 81638], [622, 5887, 76438, 81703], [648, 5913, 76464, 81729]],
      [152254, 157519, 228070, 233335]⟩,
    ⟨-6, 1, 5, 17,
      [[427, 5692, 76243, 81508], [518, 5783, 76334, 81599], [570, 5835, 76386, 81651], [635, 5900, 76451, 81716], [661, 5926, 76477, 81742]],
      [152202, 157467, 228018, 233283]⟩,
    ⟨-6, 1, 6, 14,
      [[440, 5705, 76256, 81521], [531, 5796, 76347, 81612], [583, 5848, 76399, 81664], [674, 5939, 76490, 81755]],
      [303795, 309060, 379611, 384876]⟩,
    ⟨-6, 1, 7, 16,
      [[453, 5718, 76269, 81534], [544, 5809, 76360, 81625], [583, 5848, 76399, 81664], [687, 5952, 76503, 81768]],
      [303847, 309112, 379663, 384928]⟩,
    ⟨-6, 1, 8, 15,
      [[466, 5731, 76282, 81547], [557, 5822, 76373, 81638], [570, 5835, 76386, 81651], [700, 5965, 76516, 81781]],
      [303821, 309086, 379637, 384902]⟩,
    ⟨-5, 1, 0, 10,
      [[479, 5744, 76295, 81560], [513, 1571, 6831, 77387], [609, 5874, 76425, 81690], [713, 5978, 76529, 81794]],
      [455409, 456467, 461727, 532283]⟩,
    ⟨-5, 1, 1, 11,
      [[492, 5757, 76308, 81573], [596, 5861, 76412, 81677], [622, 5887, 76438, 81703], [726, 5991, 76542, 81807]],
      [303860, 309125, 379676, 384941]⟩,
    ⟨-5, 1, 2, 12,
      [[505, 5770, 76321, 81586], [531, 5796, 76347, 81612], [609, 5874, 76425, 81690], [648, 5913, 76464, 81729], [739, 6004, 76555, 81820]],
      [303873, 309138, 379689, 384954]⟩,
    ⟨-5, 1, 3, 17,
      [[518, 5783, 76334, 81599], [544, 5809, 76360, 81625], [661, 5926, 76477, 81742], [4925, 10190, 80741, 86006], [752, 6017, 76568, 81833]],
      [152293, 157558, 228109, 233374]⟩,
    ⟨-5, 1, 4, 12,
      [[531, 5796, 76347, 81612], [622, 5887, 76438, 81703], [674, 5939, 76490, 81755], [739, 6004, 76555, 81820], [765, 6030, 76581, 81846]],
      [152371, 157636, 228187, 233452]⟩,
    ⟨-5, 1, 5, 16,
      [[544, 5809, 76360, 81625], [635, 5900, 76451, 81716], [687, 5952, 76503, 81768], [752, 6017, 76568, 81833], [778, 6043, 76594, 81859]],
      [152319, 157584, 228135, 233400]⟩,
    ⟨-5, 1, 6, 13,
      [[557, 5822, 76373, 81638], [648, 5913, 76464, 81729], [700, 5965, 76516, 81781], [791, 6056, 76607, 81872]],
      [303912, 309177, 379728, 384993]⟩,
    ⟨-5, 1, 7, 15,
      [[570, 5835, 76386, 81651], [661, 5926, 76477, 81742], [700, 5965, 76516, 81781], [804, 6069, 76620, 81885]],
      [303964, 309229, 379780, 385045]⟩,
    ⟨-5, 1, 8, 14,
      [[583, 5848, 76399, 81664], [674, 5939, 76490, 81755], [687, 5952, 76503, 81768], [817, 6082, 76633, 81898]],
      [303938, 309203, 379754, 385019]⟩,
    ⟨-4, 1, 0, 9,
      [[596, 5861, 76412, 81677], [396, 1688, 6714, 77504], [726, 5991, 76542, 81807], [830, 6095, 76646, 81911]],
      [455292, 456584, 461610, 532400]⟩,
    ⟨-4, 1, 1, 10,
      [[609, 5874, 76425, 81690], [713, 5978, 76529, 81794], [739, 6004, 76555, 81820], [843, 6108, 76659, 81924]],
      [303977, 309242, 379793, 385058]⟩,
    ⟨-4, 1, 2, 11,
      [[622, 5887, 76438, 81703], [648, 5913, 76464, 81729], [726, 5991, 76542, 81807], [765, 6030, 76581, 81846], [856, 6121, 76672, 81937]],
      [303990, 309255, 379806, 385071]⟩,
    ⟨-4, 1, 3, 16,
      [[635, 5900, 76451, 81716], [661, 5926, 76477, 81742], [778, 6043, 76594, 81859], [5042, 10307, 80858, 86123], [869, 6134, 76685, 81950]],
      [152410, 157675, 228226, 233491]⟩,
    ⟨-4, 1, 4, 11,
      [[648, 5913, 76464, 81729], [739, 6004, 76555, 81820], [791, 6056, 76607, 81872], [856, 6121, 76672, 81937], [882, 6147, 76698, 81963]],
      [152488, 157753, 228304, 233569]⟩,
    ⟨-4, 1, 5, 15,
      [[661, 5926, 76477, 81742], [752, 6017, 76568, 81833], [804, 6069, 76620, 81885], [869, 6134, 76685, 81950], [895, 6160, 76711, 81976]],
      [152436, 157701, 228252, 233517]⟩,
    ⟨-4, 1, 6, 12,
      [[674, 5939, 76490, 81755], [765, 6030, 76581, 81846], [817, 6082, 76633, 81898], [908, 6173, 76724, 81989]],
      [304029, 309294, 379845, 385110]⟩,
    ⟨-4, 1, 7, 14,
      [[687, 5952, 76503, 81768], [778, 6043, 76594, 81859], [817, 6082, 76633, 81898], [921, 6186, 76737, 82002]],
      [304081, 309346, 379897, 385162]⟩,
    ⟨-4, 1, 8, 13,
      [[700, 5965, 76516, 81781], [791, 6056, 76607, 81872], [804, 6069, 76620, 81885], [934, 6199, 76750, 82015]],
      [304055, 309320, 379871, 385136]⟩,
    ⟨-3, 1, 0, 8,
      [[713, 5978, 76529, 81794], [279, 1805, 6597, 77621], [843, 6108, 76659, 81924], [947, 6212, 76763, 82028]],
      [455175, 456701, 461493, 532517]⟩,
    ⟨-3, 1, 1, 9,
      [[726, 5991, 76542, 81807], [830, 6095, 76646, 81911], [856, 6121, 76672, 81937], [960, 6225, 76776, 82041]],
      [304094, 309359, 379910, 385175]⟩,
    ⟨-3, 1, 2, 10,
      [[739, 6004, 76555, 81820], [765, 6030, 76581, 81846], [843, 6108, 76659, 81924], [882, 6147, 76698, 81963], [973, 6238, 76789, 82054]],
      [304107, 309372, 379923, 385188]⟩,
    ⟨-3, 1, 3, 15,
      [[752, 6017, 76568, 81833], [778, 6043, 76594, 81859], [895, 6160, 76711, 81976], [5159, 10424, 80975, 86240], [986, 6251, 76802, 82067]],
      [152527, 157792, 228343, 233608]⟩,
    ⟨-3, 1, 4, 10,
      [[765, 6030, 76581, 81846], [856, 6121, 76672, 81937], [908, 6173, 76724, 81989], [973, 6238, 76789, 82054], [999, 6264, 76815, 82080]],
      [152605, 157870, 228421, 233686]⟩,
    ⟨-3, 1, 5, 14,
      [[778, 6043, 76594, 81859], [869, 6134, 76685, 81950], [921, 6186, 76737, 82002], [986, 6251, 76802, 82067], [1012, 6277, 76828, 82093]],
      [152553, 157818, 228369, 233634]⟩,
    ⟨-3, 1, 6, 11,
      [[791, 6056, 76607, 81872], [882, 6147, 76698, 81963], [934, 6199, 76750, 82015], [1025, 6290, 76841, 82106]],
      [304146, 309411, 379962, 385227]⟩,
    ⟨-3, 1, 7, 13,
      [[804, 6069, 76620, 81885], [895, 6160, 76711, 81976], [934, 6199, 76750, 82015], [1038, 6303, 76854, 82119]],
      [304198, 309463, 380014, 385279]⟩,
    ⟨-3, 1, 8, 12,
      [[817, 6082, 76633, 81898], [908, 6173, 76724, 81989], [921, 6186, 76737, 82002], [1051, 6316, 76867, 82132]],
      [304172, 309437, 379988, 385253]⟩,
    ⟨-2, 1, 0, 7,
      [[830, 6095, 76646, 81911], [162, 1922, 6480, 77738], [960, 6225, 76776, 82041], [5, 5270, 25283, 30548]],
      [455058, 456818, 461376, 532634]⟩,
    ⟨-2, 1, 1, 8,
      [[843, 6108, 76659, 81924], [947, 6212, 76763, 82028], [973, 6238, 76789, 82054], [18, 5283, 25296, 30561]],
      [304211, 309476, 380027, 385292]⟩,
    ⟨-2, 1, 2, 9,
      [[856, 6121, 76672, 81937], [882, 6147, 76698, 81963], [960, 6225, 76776, 82041], [999, 6264, 76815, 82080], [31, 5296, 25309, 30574]],
      [304224, 309489, 380040, 385305]⟩,
    ⟨-2, 1, 3, 14,
      [[869, 6134, 76685, 81950], [895, 6160, 76711, 81976], [1012, 6277, 76828, 82093], [4217, 9482, 29495, 34760], [44, 5309, 25322, 30587]],
      [152644, 157909, 228460, 233725]⟩,
    ⟨-2, 1, 4, 9,
      [[882, 6147, 76698, 81963], [973, 6238, 76789, 82054], [1025, 6290, 76841, 82106], [31, 5296, 25309, 30574], [57, 5322, 25335, 30600]],
      [151663, 156928, 176941, 182206]⟩,
    ⟨-2, 1, 5, 13,
      [[895, 6160, 76711, 81976], [986, 6251, 76802, 82067], [1038, 6303, 76854, 82119], [44, 5309, 25322, 30587], [70, 5335, 25348, 30613]],
      [152670, 157935, 228486, 233751]⟩,
    ⟨-2, 1, 6, 10,
      [[908, 6173, 76724, 81989], [999, 6264, 76815, 82080], [1051, 6316, 76867, 82132], [83, 5348, 25361, 30626]],
      [304263, 309528, 380079, 385344]⟩,
    ⟨-2, 1, 7, 12,
      [[921, 6186, 76737, 82002], [1012, 6277, 76828, 82093], [1051, 6316, 76867, 82132], [96, 5361, 25374, 30639]],
      [304315, 309580, 380131, 385396]⟩,
    ⟨-2, 1, 8, 11,
      [[934, 6199, 76750, 82015], [1025, 6290, 76841, 82106], [1038, 6303, 76854, 82119], [109, 5374, 25387, 30652]],
      [304289, 309554, 380105, 385370]⟩]⟩,
  ⟨2, -9, 0, -1, -1, [(-1, 1, 1), (0, -9, 1)], -1, 1, 1, 9, 0, -9, 1, 9,
   [⟨-10, -1, 0, 22,
      [[5160, 10425, 80976, 86241], [50712, 55977, 126528, 131793], [25, 5290, 75841, 81106], [129, 5394, 75945, 81210]],
      [151657, 156922, 227473, 232738]⟩,
    ⟨-10, -1, 1, 21,
      [[5173, 10438, 80989, 86254], [12, 5277, 75828, 81093], [38, 5303, 75854, 81119], [142, 5407, 75958, 81223]],
      [303302, 308567, 379118, 384383]⟩,
    ⟨-10, -1, 2, 20,
      [[5186, 10451, 81002, 86267], [5212, 10477, 81028, 86293], [25, 5290, 75841, 81106], [64, 5329, 75880, 81145], [155, 5420, 75971, 81236]],
      [151696, 156961, 227512, 232777]⟩,
    ⟨-10, -1, 3, 15,
      [[5199, 10464, 81015, 86280], [5225, 10490, 81041, 86306], [77, 5342, 75893, 81158], [4218, 9483, 30432, 35697], [168, 5433, 75984, 81249]],
      [155850, 161115, 182064, 187329]⟩,
    ⟨-10, -1, 4, 19,
      [[5212, 10477, 81028, 86293], [38, 5303, 75854, 81119], [90, 5355, 75906, 81171], [155, 5420, 75971, 81236], [181, 5446, 75997, 81262]],
      [151722, 156987, 227538, 232803]⟩,
    ⟨-10, -1, 5, 15,
      [[5225, 10490, 81041, 86306], [51, 5316, 75867, 81132], [103, 5368, 75919, 81184], [168, 5433, 75984, 81249], [194, 5459, 76010, 81275]],
      [151800, 157065, 227616, 232881]⟩,
    ⟨-10, -1, 6, 18,
      [[5238, 10503, 81054, 86319], [64, 5329, 75880, 81145], [116, 5381, 75932, 81197], [207, 5472, 76023, 81288]],
      [151748, 157013, 227564, 232829]⟩,
    ⟨-10, -1, 7, 16,
      [[5251, 10516, 81067, 86332], [77, 5342, 75893, 81158], [116, 5381, 75932, 81197], [220, 5485, 76036, 81301]],
      [303341, 308606, 379157, 384422]⟩,
    ⟨-10, -1, 8, 17,
      [[5264, 10529, 81080, 86345], [90, 5355, 75906, 81171], [103, 5368, 75919, 81184], [233, 5498, 76049, 81314]],
      [303367, 308632, 379183, 384448]⟩,
    ⟨-9, -1, 0, 21,
      [[12, 5277, 75828, 81093], [50829, 56094, 126645, 131910], [142, 5407, 75958, 81223], [246, 5511, 76062, 81327]],
      [151774, 157039, 227590, 232855]⟩,
    ⟨-9, -1, 1, 20,
      [[25, 5290, 75841, 81106], [129, 5394, 75945, 81210], [155, 5420, 75971, 81236], [259, 5524, 76075, 81340]],
      [303419, 308684, 379235, 384500]⟩,
    ⟨-9, -1, 2, 19,
      [[38, 5303, 75854, 81119], [64, 5329, 75880, 81145], [142, 5407, 75958, 81223], [181, 5446, 75997, 81262], [272, 5537, 76088, 81353]],
      [151813, 157078, 227629, 232894]⟩,
    ⟨-9, -1, 3, 14,
      [[51, 5316, 75867, 81132], [77, 5342, 75893, 81158], [194, 5459, 76010, 81275], [942, 6207, 25284, 30549], [285, 5550, 76101, 81366]],
      [152574, 157839, 176916, 182181]⟩,
    ⟨-9, -1, 4, 18,
      [[64, 5329, 75880, 81145], [155, 5420, 75971, 81236], [207, 5472, 76023, 81288], [272, 5537, 76088, 81353], [298, 5563, 76114, 81379]],
      [151839, 157104, 227655, 232920]⟩,
    ⟨-9, -1, 5, 14,
      [[77, 5342, 75893, 81158], [168, 5433, 75984, 81249], [220, 5485, 76036, 81301], [285, 5550, 76101, 81366], [311, 5576, 76127, 81392]],
      [151917, 157182, 227733, 232998]⟩,
    ⟨-9, -1, 6, 17,
      [[90, 5355, 75906, 81171], [181, 5446, 75997, 81262], [233, 5498, 76049, 81314], [324, 5589, 76140, 81405]],
      [151865, 157130, 227681, 232946]⟩,
    ⟨-9, -1, 7, 15,
      [[103, 5368, 75919, 81184], [194, 5459, 76010, 81275], [233, 5498, 76049, 81314], [337, 5602, 76153, 81418]],
      [303458, 308723, 379274, 384539]⟩,
    ⟨-9, -1, 8, 16,
      [[116, 5381, 75932, 81197], [207, 5472, 76023, 81288], [220, 5485, 76036, 81301], [350, 5615, 76166, 81431]],
      [303484, 308749, 379300, 384565]⟩,
    ⟨-8, -1, 0, 20,
      [[129, 5394, 75945, 81210], [50946, 56211, 126762, 132027], [259, 5524, 76075, 81340], [363, 5628, 76179, 81444]],
      [151891, 157156, 227707, 232972]⟩,
    ⟨-8, -1, 1, 19,
      [[142, 5407, 75958, 81223], [246, 5511, 76062, 81327], [272, 5537, 76088, 81353], [376, 5641, 76192, 81457]],
      [303536, 308801, 379352, 384617]⟩,
    ⟨-8, -1, 2, 18,
      [[155, 5420, 75971, 81236], [181, 5446, 75997, 81262], [259, 5524, 76075, 81340], [298, 5563, 76114, 81379], [389, 5654, 76205, 81470]],
      [151930, 157195, 227746, 233011]⟩,
    ⟨-8, -1, 3, 13,
      [[168, 5433, 75984, 81249], [194, 5459, 76010, 81275], [311, 5576, 76127, 81392], [825, 6090, 25401, 30666], [402, 5667, 76218, 81483]],
      [152457, 157722, 177033, 182298]⟩,
    ⟨-8, -1, 4, 17,
      [[181, 5446, 75997, 81262], [272, 5537, 76088, 81353], [324, 5589, 76140, 81405], [389, 5654, 76205, 81470], [415, 5680, 76231, 81496]],
      [151956, 157221, 227772, 233037]⟩,
    ⟨-8, -1, 5, 13,
      [[194, 5459, 76010, 81275], [285, 5550, 76101, 81366], [337, 5602, 76153, 81418], [402, 5667, 76218, 81483], [428, 5693, 76244, 81509]],
      [152034, 157299, 227850, 233115]⟩,
    ⟨-8, -1, 6, 16,
      [[207, 5472, 76023, 81288], [298, 5563, 76114, 81379], [350, 5615, 76166, 81431], [441, 5706, 76257, 81522]],
      [151982, 157247, 227798, 233063]⟩,
    ⟨-8, -1, 7, 14,
      [[220, 5485, 76036, 81301], [311, 5576, 76127, 81392], [350, 5615, 76166, 81431], [454, 5719, 76270, 81535]],
      [303575, 308840, 379391, 384656]⟩,
    ⟨-8, -1, 8, 15,
      [[233, 5498, 76049, 81314], [324, 5589, 76140, 81405], [337, 5602, 76153, 81418], [467, 5732, 76283, 81548]],
      [303601, 308866, 379417, 384682]⟩,
    ⟨-7, -1, 0, 19,
      [[246, 5511, 76062, 81327], [51063, 56328, 126879, 132144], [376, 5641, 76192, 81457], [480, 5745, 76296, 81561]],
      [152008, 157273, 227824, 233089]⟩,
    ⟨-7, -1, 1, 18,
      [[259, 5524, 76075, 81340], [363, 5628, 76179, 81444], [389, 5654, 76205, 81470], [493, 5758, 76309, 81574]],
      [303653, 308918, 379469, 384734]⟩,
    ⟨-7, -1, 2, 17,
      [[272, 5537, 76088, 81353], [298, 5563, 76114, 81379], [376, 5641, 76192, 81457], [415, 5680, 76231, 81496], [506, 5771, 76322, 81587]],
      [152047, 157312, 227863, 233128]⟩,
    ⟨-7, -1, 3, 12,
      [[285, 5550, 76101, 81366], [311, 5576, 76127, 81392], [428, 5693, 76244, 81509], [708, 5973, 25518, 30783], [519, 5784, 76335, 81600]],
      [152340, 157605, 177150, 182415]⟩,
    ⟨-7, -1, 4, 16,
      [[298, 5563, 76114, 81379], [389, 5654, 76205, 81470], [441, 5706, 76257, 81522], [506, 5771, 76322, 81587], [532, 5797, 76348, 81613]],
      [152073, 157338, 227889, 233154]⟩,
    ⟨-7, -1, 5, 12,
      [[311, 5576, 76127, 81392], [402, 5667, 76218, 81483], [454, 5719, 76270, 81535], [519, 5784, 76335, 81600], [545, 5810, 76361, 81626]],
      [152151, 157416, 227967, 233232]⟩,
    ⟨-7, -1, 6, 15,
      [[324, 5589, 76140, 81405], [415, 5680, 76231, 81496], [467, 5732, 76283, 81548], [558, 5823, 76374, 81639]],
      [152099, 157364, 227915, 233180]⟩,
    ⟨-7, -1, 7, 13,
      [[337, 5602, 76153, 81418], [428, 5693, 76244, 81509], [467, 5732, 76283, 81548], [571, 5836, 76387, 81652]],
      [303692, 308957, 379508, 384773]⟩,
    ⟨-7, -1, 8, 14,
      [[350, 5615, 76166, 81431], [441, 5706, 76257, 81522], [454, 5719, 76270, 81535], [584, 5849, 76400, 81665]],
      [303718, 308983, 379534, 384799]⟩,
    ⟨-6, -1, 0, 18,
      [[363, 5628, 76179, 81444], [51180, 56445, 126996, 132261], [493, 5758, 76309, 81574], [597, 5862, 76413, 81678]],
      [152125, 157390, 227941, 233206]⟩,
    ⟨-6, -1, 1, 17,
      [[376, 5641, 76192, 81457], [480, 5745, 76296, 81561], [506, 5771, 76322, 81587], [610, 5875, 76426, 81691]],
      [303770, 309035, 379586, 384851]⟩,
    ⟨-6, -1, 2, 16,
      [[389, 5654, 76205, 81470], [415, 5680, 76231, 81496], [493, 5758, 76309, 81574], [532, 5797, 76348, 81613], [623, 5888, 76439, 81704]],
      [152164, 157429, 227980, 233245]⟩,
    ⟨-6, -1, 3, 11,
      [[402, 5667, 76218, 81483], [428, 5693, 76244, 81509], [545, 5810, 76361, 81626], [591, 5856, 25635, 30900], [636, 5901, 76452, 81717]],
      [152223, 157488, 177267, 182532]⟩,
    ⟨-6, -1, 4, 15,
      [[415, 5680, 76231, 81496], [506, 5771, 76322, 81587], [558, 5823, 76374, 81639], [623, 5888, 76439, 81704], [649, 5914, 76465, 81730]],
      [152190, 157455, 228006, 233271]⟩,
    ⟨-6, -1, 5, 11,
      [[428, 5693, 76244, 81509], [519, 5784, 76335, 81600], [571, 5836, 76387, 81652], [636, 5901, 76452, 81717], [662, 5927, 76478, 81743]],
      [152268, 157533, 228084, 233349]⟩,
    ⟨-6, -1, 6, 14,
      [[441, 5706, 76257, 81522], [532, 5797, 76348, 81613], [584, 5849, 76400, 81665], [675, 5940, 76491, 81756]],
      [152216, 157481, 228032, 233297]⟩,
    ⟨-6, -1, 7, 12,
      [[454, 5719, 76270, 81535], [545, 5810, 76361, 81626], [584, 5849, 76400, 81665], [688, 5953, 76504, 81769]],
      [303809, 309074, 379625, 384890]⟩,
    ⟨-6, -1, 8, 13,
      [[467, 5732, 76283, 81548], [558, 5823, 76374, 81639], [571, 5836, 76387, 81652], [701, 5966, 76517, 81782]],
      [303835, 309100, 379651, 384916]⟩,
    ⟨-5, -1, 0, 17,
      [[480, 5745, 76296, 81561], [51297, 56562, 127113, 132378], [610, 5875, 76426, 81691], [714, 5979, 76530, 81795]],
      [152242, 157507, 228058, 233323]⟩,
    ⟨-5, -1, 1, 16,
      [[493, 5758, 76309, 81574], [597, 5862, 76413, 81678], [623, 5888, 76439, 81704], [727, 5992, 76543, 81808]],
      [303887, 309152, 379703, 384968]⟩,
    ⟨-5, -1, 2, 15,
      [[506, 5771, 76322, 81587], [532, 5797, 76348, 81613], [610, 5875, 76426, 81691], [649, 5914, 76465, 81730], [740, 6005, 76556, 81821]],
      [152281, 157546, 228097, 233362]⟩,
    ⟨-5, -1, 3, 10,
      [[519, 5784, 76335, 81600], [545, 5810, 76361, 81626], [662, 5927, 76478, 81743], [474, 5739, 25752, 31017], [753, 6018, 76569, 81834]],
      [152106, 157371, 177384, 182649]⟩,
    ⟨-5, -1, 4, 14,
      [[532, 5797, 76348, 81613], [623, 5888, 76439, 81704], [675, 5940, 76491, 81756], [740, 6005, 76556, 81821], [766, 6031, 76582, 81847]],
      [152307, 157572, 228123, 233388]⟩,
    ⟨-5, -1, 5, 10,
      [[545, 5810, 76361, 81626], [636, 5901, 76452, 81717], [688, 5953, 76504, 81769], [753, 6018, 76569, 81834], [779, 6044, 76595, 81860]],
      [152385, 157650, 228201, 233466]⟩,
    ⟨-5, -1, 6, 13,
      [[558, 5823, 76374, 81639], [649, 5914, 76465, 81730], [701, 5966, 76517, 81782], [792, 6057, 76608, 81873]],
      [152333, 157598, 228149, 233414]⟩,
    ⟨-5, -1, 7, 11,
      [[571, 5836, 76387, 81652], [662, 5927, 76478, 81743], [701, 5966, 76517, 81782], [805, 6070, 76621, 81886]],
      [303926, 309191, 379742, 385007]⟩,
    ⟨-5, -1, 8, 12,
      [[584, 5849, 76400, 81665], [675, 5940, 76491, 81756], [688, 5953, 76504, 81769], [818, 6083, 76634, 81899]],
      [303952, 309217, 379768, 385033]⟩,
    ⟨-4, -1, 0, 16,
      [[597, 5862, 76413, 81678], [51414, 56679, 127230, 132495], [727, 5992, 76543, 81808], [831, 6096, 76647, 81912]],
      [152359, 157624, 228175, 233440]⟩,
    ⟨-4, -1, 1, 15,
      [[610, 5875, 76426, 81691], [714, 5979, 76530, 81795], [740, 6005, 76556, 81821], [844, 6109, 76660, 81925]],
      [304004, 309269, 379820, 385085]⟩,
    ⟨-4, -1, 2, 14,
      [[623, 5888, 76439, 81704], [649, 5914, 76465, 81730], [727, 5992, 76543, 81808], [766, 6031, 76582, 81847], [857, 6122, 76673, 81938]],
      [152398, 157663, 228214, 233479]⟩,
    ⟨-4, -1, 3, 9,
      [[636, 5901, 76452, 81717], [662, 5927, 76478, 81743], [779, 6044, 76595, 81860], [357, 5622, 25869, 31134], [870, 6135, 76686, 81951]],
      [151989, 157254, 177501, 182766]⟩,
    ⟨-4, -1, 4, 13,
      [[649, 5914, 76465, 81730], [740, 6005, 76556, 81821], [792, 6057, 76608, 81873], [857, 6122, 76673, 81938], [883, 6148, 76699, 81964]],
      [152424, 157689, 228240, 233505]⟩,
    ⟨-4, -1, 5, 9,
      [[662, 5927, 76478, 81743], [753, 6018, 76569, 81834], [805, 6070, 76621, 81886], [870, 6135, 76686, 81951], [896, 6161, 76712, 81977]],
      [152502, 157767, 228318, 233583]⟩,
    ⟨-4, -1, 6, 12,
      [[675, 5940, 76491, 81756], [766, 6031, 76582, 81847], [818, 6083, 76634, 81899], [909, 6174, 76725, 81990]],
      [152450, 157715, 228266, 233531]⟩,
    ⟨-4, -1, 7, 10,
      [[688, 5953, 76504, 81769], [779, 6044, 76595, 81860], [818, 6083, 76634, 81899], [922, 6187, 76738, 82003]],
      [304043, 309308, 379859, 385124]⟩,
    ⟨-4, -1, 8, 11,
      [[701, 5966, 76517, 81782], [792, 6057, 76608, 81873], [805, 6070, 76621, 81886], [935, 6200, 76751, 82016]],
      [304069, 309334, 379885, 385150]⟩,
    ⟨-3, -1, 0, 15,
      [[714, 5979, 76530, 81795], [51531, 56796, 127347, 132612], [844, 6109, 76660, 81925], [948, 6213, 76764, 82029]],
      [152476, 157741, 228292, 233557]⟩,
    ⟨-3, -1, 1, 14,
      [[727, 5992, 76543, 81808], [831, 6096, 76647, 81912], [857, 6122, 76673, 81938], [961, 6226, 76777, 82042]],
      [304121, 309386, 379937, 385202]⟩,
    ⟨-3, -1, 2, 13,
      [[740, 6005, 76556, 81821], [766, 6031, 76582, 81847], [844, 6109, 76660, 81925], [883, 6148, 76699, 81964], [974, 6239, 76790, 82055]],
      [152515, 157780, 228331, 233596]⟩,
    ⟨-3, -1, 3, 8,
      [[753, 6018, 76569, 81834], [779, 6044, 76595, 81860], [896, 6161, 76712, 81977], [240, 5505, 25986, 31251], [987, 6252, 76803, 82068]],
      [151872, 157137, 177618, 182883]⟩,
    ⟨-3, -1, 4, 12,
      [[766, 6031, 76582, 81847], [857, 6122, 76673, 81938], [909, 6174, 76725, 81990], [974, 6239, 76790, 82055], [1000, 6265, 76816, 82081]],
      [152541, 157806, 228357, 233622]⟩,
    ⟨-3, -1, 5, 8,
      [[779, 6044, 76595, 81860], [870, 6135, 76686, 81951], [922, 6187, 76738, 82003], [987, 6252, 76803, 82068], [1013, 6278, 76829, 82094]],
      [152619, 157884, 228435, 233700]⟩,
    ⟨-3, -1, 6, 11,
      [[792, 6057, 76608, 81873], [883, 6148, 76699, 81964], [935, 6200, 76751, 82016], [1026, 6291, 76842, 82107]],
      [152567, 157832, 228383, 233648]⟩,
    ⟨-3, -1, 7, 9,
      [[805, 6070, 76621, 81886], [896, 6161, 76712, 81977], [935, 6200, 76751, 82016], [1039, 6304, 76855, 82120]],
      [304160, 309425, 379976, 385241]⟩,
    ⟨-3, -1, 8, 10,
      [[818, 6083, 76634, 81899], [909, 6174, 76725, 81990], [922, 6187, 76738, 82003], [1052, 6317, 76868, 82133]],
      [304186, 309451, 380002, 385267]⟩,
    ⟨-2, -1, 0, 14,
      [[831, 6096, 76647, 81912], [4252, 51648, 10570, 127464], [961, 6226, 76777, 82042], [1, 1065, 6319, 76881]],
      [152593, 157858, 228409, 233674]⟩,
    ⟨-2, -1, 1, 13,
      [[844, 6109, 76660, 81925], [948, 6213, 76764, 82029], [974, 6239, 76790, 82055], [14, 1078, 6332, 76894]],
      [304238, 309503, 380054, 385319]⟩,
    ⟨-2, -1, 2, 12,
      [[857, 6122, 76673, 81938], [883, 6148, 76699, 81964], [961, 6226, 76777, 82042], [1000, 6265, 76816, 82081], [27, 1091, 6345, 76907]],
      [152632, 157897, 228448, 233713]⟩,
    ⟨-2, -1, 3, 7,
      [[870, 6135, 76686, 81951], [896, 6161, 76712, 81977], [1013, 6278, 76829, 82094], [123, 5388, 26103, 31368], [40, 1104, 6358, 76920]],
      [151755, 157020, 177735, 183000]⟩,
    ⟨-2, -1, 4, 11,
      [[883, 6148, 76699, 81964], [974, 6239, 76790, 82055], [1026, 6291, 76842, 82107], [27, 1091, 6345, 76907], [53, 1117, 6371, 76933]],
      [152658, 157923, 228474, 233739]⟩,
    ⟨-2, -1, 5, 7,
      [[896, 6161, 76712, 81977], [987, 6252, 76803, 82068], [1039, 6304, 76855, 82120], [40, 1104, 6358, 76920], [66, 1130, 6384, 76946]],
      [151672, 152736, 157990, 228552]⟩,
    ⟨-2, -1, 6, 10,
      [[909, 6174, 76725, 81990], [1000, 6265, 76816, 82081], [1052, 6317, 76868, 82133], [79, 1143, 6397, 76959]],
      [152684, 157949, 228500, 233765]⟩,
    ⟨-2, -1, 7, 8,
      [[922, 6187, 76738, 82003], [1013, 6278, 76829, 82094], [1052, 6317, 76868, 82133], [92, 1156, 6410, 76972]],
      [304277, 309542, 380093, 385358]⟩,
    ⟨-2, -1, 8, 9,
      [[935, 6200, 76751, 82016], [1026, 6291, 76842, 82107], [1039, 6304, 76855, 82120], [105, 1169, 6423, 76985]],
      [304303, 309568, 380119, 385384]⟩]⟩]

/-- A packed certificate entry: side bit, test index, coefficient. -/
def cc (n : ℕ) : Bool × ℕ × ℕ := (n % 2 == 1, n / 2 % 8, n / 16)

set_option maxRecDepth 100000 in
def certsData : List (List (List (Bool × ℕ × ℕ))) := [
  [[],[cc 16,cc 20,cc 21],[cc 18,cc 20,cc 21],[cc 18,cc 21],[cc 18,cc 22,cc 21],[cc 16,cc 22,cc 21],[cc 16,cc 21],[cc 16,cc 20,cc 17],[cc 148,cc 17],[cc 150,cc 19],[cc 16,cc 22,cc 19],[cc 150,cc 17],[cc 148,cc 19]],
  [[cc 16,cc 20,cc 37],[],[cc 18,cc 21],[cc 16,cc 20,cc 33],[cc 20,cc 21],[cc 16,cc 21],[cc 16,cc 20,cc 35],[cc 18,cc 19],[cc 20,cc 19],[cc 18,cc 17],[cc 16,cc 19],[cc 144,cc 148,cc 33],[cc 16,cc 17]],
  [[cc 16,cc 20,cc 35],[cc 16,cc 21],[],[cc 18,cc 20,cc 33],[cc 18,cc 21],[cc 20,cc 21],[cc 16,cc 20,cc 37],[cc 16,cc 17],[cc 18,cc 19],[cc 146,cc 148,cc 35],[cc 18,cc 17],[cc 16,cc 19],[cc 20,cc 17]],
  [[cc 20,cc 19],[cc 16,cc 20,cc 21],[cc 16,cc 20,cc 19],[],[cc 18,cc 20,cc 17],[cc 16,cc 20,cc 17],[cc 20,cc 21],[cc 16,cc 20,cc 17],[cc 144,cc 17],[cc 146,cc 19],[cc 18,cc 20,cc 19],[cc 146,cc 17],[cc 144,cc 19]],
  [[cc 16,cc 20,cc 39],[cc 20,cc 21],[cc 16,cc 21],[cc 16,cc 20,cc 35],[],[cc 18,cc 21],[cc 16,cc 20,cc 33],[cc 16,cc 19],[cc 144,cc 148,cc 33],[cc 16,cc 17],[cc 18,cc 19],[cc 20,cc 19],[cc 18,cc 17]],
  [[cc 16,cc 20,cc 33],[cc 18,cc 21],[cc 20,cc 21],[cc 16,cc 20,cc 37],[cc 16,cc 21],[],[cc 18,cc 20,cc 33],[cc 18,cc 17],[cc 16,cc 19],[cc 20,cc 17],[cc 16,cc 17],[cc 18,cc 19],[cc 146,cc 148,cc 35]],
  [[cc 20,cc 17],[cc 18,cc 20,cc 17],[cc 16,cc 20,cc 17],[cc 20,cc 21],[cc 16,cc 20,cc 21],[cc 16,cc 20,cc 19],[],[cc 18,cc 20,cc 19],[cc 146,cc 17],[cc 144,cc 19],[cc 16,cc 20,cc 17],[cc 144,cc 17],[cc 146,cc 19]],
  [[cc 16,cc 18,cc 37],[cc 18,cc 19],[cc 16,cc 17],[cc 16,cc 18,cc 33],[cc 16,cc 21],[cc 16,cc 19],[cc 16,cc 18,cc 35],[],[cc 16,cc 19],[cc 144,cc 146,cc 35],[cc 16,cc 17],[cc 144,cc 146,cc 33],[cc 18,cc 17]],
  [[cc 16,cc 149],[cc 18,cc 21],[cc 18,cc 19],[cc 16,cc 145],[cc 32,cc 146,cc 145],[cc 18,cc 17],[cc 16,cc 147],[cc 18,cc 17],[],[cc 16,cc 19],[cc 32,cc 146,cc 147],[cc 16,cc 17],[cc 32,cc 146,cc 145]],
  [[cc 18,cc 151],[cc 16,cc 19],[cc 144,cc 34,cc 147],[cc 18,cc 147],[cc 16,cc 17],[cc 16,cc 21],[cc 18,cc 145],[cc 144,cc 34,cc 145],[cc 18,cc 17],[],[cc 16,cc 19],[cc 144,cc 34,cc 147],[cc 16,cc 17]],
  [[cc 16,cc 18,cc 39],[cc 16,cc 21],[cc 16,cc 19],[cc 16,cc 18,cc 35],[cc 18,cc 19],[cc 16,cc 17],[cc 16,cc 18,cc 33],[cc 16,cc 17],[cc 144,cc 146,cc 33],[cc 18,cc 17],[],[cc 16,cc 19],[cc 144,cc 146,cc 35]],
  [[cc 16,cc 151],[cc 32,cc 146,cc 145],[cc 18,cc 17],[cc 16,cc 147],[cc 18,cc 21],[cc 18,cc 19],[cc 16,cc 145],[cc 32,cc 146,cc 147],[cc 16,cc 17],[cc 32,cc 146,cc 145],[cc 18,cc 17],[],[cc 16,cc 19]],
  [[cc 18,cc 149],[cc 16,cc 17],[cc 16,cc 21],[cc 18,cc 145],[cc 16,cc 19],[cc 144,cc 34,cc 147],[cc 18,cc 147],[cc 16,cc 19],[cc 144,cc 34,cc 147],[cc 16,cc 17],[cc 144,cc 34,cc 145],[cc 18,cc 17],[]]]

def cfg : GalCert.Cfg 9 := ⟨adj, (0, 0, 6), 9, regsData, certsData, 0, 6⟩

set_option maxHeartbeats 4000000 in
theorem hc : cfg.check = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem hV : cfg.vbound 22 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxHeartbeats 4000000 in
theorem hrec : ∀ k, (([(1, 11), (-1, 10), (-1, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem hgfw : ∀ n < 22 + 2 * cfg.L, ((GalCert.csOfS [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] 0).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem hsmall : ∀ n < 11, GalCert.conv a [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] n = ([1, 3, 5, 4, 5, 4, 5, 4, 5, 3, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P312932

open PowerSeries OMA.S_oeis_a312932 in
theorem OMA.solution : type_of% @OMA.S_oeis_a312932.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    have h := P312932.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    simp (disch := omega) only [Nat.reduceSubDiff, P312932.ha]
    linarith
  · have hD : (X^10 - X^9 - X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^10 + 3*X^9 + 5*X^8 + 4*X^7 + 5*X^6 + 4*X^5 + 5*X^4 + 4*X^3 + 5*X^2 + 3*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 3, 5, 4, 5, 4, 5, 4, 5, 3, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from2 P312932.hc P312932.hV a P312932.ha _ _ 0 11 (by decide) (by decide) P312932.hgfw P312932.hsmall
