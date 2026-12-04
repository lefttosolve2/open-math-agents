import OMAStatements.S_mo_180147
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The first and fourth segments would meet if a same-axis nonincrease were
immediately followed by a weak increase on the other axis. -/
namespace MO180147

open OMA.S_mo_180147

private def IsCardinalDirection (v : ℝ × ℝ) : Prop :=
  v = (1, 0) ∨ v = (0, 1) ∨ v = (-1, 0) ∨ v = (0, -1)

private theorem pointAlong (x u : ℝ × ℝ) {length offset : ℝ}
    (hlength : 0 < length) (hoffset : 0 ≤ offset) (hbounded : offset ≤ length) :
    x + offset • u ∈ segment ℝ x (x + length • u) := by
  rw [segment_eq_image']
  refine ⟨offset / length, ⟨div_nonneg hoffset hlength.le,
    (div_le_one hlength).2 hbounded⟩, ?_⟩
  simp [smul_smul, div_mul_cancel₀ offset hlength.ne']

private theorem crossedEdges (x u v : ℝ × ℝ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hca : c ≤ a) (hbd : b ≤ d) :
    ¬ Disjoint (segment ℝ x (x + a • u))
      (segment ℝ (x + a • u + b • v - c • u) (x + a • u + b • v - c • u - d • v)) := by
  intro h
  let y := x + (a - c) • u
  have hy : y ∈ segment ℝ x (x + a • u) :=
    pointAlong x u ha (sub_nonneg.mpr hca) (by linarith)
  have hy' : y ∈ segment ℝ (x + a • u + b • v - c • u)
      (x + a • u + b • v - c • u - d • v) := by
    have hmem := pointAlong (x + a • u + b • v - c • u) (-v)
      (lt_of_lt_of_le hb hbd) hb.le hbd
    simp only [smul_neg, ← sub_eq_add_neg] at hmem
    have hyEq : x + a • u + b • v - c • u - b • v = y := by
      dsimp [y]
      rw [sub_smul]
      abel
    exact hyEq ▸ hmem
  exact Set.disjoint_left.mp h hy hy'

private theorem twiceLeft (v : ℝ × ℝ) : left (left v) = -v := by
  ext <;> simp [left]

private theorem lengthEq (p : ℕ → ℤ × ℤ) (i : ℕ) (d : ℝ × ℝ) {l : ℝ}
    (hd : IsCardinalDirection d) (hl : 0 ≤ l)
    (hstep : latticePoint (p (i + 1)) = latticePoint (p i) + l • d) :
    edgeLength p i = l := by
  have hdifference : latticePoint (p (i + 1)) - latticePoint (p i) = l • d := by
    rw [hstep, add_sub_cancel_left]
  unfold edgeLength
  rw [hdifference]
  rcases hd with (rfl | rfl | rfl | rfl) <;>
    simp [Prod.smul_mk, smul_eq_mul, Real.sqrt_sq, hl]

private theorem monotoneAfterDecrease (n : ℕ) (p : ℕ → ℤ × ℤ) (dir : ℕ → ℝ × ℝ) (len : ℕ → ℝ)
    (hd : ∀ i, i < n → IsCardinalDirection (dir i))
    (hpos : ∀ i, i < n → 0 < len i)
    (hstep : ∀ i, i < n →
      latticePoint (p (i + 1)) = latticePoint (p i) + len i • dir i)
    (hleft : ∀ i, i + 1 < n → dir (i + 1) = left (dir i))
    (hsimple : ∀ i j, i + 1 < j → j < n → Disjoint (edge p i) (edge p j)) :
    ∀ i j, i < j → j + 2 < n → edgeLength p (i + 2) ≤ edgeLength p i →
      edgeLength p (j + 2) < edgeLength p j := by
  have hlen : ∀ k, k < n → edgeLength p k = len k :=
    fun k hk => lengthEq p k (dir k) (hd k hk) (hpos k hk).le (hstep k hk)
  have hnext : ∀ k, k + 3 < n → len (k + 2) ≤ len k → len (k + 3) < len (k + 1) := by
    intro k hk hsmall
    by_contra! hlarge
    have hd₂ : dir (k + 2) = -dir k := by
      rw [hleft (k + 1) (by omega), hleft k (by omega), twiceLeft]
    have hd₃ : dir (k + 3) = -dir (k + 1) := by
      rw [hleft (k + 2) (by omega), hleft (k + 1) (by omega), twiceLeft]
    have hcross := crossedEdges (latticePoint (p k)) (dir k) (dir (k + 1))
      (hpos k (by omega)) (hpos (k + 1) (by omega)) (hpos (k + 2) (by omega))
      hsmall hlarge
    have hsep := hsimple k (k + 3) (by omega) hk
    unfold edge at hsep
    rw [hstep (k + 3) hk, hstep (k + 2) (by omega),
      hstep (k + 1) (by omega), hstep k (by omega), hd₂, hd₃] at hsep
    simp only [smul_neg, ← sub_eq_add_neg] at hsep
    exact hcross hsep
  intro i j hij hj hi
  rw [hlen (i + 2) (by omega), hlen i (by omega)] at hi
  rw [hlen (j + 2) hj, hlen j (by omega)]
  induction j with
  | zero => omega
  | succ j ih =>
      have hbound : j + 3 < n := by omega
      apply hnext j hbound
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with heq | hlt
      · simpa only [← heq] using hi
      · exact (ih hlt (by omega)).le


private theorem positiveStep (a b : ℤ × ℤ) (h : AxisEdge a b) :
    ∃ l : ℝ, 0 < l ∧ IsCardinalDirection (heading a b) ∧
      latticePoint b = latticePoint a + l • heading a b := by
  rcases h with ⟨hne, hy⟩ | ⟨hx, hne⟩
  · rcases lt_or_gt_of_ne hne with hx | hx
    · have hxReal : (a.1 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hx
      refine ⟨(b.1 : ℝ) - (a.1 : ℝ), sub_pos.mpr hxReal, ?_, ?_⟩
      · simp [heading, hx, IsCardinalDirection]
      · ext <;> simp [heading, latticePoint, hx, hy, Prod.smul_mk, smul_eq_mul] <;> ring
    · have hxReal : (b.1 : ℝ) < (a.1 : ℝ) := by exact_mod_cast hx
      refine ⟨(a.1 : ℝ) - (b.1 : ℝ), sub_pos.mpr hxReal, ?_, ?_⟩
      · simp [heading, hx, hx.not_gt, IsCardinalDirection]
      · ext <;> simp [heading, latticePoint, hx, hx.not_gt, hy, Prod.smul_mk, smul_eq_mul] <;> ring
  · rcases lt_or_gt_of_ne hne with hy | hy
    · have hyReal : (a.2 : ℝ) < (b.2 : ℝ) := by exact_mod_cast hy
      refine ⟨(b.2 : ℝ) - (a.2 : ℝ), sub_pos.mpr hyReal, ?_, ?_⟩
      · simp [heading, hx, hy, IsCardinalDirection]
      · ext <;> simp [heading, latticePoint, hx, hy, Prod.smul_mk, smul_eq_mul] <;> ring
    · have hyReal : (b.2 : ℝ) < (a.2 : ℝ) := by exact_mod_cast hy
      refine ⟨(a.2 : ℝ) - (b.2 : ℝ), sub_pos.mpr hyReal, ?_, ?_⟩
      · simp [heading, hx, hy.not_gt, IsCardinalDirection]
      · ext <;> simp [heading, latticePoint, hx, hy.not_gt, Prod.smul_mk, smul_eq_mul] <;> ring

/-- The endpoints determine a nonconstant horizontal or vertical segment. -/
def AxisEdge (a b : ℤ × ℤ) : Prop :=
  (a.1 ≠ b.1 ∧ a.2 = b.2) ∨ (a.1 = b.1 ∧ a.2 ≠ b.2)

/-- The unit direction of an axis-parallel displacement from `a` to `b`. -/
def heading (a b : ℤ × ℤ) : ℝ × ℝ :=
  if a.1 < b.1 then (1, 0)
  else if b.1 < a.1 then (-1, 0)
  else if a.2 < b.2 then (0, 1)
  else (0, -1)

theorem main :
    ∀ (n : ℕ) (p : ℕ → ℤ × ℤ),
      (∀ i, i < n → AxisEdge (p i) (p (i + 1))) →
      (∀ i, i + 1 < n →
        heading (p (i + 1)) (p (i + 2)) = left (heading (p i) (p (i + 1)))) →
      (∀ i j, i + 1 < j → j < n → Disjoint (edge p i) (edge p j)) →
      ∀ i j, i < j → j + 2 < n → edgeLength p (i + 2) ≤ edgeLength p i →
        edgeLength p (j + 2) < edgeLength p j := by
  intro n p haxis hleft hsimple
  let dir : ℕ → ℝ × ℝ := fun i => heading (p i) (p (i + 1))
  have hdata (i : ℕ) (hi : i < n) :
      IsCardinalDirection (dir i) ∧ 0 < edgeLength p i ∧
        latticePoint (p (i + 1)) = latticePoint (p i) + edgeLength p i • dir i := by
    obtain ⟨l, hpos, hcard, hstep⟩ := positiveStep (p i) (p (i + 1)) (haxis i hi)
    rw [lengthEq p i (dir i) hcard hpos.le hstep]
    exact ⟨hcard, hpos, hstep⟩
  exact monotoneAfterDecrease n p dir (edgeLength p) (fun i hi => (hdata i hi).1)
    (fun i hi => (hdata i hi).2.1) (fun i hi => (hdata i hi).2.2) hleft hsimple

end MO180147

theorem OMA.solution : type_of% @OMA.S_mo_180147.main :=
  MO180147.main
