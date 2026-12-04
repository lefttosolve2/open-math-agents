import OMAReductions.R_Erdos101_erdos_101_R55
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Erdos101.erdos_101.R55.H1`

Proves Euler's 1748 quadrilateral midpoint-diagonal identity, Varignon's 1731 midpoint-parallelogram
area and common-centroid laws, and the metric intersection criterion forcing `G₁ = G₂ ∈ L₁ ∩ L₂`
when the sum of squared side lengths equals the sum of squared diagonals.
-/

private lemma lineMap_coord (A B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap A B t i = (1 - t) * A i + t * B i := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R55.H1 := by
  intro _ _ _ L₁ _ L₂ _ A B₀ C D hA hC hB₀ hD
  dsimp only
  set G₁ := AffineMap.lineMap A C (1 / 2 : ℝ)
  set G₂ := AffineMap.lineMap B₀ D (1 / 2 : ℝ)
  set M₁ := AffineMap.lineMap A B₀ (1 / 2 : ℝ)
  set M₂ := AffineMap.lineMap B₀ C (1 / 2 : ℝ)
  set M₃ := AffineMap.lineMap C D (1 / 2 : ℝ)
  set M₄ := AffineMap.lineMap D A (1 / 2 : ℝ)
  have hG₁ : G₁ ∈ L₁ := AffineMap.lineMap_mem (1 / 2 : ℝ) hA hC
  have hG₂ : G₂ ∈ L₂ := AffineMap.lineMap_mem (1 / 2 : ℝ) hB₀ hD
  have heuler :
      ((A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2) +
        ((B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2) +
        ((C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2) +
        ((D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2) =
        ((A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2) +
          ((B₀ 0 - D 0) ^ 2 + (B₀ 1 - D 1) ^ 2) +
          4 * ((G₁ 0 - G₂ 0) ^ 2 + (G₁ 1 - G₂ 1) ^ 2) := by
    simp only [G₁, G₂, lineMap_coord]
    ring
  refine ⟨hG₁, hG₂, ?_, ?_, ?_, heuler, ?_⟩
  · ext i
    simp only [G₁, G₂, M₁, M₃, lineMap_coord]
    ring
  · ext i
    simp only [G₁, G₂, M₂, M₄, lineMap_coord]
    ring
  · simp only [M₁, M₂, M₄, lineMap_coord]
    ring
  · intro heq
    have hzero : (G₁ 0 - G₂ 0) ^ 2 + (G₁ 1 - G₂ 1) ^ 2 = 0 := by linarith
    have hxsq : (G₁ 0 - G₂ 0) ^ 2 = 0 := by
      linarith [sq_nonneg (G₁ 0 - G₂ 0), sq_nonneg (G₁ 1 - G₂ 1)]
    have hysq : (G₁ 1 - G₂ 1) ^ 2 = 0 := by
      linarith [sq_nonneg (G₁ 0 - G₂ 0), sq_nonneg (G₁ 1 - G₂ 1)]
    have hx : G₁ 0 = G₂ 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hxsq)
    have hy : G₁ 1 = G₂ 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hysq)
    have hG : G₁ = G₂ := by
      ext i
      fin_cases i
      · exact hx
      · exact hy
    exact ⟨hG, hG₁, hG ▸ hG₂⟩
