import OMAReductions.R_Erdos101_erdos_101_R58

-- Step Erdos101.erdos_101.R58.H1: hypothesis H1 of reduction Erdos101.erdos_101.R58
-- Credit: @ryanchard
-- The helper lemma lineMap_coord follows the same-named lemma used in other proofs/Erdos101.erdos_101.R5x.H1.lean files.

namespace OMA.P_Erdos101_R58_H1

lemma lineMap_coord (a b : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

end OMA.P_Erdos101_R58_H1

open OMA.P_Erdos101_R58_H1 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R58.H1 := by
  refine ⟨?_, ?_⟩
  · intro A B₀ C
    simp only
    ring
  · intro S B hB L hL
    obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := hB L hL
    refine ⟨?_, ?_⟩
    · intro X Y Z hX hY hZ
      obtain ⟨x, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hX
      obtain ⟨y, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hY
      obtain ⟨z, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hZ
      simp only [lineMap_coord]
      ring
    · intro p₀ p₁ p₂ p₃ r₁ r₂ _ _ h0 h12 h2 e1 e2
      subst e1 e2
      have d01 : dist p₀ (AffineMap.lineMap p₀ p₃ r₁) = r₁ * dist p₀ p₃ := by
        rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg h0]
      have d02 : dist p₀ (AffineMap.lineMap p₀ p₃ r₂) = r₂ * dist p₀ p₃ := by
        rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg (le_trans h0 h12)]
      have d12 : dist (AffineMap.lineMap p₀ p₃ r₁) (AffineMap.lineMap p₀ p₃ r₂)
          = (r₂ - r₁) * dist p₀ p₃ := by
        rw [dist_lineMap_lineMap, Real.dist_eq, abs_of_nonpos (by linarith)]
        ring
      have d13 : dist (AffineMap.lineMap p₀ p₃ r₁) p₃ = (1 - r₁) * dist p₀ p₃ := by
        rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have d23 : dist (AffineMap.lineMap p₀ p₃ r₂) p₃ = (1 - r₂) * dist p₀ p₃ := by
        rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      rw [d01, d02, d12, d13, d23]
      constructor <;> ring
