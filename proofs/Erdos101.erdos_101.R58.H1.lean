import OMAReductions.R_Erdos101_erdos_101_R58

private lemma r58_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma r58_dist_lineMap_sub (p₀ p₃ : EuclideanSpace ℝ (Fin 2)) (u v : ℝ) :
    dist (AffineMap.lineMap p₀ p₃ u) (AffineMap.lineMap p₀ p₃ v) = |v - u| * dist p₀ p₃ := by
  have h : AffineMap.lineMap p₀ p₃ v -ᵥ AffineMap.lineMap p₀ p₃ u = (v - u) • (p₃ -ᵥ p₀) := by
    ext i
    simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, r58_lineMap_coord]
    ring
  rw [dist_eq_norm_vsub', h, norm_smul, Real.norm_eq_abs, dist_eq_norm_vsub']

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R58.H1 := by
  constructor
  · intro A B₀ C
    dsimp only
    ring
  · intro S B hB L hL
    constructor
    · intro X Y Z hX hY hZ
      rcases (hB L hL).1 with ⟨p, _, q, _, _, rfl⟩
      obtain ⟨sX, hsX⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hX
      obtain ⟨sY, hsY⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hY
      obtain ⟨sZ, hsZ⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hZ
      rw [← hsX, ← hsY, ← hsZ]
      simp only [r58_lineMap_coord]
      ring
    · intro p₀ p₁ p₂ p₃ r₁ r₂ _ _ hr1 hr12 hr2 hp1 hp2
      rw [hp1, hp2]
      have hd01 : dist p₀ (AffineMap.lineMap p₀ p₃ r₁) = r₁ * dist p₀ p₃ := by
        have h := r58_dist_lineMap_sub p₀ p₃ (0 : ℝ) r₁
        simpa [abs_of_nonneg hr1] using h
      have hd12 : dist (AffineMap.lineMap p₀ p₃ r₁) (AffineMap.lineMap p₀ p₃ r₂) = (r₂ - r₁) * dist p₀ p₃ := by
        rw [r58_dist_lineMap_sub, abs_of_nonneg (by linarith)]
      have hd23 : dist (AffineMap.lineMap p₀ p₃ r₂) p₃ = (1 - r₂) * dist p₀ p₃ := by
        have h := r58_dist_lineMap_sub p₀ p₃ r₂ (1 : ℝ)
        simpa [abs_of_nonneg (by linarith : 0 ≤ 1 - r₂)] using h
      have hd02 : dist p₀ (AffineMap.lineMap p₀ p₃ r₂) = r₂ * dist p₀ p₃ := by
        have h := r58_dist_lineMap_sub p₀ p₃ (0 : ℝ) r₂
        simpa [abs_of_nonneg (by linarith : 0 ≤ r₂)] using h
      have hd13 : dist (AffineMap.lineMap p₀ p₃ r₁) p₃ = (1 - r₁) * dist p₀ p₃ := by
        have h := r58_dist_lineMap_sub p₀ p₃ r₁ (1 : ℝ)
        simpa [abs_of_nonneg (by linarith : 0 ≤ 1 - r₁)] using h
      rw [hd01, hd12, hd23, hd02, hd13]
      constructor <;> ring
