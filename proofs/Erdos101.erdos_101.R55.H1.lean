import OMAReductions.R_Erdos101_erdos_101_R55

private lemma r55_lineMap_mem_subspace {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ L) (hq : q ∈ L) (r : ℝ) :
    AffineMap.lineMap p q r ∈ L := by
  rw [AffineMap.lineMap_apply]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem L.direction r (AffineSubspace.vsub_mem_direction hq hp)) hp

private lemma r55_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R55.H1 := by
  intro S B _ L₁ _ L₂ _ A B₀ C D hA hC hB hD
  set G₁ := AffineMap.lineMap A C (1 / 2 : ℝ)
  set G₂ := AffineMap.lineMap B₀ D (1 / 2 : ℝ)
  set M₁ := AffineMap.lineMap A B₀ (1 / 2 : ℝ)
  set M₂ := AffineMap.lineMap B₀ C (1 / 2 : ℝ)
  set M₃ := AffineMap.lineMap C D (1 / 2 : ℝ)
  set M₄ := AffineMap.lineMap D A (1 / 2 : ℝ)
  have hG1_mem : G₁ ∈ L₁ := r55_lineMap_mem_subspace hA hC _
  have hG2_mem : G₂ ∈ L₂ := r55_lineMap_mem_subspace hB hD _
  have hmid1 : AffineMap.lineMap M₁ M₃ (1 / 2 : ℝ) = AffineMap.lineMap G₁ G₂ (1 / 2 : ℝ) := by
    ext i
    simp only [G₁, G₂, M₁, M₃, r55_lineMap_coord]
    ring
  have hmid2 : AffineMap.lineMap M₂ M₄ (1 / 2 : ℝ) = AffineMap.lineMap G₁ G₂ (1 / 2 : ℝ) := by
    ext i
    simp only [G₁, G₂, M₂, M₄, r55_lineMap_coord]
    ring
  have harea : 4 * ((M₂ 0 - M₁ 0) * (M₄ 1 - M₁ 1) - (M₂ 1 - M₁ 1) * (M₄ 0 - M₁ 0)) =
      (C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0) := by
    simp only [M₁, M₂, M₄, r55_lineMap_coord]
    ring
  have heuler : ((A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2) +
        ((B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2) +
        ((C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2) +
        ((D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2) =
      ((A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2) +
        ((B₀ 0 - D 0) ^ 2 + (B₀ 1 - D 1) ^ 2) +
        4 * ((G₁ 0 - G₂ 0) ^ 2 + (G₁ 1 - G₂ 1) ^ 2) := by
    simp only [G₁, G₂, r55_lineMap_coord]
    ring
  refine ⟨hG1_mem, hG2_mem, hmid1, hmid2, harea, heuler, fun heq => ?_⟩
  have hsq0 : (G₁ 0 - G₂ 0) ^ 2 + (G₁ 1 - G₂ 1) ^ 2 = 0 := by linarith only [heuler, heq]
  have hG0sq : (G₁ 0 - G₂ 0) ^ 2 = 0 := by
    linarith only [hsq0, sq_nonneg (G₁ 0 - G₂ 0), sq_nonneg (G₁ 1 - G₂ 1)]
  have hG1sq : (G₁ 1 - G₂ 1) ^ 2 = 0 := by
    linarith only [hsq0, sq_nonneg (G₁ 0 - G₂ 0), sq_nonneg (G₁ 1 - G₂ 1)]
  have hG0 : G₁ 0 = G₂ 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hG0sq)
  have hG1 : G₁ 1 = G₂ 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hG1sq)
  have hGeq : G₁ = G₂ := by
    ext i
    fin_cases i
    · exact hG0
    · exact hG1
  exact ⟨hGeq, hG1_mem, hGeq ▸ hG2_mem⟩
