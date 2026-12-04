import OMAReductions.R_Erdos101_erdos_101_R54

private lemma r54_lineMap_mem_subspace {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ L) (hq : q ∈ L) (r : ℝ) :
    AffineMap.lineMap p q r ∈ L := by
  rw [AffineMap.lineMap_apply]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem L.direction r (AffineSubspace.vsub_mem_direction hq hp)) hp

private lemma r54_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R54.H1 := by
  intro S B _ L _ p₀ p₁ p₂ p₃ r₁ r₂ hne hr hp₀ hp₃ hp₁ hp₂
  set g := AffineMap.lineMap p₀ p₃ ((1 + r₁ + r₂) / 4)
  have hg_mem : g ∈ L := r54_lineMap_mem_subspace hp₀ hp₃ _
  have hp1_0 : p₁ 0 = (1 - r₁) * p₀ 0 + r₁ * p₃ 0 := by rw [hp₁, r54_lineMap_coord]
  have hp1_1 : p₁ 1 = (1 - r₁) * p₀ 1 + r₁ * p₃ 1 := by rw [hp₁, r54_lineMap_coord]
  have hp2_0 : p₂ 0 = (1 - r₂) * p₀ 0 + r₂ * p₃ 0 := by rw [hp₂, r54_lineMap_coord]
  have hp2_1 : p₂ 1 = (1 - r₂) * p₀ 1 + r₂ * p₃ 1 := by rw [hp₂, r54_lineMap_coord]
  have hg0 : g 0 = (1 - (1 + r₁ + r₂) / 4) * p₀ 0 + ((1 + r₁ + r₂) / 4) * p₃ 0 := r54_lineMap_coord _ _ _ 0
  have hg1 : g 1 = (1 - (1 + r₁ + r₂) / 4) * p₀ 1 + ((1 + r₁ + r₂) / 4) * p₃ 1 := r54_lineMap_coord _ _ _ 1
  have havg0 : 4 * g 0 = p₀ 0 + p₁ 0 + p₂ 0 + p₃ 0 := by rw [hg0, hp1_0, hp2_0]; ring
  have havg1 : 4 * g 1 = p₀ 1 + p₁ 1 + p₂ 1 + p₃ 1 := by rw [hg1, hp1_1, hp2_1]; ring
  have hvar : 4 * (((p₀ 0 - g 0) ^ 2 + (p₀ 1 - g 1) ^ 2) +
        ((p₁ 0 - g 0) ^ 2 + (p₁ 1 - g 1) ^ 2) +
        ((p₂ 0 - g 0) ^ 2 + (p₂ 1 - g 1) ^ 2) +
        ((p₃ 0 - g 0) ^ 2 + (p₃ 1 - g 1) ^ 2)) =
      (2 + (r₁ + r₂ - 1) ^ 2 + 2 * (r₁ - r₂) ^ 2) *
        ((p₃ 0 - p₀ 0) ^ 2 + (p₃ 1 - p₀ 1) ^ 2) := by
    rw [hg0, hg1, hp1_0, hp1_1, hp2_0, hp2_1]
    ring
  have hpos_d : 0 < (p₃ 0 - p₀ 0) ^ 2 + (p₃ 1 - p₀ 1) ^ 2 := by
    by_contra hle
    push_neg at hle
    have h0sq : (p₃ 0 - p₀ 0) ^ 2 = 0 := by
      linarith only [hle, sq_nonneg (p₃ 0 - p₀ 0), sq_nonneg (p₃ 1 - p₀ 1)]
    have h1sq : (p₃ 1 - p₀ 1) ^ 2 = 0 := by
      linarith only [hle, sq_nonneg (p₃ 0 - p₀ 0), sq_nonneg (p₃ 1 - p₀ 1)]
    have h0 : p₃ 0 = p₀ 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp h0sq)
    have h1 : p₃ 1 = p₀ 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h1sq)
    apply hne
    ext i
    fin_cases i
    · exact h0.symm
    · exact h1.symm
  refine ⟨hg_mem, havg0, havg1, hvar, fun Q => ?_⟩
  have hpolar : ((Q 0 - p₀ 0) ^ 2 + (Q 1 - p₀ 1) ^ 2) +
        ((Q 0 - p₁ 0) ^ 2 + (Q 1 - p₁ 1) ^ 2) +
        ((Q 0 - p₂ 0) ^ 2 + (Q 1 - p₂ 1) ^ 2) +
        ((Q 0 - p₃ 0) ^ 2 + (Q 1 - p₃ 1) ^ 2) =
      4 * ((Q 0 - g 0) ^ 2 + (Q 1 - g 1) ^ 2) +
        (((p₀ 0 - g 0) ^ 2 + (p₀ 1 - g 1) ^ 2) +
          ((p₁ 0 - g 0) ^ 2 + (p₁ 1 - g 1) ^ 2) +
          ((p₂ 0 - g 0) ^ 2 + (p₂ 1 - g 1) ^ 2) +
          ((p₃ 0 - g 0) ^ 2 + (p₃ 1 - g 1) ^ 2)) := by
    linear_combination 2 * (Q 0 - g 0) * havg0 + 2 * (Q 1 - g 1) * havg1
  refine ⟨hpolar, ?_⟩
  have hrpos : 0 < (r₁ - r₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr.ne)
  have hcoeff : 2 < 2 + (r₁ + r₂ - 1) ^ 2 + 2 * (r₁ - r₂) ^ 2 := by
    have hsq : 0 ≤ (r₁ + r₂ - 1) ^ 2 := sq_nonneg _
    linarith only [hrpos, hsq]
  have hmul : 2 * ((p₃ 0 - p₀ 0) ^ 2 + (p₃ 1 - p₀ 1) ^ 2) <
      (2 + (r₁ + r₂ - 1) ^ 2 + 2 * (r₁ - r₂) ^ 2) * ((p₃ 0 - p₀ 0) ^ 2 + (p₃ 1 - p₀ 1) ^ 2) :=
    mul_lt_mul_of_pos_right hcoeff hpos_d
  have hq0 : 0 ≤ (Q 0 - g 0) ^ 2 + (Q 1 - g 1) ^ 2 := by positivity
  linarith only [hpolar, hvar, hmul, hq0]
