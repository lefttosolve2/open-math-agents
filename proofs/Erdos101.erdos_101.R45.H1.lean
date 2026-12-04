import OMAReductions.R_Erdos101_erdos_101_R45

private lemma r45_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma r45_mem_line_of_rad_axis {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor 4 S)
    {O₁ O₂ U V X : EuclideanSpace ℝ (Fin 2)} {ρ₁ ρ₂ : ℝ}
    (hO : (O₂ 0 - O₁ 0) ^ 2 + (O₂ 1 - O₁ 1) ^ 2 ≠ 0)
    (hUV : U ≠ V) (hU : U ∈ L) (hV : V ∈ L)
    (heU : (U 0 - O₁ 0) ^ 2 + (U 1 - O₁ 1) ^ 2 - ρ₁ =
      (U 0 - O₂ 0) ^ 2 + (U 1 - O₂ 1) ^ 2 - ρ₂)
    (heV : (V 0 - O₁ 0) ^ 2 + (V 1 - O₁ 1) ^ 2 - ρ₁ =
      (V 0 - O₂ 0) ^ 2 + (V 1 - O₂ 1) ^ 2 - ρ₂)
    (heX : (X 0 - O₁ 0) ^ 2 + (X 1 - O₁ 1) ^ 2 - ρ₁ =
      (X 0 - O₂ 0) ^ 2 + (X 1 - O₂ 1) ^ 2 - ρ₂) :
    X ∈ L := by
  have hlinUV : (V 0 - U 0) * (O₂ 0 - O₁ 0) + (V 1 - U 1) * (O₂ 1 - O₁ 1) = 0 := by linarith
  have hlinXU : (X 0 - U 0) * (O₂ 0 - O₁ 0) + (X 1 - U 1) * (O₂ 1 - O₁ 1) = 0 := by linarith
  have hD : (V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2 ≠ 0 := by
    intro h0
    have h0' : U 0 = V 0 := by nlinarith only [h0, sq_nonneg (V 0 - U 0), sq_nonneg (V 1 - U 1)]
    have h1' : U 1 = V 1 := by nlinarith only [h0, sq_nonneg (V 0 - U 0), sq_nonneg (V 1 - U 1)]
    apply hUV; ext i; fin_cases i
    · exact h0'
    · exact h1'
  have hdet_mul :
      ((O₂ 0 - O₁ 0) ^ 2 + (O₂ 1 - O₁ 1) ^ 2) *
        ((X 0 - U 0) * (V 1 - U 1) - (X 1 - U 1) * (V 0 - U 0)) = 0 := by
    linear_combination
      ((O₂ 0 - O₁ 0) * (V 1 - U 1) - (O₂ 1 - O₁ 1) * (V 0 - U 0)) * hlinXU -
      ((O₂ 0 - O₁ 0) * (X 1 - U 1) - (O₂ 1 - O₁ 1) * (X 0 - U 0)) * hlinUV
  have hdet : (X 0 - U 0) * (V 1 - U 1) - (X 1 - U 1) * (V 0 - U 0) = 0 :=
    (mul_eq_zero.mp hdet_mul).resolve_left hO
  set t := ((X 0 - U 0) * (V 0 - U 0) + (X 1 - U 1) * (V 1 - U 1)) /
    ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2)
  have hX0 : X 0 = (AffineMap.lineMap U V t) 0 := by
    rw [r45_lineMap_coord]; dsimp only [t]; field_simp [hD]; linear_combination (V 1 - U 1) * hdet
  have hX1 : X 1 = (AffineMap.lineMap U V t) 1 := by
    rw [r45_lineMap_coord]; dsimp only [t]; field_simp [hD]; linear_combination -(V 0 - U 0) * hdet
  have hXeq : X = AffineMap.lineMap U V t := by
    ext i; fin_cases i
    · exact hX0
    · exact hX1
  rw [hXeq, AffineMap.lineMap_apply]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem L.direction t (AffineSubspace.vsub_mem_direction hV hU)) hU

private lemma r45_rad_axis_eq_of_mem {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor 4 S)
    {O₁ O₂ U V X : EuclideanSpace ℝ (Fin 2)} {ρ₁ ρ₂ : ℝ}
    (hUV : U ≠ V) (hU : U ∈ L) (hV : V ∈ L) (hX : X ∈ L)
    (heU : (U 0 - O₁ 0) ^ 2 + (U 1 - O₁ 1) ^ 2 - ρ₁ =
      (U 0 - O₂ 0) ^ 2 + (U 1 - O₂ 1) ^ 2 - ρ₂)
    (heV : (V 0 - O₁ 0) ^ 2 + (V 1 - O₁ 1) ^ 2 - ρ₁ =
      (V 0 - O₂ 0) ^ 2 + (V 1 - O₂ 1) ^ 2 - ρ₂) :
    (X 0 - O₁ 0) ^ 2 + (X 1 - O₁ 1) ^ 2 - ρ₁ =
      (X 0 - O₂ 0) ^ 2 + (X 1 - O₂ 1) ^ 2 - ρ₂ := by
  rcases hL.1 with ⟨p, _, q, _, _, rfl⟩
  obtain ⟨sU, hsU⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hU
  obtain ⟨sV, hsV⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hV
  obtain ⟨sX, hsX⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hX
  have hsne : sV - sU ≠ 0 := by
    intro h0; have : sU = sV := by linarith
    rw [← hsU, ← hsV, this] at hUV; exact hUV rfl
  set t := (sX - sU) / (sV - sU)
  have hX0 : X 0 = (1 - t) * U 0 + t * V 0 := by
    rw [← hsX, ← hsU, ← hsV, r45_lineMap_coord, r45_lineMap_coord, r45_lineMap_coord]
    dsimp only [t]; field_simp [hsne]; ring
  have hX1 : X 1 = (1 - t) * U 1 + t * V 1 := by
    rw [← hsX, ← hsU, ← hsV, r45_lineMap_coord, r45_lineMap_coord, r45_lineMap_coord]
    dsimp only [t]; field_simp [hsne]; ring
  rw [hX0, hX1]
  linear_combination (1 - t) * heU + t * heV

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R45.H1 := by
  intro S B hB
  constructor
  · intro O P Q ρ t hP hQ
    rw [r45_lineMap_coord, r45_lineMap_coord]
    linear_combination (1 - t) * hP + t * hQ
  · intro O₁ O₂ O₃ ρ₁ ρ₂ ρ₃ hΔ L₁₂ hL₁₂ L₂₃ hL₂₃ L₃₁ hL₃₁
      U₁₂ V₁₂ U₂₃ V₂₃ U₃₁ V₃₁ hUV12 hU12 hV12 heU12 heV12
      hUV23 hU23 hV23 heU23 heV23 hUV31 hU31 hV31 heU31 heV31
    have hO12 : (O₂ 0 - O₁ 0) ^ 2 + (O₂ 1 - O₁ 1) ^ 2 ≠ 0 := by
      intro h0
      have h0' : O₂ 0 - O₁ 0 = 0 := by nlinarith only [h0, sq_nonneg (O₂ 0 - O₁ 0), sq_nonneg (O₂ 1 - O₁ 1)]
      have h1' : O₂ 1 - O₁ 1 = 0 := by nlinarith only [h0, sq_nonneg (O₂ 0 - O₁ 0), sq_nonneg (O₂ 1 - O₁ 1)]
      apply hΔ; linear_combination (O₃ 1 - O₁ 1) * h0' - (O₃ 0 - O₁ 0) * h1'
    have hO23 : (O₃ 0 - O₂ 0) ^ 2 + (O₃ 1 - O₂ 1) ^ 2 ≠ 0 := by
      intro h0
      have h0' : O₃ 0 - O₂ 0 = 0 := by nlinarith only [h0, sq_nonneg (O₃ 0 - O₂ 0), sq_nonneg (O₃ 1 - O₂ 1)]
      have h1' : O₃ 1 - O₂ 1 = 0 := by nlinarith only [h0, sq_nonneg (O₃ 0 - O₂ 0), sq_nonneg (O₃ 1 - O₂ 1)]
      apply hΔ; linear_combination (O₂ 0 - O₁ 0) * h1' - (O₂ 1 - O₁ 1) * h0'
    have hO31 : (O₁ 0 - O₃ 0) ^ 2 + (O₁ 1 - O₃ 1) ^ 2 ≠ 0 := by
      intro h0
      have h0' : O₁ 0 - O₃ 0 = 0 := by nlinarith only [h0, sq_nonneg (O₁ 0 - O₃ 0), sq_nonneg (O₁ 1 - O₃ 1)]
      have h1' : O₁ 1 - O₃ 1 = 0 := by nlinarith only [h0, sq_nonneg (O₁ 0 - O₃ 0), sq_nonneg (O₁ 1 - O₃ 1)]
      apply hΔ; linear_combination -(O₂ 0 - O₁ 0) * h1' + (O₂ 1 - O₁ 1) * h0'
    set d := 2 * ((O₂ 0 - O₁ 0) * (O₃ 1 - O₁ 1) - (O₂ 1 - O₁ 1) * (O₃ 0 - O₁ 0))
    have hd : d ≠ 0 := mul_ne_zero (by norm_num) hΔ
    set c12 := (O₂ 0 ^ 2 + O₂ 1 ^ 2 - ρ₂) - (O₁ 0 ^ 2 + O₁ 1 ^ 2 - ρ₁)
    set c13 := (O₃ 0 ^ 2 + O₃ 1 ^ 2 - ρ₃) - (O₁ 0 ^ 2 + O₁ 1 ^ 2 - ρ₁)
    let R : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 =>
        if i = 0 then (c12 * (O₃ 1 - O₁ 1) - c13 * (O₂ 1 - O₁ 1)) / d
        else ((O₂ 0 - O₁ 0) * c13 - (O₃ 0 - O₁ 0) * c12) / d)
    have hR0 : R 0 = (c12 * (O₃ 1 - O₁ 1) - c13 * (O₂ 1 - O₁ 1)) / d := by simp [R]
    have hR1 : R 1 = ((O₂ 0 - O₁ 0) * c13 - (O₃ 0 - O₁ 0) * c12) / d := by simp [R]
    have hlin12 : 2 * (O₂ 0 - O₁ 0) * R 0 + 2 * (O₂ 1 - O₁ 1) * R 1 = c12 := by
      rw [hR0, hR1]; field_simp [hd]; dsimp only [d]; ring
    have hlin13 : 2 * (O₃ 0 - O₁ 0) * R 0 + 2 * (O₃ 1 - O₁ 1) * R 1 = c13 := by
      rw [hR0, hR1]; field_simp [hd]; dsimp only [d]; ring
    have heR12 : (R 0 - O₁ 0) ^ 2 + (R 1 - O₁ 1) ^ 2 - ρ₁ =
        (R 0 - O₂ 0) ^ 2 + (R 1 - O₂ 1) ^ 2 - ρ₂ := by
      dsimp only [c12] at hlin12; linarith
    have heR13 : (R 0 - O₁ 0) ^ 2 + (R 1 - O₁ 1) ^ 2 - ρ₁ =
        (R 0 - O₃ 0) ^ 2 + (R 1 - O₃ 1) ^ 2 - ρ₃ := by
      dsimp only [c13] at hlin13; linarith
    have heR23 : (R 0 - O₂ 0) ^ 2 + (R 1 - O₂ 1) ^ 2 - ρ₂ =
        (R 0 - O₃ 0) ^ 2 + (R 1 - O₃ 1) ^ 2 - ρ₃ := by linarith
    have heR31 : (R 0 - O₃ 0) ^ 2 + (R 1 - O₃ 1) ^ 2 - ρ₃ =
        (R 0 - O₁ 0) ^ 2 + (R 1 - O₁ 1) ^ 2 - ρ₁ := heR13.symm
    refine ⟨R,
      r45_mem_line_of_rad_axis (hB L₁₂ hL₁₂) hO12 hUV12 hU12 hV12 heU12 heV12 heR12,
      r45_mem_line_of_rad_axis (hB L₂₃ hL₂₃) hO23 hUV23 hU23 hV23 heU23 heV23 heR23,
      r45_mem_line_of_rad_axis (hB L₃₁ hL₃₁) hO31 hUV31 hU31 hV31 heU31 heV31 heR31, ?_⟩
    intro R' hR'12 hR'23
    have e1 := r45_rad_axis_eq_of_mem (hB L₁₂ hL₁₂) hUV12 hU12 hV12 hR'12 heU12 heV12
    have e2 := r45_rad_axis_eq_of_mem (hB L₂₃ hL₂₃) hUV23 hU23 hV23 hR'23 heU23 heV23
    have eq1 : 2 * (O₂ 0 - O₁ 0) * (R' 0 - R 0) + 2 * (O₂ 1 - O₁ 1) * (R' 1 - R 1) = 0 := by linarith
    have eq2 : 2 * (O₃ 0 - O₁ 0) * (R' 0 - R 0) + 2 * (O₃ 1 - O₁ 1) * (R' 1 - R 1) = 0 := by linarith
    have h0eq : R' 0 = R 0 := by
      have h0 : d * (R' 0 - R 0) = 0 := by
        dsimp only [d]; linear_combination (O₃ 1 - O₁ 1) * eq1 - (O₂ 1 - O₁ 1) * eq2
      linarith [(mul_eq_zero.mp h0).resolve_left hd]
    have h1eq : R' 1 = R 1 := by
      have h1 : d * (R' 1 - R 1) = 0 := by
        dsimp only [d]; linear_combination -(O₃ 0 - O₁ 0) * eq1 + (O₂ 0 - O₁ 0) * eq2
      linarith [(mul_eq_zero.mp h1).resolve_left hd]
    ext i; fin_cases i
    · exact h0eq
    · exact h1eq
