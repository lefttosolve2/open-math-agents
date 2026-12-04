import OMAReductions.R_Erdos101_erdos_101_R48

private lemma r48_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma r48_mem_line_of_perp_pair {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor 4 S)
    {A X Y : EuclideanSpace ℝ (Fin 2)} {nx ny : ℝ}
    (hn : nx ^ 2 + ny ^ 2 ≠ 0)
    (hA : A ∈ L) (hX : X ∈ L) (hXA : X ≠ A)
    (hXperp : (X 0 - A 0) * nx + (X 1 - A 1) * ny = 0)
    (hYperp : (Y 0 - A 0) * nx + (Y 1 - A 1) * ny = 0) :
    Y ∈ L := by
  have hD : (X 0 - A 0) ^ 2 + (X 1 - A 1) ^ 2 ≠ 0 := by
    intro h0
    have h0' : X 0 = A 0 := by nlinarith only [h0, sq_nonneg (X 0 - A 0), sq_nonneg (X 1 - A 1)]
    have h1' : X 1 = A 1 := by nlinarith only [h0, sq_nonneg (X 0 - A 0), sq_nonneg (X 1 - A 1)]
    apply hXA; ext i; fin_cases i
    · exact h0'
    · exact h1'
  have hdet_mul :
      (nx ^ 2 + ny ^ 2) * ((Y 0 - A 0) * (X 1 - A 1) - (Y 1 - A 1) * (X 0 - A 0)) = 0 := by
    linear_combination
      (nx * (X 1 - A 1) - ny * (X 0 - A 0)) * hYperp -
      (nx * (Y 1 - A 1) - ny * (Y 0 - A 0)) * hXperp
  have hdet : (Y 0 - A 0) * (X 1 - A 1) - (Y 1 - A 1) * (X 0 - A 0) = 0 :=
    (mul_eq_zero.mp hdet_mul).resolve_left hn
  set t := ((Y 0 - A 0) * (X 0 - A 0) + (Y 1 - A 1) * (X 1 - A 1)) /
    ((X 0 - A 0) ^ 2 + (X 1 - A 1) ^ 2)
  have hY0 : Y 0 = (AffineMap.lineMap A X t) 0 := by
    rw [r48_lineMap_coord]; dsimp only [t]; field_simp [hD]; linear_combination (X 1 - A 1) * hdet
  have hY1 : Y 1 = (AffineMap.lineMap A X t) 1 := by
    rw [r48_lineMap_coord]; dsimp only [t]; field_simp [hD]; linear_combination -(X 0 - A 0) * hdet
  have hYeq : Y = AffineMap.lineMap A X t := by
    ext i; fin_cases i
    · exact hY0
    · exact hY1
  rw [hYeq, AffineMap.lineMap_apply]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem L.direction t (AffineSubspace.vsub_mem_direction hX hA)) hA

private lemma r48_perp_of_mem_pair {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor 4 S)
    {A X Y : EuclideanSpace ℝ (Fin 2)} {nx ny : ℝ}
    (hA : A ∈ L) (hX : X ∈ L) (hXA : X ≠ A) (hY : Y ∈ L)
    (hXperp : (X 0 - A 0) * nx + (X 1 - A 1) * ny = 0) :
    (Y 0 - A 0) * nx + (Y 1 - A 1) * ny = 0 := by
  rcases hL.1 with ⟨p, _, q, _, _, rfl⟩
  obtain ⟨sA, hsA⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hA
  obtain ⟨sX, hsX⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hX
  obtain ⟨sY, hsY⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hY
  have hsne : sX - sA ≠ 0 := by
    intro h0; have : sX = sA := by linarith
    rw [← hsX, ← hsA, this] at hXA; exact hXA rfl
  set t := (sY - sA) / (sX - sA)
  have hY0 : Y 0 - A 0 = t * (X 0 - A 0) := by
    rw [← hsY, ← hsA, ← hsX, r48_lineMap_coord, r48_lineMap_coord, r48_lineMap_coord]
    dsimp only [t]; field_simp [hsne]; ring
  have hY1 : Y 1 - A 1 = t * (X 1 - A 1) := by
    rw [← hsY, ← hsA, ← hsX, r48_lineMap_coord, r48_lineMap_coord, r48_lineMap_coord]
    dsimp only [t]; field_simp [hsne]; ring
  rw [hY0, hY1]
  linear_combination t * hXperp

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R48.H1 := by
  intro S B hB A B₀ C hΔ
  set d := 2 * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0))
  have hd : d ≠ 0 := mul_ne_zero (by norm_num) hΔ
  set cB := (B₀ 0 ^ 2 + B₀ 1 ^ 2) - (A 0 ^ 2 + A 1 ^ 2)
  set cC := (C 0 ^ 2 + C 1 ^ 2) - (A 0 ^ 2 + A 1 ^ 2)
  let O : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 =>
      if i = 0 then (cB * (C 1 - A 1) - cC * (B₀ 1 - A 1)) / d
      else ((B₀ 0 - A 0) * cC - (C 0 - A 0) * cB) / d)
  have hO0 : O 0 = (cB * (C 1 - A 1) - cC * (B₀ 1 - A 1)) / d := by simp [O]
  have hO1 : O 1 = ((B₀ 0 - A 0) * cC - (C 0 - A 0) * cB) / d := by simp [O]
  let H : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 =>
      if i = 0 then A 0 + B₀ 0 + C 0 - 2 * O 0
      else A 1 + B₀ 1 + C 1 - 2 * O 1)
  have hH0 : H 0 = A 0 + B₀ 0 + C 0 - 2 * O 0 := by simp [H]
  have hH1 : H 1 = A 1 + B₀ 1 + C 1 - 2 * O 1 := by simp [H]
  have hlinB : 2 * (B₀ 0 - A 0) * O 0 + 2 * (B₀ 1 - A 1) * O 1 = cB := by
    rw [hO0, hO1]; field_simp [hd]; dsimp only [d]; ring
  have hlinC : 2 * (C 0 - A 0) * O 0 + 2 * (C 1 - A 1) * O 1 = cC := by
    rw [hO0, hO1]; field_simp [hd]; dsimp only [d]; ring
  have hOB : (B₀ 0 - O 0) ^ 2 + (B₀ 1 - O 1) ^ 2 = (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 := by
    dsimp only [cB] at hlinB; linarith
  have hOC : (C 0 - O 0) ^ 2 + (C 1 - O 1) ^ 2 = (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 := by
    dsimp only [cC] at hlinC; linarith
  refine ⟨O, H, hOB, hOC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r48_lineMap_coord, hH0]; ring
  · rw [r48_lineMap_coord, hH1]; ring
  · rw [r48_lineMap_coord, r48_lineMap_coord, r48_lineMap_coord, r48_lineMap_coord, hH0, hH1]; ring
  · rw [r48_lineMap_coord, r48_lineMap_coord, r48_lineMap_coord, r48_lineMap_coord, hH0, hH1]; linarith
  · rw [r48_lineMap_coord, r48_lineMap_coord, r48_lineMap_coord, r48_lineMap_coord, hH0, hH1]; linarith
  · intro L₁ hL₁ L₂ hL₂ L₃ hL₃ X₁ X₂ X₃ hA1 hX1 hX1A hp1 hB2 hX2 hX2B hp2 hC3 hX3 hX3C hp3
    have hn1 : (C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2 ≠ 0 := by
      intro h0
      have h0' : C 0 - B₀ 0 = 0 := by nlinarith only [h0, sq_nonneg (C 0 - B₀ 0), sq_nonneg (C 1 - B₀ 1)]
      have h1' : C 1 - B₀ 1 = 0 := by nlinarith only [h0, sq_nonneg (C 0 - B₀ 0), sq_nonneg (C 1 - B₀ 1)]
      apply hΔ; linear_combination (B₀ 0 - A 0) * h1' - (B₀ 1 - A 1) * h0'
    have hn2 : (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 ≠ 0 := by
      intro h0
      have h0' : A 0 - C 0 = 0 := by nlinarith only [h0, sq_nonneg (A 0 - C 0), sq_nonneg (A 1 - C 1)]
      have h1' : A 1 - C 1 = 0 := by nlinarith only [h0, sq_nonneg (A 0 - C 0), sq_nonneg (A 1 - C 1)]
      apply hΔ; linear_combination -(B₀ 0 - A 0) * h1' + (B₀ 1 - A 1) * h0'
    have hn3 : (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2 ≠ 0 := by
      intro h0
      have h0' : B₀ 0 - A 0 = 0 := by nlinarith only [h0, sq_nonneg (B₀ 0 - A 0), sq_nonneg (B₀ 1 - A 1)]
      have h1' : B₀ 1 - A 1 = 0 := by nlinarith only [h0, sq_nonneg (B₀ 0 - A 0), sq_nonneg (B₀ 1 - A 1)]
      apply hΔ; linear_combination (C 1 - A 1) * h0' - (C 0 - A 0) * h1'
    have hHp1 : (H 0 - A 0) * (C 0 - B₀ 0) + (H 1 - A 1) * (C 1 - B₀ 1) = 0 := by
      rw [hH0, hH1]; linarith
    have hHp2 : (H 0 - B₀ 0) * (A 0 - C 0) + (H 1 - B₀ 1) * (A 1 - C 1) = 0 := by
      rw [hH0, hH1]; linarith
    have hHp3 : (H 0 - C 0) * (B₀ 0 - A 0) + (H 1 - C 1) * (B₀ 1 - A 1) = 0 := by
      rw [hH0, hH1]; linarith
    refine ⟨r48_mem_line_of_perp_pair (hB L₁ hL₁) hn1 hA1 hX1 hX1A hp1 hHp1,
      r48_mem_line_of_perp_pair (hB L₂ hL₂) hn2 hB2 hX2 hX2B hp2 hHp2,
      r48_mem_line_of_perp_pair (hB L₃ hL₃) hn3 hC3 hX3 hX3C hp3 hHp3, ?_⟩
    intro H' hH'1 hH'2
    have e1 := r48_perp_of_mem_pair (hB L₁ hL₁) hA1 hX1 hX1A hH'1 hp1
    have e2 := r48_perp_of_mem_pair (hB L₂ hL₂) hB2 hX2 hX2B hH'2 hp2
    have eq1 : (H' 0 - H 0) * (C 0 - B₀ 0) + (H' 1 - H 1) * (C 1 - B₀ 1) = 0 := by linarith
    have eq2 : (H' 0 - H 0) * (A 0 - C 0) + (H' 1 - H 1) * (A 1 - C 1) = 0 := by linarith
    set d' := (C 0 - B₀ 0) * (A 1 - C 1) - (C 1 - B₀ 1) * (A 0 - C 0)
    have hd' : d' ≠ 0 := by intro h0; apply hΔ; linear_combination h0
    have h0eq : H' 0 = H 0 := by
      have h0 : d' * (H' 0 - H 0) = 0 := by
        dsimp only [d']; linear_combination (A 1 - C 1) * eq1 - (C 1 - B₀ 1) * eq2
      linarith [(mul_eq_zero.mp h0).resolve_left hd']
    have h1eq : H' 1 = H 1 := by
      have h1 : d' * (H' 1 - H 1) = 0 := by
        dsimp only [d']; linear_combination -(A 0 - C 0) * eq1 + (C 0 - B₀ 0) * eq2
      linarith [(mul_eq_zero.mp h1).resolve_left hd']
    ext i; fin_cases i
    · exact h0eq
    · exact h1eq
