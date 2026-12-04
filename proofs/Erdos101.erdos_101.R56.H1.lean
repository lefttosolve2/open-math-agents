import OMAReductions.R_Erdos101_erdos_101_R56

private lemma r56_lineMap_mem_subspace {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ L) (hq : q ∈ L) (r : ℝ) :
    AffineMap.lineMap p q r ∈ L := by
  rw [AffineMap.lineMap_apply]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem L.direction r (AffineSubspace.vsub_mem_direction hq hp)) hp

private lemma r56_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma r56_mem_line_exists_lineMap {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor 4 S)
    {A C : EuclideanSpace ℝ (Fin 2)} (hA : A ∈ L) (hC : C ∈ L) (hAC : A ≠ C)
    {U : EuclideanSpace ℝ (Fin 2)} (hU : U ∈ L) :
    ∃ t : ℝ, U = AffineMap.lineMap A C t := by
  rcases hL.1 with ⟨p, _, q, _, _, rfl⟩
  obtain ⟨sA, hsA⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hA
  obtain ⟨sC, hsC⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hC
  obtain ⟨sU, hsU⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hU
  have hsne : sC - sA ≠ 0 := by
    intro h0
    have heq : sA = sC := by linarith
    rw [← hsA, ← hsC, heq] at hAC
    exact hAC rfl
  refine ⟨(sU - sA) / (sC - sA), ?_⟩
  ext i
  rw [← hsU, r56_lineMap_coord, ← hsA, ← hsC, r56_lineMap_coord, r56_lineMap_coord, r56_lineMap_coord]
  field_simp [hsne]
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R56.H1 := by
  intro S B hB L₁ hL₁ L₂ hL₂ A B₀ C D hA hC hAC hB0 hD hBD
  have h1 : 2 * ((C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1)) =
      (((B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2) + ((D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2)) -
        (((A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2) + ((C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2)) := by
    ring
  have h2 : 4 * ((C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0)) ^ 2 =
      4 * ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) * ((D 0 - B₀ 0) ^ 2 + (D 1 - B₀ 1) ^ 2) -
        ((((B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2) + ((D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2)) -
          (((A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2) + ((C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2))) ^ 2 := by
    ring
  have hL1' := hB L₁ hL₁
  have hL2' := hB L₂ hL₂
  have h3 : ((((A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2) + ((C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2) =
        ((B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2) + ((D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2)) ↔
      (∀ U ∈ L₁, ∀ V ∈ L₁, ∀ W ∈ L₂, ∀ Z ∈ L₂,
        (V 0 - U 0) * (Z 0 - W 0) + (V 1 - U 1) * (Z 1 - W 1) = 0)) := by
    constructor
    · intro heq U hU V hV W hW Z hZ
      have hdot : (C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1) = 0 := by linarith
      obtain ⟨tU, rfl⟩ := r56_mem_line_exists_lineMap hL1' hA hC hAC hU
      obtain ⟨tV, rfl⟩ := r56_mem_line_exists_lineMap hL1' hA hC hAC hV
      obtain ⟨tW, rfl⟩ := r56_mem_line_exists_lineMap hL2' hB0 hD hBD hW
      obtain ⟨tZ, rfl⟩ := r56_mem_line_exists_lineMap hL2' hB0 hD hBD hZ
      simp only [r56_lineMap_coord]
      linear_combination (tV - tU) * (tZ - tW) * hdot
    · intro hall
      have hdot := hall A hA C hC B₀ hB0 D hD
      linarith
  refine ⟨h1, h2, h3, fun heq => ?_⟩
  have hdot : (C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1) = 0 := by
    linarith only [h1, heq]
  have hcross_sq : ((C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0)) ^ 2 =
      ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) * ((D 0 - B₀ 0) ^ 2 + (D 1 - B₀ 1) ^ 2) := by
    linear_combination -((C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1)) * hdot
  have hpos1 : 0 < (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := by
    by_contra hle; push_neg at hle
    have h0sq : (C 0 - A 0) ^ 2 = 0 := by linarith only [hle, sq_nonneg (C 0 - A 0), sq_nonneg (C 1 - A 1)]
    have h1sq : (C 1 - A 1) ^ 2 = 0 := by linarith only [hle, sq_nonneg (C 0 - A 0), sq_nonneg (C 1 - A 1)]
    have h0 : A 0 = C 0 := (sub_eq_zero.mp (sq_eq_zero_iff.mp h0sq)).symm
    have h1' : A 1 = C 1 := (sub_eq_zero.mp (sq_eq_zero_iff.mp h1sq)).symm
    apply hAC; ext i; fin_cases i
    · exact h0
    · exact h1'
  have hpos2 : 0 < (D 0 - B₀ 0) ^ 2 + (D 1 - B₀ 1) ^ 2 := by
    by_contra hle; push_neg at hle
    have h0sq : (D 0 - B₀ 0) ^ 2 = 0 := by linarith only [hle, sq_nonneg (D 0 - B₀ 0), sq_nonneg (D 1 - B₀ 1)]
    have h1sq : (D 1 - B₀ 1) ^ 2 = 0 := by linarith only [hle, sq_nonneg (D 0 - B₀ 0), sq_nonneg (D 1 - B₀ 1)]
    have h0 : B₀ 0 = D 0 := (sub_eq_zero.mp (sq_eq_zero_iff.mp h0sq)).symm
    have h1' : B₀ 1 = D 1 := (sub_eq_zero.mp (sq_eq_zero_iff.mp h1sq)).symm
    apply hBD; ext i; fin_cases i
    · exact h0
    · exact h1'
  set Δ : ℝ := (C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0)
  have hΔ : Δ ≠ 0 := by
    intro h0
    have hprod : 0 < ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) * ((D 0 - B₀ 0) ^ 2 + (D 1 - B₀ 1) ^ 2) :=
      mul_pos hpos1 hpos2
    rw [← hcross_sq] at hprod
    have h0' : Δ ^ 2 = 0 := by rw [h0]; norm_num
    linarith only [hprod, h0']
  let t : ℝ := ((B₀ 0 - A 0) * (D 1 - B₀ 1) - (B₀ 1 - A 1) * (D 0 - B₀ 0)) / Δ
  let s : ℝ := ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) / Δ
  let P := AffineMap.lineMap A C t
  have hP0 : P 0 = (AffineMap.lineMap B₀ D s) 0 := by
    simp only [P, t, s, r56_lineMap_coord]; field_simp [hΔ]; dsimp only [Δ]; ring
  have hP1 : P 1 = (AffineMap.lineMap B₀ D s) 1 := by
    simp only [P, t, s, r56_lineMap_coord]; field_simp [hΔ]; dsimp only [Δ]; ring
  have hP_eq : P = AffineMap.lineMap B₀ D s := by
    ext i; fin_cases i
    · exact hP0
    · exact hP1
  refine ⟨hcross_sq, P, r56_lineMap_mem_subspace hA hC t, hP_eq ▸ r56_lineMap_mem_subspace hB0 hD s, ?_⟩
  intro Q hQ1 hQ2
  obtain ⟨tQ, htQ⟩ := r56_mem_line_exists_lineMap hL1' hA hC hAC hQ1
  obtain ⟨sQ, hsQ⟩ := r56_mem_line_exists_lineMap hL2' hB0 hD hBD hQ2
  have h0 : (AffineMap.lineMap A C tQ) 0 = (AffineMap.lineMap B₀ D sQ) 0 := by rw [← htQ, ← hsQ]
  have h1' : (AffineMap.lineMap A C tQ) 1 = (AffineMap.lineMap B₀ D sQ) 1 := by rw [← htQ, ← hsQ]
  simp only [r56_lineMap_coord] at h0 h1'
  have htQ_eq : tQ = t := by
    have hmul : Δ * tQ = (B₀ 0 - A 0) * (D 1 - B₀ 1) - (B₀ 1 - A 1) * (D 0 - B₀ 0) := by
      dsimp only [Δ]
      linear_combination (D 1 - B₀ 1) * h0 - (D 0 - B₀ 0) * h1'
    dsimp only [t]
    field_simp [hΔ]
    linarith
  rw [htQ, htQ_eq]
