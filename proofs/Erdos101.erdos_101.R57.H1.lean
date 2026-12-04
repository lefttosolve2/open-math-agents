import OMAReductions.R_Erdos101_erdos_101_R57

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R57.H1 := by
  intro S B _ L₁ _ L₂ _ L₃ _ L₄ _ A₁ A₂ B₁ B₂ C₁ C₂ H H'
    hA1_1 hB1_1 hC1_1 hA1_2 hC2_2 hB2_2 hB1_3 hC2_3 hA2_3 hC1_4 hB2_4 hA2_4
    hH3 hH2 hH1 hH'4 hH'3 hH'2
  have h1 := hH3 A₂ hA2_3
  have h2 := hH3 C₂ hC2_3
  have h3 := hH2 B₂ hB2_2
  have h5 := hH1 C₁ hC1_1
  have g1 := hH'4 C₁ hC1_4
  have g3 := hH'3 A₂ hA2_3
  have g5 := hH'2 B₂ hB2_2
  have g6 := hH'2 C₂ hC2_2
  have hpAB :
      (H 0 - A₁ 0) * (H 0 - A₂ 0) + (H 1 - A₁ 1) * (H 1 - A₂ 1) =
        (H 0 - B₁ 0) * (H 0 - B₂ 0) + (H 1 - B₁ 1) * (H 1 - B₂ 1) := by
    linarith
  have hpBC :
      (H 0 - B₁ 0) * (H 0 - B₂ 0) + (H 1 - B₁ 1) * (H 1 - B₂ 1) =
        (H 0 - C₁ 0) * (H 0 - C₂ 0) + (H 1 - C₁ 1) * (H 1 - C₂ 1) := by
    linarith
  have hp'AB :
      (H' 0 - A₁ 0) * (H' 0 - A₂ 0) + (H' 1 - A₁ 1) * (H' 1 - A₂ 1) =
        (H' 0 - B₁ 0) * (H' 0 - B₂ 0) + (H' 1 - B₁ 1) * (H' 1 - B₂ 1) := by
    linarith
  have hp'BC :
      (H' 0 - B₁ 0) * (H' 0 - B₂ 0) + (H' 1 - B₁ 1) * (H' 1 - B₂ 1) =
        (H' 0 - C₁ 0) * (H' 0 - C₂ 0) + (H' 1 - C₁ 1) * (H' 1 - C₂ 1) := by
    linarith
  have horth1 :
      (H 0 - H' 0) * ((A₁ 0 + A₂ 0) - (B₁ 0 + B₂ 0)) +
        (H 1 - H' 1) * ((A₁ 1 + A₂ 1) - (B₁ 1 + B₂ 1)) = 0 := by
    linarith
  have horth2 :
      (H 0 - H' 0) * ((B₁ 0 + B₂ 0) - (C₁ 0 + C₂ 0)) +
        (H 1 - H' 1) * ((B₁ 1 + B₂ 1) - (C₁ 1 + C₂ 1)) = 0 := by
    linarith
  refine ⟨⟨hpAB, hpBC⟩, ⟨hp'AB, hp'BC⟩, ⟨horth1, horth2⟩, ?_⟩
  intro H'' hne hp''
  have horth'' :
      (H 0 - H'' 0) * ((A₁ 0 + A₂ 0) - (B₁ 0 + B₂ 0)) +
        (H 1 - H'' 1) * ((A₁ 1 + A₂ 1) - (B₁ 1 + B₂ 1)) = 0 := by
    linarith
  set vx := (A₁ 0 + A₂ 0) - (B₁ 0 + B₂ 0)
  set vy := (A₁ 1 + A₂ 1) - (B₁ 1 + B₂ 1)
  have hmul :
      (vx ^ 2 + vy ^ 2) * ((H' 0 - H 0) * (H'' 1 - H 1) - (H' 1 - H 1) * (H'' 0 - H 0)) = 0 := by
    linear_combination
      (vx * (H'' 1 - H 1) - vy * (H'' 0 - H 0)) * (-horth1) -
      (vx * (H' 1 - H 1) - vy * (H' 0 - H 0)) * (-horth'')
  exact (mul_eq_zero.mp hmul).resolve_left hne
