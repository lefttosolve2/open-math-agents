import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R1.H2 := by
  intro K
  refine ⟨131 + K + 1049 * (K + 3) * (K + 1), fun S _ hcard hnot => ?_⟩
  by_contra! hbig
  let δ : ℚ := (1049 * ((K : ℚ) + 1))⁻¹
  have hδ0 : 0 ≤ δ := by positivity
  have h2K : 2 * (K : ℚ) * δ ≤ 4 / 2097 := by
    dsimp [δ]; rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  have hpow : ∀ n ≤ K, (1 + δ) ^ n ≤ 1 + 2 * (n : ℚ) * δ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hn' : (n : ℚ) ≤ K := by exact_mod_cast (by omega : n ≤ K)
      have h1 : 2 * (n : ℚ) * δ ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn') hδ0]
      have ih' := ih (by omega)
      push_cast; rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left h1 hδ0]
  apply hnot
  refine ⟨fun z hz => by have := hbig z hz; omega, ?_⟩
  have hfac (z : ℕ) (hz : z ∈ S) : 0 ≤ ((z : ℚ) + 1) / (z - 2 - S.card) ∧
      ((z : ℚ) + 1) / (z - 2 - S.card) ≤ 1 + δ := by
    have hz1 : (131 + K + 1049 * (K + 3) * (K + 1) : ℚ) < z := by exact_mod_cast hbig z hz
    have hsK : (S.card : ℚ) ≤ K := by exact_mod_cast hcard
    have hD : (0 : ℚ) < z - 2 - S.card := by nlinarith
    refine ⟨div_nonneg (by positivity) hD.le, (div_le_iff₀ hD).mpr ?_⟩
    have hmul : (3 + (S.card : ℚ)) ≤ δ * (z - 2 - S.card) := by
      dsimp [δ]; rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]; nlinarith
    linarith
  calc ∏ z ∈ S, (((z : ℚ) + 1) / (z - 2 - S.card))
      ≤ ∏ _ ∈ S, (1 + δ) := Finset.prod_le_prod (fun z hz => (hfac z hz).1) (fun z hz => (hfac z hz).2)
    _ = (1 + δ) ^ S.card := Finset.prod_const _
    _ ≤ 1 + 2 * (S.card : ℚ) * δ := hpow S.card hcard
    _ ≤ 2101 / 2097 := by
      have hsK : (S.card : ℚ) ≤ K := by exact_mod_cast hcard
      nlinarith [mul_nonneg (sub_nonneg.mpr hsK) hδ0]
