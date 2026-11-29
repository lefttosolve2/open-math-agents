import OMAReductions.R_Erdos1035_erdos_1035_R1

-- Credit: @Oceanswave
/-! Small-dimension vacuity and pure-`ℕ` complementary-degree bridge (`Erdos1035.erdos_1035.R1.H1`). -/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos1035_erdos_1035_R1.H1 := by
  rintro ⟨K, N, hK, hmain⟩
  set K' : ℕ := max K (2 ^ N)
  have hK'1 : 1 ≤ K' := hK.trans (le_max_left _ _)
  have hK'_pos : (0 : ℝ) < (K' : ℝ) := by exact_mod_cast (by omega : 0 < K')
  refine ⟨(1 : ℝ) / (K' : ℝ), by positivity, ?_⟩
  intro n G _ hdeg
  have h2n_pos : 0 < 2 ^ n := by positivity
  let v0 : Fin (2 ^ n) := ⟨0, h2n_pos⟩
  have hv0_lt : G.degree v0 < 2 ^ n := by
    simpa [Fintype.card_fin] using G.degree_lt_card_verts v0
  have hv0_le : (G.degree v0 : ℝ) + 1 ≤ (2 ^ n : ℝ) := by exact_mod_cast hv0_lt
  have hv0_gt := hdeg v0
  have hK'_lt_2n_r : (K' : ℝ) < (2 ^ n : ℝ) := by
    have h1 : 1 < (1 : ℝ) / (K' : ℝ) * (2 ^ n : ℝ) := by linarith
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hK'_pos] at h1
    linarith
  have hK'_lt_2n : K' < 2 ^ n := by exact_mod_cast hK'_lt_2n_r
  have h2N_lt : 2 ^ N < 2 ^ n := (le_max_right K (2 ^ N)).trans_lt hK'_lt_2n
  have hN_le : N ≤ n := ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2N_lt).le
  refine hmain n hN_le G fun v => ?_
  have hv_le : G.degree v ≤ 2 ^ n := by
    have := G.degree_lt_card_verts v
    simp only [Fintype.card_fin] at this
    omega
  have hv_gt := hdeg v
  have hsub_r : ((2 ^ n - G.degree v : ℕ) : ℝ) = (2 ^ n : ℝ) - (G.degree v : ℝ) := by
    rw [Nat.cast_sub hv_le]
    push_cast
    rfl
  have hK'mul_r : (K' : ℝ) * ((2 ^ n - G.degree v : ℕ) : ℝ) < (2 ^ n : ℝ) := by
    rw [hsub_r]
    have h1 : (2 ^ n : ℝ) - (G.degree v : ℝ) < (1 : ℝ) / (K' : ℝ) * (2 ^ n : ℝ) := by linarith
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hK'_pos] at h1
    linarith
  have hK'mul : K' * (2 ^ n - G.degree v) < 2 ^ n := by exact_mod_cast hK'mul_r
  exact (Nat.mul_le_mul_right _ (le_max_left K (2 ^ N))).trans_lt hK'mul
