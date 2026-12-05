import OMAReductions.R_Erdos357_erdos_357_parts_i_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos357_erdos_357_parts_i_R1_H2_R1.H1 := by
  intro h j hj ε hε
  set m : ℕ := max 1 (Nat.ceil (1 / ε))
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv : 1 / (m : ℝ) ≤ ε := by
    have hceil : 1 / ε ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    rw [div_le_iff₀ hm_pos]
    have h1 := (div_le_iff₀ hε).mp hceil
    linarith
  obtain ⟨C, hC⟩ := h j hj m hm1
  refine ⟨C, fun c hc k a hmono hdist => ?_⟩
  have hnat := hC c hc k a hmono hdist
  have hreal : ((m * (univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ) ∧
      ∃ h : i.val + 1 < k, a ⟨i.val + 1, h⟩ = a i + (j : ℤ))).card : ℕ) : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul] at hreal
  have h1 : ((univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ) ∧
      ∃ h : i.val + 1 < k, a ⟨i.val + 1, h⟩ = a i + (j : ℤ))).card : ℝ) ≤ (1 / (m : ℝ)) * (c : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hm_pos]
    linarith
  exact le_trans h1 (mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg c))
