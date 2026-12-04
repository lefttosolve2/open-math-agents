import OMAReductions.R_Erdos643_erdos_643_parts_ii_R4_H2_R1

open Filter Asymptotics
open scoped Classical

theorem OMA.solution : OMA.R_Erdos643_erdos_643_parts_ii_R4_H2_R1.H1 := by
  intro h t ht ε hε
  set m : ℕ := max 1 (Nat.ceil (1 / ε))
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv : 1 / (m : ℝ) ≤ ε := by
    have hceil : 1 / ε ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    rw [div_le_iff₀ hm_pos]
    have h1 := (div_le_iff₀ hε).mp hceil
    linarith
  obtain ⟨N, hN⟩ := h t ht m hm1
  refine eventually_atTop.mpr ⟨N, fun n hn H hcard havoid => ?_⟩
  have hnat := hN n hn H hcard havoid
  have hreal : ((m * (H.filter fun e => ∀ p ∈ e.powersetCard (t - 1),
      2 ≤ (H.filter fun e' => p ⊆ e').card).card : ℕ) : ℝ) ≤ (n.choose (t - 1) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul] at hreal
  have h1 : ((H.filter fun e => ∀ p ∈ e.powersetCard (t - 1),
      2 ≤ (H.filter fun e' => p ⊆ e').card).card : ℝ) ≤ (1 / (m : ℝ)) * (n.choose (t - 1) : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hm_pos]
    linarith
  exact le_trans h1 (mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg _))
