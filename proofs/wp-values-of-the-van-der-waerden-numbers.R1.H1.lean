import OMAReductions.R_wp_values_of_the_van_der_waerden_numbers_R1
import Mathlib

lemma vdW_9 : OMA.S_wp_values_of_the_van_der_waerden_numbers.vdWForall 2 3 9 := by
  decide

lemma vdW_lt9 : ∀ n : ℕ, n < 9 → ¬ OMA.S_wp_values_of_the_van_der_waerden_numbers.vdWForall 2 3 n := by
  intro n hn
  interval_cases n <;> decide

theorem OMA.solution : OMA.R_wp_values_of_the_van_der_waerden_numbers_R1.H1 := by
  unfold OMA.R_wp_values_of_the_van_der_waerden_numbers_R1.H1
  unfold OMA.S_wp_values_of_the_van_der_waerden_numbers.W
  apply le_antisymm
  · exact Nat.sInf_le vdW_9
  · apply Nat.le_sInf
    intro n hn
    by_contra h
    exact absurd hn (vdW_lt9 n (by omega))
