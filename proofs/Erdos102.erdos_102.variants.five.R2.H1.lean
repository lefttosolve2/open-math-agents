import OMAReductions.R_Erdos102_erdos_102_variants_five_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos102_erdos_102_variants_five_R2.H1 := by
  unfold OMA.R_Erdos102_erdos_102_variants_five_R2.H1
  intro h
  have mono : ∀ (k : ℕ) (c : ℝ) (n M : ℕ), 1 / ((k : ℝ) + 1) ≤ c →
      (M : ℕ∞) ≤ Erdos102.h (1 / ((k : ℝ) + 1)) n → (M : ℕ∞) ≤ Erdos102.h c n := by
    intro k c n M hkc hM
    rw [Erdos102.le_h_iff] at hM ⊢
    intro P hP
    exact hM P ⟨hP.1, le_trans (mul_le_mul_of_nonneg_right hkc (sq_nonneg _)) hP.2⟩
  intro c hc
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
  filter_upwards [h k] with n hn
  first
    | exact mono k c n 5 hk.le hn
    | exact_mod_cast mono k c n 5 hk.le (by exact_mod_cast hn)
