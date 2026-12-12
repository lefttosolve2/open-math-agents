import OMAStatements.S_mse_2638718
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2638718.main := by
  have key : ∀ n g : ℕ, 0 < n → g ∣ Nat.factorial (n + 1) + 1 → g ∣ Nat.factorial n + 1 → g = 1 := by
    intro n g hn h1 h2
    have h3 : g ∣ (n + 1) * (Nat.factorial n + 1) := Dvd.dvd.mul_left h2 _
    have e : (n + 1) * (Nat.factorial n + 1) = (Nat.factorial (n + 1) + 1) + n := by
      rw [Nat.factorial_succ]
      ring
    rw [e] at h3
    have hgn : g ∣ n := (Nat.dvd_add_right h1).mp h3
    have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgn hn
    have hf : g ∣ Nat.factorial n := Nat.dvd_factorial hgpos (Nat.le_of_dvd hn hgn)
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hf).mp h2)
  exact key 2015 _ (by norm_num) (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
