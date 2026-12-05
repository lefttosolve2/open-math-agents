import OMAStatements.S_mse_25688
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_25688.main := by
  intro n hn
  have g1 : Nat.gcd (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1) ∣ Nat.factorial n + 1 :=
    Nat.gcd_dvd_left _ _
  have g2 : Nat.gcd (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1) ∣ Nat.factorial (n + 1) + 1 :=
    Nat.gcd_dvd_right _ _
  have e : (n + 1) * (Nat.factorial n + 1) = (Nat.factorial (n + 1) + 1) + n := by
    rw [Nat.factorial_succ]
    ring
  have g3 : Nat.gcd (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1) ∣ n := by
    have h : Nat.gcd (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1) ∣ (Nat.factorial (n + 1) + 1) + n := by
      rw [← e]
      exact Dvd.dvd.mul_left g1 (n + 1)
    exact (Nat.dvd_add_right g2).mp h
  have g4 := g3.trans (Nat.dvd_factorial hn le_rfl)
  exact Nat.dvd_one.mp ((Nat.dvd_add_right g4).mp g1)
