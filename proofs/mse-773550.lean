import OMAStatements.S_mse_773550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_773550.main := by
  intro n a hn ha hdiv
  have hfac : (a - 1) * (a + 1) = a ^ 2 - 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    rw [Nat.add_sub_cancel, show (k + 1) ^ 2 = k * (k + 1 + 1) + 1 by ring, Nat.add_sub_cancel]
  rw [← hfac] at hdiv
  obtain ⟨y, z, hy, hz, hyz⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  have hyn : y ∣ n := (dvd_mul_right y z).trans (dvd_of_eq hyz.symm)
  have hzn : z ∣ n := (dvd_mul_left z y).trans (dvd_of_eq hyz.symm)
  have h1 : y ∣ Nat.gcd (a - 1) n := Nat.dvd_gcd hy hyn
  have h2 : z ∣ Nat.gcd (a + 1) n := Nat.dvd_gcd hz hzn
  have hcop : Nat.Coprime (Nat.gcd (a - 1) n) (Nat.gcd (a + 1) n) := by
    have g1 : Nat.gcd (Nat.gcd (a - 1) n) (Nat.gcd (a + 1) n) ∣ a - 1 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have g2 : Nat.gcd (Nat.gcd (a - 1) n) (Nat.gcd (a + 1) n) ∣ a + 1 := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    have g3 : Nat.gcd (Nat.gcd (a - 1) n) (Nat.gcd (a + 1) n) ∣ n := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have g4 : Nat.gcd (Nat.gcd (a - 1) n) (Nat.gcd (a + 1) n) ∣ 2 := by
      have := Nat.dvd_sub g2 g1
      rwa [show a + 1 - (a - 1) = 2 by omega] at this
    have g5 : Nat.Coprime (Nat.gcd (Nat.gcd (a - 1) n) (Nat.gcd (a + 1) n)) 2 :=
      Nat.Coprime.coprime_dvd_left g3 (Nat.coprime_two_right.mpr hn)
    have g6 := Nat.dvd_gcd (dvd_refl _) g4
    rw [g5.gcd_eq_one] at g6
    exact Nat.dvd_one.mp g6
  apply Nat.dvd_antisymm
  · exact (dvd_of_eq hyz).trans (Nat.mul_dvd_mul h1 h2)
  · exact hcop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
