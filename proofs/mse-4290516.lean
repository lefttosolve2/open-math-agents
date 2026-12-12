import OMAStatements.S_mse_4290516
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4290516.main := by
  intro p k a b hp hab h
  by_cases hpa : p ∣ a
  · left
    have hpb : ¬ p ∣ b := by
      intro hpb
      have hg := Nat.dvd_gcd hpa hpb
      rw [Nat.Coprime.gcd_eq_one hab] at hg
      exact hp.not_dvd_one hg
    have hc : Nat.Coprime (p ^ k) b :=
      Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpb)
    exact hc.dvd_of_dvd_mul_right h
  · right
    have hc : Nat.Coprime (p ^ k) a :=
      Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa)
    exact hc.dvd_of_dvd_mul_left h
