import OMAStatements.S_mo_252465
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_252465.main := by
  intro n hn
  have : NeZero n := ⟨hn.ne'⟩
  constructor
  · intro d a b hab h
    have hpow : h ^ Nat.totient n = 1 := by
      rw [← ZMod.card_units_eq_totient n]
      exact pow_card_eq_one
    have hpow_z : h ^ (Nat.totient n : ℤ) = 1 := by
      rw [zpow_natCast, hpow]
    calc (h ^ a) ^ d = h ^ (a * d) := (zpow_mul h a d).symm
      _ = h ^ (1 + (-b) * (Nat.totient n : ℤ)) := by
          congr 1; linarith
      _ = h ^ (1 : ℤ) * h ^ ((-b) * (Nat.totient n : ℤ)) := zpow_add h _ _
      _ = h * (h ^ (Nat.totient n : ℤ)) ^ (-b) := by
          rw [zpow_one, mul_comm (-b), zpow_mul]
      _ = h := by rw [hpow_z, one_zpow, mul_one]
  · intro d
    constructor
    · rintro ⟨a, b, hab⟩
      have hdvd : (Int.gcd d (Nat.totient n : ℤ) : ℤ) ∣ 1 := by
        rw [← hab]
        exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left d _) a)
          (dvd_mul_of_dvd_right (Int.gcd_dvd_right d _) b)
      exact Int.natCast_dvd_natCast.mp hdvd |> Nat.eq_one_of_dvd_one
    · intro hgcd
      refine ⟨Int.gcdA d (Nat.totient n : ℤ), Int.gcdB d (Nat.totient n : ℤ), ?_⟩
      have hbez := Int.gcd_eq_gcd_ab d (Nat.totient n : ℤ)
      rw [hgcd, Nat.cast_one] at hbez
      linear_combination -hbez
