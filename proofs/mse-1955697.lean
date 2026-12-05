import OMAStatements.S_mse_1955697
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1955697.main := by
  intro N
  obtain ⟨p, hpN, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 15)
    ((ZMod.isUnit_iff_coprime 7 15).mpr (by norm_num)) (N + 10)
  have h15 := (ZMod.natCast_eq_natCast_iff' p 7 15).mp hmod
  refine ⟨p, by omega, hp, by omega, ?_, ?_⟩
  · intro h
    have h5 : 5 ∣ p - 2 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five h).mp h5
    omega
  · intro h
    have h3 : 3 ∣ p + 2 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp h3
    omega
