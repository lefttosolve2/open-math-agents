import OMAStatements.S_arxiv_1812_06566
import Mathlib

open OMA.S_arxiv_1812_06566

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_06566.main := by
  rintro _ ⟨hK1, hsum⟩ ⟨j, rfl⟩
  have hK0 : 6 * j ≠ 0 := by omega
  have e1 : (1 : ℚ) + ∑ p ∈ (6 * j).primeFactors, (((6 * j) / p : ℕ) : ℚ) = (6 * j : ℕ) := by
    have h := congrArg (((6 * j : ℕ) : ℚ) * ·) hsum
    rw [mul_add, mul_one_div_cancel (by exact_mod_cast hK0), mul_one, Finset.mul_sum] at h
    refine (congrArg (1 + ·) (Finset.sum_congr rfl fun p hp => ?_)).symm.trans h
    have hp' := Nat.mem_primeFactors.1 hp
    rw [Nat.cast_div hp'.2.1 (by exact_mod_cast hp'.1.ne_zero)]; ring
  have hnat : 1 + ∑ p ∈ (6 * j).primeFactors, (6 * j) / p = 6 * j := mod_cast e1
  have h2 : 2 ∈ (6 * j).primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, ⟨3 * j, by ring⟩, hK0⟩
  have h3 : 3 ∈ ((6 * j).primeFactors).erase 2 :=
    Finset.mem_erase.2 ⟨by decide, Nat.mem_primeFactors.2 ⟨Nat.prime_three, ⟨2 * j, by ring⟩, hK0⟩⟩
  rw [← Finset.add_sum_erase _ _ h2, ← Finset.add_sum_erase _ _ h3] at hnat
  obtain ⟨t, ht⟩ : 6 ∣ ∑ p ∈ (((6 * j).primeFactors).erase 2).erase 3, (6 * j) / p :=
    Finset.dvd_sum fun p hp => by
      have hp3 := Finset.ne_of_mem_erase hp
      have hp2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
      have hpp := Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
      have hcop : Nat.Coprime 6 p := (hpp.1.coprime_iff_not_dvd.2 fun hd =>
        (hpp.1.dvd_mul.1 (show p ∣ 2 * 3 from hd)).elim
          (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hpp.1 Nat.prime_two).1 h))
          (fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hpp.1 Nat.prime_three).1 h))).symm
      exact hcop.dvd_of_dvd_mul_right ⟨j, (Nat.div_mul_cancel hpp.2.1).trans rfl⟩
  rw [ht] at hnat
  show (6 * j) % 36 = 6 % 36; omega
