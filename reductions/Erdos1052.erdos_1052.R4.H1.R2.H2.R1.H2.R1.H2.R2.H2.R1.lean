import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1_H2_R2_H2_R1

/-- Bound the primes shared by a unitary perfect number and the unitary
divisor sum of its exact power of two. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n.primeFactors.card →
    ∀ p : ℕ, p.Prime → p ∣ n → p ∣ 2 ^ padicValNat 2 n + 1 → p ≤ B

/-- A consequence of the primitive divisor theorem at index twice a:
a primitive divisor has multiplicative order twice a. -/
def H2 : Prop :=
  ∀ a : ℕ, 4 ≤ a → ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ a + 1 ∧ 2 * a < p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨B, hB⟩ hprime
  refine ⟨max 3 B, fun n hn hc => ?_⟩
  by_cases ha : 4 ≤ padicValNat 2 n
  · obtain ⟨p, hp, hd, hlarge⟩ := hprime _ ha
    have ht : 2 ∣ n := by
      by_contra h
      rw [padicValNat.eq_zero_of_not_dvd h] at ha
      omega
    have hm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ht, hn.2.ne'⟩
    have hf := Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ n.factorization q) hm
    rw [OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn, Nat.factorization_def n Nat.prime_two,
      add_comm] at hf
    have hpn : p ∣ n := (hp.dvd_mul.mp (hd.trans hf)).resolve_left (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega)
    have := hB n hn hc p hp hpn hd
    omega
  · omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1_H2_R2_H2_R1
