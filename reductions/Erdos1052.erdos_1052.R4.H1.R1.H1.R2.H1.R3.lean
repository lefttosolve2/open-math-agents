import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2

/-! Group the simple seed primes by the multiplicative order of two. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H1_R3

/-- These divisors have the full two-part of twice the exponent, so their
number is the divisor count of the odd part of the exponent. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    let a := n.factorization 2
    ((2 * a).divisors.filter (fun d => ¬ d ∣ a)).card ≤ B

/-- Within one primitive order class, bound the distinct shift factors
arising from simple primes. The exponent of the binary seed is absent. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n d : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < d →
    ((n.primeFactors.filter (fun p => 3 < p ∧ n.factorization p = 1 ∧
      orderOf (2 : ZMod p) = d)).image
        (fun p => (ordCompl[2] (p + 1)).minFac)).card ≤ C

lemma seed_order {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hs : p ∣ 1 + 2 ^ a) :
    orderOf (2 : ZMod p) ∈ (2 * a).divisors.filter (fun d => ¬ d ∣ a) := by
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hs
  push_cast at hz
  have hneg : (2 : ZMod p) ^ a = -1 := by linear_combination hz
  refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩, ?_⟩
  · apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, hneg]
    norm_num
  · intro hd
    have hone := orderOf_dvd_iff_pow_eq_one.mp hd
    have ht : (2 : ZMod p) = 0 := by linear_combination hneg - hone
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast ht)))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2.H1 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨B * C, fun n hn ha => ?_⟩
  let a := n.factorization 2
  let I := (2 * a).divisors.filter (fun d => ¬ d ∣ a)
  let f := fun p : ℕ => (ordCompl[2] (p + 1)).minFac
  let F := fun d : ℕ => (n.primeFactors.filter (fun p => 3 < p ∧
    n.factorization p = 1 ∧ orderOf (2 : ZMod p) = d)).image f
  apply le_trans (Finset.card_le_card (t := I.biUnion F) ?_)
  · calc
      (I.biUnion F).card ≤ ∑ d ∈ I, (F d).card := Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ I, C := Finset.sum_le_sum fun d hd =>
        hC n d hn (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1)
      _ ≤ B * C := by simpa using Nat.mul_le_mul_right C (hB n hn ha)
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp3, hs⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpn, hp2, he, hdiv⟩ := Finset.mem_filter.mp hs
    have hpr := Nat.prime_of_mem_primeFactors hpn
    refine Finset.mem_biUnion.mpr ⟨_, seed_order ha hpr hp2 hdiv, ?_⟩
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
      ⟨hpn, by have := hpr.two_le; omega, he, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H1_R3
