import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R3

open Classical in
/-- Bound the number of divisors of twice the shortened exponent realized as orders. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let a := n.factorization 2
    let b := ordCompl[q] a
    (1 + 2 ^ a).factorization q + 2 ≤ n.factorization q →
    (2 * q - 1) ^ 2 ≤ 1 + 2 ^ b →
    (((2 * b).divisors).filter (fun d => ∃ p ∈ (1 + 2 ^ b).primeFactors,
      n.factorization p = 1 ∧ q ∣ 1 + p ∧ orderOf (2 : ZMod p) = d)).card ≤ D

/-- Bound the simple primes in the shift class with a specified primitive order. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let a := n.factorization 2
    let b := ordCompl[q] a
    (1 + 2 ^ a).factorization q + 2 ≤ n.factorization q →
    (2 * q - 1) ^ 2 ≤ 1 + 2 ^ b →
    ∀ d ∈ (2 * b).divisors,
      (n.primeFactors.filter (fun p => n.factorization p = 1 ∧ q ∣ 1 + p ∧
        orderOf (2 : ZMod p) = d)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2.H2 := by
  classical
  rintro ⟨D, hD⟩ ⟨K, hK⟩
  refine ⟨K * D, fun n q hn ha hq hq2 hv hs => ?_⟩
  let b := ordCompl[q] (n.factorization 2)
  let F := (1 + 2 ^ b).primeFactors.filter (fun p => n.factorization p = 1 ∧ q ∣ 1 + p)
  let f := fun p : ℕ => orderOf (2 : ZMod p)
  have hb : b ≠ 0 := by
    intro hz
    have h := Nat.ordProj_mul_ordCompl_eq_self (n.factorization 2) q
    change _ * b = _ at h
    rw [hz, mul_zero] at h
    omega
  have hdiv (p) (hp : p ∈ F) : f p ∈ (2 * b).divisors := by
    obtain ⟨hm, _⟩ := Finset.mem_filter.mp hp
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mem_primeFactors hm)
    push_cast at hz
    have he : (2 : ZMod p) ^ b = -1 := by linear_combination hz
    apply Nat.mem_divisors.mpr
    refine ⟨orderOf_dvd_of_pow_eq_one ?_, Nat.mul_ne_zero (by decide) hb⟩
    rw [Nat.mul_comm, pow_mul, he]
    norm_num
  have horders : (F.image f).card ≤ D := by
    apply le_trans _ (hD n q hn ha hq hq2 hv hs)
    apply Finset.card_le_card
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hm, he, hqp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hdiv p hp, p, hm, he, hqp, rfl⟩
  have hfiber (d) (hd : d ∈ F.image f) : (F.filter (fun p => f p = d)).card ≤ K := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
    apply le_trans _ (hK n q hn ha hq hq2 hv hs _ (hdiv r hr))
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hm, ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, he, hqp⟩ := Finset.mem_filter.mp hm
    apply Finset.mem_filter.mpr
    refine ⟨?_, he, hqp, ho⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, he]
    decide
  exact (Finset.card_le_mul_card_image F K hfiber).trans (Nat.mul_le_mul_left K horders)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R3
