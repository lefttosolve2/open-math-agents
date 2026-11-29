import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R2_H2_R1

/-- Bound the number of distinct primes when the full p-component has
successor a power of two. The exponent k satisfies a congruence modulo q. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ r q p k : ℕ, r.Prime → r ≠ 2 → q.Prime → q ≠ 2 → p.Prime →
    2 * q ∣ p - 1 → r ^ q ∣ n → q ^ 2 * p ∣ n →
    1 + p ^ n.factorization p = 2 ^ k → 2 ^ k ≡ 2 [MOD q] →
    n.primeFactors.card ≤ B

/-- Bound the number of distinct primes when an odd prime of n distinct
from p and q receives a factor from the full p-component sum. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ r q p s : ℕ, r.Prime → r ≠ 2 → q.Prime → q ≠ 2 → p.Prime →
    2 * q ∣ p - 1 → r ^ q ∣ n → q ^ 2 * p ∣ n →
    s ∈ n.primeFactors → s ≠ 2 → s ≠ p → s ≠ q →
    s ∣ 1 + p ^ n.factorization p → n.primeFactors.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R2.H2 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  let S := ⋃ k ∈ Set.Iic (max B C), {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}
  have hS : S.Finite := (Set.finite_Iic _).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hS.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn hc r q p hr hr2 hq hq2 hp hm hrn hqn
  apply hA
  apply Set.mem_image_of_mem
  change n ∈ ⋃ k ∈ Set.Iic (max B C), {m : ℕ | Erdos1052.IsUnitaryPerfect m ∧ m.primeFactors.card = k}
  refine Set.mem_biUnion (x := n.primeFactors.card) ?_ ⟨hn, rfl⟩
  have hpn := (dvd_mul_left p (q ^ 2)).trans hqn
  have hpm := (Nat.mem_primeFactors).mpr ⟨hp, hpn, hn.2.ne'⟩
  let t := 1 + p ^ n.factorization p
  have hmod : t ≡ 2 [MOD q] := by
    have h : 1 ≡ p [MOD q] :=
      (Nat.modEq_iff_dvd' hp.one_le).mpr ((dvd_mul_left q 2).trans hm)
    simpa [t] using (Nat.ModEq.refl 1).add (h.symm.pow (n.factorization p))
  change n.primeFactors.card ≤ max B C
  by_cases hall : ∀ s : ℕ, s.Prime → s ∣ t → s = 2
  · have ht := Nat.eq_prime_pow_of_unique_prime_dvd (n := t) (p := 2)
        (by dsimp [t]; omega) (fun {_} => hall _)
    exact (hB n hn hc r q p _ hr hr2 hq hq2 hp hm hrn hqn ht (ht ▸ hmod)).trans
      (le_max_left _ _)
  · push Not at hall
    obtain ⟨s, hs, hst, hs2⟩ := hall
    have htprod := Finset.dvd_prod_of_mem (fun a => 1 + a ^ n.factorization a) hpm
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at htprod
    have hsn := ((Nat.coprime_primes hs Nat.prime_two).mpr hs2).dvd_of_dvd_mul_left
      (hst.trans htprod)
    have hsp : s ≠ p := by
      rintro rfl
      have he := hs.factorization_pos_of_dvd hn.2.ne' hpn
      have hd := dvd_pow_self s he.ne'
      exact hs.not_dvd_one ((Nat.dvd_add_iff_left hd).mpr hst)
    have hsq : s ≠ q := by
      rintro rfl
      have hz := (Nat.modEq_zero_iff_dvd.mpr hst).symm.trans hmod
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        (Nat.modEq_zero_iff_dvd.mp hz.symm))
    exact (hC n hn hc r q p s hr hr2 hq hq2 hp hm hrn hqn
      (Nat.mem_primeFactors.mpr ⟨hs, hsn, hn.2.ne'⟩) hs2 hsp hsq hst).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R2_H2_R1
