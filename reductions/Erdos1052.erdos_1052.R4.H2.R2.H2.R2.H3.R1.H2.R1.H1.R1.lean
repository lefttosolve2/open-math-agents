import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1_H1_R1

/-- A maximal collection of endpoint-disjoint arrows in a partial injection
covers all arrows by incidence with its endpoints. Each endpoint can occur
once as a source and once as a target. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, ∀ f : ℕ → ℕ, Set.InjOn f ↑S →
    (∀ q ∈ S, f q ≠ q) →
    ∃ T : Finset ℕ, T ⊆ S ∧ Disjoint T (T.image f) ∧ S.card ≤ 4 * T.card

/-- Bound the number of pairwise coprime products of two primes that can be
formed from exceptional divisibilities inside one unitary perfect number. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ T : Finset ℕ, T ⊆ n.primeFactors → ∀ f : ℕ → ℕ,
      (∀ q ∈ T, ∀ r ∈ T, q ≠ r → Nat.Coprime (q * f q) (r * f r)) →
      (∀ q ∈ T, f q ∈ n.primeFactors ∧ f q ≠ 2 ∧
        ∃ d ∈ (n.factorization q).divisors, Odd (n.factorization q / d) ∧
          2 * d ∣ f q - 1 ∧ f q ^ 2 ∣ q ^ d + 1) → T.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1.H1 := by
  rintro extract ⟨B, bound⟩
  refine ⟨4 * B, ?_⟩
  intro n hn S hS f hinj edge
  have prime (q) (hq : q ∈ S) := Nat.prime_of_mem_primeFactors (hS hq)
  have fp (q) (hq : q ∈ S) := Nat.prime_of_mem_primeFactors (edge q hq).1
  have loopless (q) (hq : q ∈ S) : f q ≠ q := by
    intro he
    obtain ⟨_, _, d, hd, _, _, hsq⟩ := edge q hq
    rw [he] at hsq
    have hpos := Nat.pos_of_mem_divisors hd
    have hdiv : q ∣ q ^ d := dvd_pow_self q (by omega)
    have hone : q ∣ 1 := (Nat.dvd_add_right hdiv).mp
      ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hsq)
    exact (prime q hq).not_dvd_one hone
  obtain ⟨T, hT, dis, hc⟩ := extract S f hinj loopless
  apply hc.trans
  apply Nat.mul_le_mul_left
  apply bound n hn T (hT.trans hS) f _ (fun q hq => edge q (hT hq))
  intro q hq r hr hne
  have cross (a b : ℕ) (ha : a ∈ T) (hb : b ∈ T) : a ≠ f b := by
    intro he
    exact Finset.disjoint_left.mp dis ha (he ▸ Finset.mem_image_of_mem f hb)
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  exact ⟨⟨(Nat.coprime_primes (prime q (hT hq)) (prime r (hT hr))).mpr hne,
    (Nat.coprime_primes (prime q (hT hq)) (fp r (hT hr))).mpr (cross q r hq hr)⟩,
    ⟨(Nat.coprime_primes (fp q (hT hq)) (prime r (hT hr))).mpr (cross r q hr hq).symm,
    (Nat.coprime_primes (fp q (hT hq)) (fp r (hT hr))).mpr
      (fun he => hne (hinj (hT hq) (hT hr) he))⟩⟩

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1_H1_R1
