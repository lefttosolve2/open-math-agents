import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R1_H2_R1_H1_R1

open scoped BigOperators

-- Count the distinct primes supplied by the two fixed bases.
def H1 : Prop :=
  ∃ K : ℕ, ∀ (S : Finset ℕ) (e : ℕ → ℕ) (a b : ℕ),
    50 ≤ a → a % 4 = 2 → 0 < b → Even b →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ 0 < e p ∧ p ^ e p % 3 = 1) →
    (1 + 2 ^ a) * (1 + 5 ^ b) * (∏ p ∈ S, (1 + p ^ e p)) =
      2 * 2 ^ a * 5 ^ b * (∏ p ∈ S, p ^ e p) →
      ((1 + 2 ^ a) * (1 + 5 ^ b) : ℕ).primeFactors.card ≤ K

-- Count the distinct primes supplied by the successors of the remaining prime powers.
def H2 : Prop :=
  ∃ K : ℕ, ∀ (S : Finset ℕ) (e : ℕ → ℕ) (a b : ℕ),
    50 ≤ a → a % 4 = 2 → 0 < b → Even b →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ 0 < e p ∧ p ^ e p % 3 = 1) →
    (1 + 2 ^ a) * (1 + 5 ^ b) * (∏ p ∈ S, (1 + p ^ e p)) =
      2 * 2 ^ a * 5 ^ b * (∏ p ∈ S, p ^ e p) →
      (∏ p ∈ S, (1 + p ^ e p)).primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R1_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, ?_⟩
  intro S e a b ha hm hb he hp hid
  let u : ℕ := (1 + 2 ^ a) * (1 + 5 ^ b)
  let v : ℕ := ∏ p ∈ S, (1 + p ^ e p)
  have hu : u ≠ 0 := by dsimp [u]; positivity
  have hv : v ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p _
    positivity
  have cover : S ⊆ u.primeFactors ∪ v.primeFactors := by
    intro p hmem
    obtain ⟨hprime, _, _, _, hexp, _⟩ := hp p hmem
    have hdiv : p ∣ ∏ q ∈ S, q ^ e q :=
      (dvd_pow_self p (Nat.ne_of_gt hexp)).trans
        (Finset.dvd_prod_of_mem (fun q => q ^ e q) hmem)
    have hwhole : p ∣ u * v := by
      change p ∣ (1 + 2 ^ a) * (1 + 5 ^ b) * ∏ q ∈ S, (1 + q ^ e q)
      rw [hid]
      exact dvd_mul_of_dvd_right hdiv _
    rw [← Nat.primeFactors_mul hu hv]
    exact Nat.mem_primeFactors.mpr ⟨hprime, hwhole, mul_ne_zero hu hv⟩
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hA S e a b ha hm hb he hp hid) (hB S e a b ha hm hb he hp hid)))

end OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R1_H2_R1_H1_R1
