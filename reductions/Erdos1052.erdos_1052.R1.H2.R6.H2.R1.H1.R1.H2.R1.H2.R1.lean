import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1_H2_R1_H2_R1

open scoped Classical

/-- Bound the number of primes whose square divides a single component sum. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ r q p : ℕ, r.Prime → r ≠ 2 → q.Prime → q ≠ 2 → p.Prime →
    2 * q ∣ p - 1 → r ^ q ∣ n → q ^ 2 * p ∣ n →
    (n.primeFactors.filter (fun t => ∃ x ∈ n.primeFactors, t ^ 2 ∣ 1 + x ^ n.factorization x)).card ≤ K

/-- Bound the number of primes shared by two distinct component sums. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ r q p : ℕ, r.Prime → r ≠ 2 → q.Prime → q ≠ 2 → p.Prime →
    2 * q ∣ p - 1 → r ^ q ∣ n → q ^ 2 * p ∣ n →
    (n.primeFactors.filter (fun t => ∃ x ∈ n.primeFactors, ∃ y ∈ n.primeFactors, x ≠ y ∧
      t ∣ Nat.gcd (1 + x ^ n.factorization x) (1 + y ^ n.factorization y))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, ?_⟩
  intro n hn hc r q p hr hr2 hq hq2 hp hm hd he
  specialize hA n hn hc r q p hr hr2 hq hq2 hp hm hd he
  specialize hB n hn hc r q p hr hr2 hq hq2 hp hm hd he
  apply le_trans _ (Nat.add_le_add hA hB)
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro t ht
  obtain ⟨htn, hne⟩ := Finset.mem_filter.mp ht
  have htprime := Nat.prime_of_mem_primeFactors htn
  have hpos := htprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors htn)
  have hs : t ^ 2 ∣ n := (pow_dvd_pow t (show 2 ≤ n.factorization t by omega)).trans
    (Nat.ordProj_dvd n t)
  have hprod : t ^ 2 ∣ ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact hs.trans (dvd_mul_left n 2)
  rcases (OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1.square_dvd_prod_iff
    n.primeFactors (fun x => 1 + x ^ n.factorization x) htprime).mp hprod with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htn, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htn, h⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1_H2_R1_H2_R1
