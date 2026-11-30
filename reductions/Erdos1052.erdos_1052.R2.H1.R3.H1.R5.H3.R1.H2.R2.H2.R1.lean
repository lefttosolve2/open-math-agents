import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R2

/-! Extracting two endpoints reduces the common support condition to divisibility by one lcm. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R2_H2_R1

open Polynomial Finset

/-- Color each ordered pair by its coordinatewise valuation comparisons.
On a homogeneous subsequence, each interior valuation lies between
the two endpoint valuations. -/
def H1 : Prop :=
  ∀ s k : ℕ, ∃ N : ℕ, ∀ (v : ℕ → ℕ) (T W : Finset ℕ),
    T.card ≤ s → N < W.card →
    (∀ p ∈ W, v p ≠ 0 ∧ (v p).primeFactors ⊆ T) →
    ∃ x ∈ W, ∃ z ∈ W, ∃ U ⊆ W, k ≤ U.card ∧
      ∀ p ∈ U, x < p ∧ p < z ∧ v p ∣ Nat.lcm (v x) (v z)

/-- Bound intermediate source primes by divisibility into the lcm of
two actual endpoint values, each having few distinct prime divisors. -/
def H2 : Prop :=
  ∀ s : ℕ, ∃ L B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ a : ℕ, (∃ q ∈ a.primeFactors, L + 2 < q) →
    let v := fun p : ℕ => (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs
    ∀ x z : ℕ, (∀ t ∈ [x, z], t ∈ n.primeFactors ∧ t ≠ 2 ∧
      n.factorization t = a ∧ (v t).primeFactors.card ≤ s) →
    ∀ U : Finset ℕ, (∀ p ∈ U, p ∈ n.primeFactors ∧ p ≠ 2 ∧
      n.factorization p = a ∧ x < p ∧ p < z ∧ v p ∣ Nat.lcm (v x) (v z)) →
    U.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R2.H2 := by
  intro extract bound s
  obtain ⟨L, B, hb⟩ := bound s
  obtain ⟨N, hN⟩ := extract s (B + 1)
  refine ⟨L, N, ?_⟩
  intro n hn four a rough T W hs hw
  let v := fun p : ℕ => (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs
  by_contra! hlarge
  obtain ⟨x, hx, z, hz, U, hU, hk, hm⟩ := hN v T W hs hlarge (by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors (hw p hp).1
    refine ⟨?_, (hw p hp).2.2.2⟩
    have hpos : (1 : ℤ) < p := by exact_mod_cast hprime.one_lt
    simp [v, ne_of_gt (cyclotomic_pos' (2 * a) hpos)])
  have hend (t : ℕ) (ht : t ∈ W) := (card_le_card (hw t ht).2.2.2).trans hs
  have h := hb n hn four a rough x z (by
    intro t ht
    have htW : t ∈ W := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> assumption
    exact ⟨(hw t htW).1, (hw t htW).2.1, (hw t htW).2.2.1, hend t htW⟩) U (by
    intro p hp
    obtain ⟨pn, odd, exp, _⟩ := hw p (hU hp)
    exact ⟨pn, odd, exp, hm p hp⟩)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R2_H2_R1
