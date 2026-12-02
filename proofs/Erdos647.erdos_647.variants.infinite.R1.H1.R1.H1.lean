import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1

open Finset
open scoped BigOperators

private theorem exp_bound (e : ℕ) : e+1 ≤ 2^e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ]; omega

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1.H1 := by
  intro h K
  obtain ⟨t,ht,hp,h⟩ := h K
  refine ⟨t,ht,hp,?_⟩
  intro j hj hjK hjbad
  obtain ⟨B,hB⟩ := h j hj hjK hjbad
  let m := 2520*t-j
  have hm : m ≠ 0 := by dsimp [m]; omega
  let P := m.primeFactors
  let a := fun p => m.factorization p + 1
  let S := P.filter (· ≤ B)
  let L := P.filter (B < ·)
  have hsplit : S ∪ L = P := by
    ext p
    simp only [S, L, mem_union, mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hp
      by_cases h : p ≤ B
      · exact Or.inl ⟨hp,h⟩
      · exact Or.inr ⟨hp,Nat.lt_of_not_ge h⟩
  have hdisj : Disjoint S L := by
    rw [Finset.disjoint_left]
    intro p hpS hpL
    exact (not_lt_of_ge ((mem_filter.mp hpS).2)) ((mem_filter.mp hpL).2)
  have hprod : (∏ p ∈ L, a p) ≤ 2^(∑ p ∈ L, m.factorization p) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun p _ => exp_bound (m.factorization p))
  change m.divisors.card ≤ _
  rw [Nat.card_divisors hm]
  change (∏ p ∈ P, a p) ≤ _
  rw [← hsplit, Finset.prod_union hdisj]
  exact (Nat.mul_le_mul_left _ hprod).trans hB
