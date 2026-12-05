import OMAStatements.S_oeis_a076099

open scoped BigOperators
open OMA.S_oeis_a076099

private theorem previous : preceding 1 = [1] := by
  change [lastTerm 1 [] []] = [1]
  congr 1
  apply IsLeast.csInf_eq
  refine ⟨⟨by decide, by decide, 1, by decide⟩, ?_⟩
  intro z hz
  exact hz.1

private theorem first : firstUnused [1] = 2 := by
  apply IsLeast.csInf_eq
  refine ⟨by decide, ?_⟩
  intro z hz
  change 0 < z ∧ z ∉ [1] at hz
  simp at hz
  omega

private theorem last : lastTerm 2 [1] [2] = 8 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨by decide, by decide, 4, by decide⟩, ?_⟩
  intro z hz
  obtain ⟨hpos, hnew, t, ht⟩ := hz
  simp at hnew
  change 2 * z = t ^ 2 at ht
  by_contra! hsmall
  have ht' : t ≤ 3 := by nlinarith
  interval_cases t <;> omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076099.main) := by
  intro h
  have he := h 2 (by decide)
  simp only [show (2 : ℕ) - 1 = 1 by decide, previous, initialTerms,
    first, List.prod_cons, List.prod_nil, mul_one, last] at he
  rw [Nat.Prime.factorization Nat.prime_two] at he
  norm_num [Finsupp.support_single_ne_zero] at he
