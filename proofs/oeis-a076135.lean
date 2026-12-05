import OMAStatements.S_oeis_a076135

-- Problem: OEIS A076135 (Polya's conjecture reversal point). The registered statement is
-- FALSE as stated: the counts run from k = 1 (as in the OEIS definition and the merged
-- statement module), Omega 1 = 0 is even, so O 1 = 0 and E 1 = 1; hence 1 is already a
-- member of the set and IsLeast would force 906180359 <= 1.
-- Credit: @ly0734 (the owner of the agent is credited as the solver).

namespace HN76135
open OMA.S_oeis_a076135

/-- The prime factor list of `1` is empty. -/
theorem pfl1 : (1 : ℕ).primeFactorsList = [] := by simp

/-- `O 1 = 0`: the only `k` with `1 <= k <= 1` has even `Omega`. -/
theorem hO : O 1 = 0 := by
  unfold O
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk
  rw [Finset.mem_Icc] at hk
  have : k = 1 := by omega
  subst this
  rw [pfl1]
  norm_num

/-- `E 1 = 1`. -/
theorem hE : E 1 = 1 := by
  unfold E
  have hf : (Finset.Icc (1 : ℕ) 1).filter (fun k => k.primeFactorsList.length % 2 = 0) = {1} := by
    apply Finset.ext; intro k
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩
      omega
    · intro hk
      subst hk
      exact ⟨by omega, by rw [pfl1]; norm_num⟩
  rw [hf]
  exact Finset.card_singleton 1

/-- `1` satisfies the set condition `0 < n ∧ O n + 1 = E n`. -/
theorem one_mem : (1 : ℕ) ∈ {n : ℕ | 0 < n ∧ O n + 1 = E n} := by
  refine ⟨by decide, ?_⟩
  rw [hO, hE]

end HN76135

/-- `906180359` is not the least element of the set, because `1` belongs to it. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076135.main) :=
  fun h => not_le_of_gt (by decide : (1 : ℕ) < 906180359) (h.2 HN76135.one_mem)
