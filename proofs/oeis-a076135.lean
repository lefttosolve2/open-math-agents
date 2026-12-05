import OMAStatements.S_oeis_a076135

-- Problem: A076135: Odd and even prime-factor counts
-- Upstream: formal-conjectures statements/oeis-a076135.lean:0 (declaration OMA.S_oeis_a076135.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)

/-!
NOTE: this refutes the FORMALIZATION. `primeFactorsList 1 = []` has even length, so
`O 1 = 0` and `E 1 = 1`; hence `1` satisfies `O n + 1 = E n` and `906180359` is not the least element.
-/

open OMA.S_oeis_a076135

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076135.main) := by
  intro h
  have h1 : (1 : ℕ) ∈ {n : ℕ | 0 < n ∧ O n + 1 = E n} := ⟨by norm_num, by simp [O, E, Finset.filter_singleton]⟩
  have := h.2 h1
  omega
