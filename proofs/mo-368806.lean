import OMAStatements.S_mo_368806

open Finset OMA.S_mo_368806

theorem OMA.solution : type_of% @OMA.S_mo_368806.main := by
  intro A _ _ p _ _ n l w
  let occurs (k : ℕ) : Finset (Fin n → A) :=
    univ.filter fun x => ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i
  have unionEq : (univ.filter (fun x : Fin n → A =>
      ∃ k ∈ starts n l, ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i)) =
      (starts n l).biUnion occurs := by
    ext x
    simp [occurs]
  rw [unionEq, inclusion_exclusion_sum_biUnion]
  rw [← sum_attach ((starts n l).powerset.filter (·.Nonempty))]
  apply sum_congr rfl
  intro S _
  have hS := (mem_filter.mp S.property).2
  have interEq : S.val.inf' hS occurs = Fintype.piFinset (allowed w S.val) := by
    ext x
    simp only [mem_inf', occurs, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, allowed]
    constructor
    · intro h j k hk i hij
      exact h k hk j i hij
    · intro h k hk j i hij
      exact h j k hk i hij
  rw [interEq, ← prod_univ_sum, zsmul_eq_mul]
  push_cast
  rfl
