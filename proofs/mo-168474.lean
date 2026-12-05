import OMAStatements.S_mo_168474
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_168474.main := by
  intro n hn
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let v : Fin n → ℤ := fun j => if j = i0 then 1 else if j = i1 then -1 else 0
  refine ⟨v, ?_, ?_, ?_⟩
  · intro hv
    have h0 := congrFun hv i0
    simp [v] at h0
  · intro j
    dsimp only [v]
    split_ifs <;> simp
  · intro _
    simp only [one_mul, v]
    have hsplit : ∀ j : Fin n, (if j = i0 then (1 : ℤ) else if j = i1 then -1 else 0) =
        (if j = i0 then 1 else 0) + (if j = i1 then -1 else 0) := fun j => by
      by_cases h0 : j = i0
      · subst h0; simp [hne]
      · simp [h0]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
