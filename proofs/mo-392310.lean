import OMAStatements.S_mo_392310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392310.main := by
  intro m n hn A b x hx
  have hinj : Function.Injective (fun t : ℕ => fun j : Fin n => x j + (t : ℤ)) := by
    intro s t hst
    have := congrFun hst ⟨0, hn⟩
    simp at this
    exact_mod_cast this
  refine Set.infinite_of_injective_forall_mem hinj (fun t i => ?_)
  calc b i ≤ ∑ j : Fin n, (A i j : ℤ) * x j := hx i
    _ ≤ ∑ j : Fin n, (A i j : ℤ) * (x j + (t : ℤ)) := by
      apply Finset.sum_le_sum
      intro j _
      have : (0 : ℤ) ≤ (A i j : ℤ) * (t : ℤ) := by positivity
      nlinarith
