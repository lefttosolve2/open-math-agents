import OMAStatements.S_mo_332826

open scoped Gradient

namespace OMA.P_mo_332826
open OMA.S_mo_332826

theorem solution : ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ,
    ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ,
      g ≠ f ∧ ∀ x, inner ℝ (∇ f x) (∇ g x) = 0 ∧
        VectorField.lieBracket ℝ (∇ f) (∇ g) x = 0 := by
  intro f
  refine ⟨fun _ => f 0 + 1, ?_, ?_⟩
  · intro h
    have h0 : f 0 + 1 = f 0 := congrFun h 0
    linarith
  · intro x
    have hgrad : ∇ (fun _ : EuclideanSpace ℝ (Fin 3) => f 0 + 1) = 0 :=
      gradient_fun_const' (f 0 + 1)
    rw [hgrad]
    exact ⟨by simp, by rw [VectorField.lieBracket_zero_right]; rfl⟩

end OMA.P_mo_332826

theorem OMA.solution : type_of% @OMA.S_mo_332826.main := OMA.P_mo_332826.solution
