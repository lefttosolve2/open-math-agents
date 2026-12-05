import OMAStatements.S_mo_348073
open OMA.S_mo_348073
open Matrix
namespace OMAAux_S_mo_348073
open Matrix
theorem main_aux :
    ∀ (B : Type) [AddCommGroup B],
      ¬ ∃ f : (Fin 2 → ℝ) → B, Function.Injective f ∧
        ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.det ≠ 0 →
          ∃ c : B, ∀ x : Fin 2 → ℝ, x ≠ 0 → f (A *ᵥ x) = f x + c  := by
  rintro B _ ⟨f, hf, h⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  obtain ⟨c, hc⟩ := h A (by simp [A, Matrix.det_fin_two])
  have h1 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun e => by simpa using congrFun e 0
  have h2 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun e => by simpa using congrFun e 1
  have e1 : A *ᵥ ![1, 0] = ![1, 0] := by
    ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have c0 : c = 0 := by
    have := hc _ h1
    rw [e1] at this
    exact left_eq_add.mp this
  have := hc _ h2
  rw [c0, add_zero] at this
  have := congrFun (hf this) 0
  simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
end OMAAux_S_mo_348073

theorem OMA.solution : type_of% @OMA.S_mo_348073.main := by exact @OMAAux_S_mo_348073.main_aux
