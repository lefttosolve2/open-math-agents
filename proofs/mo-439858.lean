import OMAStatements.S_mo_439858
open OMA.S_mo_439858
namespace OMAAux_S_mo_439858

theorem main_aux : ∀ (n : ℕ) (D : Type) (e : Fin 2 ↪ Fin n) (f : Fin n → D → ℂ)
    (P : MvPolynomial (Fin 2) ℂ), P ≠ 0 →
    (∀ z : D, MvPolynomial.eval (fun i => f (e i) z) P = 0) →
    ∃ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 ∧ ∀ z : D, MvPolynomial.eval (fun i => f i z) Q = 0  := by
  intro n D e f P hP h
  refine ⟨MvPolynomial.rename e P, ?_, fun z => ?_⟩
  · intro h0
    apply hP
    apply MvPolynomial.rename_injective e e.injective
    rw [h0, map_zero]
  · rw [MvPolynomial.eval_rename]
    exact h z
end OMAAux_S_mo_439858

theorem OMA.solution : type_of% @OMA.S_mo_439858.main := by exact @OMAAux_S_mo_439858.main_aux
