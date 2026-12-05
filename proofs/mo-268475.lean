import OMAStatements.S_mo_268475
import Mathlib
open OMA.S_mo_268475
namespace OMAAux_S_mo_268475

theorem main_aux :
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2],
      ∃ φ : (Fin 3 → k) →ₗ[k] k, φ ≠ 0 ∧
        ∀ (g : Matrix.SpecialLinearGroup (Fin 2) k) (f f' : Fin 3 → k),
          (∀ x : Fin 2 → k,
            quad f' x = quad f ((g : Matrix (Fin 2) (Fin 2) k).transpose.mulVec x)) →
            φ f' = φ f  := by
  intro k _ _ _
  refine ⟨LinearMap.proj 1, ?_, ?_⟩
  · intro h
    have := LinearMap.congr_fun h (fun _ => 1)
    simp at this
  · intro g f f' h
    change f' 1 = f 1
    have hdet := g.2
    rw [Matrix.det_fin_two] at hdet
    have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
    have a := h ![1, 0]
    have b := h ![0, 1]
    have c := h ![1, 1]
    simp [OMA.S_mo_268475.quad, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a b c
    linear_combination c - a - b + f 1 * hdet + (f 0 * (g.1 0 0) * (g.1 1 0) + f 1 * (g.1 0 1) * (g.1 1 0) + f 2 * (g.1 0 1) * (g.1 1 1)) * h2
end OMAAux_S_mo_268475

theorem OMA.solution : type_of% @OMA.S_mo_268475.main := by exact @OMAAux_S_mo_268475.main_aux
