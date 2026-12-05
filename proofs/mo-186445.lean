import OMAStatements.S_mo_186445
open OMA.S_mo_186445
namespace OMAAux_S_mo_186445

theorem main_aux : ∀ J : Matrix (Fin 3) (Fin 3) ℝ,
    (∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * (-(J i j + J j i)/2) * v j) →
    (∑ i, J i i) < 0  := by
  intro J h
  have key : ∀ k : Fin 3, J k k < 0 := by
    intro k
    have hk : (Pi.single k 1 : Fin 3 → ℝ) ≠ 0 := by
      intro e
      have := congrFun e k
      simp at this
    have := h _ hk
    fin_cases k <;> simp [Fin.sum_univ_three, Pi.single_apply] at this ⊢ <;> linarith
  rw [Fin.sum_univ_three]
  linarith [key 0, key 1, key 2]
end OMAAux_S_mo_186445

theorem OMA.solution : type_of% @OMA.S_mo_186445.main := by exact @OMAAux_S_mo_186445.main_aux
