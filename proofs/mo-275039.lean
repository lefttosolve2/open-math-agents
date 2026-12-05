import OMAStatements.S_mo_275039
open OMA.S_mo_275039
open Matrix Set Bornology Function
namespace OMAAux_S_mo_275039

theorem main_aux : ¬ (∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (_ : Nonempty n) (A : Set (E n)),
      IsBoundedSmoothDomain A ∧
        IsOpen A ∧
          ContractibleSpace A ∧
            ∀ (B : Set (E n)) (x : E n) (f g : E n → E n),
              IsOpen B → StarConvex ℝ x B → ¬ IsSymplectomorphism A B f g) := by
  rintro ⟨n, _, _, _, A, hA, hAo, hAc, h⟩
  refine h ∅ 0 id id isOpen_empty (fun y hy => hy.elim) ⟨contDiffOn_id, ?_, ?_, fun x _ => ?_⟩
  · exact contDiffOn_id
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [fderiv_id]
    rw [show LinearMap.toMatrix' (ContinuousLinearMap.id ℝ (E n)).toLinearMap = 1 from
      LinearMap.toMatrix'_id]
    exact one_mem _
end OMAAux_S_mo_275039

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275039.main) := by exact @OMAAux_S_mo_275039.main_aux
