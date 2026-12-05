import OMAStatements.S_mo_337620
open OMA.S_mo_337620
namespace OMAAux_S_mo_337620

theorem main_aux : ∀ (V : Type) [AddCommGroup V] (b : V →ₗ[ℤ] V →ₗ[ℤ] ℤ) (d : V),
  (d ≠ 0 → b d d = -1 → transform b d d = 0 ∧ ¬ Function.Injective (transform b d)) ∧
  (b d d = -2 → transform b d d = -d)  := by
  intro V _ b d
  constructor
  · intro hd h
    have e : OMA.S_mo_337620.transform b d d = 0 := by
      unfold OMA.S_mo_337620.transform
      rw [h, neg_one_smul, add_neg_cancel]
    refine ⟨e, fun hi => hd (hi (e.trans ?_))⟩
    simp [OMA.S_mo_337620.transform]
  · intro h
    unfold OMA.S_mo_337620.transform
    rw [h]
    module
end OMAAux_S_mo_337620

theorem OMA.solution : type_of% @OMA.S_mo_337620.main := by exact @OMAAux_S_mo_337620.main_aux
