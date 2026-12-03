import OMAStatements.S_mo_420110

namespace OMA.P_mo_420110

theorem solution : type_of% @OMA.S_mo_420110.main := by
  intro Ω _ n F hF
  refine ⟨fun i j x => F x i j, hF, fun x => ?_⟩
  ext a b
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp [Matrix.single]
    · intro j _ hjb; simp [Matrix.single, hjb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hia
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Matrix.single, hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

end OMA.P_mo_420110

theorem OMA.solution : type_of% @OMA.S_mo_420110.main :=
  OMA.P_mo_420110.solution
