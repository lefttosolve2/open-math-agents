import OMAStatements.S_mo_259824
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259824.main) := by
  intro h
  have hn : Group.IsNilpotent (Subgroup.zpowers (Equiv.swap (0 : Fin 2) 1)) :=
    @CommGroup.isNilpotent _
      { (inferInstance : Group (Subgroup.zpowers (Equiv.swap (0 : Fin 2) 1))) with
        mul_comm := fun a b => (Subgroup.zpowers_isMulCommutative _).is_comm.comm a b }
  refine h 2 (Subgroup.zpowers (Equiv.swap (0 : Fin 2) 1)) ?_ hn (Equiv.swap 0 1)
    (Subgroup.mem_zpowers _) ⟨0, 1, by decide, rfl⟩
  intro a b
  by_cases hab : a = b
  · exact ⟨1, Subgroup.one_mem _, by simp [hab]⟩
  · refine ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _, ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all

