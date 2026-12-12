import OMAStatements.S_mo_503669
import Mathlib

open OMA.S_mo_503669 Module
theorem OMA.solution : type_of% @OMA.S_mo_503669.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y v t
    constructor
    · rintro ⟨_,rfl,rfl,h,rfl⟩; simp_all
    · rintro ⟨rfl,rfl,rfl,rfl⟩; simp
  · intro s v r y a
    refine ⟨by ring,by ring,fun h => ⟨?_,?_⟩⟩
    · rw [← mul_assoc,h,one_mul]
    · rw [add_sub_cancel_left,← mul_assoc,h,one_mul]
  · intro x y v t
    exact ⟨by ring,by intros; simp_all⟩
  · intro m
    have hi : Function.Injective (diag m) := fun _ _ h => congrFun h 0
    have hr := (diag m).range.finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj hi, finrank_self,finrank_pi,Fintype.card_fin] at hr
    omega
