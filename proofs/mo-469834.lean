import OMAStatements.S_mo_469834

open OMA.S_mo_469834

namespace OMA.P_mo_469834

def sec : H Unit →ₗ[ℤ] H (Unit × Bool) where
  toFun x p := if p.2 = true then x () else 0
  map_add' := by
    intro x y
    funext p
    by_cases h : p.2 = true <;> simp [h]
  map_smul' := by
    intro c x
    funext p
    by_cases h : p.2 = true <;> simp [h]

lemma key (t : TensorProduct ℤ (H Unit) (H Bool)) : leray sec t ((), false) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    first
      | (show sec x ((), false) * y false = 0; simp [sec])
      | (unfold leray; erw [TensorProduct.lift.tmul]; simp [sec])
  | add x y hx hy =>
    rw [map_add, Pi.add_apply, hx, hy, add_zero]

end OMA.P_mo_469834

open OMA.P_mo_469834 in
theorem OMA.solution : type_of% @OMA.S_mo_469834.main := by
  refine ⟨Unit, Bool, inferInstance, inferInstance, true, sec, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    funext f
    simp [restrict, sec]
  · intro h
    obtain ⟨t, ht⟩ := h.2 (fun _ => 1)
    have h1 := congrFun ht ((), false)
    rw [key] at h1
    exact absurd h1 (by norm_num)
