import OMAStatements.S_mo_392844

namespace OMA.P_mo_392844

open OMA.S_mo_392844

theorem solution : type_of% @OMA.S_mo_392844.main := by
  intro R _ _ _ _ _ _ p _ d hd H _ topPD
  constructor
  · intro X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hq f
    obtain ⟨x, hx⟩ := hq (f 1)
    refine ⟨{
      toLinearMap := {
        toFun := fun r => r • x
        map_add' := fun a b => add_smul a b x
        map_smul' := fun a b => by simp [smul_smul]
      }
      cont := continuous_id.smul continuous_const
    }, fun r => ?_⟩
    change q (r • x) = f r
    rw [map_smul, hx, ← map_smul, smul_eq_mul, mul_one]
  · intro hsub
    have hsd : Subsingleton (H d) := hsub d (Nat.ne_of_gt hd)
    have h01 : topPD.symm (0 : ℤ_[p]) = topPD.symm (1 : ℤ_[p]) := Subsingleton.elim _ _
    have hzero : (0 : ℤ_[p]) = 1 := topPD.symm.injective h01
    exact zero_ne_one hzero

end OMA.P_mo_392844

theorem OMA.solution : type_of% @OMA.S_mo_392844.main :=
  OMA.P_mo_392844.solution
