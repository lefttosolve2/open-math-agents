import OMAStatements.S_mo_392844
import Mathlib

open OMA.S_mo_392844

theorem OMA.solution : type_of% @OMA.S_mo_392844.main := by
  intro R _ _ _ _ _ _ p _ d hd H _ e
  constructor
  · intro X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hq f
    obtain ⟨x, hx⟩ := hq (f 1)
    let g : R →L[R] X :=
      { toLinearMap := { toFun := fun r => r • x, map_add' := fun a b => add_smul a b x,
                         map_smul' := fun a b => mul_smul a b x }
        cont := continuous_id.smul continuous_const }
    refine ⟨g, fun r => ?_⟩
    change q (r • x) = f r
    rw [map_smul, hx, ← map_smul, smul_eq_mul, mul_one]
  · intro h
    haveI := h d (Nat.ne_of_gt hd)
    exact zero_ne_one (show (0 : ℤ_[p]) = 1 from
      e.surjective.subsingleton.elim 0 1)
