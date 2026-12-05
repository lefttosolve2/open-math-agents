import OMAStatements.S_mo_210237

open OMA.S_mo_210237

namespace OMA.P_mo_210237

universe u

theorem key {α : Type u} (z : α) (step : ℕ → α → α) (n : ℕ) :
    (stepPair step)^[n] (0, z) = (n, (Nat.rec z step n : α)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

end OMA.P_mo_210237

theorem OMA.solution : type_of% @OMA.S_mo_210237.main := by
  refine ⟨fun α z step => ⟨rfl, fun n => congrArg Prod.fst (OMA.P_mo_210237.key z step n), fun n => ?_,
    fun n => congrArg Prod.snd (OMA.P_mo_210237.key z step n)⟩, ?_⟩
  · exact (congrArg Prod.snd (OMA.P_mo_210237.key z step (n + 1))).trans
      (congrArg (step n) (congrArg Prod.snd (OMA.P_mo_210237.key z step n)).symm)
  · intro α z step n
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (congrArg step ih).trans (Function.iterate_succ_apply' step n z).symm
