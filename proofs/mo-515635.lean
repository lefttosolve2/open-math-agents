import OMAStatements.S_mo_515635
import Mathlib
open OMA.S_mo_515635

theorem OMA.solution : type_of% @OMA.S_mo_515635.main := by
  refine ⟨fun L P M _ φ => ⟨fun h => let f : State P M →o State P M := ⟨_, h⟩; ⟨f.lfp, f.map_lfp, fun _ => f.lfp_le⟩, fun n hn => ?_, fun h => dif_neg h⟩, fun M E => ⟨funext₂ fun x z => propext (Relation.transGen_iff _ _ _).symm, fun s hs x z h => ?_⟩, fun A step => ?_⟩
  · rw [partialFP, dif_pos ⟨n, hn⟩]
    have hm := (⟨n, hn⟩ : ∃ k, update (M := M) φ ((update φ)^[k] ⊥) = (update φ)^[k] ⊥).choose_spec
    calc _ = _ := (Function.iterate_fixed hm n).symm
      _ = _ := by rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
      _ = _ := Function.iterate_fixed hn _
  · induction h with
    | single e => exact hs _ _ (.inl e)
    | tail _ e ih => exact hs _ _ (.inr ⟨_, ih, e⟩)
  let s (n : ℕ) : A := Nat.strongRecOn n fun k rec => step k fun i => rec i i.isLt
  have eqn n : s n = step n fun i => s i := Nat.strongRecOn_eq (motive := fun _ => A) (fun k rec => step k fun i => rec i i.isLt) n
  refine ⟨s, eqn, fun t ht => funext fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih => rw [ht n, eqn n]; exact congrArg _ (funext fun i => ih i i.isLt)
