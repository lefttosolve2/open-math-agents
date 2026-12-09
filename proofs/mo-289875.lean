import OMAStatements.S_mo_289875
import Mathlib

open OMA.S_mo_289875 in
theorem OMA.solution : type_of% @OMA.S_mo_289875.main := by
  intro A _ _ r
  let stage (z : Cycles A r) : Stages A r :=
    ⟨z.2.2.1.choose, z, fun x hx => z.2.2.1.choose_spec x (by omega)⟩
  have liftStage (s t : Stages A r) : PeriodicBoundary s.2.val t.2.val → AtCommonStage s t := by
    rintro ⟨L, f, hc, hb, hd⟩
    exact ⟨s.1 + t.1 + L, by omega, by omega, f, hc, fun x hx => hb x (by omega), hd⟩
  refine ⟨{
    toFun := Quot.lift (fun s => Quot.mk _ s.2.val) (fun _ _ ⟨_, _, _, h⟩ => Quot.sound ⟨_, h⟩)
    invFun := Quot.lift (fun z => Quot.mk _ (stage z))
      (fun z w h => Quot.sound (liftStage (stage z) (stage w) h))
    left_inv := Quot.ind ?_
    right_inv := Quot.ind fun _ => rfl }, fun _ => rfl⟩
  intro s
  apply Quot.sound (liftStage (stage s.2.val) s ?_)
  exact ⟨0, fun _ => 0, ⟨rfl, fun _ => ⟨0, by simp⟩, fun _ _ _ => rfl⟩,
    fun _ _ => rfl, fun x => by simp [differential, stage]⟩
