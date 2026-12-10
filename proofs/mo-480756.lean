import OMAStatements.S_mo_480756
import Mathlib

/-!
Part 1: a pullback gives the bijection on fibres by its universal property (existence of lifts
gives surjectivity, uniqueness gives injectivity); conversely the bijections build the lift of
any pullback cone. Part 2: the identity from discrete to indiscrete Bool is bijective on fibres
over points (maps out of a point are continuous into any space), but the square is not a
pullback, since lifting (𝟙, 𝟙) would give a continuous identity from indiscrete to discrete Bool.
-/

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_480756.main := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ w => ⟨fun hp _ b => ⟨?_, ?_⟩, fun H => ?_⟩, ?_⟩
  · intro a1 a2 h
    exact Subtype.ext (hp.hom_ext (congrArg Subtype.val h) (a1.2.trans a2.2.symm))
  · intro c
    exact ⟨⟨hp.lift c.1 b c.2, hp.lift_snd _ _ _⟩, Subtype.ext (hp.lift_fst _ _ _)⟩
  · refine IsPullback.of_isLimit' w (PullbackCone.IsLimit.mk w.w
      (fun s => ((H s.pt s.snd).2 ⟨s.fst, s.condition⟩).choose.1)
      (fun s => congrArg Subtype.val ((H s.pt s.snd).2 ⟨s.fst, s.condition⟩).choose_spec)
      (fun s => ((H s.pt s.snd).2 ⟨s.fst, s.condition⟩).choose.2) ?_)
    intro s m h1 h2
    have he := ((H s.pt s.snd).2 ⟨s.fst, s.condition⟩).choose_spec
    have key : (⟨m, h2⟩ : {a // a ≫ _ = s.snd}) =
        ((H s.pt s.snd).2 ⟨s.fst, s.condition⟩).choose :=
      (H s.pt s.snd).1 (Subtype.ext (h1.trans (congrArg Subtype.val he).symm))
    exact congrArg Subtype.val key
  · refine ⟨⟨rfl⟩, fun b => ⟨?_, ?_⟩, ?_⟩
    · intro a1 a2 _
      exact Subtype.ext (TopCat.ext fun x =>
        congrArg (fun k : TopCat.of PUnit ⟶ OMA.S_mo_480756.indiscreteBool => k x)
          (a1.2.trans a2.2.symm))
    · intro c
      have hc : c.1 = b := (Category.comp_id _).symm.trans (c.2.trans (Category.comp_id _))
      refine ⟨⟨@TopCat.ofHom PUnit Bool _ ⊥
        (@ContinuousMap.mk PUnit Bool _ ⊥ (fun x => b x) continuous_bot), ?_⟩, Subtype.ext ?_⟩
      · exact TopCat.ext fun _ => rfl
      · rw [hc]
        exact TopCat.ext fun _ => rfl
    · intro hP
      have hs := hP.lift_fst (𝟙 OMA.S_mo_480756.indiscreteBool) (𝟙 _) rfl
      generalize hP.lift (𝟙 OMA.S_mo_480756.indiscreteBool) (𝟙 _) rfl = s at hs
      have hsx : ∀ x : Bool, s x = x := fun x =>
        congrArg (fun k : OMA.S_mo_480756.indiscreteBool ⟶ OMA.S_mo_480756.indiscreteBool => k x) hs
      have hopen := s.hom.continuous.isOpen_preimage {true}
        (@isOpen_discrete Bool ⊥ (discreteTopology_bot Bool) {true})
      have hpre : s.hom ⁻¹' {true} = ({true} : Set Bool) := Set.ext fun x =>
        ⟨fun h => (hsx x).symm.trans h, fun h => (hsx x).trans h⟩
      rw [hpre] at hopen
      rcases (TopologicalSpace.isOpen_top_iff _).mp hopen with h | h
      · exact Set.singleton_ne_empty true h
      · have hf : false ∈ ({true} : Set Bool) := by
          rw [h]
          exact Set.mem_univ _
        exact Bool.false_ne_true hf
