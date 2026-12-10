import OMAStatements.S_mo_480756
import Mathlib

open CategoryTheory Limits

theorem Yp1 (C : Type*) [Category C] (A B D E : C)
    (p : A ⟶ B) (q : A ⟶ D) (f : B ⟶ E) (g : D ⟶ E) (w : CommSq p q f g) :
    IsPullback p q f g ↔ ∀ (T : C) (b : T ⟶ D), Function.Bijective (OMA.S_mo_480756.fiberMap w b) := by
  constructor
  · intro hP T b
    constructor
    · rintro ⟨a1, h1⟩ ⟨a2, h2⟩ h
      have h' : a1 ≫ p = a2 ≫ p := congrArg Subtype.val h
      apply Subtype.ext
      exact hP.hom_ext h' (h1.trans h2.symm)
    · rintro ⟨x, hx⟩
      refine ⟨⟨hP.lift x b hx, hP.lift_snd _ _ _⟩, ?_⟩
      apply Subtype.ext
      exact hP.lift_fst _ _ _
  · intro hb
    refine IsPullback.of_isLimit' w ?_
    refine PullbackCone.IsLimit.mk w.w
      (fun s => ((hb s.pt s.snd).2 ⟨s.fst, s.condition⟩).choose.1)
      (fun s => congrArg Subtype.val ((hb s.pt s.snd).2 ⟨s.fst, s.condition⟩).choose_spec)
      (fun s => ((hb s.pt s.snd).2 ⟨s.fst, s.condition⟩).choose.2)
      (fun s m h1 h2 => ?_)
    have := (hb s.pt s.snd).1 (a₁ := ⟨m, h2⟩)
      (a₂ := ((hb s.pt s.snd).2 ⟨s.fst, s.condition⟩).choose)
      (by
        apply Subtype.ext
        rw [((hb s.pt s.snd).2 ⟨s.fst, s.condition⟩).choose_spec]
        exact h1)
    exact congrArg Subtype.val this

theorem Yr_apply (x : OMA.S_mo_480756.discreteBool) :
    (ConcreteCategory.hom OMA.S_mo_480756.refineTopology) x = x := rfl

theorem OMA.solution : type_of% @OMA.S_mo_480756.main := by
  refine ⟨Yp1, ⟨by simp⟩, ?_, ?_⟩
  · intro b
    constructor
    · rintro ⟨a1, h1⟩ ⟨a2, h2⟩ h
      have h' := congrArg Subtype.val h
      simp only [OMA.S_mo_480756.fiberMap] at h'
      apply Subtype.ext
      ext u
      have := ConcreteCategory.congr_hom h' u
      exact this
    · rintro ⟨x, hx⟩
      have hx' : x = b := by simpa using hx
      subst hx'
      let a : TopCat.of PUnit ⟶ OMA.S_mo_480756.discreteBool :=
        @TopCat.ofHom PUnit Bool _ ⊥
          (@ContinuousMap.mk PUnit Bool _ ⊥ (fun u => (ConcreteCategory.hom x) u)
            (by exact continuous_of_discreteTopology))
      have ha : a ≫ OMA.S_mo_480756.refineTopology = x := by
        ext u; rfl
      refine ⟨⟨a, ha⟩, ?_⟩
      apply Subtype.ext
      exact ha
  · intro hP
    have hl := hP.lift_fst (𝟙 OMA.S_mo_480756.indiscreteBool) (𝟙 OMA.S_mo_480756.indiscreteBool) rfl
    set l := hP.lift (𝟙 OMA.S_mo_480756.indiscreteBool) (𝟙 OMA.S_mo_480756.indiscreteBool) rfl
    have hfun : ∀ x : OMA.S_mo_480756.indiscreteBool, (ConcreteCategory.hom l) x = x := by
      intro x
      have := ConcreteCategory.congr_hom hl x
      exact this
    have hc := (ConcreteCategory.hom l).continuous
    have ho : @IsOpen Bool ⊥ {true} := by
      letI : TopologicalSpace Bool := ⊥
      haveI : DiscreteTopology Bool := ⟨rfl⟩
      exact isOpen_discrete _
    have key : @IsOpen Bool ⊤ ((ConcreteCategory.hom l) ⁻¹' {true}) := hc.isOpen_preimage _ ho
    have hpre : ∀ x : Bool, x ∈ (ConcreteCategory.hom l) ⁻¹' {true} ↔ x ∈ ({true} : Set Bool) := by
      intro x
      show (ConcreteCategory.hom l) x = true ↔ x = true
      rw [hfun x]; exact Iff.rfl
    have this : @IsOpen Bool ⊤ ({true} : Set Bool) := by
      convert key using 1
      ext x; exact (hpre x).symm
    rcases (TopologicalSpace.isOpen_top_iff _).1 this with h | h
    · exact absurd (h ▸ Set.mem_singleton true) (Set.notMem_empty true)
    · have : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false
      simp at this
