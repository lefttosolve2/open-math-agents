import OMAStatements.S_mo_498889
import Mathlib

namespace OMAaux498889

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C]

lemma isHomLift_iff {a b : Arrow C} (χ : a ⟶ b) (g : a.right ⟶ b.right) :
    IsHomLift (Arrow.rightFunc : Arrow C ⥤ C) g χ ↔ g = χ.right := by
  constructor
  · intro h
    exact @IsHomLift.eq_of_isHomLift _ _ _ _ Arrow.rightFunc a b g χ h
  · rintro rfl
    exact IsHomLift.map Arrow.rightFunc χ

lemma sc_univ {a b : Arrow C} (f : a ⟶ b) (hpb : IsPullback f.left a.hom b.hom f.right)
    (a' : Arrow C) (g : a'.right ⟶ a.right) (φ' : a' ⟶ b) (hr : g ≫ f.right = φ'.right) :
    ∃! χ : a' ⟶ a, g = χ.right ∧ χ ≫ f = φ' := by
  have hw : φ'.left ≫ b.hom = (a'.hom ≫ g) ≫ f.right := by
    rw [Category.assoc, hr]
    exact Arrow.w φ'
  refine ⟨Arrow.homMk (hpb.lift φ'.left (a'.hom ≫ g) hw) g (hpb.lift_snd _ _ _), ⟨rfl, ?_⟩, ?_⟩
  · apply Arrow.hom_ext
    · simp
    · simpa using hr
  · rintro χ ⟨hχr, hχf⟩
    have h1 : χ.left ≫ f.left = φ'.left := by
      rw [← hχf]
      rfl
    have h2 : χ.left ≫ a.hom = a'.hom ≫ g := by
      rw [hχr]
      exact Arrow.w χ
    apply Arrow.hom_ext
    · apply hpb.hom_ext
      · rw [h1]
        exact (hpb.lift_fst _ _ _).symm
      · rw [h2]
        exact (hpb.lift_snd _ _ _).symm
    · simp [hχr]

/-- A pullback square is a strongly cartesian arrow for the codomain functor. -/
lemma sc_of_pb {a b : Arrow C} (f : a ⟶ b) (hpb : IsPullback f.left a.hom b.hom f.right) :
    IsStronglyCartesian Arrow.rightFunc f.right f := by
  refine { toIsHomLift := IsHomLift.map Arrow.rightFunc f, universal_property' := ?_ }
  intro a' g φ' hφ'
  have hr : g ≫ f.right = φ'.right := (isHomLift_iff φ' (g ≫ f.right)).1 hφ'
  obtain ⟨χ, ⟨h1, h2⟩, h3⟩ := sc_univ f hpb a' g φ' hr
  refine ⟨χ, ⟨(isHomLift_iff χ g).2 h1, h2⟩, ?_⟩
  rintro χ' ⟨h4, h5⟩
  exact h3 χ' ⟨(isHomLift_iff χ' g).1 h4, h5⟩

/-- A strongly cartesian arrow for the codomain functor is a pullback square. -/
lemma pb_of_sc {a b : Arrow C} (f : a ⟶ b)
    (hsc : IsStronglyCartesian Arrow.rightFunc f.right f) :
    IsPullback f.left a.hom b.hom f.right := by
  have key : ∀ (W : C) (h : W ⟶ b.left) (k : W ⟶ a.right), h ≫ b.hom = k ≫ f.right →
      ∃ m : W ⟶ a.left, (m ≫ f.left = h ∧ m ≫ a.hom = k) ∧
        ∀ m' : W ⟶ a.left, m' ≫ f.left = h → m' ≫ a.hom = k → m' = m := by
    intro W h k hk
    have hφ : IsHomLift (Arrow.rightFunc : Arrow C ⥤ C) (𝟙 a.right ≫ f.right)
        (Arrow.homMk (f := Arrow.mk k) (g := b) h f.right hk) :=
      (isHomLift_iff _ _).2 (by simp)
    obtain ⟨χ, ⟨hχ, hχf⟩, huniq⟩ :=
      @IsStronglyCartesian.universal_property' C (Arrow C) _ _ Arrow.rightFunc _ _ _ _ f.right f
        hsc (Arrow.mk k) (𝟙 a.right) (Arrow.homMk (f := Arrow.mk k) (g := b) h f.right hk) hφ
    have hχr : 𝟙 a.right = χ.right := (isHomLift_iff χ (𝟙 a.right)).1 hχ
    refine ⟨χ.left, ⟨?_, ?_⟩, ?_⟩
    · rw [← Arrow.comp_left, hχf]
      rfl
    · have := Arrow.w χ
      rw [← hχr] at this
      simpa using this
    · intro m' h1 h2
      have hm : Arrow.homMk (f := Arrow.mk k) (g := a) m' (𝟙 a.right) (by simpa using h2) = χ := by
        apply huniq
        refine ⟨(isHomLift_iff _ _).2 rfl, ?_⟩
        apply Arrow.hom_ext
        · simpa using h1
        · simp
      rw [← hm]
      rfl
  exact IsPullback.of_isLimit' ⟨Arrow.w f⟩
    (PullbackCone.IsLimit.mk _
      (fun s => Classical.choose (key s.pt s.fst s.snd s.condition))
      (fun s => (Classical.choose_spec (key s.pt s.fst s.snd s.condition)).1.1)
      (fun s => (Classical.choose_spec (key s.pt s.fst s.snd s.condition)).1.2)
      (fun s m h1 h2 => (Classical.choose_spec (key s.pt s.fst s.snd s.condition)).2 m h1 h2))

end OMAaux498889

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_498889.main := by
  refine ⟨?_, ?_⟩
  · intro E B _ _ p a b c f g hg
    constructor
    · intro hf
      rw [Functor.map_comp]
      exact IsStronglyCartesian.comp p
    · intro hfg
      rw [Functor.map_comp] at hfg
      exact IsStronglyCartesian.of_comp p (f := p.map f) (g := p.map g) (φ := f) (ψ := g)
  · intro C _ a b f
    exact ⟨OMAaux498889.pb_of_sc f, OMAaux498889.sc_of_pb f⟩
