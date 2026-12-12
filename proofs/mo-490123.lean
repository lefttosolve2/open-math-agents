import OMAStatements.S_mo_490123
import Mathlib
open CategoryTheory Limits Opposite
universe v u

theorem OMA.key {C : Type u} [Category.{max u v} C] (J : GrothendieckTopology C) [J.Subcanonical] (s : Square C) :
  (s.map J.yoneda).IsPushout ↔ ∀ F : Sheaf J (Type (max u v)), (s.op.map F.obj).IsPullback := by
  rw [Square.isPushout_iff_op_map_yoneda_isPullback]
  refine forall_congr' fun F => ?_
  refine Square.IsPullback.iff_of_equiv _ _ J.yonedaEquiv J.yonedaEquiv J.yonedaEquiv J.yonedaEquiv ?_ ?_ ?_ ?_
  all_goals ext x; simp; exact (J.yonedaEquiv_naturality _ _).symm

theorem OMA.monoY {C : Type u} [Category.{max u v} C] (J : GrothendieckTopology C) [J.Subcanonical]
    {X Y : C} (f : X ⟶ Y) [Mono f] : Mono (J.yoneda.map f) := by
  apply Functor.mono_of_mono_map (sheafToPresheaf J _)
  show Mono (yoneda.map f)
  infer_instance

theorem OMA.aux {D : Type u} [Category.{max u v} D] (P : Dᵒᵖ ⥤ Type (max u v)) {T : Type (max u v)}
    {X1 X2 X3 W : D} (f : X1 ⟶ X2) (g : X1 ⟶ X3) (φ : W ⟶ X1)
    (a : T ⟶ P.obj (op X2)) (b : T ⟶ P.obj (op X3))
    (h : a ≫ P.map f.op = b ≫ P.map g.op) :
    a ≫ P.map (φ ≫ f).op = b ≫ P.map (φ ≫ g).op := by
  rw [op_comp, P.map_comp, op_comp, P.map_comp, ← Category.assoc, h, Category.assoc]

theorem OMA.back {C : Type u} [Category.{max u v} C] (J : GrothendieckTopology C)
    (sq : Square C) [Mono sq.f₂₄] [Mono sq.f₃₄]
    (h₁ : sq.IsPullback) (h₂ : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ J sq.X₄)
    (F : Sheaf J (Type (max u v))) : (sq.op.map F.obj).IsPullback := by
    have h₁' : IsPullback sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄ := h₁
    apply Square.IsPullback.mk
    refine PullbackCone.IsLimit.mk _
      (fun s ↦ F.2.amalgamateOfArrows _ h₂
        (fun j ↦ WalkingPair.casesOn j s.fst s.snd)
        (fun W ↦ by
          rintro (_ | _) (_ | _) a b fac
          · obtain rfl : a = b := (cancel_mono sq.f₂₄).1 fac
            rfl
          · obtain ⟨φ, rfl, rfl⟩ : ∃ φ : _ ⟶ sq.X₁, φ ≫ sq.f₁₂ = a ∧ φ ≫ sq.f₁₃ = b :=
              ⟨h₁'.lift a b fac, h₁'.lift_fst _ _ _, h₁'.lift_snd _ _ _⟩
            exact OMA.aux F.obj sq.f₁₂ sq.f₁₃ φ s.fst s.snd s.condition
          · obtain ⟨φ, rfl, rfl⟩ : ∃ φ : _ ⟶ sq.X₁, φ ≫ sq.f₁₂ = b ∧ φ ≫ sq.f₁₃ = a :=
              ⟨h₁'.lift b a fac.symm, h₁'.lift_fst _ _ _, h₁'.lift_snd _ _ _⟩
            exact OMA.aux F.obj sq.f₁₃ sq.f₁₂ φ s.snd s.fst s.condition.symm
          · obtain rfl : a = b := (cancel_mono sq.f₃₄).1 fac
            rfl)) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_)
    · exact F.2.amalgamateOfArrows_map _ _ _ _ WalkingPair.left
    · exact F.2.amalgamateOfArrows_map _ _ _ _ WalkingPair.right
    · apply F.2.hom_ext_ofArrows _ h₂
      rintro (_ | _)
      · rw [F.2.amalgamateOfArrows_map _ _ _ _ WalkingPair.left]
        exact hm₁
      · rw [F.2.amalgamateOfArrows_map _ _ _ _ WalkingPair.right]
        exact hm₂

theorem OMA.cover {C : Type u} [Category.{max u v} C] (J : GrothendieckTopology C)
    (s : Square C) (H : ∀ F : Sheaf J (Type (max u v)), (s.op.map F.obj).IsPullback) :
    Sieve.ofTwoArrows s.f₂₄ s.f₃₄ ∈ J s.X₄ := by
  let Ω : Sheaf J (Type (max u v)) :=
    ⟨(Functor.closedSieves J).toFunctor, (isSheaf_iff_isSheaf_of_type _ _).2 (classifier_isSheaf J)⟩
  have hP := (H Ω)
  set S := Sieve.ofTwoArrows s.f₂₄ s.f₃₄
  rw [← J.close_eq_top_iff_mem]
  have htop : J.IsClosed (⊤ : Sieve s.X₄) := by
    intro Y f _
    trivial
  suffices (⟨J.close S, J.close_isClosed S⟩ : Ω.obj.obj (op s.X₄)) = (⟨(⊤ : Sieve s.X₄), htop⟩ : Ω.obj.obj (op s.X₄)) by
    rw [Subtype.ext_iff] at this
    exact this
  have hf : ∀ {Y : C} (f : Y ⟶ s.X₄), S f → Ω.obj.map f.op (⟨J.close S, J.close_isClosed S⟩ : Ω.obj.obj (op s.X₄)) = Ω.obj.map f.op (⟨(⊤ : Sieve s.X₄), htop⟩ : Ω.obj.obj (op s.X₄)) := by
    intro Y f hf
    apply Subtype.ext
    show (J.close S).pullback f = (⊤ : Sieve s.X₄).pullback f
    rw [Sieve.pullback_top, ← J.pullback_close, S.pullback_eq_top_of_mem hf,
      J.close_eq_top_iff_mem]
    apply J.top_mem
  exact Types.ext_of_isPullback hP (hf s.f₂₄ ⟨_, 𝟙 _, _, Presieve.ofArrows.mk WalkingPair.left, Category.id_comp _⟩) (hf s.f₃₄ ⟨_, 𝟙 _, _, Presieve.ofArrows.mk WalkingPair.right, Category.id_comp _⟩)

theorem OMA.solution : type_of% @OMA.S_mo_490123.main := by
  intro C _ J _ s _ _
  constructor
  · intro H
    have H' : IsPushout (J.yoneda.map s.f₁₂) (J.yoneda.map s.f₁₃) (J.yoneda.map s.f₂₄) (J.yoneda.map s.f₃₄) := H
    have := OMA.monoY J s.f₁₂
    have := OMA.monoY J s.f₁₃
    have := J.yonedaFullyFaithful.full
    have := J.yonedaFullyFaithful.faithful
    have m34 : Mono (J.yoneda.map s.f₃₄) := Adhesive.mono_of_isPushout_of_mono_left H'
    have m24 : Mono (J.yoneda.map s.f₂₄) := Adhesive.mono_of_isPushout_of_mono_right H'
    refine ⟨J.yoneda.mono_of_mono_map m24, J.yoneda.mono_of_mono_map m34, ?_, OMA.cover J s ((OMA.key J s).1 H)⟩
    have hpb := Adhesive.isPullback_of_isPushout_of_mono_left H'
    exact Square.IsPullback.of_map J.yoneda hpb
  · rintro ⟨h24, h34, h1, h2⟩
    exact (OMA.key J s).2 (OMA.back J s h1 h2)
