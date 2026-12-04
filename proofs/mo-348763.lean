import OMAStatements.S_mo_348763
import Mathlib

namespace OMA.P_mo_348763

open CategoryTheory Opposite

/-- Two elements over `(true, true)`, one element (`false`) over every other object. -/
abbrev ZObj (X : (Bool × Bool)ᵒᵖ) : Type :=
  {z : Bool // (X.unop.1 && X.unop.2) = true ∨ z = false}

/-- Restriction: keep the value over `(true, true)`, send everything else to `false`. -/
def ZMap (X Y : (Bool × Bool)ᵒᵖ) (z : ZObj X) : ZObj Y :=
  ⟨z.1 && (Y.unop.1 && Y.unop.2), by
    cases h : (Y.unop.1 && Y.unop.2) <;> simp⟩

/-- The presheaf on `Bool × Bool`. -/
def Z : (Bool × Bool)ᵒᵖ ⥤ Type where
  obj := ZObj
  map {X Y} _ := TypeCat.ofHom (ZMap X Y)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro z
    rcases z with ⟨z, hz⟩
    apply Subtype.ext
    rcases hz with h | h
    · show (z && (X.unop.1 && X.unop.2)) = z
      rw [h, Bool.and_true]
    · show (z && (X.unop.1 && X.unop.2)) = z
      rw [h, Bool.false_and]
  map_comp {X Y W} f g := by
    have h1 : W.unop.1 ≤ Y.unop.1 := leOfHom g.unop.1
    have h2 : W.unop.2 ≤ Y.unop.2 := leOfHom g.unop.2
    apply ConcreteCategory.hom_ext
    intro z
    rcases z with ⟨z, hz⟩
    apply Subtype.ext
    show (z && (W.unop.1 && W.unop.2)) =
      ((z && (Y.unop.1 && Y.unop.2)) && (W.unop.1 && W.unop.2))
    revert h1 h2
    rcases W with ⟨⟨a, b⟩⟩
    rcases Y with ⟨⟨c, d⟩⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases z <;> decide

theorem sub1 : ∀ u v : Z.obj (op (false, true)), u = v := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  have hu' : u = false := hu.resolve_left (by decide)
  have hv' : v = false := hv.resolve_left (by decide)
  subst hu'
  subst hv'
  rfl

theorem sub2 : ∀ u v : Z.obj (op (true, false)), u = v := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  have hu' : u = false := hu.resolve_left (by decide)
  have hv' : v = false := hv.resolve_left (by decide)
  subst hu'
  subst hv'
  rfl

end OMA.P_mo_348763

open CategoryTheory Opposite OMA.P_mo_348763 in
theorem OMA.solution : type_of% @OMA.S_mo_348763.main := by
  refine ⟨Bool, Bool, inferInstance, inferInstance, Z, ?_⟩
  rintro X Y ⟨e, he, hnat⟩
  obtain ⟨z1, hz1⟩ : ∃ z : Z.obj (op (true, true)), Subtype.val z = true :=
    ⟨(⟨true, Or.inl rfl⟩ : ZObj (op (true, true))), rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ z : Z.obj (op (true, true)), Subtype.val z = false :=
    ⟨(⟨false, Or.inl rfl⟩ : ZObj (op (true, true))), rfl⟩
  have f : (false : Bool) ⟶ true := homOfLE (by decide)
  have k1 := ((hnat f (𝟙 true) z1).symm.trans
    (congrArg (e false true) (sub1 _ _))).trans (hnat f (𝟙 true) z2)
  have k2 := ((hnat (𝟙 true) f z1).symm.trans
    (congrArg (e true false) (sub2 _ _))).trans (hnat (𝟙 true) f z2)
  have idY : ∀ x : Y.obj (op true), Y.map (𝟙 true).op x = x :=
    fun x => Functor.map_id_apply Y (op true) x
  have idX : ∀ x : X.obj (op true), X.map (𝟙 true).op x = x :=
    fun x => Functor.map_id_apply X (op true) x
  have hs : (e true true z1).2 = (e true true z2).2 := by
    have h := congrArg Prod.snd k1
    dsimp only at h
    exact ((idY _).symm.trans h).trans (idY _)
  have hf : (e true true z1).1 = (e true true z2).1 := by
    have h := congrArg Prod.fst k2
    dsimp only at h
    exact ((idX _).symm.trans h).trans (idX _)
  have h12 : z1 = z2 := he true true (Prod.ext hf hs)
  have h3 := congrArg Subtype.val h12
  rw [hz1, hz2] at h3
  exact Bool.noConfusion h3
