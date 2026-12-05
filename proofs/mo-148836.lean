import OMAStatements.S_mo_148836
import Mathlib

namespace OMA.S_mo_148836
open CategoryTheory Opposite

universe u

/-- The embedding of `C` in the envelope, given by Yoneda. -/
abbrev J (C : Type u) [SmallCategory C] : C ⥤ KaroubiEnvelope C :=
  ObjectProperty.lift _ yoneda (fun c => ⟨c, ⟨Retract.refl _⟩⟩)

instance (C : Type u) [SmallCategory C] : (J C).Full := by
  unfold J; infer_instance

/-- Restriction of presheaves along `J`. -/
abbrev R (C : Type u) [SmallCategory C] :
    ((KaroubiEnvelope C)ᵒᵖ ⥤ Type u) ⥤ (Cᵒᵖ ⥤ Type u) :=
  (Functor.whiskeringLeft _ _ _).obj (J C).op

variable {C : Type u} [SmallCategory C]

lemma exists_retract (Q : KaroubiEnvelope C) :
    ∃ (c : C) (i : Q ⟶ (J C).obj c) (r : (J C).obj c ⟶ Q), i ≫ r = 𝟙 Q := by
  obtain ⟨c, ⟨ρ⟩⟩ := Q.property
  refine ⟨c, ObjectProperty.homMk ρ.i, ObjectProperty.homMk ρ.r, ?_⟩
  apply ObjectProperty.hom_ext
  exact ρ.retract

lemma tau_nat {G G' : (KaroubiEnvelope C)ᵒᵖ ⥤ Type u} (τ : (J C).op ⋙ G ⟶ (J C).op ⋙ G')
    {c d : C} (h : (J C).obj d ⟶ (J C).obj c) :
    G.map h.op ≫ τ.app (op d) = τ.app (op c) ≫ G'.map h.op := by
  obtain ⟨g, rfl⟩ := (J C).map_surjective h
  exact τ.naturality g.op

lemma app_eq {G G' : (KaroubiEnvelope C)ᵒᵖ ⥤ Type u} (α : G ⟶ G') {Q : KaroubiEnvelope C}
    {c : C} (i : Q ⟶ (J C).obj c) (r : (J C).obj c ⟶ Q) (h : i ≫ r = 𝟙 Q) :
    α.app (op Q) = G.map r.op ≫ α.app (op ((J C).obj c)) ≫ G'.map i.op := by
  rw [← α.naturality i.op, ← Category.assoc, ← G.map_comp, ← op_comp, h, op_id, G.map_id,
    Category.id_comp]

lemma nat_aux {G G' : (KaroubiEnvelope C)ᵒᵖ ⥤ Type u} (τ : (J C).op ⋙ G ⟶ (J C).op ⋙ G')
    {Q Q' : KaroubiEnvelope C} (φ : Q' ⟶ Q) {c d : C}
    (i : Q ⟶ (J C).obj c) (r : (J C).obj c ⟶ Q) (h : i ≫ r = 𝟙 Q)
    (i' : Q' ⟶ (J C).obj d) (r' : (J C).obj d ⟶ Q') (h' : i' ≫ r' = 𝟙 Q') :
    G.map φ.op ≫ G.map r'.op ≫ τ.app (op d) ≫ G'.map i'.op =
      (G.map r.op ≫ τ.app (op c) ≫ G'.map i.op) ≫ G'.map φ.op := by
  have k1 : r' ≫ φ = (r' ≫ φ ≫ i) ≫ r := by
    rw [Category.assoc, Category.assoc, h, Category.comp_id]
  have k2 : i' ≫ (r' ≫ φ ≫ i) = φ ≫ i := by
    rw [← Category.assoc, h', Category.id_comp]
  have e1 : G.map φ.op ≫ G.map r'.op = G.map r.op ≫ G.map (r' ≫ φ ≫ i).op := by
    rw [← G.map_comp, ← G.map_comp, ← op_comp, ← op_comp, ← k1]
  have e2 : G'.map (r' ≫ φ ≫ i).op ≫ G'.map i'.op = G'.map i.op ≫ G'.map φ.op := by
    rw [← G'.map_comp, ← G'.map_comp, ← op_comp, ← op_comp, k2]
  calc G.map φ.op ≫ G.map r'.op ≫ τ.app (op d) ≫ G'.map i'.op
      = (G.map φ.op ≫ G.map r'.op) ≫ τ.app (op d) ≫ G'.map i'.op := by
        simp only [Category.assoc]
    _ = G.map r.op ≫ (G.map (r' ≫ φ ≫ i).op ≫ τ.app (op d)) ≫ G'.map i'.op := by
        rw [e1]; simp only [Category.assoc]
    _ = G.map r.op ≫ τ.app (op c) ≫ (G'.map (r' ≫ φ ≫ i).op ≫ G'.map i'.op) := by
        rw [tau_nat τ]; simp only [Category.assoc]
    _ = (G.map r.op ≫ τ.app (op c) ≫ G'.map i.op) ≫ G'.map φ.op := by
        rw [e2]; simp only [Category.assoc]

instance : (R C).Faithful where
  map_injective := by
    intro G G' α β hαβ
    apply NatTrans.ext
    funext X
    obtain ⟨c, i, r, h⟩ := exists_retract X.unop
    have key : α.app (op ((J C).obj c)) = β.app (op ((J C).obj c)) :=
      congrArg (fun t => t.app (op c)) hαβ
    change α.app (op X.unop) = β.app (op X.unop)
    rw [app_eq α i r h, app_eq β i r h, key]

instance : (R C).Full where
  map_surjective := by
    intro G G' τ
    choose c i r h using (fun Q : KaroubiEnvelope C => exists_retract Q)
    let β : G ⟶ G' :=
      { app := fun X => G.map (r X.unop).op ≫ τ.app (op (c X.unop)) ≫ G'.map (i X.unop).op
        naturality := fun X Y f => nat_aux τ f.unop (i X.unop) (r X.unop) (h X.unop)
          (i Y.unop) (r Y.unop) (h Y.unop) }
    refine ⟨β, ?_⟩
    apply NatTrans.ext
    funext X
    change G.map (r ((J C).obj X.unop)).op ≫ τ.app (op (c ((J C).obj X.unop))) ≫
      G'.map (i ((J C).obj X.unop)).op = τ.app (op X.unop)
    rw [← tau_nat τ (i ((J C).obj X.unop)), ← Category.assoc, ← G.map_comp, ← op_comp, h, op_id,
      G.map_id, Category.id_comp]

instance : (R C).EssSurj where
  mem_essImage F :=
    ⟨(ObjectProperty.ι _).op ⋙ yoneda.obj F, ⟨curriedYonedaLemma'.app F⟩⟩

end OMA.S_mo_148836

open OMA.S_mo_148836 in
theorem OMA.solution : type_of% @OMA.S_mo_148836.main := by
  intro C _
  have hR : (R C).IsEquivalence := {}
  exact ⟨(R C).asEquivalence⟩
