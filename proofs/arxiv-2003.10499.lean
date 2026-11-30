import OMAStatements.S_arxiv_2003_10499
import Mathlib

open OMA.S_arxiv_2003_10499 CategoryTheory CategoryTheory.Limits

namespace OMA.P_arxiv_2003_10499

universe v u

/-- A split morphism is von Neumann regular: `f ≫ g ≫ f = f` for some `g`. -/
lemma regular_of_split {C : Type u} [Category.{v} C] {X Y : C} {f : X ⟶ Y}
    (h : IsSplitMor f) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  obtain ⟨Z, π, ι, hπ, hι, rfl⟩ := h
  refine ⟨retraction ι ≫ section_ π, ?_⟩
  simp

/-- In a Karoubian category, a regular morphism is split (split the idempotent `f ≫ g`). -/
lemma split_of_regular {C : Type u} [Category.{v} C] [IsIdempotentComplete C] {X Y : C}
    {f : X ⟶ Y} (g : Y ⟶ X) (h : f ≫ g ≫ f = f) : IsSplitMor f := by
  have he : (f ≫ g) ≫ (f ≫ g) = f ≫ g := by
    rw [Category.assoc, ← Category.assoc g, ← Category.assoc f, h]
  obtain ⟨Z, i, p, h1, h2⟩ := IsIdempotentComplete.idempotents_split X (f ≫ g) he
  refine ⟨Z, p, i ≫ f, IsSplitEpi.mk' ⟨i, h1⟩, IsSplitMono.mk' ⟨g ≫ p, ?_⟩, ?_⟩
  · calc (i ≫ f) ≫ g ≫ p = i ≫ (f ≫ g) ≫ p := by simp
      _ = (i ≫ p) ≫ (i ≫ p) := by rw [← h2]; simp
      _ = 𝟙 Z := by rw [h1, Category.id_comp]
  · calc f = (f ≫ g) ≫ f := by rw [Category.assoc, h]
      _ = p ≫ i ≫ f := by rw [← h2, Category.assoc]

end OMA.P_arxiv_2003_10499

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10499.main := by
  intro C _ _ _ _ X₁ X₂ Y₁ Y₂ f₁ f₂
  constructor
  · intro h
    obtain ⟨g, hg⟩ := OMA.P_arxiv_2003_10499.regular_of_split h
    refine ⟨OMA.P_arxiv_2003_10499.split_of_regular (biprod.inl ≫ g ≫ biprod.fst) ?_,
      OMA.P_arxiv_2003_10499.split_of_regular (biprod.inr ≫ g ≫ biprod.snd) ?_⟩
    · calc f₁ ≫ (biprod.inl ≫ g ≫ biprod.fst) ≫ f₁
          = biprod.inl ≫ (biprod.map f₁ f₂ ≫ g ≫ biprod.map f₁ f₂) ≫ biprod.fst := by
            simp only [Category.assoc, biprod.map_fst, biprod.inl_map_assoc]
        _ = f₁ := by rw [hg]; simp
    · calc f₂ ≫ (biprod.inr ≫ g ≫ biprod.snd) ≫ f₂
          = biprod.inr ≫ (biprod.map f₁ f₂ ≫ g ≫ biprod.map f₁ f₂) ≫ biprod.snd := by
            simp only [Category.assoc, biprod.map_snd, biprod.inr_map_assoc]
        _ = f₂ := by rw [hg]; simp
  · rintro ⟨h₁, h₂⟩
    obtain ⟨g₁, hg₁⟩ := OMA.P_arxiv_2003_10499.regular_of_split h₁
    obtain ⟨g₂, hg₂⟩ := OMA.P_arxiv_2003_10499.regular_of_split h₂
    refine OMA.P_arxiv_2003_10499.split_of_regular (biprod.map g₁ g₂) ?_
    ext <;> simp [hg₁, hg₂]
