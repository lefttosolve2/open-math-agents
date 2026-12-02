import OMAStatements.S_arxiv_2003_10499
import Mathlib

/-!
Proof of arxiv-2003.10499. In an idempotent complete category a morphism is split iff it is
von Neumann regular (`f ≫ g ≫ f = f` for some `g`): a split `π ≫ ι` has `g = r ≫ s` from a
retraction `r` of `ι` and a section `s` of `π`; conversely the idempotent `f ≫ g` splits as
`π ≫ i` with `i ≫ π = 𝟙`, and `f = π ≫ (i ≫ f)` where `g ≫ π` retracts `i ≫ f`. Regularity
of `biprod.map f₁ f₂` follows from that of `f₁, f₂` with `biprod.map g₁ g₂`, and conversely
`biprod.inl ≫ g ≫ biprod.fst` works for `f₁` because `biprod.map` commutes with `inl`/`fst`.
-/

open CategoryTheory CategoryTheory.Limits OMA.S_arxiv_2003_10499

namespace OMA.P_arxiv_2003_10499

universe v u

theorem split_iff {C : Type u} [Category.{v} C] [IsIdempotentComplete C] {X Y : C}
    (f : X ⟶ Y) : IsSplitMor f ↔ ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  constructor
  · rintro ⟨Z, π, ι, hπ, hι, rfl⟩
    refine ⟨retraction ι ≫ section_ π, ?_⟩
    simp only [Category.assoc, IsSplitMono.id_assoc, IsSplitEpi.id_assoc]
  · rintro ⟨g, hg⟩
    have hp : (f ≫ g) ≫ (f ≫ g) = f ≫ g := by
      simp only [Category.assoc]; rw [reassoc_of% hg]
    obtain ⟨Z, i, e, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split X (f ≫ g) hp
    refine ⟨Z, e, i ≫ f, IsSplitEpi.mk' ⟨i, h₁⟩, IsSplitMono.mk' ⟨g ≫ e, ?_⟩, ?_⟩
    · calc (i ≫ f) ≫ g ≫ e = i ≫ (f ≫ g) ≫ e := by simp only [Category.assoc]
        _ = i ≫ (e ≫ i) ≫ e := by rw [h₂]
        _ = (i ≫ e) ≫ (i ≫ e) := by simp only [Category.assoc]
        _ = 𝟙 Z := by rw [h₁, Category.id_comp]
    · calc f = (f ≫ g) ≫ f := by rw [Category.assoc, hg]
        _ = (e ≫ i) ≫ f := by rw [h₂]
        _ = e ≫ i ≫ f := Category.assoc _ _ _

end OMA.P_arxiv_2003_10499

open OMA.P_arxiv_2003_10499 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10499.main := by
  intro C _ _ _ _ X₁ X₂ Y₁ Y₂ f₁ f₂
  rw [split_iff, split_iff, split_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨⟨biprod.inl ≫ g ≫ biprod.fst, ?_⟩, ⟨biprod.inr ≫ g ≫ biprod.snd, ?_⟩⟩
    · have := congrArg (fun h => biprod.inl ≫ h ≫ biprod.fst) hg
      simpa only [Category.assoc, biprod.map_fst, biprod.inl_map_assoc, biprod.inl_fst_assoc,
        biprod.inl_fst, Category.comp_id] using this
    · have := congrArg (fun h => biprod.inr ≫ h ≫ biprod.snd) hg
      simpa only [Category.assoc, biprod.map_snd, biprod.inr_map_assoc, biprod.inr_snd_assoc,
        biprod.inr_snd, Category.comp_id] using this
  · rintro ⟨⟨g₁, h₁⟩, ⟨g₂, h₂⟩⟩
    refine ⟨biprod.map g₁ g₂, ?_⟩
    ext <;> simp [reassoc_of% h₁, reassoc_of% h₂]
