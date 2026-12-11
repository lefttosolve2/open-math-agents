import OMAStatements.S_opg_seymours_self_minor_conjecture

/-! # Reduction by infinite graph modules

A module is a vertex set on which each outside vertex has constant adjacency.
Either some infinite module contains no smaller infinite module, or every
infinite module can be refined further. A proper self-minor found inside a
module can be extended by singleton branches outside it.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R7

open OMA.S_opg_seymours_self_minor_conjecture

private def Uniform {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ w ∉ S, ∀ u ∈ S, ∀ v ∈ S, G.Adj w u → G.Adj w v

private def HasModel {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B

private theorem module_image {V : Type} {G : SimpleGraph V} {S : Set V}
    (hs : Uniform G S) {T : Set S} (ht : Uniform (G.induce S) T) :
    Uniform G (Subtype.val '' T) := by
  intro w hw u hu v hv hadj
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  by_cases h : w ∈ S
  · have hw' : (⟨w,h⟩ : S) ∉ T := fun hh => hw ⟨_,hh,rfl⟩
    exact ht ⟨w,h⟩ hw' a ha b hb hadj
  · exact hs w h a a.property b b.property hadj

/-- Proper models on modules lift to proper models of the ambient graph. -/
def H1 : Prop := ∀ (V : Type) (G : SimpleGraph V) (S : Set V),
  Uniform G S → HasModel (G.induce S) → HasModel G

/-- The case with no proper infinite module. -/
def H2 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
  (∀ S : Set V, S.Infinite → Uniform G S → S = Set.univ) → HasModel G

/-- The case where every infinite module strictly contains another infinite module. -/
def H3 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
  (∀ S : Set V, S.Infinite → Uniform G S →
    ∃ T : Set V, T ⊂ S ∧ T.Infinite ∧ Uniform G T) → HasModel G

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_seymours_self_minor_conjecture.main := by
  classical
  intro lift base descend V _ _ G
  by_cases h : ∀ S : Set V, S.Infinite → Uniform G S →
      ∃ T : Set V, T ⊂ S ∧ T.Infinite ∧ Uniform G T
  · exact descend V G h
  · push Not at h
    obtain ⟨S, hi, hs, minimal⟩ := h
    let : Infinite S := hi.to_subtype
    apply lift V G S hs
    apply base S (G.induce S)
    intro T hT hu
    by_contra hn
    have strict : Subtype.val '' T ⊂ S := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · rintro _ ⟨a,_,rfl⟩
        exact a.property
      · intro he
        apply hn
        apply Set.eq_univ_of_forall
        intro x
        have hx : x.val ∈ Subtype.val '' T := he.symm ▸ x.property
        obtain ⟨y, hy, hxy⟩ := hx
        exact (Subtype.ext hxy : y = x) ▸ hy
    exact minimal _ strict (hT.image Subtype.val_injective.injOn) (module_image hs hu)

end OMA.R_opg_seymours_self_minor_conjecture_R7
