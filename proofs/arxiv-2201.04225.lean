import OMAStatements.S_arxiv_2201_04225
import Mathlib

namespace OMA.Proof_arxiv_2201_04225

open OMA.S_arxiv_2201_04225

private lemma edist_le_one_of_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : G.edist u v ≤ 1 := by
  simpa using G.edist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)

private lemma edist_le_two_of_adj {V : Type*} {G : SimpleGraph V} {u w v : V}
    (h1 : G.Adj u w) (h2 : G.Adj w v) : G.edist u v ≤ 2 := by
  simpa using G.edist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil))

private lemma disjoint_farSet_compl {V : Type*} (G : SimpleGraph V) :
    Disjoint (farSet G) (farSet Gᶜ) := by
  rw [Set.disjoint_left]
  rintro v ⟨x, hx⟩ ⟨y, hy⟩
  have hxv_ne : x ≠ v := by
    rintro rfl
    rw [SimpleGraph.edist_self] at hx
    exact absurd hx (by decide)
  have hxv_not : ¬ G.Adj x v := by
    intro hadj
    have hle : G.edist x v ≤ 1 := edist_le_one_of_adj hadj
    have : (3 : ENat) ≤ 1 := hx.trans hle
    exact absurd this (by decide)
  have hxv_c : Gᶜ.Adj x v := ⟨hxv_ne, hxv_not⟩
  have hyv_ne : y ≠ v := by
    rintro rfl
    rw [SimpleGraph.edist_self] at hy
    exact absurd hy (by decide)
  by_cases hyv : G.Adj y v
  · have hyx_ne : y ≠ x := by
      rintro rfl
      exact hxv_not hyv
    have hyx_not : ¬ G.Adj y x := by
      intro hyx
      have hle : G.edist x v ≤ 2 := edist_le_two_of_adj hyx.symm hyv
      have : (3 : ENat) ≤ 2 := hx.trans hle
      exact absurd this (by decide)
    have hyx_c : Gᶜ.Adj y x := ⟨hyx_ne, hyx_not⟩
    have hle : Gᶜ.edist y v ≤ 2 := edist_le_two_of_adj hyx_c hxv_c
    have : (3 : ENat) ≤ 2 := hy.trans hle
    exact absurd this (by decide)
  · have hyv_c : Gᶜ.Adj y v := ⟨hyv_ne, hyv⟩
    have hle : Gᶜ.edist y v ≤ 1 := edist_le_one_of_adj hyv_c
    have : (3 : ENat) ≤ 1 := hy.trans hle
    exact absurd this (by decide)

private theorem main_proof : type_of% @OMA.S_arxiv_2201_04225.main := by
  intro n G
  have hdisj : Disjoint (farSet G) (farSet Gᶜ) := disjoint_farSet_compl G
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  calc
    (farSet G ∪ farSet Gᶜ).ncard ≤ (Set.univ : Set (Fin n)).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = n := by rw [Set.ncard_univ, Nat.card_fin]

end OMA.Proof_arxiv_2201_04225

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_04225.main :=
  OMA.Proof_arxiv_2201_04225.main_proof
