import OMAReductions.R_Erdos74_erdos_74_variants_sqrt_R3

-- Proof of Erdos74.erdos_74.variants.sqrt.R3.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos74.erdos_74.variants.sqrt.R3.H1`

Proves for any `G : SimpleGraph ℕ`:
1. `(∀ k : ℕ, ¬ G.Colorable k) → G.chromaticNumber = ⊤`.
2. If every finite `S : Finset ℕ` admits a 2-coloring `c : ℕ → Bool` with at most `Nat.sqrt S.card`
   monochromatic edges inside `S`, then deleting those monochromatic edges from any `n`-vertex
   subgraph `A` of `G` produces a bipartite subgraph, yielding
   `Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ Nat.sqrt n`.
-/

namespace OMA.P_Erdos74_erdos_74_variants_sqrt_R3_H1

open SimpleGraph Finset
open scoped Classical

lemma chromaticNumber_eq_top_of_not_colorable {G : SimpleGraph ℕ}
    (hcol : ∀ k : ℕ, ¬ G.Colorable k) : G.chromaticNumber = ⊤ := by
  by_contra hne
  obtain ⟨k, hk⟩ := SimpleGraph.chromaticNumber_ne_top_iff_exists.mp hne
  exact hcol k hk

lemma maxSubgraphEdgeDist_le_sqrt {G : SimpleGraph ℕ}
    (hcut : ∀ S : Finset ℕ, ∃ c : ℕ → Bool,
      ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ c p.1 = c p.2)).card ≤
        Nat.sqrt S.card) (n : ℕ) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ Nat.sqrt n := by
  unfold Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
  by_cases hne : (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n).Nonempty
  · refine csSup_le hne ?_
    rintro m ⟨A, hAcard, hAfin, rfl⟩
    let S : Finset ℕ := hAfin.toFinset
    have hScard : S.card = n :=
      (Set.ncard_eq_toFinset_card A.verts hAfin).symm.trans hAcard
    obtain ⟨c, hc⟩ := hcut S
    let P : Finset (ℕ × ℕ) := (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ c p.1 = c p.2)
    let Efin : Finset (Sym2 ℕ) := (P.image (fun p => s(p.1, p.2))).filter (fun e => e ∈ A.edgeSet)
    let E : Set (Sym2 ℕ) := (Efin : Set (Sym2 ℕ))
    have hEsub : E ⊆ A.edgeSet := fun e he => (Finset.mem_filter.mp he).2
    have hEcard : E.ncard ≤ Nat.sqrt n := by
      rw [Set.ncard_coe_finset, ← hScard]
      calc Efin.card
          ≤ (P.image (fun p => s(p.1, p.2))).card := Finset.card_filter_le _ _
        _ ≤ P.card := Finset.card_image_le
        _ ≤ Nat.sqrt S.card := hc
    have hEbip : (A.deleteEdges E).coe.IsBipartite := by
      refine ⟨SimpleGraph.Coloring.mk (fun v => if c v.1 then (0 : Fin 2) else (1 : Fin 2)) ?_⟩
      intro u v hadj hceq
      have hcuv : c u.1 = c v.1 := by
        cases hcu : c u.1 <;> cases hcv : c v.1 <;> simp_all
      have huS : u.1 ∈ S := hAfin.mem_toFinset.mpr u.2
      have hvS : v.1 ∈ S := hAfin.mem_toFinset.mpr v.2
      have hGadj : G.Adj u.1 v.1 := A.adj_sub hadj.1
      have hne_uv : u.1 ≠ v.1 := G.ne_of_adj hGadj
      apply hadj.2
      show s(u.1, v.1) ∈ Efin
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, hadj.1⟩
      rcases lt_or_gt_of_ne hne_uv with hlt | hgt
      · exact ⟨(u.1, v.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huS, hvS⟩, hlt, hGadj, hcuv⟩, rfl⟩
      · exact ⟨(v.1, u.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvS, huS⟩, hgt, hGadj.symm, hcuv.symm⟩,
          Sym2.eq_swap⟩
    have hmem : E.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A :=
      ⟨E, hEsub, hEbip, rfl⟩
    exact (Nat.sInf_le hmem).trans hEcard
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

end OMA.P_Erdos74_erdos_74_variants_sqrt_R3_H1

theorem OMA.solution : OMA.R_Erdos74_erdos_74_variants_sqrt_R3.H1 :=
  fun _ hcol hcut =>
    ⟨OMA.P_Erdos74_erdos_74_variants_sqrt_R3_H1.chromaticNumber_eq_top_of_not_colorable hcol,
     OMA.P_Erdos74_erdos_74_variants_sqrt_R3_H1.maxSubgraphEdgeDist_le_sqrt hcut⟩
