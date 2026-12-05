import FormalConjectures.ErdosProblems.«74»

-- Reduction Erdos74.erdos_74.variants.sqrt.R3 of Erdős Problem 74 (√n variant)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Countable-`ℕ` 2-Coloring Cut & `ULift` Reduction of Erdős Problem 74 (`√n` Variant)

Eliminates universe polymorphism (`Type u`), `SimpleGraph.Subgraph`, `sSup`, `sInf`,
`maxSubgraphEdgeDistToBipartite`, `chromaticNumber`, and `Real.sqrt` from
`Erdos74.erdos_74.variants.sqrt`:

1. `H1`: **Countable `ℕ` Chromatic & `maxSubgraphEdgeDistToBipartite ≤ Nat.sqrt n` Bridge** —
   for any `G : SimpleGraph ℕ`, if `∀ k, ¬ G.Colorable k` and every finite vertex set `S : Finset ℕ`
   admits a 2-coloring `c : ℕ → Bool` with at most `Nat.sqrt S.card` monochromatic edges inside `S`,
   then `G.chromaticNumber = ⊤` and `∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ Nat.sqrt n`.
2. `H2`: **Pure-`ℕ` Infinite-Chromatic `√n`-Bipartization Core** — existence of `G : SimpleGraph ℕ`
   with `∀ k, ¬ G.Colorable k` and the finite 2-coloring monochromatic-edge bound `≤ Nat.sqrt S.card`.

`main` lifts `G : SimpleGraph ℕ` across `ULift.{u} ℕ` (`G.comap ULift.down`), proving invariance
of `chromaticNumber` and `maxSubgraphEdgeDistToBipartite` under `ULift`, and applies `Nat.sqrt n ≤ √n`.
-/

namespace OMA.R_Erdos74_erdos_74_variants_sqrt_R3

open SimpleGraph Finset
open scoped Classical

/-- Countable `ℕ` bridge: non-`k`-colorability and `≤ Nat.sqrt S.card` monochromatic-edge
2-colorings on finite sets imply `G.chromaticNumber = ⊤` and
`maxSubgraphEdgeDistToBipartite G n ≤ Nat.sqrt n`. -/
def H1 : Prop :=
  ∀ G : SimpleGraph ℕ,
    (∀ k : ℕ, ¬ G.Colorable k) →
    (∀ S : Finset ℕ, ∃ c : ℕ → Bool,
      ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ c p.1 = c p.2)).card ≤
        Nat.sqrt S.card) →
    G.chromaticNumber = ⊤ ∧
      ∀ n : ℕ, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ Nat.sqrt n

/-- Pure-`ℕ` infinite-chromatic `√n`-bipartization core on vertex set `ℕ`. -/
def H2 : Prop :=
  ∃ G : SimpleGraph ℕ,
    (∀ k : ℕ, ¬ G.Colorable k) ∧
    (∀ S : Finset ℕ, ∃ c : ℕ → Bool,
      ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ c p.1 = c p.2)).card ≤
        Nat.sqrt S.card)

theorem main : H1 → H2 → type_of% @Erdos74.erdos_74.variants.sqrt := by
  rintro h1 ⟨G, hcol, hcut⟩
  obtain ⟨hchr, hmax⟩ := h1 G hcol hcut
  let V := ULift.{_} ℕ
  let G' : SimpleGraph V := G.comap ULift.down
  let iso : G' ≃g G := SimpleGraph.Iso.comap Equiv.ulift G
  refine ⟨V, G', ?_, ?_⟩
  · by_contra hne
    obtain ⟨k, ⟨col⟩⟩ := SimpleGraph.chromaticNumber_ne_top_iff_exists.mp hne
    exact hcol k ⟨col.comp iso.symm.toHom⟩
  · intro n
    have hnat : Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G' n ≤
        Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n := by
      unfold Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
      by_cases hne : (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G' n).Nonempty
      · refine csSup_le hne ?_
        rintro m ⟨A, hAcard, hAfin, rfl⟩
        let A' : G.Subgraph :=
          { verts := ULift.down '' A.verts
            Adj := fun x y => A.Adj (ULift.up x) (ULift.up y)
            adj_sub := fun h => A.adj_sub h
            edge_vert := fun h => ⟨ULift.up _, A.edge_vert h, rfl⟩
            symm := ⟨fun _ _ h => A.symm.symm _ _ h⟩ }
        have hA'fin : A'.verts.Finite := hAfin.image ULift.down
        have hA'card : A'.verts.ncard = n := by
          rw [Set.ncard_image_of_injective _ ULift.down_injective, hAcard]
        have hmin_le : Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤
            Erdos74.SimpleGraph.minEdgeDistToBipartite A' := by
          unfold Erdos74.SimpleGraph.minEdgeDistToBipartite
          refine le_csInf (Erdos74.SimpleGraph.edgeDistancesToBipartite_nonempty A') ?_
          rintro k ⟨E', hE'sub, hE'bip, rfl⟩
          let E : Set (Sym2 V) := Sym2.map ULift.up '' E'
          have hEsub : E ⊆ A.edgeSet := by
            rintro _ ⟨e, he, rfl⟩
            induction e using Sym2.ind with
            | _ x y => exact hE'sub he
          have hEcard : E.ncard = E'.ncard :=
            Set.ncard_image_of_injective E' (Sym2.map.injective ULift.up_injective)
          have hEbip : (A.deleteEdges E).coe.IsBipartite := by
            obtain ⟨col⟩ := hE'bip
            refine ⟨SimpleGraph.Coloring.mk
              (fun v => col ⟨ULift.down v.1, ⟨v.1, v.2, rfl⟩⟩) ?_⟩
            intro u v hadj
            apply col.valid
            change A'.Adj (ULift.down u.1) (ULift.down v.1) ∧
              s(ULift.down u.1, ULift.down v.1) ∉ E'
            refine ⟨hadj.1, fun hmem => hadj.2 ?_⟩
            refine ⟨s(ULift.down u.1, ULift.down v.1), hmem, ?_⟩
            rw [Sym2.map_mk]
          exact hEcard ▸ Nat.sInf_le ⟨E, hEsub, hEbip, rfl⟩
        exact hmin_le.trans (le_csSup
          (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite_bddAbove G n)
          ⟨A', hA'card, hA'fin, rfl⟩)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
        exact Nat.zero_le _
    have hle_sqrt_nat : Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G' n ≤ Nat.sqrt n :=
      hnat.trans (hmax n)
    calc (Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G' n : ℝ)
        ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hle_sqrt_nat
      _ = Real.sqrt ((Nat.sqrt n : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by
          have : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
          rw [sq]; exact_mod_cast this)

end OMA.R_Erdos74_erdos_74_variants_sqrt_R3
