import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R1_H2_R1
import Mathlib

/-!
Reduction of `BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.berge.R1.H2.R1.H1`
(bridgeless non-`3`-edge-colorable cubic graphs) by proving unconditionally that `Even (Fintype.card V)`
(by handshaking) and `4 ≤ Fintype.card V` (an empty graph is `3`-edge-colorable, and any vertex in a
cubic simple graph has `3` distinct neighbors), then splitting `4 ≤ |V| ≤ 8` (`H1`) from `10 ≤ |V|`
(`H2`).
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R1_H2_R1_H1_R1

open SimpleGraph BergeFulkersonConjecture

private lemma even_and_four_le_of_cubic_uncolorable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : IsCubic G) (huncol : ¬ G.lineGraph.Colorable 3) :
    Even (Fintype.card V) ∧ 4 ≤ Fintype.card V := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    rw [Finset.sum_congr rfl (fun v _ => hcubic v), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have heven : Even (Fintype.card V) := by
    refine ⟨G.edgeFinset.card - Fintype.card V, ?_⟩
    omega
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    apply huncol
    refine ⟨⟨fun _ => 0, ?_⟩⟩
    intro e₁ _ _
    rcases e₁ with ⟨e, _⟩
    induction e using Sym2.ind with
    | _ a _ => exact isEmptyElim a
  obtain ⟨v⟩ := hne
  have h4 : 4 ≤ Fintype.card V := by
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ w⟩
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hcubic v] at hle
    have her : (Finset.univ.erase v).card + 1 = Fintype.card V := by
      simpa [Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ v)
    omega
  exact ⟨heven, h4⟩

/-- Small even orders `4 ≤ |V| ≤ 8` for bridgeless non-`3`-edge-colorable cubic graphs. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    4 ≤ Fintype.card V → Fintype.card V ≤ 8 → Even (Fintype.card V) →
    IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
    ∃ (M : Fin 4 → G.Subgraph) (F : G.Subgraph),
      (∀ i, (M i).IsPerfectMatching) ∧ F.IsMatching ∧
      (∀ e, e ∈ F.edgeSet ↔ e ∈ G.edgeSet ∧ ∀ i, e ∉ (M i).edgeSet) ∧
      ∀ u, ¬ (G.induce F.vertsᶜ).IsTutteViolator u

/-- Higher even orders `10 ≤ |V|` for bridgeless non-`3`-edge-colorable cubic graphs. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    10 ≤ Fintype.card V → Even (Fintype.card V) →
    IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
    ∃ (M : Fin 4 → G.Subgraph) (F : G.Subgraph),
      (∀ i, (M i).IsPerfectMatching) ∧ F.IsMatching ∧
      (∀ e, e ∈ F.edgeSet ↔ e ∈ G.edgeSet ∧ ∀ i, e ∉ (M i).edgeSet) ∧
      ∀ u, ¬ (G.induce F.vertsᶜ).IsTutteViolator u

theorem main : H1 → H2 →
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R1_H2_R1.H1 := by
  intro h1 h2 V _ _ G _ hcubic hbridge huncol
  obtain ⟨heven, h4⟩ := even_and_four_le_of_cubic_uncolorable G hcubic huncol
  by_cases hle8 : Fintype.card V ≤ 8
  · exact h1 G h4 hle8 heven hcubic hbridge huncol
  · have h10 : 10 ≤ Fintype.card V := by
      obtain ⟨k, hk⟩ := heven
      omega
    exact h2 G h10 heven hcubic hbridge huncol

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R1_H2_R1_H1_R1
