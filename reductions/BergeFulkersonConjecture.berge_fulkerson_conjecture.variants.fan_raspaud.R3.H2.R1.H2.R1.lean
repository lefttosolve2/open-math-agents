import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1
import Mathlib

/-!
Reduction of `BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.fan_raspaud.R3.H2.R1.H2`
(triangle-free, bridgeless, non-`3`-edge-colorable cubic graphs) by proving unconditionally that
`Even (Fintype.card V)` (handshaking) and `6 ≤ Fintype.card V` (the neighborhoods of the endpoints
of any edge are disjoint sets of size `3`), then splitting `6 ≤ |V| ≤ 8` (`H1`) from `10 ≤ |V|`
(`H2`).
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1_H2_R1

open SimpleGraph BergeFulkersonConjecture

private lemma even_and_six_le_of_triangleFree_cubic {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : IsCubic G)
    (huncol : ¬ ∃ c : Sym2 V → Fin 3, ∀ v w z, G.Adj v w → G.Adj v z →
      c s(v, w) = c s(v, z) → w = z)
    (htf : ¬ ∃ a b d : V, G.Adj a b ∧ G.Adj b d ∧ G.Adj d a) :
    Even (Fintype.card V) ∧ 6 ≤ Fintype.card V := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    rw [Finset.sum_congr rfl (fun v _ => hcubic v), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have heven : Even (Fintype.card V) := by
    refine ⟨G.edgeFinset.card - Fintype.card V, ?_⟩
    omega
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact huncol ⟨fun _ => 0, fun v => isEmptyElim v⟩
  obtain ⟨v⟩ := hne
  have hpos : 0 < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree, hcubic v]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
  have hdisj : Disjoint (G.neighborFinset v) (G.neighborFinset w) := by
    rw [Finset.disjoint_left]
    intro x hxv hxw
    exact htf ⟨v, w, x, hvw, (G.mem_neighborFinset w x).mp hxw, ((G.mem_neighborFinset v x).mp hxv).symm⟩
  have h6 : 6 ≤ Fintype.card V := by
    have hunion : (G.neighborFinset v ∪ G.neighborFinset w).card = 6 := by
      rw [Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree,
        G.card_neighborFinset_eq_degree, hcubic v, hcubic w]
    have hle := Finset.card_le_univ (G.neighborFinset v ∪ G.neighborFinset w)
    omega
  exact ⟨heven, h6⟩

/-- Small even orders `6 ≤ |V| ≤ 8` for triangle-free, bridgeless, non-`3`-edge-colorable cubic graphs. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ Fintype.card V → Fintype.card V ≤ 8 → Even (Fintype.card V) →
    IsCubic G → G.IsBridgeless →
    (¬ ∃ c : Sym2 V → Fin 3, ∀ v w z, G.Adj v w → G.Adj v z →
      c s(v, w) = c s(v, z) → w = z) →
    (¬ ∃ a b d : V, G.Adj a b ∧ G.Adj b d ∧ G.Adj d a) →
    ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)

/-- Higher even orders `10 ≤ |V|` for triangle-free, bridgeless, non-`3`-edge-colorable cubic graphs. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    10 ≤ Fintype.card V → Even (Fintype.card V) →
    IsCubic G → G.IsBridgeless →
    (¬ ∃ c : Sym2 V → Fin 3, ∀ v w z, G.Adj v w → G.Adj v z →
      c s(v, w) = c s(v, z) → w = z) →
    (¬ ∃ a b d : V, G.Adj a b ∧ G.Adj b d ∧ G.Adj d a) →
    ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)

theorem main : H1 → H2 →
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ hcubic hbridge huncol htf
  obtain ⟨heven, h6⟩ := even_and_six_le_of_triangleFree_cubic G hcubic huncol htf
  by_cases hle8 : Fintype.card V ≤ 8
  · exact h1 G h6 hle8 heven hcubic hbridge huncol htf
  · have h10 : 10 ≤ Fintype.card V := by
      obtain ⟨k, hk⟩ := heven
      omega
    exact h2 G h10 heven hcubic hbridge huncol htf

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1_H2_R1
