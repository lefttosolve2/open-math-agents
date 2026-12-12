import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2

/-!
A maximum-degree-ten vertex has an independent neighborhood of volume 80.
Coloring this neighborhood against its complement leaves m - 80 uncut edges.
Switching an independent set F outside both neighborhoods of an anchor edge
saves the sum over F of the degree minus twice the overlap with the first
neighborhood. H2 proves this test for all anchors and independent sets.

H1 bounds the dense end by counting incidences in the three degree classes.
H3 is the remaining local search at degree ten, with 102 to 105 edges.
Only switches of at most three vertices are requested. H4 treats maximum
degree at most nine after all independent switches have failed.

Credit: @Tina-Sprant. The weighted cut target is due to @Heavenyygq.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)),
  (G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G) →
  (∀ v, 8 ≤ G.degree v) → (∀ v, G.degree v ≤ 10) →
  (∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 18) →
  (∃ v, G.degree v = 10) →
  G.edgeFinset.card ≤ 105

def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 24), G.CliqueFree 3 →
  ¬ (
  ∃ (a b : Fin 24), G.Adj a b ∧ ∃ r : Fin 24 → Bool,
    let W := G.neighborFinset a ∪ G.neighborFinset b
    2*(∑ u, ∑ v, if u ∉ W ∧ v ∈ W ∧ G.Adj u v ∧ r u = decide (v ∈ G.neighborFinset a) then 1 else (0 : ℕ)) +
      (∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v ∧ r u = r v then 1 else (0 : ℕ)) ≤ 42) →
  ∀ ⦃a b : Fin 24⦄, G.Adj a b → ∀ F : Finset (Fin 24),
  (∀ u ∈ F, ∀ v ∈ F, ¬ G.Adj u v) →
  Disjoint F (G.neighborFinset a) → Disjoint F (G.neighborFinset b) →
  (∑ u ∈ G.neighborFinset a, G.degree u) + (∑ v ∈ F, G.degree v) + 22 ≤
    G.edgeFinset.card + 2 * (∑ v ∈ F, (G.neighborFinset v ∩ G.neighborFinset a).card)

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)),
  (G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G) →
  (∀ v, 8 ≤ G.degree v) → (∀ v, G.degree v ≤ 10) →
  (∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 18) →
  (∃ v, G.degree v = 10) →
  102 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 105 →
  ∃ a b : Fin 24, G.degree a = 10 ∧ G.Adj a b ∧ ∃ F : Finset (Fin 24),
    F.card ≤ 3 ∧ (∀ u ∈ F, ∀ v ∈ F, ¬ G.Adj u v) ∧
    Disjoint F (G.neighborFinset a) ∧ Disjoint F (G.neighborFinset b) ∧
    G.edgeFinset.card + 2 * (∑ v ∈ F, (G.neighborFinset v ∩ G.neighborFinset a).card) <
      102 + (∑ v ∈ F, G.degree v)

def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)),
  (G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G) →
  (∀ v, 8 ≤ G.degree v) → (∃ v, G.degree v = 8) → (∀ v, G.degree v ≤ 9) →
  (∃ c : Fin 5 → Fin 24, ∀ i, G.Adj (c i) (c (i+1))) →
  (∀ y, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → G.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  (¬ ∃ f : Fin 24 → Fin 8, ∀ u v, G.Adj u v → (f v = f u+3 ∨ f v = f u+4 ∨ f v = f u+5)) →
  (¬ ∃ f : Fin 24 → Fin 11, ∀ u v, G.Adj u v →
    (f v = f u+4 ∨ f v = f u+5 ∨ f v = f u+6 ∨ f v = f u+7)) →
  (∀ v, 3 ≤ ((G.neighborFinset v).image (fun u => G.neighborFinset u)).card) →
  96 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 107 →
  (∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
    (∑ u ∈ I, G.degree u) + 22 ≤ G.edgeFinset.card) →
  (∀ u v, G.Adj u v → (G.edgeFinset.filter (fun e =>
    ∀ z ∈ e, z ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 44 ≤ G.edgeFinset.card) →
  (∀ a b, let W := G.neighborFinset a ∪ G.neighborFinset b
    let k (u : Fin 24) (t : Bool) := ∑ v,
      if v ∈ W ∧ G.Adj u v ∧ t = decide (v ∈ G.neighborFinset a) then 1 else (0 : ℕ)
    42 < 2*(∑ u, if u ∈ W then 0 else min (k u false) (k u true)) +
      ∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v then 1 else (0 : ℕ)) →
  (
  ∀ ⦃a b : Fin 24⦄, G.Adj a b → ∀ F : Finset (Fin 24),
  (∀ u ∈ F, ∀ v ∈ F, ¬ G.Adj u v) →
  Disjoint F (G.neighborFinset a) → Disjoint F (G.neighborFinset b) →
  (∑ u ∈ G.neighborFinset a, G.degree u) + (∑ v ∈ F, G.degree v) + 22 ≤
    G.edgeFinset.card + 2 * (∑ v ∈ F, (G.neighborFinset v ∩ G.neighborFinset a).card)) →
  ∃ (a b : Fin 24), G.Adj a b ∧ ∃ r : Fin 24 → Bool,
    let W := G.neighborFinset a ∪ G.neighborFinset b
    2*(∑ u, ∑ v, if u ∉ W ∧ v ∈ W ∧ G.Adj u v ∧ r u = decide (v ∈ G.neighborFinset a) then 1 else (0 : ℕ)) +
      (∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v ∧ r u = r v then 1 else (0 : ℕ)) ≤ 42

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2.H2 := by
  intro cap flip localSwitch small G maximal lo exactD hi cycle no5 no8 no11 classes edgeLo
    _ independent cover greedy edge
  by_contra bad
  have failure := flip G maximal.1 bad
  have volume (a : Fin 24) (ha : G.degree a = 10) :
      (∑ u ∈ G.neighborFinset a, G.degree u) = 80 := by
    calc
      _ = ∑ _u ∈ G.neighborFinset a, (8 : ℕ) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have := edge a u (G.mem_neighborFinset _ _ |>.mp hu)
        have := lo u
        omega
      _ = 80 := by simp [G.card_neighborFinset_eq_degree, ha]
  by_cases ten : ∃ v, G.degree v = 10
  · have bound := cap G maximal lo hi edge ten
    have atLeast : 102 ≤ G.edgeFinset.card := by
      obtain ⟨a,ha⟩ := ten
      obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset a).card by
        rw [G.card_neighborFinset_eq_degree, ha]; decide)
      have h := failure (G.mem_neighborFinset _ _ |>.mp hb) ∅ (by simp) (by simp) (by simp)
      simpa [volume a ha] using h
    obtain ⟨a,b,ha,hab,F,_,ind,fa,fb,profit⟩ :=
      localSwitch G maximal lo hi edge ten atLeast bound
    have h := failure hab F ind fa fb
    rw [volume a ha] at h
    omega
  · have nine (v : Fin 24) : G.degree v ≤ 9 := by
      have ne : G.degree v ≠ 10 := fun hv => ten ⟨v,hv⟩
      have := hi v
      omega
    have size : G.edgeFinset.card ≤ 107 := by
      obtain ⟨a,ha⟩ := exactD
      have total : ∑ v, G.degree v < ∑ _v : Fin 24, (9 : ℕ) :=
        Finset.sum_lt_sum (fun v _ => nine v) ⟨a,mem_univ _,by omega⟩
      rw [G.sum_degrees_eq_twice_card_edges] at total
      simp only [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at total
      omega
    exact bad (small G maximal lo exactD nine cycle no5 no8 no11 classes edgeLo size
      independent cover greedy failure)

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1
