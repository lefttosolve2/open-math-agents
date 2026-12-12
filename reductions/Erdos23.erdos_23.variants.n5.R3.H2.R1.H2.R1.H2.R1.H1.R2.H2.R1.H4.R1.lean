import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-!
At 107 edges only two vertices have degree eight. Failure of the switching
test forces every degree-nine vertex into a twin class of size at least
three. The two exceptional vertices then leave eight vertices partitioned
into classes of size three. H1 rules this out without homomorphism tests.

H2 isolates maximal triangle-free 8-regular graphs. H3 has exactly 2k
degree-nine vertices, with 1 ≤ k ≤ 10, and retains the failed cut tests.
Credit: @Tina-Sprant. The weighted cut target is due to @Heavenyygq.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H4_R1

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)),
  (G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G) →
  (∀ v, 8 ≤ G.degree v) → (∀ v, G.degree v ≤ 9) →
  (∀ v, 3 ≤ ((G.neighborFinset v).image (fun u => G.neighborFinset u)).card) →
  G.edgeFinset.card ≤ 107 →
  (∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
    (∑ u ∈ I, G.degree u) + 22 ≤ G.edgeFinset.card) →
  (
  ∀ ⦃a b : Fin 24⦄, G.Adj a b → ∀ F : Finset (Fin 24),
  (∀ u ∈ F, ∀ v ∈ F, ¬ G.Adj u v) →
  Disjoint F (G.neighborFinset a) → Disjoint F (G.neighborFinset b) →
  (∑ u ∈ G.neighborFinset a, G.degree u) + (∑ v ∈ F, G.degree v) + 22 ≤
    G.edgeFinset.card + 2 * (∑ v ∈ F, (G.neighborFinset v ∩ G.neighborFinset a).card)) →
  G.edgeFinset.card ≤ 106

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)),
  (G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G) →
  (∀ v, G.degree v = 8) →
  ∃ (a b : Fin 24), G.Adj a b ∧ ∃ r : Fin 24 → Bool,
    let W := G.neighborFinset a ∪ G.neighborFinset b
    2*(∑ u, ∑ v, if u ∉ W ∧ v ∈ W ∧ G.Adj u v ∧ r u = decide (v ∈ G.neighborFinset a) then 1 else (0 : ℕ)) +
      (∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v ∧ r u = r v then 1 else (0 : ℕ)) ≤ 42

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)),
  (G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G) →
  (∀ v, 8 ≤ G.degree v) → (∀ v, G.degree v ≤ 9) →
  (∃ c : Fin 5 → Fin 24, ∀ i, G.Adj (c i) (c (i+1))) →
  (∀ y, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → G.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  (¬ ∃ f : Fin 24 → Fin 8, ∀ u v, G.Adj u v → (f v = f u+3 ∨ f v = f u+4 ∨ f v = f u+5)) →
  (¬ ∃ f : Fin 24 → Fin 11, ∀ u v, G.Adj u v →
    (f v = f u+4 ∨ f v = f u+5 ∨ f v = f u+6 ∨ f v = f u+7)) →
  (∀ v, 3 ≤ ((G.neighborFinset v).image (fun u => G.neighborFinset u)).card) →
  ∀ k : ℕ, 1 ≤ k → k ≤ 10 →
  (univ.filter fun v => G.degree v = 9).card = 2*k →
  G.edgeFinset.card = 96+k →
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

theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1.H4 := by
  intro cap regular mixed G hm lo _ hi cycle no5 no8 no11 classes left right vol cover greedy flip
  have upper := cap G hm lo hi classes right vol flip
  let S := univ.filter fun v => G.degree v = 9
  have count : 192 + S.card = 2 * G.edgeFinset.card := by
    have row (v : Fin 24) : 8 + (if G.degree v = 9 then 1 else 0) = G.degree v := by
      have := lo v
      have := hi v
      split <;> omega
    have h := sum_congr (s₁ := univ) rfl fun v _ => row v
    rw [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul, card_univ,
      Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at h
    exact h
  by_cases zero : S.card = 0
  · apply regular G hm
    intro v
    have notNine : G.degree v ≠ 9 := by
      intro hv
      have : 0 < S.card := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
      omega
    have := lo v
    have := hi v
    omega
  exact mixed G hm lo hi cycle no5 no8 no11 classes (G.edgeFinset.card - 96)
    (by omega) (by omega) (by change S.card = _; omega) (by omega) vol cover greedy flip

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H4_R1
