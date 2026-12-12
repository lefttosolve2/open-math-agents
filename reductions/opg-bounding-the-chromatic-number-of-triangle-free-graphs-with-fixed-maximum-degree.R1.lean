import OMAStatements.S_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree

/-!
# Degree-Regime Reduction for the Vizing–Kostochka–Reed Triangle-Free Coloring Conjecture

Splits the Vizing–Kostochka–Reed conjecture
`χ(G) ≤ ⌈Δ(G) / 2⌉ + 2` for finite triangle-free graphs `G` into:
1. Base cases `Δ(G) ≤ 2`, discharged directly here via greedy coloring
   `χ(G) ≤ Δ(G) + 1 ≤ ⌈Δ(G) / 2⌉ + 2`.
2. `H1`: The infinite high-degree regime `Δ(G) ≥ 519` (settled via the Kang–Rosenfeld 2025 /
   Hurley–Pirot–Rosenfeld counting method, `arXiv:2309.10876v4`).
3. `H2`: The finite residual low-degree regime `3 ≤ Δ(G) ≤ 518`.
-/

namespace OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1

/-- High-degree regime `Δ(G) ≥ 519` of the Vizing–Kostochka–Reed conjecture. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree 3 → 519 ≤ G.maxDegree →
    G.chromaticNumber ≤ (((G.maxDegree + 1) / 2 + 2 : ℕ) : ℕ∞)

/-- Residual finite-degree regime `3 ≤ Δ(G) ≤ 518`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree 3 → 3 ≤ G.maxDegree → G.maxDegree ≤ 518 →
    G.chromaticNumber ≤ (((G.maxDegree + 1) / 2 + 2 : ℕ) : ℕ∞)

/-- Greedy coloring on a finite vertex subset `S`: if every vertex in `S` has degree at most `d`,
then `G` restricted to `S` admits a proper `(d + 1)`-coloring. -/
lemma exists_partial_coloring {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hd : ∀ v : V, G.degree v ≤ d) :
    ∀ S : Finset V, ∃ c : V → Fin (d + 1), ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ⟨0, Nat.succ_pos d⟩, fun _ hu => (Finset.notMem_empty _ hu).elim⟩
  | @insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    let used : Finset (Fin (d + 1)) := (s.filter (G.Adj a)).image c
    have hcard : used.card < Fintype.card (Fin (d + 1)) := by
      have h1 : used.card ≤ (s.filter (G.Adj a)).card := Finset.card_image_le
      have h2 : (s.filter (G.Adj a)).card ≤ (G.neighborFinset a).card := by
        apply Finset.card_le_card
        intro x hx
        rw [SimpleGraph.mem_neighborFinset]
        exact (Finset.mem_filter.mp hx).2
      have h3 : (G.neighborFinset a).card = G.degree a := rfl
      have h4 : G.degree a ≤ d := hd a
      rw [Fintype.card_fin]
      omega
    have hne : (Finset.univ \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : Finset.univ ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this
      omega
    obtain ⟨col, hcol⟩ := hne
    have hcol_not : col ∉ used := (Finset.mem_sdiff.mp hcol).2
    refine ⟨Function.update c a col, ?_⟩
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl | hus <;>
    rcases Finset.mem_insert.mp hv with rfl | hvs
    · exact (G.loopless.irrefl _ huv).elim
    · have hvne : v ≠ u := fun h => ha (h ▸ hvs)
      rw [Function.update_self, Function.update_of_ne hvne]
      intro heq
      apply hcol_not
      rw [Finset.mem_image]
      exact ⟨v, Finset.mem_filter.mpr ⟨hvs, huv⟩, heq.symm⟩
    · have hune : u ≠ v := fun h => ha (h ▸ hus)
      rw [Function.update_self, Function.update_of_ne hune]
      intro heq
      apply hcol_not
      rw [Finset.mem_image]
      exact ⟨u, Finset.mem_filter.mpr ⟨hus, G.symm.symm _ _ huv⟩, heq⟩
    · have hune : u ≠ a := fun h => ha (h ▸ hus)
      have hvne : v ≠ a := fun h => ha (h ▸ hvs)
      rw [Function.update_of_ne hune, Function.update_of_ne hvne]
      exact hc u hus v hvs huv

lemma chromaticNumber_le_maxDegree_add_one {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.chromaticNumber ≤ ((G.maxDegree + 1 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨c, hc⟩ := exists_partial_coloring G G.maxDegree (fun v => G.degree_le_maxDegree v) Finset.univ
  have hcol : G.Colorable (G.maxDegree + 1) :=
    ⟨SimpleGraph.Coloring.mk c (fun {u v} huv => hc u (Finset.mem_univ u) v (Finset.mem_univ v) huv)⟩
  exact hcol.chromaticNumber_le

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree.main := by
  intro h1 h2 V _ G _ htf
  by_cases h519 : 519 ≤ G.maxDegree
  · exact h1 V G htf h519
  · by_cases h3 : 3 ≤ G.maxDegree
    · exact h2 V G htf h3 (by omega)
    · calc
        G.chromaticNumber ≤ ((G.maxDegree + 1 : ℕ) : ℕ∞) :=
          chromaticNumber_le_maxDegree_add_one G
        _ ≤ (((G.maxDegree + 1) / 2 + 2 : ℕ) : ℕ∞) := by
          exact_mod_cast (by omega : G.maxDegree + 1 ≤ (G.maxDegree + 1) / 2 + 2)

end OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R1
