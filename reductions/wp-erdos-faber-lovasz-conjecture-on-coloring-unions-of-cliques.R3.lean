import OMAStatements.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques

/-!
Reduction of `wp-erdos-faber-lovasz-conjecture-on-coloring-unions-of-cliques`:
1. Unconditionally discharges `k = 0` (empty vertex set) and `k = 1` (single vertex, edgeless).
2. Splits `2 ≤ k` into small clique counts `2 ≤ k ≤ 10` (`H1`) and larger clique counts
   `11 ≤ k` (`H2`).
-/

namespace OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R3

open OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques

/-- Erdős–Faber–Lovász conjecture for `2 ≤ k ≤ 10`. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (k : ℕ), 2 ≤ k → k ≤ 10 →
    ∀ (C : Fin k → Finset V),
      (∀ i, (C i).card = k) →
      (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) →
      (∀ v : V, ∃ i, v ∈ C i) →
      (unionGraph C).Colorable k

/-- Erdős–Faber–Lovász conjecture for `11 ≤ k`. -/
def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (k : ℕ), 11 ≤ k →
    ∀ (C : Fin k → Finset V),
      (∀ i, (C i).card = k) →
      (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) →
      (∀ v : V, ∃ i, v ∈ C i) →
      (unionGraph C).Colorable k

theorem main :
    H1 → H2 →
      type_of% @OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques.main := by
  intro h1 h2 V _ k C hcard hinter hcov
  rcases (by omega : k = 0 ∨ k = 1 ∨ (2 ≤ k ∧ k ≤ 10) ∨ 11 ≤ k) with
      rfl | rfl | ⟨hk2, hk10⟩ | hk11
  · refine ⟨SimpleGraph.Coloring.mk (fun v => Fin.elim0 (hcov v).choose) ?_⟩
    intro u _ _
    exact Fin.elim0 (hcov u).choose
  · refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) ?_⟩
    intro u v huv
    have hu : u ∈ C 0 := by
      obtain ⟨i, hi⟩ := hcov u
      rwa [Subsingleton.elim i 0] at hi
    have hv : v ∈ C 0 := by
      obtain ⟨i, hi⟩ := hcov v
      rwa [Subsingleton.elim i 0] at hi
    have hsub : (C 0).card ≤ 1 := (hcard 0).le
    have heq : u = v := Finset.card_le_one.mp hsub u hu v hv
    exact ((unionGraph C).ne_of_adj huv heq).elim
  · exact h1 V k hk2 hk10 C hcard hinter hcov
  · exact h2 V k hk11 C hcard hinter hcov

end OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R3
