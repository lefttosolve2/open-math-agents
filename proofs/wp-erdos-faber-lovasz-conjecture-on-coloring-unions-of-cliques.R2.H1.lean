import OMAReductions.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R2
import Mathlib

open OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques

/-! Each vertex lies in exactly one clique `C i`; colour it by its number in `C i ≃ Fin k`.
Adjacent vertices share a clique, which is then the clique of both, so their numbers differ. -/

theorem OMA.solution : OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R2.H1 := by
  intro V _ k C hcard hdisj hcov
  choose idx hidx using hcov
  have e : ∀ i, { x // x ∈ C i } ≃ Fin k := fun i => Finset.equivFinOfCardEq (hcard i)
  have same : ∀ v i, v ∈ C i → i = idx v := by
    intro v i hv
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj i (idx v) hne) hv (hidx v)
  have congr' : ∀ (w : V) (i j : Fin k) (h : i = j) (hi : w ∈ C i) (hj : w ∈ C j),
      e i ⟨w, hi⟩ = e j ⟨w, hj⟩ := by
    intro w i j h hi hj
    subst h
    rfl
  refine ⟨SimpleGraph.Coloring.mk (fun v => e (idx v) ⟨v, hidx v⟩) ?_⟩
  intro v w hadj heq
  simp only [unionGraph, SimpleGraph.fromRel_adj] at hadj
  obtain ⟨hvw, hr⟩ := hadj
  obtain ⟨j, hvj, hwj⟩ : ∃ j, v ∈ C j ∧ w ∈ C j := by
    rcases hr with ⟨j, h1, h2⟩ | ⟨j, h1, h2⟩
    · exact ⟨j, h1, h2⟩
    · exact ⟨j, h2, h1⟩
  have h1 := same v j hvj
  have h2 := same w j hwj
  have hw : w ∈ C (idx v) := h1 ▸ hwj
  beta_reduce at heq
  rw [congr' w (idx w) (idx v) (h2.symm.trans h1) (hidx w) hw] at heq
  exact hvw (congrArg Subtype.val ((e (idx v)).injective heq))
