import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1_H2_R1

-- Step RamseyNumbers.ramsey_number_three_eight.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction RamseyNumbers.ramsey_number_three_eight.R1.H2.R1.H2.R1
-- Credit: @ahengyuc
-- The invariant is built only from adjacency, so every sum can be reindexed along the isomorphism.

open SimpleGraph Finset
open scoped Classical

namespace OMA.RamseyH1Iso

variable {G J : SimpleGraph (Fin 27)}

lemma codeg_eq (e : G ≃g J) (v u : Fin 27) :
    (univ.filter fun w => J.Adj (e v) w ∧ J.Adj (e u) w).card =
      (univ.filter fun w => G.Adj v w ∧ G.Adj u w).card := by
  symm
  apply Finset.card_equiv e.toEquiv
  intro w
  simp [e.map_adj_iff]

lemma inner_eq (e : G ≃g J) (u : Fin 27) :
    (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ G.Adj u t),
        2 ^ (5 * (univ.filter fun w => G.Adj u w ∧ G.Adj t w).card)) =
    (∑ t ∈ univ.filter (fun t => t ≠ e u ∧ ¬ J.Adj (e u) t),
        2 ^ (5 * (univ.filter fun w => J.Adj (e u) w ∧ J.Adj t w).card)) := by
  apply Finset.sum_equiv e.toEquiv
  · intro t
    simp [e.map_adj_iff]
  · intro t _
    exact congrArg (fun n => 2 ^ (5 * n)) (codeg_eq e u t).symm

lemma term_eq (e : G ≃g J) (v : Fin 27) :
    ((∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u),
        2 ^ (5 * (univ.filter fun w => G.Adj v w ∧ G.Adj u w).card)) + 7) *
      ((∑ u ∈ univ.filter (fun u => G.Adj v u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ G.Adj u t),
          2 ^ (5 * (univ.filter fun w => G.Adj u w ∧ G.Adj t w).card)) ^ 2) + 3) *
      ((∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ G.Adj u t),
          2 ^ (5 * (univ.filter fun w => G.Adj u w ∧ G.Adj t w).card)) ^ 3 *
        ((univ.filter fun w => G.Adj v w ∧ G.Adj u w).card + 1)) + 1) =
    ((∑ u ∈ univ.filter (fun u => u ≠ e v ∧ ¬ J.Adj (e v) u),
        2 ^ (5 * (univ.filter fun w => J.Adj (e v) w ∧ J.Adj u w).card)) + 7) *
      ((∑ u ∈ univ.filter (fun u => J.Adj (e v) u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ J.Adj u t),
          2 ^ (5 * (univ.filter fun w => J.Adj u w ∧ J.Adj t w).card)) ^ 2) + 3) *
      ((∑ u ∈ univ.filter (fun u => u ≠ e v ∧ ¬ J.Adj (e v) u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ J.Adj u t),
          2 ^ (5 * (univ.filter fun w => J.Adj u w ∧ J.Adj t w).card)) ^ 3 *
        ((univ.filter fun w => J.Adj (e v) w ∧ J.Adj u w).card + 1)) + 1) := by
  have h1 : (∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u),
        2 ^ (5 * (univ.filter fun w => G.Adj v w ∧ G.Adj u w).card)) =
      (∑ u ∈ univ.filter (fun u => u ≠ e v ∧ ¬ J.Adj (e v) u),
        2 ^ (5 * (univ.filter fun w => J.Adj (e v) w ∧ J.Adj u w).card)) := inner_eq e v
  have h2 : (∑ u ∈ univ.filter (fun u => G.Adj v u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ G.Adj u t),
          2 ^ (5 * (univ.filter fun w => G.Adj u w ∧ G.Adj t w).card)) ^ 2) =
      (∑ u ∈ univ.filter (fun u => J.Adj (e v) u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ J.Adj u t),
          2 ^ (5 * (univ.filter fun w => J.Adj u w ∧ J.Adj t w).card)) ^ 2) := by
    apply Finset.sum_equiv e.toEquiv
    · intro u
      simp [e.map_adj_iff]
    · intro u _
      exact congrArg (fun n => n ^ 2) (inner_eq e u)
  have h3 : (∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ G.Adj u t),
          2 ^ (5 * (univ.filter fun w => G.Adj u w ∧ G.Adj t w).card)) ^ 3 *
        ((univ.filter fun w => G.Adj v w ∧ G.Adj u w).card + 1)) =
      (∑ u ∈ univ.filter (fun u => u ≠ e v ∧ ¬ J.Adj (e v) u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ J.Adj u t),
          2 ^ (5 * (univ.filter fun w => J.Adj u w ∧ J.Adj t w).card)) ^ 3 *
        ((univ.filter fun w => J.Adj (e v) w ∧ J.Adj u w).card + 1)) := by
    apply Finset.sum_equiv e.toEquiv
    · intro u
      simp [e.map_adj_iff]
    · intro u _
      exact congrArg₂ (fun a b => a ^ 3 * (b + 1)) (inner_eq e u) (codeg_eq e v u).symm
  rw [h1, h2, h3]

end OMA.RamseyH1Iso

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1_H2_R1.H1 := by
  intro F hF G J hGJ
  obtain ⟨e⟩ := hGJ
  subst hF
  simp only
  exact Fintype.sum_equiv e.toEquiv _ _ (fun v => OMA.RamseyH1Iso.term_eq e v)
