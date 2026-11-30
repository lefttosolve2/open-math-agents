import OMAStatements.S_mo_485328

/-!
# Idempotent union and a positive one-edge weight

Disproof of the graph norm claim of Schemer1, https://mathoverflow.net/questions/485328.
The union relation forces every graph generator to equal its own double, hence to
vanish. The graph with one edge has weight two at `p = 1` instead. This obstructs
the proposed construction, not other normed spaces associated with graphs.
Formalization: AndrewG179.
-/
open OMA.S_mo_485328

namespace Union485328

private lemma gen_zero (G : Graph Bool) : gen ℝ G = 0 := by
  classical
  have hi : joinG G G = G := by unfold joinG; simp
  let a : Graph Bool →₀ ℝ := Finsupp.single G 1
  have h : a - a - a ∈ relations ℝ Bool := by
    apply Submodule.subset_span
    exact ⟨G, G, by simp only [hi, a]⟩
  have ha : -a ∈ relations ℝ Bool := by simpa using h
  have hb := (relations ℝ Bool).neg_mem ha
  change (Submodule.Quotient.mk a : GraphSpace ℝ Bool) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  simpa using hb

private def edge : Graph Bool := {(false, true)}

private lemma value : weight 1 edge = 2 := by
  classical
  norm_num [weight, edge, deg, Finset.filter_singleton]

end Union485328

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485328.main) := by
  intro h
  obtain ⟨N, _, hagree⟩ := h ℝ Bool 1 one_ne_zero
  have eq := hagree Union485328.edge
  rw [Union485328.gen_zero, map_zero, Union485328.value] at eq
  norm_num at eq
