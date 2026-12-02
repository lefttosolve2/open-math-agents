import OMAReductions.R_oeis_a183712_R1

/-!
`oeis-a183712.R1.H1`: the cubic x^3 - 3x^2 - x + 1 has a greatest real root.

Proof: the real root set of a nonzero polynomial is finite, it is nonempty by the
intermediate value theorem on [-2, 0] (p(-2) = -17 < 0 < 1 = p(0)), and a finite
nonempty subset of ℝ has a greatest element.
-/

namespace A183712H1

open Polynomial

lemma p_ne_zero : (X ^ 3 - C 3 * X ^ 2 - X + C 1 : Polynomial ℝ) ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp at this

lemma p_eval (x : ℝ) : (X ^ 3 - C 3 * X ^ 2 - X + C 1 : Polynomial ℝ).eval x
    = x ^ 3 - 3 * x ^ 2 - x + 1 := by simp

lemma root_set_finite {p : Polynomial ℝ} (hp : p ≠ 0) :
    {x : ℝ | p.eval x = 0}.Finite := by
  have hsub : {x : ℝ | p.eval x = 0} ⊆ (p.roots.toFinset : Set ℝ) := by
    intro x hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (mem_roots hp).mpr hx
  exact (p.roots.toFinset.finite_toSet).subset hsub

lemma exists_isGreatest {s : Set ℝ} (hfin : s.Finite) (hne : s.Nonempty) :
    ∃ k : ℝ, IsGreatest s k := by
  have ht : hfin.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, by simpa using hx⟩
  refine ⟨hfin.toFinset.max' ht, ?_, ?_⟩
  · simpa using hfin.toFinset.max'_mem ht
  · intro b hb
    exact hfin.toFinset.le_max' b (by simpa using hb)

theorem main : ∃ k : ℝ, IsGreatest {x : ℝ | x ^ 3 - 3 * x ^ 2 - x + 1 = 0} k := by
  have hfin : {x : ℝ | x ^ 3 - 3 * x ^ 2 - x + 1 = 0}.Finite := by
    apply Set.Finite.subset (root_set_finite p_ne_zero)
    intro x hx
    show (X ^ 3 - C 3 * X ^ 2 - X + C 1 : Polynomial ℝ).eval x = 0
    rw [p_eval]
    exact hx
  have hne : {x : ℝ | x ^ 3 - 3 * x ^ 2 - x + 1 = 0}.Nonempty := by
    have hcont : ContinuousOn (fun x : ℝ => x ^ 3 - 3 * x ^ 2 - x + 1) (Set.Icc (-2 : ℝ) 0) := by
      apply Continuous.continuousOn
      continuity
    have h := intermediate_value_Icc (show (-2 : ℝ) ≤ 0 by norm_num) hcont
    have hmem : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - 3 * x ^ 2 - x + 1) (-2))
        ((fun x : ℝ => x ^ 3 - 3 * x ^ 2 - x + 1) 0) := by
      constructor <;> norm_num
    obtain ⟨x, -, hx⟩ := h hmem
    exact ⟨x, hx⟩
  exact exists_isGreatest hfin hne

end A183712H1

theorem OMA.solution : OMA.R_oeis_a183712_R1.H1 := by
  unfold OMA.R_oeis_a183712_R1.H1
  exact A183712H1.main
