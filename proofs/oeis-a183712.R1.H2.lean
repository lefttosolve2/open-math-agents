import OMAReductions.R_oeis_a183712_R1

/-!
`oeis-a183712.R1.H2`: the cubic 148x^3 - 296x^2 + 90x - 1 has a greatest real root.

Same route as `H1`: finite root set, nonempty by the intermediate value theorem on
[0, 1/50] (p(0) = -1 < 0 < p(1/50)), and a finite nonempty subset of ℝ has a greatest
element.
-/

namespace A183712H2

open Polynomial

lemma p_ne_zero : (C 148 * X ^ 3 - C 296 * X ^ 2 + C 90 * X - C 1 : Polynomial ℝ) ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp at this

lemma p_eval (x : ℝ) : (C 148 * X ^ 3 - C 296 * X ^ 2 + C 90 * X - C 1 : Polynomial ℝ).eval x
    = 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1 := by simp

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

theorem main :
    ∃ c : ℝ, IsGreatest {x : ℝ | 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1 = 0} c := by
  have hfin : {x : ℝ | 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1 = 0}.Finite := by
    apply Set.Finite.subset (root_set_finite p_ne_zero)
    intro x hx
    show (C 148 * X ^ 3 - C 296 * X ^ 2 + C 90 * X - C 1 : Polynomial ℝ).eval x = 0
    rw [p_eval]
    exact hx
  have hne : {x : ℝ | 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1 = 0}.Nonempty := by
    have hcont : ContinuousOn (fun x : ℝ => 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1)
        (Set.Icc (0 : ℝ) (1 / 50)) := by
      apply Continuous.continuousOn
      continuity
    have h := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 50 by norm_num) hcont
    have hmem : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1) 0)
        ((fun x : ℝ => 148 * x ^ 3 - 296 * x ^ 2 + 90 * x - 1) (1 / 50)) := by
      constructor <;> norm_num
    obtain ⟨x, -, hx⟩ := h hmem
    exact ⟨x, hx⟩
  exact exists_isGreatest hfin hne

end A183712H2

theorem OMA.solution : OMA.R_oeis_a183712_R1.H2 := by
  unfold OMA.R_oeis_a183712_R1.H2
  exact A183712H2.main
