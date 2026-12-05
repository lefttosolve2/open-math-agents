import OMAStatements.S_arxiv_2009_07614

open scoped BigOperators

namespace OMA.S_arxiv_2009_07614

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V]

lemma pair_eq_shifts (g : G → V) (hg : ∀ x, g (-x) = g x) (a x : G) :
    pair g a x = g (x + a) + g (x + -a) := by
  rw [pair, add_comm a x, show a - x = -(x + -a) by abel, hg (x + -a)]

variable [Fintype G]

lemma sum_pair (g : G → V) (a : G) :
    ∑ x : G, pair g a x = (∑ x : G, g x) + (∑ x : G, g x) := by
  simp only [pair, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (Equiv.sum_comp (Equiv.addLeft a) g)
    (Equiv.sum_comp (Equiv.subLeft a) g)

variable [Module ℚ V]

lemma wedge_add_left (a b c : V) : wedge (a + b) c = wedge a c + wedge b c := by
  simp only [wedge, map_add, add_mul]

lemma wedge_add_right (a b c : V) : wedge a (b + c) = wedge a b + wedge a c := by
  simp only [wedge, map_add, mul_add]

lemma sum_wedge_shifts (g : G → V) (hg : ∀ x, g (-x) = g x) (r s : G) :
    ∑ x : G, wedge (g (x + r)) (g (x + s)) = 0 := by
  have hswap : (∑ x : G, wedge (g (x + r)) (g (x + s))) =
      ∑ x : G, wedge (g (x + s)) (g (x + r)) := by
    refine Fintype.sum_equiv (Equiv.subLeft (-(r + s))) _ _ ?_
    intro x
    change wedge (g (x + r)) (g (x + s)) =
      wedge (g (-(r + s) - x + s)) (g (-(r + s) - x + r))
    rw [show -(r + s) - x + s = -(x + r) by abel,
      show -(r + s) - x + r = -(x + s) by abel, hg (x + r), hg (x + s)]
  apply (smul_eq_zero_iff_right (R := ℚ) two_ne_zero).mp
  rw [two_smul]
  calc
    _ = (∑ x : G, wedge (g (x + r)) (g (x + s))) +
        ∑ x : G, wedge (g (x + s)) (g (x + r)) := congrArg₂ (· + ·) rfl hswap
    _ = 0 := by
      simp only [← Finset.sum_add_distrib, wedge, ExteriorAlgebra.ι_add_mul_swap,
        Finset.sum_const_zero]

lemma sum_wedge_pairs (g : G → V) (hg : ∀ x, g (-x) = g x) (y z : G) :
    ∑ x : G, wedge (pair g z x) (pair g y x) = 0 := by
  simp only [pair_eq_shifts g hg, wedge_add_left, wedge_add_right, Finset.sum_add_distrib,
    sum_wedge_shifts g hg, add_zero]

end OMA.S_arxiv_2009_07614

open OMA.S_arxiv_2009_07614

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_07614.main := by
  intro G V _ _ _ _ g hg y z
  simp only [phi, Finset.sum_add_distrib, sum_wedge_pairs g hg, zero_add]
  simp only [wedge, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, sum_pair,
    ExteriorAlgebra.ι_add_mul_swap]
