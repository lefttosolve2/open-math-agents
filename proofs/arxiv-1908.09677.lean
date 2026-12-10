import OMAStatements.S_arxiv_1908_09677
import Mathlib

/-!
The twist is affine in the sum of the parameters, which changes sign. The potential only involves
the squares of the parameters, so it is the same for `a` and `-a`, and the first-order term of
the adjoint vanishes because its coefficient is zero.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_09677.main := by
  intro L a
  constructor
  · simp only [OMA.S_arxiv_1908_09677.twist, Pi.neg_apply, Finset.sum_neg_distrib]
    ring
  · intro f u _
    have hpot : OMA.S_arxiv_1908_09677.potential L (-a) u =
        OMA.S_arxiv_1908_09677.potential L a u := by
      unfold OMA.S_arxiv_1908_09677.potential
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Pi.neg_apply, neg_sq]
    have hd : deriv (fun z : ℂ => (fun _ : ℂ => (0 : ℂ)) z * f z) u = 0 := by
      simp
    unfold OMA.S_arxiv_1908_09677.algebraicAdjoint OMA.S_arxiv_1908_09677.darboux
    rw [hd, hpot, sub_zero]
