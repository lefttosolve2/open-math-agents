import OMAStatements.S_arxiv_2608_24702
import Mathlib

/-!
The two quantities under the square roots are equal. By definition the
(k+1)-st iterated derivative evaluated at m is the derivative of the k-th one in
direction m 0, evaluated at Fin.tail m. Reindexing the sum over j : Fin (k+1) to Fin n
through Fin.consEquiv as a double sum over the first index i and the tail j
gives exactly the sum over i of the Hilbert-Schmidt squares of the
coordinate derivatives.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_24702.main := by
  intro n k _ _ f _ x
  congr 1
  unfold OMA.S_arxiv_2608_24702.hilbertSchmidtSq
  rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have h0 : (Fin.consEquiv fun _ => Fin n) (i, j) 0 = i :=
    Fin.cons_zero (α := fun _ => Fin n) (x := i) (p := j)
  have hs : Fin.tail (α := fun _ => EuclideanSpace ℝ (Fin n))
        (fun a => PiLp.single 2 ((Fin.consEquiv fun _ => Fin n) (i, j) a) (1 : ℝ))
      = fun a => (PiLp.single 2 (j a) (1 : ℝ) : EuclideanSpace ℝ (Fin n)) := by
    funext a
    exact congrArg (fun b => (PiLp.single 2 b (1 : ℝ) : EuclideanSpace ℝ (Fin n)))
      (Fin.cons_succ (α := fun _ => Fin n) (x := i) (p := j) (i := a))
  simp only [iteratedFDeriv_succ_apply_left, h0, hs]
