import OMAStatements.S_arxiv_2404_17458

open scoped BigOperators
open OMA.S_arxiv_2404_17458

private lemma faceForm_eq_two_mul {F E : Type*} [Fintype F] [Fintype E]
    (edge : F × Fin 3 ≃ E × Bool) (a b : E → ℝ) :
    faceForm edge a b = 2 * ∑ e : E, a e * shear edge b e := by
  unfold faceForm shear
  have h1 : (∑ e : E, a e * ∑ side : Bool,
      (b (edge ((edge.symm (e, side)).1, (edge.symm (e, side)).2 + 2)).1 -
       b (edge ((edge.symm (e, side)).1, (edge.symm (e, side)).2 + 1)).1)) =
      ∑ p : E × Bool, a p.1 *
        (b (edge ((edge.symm p).1, (edge.symm p).2 + 2)).1 -
         b (edge ((edge.symm p).1, (edge.symm p).2 + 1)).1) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
  have h2 : (∑ p : E × Bool, a p.1 *
        (b (edge ((edge.symm p).1, (edge.symm p).2 + 2)).1 -
         b (edge ((edge.symm p).1, (edge.symm p).2 + 1)).1)) =
      ∑ q : F × Fin 3, a (edge q).1 *
        (b (edge (q.1, q.2 + 2)).1 - b (edge (q.1, q.2 + 1)).1) := by
    refine Fintype.sum_equiv edge.symm _ _ fun p => ?_
    simp only [Equiv.apply_symm_apply]
  have h3 : (∑ q : F × Fin 3, a (edge q).1 *
        (b (edge (q.1, q.2 + 2)).1 - b (edge (q.1, q.2 + 1)).1)) =
      -(∑ f : F, ∑ j : Fin 3,
        a (edge (f, j)).1 * (b (edge (f, j + 1)).1 - b (edge (f, j + 2)).1)) := by
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, h2, h3]
  ring

private lemma faceForm_skew {F E : Type*} [Fintype F]
    (edge : F × Fin 3 ≃ E × Bool) (a b : E → ℝ) :
    faceForm edge a b = -faceForm edge b a := by
  unfold faceForm
  have h : (∑ f : F, ∑ j : Fin 3,
      a (edge (f, j)).1 * (b (edge (f, j + 1)).1 - b (edge (f, j + 2)).1)) =
      -(∑ f : F, ∑ j : Fin 3,
        b (edge (f, j)).1 * (a (edge (f, j + 1)).1 - a (edge (f, j + 2)).1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Fin.sum_univ_three, Fin.reduceAdd]
    ring
  rw [h]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_17458.main := by
  intro F E _ _ edge a b
  refine ⟨faceForm_eq_two_mul edge a b, ?_⟩
  rw [faceForm_skew edge a b, faceForm_eq_two_mul edge b a]
  ring
