import OMAStatements.S_arxiv_2009_07614
import Mathlib

namespace OMA.S_arxiv_2009_07614

variable {G V : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup V] [Module ℚ V]

lemma wedge_swap (a b : V) : wedge a b = - wedge b a := by
  unfold wedge
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a b)

lemma wedge_add_left (a b c : V) : wedge (a + b) c = wedge a c + wedge b c := by
  unfold wedge; rw [map_add, add_mul]

lemma wedge_add_right (a b c : V) : wedge a (b + c) = wedge a b + wedge a c := by
  unfold wedge; rw [map_add, mul_add]

lemma wedge_sum_left (f : G → V) (c : V) : wedge (∑ x, f x) c = ∑ x, wedge (f x) c := by
  unfold wedge; rw [map_sum, Finset.sum_mul]

lemma wedge_sum_right (f : G → V) (c : V) : wedge c (∑ x, f x) = ∑ x, wedge c (f x) := by
  unfold wedge; rw [map_sum, Finset.mul_sum]

lemma sum_zero_of_anti (F : G → ExteriorAlgebra ℚ V) (σ : G ≃ G) (h : ∀ x, F (σ x) = - F x) :
    ∑ x, F x = 0 := by
  have h1 : ∑ x, F x = - ∑ x, F x := by
    conv_lhs => rw [← Equiv.sum_comp σ F]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x _ => h x)
  have h2 : (2 : ℚ) • ∑ x, F x = 0 := by
    rw [two_smul]; nth_rewrite 2 [h1]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

end OMA.S_arxiv_2009_07614

open OMA.S_arxiv_2009_07614 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_07614.main := by
  intro G V _ _ _ _ g hg y z
  have hsum : ∀ w : G, ∑ x, pair g w x = (2 : ℚ) • ∑ x, g x := by
    intro w
    unfold pair
    rw [Finset.sum_add_distrib, two_smul]
    congr 1
    · exact Equiv.sum_comp (Equiv.addLeft w) g
    · exact Equiv.sum_comp (Equiv.subLeft w) g
  have hsym : ∀ a b : G, pair g a b = pair g b a := by
    intro a b; unfold pair; rw [add_comm b a, ← hg (b - a), neg_sub]
  have hA : ∑ x, wedge (g (z + x)) (g (y + x)) = 0 := by
    refine sum_zero_of_anti _ ((Equiv.neg G).trans (Equiv.addRight (-(y + z)))) ?_
    intro x
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    have e1 : z + (-x + -(y + z)) = -(y + x) := by abel
    have e2 : y + (-x + -(y + z)) = -(z + x) := by abel
    rw [e1, e2, hg, hg, wedge_swap]
  have hB : ∑ x, wedge (g (z - x)) (g (y - x)) = 0 := by
    refine sum_zero_of_anti _ ((Equiv.neg G).trans (Equiv.addRight (y + z))) ?_
    intro x
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    have e1 : z - (-x + (y + z)) = -(y - x) := by abel
    have e2 : y - (-x + (y + z)) = -(z - x) := by abel
    rw [e1, e2, hg, hg, wedge_swap]
  have hC : ∑ x, wedge (g (z + x)) (g (y - x)) = 0 := by
    refine sum_zero_of_anti _ ((Equiv.neg G).trans (Equiv.addRight (y - z))) ?_
    intro x
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    have e1 : z + (-x + (y - z)) = y - x := by abel
    have e2 : y - (-x + (y - z)) = z + x := by abel
    rw [e1, e2, wedge_swap]
  have hC' : ∑ x, wedge (g (z - x)) (g (y + x)) = 0 := by
    rw [← hC, ← Equiv.sum_comp (Equiv.neg G)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [Equiv.neg_apply, sub_neg_eq_add, ← sub_eq_add_neg]
  have hfirst : ∑ x, wedge (pair g z x) (pair g y x) = 0 := by
    unfold pair
    simp only [wedge_add_left, wedge_add_right, Finset.sum_add_distrib]
    rw [hA, hB, hC, hC']; simp
  unfold phi
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hfirst]
  rw [← wedge_sum_left (fun x => pair g y x), ← wedge_sum_right (fun x => pair g z x), hsum, hsum,
    wedge_swap (pair g z y), zero_add, add_neg_cancel]
