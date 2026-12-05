import OMAStatements.S_arxiv_2009_07614
import Mathlib

lemma OMA.key_aux {G E : Type*} [AddCommGroup G] [Fintype G] [Ring E] [Module ℚ E]
    (f : G → E) (hev : ∀ x, f (-x) = f x) (hanti : ∀ a b, f a * f b = -(f b * f a)) (y z : G) :
    ∑ x : G, ((f (z + x) + f (z - x)) * (f (y + x) + f (y - x)) +
      (f (y + x) + f (y - x)) * (f (z + y) + f (z - y)) +
      (f (z + y) + f (z - y)) * (f (z + x) + f (z - x))) = 0 := by
  have h2 : ∀ T : E, T = -T → T = 0 := by
    intro T hT
    have h : (2 : ℚ) • T = 0 := by
      rw [two_smul]
      nth_rewrite 1 [hT]
      exact neg_add_cancel T
    exact (smul_eq_zero.1 h).resolve_left (by norm_num)
  have hz : ∀ w : G, ∑ x, f (w + x) = ∑ x, f x := fun w =>
    Fintype.sum_equiv (Equiv.addLeft w) _ _ (fun x => rfl)
  have hz' : ∀ w : G, ∑ x, f (w - x) = ∑ x, f x := fun w =>
    Fintype.sum_equiv (Equiv.subLeft w) _ _ (fun x => rfl)
  have hT1 : ∑ x, f (z + x) * f (y + x) = 0 := by
    apply h2
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.subLeft (-z - y)) _ _ (fun x => ?_)
    simp only [Equiv.subLeft_apply]
    rw [show z + (-z - y - x) = -(y + x) by abel, show y + (-z - y - x) = -(z + x) by abel,
      hev, hev]
    exact hanti _ _
  have hT2 : ∑ x, f (z + x) * f (y - x) = 0 := by
    apply h2
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.subLeft (y - z)) _ _ (fun x => ?_)
    simp only [Equiv.subLeft_apply]
    rw [show z + (y - z - x) = y - x by abel, show y - (y - z - x) = z + x by abel]
    exact hanti _ _
  have hT3 : ∑ x, f (z - x) * f (y + x) = 0 := by
    rw [← hT2]
    refine Fintype.sum_equiv (Equiv.neg G) _ _ (fun x => ?_)
    simp only [Equiv.neg_apply, sub_neg_eq_add, ← sub_eq_add_neg]
  have hT4 : ∑ x, f (z - x) * f (y - x) = 0 := by
    rw [← hT1]
    refine Fintype.sum_equiv (Equiv.neg G) _ _ (fun x => ?_)
    simp only [Equiv.neg_apply, ← sub_eq_add_neg]
  have hS : ∑ x, (f (z + x) + f (z - x)) = ∑ x, (f (y + x) + f (y - x)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hz, hz', hz, hz']
  have hanti2 : ∀ a b c d, (f a + f b) * (f c + f d) = -((f c + f d) * (f a + f b)) := by
    intro a b c d
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, hanti a c, hanti a d, hanti b c,
      hanti b d]
    abel
  have hC : ∑ x, (f (z + y) + f (z - y)) * (f (z + x) + f (z - x)) =
      -∑ x, (f (y + x) + f (y - x)) * (f (z + y) + f (z - y)) := by
    rw [← Finset.mul_sum, hS, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x _ => hanti2 _ _ _ _)
  have hAB : ∑ x, (f (z + x) + f (z - x)) * (f (y + x) + f (y - x)) = 0 := by
    simp only [add_mul, mul_add, Finset.sum_add_distrib, hT1, hT2, hT3, hT4, add_zero]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hAB, hC]
  abel

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_07614.main := by
  intro G V _ _ _ _ g hg y z
  have key := OMA.key_aux (fun x => ExteriorAlgebra.ι ℚ (g x)) (fun x => by simp only [hg])
    (fun a b => eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)) y z
  simp only [OMA.S_arxiv_2009_07614.phi, OMA.S_arxiv_2009_07614.wedge,
    OMA.S_arxiv_2009_07614.pair, map_add]
  exact key
