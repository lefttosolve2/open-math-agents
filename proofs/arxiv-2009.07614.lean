import OMAStatements.S_arxiv_2009_07614
import Mathlib


open scoped BigOperators

theorem OMA.gen {G M : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup M]
    (f : G → G → M) (hanti : ∀ a b, f a b = - f b a) (heven : ∀ a b, f (-a) (-b) = f a b)
    (y z : G) :
    ∑ x : G, (f (z+x) (y+x) + f (z+x) (y-x) + (f (z-x) (y+x) + f (z-x) (y-x))
      + (f (y+x) (z+y) + f (y+x) (z-y) + (f (y-x) (z+y) + f (y-x) (z-y)))
      + (f (z+y) (z+x) + f (z+y) (z-x) + (f (z-y) (z+x) + f (z-y) (z-x)))) = 0 := by
  simp only [Finset.sum_add_distrib]
  have hA : ∑ x : G, f (z+x) (y+x) = - ∑ x : G, f (z+x) (y+x) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.subLeft (-(y+z)))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.subLeft_apply]
    rw [show z + (-(y+z) - x) = -(y+x) by abel, show y + (-(y+z) - x) = -(z+x) by abel,
      heven]; exact hanti _ _
  have hA' : ∑ x : G, f (z-x) (y-x) = ∑ x : G, f (z+x) (y+x) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.neg G)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [sub_eq_add_neg]
  have hB : ∑ x : G, f (z+x) (y-x) = - ∑ x : G, f (z+x) (y-x) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.subLeft (y-z))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.subLeft_apply]
    rw [show z + (y - z - x) = y - x by abel, show y - (y - z - x) = z + x by abel]; exact hanti _ _
  have hB' : ∑ x : G, f (z-x) (y+x) = ∑ x : G, f (z+x) (y-x) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.neg G)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [sub_eq_add_neg]
  have L1 : ∀ c, ∑ x : G, f (y+x) c = ∑ u : G, f u c := fun c =>
    Equiv.sum_comp (Equiv.addLeft y) (fun u => f u c)
  have L2 : ∀ c, ∑ x : G, f (y-x) c = ∑ u : G, f u c := fun c =>
    Equiv.sum_comp (Equiv.subLeft y) (fun u => f u c)
  have R1 : ∀ c, ∑ x : G, f c (z+x) = - ∑ u : G, f u c := fun c => by
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.addLeft z) (fun u => - f u c)]
    exact Finset.sum_congr rfl fun x _ => hanti _ _
  have R2 : ∀ c, ∑ x : G, f c (z-x) = - ∑ u : G, f u c := fun c => by
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.subLeft z) (fun u => - f u c)]
    exact Finset.sum_congr rfl fun x _ => hanti _ _
  rw [hA', hB', L1, L1, L2, L2, R1, R1, R2, R2]
  have hA2 := eq_neg_iff_add_eq_zero.mp hA
  have hB2 := eq_neg_iff_add_eq_zero.mp hB
  generalize ∑ x : G, f (z+x) (y+x) = A at *
  generalize ∑ x : G, f (z+x) (y-x) = B at *
  calc _ = (A + A) + (B + B) := by abel
    _ = 0 := by rw [hA2, hB2, add_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_07614.main := by
  intro G V _ _ _ _ g hg y z
  have h := OMA.gen (fun a b => ExteriorAlgebra.ι ℚ (g a) * ExteriorAlgebra.ι ℚ (g b))
    (fun a b => eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _))
    (fun a b => by simp only [hg]) y z
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [OMA.S_arxiv_2009_07614.phi, OMA.S_arxiv_2009_07614.wedge,
    OMA.S_arxiv_2009_07614.pair, map_add, add_mul, mul_add]
  abel
