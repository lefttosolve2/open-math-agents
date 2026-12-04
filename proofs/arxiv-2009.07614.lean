import OMAStatements.S_arxiv_2009_07614
import Mathlib

namespace OMA.P_arxiv_2009_07614

open OMA.S_arxiv_2009_07614
open scoped BigOperators

theorem solution : type_of% @OMA.S_arxiv_2009_07614.main := by
  intro G V _ _ _ _ g heven y z
  have hskew : ∀ a b : V, wedge a b = -wedge b a := by
    intro a b
    unfold wedge
    have h := ExteriorAlgebra.ι_sq_zero (R := ℚ) (a + b)
    rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero,
      ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hwedge_add_left : ∀ a b c : V, wedge (a + b) c = wedge a c + wedge b c := by
    intro a b c
    unfold wedge
    rw [map_add, add_mul]
  have hwedge_add_right : ∀ a b c : V, wedge a (b + c) = wedge a b + wedge a c := by
    intro a b c
    unfold wedge
    rw [map_add, mul_add]
  have hsum_wedge_left : ∀ (f : G → V) (c : V),
      (∑ x : G, wedge (f x) c) = wedge (∑ x : G, f x) c := by
    intro f c
    unfold wedge
    rw [map_sum, Finset.sum_mul]
  have hsum_wedge_right : ∀ (a : V) (f : G → V),
      (∑ x : G, wedge a (f x)) = wedge a (∑ x : G, f x) := by
    intro a f
    unfold wedge
    rw [map_sum, Finset.mul_sum]
  have hpair_sum : ∀ w : G, (∑ x : G, pair g w x) = ∑ x : G, (g x + g x) := by
    intro w
    unfold pair
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · exact Equiv.sum_comp (Equiv.addLeft w) g
    · exact Equiv.sum_comp (Equiv.subLeft w) g
  have hzero_of_neg : ∀ S : ExteriorAlgebra ℚ V, S = -S → S = 0 := by
    intro S hS
    have h2 : (2 : ℚ) • S = 0 := by
      rw [two_smul, ← sub_eq_zero]
      have h1 : S + S = 0 := eq_neg_iff_add_eq_zero.mp hS
      simpa using h1
    have h1 := congrArg (fun u : ExteriorAlgebra ℚ V => (2 : ℚ)⁻¹ • u) h2
    simpa [smul_smul] using h1
  -- Four sub-sums of ∑ x, wedge (pair g z x) (pair g y x), each vanishes by involution!
  have h1 : (∑ x : G, wedge (g (z + x)) (g (y + x))) = 0 := by
    apply hzero_of_neg
    let e : G ≃ G :=
      { toFun := fun x => -(z + y) - x
        invFun := fun x => -(z + y) - x
        left_inv := fun x => by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel
        right_inv := fun x => by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel }
    conv_lhs => rw [← Equiv.sum_comp e (fun x => wedge (g (z + x)) (g (y + x)))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change wedge (g (z + (-(z + y) - x))) (g (y + (-(z + y) - x))) = _
    have ha : z + (-(z + y) - x) = -(y + x) := by simp only [sub_eq_add_neg, neg_add]; abel
    have hb : y + (-(z + y) - x) = -(z + x) := by simp only [sub_eq_add_neg, neg_add]; abel
    rw [ha, hb, heven, heven, hskew]
  have h2 : (∑ x : G, wedge (g (z + x)) (g (y - x))) = 0 := by
    apply hzero_of_neg
    let e : G ≃ G :=
      { toFun := fun x => y - z - x
        invFun := fun x => y - z - x
        left_inv := fun x => by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel
        right_inv := fun x => by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel }
    conv_lhs => rw [← Equiv.sum_comp e (fun x => wedge (g (z + x)) (g (y - x)))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change wedge (g (z + (y - z - x))) (g (y - (y - z - x))) = _
    have ha : z + (y - z - x) = y - x := by simp only [sub_eq_add_neg]; abel
    have hb : y - (y - z - x) = z + x := by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel
    rw [ha, hb, hskew]
  have h3 : (∑ x : G, wedge (g (z - x)) (g (y + x))) = 0 := by
    apply hzero_of_neg
    let e : G ≃ G :=
      { toFun := fun x => z - y - x
        invFun := fun x => z - y - x
        left_inv := fun x => by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel
        right_inv := fun x => by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel }
    conv_lhs => rw [← Equiv.sum_comp e (fun x => wedge (g (z - x)) (g (y + x)))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change wedge (g (z - (z - y - x))) (g (y + (z - y - x))) = _
    have ha : z - (z - y - x) = y + x := by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel
    have hb : y + (z - y - x) = z - x := by simp only [sub_eq_add_neg]; abel
    rw [ha, hb, hskew]
  have h4 : (∑ x : G, wedge (g (z - x)) (g (y - x))) = 0 := by
    apply hzero_of_neg
    let e : G ≃ G :=
      { toFun := fun x => (z + y) - x
        invFun := fun x => (z + y) - x
        left_inv := fun x => by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel
        right_inv := fun x => by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel }
    conv_lhs => rw [← Equiv.sum_comp e (fun x => wedge (g (z - x)) (g (y - x)))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change wedge (g (z - ((z + y) - x))) (g (y - ((z + y) - x))) = _
    have ha : z - (z + y - x) = -(y - x) := by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel
    have hb : y - (z + y - x) = -(z - x) := by simp only [sub_eq_add_neg, neg_add, neg_neg]; abel
    rw [ha, hb, heven, heven, hskew]
  have hterm1 : (∑ x : G, wedge (pair g z x) (pair g y x)) = 0 := by
    have hexp : ∀ x : G, wedge (pair g z x) (pair g y x) =
        (wedge (g (z + x)) (g (y + x)) + wedge (g (z + x)) (g (y - x))) +
        (wedge (g (z - x)) (g (y + x)) + wedge (g (z - x)) (g (y - x))) := by
      intro x
      unfold pair
      rw [hwedge_add_left, hwedge_add_right, hwedge_add_right]
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      h1, h2, h3, h4]
    simp
  unfold phi
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hterm1, zero_add,
    hsum_wedge_left, hsum_wedge_right, hpair_sum y, hpair_sum z, hskew, neg_add_cancel]

end OMA.P_arxiv_2009_07614

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_07614.main :=
  OMA.P_arxiv_2009_07614.solution
