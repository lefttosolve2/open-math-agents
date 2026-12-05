import OMAStatements.S_arxiv_2009_07614
import Mathlib

/-!
The wedge product is bilinear and alternating. The two terms involving the fixed vector
pair g z y sum to w (2S) C + w C (2S) = 0 with S the sum of g, since summing pair g u x over x
gives S + S. The remaining sum splits into four sums, each sent to its negative by a
reindexing x ↦ c - x (using evenness of g and antisymmetry), hence each vanishes.
-/

open OMA.S_arxiv_2009_07614 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_07614.main := by
  intro G V _ _ _ _ g hg y z
  have hanti : ∀ a b : V, wedge a b = -wedge b a := fun a b =>
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a b)
  have hadd1 : ∀ a b c : V, wedge (a + b) c = wedge a c + wedge b c := by
    intro a b c
    simp only [wedge]
    rw [map_add, add_mul]
  have hadd2 : ∀ a b c : V, wedge a (b + c) = wedge a b + wedge a c := by
    intro a b c
    simp only [wedge]
    rw [map_add, mul_add]
  have hsl : ∀ (f : G → V) (c : V), ∑ x, wedge (f x) c = wedge (∑ x, f x) c := by
    intro f c
    simp only [wedge]
    rw [map_sum, Finset.sum_mul]
  have hsr : ∀ (c : V) (f : G → V), ∑ x, wedge c (f x) = wedge c (∑ x, f x) := by
    intro c f
    simp only [wedge]
    rw [map_sum, Finset.mul_sum]
  have hsum : ∀ u : G, ∑ x, pair g u x = ∑ x, g x + ∑ x, g x := by
    intro u
    simp only [pair]
    rw [Finset.sum_add_distrib]
    congr 1
    · exact Equiv.sum_comp (Equiv.addLeft u) g
    · exact Equiv.sum_comp (Equiv.subLeft u) g
  have hneg : ∀ T : ExteriorAlgebra ℚ V, -T = T → T = 0 := by
    intro T h
    have h2 : (2 : ℚ) • T = 0 := by
      rw [two_smul]
      calc T + T = -T + T := by rw [h]
        _ = 0 := neg_add_cancel T
    calc T = ((2 : ℚ)⁻¹ * 2) • T := by rw [inv_mul_cancel₀ (two_ne_zero : (2 : ℚ) ≠ 0), one_smul]
      _ = 0 := by rw [mul_smul, h2, smul_zero]
  have hz : ∀ (f : G → ExteriorAlgebra ℚ V) (e : G ≃ G), (∀ x, f (e x) = -f x) →
      ∑ x, f x = 0 := by
    intro f e hf
    have h : ∑ x, -f x = ∑ x, f x := by
      rw [← Equiv.sum_comp e f]
      exact Finset.sum_congr rfl fun x _ => (hf x).symm
    rw [Finset.sum_neg_distrib] at h
    exact hneg _ h
  have t1 : ∑ x, wedge (g (z + x)) (g (y + x)) = 0 := hz _ (Equiv.subLeft (-(y + z))) fun x => by
    show wedge (g (z + (-(y + z) - x))) (g (y + (-(y + z) - x))) = -wedge (g (z + x)) (g (y + x))
    rw [show z + (-(y + z) - x) = -(y + x) by abel, show y + (-(y + z) - x) = -(z + x) by abel,
      hg, hg]
    exact hanti _ _
  have t2 : ∑ x, wedge (g (z + x)) (g (y - x)) = 0 := hz _ (Equiv.subLeft (y - z)) fun x => by
    show wedge (g (z + (y - z - x))) (g (y - (y - z - x))) = -wedge (g (z + x)) (g (y - x))
    rw [show z + (y - z - x) = y - x by abel, show y - (y - z - x) = z + x by abel]
    exact hanti _ _
  have t3 : ∑ x, wedge (g (z - x)) (g (y + x)) = 0 := hz _ (Equiv.subLeft (z - y)) fun x => by
    show wedge (g (z - (z - y - x))) (g (y + (z - y - x))) = -wedge (g (z - x)) (g (y + x))
    rw [show z - (z - y - x) = y + x by abel, show y + (z - y - x) = z - x by abel]
    exact hanti _ _
  have t4 : ∑ x, wedge (g (z - x)) (g (y - x)) = 0 := hz _ (Equiv.subLeft (y + z)) fun x => by
    show wedge (g (z - (y + z - x))) (g (y - (y + z - x))) = -wedge (g (z - x)) (g (y - x))
    rw [show z - (y + z - x) = -(y - x) by abel, show y - (y + z - x) = -(z - x) by abel,
      hg, hg]
    exact hanti _ _
  have key1 : ∑ x, wedge (pair g z x) (pair g y x) = 0 := by
    simp only [pair, hadd1, hadd2, Finset.sum_add_distrib, t1, t2, t3, t4, add_zero]
  have key2 : ∑ x, wedge (pair g y x) (pair g z y) + ∑ x, wedge (pair g z y) (pair g z x) = 0 := by
    rw [hsl (fun x => pair g y x) (pair g z y), hsr (pair g z y) (fun x => pair g z x), hsum y,
      hsum z]
    exact ExteriorAlgebra.ι_add_mul_swap _ _
  simp only [phi]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, key1, zero_add, key2]
