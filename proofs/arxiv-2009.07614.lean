import OMAStatements.S_arxiv_2009_07614
import Mathlib.Tactic.Module

open OMA.S_arxiv_2009_07614 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_07614.main := by
  intro G V _ _ _ _ g hg y z
  have a1 (a b c : V) : wedge (a+b) c = wedge a c + wedge b c := by
    simp [wedge, add_mul]
  have a2 (a b c : V) : wedge a (b+c) = wedge a b + wedge a c := by
    simp [wedge, mul_add]
  have skew (a b : V) : wedge b a = - wedge a b :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℚ) (M := V) b a)
  have shift (a : G) : (∑ x : G, g (x+a)) = ∑ x : G, g x :=
    Equiv.sum_comp (Equiv.addRight a) g
  have pairing (a x : G) : pair g a x = g (x+a) + g (x-a) := by
    rw [pair, add_comm a, ← hg (a-x), neg_sub]
  have corr (a b : G) : (∑ x : G, wedge (g (x+a)) (g (x+b))) = 0 := by
    let f (x : G) := wedge (g (x+a)) (g (x+b))
    let e : G ≃ G := (Equiv.neg G).trans (Equiv.addRight (-(a+b)))
    have he (x : G) : f (e x) = - f x := by
      change wedge (g (-x + -(a+b) + a)) (g (-x + -(a+b) + b)) = - f x
      rw [show -x + -(a+b) + a = -(x+b) by abel,
        show -x + -(a+b) + b = -(x+a) by abel, hg, hg]
      exact skew _ _
    have hsum : (∑ x : G, f x) = - ∑ x : G, f x := by
      refine (e.sum_comp f).symm.trans ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl (fun x _ => he x)
    have hzero : (2 : ℚ) • (∑ x : G, f x) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hsum
    exact (smul_eq_zero.mp hzero).resolve_left (by decide)
  have hd (a : G) : (∑ x : G, g (x-a)) = ∑ x : G, g x := by
    simpa only [sub_eq_add_neg] using shift (-a)
  let B := (∑ x : G, g x) + (∑ x : G, g x)
  have sp (a : G) : (∑ x : G, pair g a x) = B := by
    simp only [pairing, sum_add_distrib, shift, hd, B]
  have mainCorr : (∑ x : G, wedge (pair g z x) (pair g y x)) = 0 := by
    simp only [pairing, a1, a2, sub_eq_add_neg, sum_add_distrib, corr, zero_add]
  have cross₁ : (∑ x : G, wedge (pair g y x) (pair g z y)) = wedge B (pair g z y) := by
    simp only [wedge, ← Finset.sum_mul, ← map_sum, sp]
  have cross₂ : (∑ x : G, wedge (pair g z y) (pair g z x)) = wedge (pair g z y) B := by
    simp only [wedge, ← Finset.mul_sum, ← map_sum, sp]
  simp only [phi, sum_add_distrib, mainCorr, cross₁, cross₂, zero_add]
  exact ExteriorAlgebra.ι_add_mul_swap (R := ℚ) (M := V) _ _
