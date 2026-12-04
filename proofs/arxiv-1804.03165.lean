import OMAStatements.S_arxiv_1804_03165
import Mathlib

namespace OMA.P_arxiv_1804_03165

open OMA.S_arxiv_1804_03165 Finset MvPolynomial
open scoped BigOperators

theorem solution : type_of% @OMA.S_arxiv_1804_03165.main := by
  intro I G _ _ _ a b n d curvature
  have hmul : d.map (specialize a b n) * d.map (specialize a b n) =
      (d * d).map (specialize a b n) := by
    exact (RingHom.mapMatrix (specialize a b n)).map_mul d d |>.symm
  rw [hmul, curvature]
  have hspec_sum : specialize a b n
      (∑ i : I, (X (Sum.inl (a i)) - X (Sum.inl (b i))) * X (Sum.inr i)) = 0 := by
    rw [map_sum]
    have hterm : ∀ i : I,
        specialize a b n ((X (Sum.inl (a i)) - X (Sum.inl (b i))) * X (Sum.inr i)) =
          X (a i) ^ n - X (b i) ^ n := by
      intro i
      simp only [map_mul, map_sub, specialize, eval₂Hom_X', Sum.elim_inl, Sum.elim_inr]
      cases n with
      | zero => simp
      | succ m =>
        have hgeom := geom_sum₂_mul (X (a i) : MvPolynomial I ℚ) (X (b i)) (m + 1)
        have hrev : (∑ j ∈ range (m + 1), (X (a i) : MvPolynomial I ℚ) ^ j * X (b i) ^ (m - j)) =
            ∑ j ∈ range (m + 1), (X (a i) : MvPolynomial I ℚ) ^ j * X (b i) ^ (m + 1 - 1 - j) := rfl
        rw [mul_comm]
        simpa only [Nat.add_sub_cancel] using hgeom
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    have ha : ∑ i : I, (X (a i) : MvPolynomial I ℚ) ^ n = ∑ i : I, X i ^ n :=
      Equiv.sum_comp a (fun i => (X i : MvPolynomial I ℚ) ^ n)
    have hb : ∑ i : I, (X (b i) : MvPolynomial I ℚ) ^ n = ∑ i : I, X i ^ n :=
      Equiv.sum_comp b (fun i => (X i : MvPolynomial I ℚ) ^ n)
    rw [ha, hb, sub_self]
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.zero_apply]
  split_ifs
  · exact hspec_sum
  · exact map_zero _

end OMA.P_arxiv_1804_03165

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03165.main :=
  OMA.P_arxiv_1804_03165.solution
