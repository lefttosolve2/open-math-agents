import OMAStatements.S_arxiv_2603_03055
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2603.03055`: Pullback of the Legendre Hasse–Witt polynomial differs from the truncated period

For every prime `p ≥ 5`, let `d = (p - 1) / 2`. The Legendre Hasse–Witt polynomial `legendreHW p`
has `natDegree = d` because its degree-`d` coefficient is `(d.choose d)^2 = 1 ≠ 0` in `ZMod p`, and
`parameter p = X + X ^ 3` has `natDegree = 3`. Since `ZMod p` is a field (hence has no zero
divisors), `((legendreHW p).comp (parameter p)).natDegree = d * 3 ≥ p`. Meanwhile,
`truncatedPeriod p` (and hence `-truncatedPeriod p`) is a sum of monomials of degree `< p`, so its
`natDegree` is at most `p - 1 < p`. Comparing `natDegree` separates both signs.
-/

namespace OMA.Sub6B56_Arxiv260303055

open OMA.S_arxiv_2603_03055 Polynomial

private lemma natDegree_legendreHW (p : ℕ) [Fact p.Prime] :
    (legendreHW p).natDegree = (p - 1) / 2 := by
  set d := (p - 1) / 2
  have hle : (legendreHW p).natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    change (∑ j ∈ Finset.range (d + 1), monomial j (((d.choose j : ℕ) : ZMod p) ^ 2)).coeff N = 0
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact Polynomial.coeff_monomial_of_ne _ (by omega)
  have hcoeff : (legendreHW p).coeff d = 1 := by
    change (∑ j ∈ Finset.range (d + 1), monomial j (((d.choose j : ℕ) : ZMod p) ^ 2)).coeff d = 1
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
    · rw [Polynomial.coeff_monomial_same, Nat.choose_self, Nat.cast_one, one_pow]
    · intro j _ hjd
      exact Polynomial.coeff_monomial_of_ne _ hjd.symm
    · intro hd
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hcoeff]; exact one_ne_zero)

private lemma natDegree_parameter (p : ℕ) [Fact p.Prime] :
    (parameter p).natDegree = 3 := by
  unfold parameter
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow 3
  · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
    omega

private lemma natDegree_truncatedPeriod_le (p : ℕ) [Fact p.Prime] :
    (truncatedPeriod p).natDegree ≤ p - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  unfold truncatedPeriod
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  exact Polynomial.coeff_monomial_of_ne _ (by omega)

private lemma main_proof : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    (legendreHW p).comp (parameter p) ≠ truncatedPeriod p ∧
    (legendreHW p).comp (parameter p) ≠ -truncatedPeriod p := by
  intro p _ hp
  have hcomp : ((legendreHW p).comp (parameter p)).natDegree = (p - 1) / 2 * 3 := by
    rw [Polynomial.natDegree_comp, natDegree_legendreHW, natDegree_parameter]
  have htrunc : (truncatedPeriod p).natDegree ≤ p - 1 := natDegree_truncatedPeriod_le p
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hdeg := congr_arg Polynomial.natDegree h
    rw [hcomp] at hdeg
    omega
  · have hdeg := congr_arg Polynomial.natDegree h
    rw [hcomp, Polynomial.natDegree_neg] at hdeg
    omega

end OMA.Sub6B56_Arxiv260303055

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_03055.main :=
  OMA.Sub6B56_Arxiv260303055.main_proof
