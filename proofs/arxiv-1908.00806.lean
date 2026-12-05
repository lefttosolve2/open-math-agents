import OMAStatements.S_arxiv_1908_00806

namespace OMA.P_arxiv_1908_00806
open OMA.S_arxiv_1908_00806

open scoped BigOperators

theorem solution : ∀ {N : ℕ} (h : ℂ) (_ : h ≠ 0) (a : ℕ) (_ : 1 ≤ a) (_ : a ≤ N)
    (k : ℤ) (f : (Fin N → ℂ) → ℂ) (z : Fin N → ℂ),
    differenceOp h a k f z =
      Complex.exp (-(a : ℂ) * (k : ℂ) * h / 2) * gaussian h z ^ (-k) *
        differenceOp h a 0 (fun y => gaussian h y ^ k * f y) z := by
  intro N h hh a _ _ k f z
  unfold differenceOp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hcard : I.card = a := (Finset.mem_powersetCard.mp hI).2
  simp only [zpow_zero, one_mul]
  suffices hcoeff :
      (∏ i ∈ I, Complex.exp (z i)) ^ k =
        Complex.exp (-(a : ℂ) * (k : ℂ) * h / 2) * gaussian h z ^ (-k) *
          gaussian h (shift h I z) ^ k by
    rw [hcoeff]
    ring
  unfold gaussian gaussianExponent
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_sum, ← Complex.exp_int_mul]
  congr 1
  have hdiff :
      ∑ i : Fin N, shift h I z i ^ 2 / (2 * h) - ∑ i : Fin N, z i ^ 2 / (2 * h) =
        ∑ i ∈ I, z i + (a : ℂ) * h / 2 := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin N,
        shift h I z i ^ 2 / (2 * h) - z i ^ 2 / (2 * h) =
          if i ∈ I then z i + h / 2 else 0 := by
      intro i
      unfold shift
      split_ifs
      · field_simp [hh]
        ring
      · simp
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  have hcast : ((-k : ℤ) : ℂ) = -(k : ℂ) := Int.cast_neg k
  rw [hcast]
  linear_combination -(k : ℂ) * hdiff

end OMA.P_arxiv_1908_00806

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_00806.main := OMA.P_arxiv_1908_00806.solution
