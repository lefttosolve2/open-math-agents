import OMAStatements.S_arxiv_1908_00806
import Mathlib
open OMA.S_arxiv_1908_00806 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_00806.main := by
  intro N h hh a ha1 haN k f z
  unfold differenceOp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have hcard : I.card = a := (Finset.mem_powersetCard.1 hI).2
  have hprod : ∏ i ∈ I, Complex.exp (z i) = Complex.exp (∑ i ∈ I, z i) :=
    (Complex.exp_sum I z).symm
  have hexp : gaussianExponent h (shift h I z) =
      gaussianExponent h z + (∑ i ∈ I, z i + (a : ℂ) * h / 2) := by
    unfold gaussianExponent shift
    have e : ∀ i, (z i + if i ∈ I then h else 0) ^ 2 / (2 * h) =
        z i ^ 2 / (2 * h) + if i ∈ I then z i + h / 2 else 0 := by
      intro i
      split_ifs
      · field_simp; ring
      · simp
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    ring
  have hG : gaussian h (shift h I z) =
      gaussian h z * Complex.exp (∑ i ∈ I, z i + (a : ℂ) * h / 2) := by
    unfold gaussian; rw [hexp, Complex.exp_add]
  have hG0 : gaussian h z ≠ 0 := Complex.exp_ne_zero _
  beta_reduce
  rw [hG, hprod, mul_zpow, zpow_zero, one_mul]
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul]
  have hc : gaussian h z ^ (-k) * gaussian h z ^ k = 1 := by
    rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hG0)]
  have hE : Complex.exp (-(a : ℂ) * (k : ℂ) * h / 2) *
      Complex.exp ((k : ℂ) * (∑ i ∈ I, z i + (a : ℂ) * h / 2)) =
      Complex.exp ((k : ℂ) * ∑ i ∈ I, z i) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc Complex.exp ((k : ℂ) * ∑ i ∈ I, z i) * weight z I * f (shift h I z)
      = (Complex.exp (-(a : ℂ) * (k : ℂ) * h / 2) *
          Complex.exp ((k : ℂ) * (∑ i ∈ I, z i + (a : ℂ) * h / 2))) *
          (gaussian h z ^ (-k) * gaussian h z ^ k) * weight z I * f (shift h I z) := by
        rw [hE, hc, mul_one]
    _ = _ := by ring
