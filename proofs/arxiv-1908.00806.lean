import OMAStatements.S_arxiv_1908_00806
import Mathlib

open scoped BigOperators
open OMA.S_arxiv_1908_00806

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_00806.main := by
  intro N h hh a _ _ k f z
  simp only [differenceOp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hcard : I.card = a := (Finset.mem_powersetCard.mp hI).2
  have hexp : gaussianExponent h (shift h I z) =
      gaussianExponent h z + (∑ i ∈ I, z i) + (a : ℂ) * h / 2 := by
    simp only [gaussianExponent, shift]
    have hterm : ∀ i : Fin N,
        (z i + if i ∈ I then h else 0) ^ 2 / (2 * h) =
        z i ^ 2 / (2 * h) + if i ∈ I then (z i + h / 2) else 0 := by
      intro i
      split_ifs <;> field_simp <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  have hgauss : gaussian h (shift h I z) =
      gaussian h z * (∏ i ∈ I, Complex.exp (z i)) * Complex.exp ((a : ℂ) * h / 2) := by
    simp only [gaussian, hexp, Complex.exp_add, Complex.exp_sum]
  have hg_cancel : gaussian h z ^ (-k) * gaussian h z ^ k = 1 := by
    dsimp only [gaussian]
    rw [← zpow_add₀ (Complex.exp_ne_zero _), neg_add_cancel, zpow_zero]
  have hexp_cancel :
      Complex.exp (-(a : ℂ) * (k : ℂ) * h / 2) * Complex.exp ((a : ℂ) * h / 2) ^ k = 1 := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring
  rw [zpow_zero, one_mul, hgauss, mul_zpow, mul_zpow]
  calc
    (∏ i ∈ I, Complex.exp (z i)) ^ k * weight z I * f (shift h I z)
      = (Complex.exp (-(a : ℂ) * (k : ℂ) * h / 2) * Complex.exp ((a : ℂ) * h / 2) ^ k) *
        (gaussian h z ^ (-k) * gaussian h z ^ k) *
        ((∏ i ∈ I, Complex.exp (z i)) ^ k * weight z I * f (shift h I z)) := by
        rw [hexp_cancel, hg_cancel, one_mul, one_mul]
    _ = Complex.exp (-(a : ℂ) * (k : ℂ) * h / 2) * gaussian h z ^ (-k) *
        (weight z I *
          (gaussian h z ^ k * (∏ i ∈ I, Complex.exp (z i)) ^ k *
            Complex.exp ((a : ℂ) * h / 2) ^ k * f (shift h I z))) := by
        ring
