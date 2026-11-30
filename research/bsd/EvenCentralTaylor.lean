-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The reduced Taylor series at an even central zero

The local zero criterion for 234446.a1 uses the variable `w = z²`. For an
entire even function with a central zero, the normalized derivatives give
the coefficients of that reduced series without a separate power-series
representation hypothesis. The same formula applies to the completion of a
self-dual weight-two functional-equation pair whose kernel is real on
the positive axis and whose root number is `+1`.
-/

open MeasureTheory Set

namespace LeftToSolve.BSD

noncomputable section

/-- The Taylor coefficient at zero, normalized by the factorial. -/
def centralTaylorCoeff (F : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n F 0 / (n.factorial : ℂ)

private theorem centralTaylorCoeff_odd {F : ℂ → ℂ} (heven : Function.Even F) (n : ℕ) :
    centralTaylorCoeff F (2 * n + 1) = 0 := by
  have h := congrArg (fun G : ℂ → ℂ ↦ iteratedDeriv (2 * n + 1) G 0) (funext heven)
  have sign : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  simp only [iteratedDeriv_comp_neg, neg_zero, smul_eq_mul, sign] at h
  have hzero : iteratedDeriv (2 * n + 1) F 0 = 0 := by
    linear_combination (-1 / 2 : ℂ) * h
  simp [centralTaylorCoeff, hzero]

private theorem iteratedDeriv_real_of_real {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hreal : ∀ x : ℝ, (F (x : ℂ)).im = 0) (n : ℕ) (t : ℝ) :
    (iteratedDeriv n F (t : ℂ)).im = 0 := by
  induction n generalizing t with
  | zero => simpa using hreal t
  | succ n ih =>
    have hDiff : Differentiable ℂ (iteratedDeriv n F) :=
      ContDiff.differentiable_iteratedDeriv' n hF.contDiff
    have hD := (hDiff (t : ℂ)).hasDerivAt.comp_ofReal
    have hIm : HasDerivAt (fun x : ℝ ↦ (iteratedDeriv n F (x : ℂ)).im)
        (deriv (iteratedDeriv n F) (t : ℂ)).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hD
    have hG : (fun x : ℝ ↦ (iteratedDeriv n F (x : ℂ)).im) = 0 := funext ih
    have hd := hIm.deriv
    rw [hG] at hd
    simpa [iteratedDeriv_succ] using hd.symm

/-- A holomorphic function that is real on the real axis has real Taylor
coefficients at the center. -/
theorem centralTaylorCoeff_ofReal_re {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hreal : ∀ x : ℝ, (F (x : ℂ)).im = 0) (n : ℕ) :
    ((centralTaylorCoeff F n).re : ℂ) = centralTaylorCoeff F n := by
  have hIm : (centralTaylorCoeff F n).im = 0 := by
    have hd := iteratedDeriv_real_of_real hF hreal n 0
    simp only [Complex.ofReal_zero] at hd
    simp [centralTaylorCoeff, Complex.div_im, hd]
  exact Complex.ext (by simp) (by simp [hIm])

/-- At an even central zero, the entire function is its central factor
times a series in the squared displacement. -/
theorem evenEntire_eq_centralTaylorFactor {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (heven : Function.Even F) (hzero : F 0 = 0) (z : ℂ) :
    F z = z ^ 2 * (centralTaylorCoeff F 2 + centralTaylorCoeff F 4 * z ^ 2 +
      ∑' n : ℕ, centralTaylorCoeff F (2 * n + 6) * (z ^ 2) ^ (n + 2)) := by
  let a (n : ℕ) := centralTaylorCoeff F n * z ^ n
  let b (n : ℕ) := centralTaylorCoeff F (2 * n) * (z ^ 2) ^ n
  have hsum : HasSum a (F z) := by
    simpa only [a, centralTaylorCoeff, smul_eq_mul, sub_zero, div_eq_mul_inv,
      mul_assoc, mul_comm, mul_left_comm] using Complex.hasSum_taylorSeries_of_entire hF 0 z
  have hevenSummable : Summable (fun n : ℕ ↦ a (2 * n)) :=
    hsum.summable.comp_injective (fun _ _ h ↦ by omega)
  have hodd (n : ℕ) : a (2 * n + 1) = 0 := by
    simp [a, centralTaylorCoeff_odd heven n]
  have hsumOdd : Summable (fun n : ℕ ↦ a (2 * n + 1)) := by
    simp only [hodd, summable_zero]
  have hbEq (n : ℕ) : b n = a (2 * n) := by
    simp only [a, b, pow_mul]
  have hb : Summable b := hevenSummable.congr fun n ↦ (hbEq n).symm
  have hbSum : (∑' n : ℕ, b n) = F z := calc
    _ = (∑' n : ℕ, a (2 * n)) + ∑' n : ℕ, a (2 * n + 1) := by
      simp only [hbEq, hodd, tsum_zero, add_zero]
    _ = ∑' n : ℕ, a n := tsum_even_add_odd hevenSummable hsumOdd
    _ = F z := hsum.tsum_eq
  have hTail : (∑' n : ℕ, b (n + 3)) =
      z ^ 2 * ∑' n : ℕ, centralTaylorCoeff F (2 * n + 6) * (z ^ 2) ^ (n + 2) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [b, show 2 * (n + 3) = 2 * n + 6 by omega,
      show n + 3 = n + 2 + 1 by omega, pow_succ (z ^ 2) (n + 2)]
    ring
  have hLeading : centralTaylorCoeff F 0 = 0 := by simp [centralTaylorCoeff, hzero]
  calc
    F z = ∑' n : ℕ, b n := hbSum.symm
    _ = (∑ n ∈ Finset.range 3, b n) + ∑' n : ℕ, b (n + 3) :=
      (hb.sum_add_tsum_nat_add 3).symm
    _ = _ := by
      rw [hTail]
      norm_num [Finset.sum_range_succ, b, hLeading]
      ring

/-- The reduced series uses real Taylor coefficients when the function is
real along the real axis. -/
theorem evenEntire_eq_realCentralTaylorFactor {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (heven : Function.Even F) (hzero : F 0 = 0)
    (hreal : ∀ x : ℝ, (F (x : ℂ)).im = 0) (z : ℂ) :
    F z = z ^ 2 * (((centralTaylorCoeff F 2).re : ℂ) +
      ((centralTaylorCoeff F 4).re : ℂ) * z ^ 2 +
      ∑' n : ℕ, ((centralTaylorCoeff F (2 * n + 6)).re : ℂ) * (z ^ 2) ^ (n + 2)) := by
  simpa only [centralTaylorCoeff_ofReal_re hF hreal] using
    evenEntire_eq_centralTaylorFactor hF heven hzero z

/-- The centered completion inherits reality on the real axis from its
Mellin kernel. -/
theorem strongCompletion_real {P : WeakFEPair ℂ} (hP : IsStrongFEPair P)
    (hreal : ∀ t > 0, (P.f t).im = 0) (x : ℝ) : (P.Λ (1 + (x : ℂ))).im = 0 := by
  have hint := (hP.hasMellin (1 + (x : ℂ))).1
  simp only [MellinConvergent, add_sub_cancel_left, smul_eq_mul] at hint
  rw [hP.Λ_eq, mellin, add_sub_cancel_left]
  simp only [smul_eq_mul, ← RCLike.im_eq_complex_im, ← integral_im hint]
  rw [integral_congr_ae (g := fun _ : ℝ ↦ (0 : ℝ))]
  · exact integral_zero _ _
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
      with t ht
    rw [RCLike.im_eq_complex_im, ← Complex.ofReal_cpow ht.le]
    simp [Complex.mul_im, hreal t ht]

/-- The ordinary functional equation makes the centered completion even.
For real kernels with a known central zero, this gives the real reduced
Taylor series directly. -/
theorem strongEvenCompletion_eq_realCentralTaylorFactor {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hsign : P.ε = 1) (hself : P.g = P.f)
    (hzero : P.Λ 1 = 0) (hreal : ∀ t > 0, (P.f t).im = 0) (z : ℂ) :
    let F : ℂ → ℂ := fun w ↦ P.Λ (1 + w)
    F z = z ^ 2 * (((centralTaylorCoeff F 2).re : ℂ) +
      ((centralTaylorCoeff F 4).re : ℂ) * z ^ 2 +
      ∑' n : ℕ, ((centralTaylorCoeff F (2 * n + 6)).re : ℂ) * (z ^ 2) ^ (n + 2)) := by
  have hShift : Differentiable ℂ (fun w : ℂ ↦ 1 + w) := by fun_prop
  have hEven : Function.Even (fun w : ℂ ↦ P.Λ (1 + w)) := by
    intro w
    have h := P.functional_equation (1 + w)
    rw [hk, hsign, one_smul, hP.symm_Λ_eq, hself, ← hP.Λ_eq] at h
    push_cast at h
    convert h using 1
    ring_nf
  exact evenEntire_eq_realCentralTaylorFactor (hP.differentiable_Λ.comp hShift)
    hEven (by simpa using hzero) (strongCompletion_real hP hreal) z

end

end LeftToSolve.BSD
