import OMAStatements.S_mo_428881
import Mathlib

namespace Mo428881

open MeasureTheory Complex OMA.S_mo_428881

noncomputable def g (k : ℝ) (x : ℝ) : ℂ := cexp (-(x : ℂ) ^ 2 - I * k * x)

noncomputable def M (k : ℝ) (j : ℕ) : ℂ := ∫ x : ℝ, (x : ℂ) ^ j * g k x

lemma g_cont (k : ℝ) : Continuous (g k) := by
  unfold g
  fun_prop

lemma norm_g (k x : ℝ) : ‖g k x‖ = Real.exp (-1 * x ^ 2) := by
  unfold g
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two]

lemma int_pow (k : ℝ) (j : ℕ) : Integrable (fun x : ℝ => (x : ℂ) ^ j * g k x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (j : ℝ))
    (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
  refine h.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) ^ j).mul (g_cont k)).aestronglyMeasurable
  · rw [norm_mul, norm_g, norm_mul, Real.rpow_natCast, norm_pow]
    simp

lemma g_deriv (k x : ℝ) : HasDerivAt (g k) ((-2 * (x : ℂ) - I * k) * g k x) x := by
  have h : HasDerivAt (fun z : ℂ => cexp (-z ^ 2 - I * k * z))
      (cexp (-(x : ℂ) ^ 2 - I * k * x) * (-(2 * (x : ℂ)) - I * k)) (x : ℂ) := by
    apply HasDerivAt.cexp
    have h1 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * (x : ℂ)) (x : ℂ) := by
      simpa using hasDerivAt_pow 2 (x : ℂ)
    have h2 : HasDerivAt (fun z : ℂ => I * k * z) (I * k) (x : ℂ) := by
      simpa using (hasDerivAt_id (x : ℂ)).const_mul (I * (k : ℂ))
    exact h1.neg.sub h2
  have h3 := h.comp_ofReal
  unfold g
  convert h3 using 1
  ring

lemma pow_deriv (j : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ j) ((j : ℂ) * (x : ℂ) ^ (j - 1)) x := by
  have h := (hasDerivAt_pow j (x : ℂ)).comp_ofReal
  exact h

lemma ibp (k : ℝ) (j : ℕ) :
    2 * M k (j + 1) = (j : ℂ) * M k (j - 1) - I * k * M k j := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => (x : ℂ) ^ j) (u' := fun x : ℝ => (j : ℂ) * (x : ℂ) ^ (j - 1))
    (v := g k) (v' := fun x : ℝ => (-2 * (x : ℂ) - I * k) * g k x)
    (fun x _ => pow_deriv j x) (fun x _ => g_deriv k x) ?_ ?_ (int_pow k j)
  · have e1 : ∀ x : ℝ, (x : ℂ) ^ j * ((-2 * (x : ℂ) - I * k) * g k x)
        = -2 * ((x : ℂ) ^ (j + 1) * g k x) - I * k * ((x : ℂ) ^ j * g k x) := by
      intro x; ring
    have e2 : ∀ x : ℝ, (j : ℂ) * (x : ℂ) ^ (j - 1) * g k x
        = (j : ℂ) * ((x : ℂ) ^ (j - 1) * g k x) := by
      intro x; ring
    simp only [e1, e2] at h
    rw [integral_sub ((int_pow k (j + 1)).const_mul _) ((int_pow k j).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at h
    unfold M
    linear_combination -h
  · have e : (fun x : ℝ => (x : ℂ) ^ j) * (fun x : ℝ => (-2 * (x : ℂ) - I * k) * g k x)
        = fun x : ℝ => -2 * ((x : ℂ) ^ (j + 1) * g k x) - I * k * ((x : ℂ) ^ j * g k x) := by
      funext x; simp only [Pi.mul_apply]; ring
    rw [e]
    exact ((int_pow k (j + 1)).const_mul _).sub ((int_pow k j).const_mul _)
  · have e : (fun x : ℝ => (j : ℂ) * (x : ℂ) ^ (j - 1)) * g k
        = fun x : ℝ => (j : ℂ) * ((x : ℂ) ^ (j - 1) * g k x) := by
      funext x; simp only [Pi.mul_apply]; ring
    rw [e]
    exact (int_pow k (j - 1)).const_mul _

lemma H_deriv (n : ℕ) :
    Polynomial.derivative (H (n + 1)) = Polynomial.C (2 * ((n : ℂ) + 1)) * H n := by
  induction n with
  | zero =>
    simp [H]
    exact (map_ofNat Polynomial.C 2).symm
  | succ n ih =>
    have e : H (n + 2) = 2 * Polynomial.X * H (n + 1) - Polynomial.derivative (H (n + 1)) := rfl
    have e1 : H (n + 1) = 2 * Polynomial.X * H n - Polynomial.derivative (H n) := rfl
    rw [e, Polynomial.derivative_sub, ih]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.derivative_ofNat, ih]
    rw [e1]
    push_cast
    simp only [Polynomial.C_mul, Polynomial.C_add, Polynomial.C_1]
    rw [map_ofNat Polynomial.C 2]
    ring

lemma H_rec (n : ℕ) (u : ℂ) :
    (H (n + 2)).eval u = 2 * u * (H (n + 1)).eval u - 2 * ((n : ℂ) + 1) * (H n).eval u := by
  have e : H (n + 2) = 2 * Polynomial.X * H (n + 1) - Polynomial.derivative (H (n + 1)) := rfl
  rw [e, H_deriv]
  simp

lemma M_zero (k : ℝ) : M k 0 = (Real.sqrt Real.pi : ℂ) * cexp (-((k : ℂ) ^ 2) / 4) := by
  have h := fourierIntegral_gaussian (b := 1) (by simp) (-(k : ℂ))
  have e : (Real.sqrt Real.pi : ℂ) = ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    simp
  rw [e, ← show -(-(k : ℂ)) ^ 2 / (4 * 1) = -((k : ℂ) ^ 2) / 4 by ring, ← h]
  unfold M g
  congr 1
  funext x
  rw [← Complex.exp_add]
  ring_nf

lemma M_eq (k : ℝ) (j : ℕ) :
    M k j = (Real.sqrt Real.pi : ℂ) * ((I / 2) ^ j * (H j).eval (-(k : ℂ) / 2) *
        cexp (-((k : ℂ) ^ 2) / 4)) ∧
    M k (j + 1) = (Real.sqrt Real.pi : ℂ) * ((I / 2) ^ (j + 1) * (H (j + 1)).eval (-(k : ℂ) / 2) *
        cexp (-((k : ℂ) ^ 2) / 4)) := by
  induction j with
  | zero =>
    have h1 := ibp k 0
    have h0 := M_zero k
    refine ⟨by rw [h0]; simp [H], ?_⟩
    simp only [Nat.cast_zero, zero_mul, zero_sub, zero_add] at h1
    have : (H 1).eval (-(k : ℂ) / 2) = 2 * (-(k : ℂ) / 2) := by simp [H]
    rw [this]
    rw [h0] at h1
    linear_combination (1 / 2 : ℂ) * h1
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := ibp k (j + 1)
    rw [Nat.add_sub_cancel, ih.1, ih.2] at h1
    rw [H_rec]
    have hI : (I / 2) ^ (j + 1 + 1) = (I / 2) ^ j * (-1 / 4) := by
      rw [pow_add, pow_add, pow_one, mul_assoc]
      congr 1
      ring_nf
      simp
      norm_num
    have hI1 : (I / 2) ^ (j + 1) = (I / 2) ^ j * (I / 2) := by ring
    rw [hI]
    rw [hI1] at h1
    push_cast at h1
    linear_combination (1 / 2 : ℂ) * h1 + (-(Real.sqrt Real.pi : ℂ) * (I / 2) ^ j * cexp (-((k : ℂ) ^ 2) / 4) * k * (H (j + 1)).eval (-(k : ℂ) / 2) / 4) * I_sq

end Mo428881

open MeasureTheory Complex OMA.S_mo_428881 Mo428881

theorem OMA.solution : type_of% @OMA.S_mo_428881.main := by
  intro n m k
  have e : ∀ x : ℝ, psi n x * psi m x * cexp (-(I * (k : ℂ)) * x)
      = 1 / (D n * D m) * (∑ j ∈ (H n * H m).support,
          (H n * H m).coeff j * ((x : ℂ) ^ j * g k x)) := by
    intro x
    have hg : g k x = (Real.exp (-x ^ 2 / 2) : ℂ) * (Real.exp (-x ^ 2 / 2) : ℂ)
        * cexp (-(I * (k : ℂ)) * x) := by
      unfold g
      rw [← ofReal_mul, ← Real.exp_add, ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hs : ∑ j ∈ (H n * H m).support, (H n * H m).coeff j * ((x : ℂ) ^ j * g k x)
        = (H n * H m).eval (x : ℂ) * g k x := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intros
      ring
    rw [hs, Polynomial.eval_mul, hg]
    unfold psi
    ring
  simp only [e]
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => (int_pow k j).const_mul _)]
  simp only [integral_const_mul]
  rw [Polynomial.sum_def, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h := (M_eq k j).1
  unfold M at h
  rw [h]
  ring
