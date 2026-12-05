import OMAStatements.S_mo_296708
import Mathlib

-- Credit: @Oceanswave

/-!
# Certified Fourier Quadrature for the Mangoldt Exponential Sum

Proves both parts of `OMA.S_mo_296708.main`:
1. Residue-class folding identity: `ZMod.dft (coefficients X N) (-(j : ZMod N)) = expSum X (j / N)`.
2. Deterministic `O(1 / N)` Riemann-sum quadrature error bound on `[0, 1]` using the Lipschitz
   bound `‖expSum X t - expSum X s‖ ≤ slopeBound X * |t - s|`.
-/

namespace OMA.Whitepaper_Mo296708

open OMA.S_mo_296708 ArithmeticFunction

private lemma dft_fold (X N : ℕ) [NeZero N] (j : ℕ) :
    ZMod.dft (coefficients X N) (-(j : ZMod N)) = expSum X ((j : ℝ) / N) := by
  rw [ZMod.dft_apply]
  unfold coefficients expSum
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hcollapse :
      ∑ a : ZMod N, ZMod.stdAddChar (-(a * -(j : ZMod N))) *
          (if (n : ZMod N) = a then (↑(vonMangoldt n) : ℂ) else 0) =
        (↑(vonMangoldt n) : ℂ) * ZMod.stdAddChar (-((n : ZMod N) * -(j : ZMod N))) := by
    rw [Finset.sum_eq_single (n : ZMod N)]
    · simp [mul_comm]
    · intro a _ ha
      rw [if_neg ha.symm, mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [hcollapse]
  congr 1
  have hneg : -((n : ZMod N) * -(j : ZMod N)) = (((n * j : ℕ) : ℤ) : ZMod N) := by
    push_cast
    ring
  rw [hneg, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

private lemma norm_exp_I_mul_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)))
      (Complex.exp (Complex.I * (x : ℂ)) * Complex.I) x := by
    intro x
    have h1 : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) Complex.I x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul Complex.I
    exact h1.cexp
  have hcont : Continuous (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)) * Complex.I) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const
  have hftc : (∫ r in b..a, Complex.exp (Complex.I * (r : ℂ)) * Complex.I) =
      Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hcont.intervalIntegrable b a)
  rw [← hftc]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := a) (C := (1 : ℝ))
    (f := fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)) * Complex.I)
    (fun r _ => by
      rw [norm_mul, Complex.norm_I, mul_one, mul_comm, Complex.norm_exp_ofReal_mul_I])
  simpa [one_mul] using hbound

private lemma expSum_lipschitz (X : ℕ) (t s : ℝ) :
    ‖expSum X t - expSum X s‖ ≤ slopeBound X * |t - s| := by
  unfold expSum slopeBound
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp :
      ‖Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * s : ℝ) : ℂ))‖ ≤
      (2 * Real.pi * (n : ℝ)) * |t - s| := by
    refine (norm_exp_I_mul_sub_le (2 * Real.pi * (n : ℝ) * t) (2 * Real.pi * (n : ℝ) * s)).trans_eq ?_
    have hfac : 2 * Real.pi * (n : ℝ) * t - 2 * Real.pi * (n : ℝ) * s =
        (2 * Real.pi * (n : ℝ)) * (t - s) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
  calc
    |vonMangoldt n| *
        ‖Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * s : ℝ) : ℂ))‖
        ≤ |vonMangoldt n| * ((2 * Real.pi * (n : ℝ)) * |t - s|) :=
          mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
    _ = |vonMangoldt n| * (2 * Real.pi * (n : ℝ)) * |t - s| := by ring

private lemma norm_expSum_continuous (X : ℕ) : Continuous (fun t : ℝ => ‖expSum X t‖) := by
  refine Continuous.norm ?_
  unfold expSum
  refine continuous_finsetSum _ fun n _ => ?_
  exact continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))

private lemma quad_bound (X N : ℕ) [NeZero N] :
    |(∫ t in (0 : ℝ)..1, ‖expSum X t‖) -
      (∑ j ∈ Finset.range N, ‖expSum X ((j : ℝ) / N)‖) / N| ≤ slopeBound X / N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hcont : Continuous (fun t : ℝ => ‖expSum X t‖) := norm_expSum_continuous X
  have hsplit :
      (∫ t in (0 : ℝ)..1, ‖expSum X t‖) =
        ∑ j ∈ Finset.range N,
          ∫ t in ((j : ℝ) / N)..(((j + 1 : ℕ) : ℝ) / N), ‖expSum X t‖ := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (a := fun j : ℕ => (j : ℝ) / N)
      (f := fun t : ℝ => ‖expSum X t‖) (n := N)
      (fun j _ => hcont.intervalIntegrable _ _)
    rw [Nat.cast_zero, zero_div, div_self hNpos.ne'] at h
    exact h.symm
  have hrhs :
      (∑ j ∈ Finset.range N, ‖expSum X ((j : ℝ) / N)‖) / N =
        ∑ j ∈ Finset.range N,
          ∫ _t in ((j : ℝ) / N)..(((j + 1 : ℕ) : ℝ) / N), ‖expSum X ((j : ℝ) / N)‖ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : (((j + 1 : ℕ) : ℝ) / N) - ((j : ℝ) / N) = 1 / (N : ℝ) := by
      push_cast
      ring
    rw [hlen]
    ring
  rw [hsplit, hrhs, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range N,
      |(∫ t in ((j : ℝ) / N)..(((j + 1 : ℕ) : ℝ) / N), ‖expSum X t‖) -
        (∫ _t in ((j : ℝ) / N)..(((j + 1 : ℕ) : ℝ) / N), ‖expSum X ((j : ℝ) / N)‖)| ≤
      slopeBound X / (N : ℝ) ^ 2 := by
    intro j _
    rw [← intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const]
    have hab : (j : ℝ) / N ≤ ((j + 1 : ℕ) : ℝ) / N := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      exact_mod_cast Nat.le_succ j
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (j : ℝ) / N)
      (b := ((j + 1 : ℕ) : ℝ) / N) (C := slopeBound X / N) (f := fun t => ‖expSum X t‖ - ‖expSum X ((j : ℝ) / N)‖)
      (fun t ht => by
        rw [Set.uIoc_of_le hab] at ht
        rw [Real.norm_eq_abs]
        refine (abs_norm_sub_norm_le _ _).trans ((expSum_lipschitz X t ((j : ℝ) / N)).trans ?_)
        have hts : |t - (j : ℝ) / N| ≤ 1 / (N : ℝ) := by
          rw [abs_of_nonneg (by linarith [ht.1])]
          have hstep : (((j + 1 : ℕ) : ℝ) / N) - (j : ℝ) / N = 1 / (N : ℝ) := by
            push_cast; ring
          linarith [ht.2]
        have hsb : 0 ≤ slopeBound X := Finset.sum_nonneg fun n _ => by positivity
        calc
          slopeBound X * |t - (j : ℝ) / N| ≤ slopeBound X * (1 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hts hsb
          _ = slopeBound X / (N : ℝ) := by ring)
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans_eq ?_
    have hlen : |(((j + 1 : ℕ) : ℝ) / N) - (j : ℝ) / N| = 1 / (N : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      push_cast; ring
    rw [hlen]
    ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (N : ℝ) * (slopeBound X / (N : ℝ) ^ 2) = slopeBound X / (N : ℝ) := by
    field_simp [hNpos.ne']
  exact this.le

private lemma main_proof : type_of% @OMA.S_mo_296708.main := by
  intro X N _
  exact ⟨dft_fold X N, quad_bound X N⟩

end OMA.Whitepaper_Mo296708

theorem OMA.solution : type_of% @OMA.S_mo_296708.main :=
  OMA.Whitepaper_Mo296708.main_proof
