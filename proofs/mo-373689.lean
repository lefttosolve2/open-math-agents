import OMAStatements.S_mo_373689

open OMA.S_mo_373689

namespace OMA.S_mo_373689_Proof

private lemma sq_integral_abs_le (a b : ℝ) (hab : a ≤ b) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ t in a..b, |g t|) ^ 2 ≤ (b - a) * ∫ t in a..b, (g t) ^ 2 := by
  let L := b - a
  let I1 := ∫ t in a..b, |g t|
  have hnonneg : 0 ≤ ∫ t in a..b, (L * |g t| - I1) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have hcont_abs : Continuous fun t => |g t| := hg.abs
  have hcont_sq : Continuous fun t => (g t) ^ 2 := hg.pow 2
  have hint1 : IntervalIntegrable (fun t => L ^ 2 * (g t) ^ 2) MeasureTheory.volume a b :=
    (continuous_const.mul hcont_sq).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun t => 2 * L * I1 * |g t|) MeasureTheory.volume a b :=
    (continuous_const.mul hcont_abs).intervalIntegrable a b
  have hint3 : IntervalIntegrable (fun _ : ℝ => I1 ^ 2) MeasureTheory.volume a b :=
    continuous_const.intervalIntegrable a b
  have hexp : (fun t => (L * |g t| - I1) ^ 2) =
      (fun t => L ^ 2 * (g t) ^ 2 - 2 * L * I1 * |g t| + I1 ^ 2) := by
    ext t
    rw [← sq_abs (g t)]
    ring
  rw [hexp, intervalIntegral.integral_add (hint1.sub hint2) hint3,
    intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnonneg
  let I2 := ∫ t in a..b, (g t) ^ 2
  have hI1 : (∫ x in a..b, |g x|) = I1 := rfl
  have hI2 : (∫ x in a..b, (g x) ^ 2) = I2 := rfl
  have hL : b - a = L := rfl
  rw [hI1, hI2, hL] at hnonneg
  rcases eq_or_lt_of_le (sub_nonneg.mpr hab) with hL0 | hLpos
  · rw [← hL0]
    have hba : a = b := by linarith
    simp [hba]
  · have hmul : L ^ 2 * I2 - 2 * L * I1 * I1 + L * I1 ^ 2 = L * (L * I2 - I1 ^ 2) := by ring
    have hfac : 0 ≤ L * (L * I2 - I1 ^ 2) := by linarith
    have hres : 0 ≤ L * I2 - I1 ^ 2 := nonneg_of_mul_nonneg_right hfac hLpos
    exact sub_nonneg.mp hres

end OMA.S_mo_373689_Proof

/-- Proof of the explicit `S^1` Sobolev inequality `(f x)^2 ≤ (ℓ/2 + 2/ℓ) ∫_0^ℓ (f^2 + f'^2)`
for `ℓ`-periodic smooth functions via bidirectional FTC around `[x, x + ℓ]` and Cauchy-Schwarz. -/
theorem OMA.solution : type_of% @OMA.S_mo_373689.main := by
  intro ℓ hℓ f hf hper x
  have hf_diff : Differentiable ℝ f := hf.differentiable (by simp)
  have hf_cont : Continuous f := hf_diff.continuous
  have hf'_cont : Continuous (deriv f) := by
    have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
    have hderiv_eq : deriv f = fun y => fderiv ℝ f y 1 := by
      ext y
      rfl
    rw [hderiv_eq]
    exact hfd.continuous.clm_apply continuous_const
  have hper' : Function.Periodic (deriv f) ℓ := by
    intro y
    have h1 : HasDerivAt (fun s => f (s + ℓ)) (deriv f (y + ℓ) * 1) y :=
      (hf_diff (y + ℓ)).hasDerivAt.comp y ((hasDerivAt_id y).add_const ℓ)
    have h2 : (fun s => f (s + ℓ)) = f := funext hper
    rw [h2] at h1
    simpa [mul_one] using h1.deriv.symm
  let B : ℝ := ∫ s in (0 : ℝ)..ℓ, |deriv f s|
  have hB_shift : (∫ s in x..(x + ℓ), |deriv f s|) = B := by
    have hp : Function.Periodic (fun s => |deriv f s|) ℓ := fun s => by simp [hper' s]
    simpa [B] using hp.intervalIntegral_add_eq x 0
  have hpt : ∀ t ∈ Set.Icc x (x + ℓ), |f x| ≤ |f t| + (1 / 2 : ℝ) * B := by
    intro t ⟨hxt, htxl⟩
    have hleft : (∫ s in x..t, deriv f s) = f t - f x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (hf_diff s).hasDerivAt)
        (hf'_cont.intervalIntegrable x t)
    have hright : (∫ s in t..(x + ℓ), deriv f s) = f x - f t := by
      have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => (hf_diff s).hasDerivAt) (hf'_cont.intervalIntegrable t (x + ℓ))
      rwa [hper x] at hr
    have hid : 2 * f x =
        2 * f t + (∫ s in t..(x + ℓ), deriv f s) - (∫ s in x..t, deriv f s) := by
      rw [hleft, hright]
      ring
    have habs1 : |∫ s in t..(x + ℓ), deriv f s| ≤ ∫ s in t..(x + ℓ), |deriv f s| :=
      intervalIntegral.abs_integral_le_integral_abs htxl
    have habs2 : |∫ s in x..t, deriv f s| ≤ ∫ s in x..t, |deriv f s| :=
      intervalIntegral.abs_integral_le_integral_abs hxt
    have hsum : (∫ s in x..t, |deriv f s|) + (∫ s in t..(x + ℓ), |deriv f s|) =
        ∫ s in x..(x + ℓ), |deriv f s| :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf'_cont.abs.intervalIntegrable x t) (hf'_cont.abs.intervalIntegrable t (x + ℓ))
    have h2 : 2 * |f x| ≤ 2 * |f t| + B := by
      have htri : |2 * f x| ≤ |2 * f t| + |∫ s in t..(x + ℓ), deriv f s| +
          |∫ s in x..t, deriv f s| := by
        rw [hid]
        calc |2 * f t + (∫ s in t..(x + ℓ), deriv f s) - (∫ s in x..t, deriv f s)|
            ≤ |2 * f t + (∫ s in t..(x + ℓ), deriv f s)| + |∫ s in x..t, deriv f s| := abs_sub _ _
          _ ≤ (|2 * f t| + |∫ s in t..(x + ℓ), deriv f s|) + |∫ s in x..t, deriv f s| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ = |2 * f t| + |∫ s in t..(x + ℓ), deriv f s| + |∫ s in x..t, deriv f s| := by ring
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith [habs1, habs2, hsum, hB_shift]
    linarith
  have hint_const : IntervalIntegrable (fun _ : ℝ => |f x|) MeasureTheory.volume x (x + ℓ) :=
    continuous_const.intervalIntegrable x (x + ℓ)
  have hint_rhs : IntervalIntegrable (fun t => |f t| + (1 / 2 : ℝ) * B)
      MeasureTheory.volume x (x + ℓ) :=
    (hf_cont.abs.add continuous_const).intervalIntegrable x (x + ℓ)
  have hmono : (∫ _ in x..(x + ℓ), |f x|) ≤ ∫ t in x..(x + ℓ), (|f t| + (1 / 2 : ℝ) * B) :=
    intervalIntegral.integral_mono_on (by linarith) hint_const hint_rhs hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (hf_cont.abs.intervalIntegrable x (x + ℓ))
      (continuous_const.intervalIntegrable x (x + ℓ)),
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  let A : ℝ := ∫ t in (0 : ℝ)..ℓ, |f t|
  have hA_shift : (∫ t in x..(x + ℓ), |f t|) = A := by
    have hp : Function.Periodic (fun t => |f t|) ℓ := fun t => by simp [hper t]
    simpa [A] using hp.intervalIntegral_add_eq x 0
  have hlin : ℓ * |f x| ≤ A + (ℓ / 2) * B := by
    have hsub : x + ℓ - x = ℓ := by ring
    rw [hsub, hA_shift] at hmono
    linarith
  have hsq : (ℓ * |f x|) ^ 2 ≤ (A + (ℓ / 2) * B) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (le_of_lt hℓ) (abs_nonneg _)) hlin 2
  have hcs2 : (A + (ℓ / 2) * B) ^ 2 ≤ (1 + ℓ ^ 2 / 4) * (A ^ 2 + B ^ 2) := by
    nlinarith [sq_nonneg (ℓ / 2 * A - B)]
  have hA2 : A ^ 2 ≤ ℓ * ∫ t in (0 : ℝ)..ℓ, (f t) ^ 2 := by
    simpa [A, sub_zero] using OMA.S_mo_373689_Proof.sq_integral_abs_le 0 ℓ (le_of_lt hℓ) f hf_cont
  have hB2 : B ^ 2 ≤ ℓ * ∫ t in (0 : ℝ)..ℓ, (deriv f t) ^ 2 := by
    simpa [B, sub_zero] using
      OMA.S_mo_373689_Proof.sq_integral_abs_le 0 ℓ (le_of_lt hℓ) (deriv f) hf'_cont
  have hJ_nonneg : 0 ≤ ∫ t in (0 : ℝ)..ℓ, ((f t) ^ 2 + (deriv f t) ^ 2) :=
    intervalIntegral.integral_nonneg (le_of_lt hℓ) fun t _ => by positivity
  have hsumJ : (∫ t in (0 : ℝ)..ℓ, (f t) ^ 2) + (∫ t in (0 : ℝ)..ℓ, (deriv f t) ^ 2) =
      ∫ t in (0 : ℝ)..ℓ, ((f t) ^ 2 + (deriv f t) ^ 2) :=
    (intervalIntegral.integral_add ((hf_cont.pow 2).intervalIntegrable 0 ℓ)
      ((hf'_cont.pow 2).intervalIntegrable 0 ℓ)).symm
  have hcomb : ℓ ^ 2 * (f x) ^ 2 ≤
      ((1 + ℓ ^ 2 / 4) * ℓ) * ∫ t in (0 : ℝ)..ℓ, ((f t) ^ 2 + (deriv f t) ^ 2) := by
    have h14 : 0 ≤ 1 + ℓ ^ 2 / 4 := by positivity
    have hfx2 : (ℓ * |f x|) ^ 2 = ℓ ^ 2 * (f x) ^ 2 := by
      rw [mul_pow, sq_abs]
    rw [← hfx2]
    calc (ℓ * |f x|) ^ 2 ≤ (A + (ℓ / 2) * B) ^ 2 := hsq
      _ ≤ (1 + ℓ ^ 2 / 4) * (A ^ 2 + B ^ 2) := hcs2
      _ ≤ (1 + ℓ ^ 2 / 4) * (ℓ * ∫ t in (0 : ℝ)..ℓ, ((f t) ^ 2 + (deriv f t) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ h14
          rw [← hsumJ]
          nlinarith
      _ = ((1 + ℓ ^ 2 / 4) * ℓ) * ∫ t in (0 : ℝ)..ℓ, ((f t) ^ 2 + (deriv f t) ^ 2) := by ring
  have hcoef : (1 + ℓ ^ 2 / 4) * ℓ ≤ ℓ ^ 2 * (ℓ / 2 + 2 / ℓ) := by
    have hℓne : ℓ ≠ 0 := ne_of_gt hℓ
    have hrhs : ℓ ^ 2 * (ℓ / 2 + 2 / ℓ) = ℓ ^ 3 / 2 + 2 * ℓ := by
      field_simp
    rw [hrhs]
    nlinarith [sq_nonneg ℓ]
  have hfinal : ℓ ^ 2 * (f x) ^ 2 ≤
      ℓ ^ 2 * ((ℓ / 2 + 2 / ℓ) * ∫ t in (0 : ℝ)..ℓ, ((f t) ^ 2 + (deriv f t) ^ 2)) := by
    calc ℓ ^ 2 * (f x) ^ 2 ≤ ((1 + ℓ ^ 2 / 4) * ℓ) *
          ∫ t in (0 : ℝ)..ℓ, ((f t) ^ 2 + (deriv f t) ^ 2) := hcomb
      _ ≤ (ℓ ^ 2 * (ℓ / 2 + 2 / ℓ)) * ∫ t in (0 : ℝ)..ℓ, ((f t) ^ 2 + (deriv f t) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef hJ_nonneg
      _ = ℓ ^ 2 * ((ℓ / 2 + 2 / ℓ) * ∫ t in (0 : ℝ)..ℓ, ((f t) ^ 2 + (deriv f t) ^ 2)) := by ring
  exact le_of_mul_le_mul_left hfinal (sq_pos_of_pos hℓ)
