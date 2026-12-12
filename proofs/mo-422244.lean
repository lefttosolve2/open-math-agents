import OMAStatements.S_mo_422244
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

open OMA.S_mo_422244 Filter Set
open scoped Topology

namespace OMA.Helmholtz

private noncomputable def wave (κ r : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ))

private noncomputable def first (κ : ℝ) (d : ℂ) (f : ℝ → ℂ) (r : ℝ) :=
  (Complex.I * (κ : ℂ) - d / (r : ℂ)) * f r

private noncomputable def second (κ : ℝ) (d : ℂ) (f : ℝ → ℂ) (r : ℝ) :=
  d / (r : ℂ)^2 * f r + (Complex.I * (κ : ℂ) - d / (r : ℂ)) * first κ d f r

private lemma waveD (κ r : ℝ) :
    HasDerivAt (wave κ) (wave κ r * (Complex.I * κ)) r := by
  simpa only [wave, mul_one] using! ((((hasDerivAt_id' r).const_mul κ).ofReal_comp).const_mul Complex.I).cexp

private lemma waveNorm (κ r : ℝ) : ‖wave κ r‖ = 1 := by
  unfold wave
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma castD (r : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by
  simpa using (hasDerivAt_id' r).ofReal_comp

private lemma derivFirst (κ : ℝ) (d : ℂ) (f : ℝ → ℂ) {r : ℝ} (hr : 0 < r)
    (h : HasDerivAt f (first κ d f r) r) :
    HasDerivAt (first κ d f) (second κ d f r) r := by
  have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hd : HasDerivAt (fun s : ℝ => Complex.I * (κ : ℂ) - d / (s : ℂ)) (d / (r : ℂ)^2) r := by
    simpa [Pi.div_def, neg_div] using
      (((hasDerivAt_const r d).div (castD r) h0).const_sub (Complex.I * (κ : ℂ)))
  exact hd.mul h

private lemma piC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

private lemma radial3 (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (green3D κ) (first κ 1 (green3D κ) r) r := by
  have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hp := piC
  have h := (waveD κ r).div ((castD r).const_mul (4 * (Real.pi : ℂ))) (by dsimp; exact mul_ne_zero (by exact mul_ne_zero (by norm_num) hp) h0)
  convert! h using 1
  unfold first green3D wave
  field_simp

private lemma radial2 (κ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (green2DFar κ c) (first κ (1/2) (green2DFar κ c) r) r := by
  have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hs : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hr)
  have sqr : (Real.sqrt r : ℂ) ^ 2 = r := by rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  have h := ((waveD κ r).const_mul c).div (Real.hasDerivAt_sqrt hr.ne').ofReal_comp hs
  convert! h using 1
  unfold first green2DFar wave
  push_cast
  field_simp
  rw [sqr]
  ring

private lemma residual (κ : ℝ) (d : ℂ) (f : ℝ → ℂ) {r : ℝ} (hr : 0 < r) :
    second κ d f r + (2 * d / (r : ℂ)) * first κ d f r + ((κ^2 : ℝ) : ℂ) * f r =
      (d - d^2) / (r : ℂ)^2 * f r := by
  have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  unfold second first
  rw [Complex.ofReal_pow]
  field_simp
  ring_nf
  simp [Complex.I_sq]

private lemma laplace {r : ℝ} (hr : 0 < r) :
    HasDerivAt green2DLaplace (-(1 / (2 * Real.pi * r))) r ∧
    HasDerivAt (fun x => -(1 / (2 * Real.pi * x))) (1 / (2 * Real.pi * r ^ 2)) r ∧
    (1 / (2 * Real.pi * r ^ 2)) + (1 / r) * (-(1 / (2 * Real.pi * r))) = 0 ∧
    -(2 * Real.pi * r) * (-(1 / (2 * Real.pi * r))) = 1 := by
  have hp := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert! (Real.hasDerivAt_log hr.ne').neg.div_const (2 * Real.pi) using 1
    field_simp
  · convert! ((hasDerivAt_const r (1 : ℝ)).div
      ((hasDerivAt_id' r).const_mul (2 * Real.pi)) (by dsimp; positivity)).neg using 1
    field_simp
    simp
  · field_simp
    ring
  · field_simp

private lemma hankel (κ γ r : ℝ) (hk : 0 < κ) (hr : 0 < r) :
    ∃ dH : ℂ, HasDerivAt (hankelLead2D κ γ) dH r ∧ -(2 * (Real.pi : ℂ) * (r : ℂ)) * dH = 1 := by
  have hd := ((((hasDerivAt_id' r).const_mul κ).div_const 2).log
    (by dsimp; positivity)).add_const γ
  have h := (((hd.const_mul (2 / Real.pi)).ofReal_comp.const_mul Complex.I).const_add
    (1 : ℂ)).const_mul (Complex.I / 4)
  refine ⟨_, h, ?_⟩
  have hk' : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hp := piC
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

private lemma coefficientBounds (m : ℕ) :
    |besselJ0Coeff m| ≤ 1 / (4 : ℝ) ^ m ∧ |harmonicNum m| ≤ (m : ℝ) := by
  induction m with
  | zero => simp [besselJ0Coeff, harmonicNum]
  | succ m ih =>
    have he : (1 : ℝ) ≤ ↑(m+1 : ℕ) := by norm_cast; omega
    have le : (1 : ℝ) ≤ (↑(m+1 : ℕ) : ℝ)^2 := one_le_pow₀ he
    constructor
    · rw [besselJ0Coeff, abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 4 * (↑(m+1 : ℕ) : ℝ)^2), pow_succ]
      calc
        _ ≤ (1 / (4:ℝ)^m) / 4 := div_le_div₀ (by positivity) ih.1 (by norm_num) (by linarith only [le])
        _ = _ := by ring
    · rw [harmonicNum, Nat.cast_succ]
      refine (abs_add_le _ _).trans (add_le_add ih.2 ?_)
      rw [abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by simp) (by positivity)

private lemma coefficients (m : ℕ) :
    (((2*m+2 : ℕ) : ℝ)^2 * besselJ0Coeff (m+1) + besselJ0Coeff m = 0) ∧
    (((2*m+2 : ℕ) : ℝ)^2 * neumannS0Coeff (m+1) + neumannS0Coeff m +
      2 * ((2*m+2 : ℕ) : ℝ) * besselJ0Coeff (m+1) = 0) ∧
    |besselJ0Coeff m| ≤ 1 / (4:ℝ)^m ∧ |neumannS0Coeff m| ≤ (m : ℝ)/(4:ℝ)^m := by
  obtain ⟨hb, hh⟩ := coefficientBounds m
  refine ⟨?_, ?_, hb, ?_⟩
  · rw [besselJ0Coeff]
    push_cast
    field_simp
    ring
  · simp only [neumannS0Coeff, besselJ0Coeff, harmonicNum]
    push_cast
    field_simp
    ring
  · rw [neumannS0Coeff, abs_mul, abs_neg]
    exact (mul_le_mul hb hh (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma decay (g : ℝ → ℂ) (c : ℝ)
    (h : ∀ r : ℝ, 0 < r → ‖g r‖ = c / r) :
    Tendsto g atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have t : Tendsto (fun r : ℝ => c / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact t.congr' ((eventually_gt_atTop 0).mono fun r hr => (h r hr).symm)

private lemma flux (κ : ℝ) :
    Tendsto (fun r : ℝ => -(4 * (Real.pi : ℂ) * ((r^2 : ℝ) : ℂ)) *
      first κ 1 (green3D κ) r) (𝓝[>] 0) (𝓝 1) := by
  let h := fun r : ℝ => wave κ r * (1 - Complex.I * (κ : ℂ) * r)
  have hc : Continuous h := by unfold h wave; fun_prop
  have ht : Tendsto h (𝓝[>] 0) (𝓝 1) := by
    have h0 : h 0 = 1 := by simp [h, wave]
    exact h0 ▸ (hc.continuousAt (x := 0)).continuousWithinAt
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < r from hr).ne'
  have hp := piC
  unfold h first green3D wave
  rw [Complex.ofReal_pow]
  field_simp
  ring

private lemma radiation3 (κ : ℝ) :
    Tendsto (fun r : ℝ => (r : ℂ) * (first κ 1 (green3D κ) r -
      Complex.I * (κ : ℂ) * green3D κ r)) atTop (𝓝 0) := by
  apply decay _ (1 / (4 * Real.pi))
  intro r hr
  have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  change ‖(r : ℂ) * _‖ = _
  have e : (r : ℂ) * (first κ 1 (green3D κ) r - Complex.I * (κ : ℂ) * green3D κ r) =
      -green3D κ r := by unfold first; field_simp; ring
  rw [e, norm_neg]
  change ‖wave κ r / (4 * (Real.pi : ℂ) * (r : ℂ))‖ = _
  rw [norm_div, waveNorm, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hr]
  norm_num
  ring

private lemma farEq (κ k : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    (Real.sqrt r : ℂ) * (first κ (1/2) (green2DFar κ c) r -
      Complex.I * (k : ℂ) * green2DFar κ c r) =
    (Complex.I * (κ : ℂ) - 1 / (2 * (r : ℂ)) - Complex.I * (k : ℂ)) * c * wave κ r := by
  have hs : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hr)
  have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  unfold first green2DFar wave
  field_simp

private lemma radiation2 (κ : ℝ) (c : ℂ) :
    Tendsto (fun r : ℝ => (Real.sqrt r : ℂ) * (first κ (1/2) (green2DFar κ c) r -
      Complex.I * (κ : ℂ) * green2DFar κ c r)) atTop (𝓝 0) := by
  apply decay _ (‖c‖ / 2)
  intro r hr
  rw [farEq _ _ _ hr, norm_mul, waveNorm, mul_one, norm_mul, sub_right_comm,
    sub_self, zero_sub, norm_neg, norm_div, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr]
  norm_num
  ring

private lemma incoming {κ : ℝ} (hk : 0 < κ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    κ * ‖c‖ ≤ ‖(Real.sqrt r : ℂ) * (first (-κ) (1/2) (green2DFar (-κ) c) r -
      Complex.I * (κ : ℂ) * green2DFar (-κ) c r)‖ := by
  rw [farEq _ _ _ hr, norm_mul, waveNorm, mul_one, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply le_trans _ (Complex.abs_im_le_norm _)
  rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_div]
  simp
  linarith [neg_le_abs (-κ - κ)]

end OMA.Helmholtz

open OMA.Helmholtz

theorem OMA.solution : type_of% @OMA.S_mo_422244.main := by
  refine ⟨?_, ⟨by norm_num, ?_⟩, ⟨fun _ hr => laplace hr, hankel⟩, coefficients, ?_⟩
  · intro κ
    refine ⟨first κ 1 (green3D κ), second κ 1 (green3D κ), ?_, flux κ, radiation3 κ⟩
    intro r hr
    have h := radial3 κ hr
    refine ⟨h, derivFirst _ _ _ hr h, ?_⟩
    simpa using residual κ 1 (green3D κ) hr
  · intro κ c hc
    refine ⟨first κ (1/2) (green2DFar κ c), second κ (1/2) (green2DFar κ c), ?_⟩
    intro r hr
    have h := radial2 κ c hr
    have e := residual κ (1/2) (green2DFar κ c) hr
    rw [show (2:ℂ) * (1/2) = 1 by norm_num,
      show ((1:ℂ)/2 - (1/2)^2) / (r:ℂ)^2 = 1 / (4 * ((r^2 : ℝ) : ℂ)) by
        rw [Complex.ofReal_pow]; ring] at e
    refine ⟨h, derivFirst _ _ _ hr h, e, ?_⟩
    rw [e]
    unfold green2DFar
    have h0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hs := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hr)
    rw [Complex.ofReal_pow]
    exact mul_ne_zero (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h0)))
      (div_ne_zero (mul_ne_zero hc (Complex.exp_ne_zero _)) hs)
  · intro κ c hk
    exact ⟨first κ (1/2) (green2DFar κ c), first (-κ) (1/2) (green2DFar (-κ) c),
      fun _ hr => ⟨radial2 _ _ hr, radial2 _ _ hr⟩, radiation2 κ c,
      fun _ => ⟨1, one_pos, fun _ hr => incoming hk c (zero_lt_one.trans_le hr)⟩⟩
