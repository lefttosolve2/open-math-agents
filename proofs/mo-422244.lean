import OMAStatements.S_mo_422244
import Mathlib

-- Problem: mo-422244
-- Upstream: https://mathoverflow.net/questions/422244
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_422244

open OMA.S_mo_422244
open Filter

private noncomputable def phase (κ r : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ))

private noncomputable def rate (κ : ℝ) (t : ℂ) (r : ℝ) : ℂ :=
  Complex.I * (κ : ℂ) - t / (r : ℂ)

private lemma phase_deriv (κ r : ℝ) :
    HasDerivAt (phase κ) (phase κ r * (Complex.I * (κ : ℂ))) r := by
  unfold phase
  convert ((((hasDerivAt_id' r).const_mul κ).ofReal_comp).const_mul Complex.I).cexp using 1
  simp

private lemma phase_norm (κ r : ℝ) : ‖phase κ r‖ = 1 := by
  unfold phase
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma rate_deriv (κ : ℝ) (t : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (rate κ t) (t / (r : ℂ) ^ 2) r := by
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h := ((((hasDerivAt_id' r).ofReal_comp).inv hn).const_mul t).const_sub
    (Complex.I * (κ : ℂ))
  convert h using 1 <;> try rfl
  push_cast
  ring

private lemma green3_deriv (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (green3D κ) (green3D κ r * rate κ 1 r) r := by
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := ((hasDerivAt_id' r).ofReal_comp).const_mul (4 * (Real.pi : ℂ))
  have hd0 : 4 * (Real.pi : ℂ) * (r : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hp) hn
  have h := (phase_deriv κ r).div hd hd0
  convert h using 1 <;> try rfl
  simp only [green3D, rate, phase, Complex.ofReal_one, mul_one]
  field_simp

private lemma green2_deriv (κ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (green2DFar κ c) (green2DFar κ c r * rate κ (1 / 2) r) r := by
  have hs : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hr).ne'
  have hs2 : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = (r : ℂ) := by
    exact_mod_cast Real.sq_sqrt hr.le
  have h := ((phase_deriv κ r).const_mul c).div
    (Real.hasDerivAt_sqrt hr.ne').ofReal_comp hs
  convert h using 1 <;> try rfl
  simp only [green2DFar, rate, phase, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [← hs2]
  field_simp

private lemma second_deriv {f : ℝ → ℂ} {κ : ℝ} {t : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : HasDerivAt f (f r * rate κ t r) r) :
    HasDerivAt (fun x => f x * rate κ t x)
      (f r * (rate κ t r ^ 2 + t / (r : ℂ) ^ 2)) r := by
  convert hf.mul (rate_deriv κ t hr) using 1 <;> first | rfl | ring

private lemma radial_identity (κ : ℝ) (t : ℂ) {r : ℝ} (hr : 0 < r) :
    rate κ t r ^ 2 + t / (r : ℂ) ^ 2 + (2 * t / (r : ℂ)) * rate κ t r +
      ((κ ^ 2 : ℝ) : ℂ) = t * (1 - t) / (r : ℂ) ^ 2 := by
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  unfold rate
  field_simp
  ring_nf
  simp [Complex.I_sq]

private lemma inverse_limit (a : ℝ) :
    Tendsto (fun r : ℝ => a * r⁻¹) atTop (nhds 0) := by
  simpa only [mul_zero] using
    (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (nhds 0)).const_mul a

private lemma green3_flux (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    -(4 * (Real.pi : ℂ) * ((r ^ 2 : ℝ) : ℂ)) * (green3D κ r * rate κ 1 r) =
      phase κ r * (1 - Complex.I * (κ : ℂ) * (r : ℂ)) := by
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [green3D, rate, phase, Complex.ofReal_pow]
  field_simp
  ring

private lemma green3_radiation (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖(r : ℂ) * (green3D κ r * rate κ 1 r - Complex.I * (κ : ℂ) * green3D κ r)‖ =
      (4 * Real.pi)⁻¹ * r⁻¹ := by
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : (r : ℂ) * (green3D κ r * rate κ 1 r -
      Complex.I * (κ : ℂ) * green3D κ r) =
      -(phase κ r * (4 * (Real.pi : ℂ))⁻¹ * (r : ℂ)⁻¹) := by
    simp only [green3D, rate, phase]
    field_simp
    ring
  rw [he]
  simp [phase_norm, Complex.norm_real, abs_of_pos hr, abs_of_pos Real.pi_pos]

private lemma green2_radiation (κ ω : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ((Real.sqrt r : ℝ) : ℂ) *
      (green2DFar ω c r * rate ω (1 / 2) r -
        Complex.I * (κ : ℂ) * green2DFar ω c r) =
      c * phase ω r * (Complex.I * ((ω : ℂ) - (κ : ℂ)) - (1 / 2) / (r : ℂ)) := by
  have hs : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hr).ne'
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [green2DFar, rate, phase]
  field_simp
  ring

private lemma green2_out_norm (κ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖((Real.sqrt r : ℝ) : ℂ) *
      (green2DFar κ c r * rate κ (1 / 2) r -
        Complex.I * (κ : ℂ) * green2DFar κ c r)‖ = (‖c‖ / 2) * r⁻¹ := by
  rw [green2_radiation κ κ c hr]
  simp [phase_norm, Complex.norm_real, abs_of_pos hr, div_eq_mul_inv,
    mul_assoc]

private lemma green2_in_norm (κ : ℝ) (c : ℂ) {r : ℝ} (hk : 0 < κ) (hr : 0 < r) :
    κ * ‖c‖ ≤ ‖((Real.sqrt r : ℝ) : ℂ) *
      (green2DFar (-κ) c r * rate (-κ) (1 / 2) r -
        Complex.I * (κ : ℂ) * green2DFar (-κ) c r)‖ := by
  rw [green2_radiation κ (-κ) c hr]
  let z : ℂ := Complex.I * ((↑(-κ) : ℂ) - (κ : ℂ)) - (1 / 2) / (r : ℂ)
  change κ * ‖c‖ ≤ ‖c * phase (-κ) r * z‖
  have hz : z.im = -(2 * κ) := by
    simp [z, Complex.mul_im]
    ring
  have hkz : κ ≤ ‖z‖ := by
    have h := Complex.abs_im_le_norm z
    rw [hz, abs_neg, abs_of_pos (by positivity : 0 < 2 * κ)] at h
    linarith
  rw [norm_mul, norm_mul, phase_norm, mul_one, mul_comm κ]
  exact mul_le_mul_of_nonneg_left hkz (norm_nonneg c)

private lemma harmonic_bounds (m : ℕ) : 0 ≤ harmonicNum m ∧ harmonicNum m ≤ (m : ℝ) := by
  induction m with
  | zero => simp [harmonicNum]
  | succ m ih =>
      rw [harmonicNum, Nat.cast_succ]
      have h : (1 : ℝ) ≤ (m : ℝ) + 1 := by simp
      have hp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hd : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_iff₀ hp).2 (by rwa [one_mul])
      exact ⟨add_nonneg ih.1 (by positivity), add_le_add ih.2 hd⟩

private lemma bessel_bound (m : ℕ) : |besselJ0Coeff m| ≤ 1 / (4 : ℝ) ^ m := by
  induction m with
  | zero => norm_num [besselJ0Coeff]
  | succ m ih =>
      rw [besselJ0Coeff, abs_div, abs_neg, Nat.cast_succ,
        abs_of_nonneg (by positivity : 0 ≤ (4 : ℝ) * ((m : ℝ) + 1) ^ 2)]
      have hm : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m : ℝ)]
      calc
        _ ≤ |besselJ0Coeff m| / 4 := by
          apply div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
          linarith
        _ ≤ (1 / (4 : ℝ) ^ m) / 4 := by gcongr
        _ = _ := by rw [pow_succ, div_div]

private lemma neumann_bound (m : ℕ) : |neumannS0Coeff m| ≤ (m : ℝ) / (4 : ℝ) ^ m := by
  rw [neumannS0Coeff, abs_mul, abs_neg, abs_of_nonneg (harmonic_bounds m).1]
  calc
    _ ≤ (1 / (4 : ℝ) ^ m) * (m : ℝ) :=
      mul_le_mul (bessel_bound m) (harmonic_bounds m).2
        (harmonic_bounds m).1 (by positivity)
    _ = _ := by ring

private lemma bessel_recurrences (m : ℕ) :
    (((2 * m + 2 : ℕ) : ℝ) ^ 2 * besselJ0Coeff (m + 1) + besselJ0Coeff m = 0) ∧
    (((2 * m + 2 : ℕ) : ℝ) ^ 2 * neumannS0Coeff (m + 1) + neumannS0Coeff m +
      2 * ((2 * m + 2 : ℕ) : ℝ) * besselJ0Coeff (m + 1) = 0) := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  simp only [neumannS0Coeff, besselJ0Coeff, harmonicNum, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  constructor <;> field_simp <;> ring

private lemma laplace_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt green2DLaplace (-(1 / (2 * Real.pi * r))) r := by
  convert ((Real.hasDerivAt_log hr.ne').neg.div_const (2 * Real.pi)) using 1 <;> try rfl
  field_simp [Real.pi_ne_zero, hr.ne']

private lemma laplace_second {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => -(1 / (2 * Real.pi * x))) (1 / (2 * Real.pi * r ^ 2)) r := by
  have hn : (2 * Real.pi * r) ≠ 0 := by positivity
  have h := ((((hasDerivAt_id' r).const_mul (2 * Real.pi)).inv hn)).neg
  convert h using 1 <;> try rfl
  · funext x
    change -(1 / (2 * Real.pi * x)) = -((2 * Real.pi * x)⁻¹)
    rw [one_div]
  · field_simp [Real.pi_ne_zero, hr.ne']

private lemma hankel_deriv (κ γ r : ℝ) (hk : 0 < κ) (hr : 0 < r) :
    HasDerivAt (hankelLead2D κ γ) (-(1 / (2 * (Real.pi : ℂ) * (r : ℂ)))) r := by
  have hn : κ * r / 2 ≠ 0 := by positivity
  have hinner := ((hasDerivAt_id' r).const_mul κ).div_const 2
  have hlog := (Real.hasDerivAt_log hn).comp r hinner
  have hreal := ((hlog.add_const γ).const_mul (2 / Real.pi)).ofReal_comp
  have h := ((hreal.const_mul Complex.I).const_add (1 : ℂ)).const_mul (Complex.I / 4)
  convert h using 1 <;> try rfl
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hv : (2 / Real.pi) * ((κ * r / 2)⁻¹ * (κ * 1 / 2)) =
      2 / (Real.pi * r) := by
    field_simp [Real.pi_ne_zero, hk.ne', hr.ne']
  rw [hv]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

end OMA.Aux_mo_422244

open OMA.S_mo_422244 OMA.Aux_mo_422244
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_422244.main := by
  refine ⟨?_, ⟨⟨by norm_num, by norm_num⟩, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro κ
    refine ⟨fun r => green3D κ r * rate κ 1 r,
      fun r => green3D κ r * (rate κ 1 r ^ 2 + 1 / (r : ℂ) ^ 2), ?_, ?_, ?_⟩
    · intro r hr
      have hd := green3_deriv κ hr
      refine ⟨hd, second_deriv hr hd, ?_⟩
      have he := congrArg (green3D κ r * ·) (radial_identity κ 1 hr)
      simp only [mul_add, mul_one, sub_self, mul_zero, zero_div] at he
      linear_combination he
    · have hcont : Continuous fun r : ℝ =>
          phase κ r * (1 - Complex.I * (κ : ℂ) * (r : ℂ)) := by
        unfold phase
        fun_prop
      have h := hcont.continuousAt (x := (0 : ℝ)).tendsto
      have hv : phase κ 0 * (1 - Complex.I * (κ : ℂ) * ((0 : ℝ) : ℂ)) = 1 := by
        simp [phase]
      rw [hv] at h
      refine (tendsto_nhdsWithin_of_tendsto_nhds h).congr' ?_
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with r hr
      exact (green3_flux κ hr).symm
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (inverse_limit ((4 * Real.pi)⁻¹)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact (green3_radiation κ hr).symm
  · intro κ c hc
    refine ⟨fun r => green2DFar κ c r * rate κ (1 / 2) r,
      fun r => green2DFar κ c r * (rate κ (1 / 2) r ^ 2 + (1 / 2) / (r : ℂ) ^ 2), ?_⟩
    intro r hr
    have hd := green2_deriv κ c hr
    have he := congrArg (green2DFar κ c r * ·) (radial_identity κ (1 / 2) hr)
    norm_num only [show (2 : ℂ) * (1 / 2) = 1 by norm_num,
      show (1 / 2 : ℂ) * (1 - 1 / 2) = 1 / 4 by norm_num, Complex.ofReal_pow] at he
    rw [div_div] at he
    simp only [mul_add] at he
    have hres : green2DFar κ c r * (rate κ (1 / 2) r ^ 2 + (1 / 2) / (r : ℂ) ^ 2) +
        (1 / (r : ℂ)) * (green2DFar κ c r * rate κ (1 / 2) r) +
        ((κ ^ 2 : ℝ) : ℂ) * green2DFar κ c r =
        (1 / (4 * ((r ^ 2 : ℝ) : ℂ))) * green2DFar κ c r := by
      push_cast
      linear_combination he
    refine ⟨hd, second_deriv hr hd, hres, ?_⟩
    rw [hres]
    have hs : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hr).ne'
    have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hg : green2DFar κ c r ≠ 0 :=
      div_ne_zero (mul_ne_zero hc (Complex.exp_ne_zero _)) hs
    rw [Complex.ofReal_pow]
    exact mul_ne_zero (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))) hg
  · intro r hr
    refine ⟨laplace_deriv hr, laplace_second hr, ?_, ?_⟩
    · field_simp [Real.pi_ne_zero, hr.ne']
      ring
    · field_simp [Real.pi_ne_zero, hr.ne']
  · intro κ γ r hk hr
    refine ⟨_, hankel_deriv κ γ r hk hr, ?_⟩
    have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  · intro m
    exact ⟨(bessel_recurrences m).1, (bessel_recurrences m).2, bessel_bound m, neumann_bound m⟩
  · intro κ c hk
    refine ⟨fun r => green2DFar κ c r * rate κ (1 / 2) r,
      fun r => green2DFar (-κ) c r * rate (-κ) (1 / 2) r,
      fun r hr => ⟨green2_deriv κ c hr, green2_deriv (-κ) c hr⟩, ?_, ?_⟩
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (inverse_limit (‖c‖ / 2)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact (green2_out_norm κ c hr).symm
    · intro _
      exact ⟨1, zero_lt_one, fun r hr => green2_in_norm κ c hk (zero_lt_one.trans_le hr)⟩
