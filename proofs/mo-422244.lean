import OMAStatements.S_mo_422244
import Mathlib
-- Credit: @pankajarm

namespace OMA.P422244
open OMA.S_mo_422244 Filter Topology

theorem ofReal_hd (r : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by
  simpa using (hasDerivAt_id r).ofReal_comp

theorem expI_hd (κ r : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * (Complex.I * κ)) r := by
  have h1 : HasDerivAt (fun x : ℝ => ((κ * x : ℝ) : ℂ)) (κ : ℂ) r := by
    simpa using ((hasDerivAt_id r).const_mul κ).ofReal_comp
  exact (h1.const_mul Complex.I).cexp

theorem sqrt_hd {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => ((Real.sqrt x : ℝ) : ℂ)) (1 / (2 * ((Real.sqrt r : ℝ) : ℂ))) r := by
  have := (Real.hasDerivAt_sqrt hr.ne').ofReal_comp
  convert this using 1
  push_cast; ring

theorem sqrt_sq_c {r : ℝ} (hr : 0 < r) : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = (r : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]

theorem sqrt_ne {r : ℝ} (hr : 0 < r) : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr hr).ne'

theorem norm_expI (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

noncomputable def dG (κ r : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * (Complex.I * κ * (r : ℂ) - 1) /
    (4 * (Real.pi : ℂ) * (r : ℂ) ^ 2)

noncomputable def d2G (κ r : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) *
    (2 - 2 * Complex.I * κ * (r : ℂ) - (κ : ℂ) ^ 2 * (r : ℂ) ^ 2) /
    (4 * (Real.pi : ℂ) * (r : ℂ) ^ 3)

theorem G_hd (κ : ℝ) {r : ℝ} (hr : 0 < r) : HasDerivAt (green3D κ) (dG κ r) r := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h := (expI_hd κ r).div ((ofReal_hd r).const_mul (4 * (Real.pi : ℂ)))
    (by simp [hr0, hpi])
  exact h.congr_deriv (by unfold dG; field_simp)

theorem dG_hd (κ : ℝ) {r : ℝ} (hr : 0 < r) : HasDerivAt (dG κ) (d2G κ r) r := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hP := ((ofReal_hd r).const_mul (Complex.I * κ)).sub_const 1
  have hQ := ((ofReal_hd r).pow 2).const_mul (4 * (Real.pi : ℂ))
  have h := ((expI_hd κ r).mul hP).div hQ (by simp [hr0, hpi])
  exact h.congr_deriv (by
    unfold d2G; simp only [Pi.mul_apply, Pi.pow_apply]; field_simp
    ring_nf; rw [Complex.I_sq]; ring)

theorem part3D (κ : ℝ) :
    ∃ (dG3 d2G3 : ℝ → ℂ),
        (∀ r : ℝ, 0 < r →
          HasDerivAt (green3D κ) (dG3 r) r ∧
          HasDerivAt dG3 (d2G3 r) r ∧
          d2G3 r + (2 / (r : ℂ)) * dG3 r + ((κ ^ 2 : ℝ) : ℂ) * green3D κ r = 0) ∧
        Filter.Tendsto (fun r : ℝ => -(4 * (Real.pi : ℂ) * ((r ^ 2 : ℝ) : ℂ)) * dG3 r)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
        Filter.Tendsto (fun r : ℝ => (r : ℂ) * (dG3 r - Complex.I * (κ : ℂ) * green3D κ r))
          Filter.atTop (nhds 0) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨dG κ, d2G κ, fun r hr => ⟨G_hd κ hr, dG_hd κ hr, ?_⟩, ?_, ?_⟩
  · have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    unfold d2G dG green3D
    push_cast
    field_simp
    ring_nf
  · have key : ∀ r : ℝ, 0 < r → -(4 * (Real.pi : ℂ) * ((r ^ 2 : ℝ) : ℂ)) * dG κ r =
        -(Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * (Complex.I * κ * (r : ℂ) - 1)) := by
      intro r hr
      have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      unfold dG; push_cast; field_simp
    have hc : Continuous (fun r : ℝ =>
        -(Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * (Complex.I * κ * (r : ℂ) - 1))) := by
      fun_prop
    have h0 := hc.tendsto 0
    have hv : -(Complex.exp (Complex.I * ((κ * (0 : ℝ) : ℝ) : ℂ)) *
        (Complex.I * κ * ((0 : ℝ) : ℂ) - 1)) = 1 := by simp
    rw [hv] at h0
    refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using (key r hr).symm
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hl : Tendsto (fun r : ℝ => 1 / (4 * Real.pi * r)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have key : (r : ℂ) * (dG κ r - Complex.I * (κ : ℂ) * green3D κ r) =
        Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * ((-(1 / (4 * Real.pi * r)) : ℝ) : ℂ) := by
      unfold dG green3D; push_cast; field_simp; ring
    rw [key, norm_mul, norm_expI, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity), one_mul]

noncomputable def dF (κ : ℝ) (c : ℂ) (r : ℝ) : ℂ :=
  c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * (Complex.I * κ - (2 * (r : ℂ))⁻¹) /
    ((Real.sqrt r : ℝ) : ℂ)

noncomputable def d2F (κ : ℝ) (c : ℂ) (r : ℝ) : ℂ :=
  c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) *
    ((Complex.I * κ - (2 * (r : ℂ))⁻¹) ^ 2 + (2 * (r : ℂ) ^ 2)⁻¹) / ((Real.sqrt r : ℝ) : ℂ)

theorem F_hd (κ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (green2DFar κ c) (dF κ c r) r := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs := sqrt_ne hr
  have hsq := sqrt_sq_c hr
  have h := ((expI_hd κ r).const_mul c).div (sqrt_hd hr) hs
  refine h.congr_deriv ?_
  unfold dF
  rw [← hsq]
  field_simp

theorem dF_hd (κ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (dF κ c) (d2F κ c r) r := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs := sqrt_ne hr
  have hsq := sqrt_sq_c hr
  have hP := (((ofReal_hd r).const_mul 2).inv (by simp [hr0])).const_sub (Complex.I * κ)
  have h := (((expI_hd κ r).const_mul c).mul hP).div (sqrt_hd hr) hs
  refine h.congr_deriv ?_
  unfold d2F
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [← hsq]
  field_simp
  ring_nf

theorem part2D (κ : ℝ) (c : ℂ) (hc : c ≠ 0) :
      ∃ (dF d2F : ℝ → ℂ),
        ∀ r : ℝ, 0 < r →
          HasDerivAt (green2DFar κ c) (dF r) r ∧
          HasDerivAt dF (d2F r) r ∧
          d2F r + (1 / (r : ℂ)) * dF r + ((κ ^ 2 : ℝ) : ℂ) * green2DFar κ c r =
            (1 / (4 * ((r ^ 2 : ℝ) : ℂ))) * green2DFar κ c r ∧
          d2F r + (1 / (r : ℂ)) * dF r + ((κ ^ 2 : ℝ) : ℂ) * green2DFar κ c r ≠ 0 := by
  refine ⟨dF κ c, d2F κ c, fun r hr => ?_⟩
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs := sqrt_ne hr
  have heq : d2F κ c r + (1 / (r : ℂ)) * dF κ c r + ((κ ^ 2 : ℝ) : ℂ) * green2DFar κ c r =
      (1 / (4 * ((r ^ 2 : ℝ) : ℂ))) * green2DFar κ c r := by
    unfold d2F dF green2DFar
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  refine ⟨F_hd κ c hr, dF_hd κ c hr, heq, ?_⟩
  rw [heq]
  unfold green2DFar
  have he := Complex.exp_ne_zero (Complex.I * ((κ * r : ℝ) : ℂ))
  push_cast
  field_simp
  simp [hc, hr0, (Real.sqrt_pos.mpr hr).ne']

theorem part_lap :
    (∀ r : ℝ, 0 < r →
        HasDerivAt green2DLaplace (-(1 / (2 * Real.pi * r))) r ∧
        HasDerivAt (fun x => -(1 / (2 * Real.pi * x))) (1 / (2 * Real.pi * r ^ 2)) r ∧
        (1 / (2 * Real.pi * r ^ 2)) + (1 / r) * (-(1 / (2 * Real.pi * r))) = 0 ∧
        -(2 * Real.pi * r) * (-(1 / (2 * Real.pi * r))) = 1) := by
  intro r hr
  have hpi := Real.pi_pos.ne'
  have hr0 := hr.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (Real.hasDerivAt_log hr0).neg.div_const (2 * Real.pi)
    exact h.congr_deriv (by field_simp)
  · have e : (fun x : ℝ => -(1 / (2 * Real.pi * x))) = fun x => -((2 * Real.pi * x)⁻¹) := by
      funext x; rw [one_div]
    rw [e]
    have h := (((hasDerivAt_id' r).const_mul (2 * Real.pi)).inv (by positivity)).neg
    exact h.congr_deriv (by field_simp)
  · field_simp; ring
  · field_simp

theorem part_hankel (κ γ r : ℝ) (hκ : 0 < κ) (hr : 0 < r) :
        ∃ dH : ℂ,
          HasDerivAt (hankelLead2D κ γ) dH r ∧
          -(2 * (Real.pi : ℂ) * (r : ℂ)) * dH = 1 := by
  have hpi := Real.pi_pos.ne'
  have hpic : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hin : κ * r / 2 ≠ 0 := by positivity
  have hk0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have h1 := ((((hasDerivAt_id' r).const_mul κ).div_const 2).log hin).add_const γ
  have h2 := ((h1.const_mul (2 / Real.pi)).ofReal_comp.const_mul Complex.I).const_add 1
  have h3 := h2.const_mul (Complex.I / 4)
  refine ⟨_, h3, ?_⟩
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem harm_bounds (m : ℕ) : 0 ≤ harmonicNum m ∧ harmonicNum m ≤ m := by
  induction m with
  | zero => simp [harmonicNum]
  | succ m ih =>
    simp only [harmonicNum]
    have h1 : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    have h2 : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    push_cast at h1 h2 ⊢
    constructor <;> linarith [ih.1, ih.2]

theorem bessel_bound (m : ℕ) : |besselJ0Coeff m| ≤ 1 / (4 : ℝ) ^ m := by
  induction m with
  | zero => simp [besselJ0Coeff]
  | succ m ih =>
    simp only [besselJ0Coeff]
    have hpos : (4 : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    rw [abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < 4 * ((m + 1 : ℕ) : ℝ) ^ 2 by positivity)]
    calc |besselJ0Coeff m| / (4 * ((m + 1 : ℕ) : ℝ) ^ 2) ≤ |besselJ0Coeff m| / 4 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hpos
      _ ≤ (1 / (4 : ℝ) ^ m) / 4 := by gcongr
      _ = 1 / (4 : ℝ) ^ (m + 1) := by rw [pow_succ]; field_simp

theorem part_bessel (m : ℕ) :
      (((2 * m + 2 : ℕ) : ℝ) ^ 2 * besselJ0Coeff (m + 1) + besselJ0Coeff m = 0) ∧
      (((2 * m + 2 : ℕ) : ℝ) ^ 2 * neumannS0Coeff (m + 1) + neumannS0Coeff m +
        2 * ((2 * m + 2 : ℕ) : ℝ) * besselJ0Coeff (m + 1) = 0) ∧
      |besselJ0Coeff m| ≤ 1 / (4 : ℝ) ^ m ∧
      |neumannS0Coeff m| ≤ (m : ℝ) / (4 : ℝ) ^ m := by
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  refine ⟨?_, ?_, bessel_bound m, ?_⟩
  · simp only [besselJ0Coeff]; push_cast; field_simp; ring
  · simp only [neumannS0Coeff, besselJ0Coeff, harmonicNum]; push_cast; field_simp; ring
  · unfold neumannS0Coeff
    have hb := harm_bounds m
    rw [abs_mul, abs_neg, abs_of_nonneg hb.1, div_eq_mul_inv, mul_comm (m : ℝ)]
    have := bessel_bound m
    rw [one_div] at this
    exact mul_le_mul this hb.2 hb.1 (by positivity)

theorem part_somm (κ : ℝ) (c : ℂ) (hκ : 0 < κ) :
      ∃ (dOut dIn : ℝ → ℂ),
        (∀ r : ℝ, 0 < r →
          HasDerivAt (green2DFar κ c) (dOut r) r ∧
          HasDerivAt (green2DFar (-κ) c) (dIn r) r) ∧
        Filter.Tendsto
          (fun r : ℝ => ((Real.sqrt r : ℝ) : ℂ) *
            (dOut r - Complex.I * (κ : ℂ) * green2DFar κ c r))
          Filter.atTop (nhds 0) ∧
        (c ≠ 0 → ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R ≤ r →
          κ * ‖c‖ ≤ ‖((Real.sqrt r : ℝ) : ℂ) *
            (dIn r - Complex.I * (κ : ℂ) * green2DFar (-κ) c r)‖) := by
  refine ⟨dF κ c, dF (-κ) c, fun r hr => ⟨F_hd κ c hr, F_hd (-κ) c hr⟩, ?_, ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hl : Tendsto (fun r : ℝ => ‖c‖ / (2 * r)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hs := sqrt_ne hr
    have key : ((Real.sqrt r : ℝ) : ℂ) * (dF κ c r - Complex.I * (κ : ℂ) * green2DFar κ c r) =
        c * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) * ((-(1 / (2 * r)) : ℝ) : ℂ) := by
      unfold dF green2DFar; push_cast; field_simp; ring
    rw [key, norm_mul, norm_mul, norm_expI, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity)]
    field_simp
  · intro _
    refine ⟨1, one_pos, fun r hr1 => ?_⟩
    have hr : 0 < r := lt_of_lt_of_le one_pos hr1
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hs := sqrt_ne hr
    have key : ((Real.sqrt r : ℝ) : ℂ) *
        (dF (-κ) c r - Complex.I * (κ : ℂ) * green2DFar (-κ) c r) =
        c * Complex.exp (Complex.I * (((-κ) * r : ℝ) : ℂ)) *
          (((-(2 * r)⁻¹ : ℝ) : ℂ) + ((-2 * κ : ℝ) : ℂ) * Complex.I) := by
      unfold dF green2DFar; push_cast; field_simp; ring
    rw [key, norm_mul, norm_mul, norm_expI, mul_one]
    have him := Complex.abs_im_le_norm (((-(2 * r)⁻¹ : ℝ) : ℂ) + ((-2 * κ : ℝ) : ℂ) * Complex.I)
    have hv : (((-(2 * r)⁻¹ : ℝ) : ℂ) + ((-2 * κ : ℝ) : ℂ) * Complex.I).im = -2 * κ := by simp
    rw [hv, abs_of_neg (by linarith)] at him
    have hc0 := norm_nonneg c
    nlinarith

theorem solve_all :
    (∀ (κ : ℝ),
      ∃ (dG3 d2G3 : ℝ → ℂ),
        (∀ r : ℝ, 0 < r →
          HasDerivAt (green3D κ) (dG3 r) r ∧
          HasDerivAt dG3 (d2G3 r) r ∧
          d2G3 r + (2 / (r : ℂ)) * dG3 r + ((κ ^ 2 : ℝ) : ℂ) * green3D κ r = 0) ∧
        Filter.Tendsto (fun r : ℝ => -(4 * (Real.pi : ℂ) * ((r ^ 2 : ℝ) : ℂ)) * dG3 r)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
        Filter.Tendsto (fun r : ℝ => (r : ℂ) * (dG3 r - Complex.I * (κ : ℂ) * green3D κ r))
          Filter.atTop (nhds 0)) ∧
    (((3 - 1 : ℝ) * (3 - 3) / 4 = 0 ∧ (2 - 1 : ℝ) * (2 - 3) / 4 = -(1 / 4 : ℝ)) ∧
     (∀ (κ : ℝ) (c : ℂ), c ≠ 0 →
      ∃ (dF d2F : ℝ → ℂ),
        ∀ r : ℝ, 0 < r →
          HasDerivAt (green2DFar κ c) (dF r) r ∧
          HasDerivAt dF (d2F r) r ∧
          d2F r + (1 / (r : ℂ)) * dF r + ((κ ^ 2 : ℝ) : ℂ) * green2DFar κ c r =
            (1 / (4 * ((r ^ 2 : ℝ) : ℂ))) * green2DFar κ c r ∧
          d2F r + (1 / (r : ℂ)) * dF r + ((κ ^ 2 : ℝ) : ℂ) * green2DFar κ c r ≠ 0)) ∧
    ((∀ r : ℝ, 0 < r →
        HasDerivAt green2DLaplace (-(1 / (2 * Real.pi * r))) r ∧
        HasDerivAt (fun x => -(1 / (2 * Real.pi * x))) (1 / (2 * Real.pi * r ^ 2)) r ∧
        (1 / (2 * Real.pi * r ^ 2)) + (1 / r) * (-(1 / (2 * Real.pi * r))) = 0 ∧
        -(2 * Real.pi * r) * (-(1 / (2 * Real.pi * r))) = 1) ∧
     (∀ (κ γ r : ℝ), 0 < κ → 0 < r →
        ∃ dH : ℂ,
          HasDerivAt (hankelLead2D κ γ) dH r ∧
          -(2 * (Real.pi : ℂ) * (r : ℂ)) * dH = 1)) ∧
    (∀ m : ℕ,
      (((2 * m + 2 : ℕ) : ℝ) ^ 2 * besselJ0Coeff (m + 1) + besselJ0Coeff m = 0) ∧
      (((2 * m + 2 : ℕ) : ℝ) ^ 2 * neumannS0Coeff (m + 1) + neumannS0Coeff m +
        2 * ((2 * m + 2 : ℕ) : ℝ) * besselJ0Coeff (m + 1) = 0) ∧
      |besselJ0Coeff m| ≤ 1 / (4 : ℝ) ^ m ∧
      |neumannS0Coeff m| ≤ (m : ℝ) / (4 : ℝ) ^ m) ∧
    (∀ (κ : ℝ) (c : ℂ), 0 < κ →
      ∃ (dOut dIn : ℝ → ℂ),
        (∀ r : ℝ, 0 < r →
          HasDerivAt (green2DFar κ c) (dOut r) r ∧
          HasDerivAt (green2DFar (-κ) c) (dIn r) r) ∧
        Filter.Tendsto
          (fun r : ℝ => ((Real.sqrt r : ℝ) : ℂ) *
            (dOut r - Complex.I * (κ : ℂ) * green2DFar κ c r))
          Filter.atTop (nhds 0) ∧
        (c ≠ 0 → ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R ≤ r →
          κ * ‖c‖ ≤ ‖((Real.sqrt r : ℝ) : ℂ) *
            (dIn r - Complex.I * (κ : ℂ) * green2DFar (-κ) c r)‖)) :=
  ⟨part3D, ⟨by norm_num, part2D⟩, ⟨part_lap, part_hankel⟩, part_bessel, part_somm⟩

end OMA.P422244

theorem OMA.solution : type_of% @OMA.S_mo_422244.main := OMA.P422244.solve_all
