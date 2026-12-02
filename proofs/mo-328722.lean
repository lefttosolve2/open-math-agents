import OMAStatements.S_mo_328722
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_328722.main := by
  intro a b lam p hab hp
  have hK : ∫ y in Ioo a b, Real.exp (-y) = Real.exp (-a) - Real.exp (-b) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_comp_neg (fun y => Real.exp y), integral_exp]
  have hKpos : 0 < Real.exp (-a) - Real.exp (-b) := by
    have := Real.exp_lt_exp.2 (show -b < -a by linarith); linarith
  have hvol : volume.real (Ioo a b) = b - a := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  have hexpint : IntegrableOn (fun y => Real.exp (-y)) (Ioo a b) := by
    exact (Real.continuous_exp.comp continuous_neg).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have L : ∀ C : ℝ, ∫ y in Ioo a b, Real.exp (-y) * (1 + C * Real.exp y)
      = (Real.exp (-a) - Real.exp (-b)) + C * (b - a) := by
    intro C
    have : (fun y => Real.exp (-y) * (1 + C * Real.exp y)) = fun y => Real.exp (-y) + C := by
      funext y
      have : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
      linear_combination C * this
    rw [this, integral_add hexpint (integrableOn_const (by simp)), hK, setIntegral_const, hvol,
      smul_eq_mul]
    ring
  have hfac : ∀ (f : ℝ → ℝ) (x : ℝ), (∫ y in Ioo a b, Real.exp (x - y) * f y)
      = Real.exp x * ∫ y in Ioo a b, Real.exp (-y) * f y := by
    intro f x
    rw [← integral_const_mul]
    congr 1; funext y
    rw [sub_eq_add_neg, Real.exp_add]; ring
  constructor
  · rintro ⟨f, -, hf⟩ hlam
    set c := ∫ y in Ioo a b, Real.exp (-y) * f y with hc
    have hae : ∀ᵐ y ∂(volume.restrict (Ioo a b)),
        Real.exp (-y) * f y = Real.exp (-y) * (1 + lam * c * Real.exp y) := by
      filter_upwards [hf] with y hy
      rw [hfac] at hy
      congr 1; linear_combination hy
    have h1 : c = (Real.exp (-a) - Real.exp (-b)) + lam * c * (b - a) := by
      rw [← L, hc]; exact integral_congr_ae hae
    have h2 : lam * (b - a) = 1 := by
      rw [hlam]; field_simp [show b - a ≠ 0 by linarith]
    have : Real.exp (-a) - Real.exp (-b) = 0 := by linear_combination -h1 - c * h2
    linarith
  · intro hlam
    have hne : 1 - lam * (b - a) ≠ 0 := by
      intro h; apply hlam; field_simp [show b - a ≠ 0 by linarith]; linarith
    set c0 := (Real.exp (-a) - Real.exp (-b)) / (1 - lam * (b - a)) with hc0
    have hc0' : c0 = (Real.exp (-a) - Real.exp (-b)) + lam * c0 * (b - a) := by
      rw [hc0]; field_simp; ring
    refine ⟨fun x => 1 + lam * c0 * Real.exp x, ?_, ?_⟩
    · refine MemLp.of_bound (by fun_prop : Continuous fun x => 1 + lam * c0 * Real.exp x).aestronglyMeasurable
        (1 + |lam * c0| * Real.exp b) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
      intro x hx
      rw [Real.norm_eq_abs]
      calc |1 + lam * c0 * Real.exp x| ≤ |1| + |lam * c0 * Real.exp x| := abs_add_le _ _
        _ = 1 + |lam * c0| * Real.exp x := by
          rw [abs_one, abs_mul, abs_of_pos (Real.exp_pos x)]
        _ ≤ 1 + |lam * c0| * Real.exp b := by
          gcongr; exact hx.2.le
    · refine Filter.Eventually.of_forall (fun x => ?_)
      simp only
      rw [hfac, L]
      linear_combination lam * Real.exp x * hc0'
