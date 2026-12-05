import OMAStatements.S_mo_338042
open Filter
open scoped Topology
open OMA.S_mo_338042
namespace OMAAux_S_mo_338042
lemma rl (h : ℝ → ℂ) (hc : Continuous h) :
    Filter.Tendsto (fun n : ℕ => ‖fourierCoeffOn Real.two_pi_pos h (n : ℤ)‖) Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn hc.continuousOn
  have hm : MeasureTheory.MemLp h 2 (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    MeasureTheory.MemLp.of_bound hc.aestronglyMeasurable C
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hC x (Set.Ioc_subset_Icc_self hx))
  have hs := (hasSum_sq_fourierCoeffOn Real.two_pi_pos hm).summable
  have hn := (hs.comp_injective (i := fun n : ℕ => (n : ℤ)) Nat.cast_injective).tendsto_atTop_zero
  have := (Real.continuous_sqrt.tendsto 0).comp hn
  rw [Real.sqrt_zero] at this
  refine this.congr fun n => ?_
  simp only [Function.comp_apply]
  exact Real.sqrt_sq (norm_nonneg _)

lemma decay : ∀ (k : ℕ) (h : ℝ → ℂ), Function.Periodic h (2 * Real.pi) → ContDiff ℝ k h →
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ k * ‖fourierCoeffOn Real.two_pi_pos h (n : ℤ)‖) Filter.atTop (𝓝 0) := by
  intro k
  induction k with
  | zero =>
    intro h _ hc
    simp only [pow_zero, one_mul]
    exact rl h hc.continuous
  | succ k ih =>
    intro h hp hc
    have hc' : ContDiff ℝ ((k : WithTop ℕ∞) + 1) h := by exact_mod_cast hc
    obtain ⟨hd, -, hdc⟩ := contDiff_succ_iff_deriv.mp hc'
    have dp : Function.Periodic (deriv h) (2 * Real.pi) := by
      intro x
      have e : (fun y => h (y + 2 * Real.pi)) = h := funext hp
      have := deriv_comp_add_const h (2 * Real.pi) x
      rw [e] at this
      exact this.symm
    have lim := ih (deriv h) dp hdc
    refine lim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have n0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    have ibp := fourierCoeffOn_of_hasDerivAt Real.two_pi_pos (f := h) (f' := deriv h) n0
      (fun x _ => (hd x).hasDerivAt) (hdc.continuous.intervalIntegrable _ _)
    have per : h (2 * Real.pi) - h 0 = 0 := by
      have := hp 0
      rw [zero_add] at this
      rw [this, sub_self]
    rw [per, mul_zero, zero_sub] at ibp
    have nr : (0 : ℝ) < n := by exact_mod_cast hn
    have : ‖fourierCoeffOn Real.two_pi_pos h (n : ℤ)‖ =
        ‖fourierCoeffOn Real.two_pi_pos (deriv h) (n : ℤ)‖ / n := by
      rw [ibp, Complex.ofReal_zero, sub_zero]
      simp only [norm_mul, norm_div, norm_neg, norm_one, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        Int.cast_natCast, Complex.norm_natCast, Complex.norm_two, abs_of_pos Real.pi_pos, sub_zero,
        abs_of_pos Real.two_pi_pos, abs_two]
      field_simp
    rw [this, pow_succ]
    field_simp
theorem main_aux :
    ∀ (k : ℕ) (f g : ℝ → ℝ),
      Function.Periodic f (2 * Real.pi) → Function.Periodic g (2 * Real.pi) →
      ContDiff ℝ k f → ContDiff ℝ k g →
      Tendsto (fun n : ℕ => (n : ℝ) ^ k * ‖coeff (fun x => (f (g x) : ℂ)) n‖)
        atTop (𝓝 0)  := by
  intro k f g hf hg cf cg
  refine decay k (fun x => (f (g x) : ℂ)) (fun x => ?_) (Complex.ofRealCLM.contDiff.comp (cf.comp cg))
  show (f (g (x + 2 * Real.pi)) : ℂ) = f (g x)
  rw [hg x]
end OMAAux_S_mo_338042

theorem OMA.solution : type_of% @OMA.S_mo_338042.main := by exact @OMAAux_S_mo_338042.main_aux
