import OMAStatements.S_mo_151144

open OMA.S_mo_151144
open MeasureTheory
open scoped ContDiff

private lemma mo151144_deriv_translate {d : ℕ} (f : E d → ℝ)
    (hf : Differentiable ℝ f) (a x : E d) :
    fderiv ℝ (fun y => f (y + a)) x = fderiv ℝ f (x + a) := by
  have h := (hf (x + a)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a)
  simpa [Function.comp_def] using h.fderiv

theorem OMA.solution : type_of% @OMA.S_mo_151144.main := by
  intro d hd f hf hc hn
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  let p : ℝ := (2 * d : ℝ) / (d - 2)
  have hp : 0 < p := div_pos (by positivity) (sub_pos.mpr hd2)
  have hq : 0 < ((d : ℝ) - 2) / d := div_pos (sub_pos.mpr hd2) hd0
  have hcont : Continuous f := hf.continuous
  have hpc : Continuous (fun x => |f x| ^ p) :=
    hcont.abs.rpow_const (fun _ => Or.inr hp.le)
  have hps : HasCompactSupport (fun x => |f x| ^ p) := by
    apply hc.mono
    intro x hx hzero
    exact hx (by simp [hzero, Real.zero_rpow hp.ne'])
  have hpi : Integrable (fun x => |f x| ^ p) := hpc.integrable_of_hasCompactSupport hps
  have hex : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨x₀, hx₀⟩ := hex
  have hxp : 0 < |f x₀| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hx₀) _
  have hpos : 0 < ∫ x, |f x| ^ p := by
    rw [integral_pos_iff_support_of_nonneg_ae (μ := (volume : Measure (E d)))
      (Filter.Eventually.of_forall fun x =>
      Real.rpow_nonneg (abs_nonneg (f x)) _) hpi]
    exact hpc.isOpen_support.measure_pos (μ := volume) ⟨x₀, ne_of_gt hxp⟩
  refine ⟨Real.rpow_pos_of_pos hpos _, ?_⟩
  intro ε hε
  have h2c : Continuous (fun x => f x ^ 2) := hcont.pow 2
  have h2s : HasCompactSupport (fun x => f x ^ 2) := by
    apply hc.mono
    intro x hx hzero
    exact hx (by simp [hzero])
  have h2i : Integrable (fun x => f x ^ 2) := h2c.integrable_of_hasCompactSupport h2s
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E d)).mp hc.isBounded
  let M : ℝ := ∫ x, f x ^ 2
  have hM : 0 ≤ M := integral_nonneg (fun x => sq_nonneg (f x))
  let s : ℝ := M / ε + 1
  have hs : 1 ≤ s := le_add_of_nonneg_left (div_nonneg hM hε.le)
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hsmall : M / s < ε := by
    apply (div_lt_iff₀ hs0).2
    dsimp [s]
    rw [mul_add, mul_one, mul_comm ε, div_mul_cancel₀ _ hε.ne']
    linarith
  refine ⟨r + s, ?_⟩
  intro a ha
  have he : energy (fun x => f (x + a)) = energy f := by
    simp only [energy, mo151144_deriv_translate f (hf.differentiable (by simp)) a]
    exact integral_add_right_eq_self (fun x : E d => ‖fderiv ℝ f x‖ ^ 2) a
  have hb : sob (fun x => f (x + a)) = sob f := by
    unfold sob
    rw [integral_add_right_eq_self (fun x => |f x| ^ p) a]
  refine ⟨he, hb, ?_⟩
  have htrans : Integrable (fun x => f (x + a) ^ 2) := h2i.comp_add_right a
  have hdom (x : E d) : f (x + a) ^ 2 / ‖x‖ ^ 2 ≤ f (x + a) ^ 2 / s := by
    by_cases hz : f (x + a) = 0
    · simp [hz]
    have hxr : ‖x + a‖ ≤ r := by
      have hm := hr (subset_tsupport f (show x + a ∈ Function.support f from hz))
      simpa [Metric.mem_closedBall, dist_zero_right] using hm
    have htri : ‖a‖ ≤ ‖x + a‖ + ‖x‖ := by
      simpa [add_comm x a] using norm_sub_le (x + a) x
    have hxs : s ≤ ‖x‖ := by linarith
    have hxsq : s ≤ ‖x‖ ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ ‖x‖ - 1 by linarith) (norm_nonneg x)]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hs0 hxsq
  have hle : hardy (fun x => f (x + a)) ≤ ∫ x, f (x + a) ^ 2 / s := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun x => div_nonneg (sq_nonneg _) (sq_nonneg _))
    · simpa only [div_eq_mul_inv] using htrans.mul_const s⁻¹
    · exact Filter.Eventually.of_forall hdom
  calc
    hardy (fun x => f (x + a)) ≤ ∫ x, f (x + a) ^ 2 / s := hle
    _ = M / s := by
      simp only [div_eq_mul_inv, integral_mul_const, M]
      rw [integral_add_right_eq_self (fun x => f x ^ 2) a]
    _ < ε := hsmall
