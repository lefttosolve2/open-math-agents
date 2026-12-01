import OMAStatements.S_mo_446414
import Mathlib

open MeasureTheory Filter Topology

theorem OMA.norm_exp_446414 (s x : ℝ) :
    ‖Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (s : ℂ) * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446414.main) := by
  intro H
  let S : Set (Fin 1 → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hSm : MeasurableSet S := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hSf : volume S ≠ ⊤ := by
    show volume (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) ≠ ⊤
    rw [volume_pi_pi]
    simp
  have hSb : ∀ ξ ∈ S, 0 ≤ ξ 0 ∧ ξ 0 ≤ 1 := by
    intro ξ hξ
    exact hξ 0 (Set.mem_univ _)
  let φ0 : (Fin 1 → ℝ) → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hφ0 : MemLp φ0 2 volume := memLp_indicator_const 2 hSm (1 : ℂ) (Or.inr hSf)
  let g : ℝ → (Fin 1 → ℝ) → ℂ := fun s ξ =>
    Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (s : ℂ) * (ξ 0 : ℂ)) * φ0 ξ
  have hg : ∀ s, MemLp (g s) 2 volume := by
    intro s
    refine hφ0.of_le ?_ (ae_of_all _ (fun ξ => ?_))
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hφ0.1
    · simp only [g, norm_mul, OMA.norm_exp_446414, one_mul, le_refl]
  let v0 : (Fin 1 → ℝ) → ℂ := fun ξ => Complex.I * (ξ 0 : ℂ) * φ0 ξ
  have hv0 : MemLp v0 2 volume := by
    refine hφ0.of_le ?_ (ae_of_all _ (fun ξ => ?_))
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hφ0.1
    · by_cases hξ : ξ ∈ S
      · have hb := hSb ξ hξ
        simp only [v0, φ0, Set.indicator_of_mem hξ, norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, norm_one, one_mul, mul_one]
        rw [abs_of_nonneg hb.1]
        exact hb.2
      · simp [v0, φ0, Set.indicator_of_notMem hξ]
  let φ : Lp ℂ 2 (volume : Measure (Fin 1 → ℝ)) := hφ0.toLp
  let u : ℝ → Lp ℂ 2 (volume : Measure (Fin 1 → ℝ)) := fun s => (hg s).toLp
  let v : Lp ℂ 2 (volume : Measure (Fin 1 → ℝ)) := hv0.toLp
  have h1 : ∀ s : ℝ, ∀ᵐ ξ ∂(volume : Measure (Fin 1 → ℝ)), u s ξ =
      Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (s : ℂ) * (ξ 0 : ℂ)) * φ ξ := by
    intro s
    filter_upwards [(hg s).coeFn_toLp, hφ0.coeFn_toLp] with ξ e1 e2
    simp only [u, φ, e1, e2, g]
  have key : ∀ h : ℝ, |h| ≤ 1 → ‖u (0 + h) - u 0 - h • v‖ ≤ h ^ 2 * ‖φ‖ := by
    intro h hh
    have hle : ‖u (0 + h) - u 0 - h • v‖ ≤ ‖(h ^ 2) • φ‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [Lp.coeFn_sub (u (0 + h) - u 0) (h • v), Lp.coeFn_sub (u (0 + h)) (u 0),
        Lp.coeFn_smul h v, Lp.coeFn_smul (h ^ 2) φ, (hg (0 + h)).coeFn_toLp, (hg 0).coeFn_toLp,
        hv0.coeFn_toLp, hφ0.coeFn_toLp] with ξ e1 e2 e3 e4 e5 e6 e7 e8
      rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, Pi.smul_apply, e4, Pi.smul_apply]
      simp only [u, v, φ] at e5 e6 e7 e8 ⊢
      rw [e5, e6, e7, e8]
      by_cases hξ : ξ ∈ S
      · have hb := hSb ξ hξ
        simp only [g, v0, φ0, Set.indicator_of_mem hξ, mul_one, zero_add, Complex.ofReal_zero,
          mul_zero, zero_mul, Complex.exp_zero, Complex.ofReal_one, one_mul, Complex.real_smul,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_one]
        have hz : ‖Complex.I * (h : ℂ) * (ξ 0 : ℂ)‖ ≤ 1 := by
          rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg hb.1]
          calc |h| * ξ 0 ≤ 1 * 1 := mul_le_mul hh hb.2 hb.1 zero_le_one
            _ = 1 := by ring
        have hE := Complex.norm_exp_sub_one_sub_id_le hz
        have heq : Complex.exp (Complex.I * (h : ℂ) * (ξ 0 : ℂ)) - 1 - (h : ℂ) * (Complex.I * (ξ 0 : ℂ))
            = Complex.exp (Complex.I * (h : ℂ) * (ξ 0 : ℂ)) - 1 - Complex.I * (h : ℂ) * (ξ 0 : ℂ) := by
          ring
        rw [heq]
        refine hE.trans ?_
        rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg hb.1, abs_of_nonneg (sq_nonneg h)]
        have : (|h| * ξ 0) ^ 2 ≤ |h| ^ 2 * 1 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (by nlinarith [hb.1, hb.2]) (sq_nonneg _)
        rw [sq_abs] at this
        linarith
      · simp [g, v0, φ0, Set.indicator_of_notMem hξ]
    refine hle.trans (le_of_eq ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
  have hd : HasDerivAt u v 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hpos : 0 < min 1 (c / (‖φ‖ + 1)) := lt_min one_pos (div_pos hc (by positivity))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hpos] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_min_iff] at hh
    refine (key h hh.1.le).trans ?_
    rw [Real.norm_eq_abs]
    have hφn : 0 ≤ ‖φ‖ := norm_nonneg _
    have e1 : |h| * (‖φ‖ + 1) ≤ c := by
      have := hh.2
      rw [lt_div_iff₀ (by positivity)] at this
      linarith
    have e2 : h ^ 2 = |h| * |h| := by rw [← sq_abs, sq]
    rw [e2]
    have habs : 0 ≤ |h| := abs_nonneg h
    nlinarith
  have hres := H 1 0 1 φ u v h1 hd
  have hbad : ∀ᵐ ξ ∂(volume : Measure (Fin 1 → ℝ)),
      ξ ∉ Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1) := by
    filter_upwards [hres, hv0.coeFn_toLp, hφ0.coeFn_toLp] with ξ e1 e2 e3
    intro hξ
    have hξ0 : ξ 0 ∈ Set.Ioo (0 : ℝ) 1 := hξ 0 (Set.mem_univ _)
    have hS : ξ ∈ S := fun i _ => by
      have := hξ i (Set.mem_univ _)
      exact ⟨this.1.le, this.2.le⟩
    simp only [v, φ] at e1 e2 e3
    rw [e2, e3] at e1
    simp only [v0, φ0, Set.indicator_of_mem hS, mul_one, Complex.ofReal_one] at e1
    have h2 : (2 : ℂ) * Complex.I * (ξ 0 : ℂ) = 0 := by linear_combination e1
    have h3 : (ξ 0 : ℂ) ≠ 0 := by exact_mod_cast hξ0.1.ne'
    have : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact mul_ne_zero this h3 h2
  rw [ae_iff] at hbad
  simp only [not_not, Set.setOf_mem_eq] at hbad
  rw [volume_pi_pi] at hbad
  simp at hbad
