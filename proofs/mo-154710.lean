import OMAStatements.S_mo_154710

namespace OMA.X_mo_154710
open OMA.S_mo_154710 MeasureTheory Set
open scoped ENNReal

noncomputable def Ω : Set (ℝ × ℝ) := regionBetween (fun _ => 0) (fun x => Real.exp (-2 * x)) (Ioi 0)

theorem mem_Ω (p : ℝ × ℝ) : p ∈ Ω ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.2 < Real.exp (-2 * p.1) := by
  simp [Ω, regionBetween]

theorem Ω_meas : MeasurableSet Ω :=
  measurableSet_regionBetween measurable_const (by fun_prop) measurableSet_Ioi

theorem Ω_open : IsOpen Ω := by
  have : Ω = {p : ℝ × ℝ | 0 < p.1} ∩ {p | 0 < p.2} ∩ {p | p.2 < Real.exp (-2 * p.1)} := by
    ext p; rw [mem_Ω]; simp [and_assoc]
  rw [this]
  exact ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)).inter
    (isOpen_lt continuous_snd (by fun_prop))

theorem Ω_conn : IsConnected Ω := by
  have : Ω = (fun q : ℝ × ℝ => (q.1, q.2 * Real.exp (-2 * q.1))) '' (Ioi 0 ×ˢ Ioo 0 1) := by
    ext p
    rw [mem_Ω]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(p.1, p.2 / Real.exp (-2 * p.1)), ⟨h1, div_pos h2 (Real.exp_pos _), ?_⟩, ?_⟩
      · rw [div_lt_one (Real.exp_pos _)]; exact h3
      · ext
        · rfl
        · simp only; field_simp
    · rintro ⟨⟨x, s⟩, ⟨hx, hs0, hs1⟩, rfl⟩
      refine ⟨hx, mul_pos hs0 (Real.exp_pos _), ?_⟩
      simp only
      have := Real.exp_pos (-2 * x)
      nlinarith
  rw [this]
  exact (isConnected_Ioi.prod (isConnected_Ioo (by norm_num))).image _ (by fun_prop)

theorem Ω_finite : volume Ω < ∞ := by
  rw [Measure.volume_eq_prod, Ω, volume_regionBetween_eq_integral integrableOn_zero
    (by
      have := integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0
      simpa using this)
    measurableSet_Ioi (fun x _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_lt_top

noncomputable def u (p : ℝ × ℝ) : ℝ := p.2 * Real.exp p.1

theorem u_bound (p : ℝ × ℝ) (hp : p ∈ Ω) : ‖u p‖ ≤ 1 := by
  rw [mem_Ω] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  rw [Real.norm_eq_abs]
  show |p.2 * Real.exp p.1| ≤ 1
  rw [abs_of_pos (mul_pos h2 (Real.exp_pos _))]
  have e1 : Real.exp (-2 * p.1) * Real.exp p.1 = Real.exp (-p.1) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-p.1) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  calc p.2 * Real.exp p.1
      ≤ Real.exp (-2 * p.1) * Real.exp p.1 := by gcongr
    _ ≤ 1 := by rw [e1]; exact e2

theorem lap (p : ℝ × ℝ) :
    iteratedDeriv 2 (fun t : ℝ => u (t, p.2)) p.1 + iteratedDeriv 2 (fun t : ℝ => u (p.1, t)) p.2 = u p := by
  have d1 : deriv (fun t : ℝ => p.2 * Real.exp t) = fun t => p.2 * Real.exp t := by
    funext t; simp
  have d2 : deriv (fun t : ℝ => t * Real.exp p.1) = fun _ => Real.exp p.1 := by
    funext t; simp
  simp only [u, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero]
  rw [d1, d1, d2]
  simp

theorem mixed (p : ℝ × ℝ) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => u (s, t)) p.1) p.2 = Real.exp p.1 := by
  have d1 : ∀ t : ℝ, deriv (fun s : ℝ => t * Real.exp s) p.1 = t * Real.exp p.1 := by
    intro t; simp
  simp only [u, d1]
  simp

theorem X_main : type_of% @OMA.S_mo_154710.main := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 Ω_finite.ne
  have hu_meas : Measurable u := by unfold u; fun_prop
  have hLp : MemLp u 2 (volume.restrict Ω) :=
    MemLp.of_bound hu_meas.aestronglyMeasurable 1 ((ae_restrict_iff' Ω_meas).2 (ae_of_all _ u_bound))
  refine ⟨Ω, u, Ω_open, Ω_conn, ?_, hLp, ?_, ?_⟩
  · unfold u
    exact contDiff_snd.mul (Real.contDiff_exp.comp contDiff_fst)
  · have : (fun p : ℝ × ℝ => iteratedDeriv 2 (fun t : ℝ => u (t, p.2)) p.1 +
        iteratedDeriv 2 (fun t : ℝ => u (p.1, t)) p.2) = u := funext lap
    rw [this]; exact hLp
  · intro h
    have hfun : (fun p : ℝ × ℝ => deriv (fun t : ℝ => deriv (fun s : ℝ => u (s, t)) p.1) p.2) =
        fun p => Real.exp p.1 := funext mixed
    rw [hfun] at h
    have hint := h.integrable_sq
    have hfin := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun p => sq_nonneg _))] at hfin
    -- compute the lintegral
    have hcalc : ∫⁻ p in Ω, ENNReal.ofReal (Real.exp p.1 ^ 2) = ∞ := by
      rw [← lintegral_indicator Ω_meas, Measure.volume_eq_prod,
        lintegral_prod _ ((Measurable.indicator (by fun_prop) Ω_meas).aemeasurable)]
      have inner : ∀ x : ℝ, ∫⁻ y, Ω.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp p.1 ^ 2)) (x, y) =
          (Ioi (0 : ℝ)).indicator (fun _ => 1) x := by
        intro x
        by_cases hx : 0 < x
        · have e : ∀ y, Ω.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp p.1 ^ 2)) (x, y) =
              (Ioo 0 (Real.exp (-2 * x))).indicator (fun _ => ENNReal.ofReal (Real.exp x ^ 2)) y := by
            intro y
            by_cases hy : y ∈ Ioo 0 (Real.exp (-2 * x))
            · rw [indicator_of_mem hy, indicator_of_mem]
              rw [mem_Ω]; exact ⟨hx, hy.1, hy.2⟩
            · rw [indicator_of_notMem hy, indicator_of_notMem]
              rw [mem_Ω]; rintro ⟨_, h2, h3⟩; exact hy ⟨h2, h3⟩
          simp_rw [e]
          rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, indicator_of_mem (show x ∈ Ioi 0 from hx),
            ← ENNReal.ofReal_mul (sq_nonneg _)]
          have : Real.exp x ^ 2 * (Real.exp (-2 * x) - 0) = 1 := by
            rw [sub_zero, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; simp
          rw [this, ENNReal.ofReal_one]
        · have e : ∀ y, Ω.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp p.1 ^ 2)) (x, y) = 0 := by
            intro y; apply indicator_of_notMem; rw [mem_Ω]; rintro ⟨h1, _⟩; exact hx h1
          simp_rw [e]
          rw [lintegral_zero, indicator_of_notMem (show x ∉ Ioi 0 from hx)]
      simp_rw [inner]
      rw [lintegral_indicator_const measurableSet_Ioi, Real.volume_Ioi, one_mul]
    rw [hcalc] at hfin
    exact (lt_irrefl _ hfin)

end OMA.X_mo_154710

theorem OMA.solution : type_of% @OMA.S_mo_154710.main := OMA.X_mo_154710.X_main
