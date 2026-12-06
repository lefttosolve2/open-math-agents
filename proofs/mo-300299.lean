import OMAStatements.S_mo_300299
import Mathlib

open Filter MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_300299.main := by
  intro lam α hα hαl t ht ⟨z, hz⟩
  have hlam : ∀ x : ℝ, 0 ≤ x → lam ≠ (x : ℂ) := by
    intro x hx h
    have : lam.arg = 0 := by rw [h]; exact Complex.arg_ofReal_of_nonneg hx
    rw [this] at hαl; simp at hαl; linarith
  have hlam0 : lam ≠ 0 := by simpa using hlam 0 le_rfl
  have hS : IsClosed (Complex.ofReal '' Set.Ici (0 : ℝ)) :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
  have hnot : lam ∉ Complex.ofReal '' Set.Ici (0 : ℝ) := by
    rintro ⟨x, hx, rfl⟩; exact hlam x hx rfl
  have hδ : 0 < Metric.infDist lam (Complex.ofReal '' Set.Ici (0 : ℝ)) :=
    (hS.notMem_iff_infDist_pos ⟨_, 0, Set.mem_Ici.mpr le_rfl, rfl⟩).mp hnot
  set δ := Metric.infDist lam (Complex.ofReal '' Set.Ici (0 : ℝ)) with hδdef
  have hden : ∀ s : ℝ, δ ≤ ‖(Real.exp s : ℂ) - lam‖ := by
    intro s
    have := Metric.infDist_le_dist_of_mem (x := lam) (Set.mem_image_of_mem Complex.ofReal (Set.mem_Ici.mpr (Real.exp_pos s).le))
    rw [dist_eq_norm, norm_sub_rev] at this
    exact this
  have hne : ∀ s : ℝ, (Real.exp s : ℂ) - lam ≠ 0 := fun s h => by
    have := hden s; rw [h] at this; simp at this; linarith
  set F2 : ℝ → ℂ := fun s => Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) * (Real.exp s : ℂ) /
    (lam * ((Real.exp s : ℂ) - lam)) with hF2
  set E : ℝ → ℂ := fun s => Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) with hE
  have hEc : Continuous E := by simp only [hE]; fun_prop
  have hF2c : Continuous F2 := by
    simp only [hF2]
    refine Continuous.div (by fun_prop) (by fun_prop) (fun s => mul_ne_zero hlam0 (hne s))
  have hdec : ∀ s, OMA.S_mo_300299.integrand lam t s = -(E s / lam) + F2 s := by
    intro s
    have := hne s
    simp only [OMA.S_mo_300299.integrand, hE, hF2]
    field_simp
    ring
  have hF2int : IntegrableOn F2 (Set.Iic 0) := by
    have hexp : IntegrableOn (fun s : ℝ => Real.exp s) (Set.Iic 0) := integrableOn_exp_Iic 0
    refine Integrable.mono' (hexp.mul_const (1 / (‖lam‖ * δ))) hF2c.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun s => ?_
    have hEn : ‖E s‖ = 1 := by
      simp only [hE]
      rw [Complex.norm_exp]; simp
    have h1 : ‖F2 s‖ = Real.exp s / (‖lam‖ * ‖(Real.exp s : ℂ) - lam‖) := by
      simp only [hF2, norm_div, norm_mul]
      rw [show ‖Complex.exp ((t : ℂ) * Complex.I * (s : ℂ))‖ = 1 from hEn]
      simp
    rw [h1]
    have hlp : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
    rw [div_le_iff₀ (mul_pos hlp (lt_of_lt_of_le hδ (hden s)))]
    have : δ ≤ ‖(Real.exp s : ℂ) - lam‖ := hden s
    calc Real.exp s = Real.exp s * (1 / (‖lam‖ * δ)) * (‖lam‖ * δ) := by field_simp
      _ ≤ Real.exp s * (1 / (‖lam‖ * δ)) * (‖lam‖ * ‖(Real.exp s : ℂ) - lam‖) := by
        gcongr
  have hH := intervalIntegral_tendsto_integral_Iic (a := fun a : ℝ => a) (μ := volume) 0 hF2int tendsto_id
  have hsplit : ∀ a : ℝ, ∫ s in a..0, OMA.S_mo_300299.integrand lam t s =
      -((∫ s in a..0, E s) / lam) + ∫ s in a..0, F2 s := by
    intro a
    simp_rw [hdec]
    rw [intervalIntegral.integral_add (by exact (hEc.div_const lam).neg.intervalIntegrable _ _)
      (hF2c.intervalIntegrable _ _), intervalIntegral.integral_neg, intervalIntegral.integral_div]
  have hP : Tendsto (fun a : ℝ => ∫ s in a..0, E s) atBot
      (𝓝 (-lam * (z - ∫ s in Set.Iic (0:ℝ), F2 s))) := by
    have h1 := hz.sub hH
    have h2 := h1.const_mul (-lam)
    refine h2.congr (fun a => ?_)
    rw [hsplit a]
    field_simp
    ring
  set w := -lam * (z - ∫ s in Set.Iic (0:ℝ), F2 s) with hw
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    have hE1 : ∀ a : ℝ, ∫ s in a..0, E s = ((-a : ℝ) : ℂ) := by
      intro a; simp [hE]
    have hn : Tendsto (fun a : ℝ => ‖∫ s in a..0, E s‖) atBot atTop := by
      simp_rw [hE1]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      refine tendsto_abs_atTop_atTop.comp tendsto_neg_atBot_atTop
    exact not_tendsto_atTop_of_tendsto_nhds hP.norm hn
  · have htne : (t : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hpos.ne') Complex.I_ne_zero
    have hint : ∀ a : ℝ, ∫ s in a..0, E s = (1 - E a) / ((t : ℂ) * Complex.I) := by
      intro a
      simp only [hE]
      rw [integral_exp_mul_complex htne]
      simp
    have hEt : Tendsto E atBot (𝓝 (1 - ((t : ℂ) * Complex.I) * w)) := by
      refine (tendsto_const_nhds.sub (hP.const_mul ((t : ℂ) * Complex.I))).congr (fun a => ?_)
      rw [hint a]
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      have hI := Complex.I_ne_zero
      field_simp
      ring
    set L := 1 - ((t : ℂ) * Complex.I) * w
    have hseq : ∀ c : ℝ, Tendsto (fun n : ℕ => -((2 * Real.pi * n + c) / t)) atTop atBot := by
      intro c
      refine tendsto_neg_atTop_atBot.comp ?_
      refine Tendsto.atTop_div_const hpos ?_
      exact tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
    have h1 : L = 1 := by
      refine tendsto_nhds_unique (hEt.comp (hseq 0)) ?_
      have : (E ∘ fun n : ℕ => -((2 * Real.pi * n + 0) / t)) = fun _ => 1 := by
        funext n
        simp only [Function.comp, hE]
        have : (t : ℂ) * Complex.I * ((-((2 * Real.pi * n + 0) / t) : ℝ) : ℂ) =
            -((n : ℂ) * (2 * Real.pi * Complex.I)) := by
          push_cast
          have : (t : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
          field_simp
          ring
        rw [this, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I]; simp
      rw [this]; exact tendsto_const_nhds
    have h2 : L = -1 := by
      refine tendsto_nhds_unique (hEt.comp (hseq Real.pi)) ?_
      have : (E ∘ fun n : ℕ => -((2 * Real.pi * n + Real.pi) / t)) = fun _ => -1 := by
        funext n
        simp only [Function.comp, hE]
        have : (t : ℂ) * Complex.I * ((-((2 * Real.pi * n + Real.pi) / t) : ℝ) : ℂ) =
            -((n : ℂ) * (2 * Real.pi * Complex.I)) - Real.pi * Complex.I := by
          push_cast
          have : (t : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
          field_simp
          ring
        rw [this, Complex.exp_sub, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I]
        simp [Complex.exp_pi_mul_I]
      rw [this]; exact tendsto_const_nhds
    have : (1 : ℂ) = -1 := h1.symm.trans h2
    norm_num at this
