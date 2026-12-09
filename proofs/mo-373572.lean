import OMAStatements.S_mo_373572

open scoped Manifold ContDiff
open MeasureTheory Set

namespace OMA.S_mo_373572

private noncomputable def family (p : ℝ × Circle) : ℝ :=
  ((p.2 : ℂ).re - 2 * p.1 ^ 2) ^ 3

private theorem family_analytic :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ω family := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ω (fun z : Circle => (z : ℂ)) :=
    contMDiff_coe_sphere (n := 1)
  have hr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ω Complex.re :=
    Complex.reCLM.contDiff.contMDiff
  have hcoord : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ω
      (fun p : ℝ × Circle => (p.2 : ℂ).re) :=
    hr.comp (hc.comp contMDiff_snd)
  have hparam : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ω
      (fun p : ℝ × Circle => p.1) :=
    contMDiff_fst
  exact (hcoord.sub (contMDiff_const.mul (hparam.pow 2))).pow 3

private theorem family_angle (t θ : ℝ) :
    family (t, Circle.exp θ) = (Real.cos θ - 2 * t ^ 2) ^ 3 := by
  simp [family, Complex.exp_ofReal_mul_I_re]

private theorem family_first (t : ℝ) :
    deriv (fun θ => family (t, Circle.exp θ)) =
      fun θ => -3 * (Real.cos θ - 2 * t ^ 2) ^ 2 * Real.sin θ := by
  funext θ
  simp only [family_angle]
  have hd := ((Real.hasDerivAt_cos θ).sub_const (2 * t ^ 2)).pow 3
  have hr := hd.deriv
  change deriv (fun u => (Real.cos u - 2 * t ^ 2) ^ 3) θ =
    (↑(3 : ℕ) : ℝ) * (Real.cos θ - 2 * t ^ 2) ^ (3 - 1) * -Real.sin θ at hr
  rw [hr]
  norm_num <;> ring

private theorem family_second (t θ : ℝ) :
    deriv (deriv (fun u => family (t, Circle.exp u))) θ =
      6 * (Real.cos θ - 2 * t ^ 2) * (Real.sin θ) ^ 2 -
        3 * (Real.cos θ - 2 * t ^ 2) ^ 2 * Real.cos θ := by
  rw [family_first]
  have hc := ((Real.hasDerivAt_cos θ).sub_const (2 * t ^ 2)).pow 2
  have hd := (hc.const_mul (-3)).mul (Real.hasDerivAt_sin θ)
  have hr := hd.deriv
  change deriv (fun u => -3 * (Real.cos u - 2 * t ^ 2) ^ 2 * Real.sin u) θ =
    -3 * ((↑(2 : ℕ) : ℝ) * (Real.cos θ - 2 * t ^ 2) ^ (2 - 1) * -Real.sin θ) *
      Real.sin θ + -3 * (Real.cos θ - 2 * t ^ 2) ^ 2 * Real.cos θ at hr
  rw [hr]
  norm_num <;> ring

private theorem family_nonconstant (t : ℝ) :
    ∃ x y : Circle, family (t, x) ≠ family (t, y) := by
  refine ⟨Circle.exp 0, Circle.exp Real.pi, ?_⟩
  rw [family_angle, family_angle, Real.cos_zero, Real.cos_pi]
  intro h
  nlinarith [sq_nonneg (2 * t ^ 2)]

private theorem family_morse_of_large (t : ℝ) (ht : 1 < 2 * t ^ 2) :
    MorseOnCircle (fun z => family (t, z)) := by
  intro θ hcrit
  rw [family_first] at hcrit
  have hd : Real.cos θ - 2 * t ^ 2 ≠ 0 := by
    linarith [Real.cos_le_one θ]
  have hfactor : -3 * (Real.cos θ - 2 * t ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hd)
  have hs : Real.sin θ = 0 := (mul_eq_zero.mp hcrit).resolve_left hfactor
  have hc : Real.cos θ ≠ 0 := by
    intro h
    simpa [hs, h] using Real.sin_sq_add_cos_sq θ
  rw [family_second]
  simp [hs, hc, hd]

private theorem family_degenerate_of_small (t : ℝ) (ht : 2 * t ^ 2 ≤ 1) :
    ¬ MorseOnCircle (fun z => family (t, z)) := by
  intro h
  let θ := Real.arccos (2 * t ^ 2)
  have hcos : Real.cos θ = 2 * t ^ 2 :=
    Real.cos_arccos (by nlinarith [sq_nonneg t]) ht
  have hcrit : deriv (fun u => family (t, Circle.exp u)) θ = 0 := by
    simp [family_first, hcos]
  have hsecond : deriv (deriv (fun u => family (t, Circle.exp u))) θ = 0 := by
    rw [family_second, hcos]
    ring
  exact h θ hcrit hsecond

end OMA.S_mo_373572

open OMA.S_mo_373572

theorem OMA.solution : type_of% @OMA.S_mo_373572.main := by
  refine ⟨family, family_analytic, fun t _ => family_nonconstant t,
    family_morse_of_large (-1) (by norm_num),
    family_morse_of_large 1 (by norm_num), ?_⟩
  intro hae
  have hbad : Ioo (-(1 / 2) : ℝ) (1 / 2) ⊆
      {t | ¬ MorseOnCircle (fun z => family (t, z))} := by
    rintro t ⟨hl, hu⟩
    apply family_degenerate_of_small
    have hmul : 0 < (t + 1 / 2) * (1 / 2 - t) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  have hnull : (volume.restrict (Icc (-1 : ℝ) 1)) (Ioo (-(1 / 2) : ℝ) (1 / 2)) = 0 :=
    measure_mono_null hbad (ae_iff.mp hae)
  have hsub : Ioo (-(1 / 2) : ℝ) (1 / 2) ⊆ Icc (-1) 1 := by
    rintro t ⟨hl, hu⟩
    exact ⟨by linarith, by linarith⟩
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo] at hnull
  norm_num at hnull
