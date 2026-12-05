import OMAStatements.S_mo_211201

/-!
# Proof of `mo-211201`: Equidistribution of circles on `ℝ² / ℤ²`

We prove `OMA.S_mo_211201.main` via Fourier analysis and Stone–Weierstrass on
`T2 = AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`:
1. Define complex averages `circleAvgC` and `torusAvgC` and characters
   `trigChar m n p = fourier m p.1 * fourier n p.2`.
2. Show the span `trigSubalg` of `{trigChar m n | (m, n) : ℤ × ℤ}` is a
   point-separating `StarSubalgebra` of `C(T2, ℂ)`, hence dense by Stone–Weierstrass.
3. Prove the oscillatory integral bound `∫₀^{2π} exp (i λ cos θ) dθ → 0` as `λ → ∞`
   by splitting `[0, π]` into `[0, δ] ∪ [δ, π - δ] ∪ [π - δ, π]` and integrating by
   parts on `[δ, π - δ]`.
4. Rotate `(m, n) ≠ (0, 0)` into polar coordinates to reduce `circleAvgC x₀ R (trigChar m n)`
   to the cosine oscillatory integral (`→ 0`), matching `torusAvgC (trigChar m n) = 0`.
5. Conclude by linearity on `trigSubalg`, uniform `ε/3` approximation, and `.re`.
-/

namespace OMA.S_mo_211201

open MeasureTheory Filter Set Complex
open scoped Topology

noncomputable def circleAvgC (x₀ : ℝ × ℝ) (R : ℝ) (f : C(T2, ℂ)) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (projT2 (x₀.1 + R * Real.cos θ, x₀.2 + R * Real.sin θ))

noncomputable def torusAvgC (f : C(T2, ℂ)) : ℂ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (projT2 (x, y))

noncomputable def liftC (f : C(T2, ℝ)) : C(T2, ℂ) where
  toFun p := (f p : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp f.continuous

lemma circleAvgC_liftC (x₀ : ℝ × ℝ) (R : ℝ) (f : C(T2, ℝ)) :
    circleAvgC x₀ R (liftC f) = (circleAvg x₀ R f : ℂ) := by
  unfold circleAvgC circleAvg liftC
  simp only [ContinuousMap.coe_mk]
  have hi : IntervalIntegrable
      (fun θ => f (projT2 (x₀.1 + R * Real.cos θ, x₀.2 + R * Real.sin θ))) volume 0 (2 * Real.pi) := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine f.continuous.comp ?_
    refine (continuous_quotient_mk'.comp ?_).prodMk (continuous_quotient_mk'.comp ?_)
    · exact continuous_const.add (continuous_const.mul Real.continuous_cos)
    · exact continuous_const.add (continuous_const.mul Real.continuous_sin)
  have hcomm :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (f (projT2 (x₀.1 + R * Real.cos θ, x₀.2 + R * Real.sin θ)) : ℂ)) =
      ((∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (projT2 (x₀.1 + R * Real.cos θ, x₀.2 + R * Real.sin θ)) : ℝ) : ℂ) := by
    simpa using ContinuousLinearMap.intervalIntegral_comp_comm Complex.ofRealCLM hi
  rw [hcomm]
  simp [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]

lemma torusAvgC_liftC (f : C(T2, ℝ)) :
    torusAvgC (liftC f) = (torusAvg f : ℂ) := by
  unfold torusAvgC torusAvg liftC
  simp only [ContinuousMap.coe_mk]
  have hproj : Continuous projT2 :=
    (continuous_quotient_mk'.comp continuous_fst).prodMk
      (continuous_quotient_mk'.comp continuous_snd)
  have hf_cont : Continuous (fun p : ℝ × ℝ => f (projT2 p)) := f.continuous.comp hproj
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, (f (projT2 (x, y)) : ℂ)) = ((∫ y in (0 : ℝ)..1, f (projT2 (x, y)) : ℝ) : ℂ) := by
    intro x
    have hi : IntervalIntegrable (fun y : ℝ => f (projT2 (x, y))) volume 0 1 :=
      (hf_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
    simpa using ContinuousLinearMap.intervalIntegral_comp_comm Complex.ofRealCLM hi
  simp_rw [hinner]
  have houter_cont : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..1, f (projT2 (x, y))) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact hf_cont
  have ho : IntervalIntegrable (fun x : ℝ => ∫ y in (0 : ℝ)..1, f (projT2 (x, y))) volume 0 1 :=
    houter_cont.intervalIntegrable 0 1
  simpa using ContinuousLinearMap.intervalIntegral_comp_comm Complex.ofRealCLM ho

/-- Trigonometric character `e(mx + ny)` on `T2`. -/
noncomputable def trigChar (m n : ℤ) : C(T2, ℂ) where
  toFun p := fourier m p.1 * fourier n p.2
  continuous_toFun :=
    ((fourier m).continuous.comp continuous_fst).mul ((fourier n).continuous.comp continuous_snd)

@[simp] lemma trigChar_apply (m n : ℤ) (p : T2) :
    trigChar m n p = fourier m p.1 * fourier n p.2 := rfl

lemma trigChar_projT2 (m n : ℤ) (x y : ℝ) :
    trigChar m n (projT2 (x, y)) =
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * x + (n : ℂ) * y)) := by
  simp only [trigChar_apply, projT2, fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_add]
  congr 1
  ring

lemma trigChar_zero : trigChar 0 0 = 1 := by
  ext p
  simp [trigChar_apply]

lemma trigChar_mul (m₁ n₁ m₂ n₂ : ℤ) :
    trigChar m₁ n₁ * trigChar m₂ n₂ = trigChar (m₁ + m₂) (n₁ + n₂) := by
  ext p
  simp only [ContinuousMap.mul_apply, trigChar_apply, fourier_add]
  ring

lemma trigChar_star (m n : ℤ) :
    star (trigChar m n) = trigChar (-m) (-n) := by
  ext p
  simp only [ContinuousMap.star_apply, trigChar_apply, star_mul', fourier_neg, Complex.star_def]

lemma fourier_one_inj : Function.Injective (fourier (1 : ℤ) : AddCircle (1 : ℝ) → ℂ) := by
  intro a b hab
  induction a using QuotientAddGroup.induction_on with
  | H a =>
    induction b using QuotientAddGroup.induction_on with
    | H b =>
      simp only [fourier_coe_apply, Complex.ofReal_one, div_one, Int.cast_one, mul_one] at hab
      rw [Complex.exp_eq_exp_iff_exists_int] at hab
      obtain ⟨k, hk⟩ := hab
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hsub : ((a - b : ℝ) : ℂ) = ((k : ℤ) : ℂ) := by
        apply mul_left_cancel₀ h2pi
        push_cast
        linear_combination hk
      have hsubR : a - b = (k : ℝ) := Complex.ofReal_injective hsub
      rw [QuotientAddGroup.eq]
      refine ⟨-k, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg, neg_add_eq_sub]
      linarith

/-- The `StarSubalgebra` of finite linear combinations of trigonometric characters on `T2`. -/
noncomputable def trigSubalg : StarSubalgebra ℂ C(T2, ℂ) where
  toSubalgebra :=
    { carrier := (Submodule.span ℂ (Set.range fun p : ℤ × ℤ => trigChar p.1 p.2) : Set C(T2, ℂ))
      mul_mem' := by
        intro f g hf hg
        change f * g ∈ Submodule.span ℂ (Set.range fun p : ℤ × ℤ => trigChar p.1 p.2)
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
        · rintro _ ⟨⟨m₁, n₁⟩, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
          · rintro _ ⟨⟨m₂, n₂⟩, rfl⟩
            rw [trigChar_mul]
            exact Submodule.subset_span ⟨(m₁ + m₂, n₁ + n₂), rfl⟩
          · rw [mul_zero]; exact Submodule.zero_mem _
          · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
          · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
        · rw [zero_mul]; exact Submodule.zero_mem _
        · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
        · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
      one_mem' := Submodule.subset_span ⟨(0, 0), trigChar_zero⟩
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(0, 0), trigChar_zero⟩) }
  star_mem' := by
    intro f hf
    change star f ∈ Submodule.span ℂ (Set.range fun p : ℤ × ℤ => trigChar p.1 p.2)
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨⟨m, n⟩, rfl⟩
      rw [trigChar_star]
      exact Submodule.subset_span ⟨(-m, -n), rfl⟩
    · rw [star_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [star_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [star_smul]; exact Submodule.smul_mem _ (star c) hx

lemma trigSubalg_separatesPoints : ∀ a b : T2, a ≠ b → ∃ f ∈ trigSubalg, f a ≠ f b := by
  intro a b hab
  by_cases h1 : a.1 = b.1
  · have h2 : a.2 ≠ b.2 := fun h2 => hab (Prod.ext h1 h2)
    refine ⟨trigChar 0 1, Submodule.subset_span ⟨(0, 1), rfl⟩, ?_⟩
    simp only [trigChar_apply, fourier_zero, one_mul]
    exact fun heq => h2 (fourier_one_inj heq)
  · refine ⟨trigChar 1 0, Submodule.subset_span ⟨(1, 0), rfl⟩, ?_⟩
    simp only [trigChar_apply, fourier_zero, mul_one]
    exact fun heq => h1 (fourier_one_inj heq)

lemma trigSubalg_dense (f : C(T2, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P ∈ trigSubalg, ‖f - P‖ < δ := by
  have htop : trigSubalg.topologicalClosure = ⊤ := by
    refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints trigSubalg ?_
    intro x y hxy
    obtain ⟨g, hg, hne⟩ := trigSubalg_separatesPoints x y hxy
    exact ⟨g, ⟨g, hg, rfl⟩, hne⟩
  have hf_mem : f ∈ (trigSubalg.topologicalClosure : Set C(T2, ℂ)) := by
    rw [htop]; trivial
  obtain ⟨P, hP_mem, hdist⟩ := Metric.mem_closure_iff.mp hf_mem δ hδ
  exact ⟨P, hP_mem, by simpa [dist_eq_norm] using hdist⟩

/-- Symmetric integral over `[0, 2π]` of an even function in `cos θ`. -/
lemma integral_cos_two_pi (g : ℝ → ℂ) (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), g (Real.cos θ)) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) := by
  have hi : IntervalIntegrable (fun θ => g (Real.cos θ)) volume 0 (2 * Real.pi) :=
    (hg.comp Real.continuous_cos).intervalIntegrable 0 (2 * Real.pi)
  have hi1 : IntervalIntegrable (fun θ => g (Real.cos θ)) volume 0 Real.pi :=
    (hg.comp Real.continuous_cos).intervalIntegrable 0 Real.pi
  have hi2 : IntervalIntegrable (fun θ => g (Real.cos θ)) volume Real.pi (2 * Real.pi) :=
    (hg.comp Real.continuous_cos).intervalIntegrable Real.pi (2 * Real.pi)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hsub : (∫ θ in Real.pi..(2 * Real.pi), g (Real.cos θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun θ => g (Real.cos θ)) (2 * Real.pi)
      (a := Real.pi) (b := 2 * Real.pi)
    simp only [sub_self, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
    have hcos : (fun x => g (Real.cos (2 * Real.pi - x))) = fun x => g (Real.cos x) := by
      ext x; rw [Real.cos_two_pi_sub]
    rw [hcos] at hcomp
    exact hcomp
  rw [hsub, two_mul]

/-- The cosine oscillatory integral `∫₀^{2π} exp(i λ cos θ) dθ` tends to `0` as `λ → ∞`. -/
lemma tendsto_integral_exp_cos :
    Tendsto (fun lam : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (lam * Real.cos θ)))
      atTop (𝓝 0) := by
  suffices hpi : Tendsto
      (fun lam : ℝ => ∫ θ in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * (lam * Real.cos θ)))
      atTop (𝓝 0) by
    have hmul : Tendsto
        (fun lam : ℝ => (2 : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * (lam * Real.cos θ)))
        atTop (𝓝 ((2 : ℂ) * 0)) := tendsto_const_nhds.mul hpi
    rw [mul_zero] at hmul
    refine hmul.congr fun lam => ?_
    exact (integral_cos_two_pi (fun c => Complex.exp (Complex.I * (lam * c)))
      (Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)))).symm
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 4) (Real.pi / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_ε : δ ≤ ε / 4 := min_le_left _ _
  have hδ_pi : δ ≤ Real.pi / 4 := min_le_right _ _
  have hδ_lt : δ < Real.pi - δ := by linarith [Real.pi_pos]
  have hsin_δ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hsin_lb : ∀ θ ∈ uIcc δ (Real.pi - δ), Real.sin δ ≤ Real.sin θ := by
    intro θ hθ
    rw [uIcc_of_le hδ_lt.le] at hθ
    rcases le_total θ (Real.pi / 2) with hle | hge
    · exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos, hθ.1], hle⟩ hθ.1
    · rw [← Real.sin_pi_sub θ]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [hθ.2, Real.pi_pos], by linarith⟩ (by linarith [hθ.2])
  let C : ℝ := 2 / Real.sin δ + Real.pi / (Real.sin δ) ^ 2
  have hC : 0 < C := by positivity
  refine ⟨max 1 (4 * C / ε + 1), fun lam hlam => ?_⟩
  have hlam1 : 1 ≤ lam := le_trans (le_max_left _ _) hlam
  have hlam_pos : 0 < lam := by linarith
  have hlamC : 4 * C / ε < lam := by
    linarith [le_trans (le_max_right (1 : ℝ) (4 * C / ε + 1)) hlam]
  have hC_bound : C / lam < ε / 4 := by
    rw [div_lt_div_iff₀ hlam_pos (by norm_num)]
    have := (div_lt_iff₀ hε).mp hlamC
    linarith
  let v : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (lam * Real.cos θ))
  have hv_norm : ∀ θ, ‖v θ‖ = 1 := fun θ => by
    have hre : Complex.I * ((lam : ℂ) * (Real.cos θ : ℂ)) = ((lam * Real.cos θ : ℝ) : ℂ) * Complex.I := by
      simp only [Complex.ofReal_mul]; ring
    dsimp only [v]
    rw [hre, Complex.norm_exp_ofReal_mul_I]
  have hv_cont : Continuous v :=
    Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos)))
  have hi1 : IntervalIntegrable v volume 0 δ := hv_cont.intervalIntegrable 0 δ
  have hi2 : IntervalIntegrable v volume δ (Real.pi - δ) := hv_cont.intervalIntegrable δ (Real.pi - δ)
  have hi3 : IntervalIntegrable v volume (Real.pi - δ) Real.pi :=
    hv_cont.intervalIntegrable (Real.pi - δ) Real.pi
  have hi12 : IntervalIntegrable v volume 0 (Real.pi - δ) := hi1.trans hi2
  rw [dist_zero_right, ← intervalIntegral.integral_add_adjacent_intervals hi12 hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hb1 : ‖∫ θ in (0 : ℝ)..δ, v θ‖ ≤ ε / 4 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δ) (C := (1 : ℝ))
      (f := v) (fun θ _ => (hv_norm θ).le)
    simp only [one_mul, sub_zero, abs_of_pos hδ] at hle
    exact hle.trans hδ_ε
  have hb3 : ‖∫ θ in (Real.pi - δ)..Real.pi, v θ‖ ≤ ε / 4 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := Real.pi - δ) (b := Real.pi) (C := (1 : ℝ)) (f := v) (fun θ _ => (hv_norm θ).le)
    simp only [one_mul, sub_sub_cancel, abs_of_pos hδ] at hle
    exact hle.trans hδ_ε
  -- Integration by parts on `[δ, π - δ]`
  let w : ℝ → ℂ := fun θ => -(Complex.I * lam * Real.sin θ)⁻¹ * v θ
  let u' : ℝ → ℂ := fun θ =>
    (Complex.I * lam)⁻¹ * (Real.cos θ / (Real.sin θ) ^ 2) * v θ
  have hw_deriv : ∀ θ ∈ uIcc δ (Real.pi - δ), HasDerivAt w (v θ + u' θ) θ := by
    intro θ hθ
    have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le hsin_δ (hsin_lb θ hθ)
    have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
    have hIlam : (Complex.I * (lam : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hlam_pos.ne')
    have hden : (Complex.I * (lam : ℂ) * (Real.sin θ : ℂ)) ≠ 0 := mul_ne_zero hIlam hsinC
    have hd_sin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos θ : ℂ) θ :=
      (Real.hasDerivAt_sin θ).ofReal_comp
    have hd_den : HasDerivAt (fun t : ℝ => Complex.I * (lam : ℂ) * (Real.sin t : ℂ))
        (Complex.I * (lam : ℂ) * (Real.cos θ : ℂ)) θ :=
      hd_sin.const_mul (Complex.I * (lam : ℂ))
    have hd_inv : HasDerivAt (fun t : ℝ => -(Complex.I * (lam : ℂ) * (Real.sin t : ℂ))⁻¹)
        ((Complex.I * (lam : ℂ))⁻¹ * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ) ^ 2)) θ := by
      have hinv := hd_den.inv hden
      have hneg := hinv.neg
      refine hneg.congr_deriv ?_
      rw [neg_div, neg_neg, inv_eq_one_div, div_mul_div_comm, one_mul,
        div_eq_div_iff (pow_ne_zero 2 hden) (mul_ne_zero hIlam (pow_ne_zero 2 hsinC))]
      ring
    have hd_cos : HasDerivAt (fun t : ℝ => Complex.I * ((lam : ℂ) * (Real.cos t : ℂ)))
        (-(Complex.I * (lam : ℂ) * (Real.sin θ : ℂ))) θ := by
      have h1 : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-(Real.sin θ : ℂ)) θ :=
        (Real.hasDerivAt_cos θ).ofReal_comp.congr_deriv (by rw [Complex.ofReal_neg])
      exact ((h1.const_mul (lam : ℂ)).const_mul Complex.I).congr_deriv (by ring)
    have hd_v : HasDerivAt v (-(Complex.I * (lam : ℂ) * (Real.sin θ : ℂ)) * v θ) θ := by
      convert hd_cos.cexp using 1
      ring
    refine (hd_inv.mul hd_v).congr_deriv ?_
    have hcancel : -(Complex.I * (lam : ℂ) * (Real.sin θ : ℂ))⁻¹ *
        (-(Complex.I * (lam : ℂ) * (Real.sin θ : ℂ)) * v θ) = v θ := by
      rw [show -(Complex.I * (lam : ℂ) * (Real.sin θ : ℂ))⁻¹ *
            (-(Complex.I * (lam : ℂ) * (Real.sin θ : ℂ)) * v θ) =
          (Complex.I * (lam : ℂ) * (Real.sin θ : ℂ))⁻¹ *
            ((Complex.I * (lam : ℂ) * (Real.sin θ : ℂ)) * v θ) by ring]
      exact inv_mul_cancel_left₀ hden (v θ)
    rw [hcancel]
    dsimp only [u']
    ring
  have hu'_cont : ContinuousOn u' (uIcc δ (Real.pi - δ)) := by
    intro θ hθ
    have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le hsin_δ (hsin_lb θ hθ)
    have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul ?_ hv_cont.continuousAt
    refine continuousAt_const.mul ?_
    exact (Complex.continuous_ofReal.comp Real.continuous_cos).continuousAt.div
      ((Complex.continuous_ofReal.comp Real.continuous_sin).continuousAt.pow 2) (pow_ne_zero 2 hsinC)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := w) (f' := fun θ => v θ + u' θ) (a := δ) (b := Real.pi - δ) hw_deriv
    (hi2.add hu'_cont.intervalIntegrable)
  rw [intervalIntegral.integral_add hi2 hu'_cont.intervalIntegrable] at hFTC
  have hmid : (∫ θ in δ..(Real.pi - δ), v θ) =
      w (Real.pi - δ) - w δ - ∫ θ in δ..(Real.pi - δ), u' θ := eq_sub_of_add_eq hFTC
  have hw_bound : ∀ θ ∈ uIcc δ (Real.pi - δ), ‖w θ‖ ≤ 1 / (lam * Real.sin δ) := by
    intro θ hθ
    have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le hsin_δ (hsin_lb θ hθ)
    simp only [w, norm_mul, norm_neg, norm_inv, hv_norm, mul_one, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos, abs_of_pos hsin_pos]
    rw [one_div]
    exact inv_anti₀ (mul_pos hlam_pos hsin_δ) (mul_le_mul_of_nonneg_left (hsin_lb θ hθ) hlam_pos.le)
  have hu'_bound : ∀ θ ∈ uIcc δ (Real.pi - δ), ‖u' θ‖ ≤ 1 / (lam * (Real.sin δ) ^ 2) := by
    intro θ hθ
    have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le hsin_δ (hsin_lb θ hθ)
    simp only [u', norm_mul, norm_inv, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hlam_pos, hv_norm, mul_one, norm_div, norm_pow,
      abs_of_pos hsin_pos]
    calc (lam : ℝ)⁻¹ * (|Real.cos θ| / (Real.sin θ) ^ 2)
        ≤ lam⁻¹ * (1 / (Real.sin δ) ^ 2) := by
          gcongr
          · exact Real.abs_cos_le_one θ
          · exact hsin_lb θ hθ
      _ = 1 / (lam * (Real.sin δ) ^ 2) := by ring
  have hb2 : ‖∫ θ in δ..(Real.pi - δ), v θ‖ ≤ C / lam := by
    rw [hmid]
    have h1 := hw_bound (Real.pi - δ) (right_mem_uIcc)
    have h2 := hw_bound δ (left_mem_uIcc)
    have h3 : ‖∫ θ in δ..(Real.pi - δ), u' θ‖ ≤ Real.pi / (lam * (Real.sin δ) ^ 2) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := δ) (b := Real.pi - δ) (C := 1 / (lam * (Real.sin δ) ^ 2)) (f := u')
        (fun θ hθ => hu'_bound θ (uIoc_subset_uIcc hθ))
      have hdist_le : |Real.pi - δ - δ| ≤ Real.pi := by
        rw [abs_of_pos (by linarith)]
        linarith
      calc ‖∫ θ in δ..(Real.pi - δ), u' θ‖
          ≤ (1 / (lam * (Real.sin δ) ^ 2)) * |Real.pi - δ - δ| := hle
        _ ≤ (1 / (lam * (Real.sin δ) ^ 2)) * Real.pi := by gcongr
        _ = Real.pi / (lam * (Real.sin δ) ^ 2) := by ring
    calc ‖w (Real.pi - δ) - w δ - ∫ θ in δ..(Real.pi - δ), u' θ‖
        ≤ ‖w (Real.pi - δ) - w δ‖ + ‖∫ θ in δ..(Real.pi - δ), u' θ‖ := norm_sub_le _ _
      _ ≤ (‖w (Real.pi - δ)‖ + ‖w δ‖) + Real.pi / (lam * (Real.sin δ) ^ 2) := by
            gcongr; exact norm_sub_le _ _
      _ ≤ (1 / (lam * Real.sin δ) + 1 / (lam * Real.sin δ)) + Real.pi / (lam * (Real.sin δ) ^ 2) := by
            gcongr
      _ = C / lam := by dsimp [C]; ring
  calc ‖(∫ θ in (0 : ℝ)..δ, v θ) + (∫ θ in δ..(Real.pi - δ), v θ) +
          ∫ θ in (Real.pi - δ)..Real.pi, v θ‖
      ≤ ‖(∫ θ in (0 : ℝ)..δ, v θ) + ∫ θ in δ..(Real.pi - δ), v θ‖ +
          ‖∫ θ in (Real.pi - δ)..Real.pi, v θ‖ := norm_add_le _ _
    _ ≤ (‖∫ θ in (0 : ℝ)..δ, v θ‖ + ‖∫ θ in δ..(Real.pi - δ), v θ‖) +
          ‖∫ θ in (Real.pi - δ)..Real.pi, v θ‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (ε / 4 + C / lam) + ε / 4 := by gcongr
    _ < ε / 4 + ε / 4 + ε / 4 := by linarith
    _ < ε := by linarith

lemma integral_exp_unit_int {k : ℤ} (hk : k ≠ 0) :
    (∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * x)) = 0 := by
  have hc : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
  have h := integral_exp_mul_complex hc (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [Complex.ofReal_one, Complex.ofReal_zero] at h
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (1 : ℂ)) = 1 := by
    rw [mul_one, show (2 * Real.pi * Complex.I * (k : ℂ) : ℂ) = (k : ℤ) * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  have h0 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (0 : ℂ)) = 1 := by simp
  rw [h, h1, h0, sub_self, zero_div]

lemma torusAvgC_trigChar (m n : ℤ) :
    torusAvgC (trigChar m n) = if m = 0 ∧ n = 0 then 1 else 0 := by
  unfold torusAvgC
  simp_rw [trigChar_projT2]
  have hsplit : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * x + (n : ℂ) * y))) =
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * x) *
          ∫ y in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * y) := by
    intro x
    have hfun : (fun y : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * x + (n : ℂ) * y))) =
        fun y : ℝ => Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * x) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * y) := by
      ext y; rw [← Complex.exp_add]; congr 1; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  simp_rw [hsplit, intervalIntegral.integral_mul_const]
  by_cases hm : m = 0 <;> by_cases hn : n = 0
  · subst hm; subst hn; simp
  · simp [hm, hn, integral_exp_unit_int hn]
  · simp [hm, hn, integral_exp_unit_int hm]
  · simp [hm, hn, integral_exp_unit_int hm, integral_exp_unit_int hn]

lemma circleAvgC_trigChar (x₀ : ℝ × ℝ) (m n : ℤ) :
    Tendsto (fun R => circleAvgC x₀ R (trigChar m n)) atTop (𝓝 (torusAvgC (trigChar m n))) := by
  rw [torusAvgC_trigChar]
  by_cases hmn : m = 0 ∧ n = 0
  · rcases hmn with ⟨rfl, rfl⟩
    have hconst : ∀ R, circleAvgC x₀ R (trigChar 0 0) = 1 := fun R => by
      simp [circleAvgC, trigChar_zero]
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      field_simp [h2pi]
    simp_rw [hconst]
    simpa using tendsto_const_nhds
  · simp only [hmn, ↓reduceIte]
    have hr2 : 0 < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
      have hm_or_hn : m ≠ 0 ∨ n ≠ 0 := by tauto
      rcases hm_or_hn with hm | hn
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hm)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn))
    let r : ℝ := Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hr2
    let z : ℂ := ⟨(m : ℝ) / r, (n : ℝ) / r⟩
    have hz_norm : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have hsq : ((m : ℝ) / r) * ((m : ℝ) / r) + ((n : ℝ) / r) * ((n : ℝ) / r) = 1 := by
        rw [← sq, ← sq, div_pow, div_pow, ← add_div, Real.sq_sqrt hr2.le, div_self hr2.ne']
      simp [z, hsq]
    have hz_ne : z ≠ 0 := by intro h; simp [h] at hz_norm
    let α : ℝ := Complex.arg z
    have hcos_α : Real.cos α = (m : ℝ) / r := by
      simpa [α, z, hz_norm] using Complex.cos_arg hz_ne
    have hsin_α : Real.sin α = (n : ℝ) / r := by
      simpa [α, z, hz_norm] using Complex.sin_arg z
    have hlin : ∀ θ : ℝ, (m : ℝ) * Real.cos θ + (n : ℝ) * Real.sin θ = r * Real.cos (θ - α) := by
      intro θ
      rw [Real.cos_sub, mul_add, ← mul_assoc, ← mul_assoc]
      have hm_eq : r * Real.cos θ * Real.cos α = (m : ℝ) * Real.cos θ := by
        rw [hcos_α]; field_simp [hr.ne']
      have hn_eq : r * Real.sin θ * Real.sin α = (n : ℝ) * Real.sin θ := by
        rw [hsin_α]; field_simp [hr.ne']
      linarith
    have hrewrite : ∀ R : ℝ, circleAvgC x₀ R (trigChar m n) =
        ((2 * Real.pi : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * x₀.1 + (n : ℂ) * x₀.2))) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (((2 * Real.pi * r * R : ℝ) : ℂ) * (Real.cos φ : ℂ))) := by
      intro R
      unfold circleAvgC
      simp_rw [trigChar_projT2]
      have hexp : ∀ θ : ℝ,
          Complex.exp (2 * Real.pi * Complex.I *
            ((m : ℂ) * ((x₀.1 + R * Real.cos θ : ℝ) : ℂ) +
              (n : ℂ) * ((x₀.2 + R * Real.sin θ : ℝ) : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * x₀.1 + (n : ℂ) * x₀.2)) *
            Complex.exp (Complex.I * (((2 * Real.pi * r * R : ℝ) : ℂ) * (Real.cos (θ - α) : ℂ))) := by
        intro θ
        rw [← Complex.exp_add]
        congr 1
        conv_lhs => simp only [Complex.ofReal_add, Complex.ofReal_mul]
        have hlinC : (m : ℂ) * ((R : ℂ) * (Real.cos θ : ℂ)) + (n : ℂ) * ((R : ℂ) * (Real.sin θ : ℂ)) =
            (R : ℂ) * ((r : ℂ) * (Real.cos (θ - α) : ℂ)) := by
          have h := congrArg (fun t : ℝ => ((R * t : ℝ) : ℂ)) (hlin θ)
          simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_intCast] at h
          linear_combination h
        calc 2 * Real.pi * Complex.I *
              ((m : ℂ) * ((x₀.1 : ℂ) + (R : ℂ) * (Real.cos θ : ℂ)) +
                (n : ℂ) * ((x₀.2 : ℂ) + (R : ℂ) * (Real.sin θ : ℂ)))
            = 2 * Real.pi * Complex.I * ((m : ℂ) * x₀.1 + (n : ℂ) * x₀.2) +
                2 * Real.pi * Complex.I *
                  ((m : ℂ) * ((R : ℂ) * (Real.cos θ : ℂ)) + (n : ℂ) * ((R : ℂ) * (Real.sin θ : ℂ))) := by ring
          _ = 2 * Real.pi * Complex.I * ((m : ℂ) * x₀.1 + (n : ℂ) * x₀.2) +
                Complex.I * (((2 * Real.pi * r * R : ℝ) : ℂ) * (Real.cos (θ - α) : ℂ)) := by
                  rw [hlinC]
                  conv_rhs => simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
                  ring
      simp_rw [hexp, intervalIntegral.integral_const_mul]
      have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (((2 * Real.pi * r * R : ℝ) : ℂ) * (Real.cos (θ - α) : ℂ)))) =
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (((2 * Real.pi * r * R : ℝ) : ℂ) * (Real.cos φ : ℂ))) := by
        have hs := intervalIntegral.integral_comp_sub_right
          (fun φ => Complex.exp (Complex.I * (((2 * Real.pi * r * R : ℝ) : ℂ) * (Real.cos φ : ℂ)))) α
          (a := (0 : ℝ)) (b := 2 * Real.pi)
        simp only [zero_sub] at hs
        rw [hs]
        have hper : Function.Periodic
            (fun φ => Complex.exp (Complex.I * (((2 * Real.pi * r * R : ℝ) : ℂ) * (Real.cos φ : ℂ))))
            (2 * Real.pi) := fun φ => by dsimp; rw [Real.cos_add_two_pi]
        have hper_eq := hper.intervalIntegral_add_eq (-α) 0
        rw [zero_add, add_comm (-α) (2 * Real.pi), ← sub_eq_add_neg] at hper_eq
        exact hper_eq
      rw [hshift]
      ring
    simp_rw [hrewrite]
    have hlam_tend : Tendsto (fun R : ℝ => 2 * Real.pi * r * R) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_id
    have hosc := tendsto_integral_exp_cos.comp hlam_tend
    simpa using tendsto_const_nhds.mul hosc

lemma circleAvgC_add (x₀ : ℝ × ℝ) (R : ℝ) (f g : C(T2, ℂ)) :
    circleAvgC x₀ R (f + g) = circleAvgC x₀ R f + circleAvgC x₀ R g := by
  unfold circleAvgC
  have hf : IntervalIntegrable (fun θ => f (projT2 (x₀.1 + R * Real.cos θ, x₀.2 + R * Real.sin θ))) volume 0 (2 * Real.pi) :=
    (f.continuous.comp ((continuous_quotient_mk'.comp (continuous_const.add (continuous_const.mul Real.continuous_cos))).prodMk
      (continuous_quotient_mk'.comp (continuous_const.add (continuous_const.mul Real.continuous_sin))))).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun θ => g (projT2 (x₀.1 + R * Real.cos θ, x₀.2 + R * Real.sin θ))) volume 0 (2 * Real.pi) :=
    (g.continuous.comp ((continuous_quotient_mk'.comp (continuous_const.add (continuous_const.mul Real.continuous_cos))).prodMk
      (continuous_quotient_mk'.comp (continuous_const.add (continuous_const.mul Real.continuous_sin))))).intervalIntegrable _ _
  simp only [ContinuousMap.add_apply]
  rw [intervalIntegral.integral_add hf hg, mul_add]

lemma circleAvgC_smul (x₀ : ℝ × ℝ) (R : ℝ) (c : ℂ) (f : C(T2, ℂ)) :
    circleAvgC x₀ R (c • f) = c * circleAvgC x₀ R f := by
  unfold circleAvgC
  simp only [ContinuousMap.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
  ring

lemma torusAvgC_add (f g : C(T2, ℂ)) :
    torusAvgC (f + g) = torusAvgC f + torusAvgC g := by
  unfold torusAvgC
  have hproj : Continuous projT2 :=
    (continuous_quotient_mk'.comp continuous_fst).prodMk
      (continuous_quotient_mk'.comp continuous_snd)
  have hf : Continuous (fun p : ℝ × ℝ => f (projT2 p)) := f.continuous.comp hproj
  have hg : Continuous (fun p : ℝ × ℝ => g (projT2 p)) := g.continuous.comp hproj
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, (f + g) (projT2 (x, y))) =
        (∫ y in (0 : ℝ)..1, f (projT2 (x, y))) + ∫ y in (0 : ℝ)..1, g (projT2 (x, y)) := fun x =>
    intervalIntegral.integral_add
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
  simp_rw [hinner]
  refine intervalIntegral.integral_add ?_ ?_
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1).intervalIntegrable 0 1
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1).intervalIntegrable 0 1

lemma torusAvgC_smul (c : ℂ) (f : C(T2, ℂ)) :
    torusAvgC (c • f) = c * torusAvgC f := by
  unfold torusAvgC
  simp only [ContinuousMap.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]

lemma norm_circleAvgC_le (x₀ : ℝ × ℝ) (R : ℝ) (f : C(T2, ℂ)) :
    ‖circleAvgC x₀ R f‖ ≤ ‖f‖ := by
  unfold circleAvgC
  rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 2 * Real.pi) (C := ‖f‖)
    (f := fun θ : ℝ => f (projT2 (x₀.1 + R * Real.cos θ, x₀.2 + R * Real.sin θ)))
    (fun θ _ => f.norm_coe_le_norm _)
  rw [sub_zero, abs_of_pos (mul_pos two_pos Real.pi_pos)] at hle
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), _‖
      ≤ (2 * Real.pi)⁻¹ * (‖f‖ * (2 * Real.pi)) := by gcongr
    _ = ‖f‖ := by field_simp [Real.pi_ne_zero]

lemma norm_torusAvgC_le (f : C(T2, ℂ)) : ‖torusAvgC f‖ ≤ ‖f‖ := by
  unfold torusAvgC
  have hinner : ∀ x : ℝ, ‖∫ y in (0 : ℝ)..1, f (projT2 (x, y))‖ ≤ ‖f‖ := by
    intro x
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (1 : ℝ)) (C := ‖f‖)
      (f := fun y : ℝ => f (projT2 (x, y)))
      (fun y _ => f.norm_coe_le_norm _)
    simpa using hle
  have ho := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (1 : ℝ)) (C := ‖f‖)
    (f := fun x : ℝ => ∫ y in (0 : ℝ)..1, f (projT2 (x, y)))
    (fun x _ => hinner x)
  simpa using ho

lemma trigSubalg_tendsto (x₀ : ℝ × ℝ) {P : C(T2, ℂ)} (hP : P ∈ trigSubalg) :
    Tendsto (fun R => circleAvgC x₀ R P) atTop (𝓝 (torusAvgC P)) := by
  have hspan : P ∈ Submodule.span ℂ (Set.range fun p : ℤ × ℤ => trigChar p.1 p.2) := hP
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
  · rintro _ ⟨⟨m, n⟩, rfl⟩
    exact circleAvgC_trigChar x₀ m n
  · simp [circleAvgC, torusAvgC]
  · intro u v _ _ hu hv
    simp_rw [circleAvgC_add, torusAvgC_add]
    exact hu.add hv
  · intro c u _ hu
    simp_rw [circleAvgC_smul, torusAvgC_smul]
    exact tendsto_const_nhds.mul hu

lemma equidistribution_complex (x₀ : ℝ × ℝ) (f : C(T2, ℂ)) :
    Tendsto (fun R => circleAvgC x₀ R f) atTop (𝓝 (torusAvgC f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P, hP, hfP⟩ := trigSubalg_dense f (δ := ε / 3) (by positivity)
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp (trigSubalg_tendsto x₀ hP) (ε / 3) (by positivity)
  refine ⟨R₀, fun R hR => ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖circleAvgC x₀ R f - circleAvgC x₀ R P‖ ≤ ‖f - P‖ := by
    have hlin : circleAvgC x₀ R f - circleAvgC x₀ R P = circleAvgC x₀ R (f - P) := by
      have : f = P + (f - P) := by abel
      conv_lhs => rw [this, circleAvgC_add]
      ring
    rw [hlin]
    exact norm_circleAvgC_le x₀ R (f - P)
  have h2 : ‖circleAvgC x₀ R P - torusAvgC P‖ < ε / 3 := by
    simpa [dist_eq_norm] using hR₀ R hR
  have h3 : ‖torusAvgC P - torusAvgC f‖ ≤ ‖f - P‖ := by
    have hadd : torusAvgC f = torusAvgC P + torusAvgC (f - P) := by
      conv_lhs => rw [show f = P + (f - P) by abel]
      exact torusAvgC_add P (f - P)
    have hlin : torusAvgC P - torusAvgC f = -torusAvgC (f - P) := by
      rw [hadd]; ring
    rw [hlin, norm_neg]
    exact norm_torusAvgC_le (f - P)
  calc ‖circleAvgC x₀ R f - torusAvgC f‖
      = ‖(circleAvgC x₀ R f - circleAvgC x₀ R P) +
          ((circleAvgC x₀ R P - torusAvgC P) + (torusAvgC P - torusAvgC f))‖ := by
            congr 1; abel
    _ ≤ ‖circleAvgC x₀ R f - circleAvgC x₀ R P‖ +
          ‖(circleAvgC x₀ R P - torusAvgC P) + (torusAvgC P - torusAvgC f)‖ := norm_add_le _ _
    _ ≤ ‖circleAvgC x₀ R f - circleAvgC x₀ R P‖ +
          (‖circleAvgC x₀ R P - torusAvgC P‖ + ‖torusAvgC P - torusAvgC f‖) := by
            gcongr; exact norm_add_le _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

end OMA.S_mo_211201

theorem OMA.solution : type_of% @OMA.S_mo_211201.main := by
  intro x₀ f
  have hc := OMA.S_mo_211201.equidistribution_complex x₀ (OMA.S_mo_211201.liftC f)
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hc
  simpa [Function.comp_def, OMA.S_mo_211201.circleAvgC_liftC, OMA.S_mo_211201.torusAvgC_liftC] using hre
