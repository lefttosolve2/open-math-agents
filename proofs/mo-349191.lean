import OMAStatements.S_mo_349191

-- Problem: Is there a good approximation for this Gaussian-like integration?
-- Upstream: formal-conjectures statements/mo-349191.lean:0 (declaration OMA.S_mo_349191.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Write `s = n + 1/2`, `z = η²/2`, `G t = e^{-t} t^{s-1}`.
1. `Γ(s) - Γ(s, z) = ∫₀^z G` (split the Euler integral over `(0, z] ∪ (z, ∞)`).
2. Substituting `t = x²/2` (`dt = x dx`): `∫₀^z G = ∫₀^η G(x²/2) x dx`, and for `x > 0`,
   `G(x²/2) x = 2^{1/2-n} e^{-x²/2} x^{2n}`.
3. The integrand `e^{-x²/2} x^{2n}` is even, so `∫_{-η}^{η} = 2 ∫₀^η`.
Collecting constants, `2 / √(2π) · 2^{n-1/2} = 2^n / √π`.
-/

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_349191.main := by
  intro η hη n
  set s : ℝ := (n : ℝ) + 1 / 2 with hs
  have hs0 : 0 < s := by positivity
  set z : ℝ := η ^ 2 / 2 with hz
  have hz0 : 0 < z := by positivity
  set G : ℝ → ℝ := fun t => Real.exp (-t) * t ^ (s - 1) with hG
  have hGint : IntegrableOn G (Ioi 0) := Real.GammaIntegral_convergent hs0
  -- step 1
  have h1 : Real.Gamma s - OMA.S_mo_349191.upperGamma s z = ∫ t in (0:ℝ)..z, G t := by
    have hU : OMA.S_mo_349191.upperGamma s z = ∫ t in Ioi z, G t := rfl
    rw [Real.Gamma_eq_integral hs0, hU, intervalIntegral.integral_of_le hz0.le,
      ← Ioc_union_Ioi_eq_Ioi hz0.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hGint.mono_set Ioc_subset_Ioi_self) (hGint.mono_set (Ioi_subset_Ioi hz0.le))]
    ring
  -- step 2
  set f : ℝ → ℝ := fun x => x ^ 2 / 2 with hf
  have hfd : ∀ x, HasDerivAt f x x := fun x => by
    have := (((hasDerivAt_id' x).pow 2).div_const 2)
    have e : ((((2:ℕ):ℝ) * x ^ (2 - 1) * 1 / 2) : ℝ) = x := by norm_num
    rw [e] at this
    exact this
  set h : ℝ → ℝ := fun x => Real.exp (-(x ^ 2) / 2) * x ^ (2 * n) with hh
  have hcont : Continuous h := by fun_prop
  have hpt : ∀ x : ℝ, 0 < x → (G ∘ f) x * id x = (2:ℝ) ^ (-(n:ℝ) + 1 / 2) * h x := by
    intro x hx
    simp only [Function.comp, hG, hf, hh, id]
    have e1 : (x ^ 2 / 2) ^ (s - 1) = x ^ (2 * (n:ℝ) - 1) * (2:ℝ) ^ (-(n:ℝ) + 1 / 2) := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast x 2,
        ← Real.rpow_mul hx.le, div_eq_mul_inv, ← Real.rpow_neg (by norm_num), hs]
      congr 2 <;> push_cast <;> ring
    rw [e1]
    have e2 : x ^ (2 * (n:ℝ) - 1) * x = x ^ (2 * n) := by
      rw [← Real.rpow_natCast x (2 * n),
        show ((2 * n : ℕ) : ℝ) = (2 * (n:ℝ) - 1) + 1 by push_cast; ring,
        Real.rpow_add hx, Real.rpow_one]
    have e3 : -(x ^ 2 / 2) = -(x ^ 2) / 2 := by ring
    rw [e3, ← e2]
    ring
  have hGc : ContinuousOn G (f '' Ioo (min 0 η) (max 0 η)) := by
    rintro t ⟨x, hx, rfl⟩
    have hx0 : 0 < x := by
      have h' := (mem_Ioo.1 hx).1
      rwa [min_eq_left hη.le] at h'
    have hft : f x ≠ 0 := by simp only [hf]; positivity
    apply ContinuousAt.continuousWithinAt
    exact (Real.continuous_exp.comp continuous_neg).continuousAt.mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hft))
  have hG1 : IntegrableOn G (f '' uIcc 0 η) := by
    refine ((integrableOn_Icc_iff_integrableOn_Ioc (f := G) (a := 0) (b := z)).2
      (hGint.mono_set (fun t (ht : t ∈ Ioc 0 z) => (ht.1 : t ∈ Ioi 0)))).mono_set ?_
    rintro t ⟨x, hx, rfl⟩
    rw [uIcc_of_le hη.le] at hx
    simp only [hf, hz, mem_Icc]
    constructor
    · positivity
    · nlinarith [hx.1, hx.2]
  have hG2 : IntegrableOn (fun x => (G ∘ f) x * id x) (uIcc 0 η) := by
    rw [uIcc_of_le hη.le, integrableOn_Icc_iff_integrableOn_Ioc]
    have hc2 : IntegrableOn (fun x => (2:ℝ) ^ (-(n:ℝ) + 1 / 2) * h x) (Ioc 0 η) :=
      ((hcont.const_mul _).integrableOn_Icc (a := 0) (b := η)).mono_set Ioc_subset_Icc_self
    exact hc2.congr_fun (fun x hx => (hpt x hx.1).symm) measurableSet_Ioc
  have h2 := intervalIntegral.integral_comp_mul_deriv''' (a := 0) (b := η) (f := f) (f' := id)
    (g := G) (by fun_prop : Continuous f).continuousOn
    (fun x _ => (hfd x).hasDerivWithinAt) hGc hG1 hG2
  have hf0 : f 0 = 0 := by simp [hf]
  have hfη : f η = z := rfl
  rw [hf0, hfη] at h2
  have h3 : ∫ x in (0:ℝ)..η, (G ∘ f) x * id x =
      (2:ℝ) ^ (-(n:ℝ) + 1 / 2) * ∫ x in (0:ℝ)..η, h x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le hη.le] at hx
    exact hpt x hx.1
  -- step 3
  have h4 : ∫ x in -η..η, h x = 2 * ∫ x in (0:ℝ)..η, h x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
    have hneg := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := η) (f := h)
    rw [neg_zero] at hneg
    have heven : (fun x => h (-x)) = h := by
      funext x; simp only [hh, neg_sq, pow_mul]
    rw [heven] at hneg
    rw [← hneg]; ring
  -- assemble
  have hmom : OMA.S_mo_349191.gaussianMoment η n =
      (1 / η ^ (2 * n)) * (1 / Real.sqrt (2 * Real.pi)) * ∫ x in -η..η, h x := rfl
  rw [hmom, h4, h1, ← h2, h3]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hsq2 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) _
  have hpow : (2:ℝ) ^ n * (2:ℝ) ^ (-(n:ℝ) + 1 / 2) = Real.sqrt 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]
    congr 1; ring
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hηn : 0 < η ^ (2 * n) := by positivity
  rw [hsq2]
  set I := ∫ x in (0:ℝ)..η, h x
  have key : 1 / Real.sqrt Real.pi * 2 ^ n * (1 / η ^ (2 * n)) *
      ((2:ℝ) ^ (-(n:ℝ) + 1 / 2) * I) =
      1 / Real.sqrt Real.pi * ((2:ℝ) ^ n * (2:ℝ) ^ (-(n:ℝ) + 1 / 2)) * (1 / η ^ (2 * n)) * I := by
    ring
  rw [key, hpow]
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
