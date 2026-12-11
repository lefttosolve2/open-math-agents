import OMAStatements.S_mo_478984

open OMA.S_mo_478984

namespace OMA.P_mo_478984

-- ============================================================================
-- Section 1: Part 1 — Exact L² Energy Identity for the Itô Diffusion Generator
-- ============================================================================

private theorem part1_energy_identity (R : ℝ) (b b' σ σ' σ'' f f' f'' : ℝ → ℝ)
    (hb : Continuous b) (hb' : Continuous b')
    (hσ : Continuous σ) (hσ' : Continuous σ') (hσ'' : Continuous σ'')
    (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'')
    (hdb : ∀ x : ℝ, HasDerivAt b (b' x) x)
    (hdσ : ∀ x : ℝ, HasDerivAt σ (σ' x) x)
    (hdσ' : ∀ x : ℝ, HasDerivAt σ' (σ'' x) x)
    (hdf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hdf' : ∀ x : ℝ, HasDerivAt f' (f'' x) x)
    (hf_neg : f (-R) = 0) (hf_pos : f R = 0) :
    (∫ x in (-R)..R, itoGen b σ f' f'' x * f x) =
      -(1 / 2 : ℝ) * (∫ x in (-R)..R, (σ x * f' x) ^ 2) +
        ∫ x in (-R)..R, dissipativityDensity b' σ σ' σ'' x * (f x) ^ 2 := by
  let Φ : ℝ → ℝ := fun x =>
    (1 / 2 : ℝ) * (σ x) ^ 2 * f' x * f x -
      (1 / 2 : ℝ) * σ x * σ' x * (f x) ^ 2 +
      (1 / 2 : ℝ) * b x * (f x) ^ 2
  have hΦ : ∀ x ∈ Set.uIcc (-R) R,
      HasDerivAt Φ
        (itoGen b σ f' f'' x * f x + (1 / 2 : ℝ) * (σ x * f' x) ^ 2 -
          dissipativityDensity b' σ σ' σ'' x * (f x) ^ 2) x := by
    intro x _
    have hσ2 : HasDerivAt (fun t => (σ t) ^ 2) (2 * σ x * σ' x) x := by
      have h := (hdσ x).fun_pow 2
      simp only [Nat.cast_ofNat] at h
      exact h.congr_deriv (by ring)
    have hf2 : HasDerivAt (fun t => (f t) ^ 2) (2 * f x * f' x) x := by
      have h := (hdf x).fun_pow 2
      simp only [Nat.cast_ofNat] at h
      exact h.congr_deriv (by ring)
    have h1 : HasDerivAt (fun t => (1 / 2 : ℝ) * (σ t) ^ 2 * f' t * f t)
        (((1 / 2 : ℝ) * (2 * σ x * σ' x) * f' x + (1 / 2 : ℝ) * (σ x) ^ 2 * f'' x) * f x +
          (1 / 2 : ℝ) * (σ x) ^ 2 * f' x * f' x) x :=
      (((hσ2.const_mul (1 / 2 : ℝ)).fun_mul (hdf' x)).fun_mul (hdf x))
    have h2 : HasDerivAt (fun t => (1 / 2 : ℝ) * σ t * σ' t * (f t) ^ 2)
        (((1 / 2 : ℝ) * σ' x * σ' x + (1 / 2 : ℝ) * σ x * σ'' x) * (f x) ^ 2 +
          (1 / 2 : ℝ) * σ x * σ' x * (2 * f x * f' x)) x :=
      ((((hdσ x).const_mul (1 / 2 : ℝ)).fun_mul (hdσ' x)).fun_mul hf2)
    have h3 : HasDerivAt (fun t => (1 / 2 : ℝ) * b t * (f t) ^ 2)
        ((1 / 2 : ℝ) * b' x * (f x) ^ 2 + (1 / 2 : ℝ) * b x * (2 * f x * f' x)) x :=
      ((hdb x).const_mul (1 / 2 : ℝ)).fun_mul hf2
    refine ((h1.fun_sub h2).fun_add h3).congr_deriv ?_
    simp only [itoGen, dissipativityDensity]
    ring
  have hc1 : Continuous (fun x => itoGen b σ f' f'' x * f x) :=
    ((hb.mul hf').add ((continuous_const.mul (hσ.pow 2)).mul hf'')).mul hf
  have hc2 : Continuous (fun x => (σ x * f' x) ^ 2) := (hσ.mul hf').pow 2
  have hc3 : Continuous (fun x => dissipativityDensity b' σ σ' σ'' x * (f x) ^ 2) :=
    ((continuous_const.mul ((hσ'.pow 2).add (hσ.mul hσ''))).sub (continuous_const.mul hb')).mul
      (hf.pow 2)
  have hc_tot : Continuous (fun x =>
      itoGen b σ f' f'' x * f x + (1 / 2 : ℝ) * (σ x * f' x) ^ 2 -
        dissipativityDensity b' σ σ' σ'' x * (f x) ^ 2) :=
    (hc1.add (continuous_const.mul hc2)).sub hc3
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ (hc_tot.intervalIntegrable (-R) R)
  have hΦ_neg : Φ (-R) = 0 := by simp [Φ, hf_neg]
  have hΦ_pos : Φ R = 0 := by simp [Φ, hf_pos]
  rw [hΦ_pos, hΦ_neg, sub_self] at hftc
  have hint1 : IntervalIntegrable (fun x => itoGen b σ f' f'' x * f x) MeasureTheory.volume (-R) R :=
    hc1.intervalIntegrable (-R) R
  have hint2 : IntervalIntegrable (fun x => (1 / 2 : ℝ) * (σ x * f' x) ^ 2) MeasureTheory.volume (-R) R :=
    (hc2.const_mul (1 / 2 : ℝ)).intervalIntegrable (-R) R
  have hint3 : IntervalIntegrable (fun x => dissipativityDensity b' σ σ' σ'' x * (f x) ^ 2) MeasureTheory.volume (-R) R :=
    hc3.intervalIntegrable (-R) R
  rw [intervalIntegral.integral_sub (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul] at hftc
  linarith

-- ============================================================================
-- Section 2: Part 2 — Lumer–Phillips Quasi-Dissipativity & Resolvent Bound
-- ============================================================================

private theorem part2_dissipativity_resolvent (R ω lam : ℝ) (b b' σ σ' σ'' f f' f'' : ℝ → ℝ)
    (hR : 0 ≤ R)
    (hb : Continuous b) (hb' : Continuous b')
    (hσ : Continuous σ) (hσ' : Continuous σ') (hσ'' : Continuous σ'')
    (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'')
    (hdb : ∀ x : ℝ, HasDerivAt b (b' x) x)
    (hdσ : ∀ x : ℝ, HasDerivAt σ (σ' x) x)
    (hdσ' : ∀ x : ℝ, HasDerivAt σ' (σ'' x) x)
    (hdf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hdf' : ∀ x : ℝ, HasDerivAt f' (f'' x) x)
    (hf_neg : f (-R) = 0) (hf_pos : f R = 0)
    (hω : ∀ x ∈ Set.Icc (-R) R, dissipativityDensity b' σ σ' σ'' x ≤ ω) :
    (∫ x in (-R)..R, itoGen b σ f' f'' x * f x) ≤ ω * (∫ x in (-R)..R, (f x) ^ 2) ∧
    (ω < lam →
      (lam - ω) ^ 2 * (∫ x in (-R)..R, (f x) ^ 2) ≤
        ∫ x in (-R)..R, (lam * f x - itoGen b σ f' f'' x) ^ 2) := by
  have hR2 : -R ≤ R := by linarith
  have hid := part1_energy_identity R b b' σ σ' σ'' f f' f'' hb hb' hσ hσ' hσ'' hf hf' hf''
    hdb hdσ hdσ' hdf hdf' hf_neg hf_pos
  have hnonneg_grad : 0 ≤ ∫ x in (-R)..R, (σ x * f' x) ^ 2 :=
    intervalIntegral.integral_nonneg hR2 fun x _ => sq_nonneg _
  have hc_dens : Continuous (fun x => dissipativityDensity b' σ σ' σ'' x * (f x) ^ 2) :=
    ((continuous_const.mul ((hσ'.pow 2).add (hσ.mul hσ''))).sub (continuous_const.mul hb')).mul
      (hf.pow 2)
  have hc_fsq : Continuous (fun x => (f x) ^ 2) := hf.pow 2
  have hdens_le : (∫ x in (-R)..R, dissipativityDensity b' σ σ' σ'' x * (f x) ^ 2) ≤
      ω * (∫ x in (-R)..R, (f x) ^ 2) := by
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hR2
      (hc_dens.intervalIntegrable (-R) R)
      ((hc_fsq.const_mul ω).intervalIntegrable (-R) R)
      fun x hx => mul_le_mul_of_nonneg_right (hω x hx) (sq_nonneg _)
    rwa [intervalIntegral.integral_const_mul] at hmono
  have hdiss : (∫ x in (-R)..R, itoGen b σ f' f'' x * f x) ≤
      ω * (∫ x in (-R)..R, (f x) ^ 2) := by linarith
  refine ⟨hdiss, ?_⟩
  intro hlam
  have hc_gen : Continuous (itoGen b σ f' f'') :=
    (hb.mul hf').add ((continuous_const.mul (hσ.pow 2)).mul hf'')
  have hc_res : Continuous (fun x => lam * f x - itoGen b σ f' f'' x) :=
    (hf.const_mul lam).sub hc_gen
  have hsq_nonneg : 0 ≤ ∫ x in (-R)..R,
      ((lam * f x - itoGen b σ f' f'' x) - (lam - ω) * f x) ^ 2 :=
    intervalIntegral.integral_nonneg hR2 fun x _ => sq_nonneg _
  have hexpand : ∀ x : ℝ,
      ((lam * f x - itoGen b σ f' f'' x) - (lam - ω) * f x) ^ 2 =
        (lam * f x - itoGen b σ f' f'' x) ^ 2 +
          (-(2 * (lam - ω) * lam) + (lam - ω) ^ 2) * (f x) ^ 2 +
          (2 * (lam - ω)) * (itoGen b σ f' f'' x * f x) := by
    intro x
    ring
  simp_rw [hexpand] at hsq_nonneg
  have hint_res2 : IntervalIntegrable (fun x => (lam * f x - itoGen b σ f' f'' x) ^ 2) MeasureTheory.volume (-R) R :=
    (hc_res.pow 2).intervalIntegrable (-R) R
  have hint_fsq : IntervalIntegrable (fun x => (-(2 * (lam - ω) * lam) + (lam - ω) ^ 2) * (f x) ^ 2) MeasureTheory.volume (-R) R :=
    (hc_fsq.const_mul (-(2 * (lam - ω) * lam) + (lam - ω) ^ 2)).intervalIntegrable (-R) R
  have hint_genf : IntervalIntegrable (fun x => (2 * (lam - ω)) * (itoGen b σ f' f'' x * f x)) MeasureTheory.volume (-R) R :=
    ((hc_gen.mul hf).const_mul (2 * (lam - ω))).intervalIntegrable (-R) R
  rw [intervalIntegral.integral_add (hint_res2.add hint_fsq) hint_genf,
      intervalIntegral.integral_add hint_res2 hint_fsq,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hsq_nonneg
  have hpos : 0 < lam - ω := sub_pos.mpr hlam
  nlinarith

-- ============================================================================
-- Section 3: Part 3 — Exact Fokker–Planck L²-Adjoint & Dual Dissipativity
-- ============================================================================

private theorem part3_fokker_planck_adjoint (R ω : ℝ)
    (b b' σ σ' σ'' f f' f'' g g' g'' : ℝ → ℝ)
    (hR : 0 ≤ R)
    (hb : Continuous b) (hb' : Continuous b')
    (hσ : Continuous σ) (hσ' : Continuous σ') (hσ'' : Continuous σ'')
    (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'')
    (hg : Continuous g) (hg' : Continuous g') (hg'' : Continuous g'')
    (hdb : ∀ x : ℝ, HasDerivAt b (b' x) x)
    (hdσ : ∀ x : ℝ, HasDerivAt σ (σ' x) x)
    (hdσ' : ∀ x : ℝ, HasDerivAt σ' (σ'' x) x)
    (hdf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hdf' : ∀ x : ℝ, HasDerivAt f' (f'' x) x)
    (hdg : ∀ x : ℝ, HasDerivAt g (g' x) x)
    (hdg' : ∀ x : ℝ, HasDerivAt g' (g'' x) x)
    (hf_neg : f (-R) = 0) (hf_pos : f R = 0)
    (hg_neg : g (-R) = 0) (hg_pos : g R = 0) :
    (∫ x in (-R)..R, itoGen b σ f' f'' x * g x) =
      ∫ x in (-R)..R, f x * fokkerPlanckAdj b b' σ σ' σ'' g g' g'' x ∧
    ((∀ x ∈ Set.Icc (-R) R, dissipativityDensity b' σ σ' σ'' x ≤ ω) →
      (∫ x in (-R)..R, fokkerPlanckAdj b b' σ σ' σ'' g g' g'' x * g x) ≤
        ω * (∫ x in (-R)..R, (g x) ^ 2)) := by
  have hdual : ∀ (u u' u'' : ℝ → ℝ),
      Continuous u → Continuous u' → Continuous u'' →
      (∀ x : ℝ, HasDerivAt u (u' x) x) →
      (∀ x : ℝ, HasDerivAt u' (u'' x) x) →
      u (-R) = 0 → u R = 0 →
      (∫ x in (-R)..R, itoGen b σ u' u'' x * g x) =
        ∫ x in (-R)..R, u x * fokkerPlanckAdj b b' σ σ' σ'' g g' g'' x := by
    intro u u' u'' hu hu' hu'' hdu hdu' hu_neg hu_pos
    let Ψ : ℝ → ℝ := fun x =>
      b x * u x * g x + (1 / 2 : ℝ) * (σ x) ^ 2 * u' x * g x -
        (1 / 2 : ℝ) * (2 * σ x * σ' x * g x + (σ x) ^ 2 * g' x) * u x
    have hΨ : ∀ x ∈ Set.uIcc (-R) R,
        HasDerivAt Ψ
          (itoGen b σ u' u'' x * g x -
            u x * fokkerPlanckAdj b b' σ σ' σ'' g g' g'' x) x := by
      intro x _
      have hσ2 : HasDerivAt (fun t => (σ t) ^ 2) (2 * σ x * σ' x) x := by
        have h := (hdσ x).fun_pow 2
        simp only [Nat.cast_ofNat] at h
        exact h.congr_deriv (by ring)
      have h1 : HasDerivAt (fun t => b t * u t * g t)
          ((b' x * u x + b x * u' x) * g x + b x * u x * g' x) x :=
        ((hdb x).fun_mul (hdu x)).fun_mul (hdg x)
      have h2 : HasDerivAt (fun t => (1 / 2 : ℝ) * (σ t) ^ 2 * u' t * g t)
          (((1 / 2 : ℝ) * (2 * σ x * σ' x) * u' x + (1 / 2 : ℝ) * (σ x) ^ 2 * u'' x) * g x +
            (1 / 2 : ℝ) * (σ x) ^ 2 * u' x * g' x) x :=
        (((hσ2.const_mul (1 / 2 : ℝ)).fun_mul (hdu' x)).fun_mul (hdg x))
      have h3a : HasDerivAt (fun t => 2 * σ t * σ' t * g t)
          (((2 * σ' x) * σ' x + 2 * σ x * σ'' x) * g x + 2 * σ x * σ' x * g' x) x :=
        ((((hdσ x).const_mul 2).fun_mul (hdσ' x)).fun_mul (hdg x))
      have h3b : HasDerivAt (fun t => (σ t) ^ 2 * g' t)
          ((2 * σ x * σ' x) * g' x + (σ x) ^ 2 * g'' x) x :=
        hσ2.fun_mul (hdg' x)
      have h3 := ((h3a.fun_add h3b).const_mul (1 / 2 : ℝ)).fun_mul (hdu x)
      refine ((h1.fun_add h2).fun_sub h3).congr_deriv ?_
      simp only [itoGen, fokkerPlanckAdj]
      ring
    have hc1 : Continuous (fun x => itoGen b σ u' u'' x * g x) :=
      ((hb.mul hu').add ((continuous_const.mul (hσ.pow 2)).mul hu'')).mul hg
    have hc_adj : Continuous (fokkerPlanckAdj b b' σ σ' σ'' g g' g'') := by
      unfold fokkerPlanckAdj
      exact (((((hσ.pow 2).mul hg'').add (((hσ.const_mul 4).mul hσ').mul hg')).add
        ((((hσ'.pow 2).add (hσ.mul hσ'')).const_mul 2).mul hg)).const_mul (1 / 2 : ℝ)).sub
        ((hb'.mul hg).add (hb.mul hg'))
    have hc2 : Continuous (fun x => u x * fokkerPlanckAdj b b' σ σ' σ'' g g' g'' x) :=
      hu.mul hc_adj
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΨ
      ((hc1.sub hc2).intervalIntegrable (-R) R)
    have hΨ_neg : Ψ (-R) = 0 := by simp [Ψ, hu_neg, hg_neg]
    have hΨ_pos : Ψ R = 0 := by simp [Ψ, hu_pos, hg_pos]
    rw [hΨ_pos, hΨ_neg, sub_self,
        intervalIntegral.integral_sub (hc1.intervalIntegrable (-R) R)
          (hc2.intervalIntegrable (-R) R)] at hftc
    linarith
  refine ⟨hdual f f' f'' hf hf' hf'' hdf hdf' hf_neg hf_pos, ?_⟩
  intro hω
  have hgg := hdual g g' g'' hg hg' hg'' hdg hdg' hg_neg hg_pos
  have hcomm : (∫ x in (-R)..R, fokkerPlanckAdj b b' σ σ' σ'' g g' g'' x * g x) =
      ∫ x in (-R)..R, g x * fokkerPlanckAdj b b' σ σ' σ'' g g' g'' x :=
    intervalIntegral.integral_congr fun x _ => mul_comm _ _
  rw [hcomm, ← hgg]
  exact (part2_dissipativity_resolvent R ω (ω + 1) b b' σ σ' σ'' g g' g'' hR
    hb hb' hσ hσ' hσ'' hg hg' hg'' hdb hdσ hdσ' hdg hdg' hg_neg hg_pos hω).1

-- ============================================================================
-- Section 4: Part 4 — L² Quasi-Contraction Semigroup Norm Bound
-- ============================================================================

private theorem hasDerivAt_finset_sum {ι : Type*} (s : Finset ι)
    (f f' : ι → ℝ → ℝ) (t : ℝ)
    (h : ∀ i ∈ s, HasDerivAt (f i) (f' i t) t) :
    HasDerivAt (fun τ => ∑ i ∈ s, f i τ) (∑ i ∈ s, f' i t) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const t (0 : ℝ)
  | @insert a s ha ih =>
    have ha' : HasDerivAt (f a) (f' a t) t := h a (Finset.mem_insert_self a s)
    have hs' : HasDerivAt (fun τ => ∑ i ∈ s, f i τ) (∑ i ∈ s, f' i t) t :=
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have heq : (fun τ => ∑ i ∈ insert a s, f i τ) = (fun τ => f a τ + ∑ i ∈ s, f i τ) := by
      ext τ
      exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact ha'.fun_add hs'

private theorem part4_semigroup_bound (M : ℕ) (u u' : Fin M → ℝ → ℝ) (ω : ℝ)
    (hu : ∀ (k : Fin M) (t : ℝ), HasDerivAt (u k) (u' k t) t)
    (hdiss : ∀ t : ℝ, 0 ≤ t → (∑ k : Fin M, u' k t * u k t) ≤ ω * ∑ k : Fin M, (u k t) ^ 2) :
    ∀ t : ℝ, 0 ≤ t →
      (∑ k : Fin M, (u k t) ^ 2) ≤ Real.exp (2 * ω * t) * ∑ k : Fin M, (u k 0) ^ 2 := by
  let E : ℝ → ℝ := fun τ => ∑ k : Fin M, (u k τ) ^ 2
  have hE : ∀ τ : ℝ, HasDerivAt E (2 * ∑ k : Fin M, u' k τ * u k τ) τ := by
    intro τ
    have hsum : HasDerivAt E (∑ k : Fin M, 2 * (u' k τ * u k τ)) τ := by
      refine hasDerivAt_finset_sum Finset.univ
        (fun k r => (u k r) ^ 2) (fun k r => 2 * (u' k r * u k r)) τ ?_
      intro k _
      have h := (hu k τ).fun_pow 2
      simp only [Nat.cast_ofNat] at h
      exact h.congr_deriv (by ring)
    exact hsum.congr_deriv (by rw [Finset.mul_sum])
  let h : ℝ → ℝ := fun t => Real.exp (-(2 * ω) * t) * E t
  have hh_deriv : ∀ t : ℝ,
      HasDerivAt h (Real.exp (-(2 * ω) * t) *
        (2 * (∑ k : Fin M, u' k t * u k t) - (2 * ω) * E t)) t := by
    intro t
    have hexp : HasDerivAt (fun τ => Real.exp (-(2 * ω) * τ))
        (Real.exp (-(2 * ω) * t) * (-(2 * ω))) t := by
      have hlin : HasDerivAt (fun τ => -(2 * ω) * τ) (-(2 * ω)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(2 * ω))
      simpa using hlin.exp
    exact (hexp.fun_mul (hE t)).congr_deriv (by ring)
  have hcont : ContinuousOn h (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt).continuousOn
  have hdiff : DifferentiableOn ℝ h (interior (Set.Ici (0 : ℝ))) := fun t _ =>
    (hh_deriv t).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ t ∈ interior (Set.Ici (0 : ℝ)), deriv h t ≤ 0 := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    rw [(hh_deriv t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith [hdiss t ht0])
  have hanti : AntitoneOn h (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff hnonpos
  intro t ht
  have hle0 : h t ≤ h 0 := hanti (le_refl (0 : ℝ)) ht ht
  have h0_val : h 0 = E 0 := by simp [h]
  rw [h0_val] at hle0
  have hmul_pos := mul_le_mul_of_nonneg_left hle0 (le_of_lt (Real.exp_pos (2 * ω * t)))
  have hcancel : Real.exp (2 * ω * t) * h t = E t := by
    simp only [h, ← mul_assoc, ← Real.exp_add]
    have hzero : 2 * ω * t + -(2 * ω) * t = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  rwa [hcancel] at hmul_pos

end OMA.P_mo_478984

theorem OMA.solution : type_of% @OMA.S_mo_478984.main :=
  ⟨OMA.P_mo_478984.part1_energy_identity,
   OMA.P_mo_478984.part2_dissipativity_resolvent,
   OMA.P_mo_478984.part3_fokker_planck_adjoint,
   OMA.P_mo_478984.part4_semigroup_bound⟩
