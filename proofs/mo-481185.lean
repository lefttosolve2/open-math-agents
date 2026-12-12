import OMAStatements.S_mo_481185

namespace OMA.P_mo_481185

open OMA.S_mo_481185

/-! ### Elementary derivative rules (zero extra imports) -/

private lemma hasDerivAt_const_mul' {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => c * f t) (c * f') x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hf' := (hasDerivAt_iff_tendsto_slope_zero.mp hf).const_mul c
  refine hf'.congr' ?_
  filter_upwards with t
  simp only [smul_eq_mul]
  ring

private lemma hasDerivAt_mul' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hf' := hasDerivAt_iff_tendsto_slope_zero.mp hf
  have hg' := hasDerivAt_iff_tendsto_slope_zero.mp hg
  have hgc : Filter.Tendsto (fun t : ℝ => g (x + t)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (g x)) := by
    have hadd : Filter.Tendsto (fun t : ℝ => x + t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds x) := by
      have h1 : Filter.Tendsto (fun t : ℝ => x + t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (x + 0)) :=
        ((continuous_const_add x).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1
    exact hg.continuousAt.tendsto.comp hadd
  have hlim := (hf'.mul hgc).add (hg'.const_mul (f x))
  refine hlim.congr' ?_
  filter_upwards with t
  simp only [smul_eq_mul]
  ring

private lemma hasDerivAt_sq' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => f t ^ 2) (2 * f x * f') x := by
  have h := hasDerivAt_mul' hf hf
  have hfn : (fun t => f t ^ 2) = fun t => f t * f t := by ext t; ring
  have hv : f' * f x + f x * f' = 2 * f x * f' := by ring
  rw [hfn, ← hv]
  exact h

private lemma hasDerivAt_cube' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => f t ^ 3) (3 * f x ^ 2 * f') x := by
  have h := hasDerivAt_mul' hf (hasDerivAt_sq' hf)
  have hfn : (fun t => f t ^ 3) = fun t => f t * f t ^ 2 := by ext t; ring
  have hv : f' * f x ^ 2 + f x * (2 * f x * f') = 3 * f x ^ 2 * f' := by ring
  rw [hfn, ← hv]
  exact h

private lemma hasDerivAt_inv' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hne : f x ≠ 0) :
    HasDerivAt (fun t => (f t)⁻¹) (-f' / f x ^ 2) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hf' := hasDerivAt_iff_tendsto_slope_zero.mp hf
  have hfc : Filter.Tendsto (fun t : ℝ => f (x + t)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (f x)) := by
    have hadd : Filter.Tendsto (fun t : ℝ => x + t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds x) := by
      have h1 : Filter.Tendsto (fun t : ℝ => x + t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (x + 0)) :=
        ((continuous_const_add x).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1
    exact hf.continuousAt.tendsto.comp hadd
  have hden : Filter.Tendsto (fun t : ℝ => f (x + t) * f x)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (f x ^ 2)) := by
    simpa [sq] using hfc.mul_const (f x)
  have hlim : Filter.Tendsto
      (fun t : ℝ => -(t⁻¹ • (f (x + t) - f x)) / (f (x + t) * f x))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-f' / f x ^ 2)) :=
    (hf'.neg).div hden (pow_ne_zero 2 hne)
  refine hlim.congr' ?_
  filter_upwards [hfc.eventually_ne hne] with t ht
  simp only [smul_eq_mul]
  field_simp [ht, hne]
  ring

private lemma hasDerivAt_const_div' {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ)
    (hf : HasDerivAt f f' x) (hne : f x ≠ 0) :
    HasDerivAt (fun t => c / f t) (c * (-f' / f x ^ 2)) x := by
  have h := hasDerivAt_const_mul' c (hasDerivAt_inv' hf hne)
  simpa [div_eq_mul_inv] using h

private lemma hasDerivAt_div' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hne : g x ≠ 0) :
    HasDerivAt (fun t => f t / g t) ((f' * g x - f x * g') / g x ^ 2) x := by
  have h := hasDerivAt_mul' hf (hasDerivAt_inv' hg hne)
  have hfn : (fun t => f t / g t) = fun t => f t * (g t)⁻¹ := by
    ext t
    rw [div_eq_mul_inv]
  have hv : f' * (g x)⁻¹ + f x * (-g' / g x ^ 2) = (f' * g x - f x * g') / g x ^ 2 := by
    field_simp [hne]
    ring
  rw [hfn, ← hv]
  exact h

/-! ### Part 1: Bogomol'nyi bound and second-variation nullity -/

private lemma hodgeStar4_involutive (F : Fin 6 → ℝ) :
    hodgeStar4 (hodgeStar4 F) = F := by
  ext i
  fin_cases i <;> rfl

private lemma bogomolnyi_identity (F : Fin 6 → ℝ) :
    formNormSq F - formInner F (hodgeStar4 F) = 2 * formNormSq (asdPart F) := by
  unfold formNormSq formInner asdPart hodgeStar4
  simp [Fin.sum_univ_six]
  ring

private lemma formNormSq_eq_zero_iff (G : Fin 6 → ℝ) :
    formNormSq G = 0 ↔ ∀ i : Fin 6, G i = 0 := by
  unfold formNormSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (G i))]
  simp

private lemma asdPart_eq_zero_iff (F : Fin 6 → ℝ) :
    (∀ i : Fin 6, asdPart F i = 0) ↔ hodgeStar4 F = F := by
  constructor
  · intro h
    ext i
    have hi := h i
    unfold asdPart at hi
    linarith
  · intro h i
    unfold asdPart
    rw [h]
    ring

private lemma bogomolnyi_equality_iff (F : Fin 6 → ℝ) :
    formNormSq F = formInner F (hodgeStar4 F) ↔ hodgeStar4 F = F := by
  have hid := bogomolnyi_identity F
  constructor
  · intro h
    have h0 : formNormSq (asdPart F) = 0 := by linarith
    exact (asdPart_eq_zero_iff F).mp ((formNormSq_eq_zero_iff (asdPart F)).mp h0)
  · intro h
    have h0 : formNormSq (asdPart F) = 0 :=
      (formNormSq_eq_zero_iff (asdPart F)).mpr ((asdPart_eq_zero_iff F).mpr h)
    linarith

private lemma hasDerivAt_hodgeStar4 {F F' : ℝ → Fin 6 → ℝ} {t : ℝ}
    (hF : ∀ i : Fin 6, HasDerivAt (fun s => F s i) (F' t i) t) (i : Fin 6) :
    HasDerivAt (fun s => hodgeStar4 (F s) i) (hodgeStar4 (F' t) i) t := by
  fin_cases i
  · exact hF 3
  · exact hF 4
  · exact hF 5
  · exact hF 0
  · exact hF 1
  · exact hF 2

private lemma continuousAt_hodgeStar4 {F' : ℝ → Fin 6 → ℝ} {t : ℝ}
    (hF' : ∀ i : Fin 6, ContinuousAt (fun s => F' s i) t) (i : Fin 6) :
    ContinuousAt (fun s => hodgeStar4 (F' s) i) t := by
  fin_cases i
  · exact hF' 3
  · exact hF' 4
  · exact hF' 5
  · exact hF' 0
  · exact hF' 1
  · exact hF' 2

private lemma hasDerivAt_asdPart {F F' : ℝ → Fin 6 → ℝ} {t : ℝ}
    (hF : ∀ i : Fin 6, HasDerivAt (fun s => F s i) (F' t i) t) (i : Fin 6) :
    HasDerivAt (fun s => asdPart (F s) i) (asdPart (F' t) i) t := by
  unfold asdPart
  have h := hasDerivAt_const_mul' (2⁻¹ : ℝ) ((hF i).sub (hasDerivAt_hodgeStar4 hF i))
  simpa [div_eq_inv_mul] using h

private lemma continuousAt_asdPart {F' : ℝ → Fin 6 → ℝ} {t : ℝ}
    (hF' : ∀ i : Fin 6, ContinuousAt (fun s => F' s i) t) (i : Fin 6) :
    ContinuousAt (fun s => asdPart (F' s) i) t := by
  unfold asdPart
  exact ((hF' i).sub (continuousAt_hodgeStar4 hF' i)).div_const 2

private lemma hasDerivAt_formNormSq_const_charge {F F' : ℝ → Fin 6 → ℝ} {Q : ℝ}
    (hF : ∀ t : ℝ, ∀ i : Fin 6, HasDerivAt (fun s => F s i) (F' t i) t)
    (hQ : ∀ t : ℝ, formInner (F t) (hodgeStar4 (F t)) = Q) (t : ℝ) :
    HasDerivAt (fun s => formNormSq (F s))
      (4 * formInner (asdPart (F t)) (asdPart (F' t))) t := by
  have heq : (fun s => formNormSq (F s)) =
      fun s => Q + 2 * formNormSq (asdPart (F s)) := by
    ext s
    have := bogomolnyi_identity (F s)
    have := hQ s
    linarith
  rw [heq]
  have hsum : HasDerivAt (fun s => ∑ i : Fin 6, asdPart (F s) i ^ 2)
      (∑ i : Fin 6, 2 * asdPart (F t) i * asdPart (F' t) i) t := by
    have hterm : ∀ i : Fin 6, HasDerivAt (fun s => asdPart (F s) i ^ 2)
        (2 * asdPart (F t) i * asdPart (F' t) i) t :=
      fun i => hasDerivAt_sq' (hasDerivAt_asdPart (hF t) i)
    simpa using HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 6))) (fun i _ => hterm i)
  have h2 := (hasDerivAt_const_mul' 2 hsum).const_add Q
  have hval : 2 * (∑ i : Fin 6, 2 * asdPart (F t) i * asdPart (F' t) i) =
      4 * formInner (asdPart (F t)) (asdPart (F' t)) := by
    unfold formInner
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simpa [formNormSq, hval] using h2

private lemma hasDerivAt_second_variation_zero {F F' : ℝ → Fin 6 → ℝ}
    (hF : ∀ t : ℝ, ∀ i : Fin 6, HasDerivAt (fun s => F s i) (F' t i) t)
    (hF'cont : ∀ i : Fin 6, ContinuousAt (fun s => F' s i) 0)
    (hSD0 : hodgeStar4 (F 0) = F 0) :
    HasDerivAt (fun t => 4 * formInner (asdPart (F t)) (asdPart (F' t)))
      (4 * formNormSq (asdPart (F' 0))) 0 := by
  have hasd0 : ∀ i : Fin 6, asdPart (F 0) i = 0 := (asdPart_eq_zero_iff (F 0)).mpr hSD0
  have hterm : ∀ i : Fin 6, HasDerivAt (fun t => asdPart (F t) i * asdPart (F' t) i)
      (asdPart (F' 0) i ^ 2) 0 := by
    intro i
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h1 := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_asdPart (hF 0) i)
    have h2 : Filter.Tendsto (fun t => asdPart (F' t) i) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds (asdPart (F' 0) i)) :=
      (continuousAt_asdPart hF'cont i).tendsto.mono_left nhdsWithin_le_nhds
    have hprod := h1.mul h2
    have hfn : (fun t : ℝ => t⁻¹ • (asdPart (F (0 + t)) i * asdPart (F' (0 + t)) i -
        asdPart (F 0) i * asdPart (F' 0) i)) =
        fun t : ℝ => (t⁻¹ • (asdPart (F (0 + t)) i - asdPart (F 0) i)) * asdPart (F' t) i := by
      ext t
      simp [hasd0 i, smul_eq_mul, mul_assoc]
    rw [hfn, sq]
    exact hprod
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 6))) (fun i _ => hterm i)
  simpa [formInner, formNormSq] using hasDerivAt_const_mul' 4 hsum

/-! ### Part 2: Conformal scale invariance of the BPST k = 1 instanton action -/

private noncomputable def bpstAntideriv (lam r : ℝ) : ℝ :=
  -(lam ^ 4 / (4 * (lam ^ 2 + r ^ 2) ^ 2)) + lam ^ 6 / (6 * (lam ^ 2 + r ^ 2) ^ 3)

private lemma bpst_denom_pos {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    0 < lam ^ 2 + r ^ 2 := by
  positivity

private lemma hasDerivAt_bpstAntideriv {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    HasDerivAt (bpstAntideriv lam) (lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4) r := by
  have hd : lam ^ 2 + r ^ 2 ≠ 0 := (bpst_denom_pos hlam r).ne'
  have hu : HasDerivAt (fun x : ℝ => lam ^ 2 + x ^ 2) (2 * r) r := by
    have hsq := hasDerivAt_sq' (hasDerivAt_id r)
    simpa [mul_one] using hsq.const_add (lam ^ 2)
  have h1 : HasDerivAt (fun x : ℝ => -(lam ^ 4 / (4 * (lam ^ 2 + x ^ 2) ^ 2)))
      (-(lam ^ 4 * (-(4 * (2 * (lam ^ 2 + r ^ 2) * (2 * r))) /
        (4 * (lam ^ 2 + r ^ 2) ^ 2) ^ 2))) r := by
    have hp := hasDerivAt_const_mul' 4 (hasDerivAt_sq' hu)
    have hne : 4 * (lam ^ 2 + r ^ 2) ^ 2 ≠ 0 := by positivity
    exact (hasDerivAt_const_div' (lam ^ 4) hp hne).neg
  have h2 : HasDerivAt (fun x : ℝ => lam ^ 6 / (6 * (lam ^ 2 + x ^ 2) ^ 3))
      (lam ^ 6 * (-(6 * (3 * (lam ^ 2 + r ^ 2) ^ 2 * (2 * r))) /
        (6 * (lam ^ 2 + r ^ 2) ^ 3) ^ 2)) r := by
    have hp := hasDerivAt_const_mul' 6 (hasDerivAt_cube' hu)
    have hne : 6 * (lam ^ 2 + r ^ 2) ^ 3 ≠ 0 := by positivity
    exact hasDerivAt_const_div' (lam ^ 6) hp hne
  have hsum := h1.add h2
  have hval :
      -(lam ^ 4 * (-(4 * (2 * (lam ^ 2 + r ^ 2) * (2 * r))) /
        (4 * (lam ^ 2 + r ^ 2) ^ 2) ^ 2)) +
      lam ^ 6 * (-(6 * (3 * (lam ^ 2 + r ^ 2) ^ 2 * (2 * r))) /
        (6 * (lam ^ 2 + r ^ 2) ^ 3) ^ 2) =
      lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4 := by
    field_simp [hd]
    ring
  rw [hval] at hsum
  exact hsum

private lemma bpst_integral_eq {lam : ℝ} (hlam : 0 < lam) (R : ℝ) :
    (∫ r in (0 : ℝ)..R, lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4) =
      1 / 12 - lam ^ 4 * (3 * R ^ 2 + lam ^ 2) / (12 * (lam ^ 2 + R ^ 2) ^ 3) := by
  have hint : IntervalIntegrable (fun r : ℝ => lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4)
      MeasureTheory.volume 0 R := by
    apply Continuous.intervalIntegrable
    refine Continuous.div ?_ ?_ (fun r => by positivity)
    · exact continuous_const.mul (continuous_pow 3)
    · exact (continuous_const.add (continuous_pow 2)).pow 4
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hasDerivAt_bpstAntideriv hlam r) hint]
  unfold bpstAntideriv
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hd : lam ^ 2 + R ^ 2 ≠ 0 := (bpst_denom_pos hlam R).ne'
  field_simp [hlam0, hd]
  ring

private lemma bpst_integral_tendsto {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto
      (fun R : ℝ => ∫ r in (0 : ℝ)..R, lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4)
      Filter.atTop (nhds (1 / 12 : ℝ)) := by
  have hrem : Filter.Tendsto
      (fun R : ℝ => lam ^ 4 * (3 * R ^ 2 + lam ^ 2) / (12 * (lam ^ 2 + R ^ 2) ^ 3))
      Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto (fun R : ℝ => lam ^ 4 / 4 * R⁻¹) Filter.atTop (nhds 0) := by
      have h := tendsto_inv_atTop_zero.const_mul (lam ^ 4 / 4)
      rw [mul_zero] at h
      exact h
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R _
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      have hden : 0 < lam ^ 2 + R ^ 2 := bpst_denom_pos hlam R
      have hnum : 3 * R ^ 2 + lam ^ 2 ≤ 3 * (lam ^ 2 + R ^ 2) := by nlinarith
      have h1 : lam ^ 4 * (3 * R ^ 2 + lam ^ 2) / (12 * (lam ^ 2 + R ^ 2) ^ 3) ≤
          lam ^ 4 / (4 * (lam ^ 2 + R ^ 2) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpos : 0 < 4 * lam ^ 4 * (lam ^ 2 + R ^ 2) ^ 2 := by positivity
        nlinarith
      have hRsq : R ≤ (lam ^ 2 + R ^ 2) ^ 2 := by
        have hR1 : R ≤ R ^ 2 := by nlinarith
        have hR2 : R ^ 2 ≤ lam ^ 2 + R ^ 2 := by nlinarith
        nlinarith
      have h2 : lam ^ 4 / (4 * (lam ^ 2 + R ^ 2) ^ 2) ≤ lam ^ 4 / 4 * R⁻¹ := by
        rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos hlam 4]
      exact h1.trans h2
  have hsub : Filter.Tendsto
      (fun R : ℝ => (1 / 12 : ℝ) -
        lam ^ 4 * (3 * R ^ 2 + lam ^ 2) / (12 * (lam ^ 2 + R ^ 2) ^ 3))
      Filter.atTop (nhds (1 / 12 : ℝ)) := by
    simpa using tendsto_const_nhds.sub hrem
  refine hsub.congr' ?_
  filter_upwards with R
  exact (bpst_integral_eq hlam R).symm

/-! ### Part 3: Explicit 4D harmonicity of the 't Hooft k-instanton potential -/

private lemma distSq4_pos_of_ne {x y : Fin 4 → ℝ} (h : x ≠ y) :
    0 < distSq4 x y := by
  have hex : ∃ μ : Fin 4, x μ ≠ y μ := by
    by_contra hall
    push Not at hall
    exact h (funext hall)
  rcases hex with ⟨μ, hμ⟩
  have hpos : 0 < (x μ - y μ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hμ)
  unfold distSq4
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun ν _ => sq_nonneg (x ν - y ν)) (Finset.mem_univ μ))

private lemma distSq4_update (x y : Fin 4 → ℝ) (μ : Fin 4) (s : ℝ) :
    distSq4 (Function.update x μ s) y =
      (s - y μ) ^ 2 + ∑ ν ∈ Finset.univ.erase μ, (x ν - y ν) ^ 2 := by
  unfold distSq4
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ)]
  simp only [Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro ν hν
  simp [Function.update_of_ne (Finset.ne_of_mem_erase hν)]

private lemma hasDerivAt_distSq4_update (x y : Fin 4 → ℝ) (μ : Fin 4) :
    HasDerivAt (fun s => distSq4 (Function.update x μ s) y) (2 * (x μ - y μ)) (x μ) := by
  have heq : (fun s => distSq4 (Function.update x μ s) y) =
      fun s => (s - y μ) ^ 2 + ∑ ν ∈ Finset.univ.erase μ, (x ν - y ν) ^ 2 := by
    ext s
    exact distSq4_update x y μ s
  rw [heq]
  have h1 : HasDerivAt (fun s => s - y μ) 1 (x μ) := (hasDerivAt_id (x μ)).sub_const (y μ)
  have h2 := (hasDerivAt_sq' h1).add_const (∑ ν ∈ Finset.univ.erase μ, (x ν - y ν) ^ 2)
  simpa [mul_one] using h2

private lemma hasDerivAt_tHooft_term {p : Fin 4 → ℝ} (lam : ℝ) {x : Fin 4 → ℝ}
    (hx : x ≠ p) (μ : Fin 4) :
    HasDerivAt (fun s => lam ^ 2 / distSq4 (Function.update x μ s) p)
      (-(2 * lam ^ 2 * (x μ - p μ) / distSq4 x p ^ 2)) (x μ) := by
  have hne : distSq4 (Function.update x μ (x μ)) p ≠ 0 := by
    simpa [Function.update_eq_self] using (distSq4_pos_of_ne hx).ne'
  have h := hasDerivAt_const_div' (lam ^ 2) (hasDerivAt_distSq4_update x p μ) hne
  have hval : lam ^ 2 * (-(2 * (x μ - p μ)) / distSq4 (Function.update x μ (x μ)) p ^ 2) =
      -(2 * lam ^ 2 * (x μ - p μ) / distSq4 x p ^ 2) := by
    simp only [Function.update_eq_self]
    ring
  rw [hval] at h
  exact h

private lemma hasDerivAt_tHooft_second_term {p : Fin 4 → ℝ} (lam : ℝ) {x : Fin 4 → ℝ}
    (hx : x ≠ p) (μ : Fin 4) :
    HasDerivAt
      (fun s => -(2 * lam ^ 2 * (Function.update x μ s μ - p μ) /
        distSq4 (Function.update x μ s) p ^ 2))
      (2 * lam ^ 2 * (4 * (x μ - p μ) ^ 2 - distSq4 x p) / distSq4 x p ^ 3)
      (x μ) := by
  have hd_pos : 0 < distSq4 x p := distSq4_pos_of_ne hx
  have hd_ne : distSq4 x p ≠ 0 := hd_pos.ne'
  have hnum : HasDerivAt (fun s => 2 * lam ^ 2 * (s - p μ)) (2 * lam ^ 2) (x μ) := by
    simpa using hasDerivAt_const_mul' (2 * lam ^ 2) ((hasDerivAt_id (x μ)).sub_const (p μ))
  have hden : HasDerivAt (fun s => distSq4 (Function.update x μ s) p ^ 2)
      (2 * distSq4 x p * (2 * (x μ - p μ))) (x μ) := by
    have h := hasDerivAt_sq' (hasDerivAt_distSq4_update x p μ)
    simpa [Function.update_eq_self] using h
  have hden_ne : distSq4 (Function.update x μ (x μ)) p ^ 2 ≠ 0 := by
    simp only [Function.update_eq_self]
    positivity
  have hq := (hasDerivAt_div' hnum hden hden_ne).neg
  have hfun : (fun s => -(2 * lam ^ 2 * (Function.update x μ s μ - p μ) /
      distSq4 (Function.update x μ s) p ^ 2)) =
      fun s => -(2 * lam ^ 2 * (s - p μ) / distSq4 (Function.update x μ s) p ^ 2) := by
    ext s
    simp [Function.update_self]
  rw [hfun]
  have hval :
      -((2 * lam ^ 2 * distSq4 (Function.update x μ (x μ)) p ^ 2 -
        2 * lam ^ 2 * (x μ - p μ) * (2 * distSq4 x p * (2 * (x μ - p μ)))) /
        (distSq4 (Function.update x μ (x μ)) p ^ 2) ^ 2) =
      2 * lam ^ 2 * (4 * (x μ - p μ) ^ 2 - distSq4 x p) / distSq4 x p ^ 3 := by
    simp only [Function.update_eq_self]
    field_simp [hd_ne]
    ring
  rw [hval] at hq
  exact hq

private lemma tHooft_laplacian_zero {k : ℕ} (p : Fin k → Fin 4 → ℝ) (lam : Fin k → ℝ)
    (x : Fin 4 → ℝ) :
    (∑ μ : Fin 4, ∑ a : Fin k,
      2 * lam a ^ 2 * (4 * (x μ - p a μ) ^ 2 - distSq4 x (p a)) /
        distSq4 x (p a) ^ 3) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  rw [← Finset.sum_div, ← Finset.mul_sum]
  have hzero : (∑ μ : Fin 4, (4 * (x μ - p a μ) ^ 2 - distSq4 x (p a))) = 0 := by
    unfold distSq4
    simp [Fin.sum_univ_four]
  rw [hzero, mul_zero, zero_div]

/-! ### Part 4: Linear independence of the 5k 't Hooft deformations -/

private lemma distSq4_probe_self (y : Fin 4 → ℝ) (μ : Fin 4) (ε : ℝ) :
    distSq4 (Function.update y μ (y μ + ε)) y = ε ^ 2 := by
  rw [distSq4_update]
  simp

private lemma continuousAt_distSq4_probe (y z : Fin 4 → ℝ) (μ : Fin 4) :
    ContinuousAt (fun ε : ℝ => distSq4 (Function.update y μ (y μ + ε)) z) 0 := by
  have heq : (fun ε : ℝ => distSq4 (Function.update y μ (y μ + ε)) z) =
      fun ε : ℝ => (y μ + ε - z μ) ^ 2 + ∑ ν ∈ Finset.univ.erase μ, (y ν - z ν) ^ 2 := by
    ext ε
    exact distSq4_update y z μ (y μ + ε)
  rw [heq]
  exact (((continuous_const.add continuous_id).sub continuous_const).pow 2).add continuous_const
    |>.continuousAt

private lemma eventually_probe_avoids {k : ℕ} (p : Fin k → Fin 4 → ℝ)
    (hp : Function.Injective p) (a₀ : Fin k) (μ₀ : Fin 4) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ b : Fin k, Function.update (p a₀) μ₀ (p a₀ μ₀ + ε) ≠ p b := by
  rw [Filter.eventually_all]
  intro b
  by_cases hba : b = a₀
  · subst hba
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    intro h
    have hμ := congrFun h μ₀
    simp only [Function.update_self] at hμ
    linarith
  · have hne : p a₀ ≠ p b := fun h => hba (hp h).symm
    have hpos : 0 < distSq4 (p a₀) (p b) := distSq4_pos_of_ne hne
    have hcont : Filter.Tendsto
        (fun ε : ℝ => distSq4 (Function.update (p a₀) μ₀ (p a₀ μ₀ + ε)) (p b))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (distSq4 (p a₀) (p b))) := by
      have hc := (continuousAt_distSq4_probe (p a₀) (p b) μ₀).tendsto
      simpa [Function.update_eq_self] using hc.mono_left nhdsWithin_le_nhds
    filter_upwards [hcont.eventually (Ioi_mem_nhds hpos)] with ε hε hEq
    rw [hEq] at hε
    have hz : distSq4 (p b) (p b) = 0 := by
      unfold distSq4
      simp
    linarith

private lemma tendsto_mul_other_scale {k : ℕ} (p : Fin k → Fin 4 → ℝ) (lam : Fin k → ℝ)
    (hp : Function.Injective p) {a₀ b : Fin k} (hba : b ≠ a₀) (μ₀ : Fin 4)
    (c : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun ε : ℝ => ε ^ n * (c * tHooftScaleDef p lam b
        (Function.update (p a₀) μ₀ (p a₀ μ₀ + ε))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hne : p a₀ ≠ p b := fun h => hba (hp h).symm
  have hd_ne : distSq4 (p a₀) (p b) ≠ 0 := (distSq4_pos_of_ne hne).ne'
  have hden : ContinuousAt
      (fun ε : ℝ => distSq4 (Function.update (p a₀) μ₀ (p a₀ μ₀ + ε)) (p b)) 0 :=
    continuousAt_distSq4_probe (p a₀) (p b) μ₀
  have hdef : ContinuousAt
      (fun ε : ℝ => c * tHooftScaleDef p lam b
        (Function.update (p a₀) μ₀ (p a₀ μ₀ + ε))) 0 := by
    unfold tHooftScaleDef
    refine continuousAt_const.mul (continuousAt_const.div hden ?_)
    simpa [Function.update_eq_self] using hd_ne
  have hpow : Filter.Tendsto (fun ε : ℝ => ε ^ n) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Filter.Tendsto (fun ε : ℝ => ε ^ n) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ n)) :=
      ((continuous_pow n).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa [zero_pow (by omega : n ≠ 0)] using h1
  simpa using hpow.mul (hdef.tendsto.mono_left nhdsWithin_le_nhds)

private lemma tendsto_mul_other_center {k : ℕ} (p : Fin k → Fin 4 → ℝ) (lam : Fin k → ℝ)
    (hp : Function.Injective p) {a₀ b : Fin k} (hba : b ≠ a₀) (μ₀ μ : Fin 4)
    (c : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ => ε ^ 3 * (c * tHooftCenterDef p lam b μ
        (Function.update (p a₀) μ₀ (p a₀ μ₀ + ε))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hne : p a₀ ≠ p b := fun h => hba (hp h).symm
  have hd_ne : distSq4 (p a₀) (p b) ≠ 0 := (distSq4_pos_of_ne hne).ne'
  have hden : ContinuousAt
      (fun ε : ℝ => distSq4 (Function.update (p a₀) μ₀ (p a₀ μ₀ + ε)) (p b) ^ 2) 0 :=
    (continuousAt_distSq4_probe (p a₀) (p b) μ₀).pow 2
  have hcoord : ContinuousAt
      (fun ε : ℝ => Function.update (p a₀) μ₀ (p a₀ μ₀ + ε) μ - p b μ) 0 := by
    by_cases hμ : μ = μ₀
    · subst hμ
      simp only [Function.update_self]
      exact ((continuous_const.add continuous_id).sub continuous_const).continuousAt
    · simp only [Function.update_of_ne hμ]
      exact continuousAt_const
  have hdef : ContinuousAt
      (fun ε : ℝ => c * tHooftCenterDef p lam b μ
        (Function.update (p a₀) μ₀ (p a₀ μ₀ + ε))) 0 := by
    unfold tHooftCenterDef
    refine continuousAt_const.mul ((continuousAt_const.mul hcoord).div hden ?_)
    simpa [Function.update_eq_self] using pow_ne_zero 2 hd_ne
  have hpow : Filter.Tendsto (fun ε : ℝ => ε ^ 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Filter.Tendsto (fun ε : ℝ => ε ^ 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ 3)) :=
      ((continuous_pow 3).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h1
  simpa using hpow.mul (hdef.tendsto.mono_left nhdsWithin_le_nhds)

private lemma tHooft_deformations_linIndep {k : ℕ} (p : Fin k → Fin 4 → ℝ) (lam : Fin k → ℝ)
    (hp : Function.Injective p) (hlam : ∀ a : Fin k, 0 < lam a)
    (α : Fin k → ℝ) (β : Fin k → Fin 4 → ℝ)
    (hlin : ∀ x : Fin 4 → ℝ, (∀ a : Fin k, x ≠ p a) →
      (∑ a : Fin k, α a * tHooftScaleDef p lam a x) +
        (∑ a : Fin k, ∑ μ : Fin 4, β a μ * tHooftCenterDef p lam a μ x) = 0) :
    (∀ a : Fin k, α a = 0) ∧ (∀ a : Fin k, ∀ μ : Fin 4, β a μ = 0) := by
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hβ : ∀ a₀ : Fin k, ∀ μ₀ : Fin 4, β a₀ μ₀ = 0 := by
    intro a₀ μ₀
    let x : ℝ → Fin 4 → ℝ := fun ε => Function.update (p a₀) μ₀ (p a₀ μ₀ + ε)
    have ht_scale : Filter.Tendsto
        (fun ε : ℝ => ∑ a : Fin k, ε ^ 3 * (α a * tHooftScaleDef p lam a (x ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hsum : Filter.Tendsto
          (fun ε : ℝ => ∑ a : Fin k, ε ^ 3 * (α a * tHooftScaleDef p lam a (x ε)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ _a : Fin k, (0 : ℝ))) := by
        apply tendsto_finsetSum
        intro a _
        by_cases ha : a = a₀
        · subst ha
          have hlim : Filter.Tendsto (fun ε : ℝ => 2 * α a * lam a * ε)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            have hid : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) :=
              (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
            simpa using hid.const_mul (2 * α a * lam a)
          refine hlim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          have hε0 : ε ≠ 0 := hε.ne'
          change 2 * α a * lam a * ε = ε ^ 3 * (α a * tHooftScaleDef p lam a (x ε))
          unfold tHooftScaleDef
          dsimp only [x]
          rw [distSq4_probe_self]
          field_simp [hε0]
        · exact tendsto_mul_other_scale p lam hp ha μ₀ (α a) 3 (by omega)
      simpa using hsum
    have ht_center : Filter.Tendsto
        (fun ε : ℝ => ∑ a : Fin k, ∑ μ : Fin 4,
          ε ^ 3 * (β a μ * tHooftCenterDef p lam a μ (x ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * β a₀ μ₀ * lam a₀ ^ 2)) := by
      have heq_sum : ∀ ε : ℝ,
          (∑ a : Fin k, ∑ μ : Fin 4, ε ^ 3 * (β a μ * tHooftCenterDef p lam a μ (x ε))) =
          (∑ μ : Fin 4, ε ^ 3 * (β a₀ μ * tHooftCenterDef p lam a₀ μ (x ε))) +
          ∑ b ∈ Finset.univ.erase a₀, ∑ μ : Fin 4,
            ε ^ 3 * (β b μ * tHooftCenterDef p lam b μ (x ε)) := by
        intro ε
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
      simp_rw [heq_sum]
      have hself : Filter.Tendsto
          (fun ε : ℝ => ∑ μ : Fin 4, ε ^ 3 * (β a₀ μ * tHooftCenterDef p lam a₀ μ (x ε)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * β a₀ μ₀ * lam a₀ ^ 2)) := by
        have hconst : Filter.Tendsto (fun _ : ℝ => 2 * β a₀ μ₀ * lam a₀ ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * β a₀ μ₀ * lam a₀ ^ 2)) :=
          tendsto_const_nhds
        refine hconst.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hε0 : ε ≠ 0 := hε.ne'
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ₀)]
        have hother : ∑ μ ∈ Finset.univ.erase μ₀,
            ε ^ 3 * (β a₀ μ * tHooftCenterDef p lam a₀ μ (x ε)) = 0 := by
          apply Finset.sum_eq_zero
          intro μ hμ
          unfold tHooftCenterDef
          dsimp only [x]
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hμ)]
          simp
        rw [hother, add_zero]
        unfold tHooftCenterDef
        dsimp only [x]
        rw [Function.update_self, distSq4_probe_self]
        field_simp [hε0]
        ring
      have hrest : Filter.Tendsto
          (fun ε : ℝ => ∑ b ∈ Finset.univ.erase a₀, ∑ μ : Fin 4,
            ε ^ 3 * (β b μ * tHooftCenterDef p lam b μ (x ε)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hsum1 : Filter.Tendsto
            (fun ε : ℝ => ∑ b ∈ Finset.univ.erase a₀, ∑ μ : Fin 4,
              ε ^ 3 * (β b μ * tHooftCenterDef p lam b μ (x ε)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ _b ∈ Finset.univ.erase a₀, (0 : ℝ))) := by
          apply tendsto_finsetSum
          intro b hb
          have hsum2 : Filter.Tendsto
              (fun ε : ℝ => ∑ μ : Fin 4, ε ^ 3 * (β b μ * tHooftCenterDef p lam b μ (x ε)))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ _μ : Fin 4, (0 : ℝ))) := by
            apply tendsto_finsetSum
            intro μ _
            exact tendsto_mul_other_center p lam hp (Finset.ne_of_mem_erase hb) μ₀ μ (β b μ)
          simpa using hsum2
        simpa using hsum1
      simpa using hself.add hrest
    have htotal := ht_scale.add ht_center
    have hzero : Filter.Tendsto
        (fun ε : ℝ =>
          (∑ a : Fin k, ε ^ 3 * (α a * tHooftScaleDef p lam a (x ε))) +
          (∑ a : Fin k, ∑ μ : Fin 4, ε ^ 3 * (β a μ * tHooftCenterDef p lam a μ (x ε))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_probe_avoids p hp a₀ μ₀] with ε hε
      have hlinε := hlin (x ε) hε
      have hmul : ε ^ 3 * ((∑ a : Fin k, α a * tHooftScaleDef p lam a (x ε)) +
          (∑ a : Fin k, ∑ μ : Fin 4, β a μ * tHooftCenterDef p lam a μ (x ε))) = 0 := by
        rw [hlinε, mul_zero]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum] at hmul
      simp_rw [Finset.mul_sum] at hmul
      exact hmul.symm
    have heq0 : 0 + 2 * β a₀ μ₀ * lam a₀ ^ 2 = 0 := tendsto_nhds_unique htotal hzero
    have hlam_pos : 0 < lam a₀ := hlam a₀
    nlinarith [sq_pos_of_pos hlam_pos]
  have hα : ∀ a₀ : Fin k, α a₀ = 0 := by
    intro a₀
    let x : ℝ → Fin 4 → ℝ := fun ε => Function.update (p a₀) 0 (p a₀ 0 + ε)
    have ht_scale : Filter.Tendsto
        (fun ε : ℝ => ∑ a : Fin k, ε ^ 2 * (α a * tHooftScaleDef p lam a (x ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * α a₀ * lam a₀)) := by
      have heq_sum : ∀ ε : ℝ,
          (∑ a : Fin k, ε ^ 2 * (α a * tHooftScaleDef p lam a (x ε))) =
          ε ^ 2 * (α a₀ * tHooftScaleDef p lam a₀ (x ε)) +
          ∑ b ∈ Finset.univ.erase a₀, ε ^ 2 * (α b * tHooftScaleDef p lam b (x ε)) := by
        intro ε
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
      simp_rw [heq_sum]
      have hself : Filter.Tendsto
          (fun ε : ℝ => ε ^ 2 * (α a₀ * tHooftScaleDef p lam a₀ (x ε)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * α a₀ * lam a₀)) := by
        have hconst : Filter.Tendsto (fun _ : ℝ => 2 * α a₀ * lam a₀)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * α a₀ * lam a₀)) :=
          tendsto_const_nhds
        refine hconst.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hε0 : ε ≠ 0 := hε.ne'
        unfold tHooftScaleDef
        dsimp only [x]
        rw [distSq4_probe_self]
        field_simp [hε0]
      have hrest : Filter.Tendsto
          (fun ε : ℝ => ∑ b ∈ Finset.univ.erase a₀, ε ^ 2 * (α b * tHooftScaleDef p lam b (x ε)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hsum : Filter.Tendsto
            (fun ε : ℝ => ∑ b ∈ Finset.univ.erase a₀, ε ^ 2 * (α b * tHooftScaleDef p lam b (x ε)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ _b ∈ Finset.univ.erase a₀, (0 : ℝ))) := by
          apply tendsto_finsetSum
          intro b hb
          exact tendsto_mul_other_scale p lam hp (Finset.ne_of_mem_erase hb) 0 (α b) 2 (by omega)
        simpa using hsum
      simpa using hself.add hrest
    have hzero : Filter.Tendsto
        (fun ε : ℝ => ∑ a : Fin k, ε ^ 2 * (α a * tHooftScaleDef p lam a (x ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_probe_avoids p hp a₀ 0] with ε hε
      have hlinε := hlin (x ε) hε
      simp_rw [hβ, zero_mul, Finset.sum_const_zero, add_zero] at hlinε
      have hmul : ε ^ 2 * ∑ a : Fin k, α a * tHooftScaleDef p lam a (x ε) = 0 := by
        rw [hlinε, mul_zero]
      rw [Finset.mul_sum] at hmul
      exact hmul.symm
    have heq0 : 2 * α a₀ * lam a₀ = 0 := tendsto_nhds_unique ht_scale hzero
    have hlam_pos : 0 < lam a₀ := hlam a₀
    nlinarith
  exact ⟨hα, hβ⟩

end OMA.P_mo_481185

theorem OMA.solution : type_of% @OMA.S_mo_481185.main := by
  open OMA.S_mo_481185 OMA.P_mo_481185 in
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro F
    exact ⟨hodgeStar4_involutive F, bogomolnyi_identity F, bogomolnyi_equality_iff F⟩
  · intro F F' Q hF hF'cont hQ hSD0
    have hderiv := hasDerivAt_formNormSq_const_charge hF hQ
    have h0 : HasDerivAt (fun t => formNormSq (F t)) 0 0 := by
      have hasd0 : ∀ i : Fin 6, asdPart (F 0) i = 0 := (asdPart_eq_zero_iff (F 0)).mpr hSD0
      have hz : 4 * formInner (asdPart (F 0)) (asdPart (F' 0)) = 0 := by
        unfold formInner
        simp [hasd0]
      simpa [hz] using hderiv 0
    have h2 := hasDerivAt_second_variation_zero hF hF'cont hSD0
    have hnull : 4 * formNormSq (asdPart (F' 0)) = 0 ↔ hodgeStar4 (F' 0) = F' 0 := by
      rw [mul_eq_zero]
      constructor
      · rintro (h4 | hn)
        · norm_num at h4
        · exact (asdPart_eq_zero_iff (F' 0)).mp ((formNormSq_eq_zero_iff (asdPart (F' 0))).mp hn)
      · intro hsd
        right
        exact (formNormSq_eq_zero_iff (asdPart (F' 0))).mpr ((asdPart_eq_zero_iff (F' 0)).mpr hsd)
    exact ⟨hderiv, h0, h2, hnull⟩
  · intro lam hlam
    exact ⟨fun R _ => bpst_integral_eq hlam R, bpst_integral_tendsto hlam⟩
  · intro k p lam x hx
    refine ⟨?_, ?_, tHooft_laplacian_zero p lam x⟩
    · intro μ
      unfold tHooftPotential
      have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin k)))
        (fun a _ => hasDerivAt_tHooft_term (lam a) (hx a) μ)
      exact hsum.const_add 1
    · intro μ
      exact HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin k)))
        (fun a _ => hasDerivAt_tHooft_second_term (lam a) (hx a) μ)
  · intro k p lam hp hlam α β hlin
    exact tHooft_deformations_linIndep p lam hp hlam α β hlin
  · exact ⟨fun k hk => by omega, fun k hk => by omega, fun k hk => by omega⟩
