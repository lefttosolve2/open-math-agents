import OMAReductions.R_oeis_a383856_R1

/-!
Give the cube the product density with one-dimensional factor `max 0 (1 - |x|)`.
Along a ray this density is convex and decreasing as a function of the squared radius.
For a polynomial with sign pattern `(s-a)*(b-s)*P(s)^2`, the secant through `a`
and `b` bounds the signed integral. A bound on its first radial moment then compares
the integral with the density at radius `sqrt a`, whose spherical average is the
desired probability.

The Cartesian moments are rational. They are recovered as polynomial coefficients
from the one-dimensional triangular moments. The six certificates use integer
evaluations in a base large enough to recover each coefficient without carries.
-/


open scoped BigOperators
open MeasureTheory Set Metric
open OMA.S_oeis_a383856 OMA.R_oeis_a383856_R1

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private noncomputable def angular {d : ℕ} (r : ℝ) (x : Euc d) :=
  ∏ i, max 0 (1-r*|x i|)

private theorem angular_norm (d : ℕ) (x : Euc d) :
    angular ‖x‖ (‖x‖⁻¹ • x) = angular 1 x := by
  by_cases hz : x = 0
  · simp [hz, angular]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hz
  apply Finset.prod_congr rfl
  intro i _
  change max 0 (1 - ‖x‖ * |‖x‖⁻¹ * x i|) = _
  rw [abs_mul, abs_of_pos (inv_pos.mpr hn), ← mul_assoc, mul_inv_cancel₀ hn.ne']

private theorem angular_vanish {d : ℕ} (u : sphere (0 : Euc d) 1) {r : ℝ}
    (hr : 0 ≤ r) (h : (d : ℝ) < r^2) : angular r (u : Euc d) = 0 := by
  have hn : ‖(u : Euc d)‖ = 1 := by simpa using u.property
  have hsum : ∑ i, |(u : Euc d) i| ^ 2 = 1 := by
    have hn2 : ‖(u : Euc d)‖^2 = 1 := by rw [hn, one_pow]
    simpa only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs] using hn2
  obtain ⟨i, hi⟩ : ∃ i : Fin d, 1 ≤ r * |(u : Euc d) i| := by
    by_contra! hlt
    have hle (i : Fin d) : (r * |(u : Euc d) i|)^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀
        (mul_nonneg hr (abs_nonneg ((u : Euc d) i))) (hlt i).le 2
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
    simp only [mul_pow, ← Finset.mul_sum, hsum, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hh
    linarith
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact max_eq_left (by linarith)

private theorem angular_fit (l d : ℕ) (hd : 0 < d) :
    (∫ u : sphere (0 : Euc d) 1, angular ((l:ℝ)/10) (u : Euc d) ∂volume.toSphere) =
      fitProbability l d * (volume.toSphere (E := Euc d)).real univ := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hs : 0 < (volume.toSphere (E := Euc d)).real univ := by
    letI : NeZero (volume.toSphere (E := Euc d)) := ⟨Measure.toSphere_ne_zero volume⟩
    exact measureReal_univ_pos
  apply (div_eq_iff hs.ne').mp
  symm
  rw [measureReal_def, ← normalized_ball_direction volume]
  unfold fitProbability
  dsimp only
  congr 1
  apply setIntegral_congr_fun measurableSet_ball
  intro x _
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  change 1 - _ = 1-((l:ℝ)/10)*|‖x‖⁻¹ * x i|
  rw [abs_mul, abs_inv, abs_of_nonneg (norm_nonneg x)]
  ring

private theorem weighted_rays (d : ℕ) (hd : 0 < d) (Q : ℝ → ℝ)
    (hI : Integrable (fun x : Euc d => angular 1 x * Q (‖x‖ ^ 2)))
    (R : ℝ) (hR : 0 ≤ R) (hRd : (d : ℝ) ≤ R^2) :
    (∫ x : Euc d, angular 1 x * Q (‖x‖ ^ 2)) =
      ∫ u : sphere (0 : Euc d) 1, (∫ r in 0..R, r^(d-1) * (angular r (u : Euc d) * Q (r^2))) ∂volume.toSphere := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let μ : Measure (Euc d) := volume
  let H := fun (y : Euc d) (r : ℝ) => angular r y * Q (r^2)
  have he (x : Euc d) : H (‖x‖⁻¹ • x) ‖x‖ = angular 1 x * Q (‖x‖^2) := by
    simp [H, angular_norm]
  have hdim : Module.finrank ℝ (Euc d) = d := by simp [Euc]
  have hp : Integrable (fun p : sphere (0 : Euc d) 1 × Ioi (0 : ℝ) => H p.1 p.2)
      (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (Euc d) - 1))) := by
    rw [← μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
      (Homeomorph.measurableEmbedding _)]
    simp only [Function.comp_def, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe, he]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : Euc d)).compl).mp hI.integrableOn
  simp_rw [← he]
  rw [radial_product μ H, integral_prod _ hp, hdim]
  apply integral_congr_ae
  filter_upwards with u
  rw [radial_measure_integral (d-1) (H u), intervalIntegral.integral_of_le hR]
  let f := fun r : ℝ => r^(d-1) * H u r
  change (∫ r in Ioi (0:ℝ), f r) = ∫ r in Ioc 0 R, f r
  rw [← integral_indicator measurableSet_Ioc]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ))
    (f := (Ioc 0 R).indicator f) (by
      intro x hx
      exact indicator_of_notMem (fun h => hx h.1) _)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  by_cases hb : r ≤ R
  · simp [Set.indicator_of_mem (show r ∈ Ioc 0 R from ⟨hr, hb⟩)]
  · have hrR : R < r := lt_of_not_ge hb
    have hz := angular_vanish u (le_of_lt hr) (hRd.trans_lt ((sq_lt_sq₀ hR (le_of_lt hr)).mpr hrR))
    simp [f, H, hz, Set.indicator_of_notMem (show r ∉ Ioc 0 R from fun t => hb t.2)]
private theorem angular_anti_sqrt {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (s : Finset (Fin d)) :
    Antitone (fun t : ℝ => ∏ i ∈ s, max 0 (1-Real.sqrt t * |u i|)) := by
  intro t v htv
  apply Finset.prod_le_prod (fun _ _ => le_max_left ..)
  intro i _
  exact max_le_max_left 0 (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt htv) (abs_nonneg _)) 1)

private theorem angular_convex_sqrt {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ (Ici 0) (fun t => angular (Real.sqrt t) u) := by
  classical
  have ih' (s : Finset (Fin d)) : ConvexOn ℝ (Ici 0)
      (fun t : ℝ => ∏ i ∈ s, max 0 (1-Real.sqrt t * |u i|)) := by
    induction s using Finset.induction_on with
    | empty => simpa using convexOn_const (1:ℝ) (convex_Ici (0:ℝ))
    | @insert j s hj ih =>
      let g := fun (t : ℝ) => max 0 (1-Real.sqrt t * |u j|)
      let h := fun (t : ℝ) => ∏ i ∈ s, max 0 (1-Real.sqrt t * |u i|)
      have hg : ConvexOn ℝ (Ici 0) g := by
        have hc := ((Real.strictConcaveOn_sqrt.concaveOn.smul (abs_nonneg (u j))).neg).add_const 1
        apply (convexOn_const (0:ℝ) (convex_Ici (0:ℝ))).sup
        change ConvexOn ℝ (Ici 0) (fun t : ℝ => 1 - Real.sqrt t * |u j|)
        have he : (fun t : ℝ => 1 - Real.sqrt t * |u j|) = fun t : ℝ => -(|u j| * Real.sqrt t)+1 := by
          funext t; ring
        rw [he]
        exact hc
      have ag : Antitone g := by
        simpa only [Finset.prod_singleton, g] using angular_anti_sqrt u {j}
      have hh := hg.mul ih (fun _ _ => le_max_left ..)
        (fun _ _ => Finset.prod_nonneg (fun _ _ => le_max_left ..))
        ((ag.antitoneOn _).monovaryOn ((angular_anti_sqrt u s).antitoneOn _))
      change ConvexOn ℝ (Ici 0) (fun t => g t * h t) at hh
      simpa only [Finset.prod_insert hj, g, h] using hh
  exact ih' Finset.univ

private theorem signed_secant {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    {a b s w : ℝ} (ha : 0 ≤ a) (hb : a < b) (hs : 0 ≤ s) (hw : 0 ≤ w) :
    f s * ((s-a)*(b-s)*w) ≤
      (f a + ((f b-f a)/(b-a))*(s-a)) * ((s-a)*(b-s)*w) := by
  by_cases hsa : s = a
  · simp [hsa]
  let t := (f s-f a)/(s-a)
  let v := (f b-f a)/(b-a)
  have he : f s = f a+t*(s-a) := by
    dsimp [t]
    field_simp [sub_ne_zero.mpr hsa]
    ring
  have hcomp : 0 ≤ (v-t)*(b-s) := by
    rcases le_total s b with h | h
    · exact mul_nonneg (sub_nonneg.mpr (hf.secant_mono ha hs (ha.trans hb.le) hsa hb.ne' h))
        (sub_nonneg.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hf.secant_mono ha (ha.trans hb.le) hs hb.ne' hsa h)) (sub_nonpos.mpr h)
  change _ ≤ (f a + v*(s-a)) * _
  rw [he]
  nlinarith only [mul_nonneg (mul_nonneg hcomp (sq_nonneg (s-a))) hw]

private theorem angular_secant_integral {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (a b R : ℝ) (ha : 0 ≤ a) (hb : a < b) (hR : 0 ≤ R) (Q : ℝ → ℝ) (hQ : Continuous Q)
    (hw : ∀ s ∈ Icc (0:ℝ) (R^2), ∃ w : ℝ, 0 ≤ w ∧ Q s = (s-a)*(b-s)*w)
    (hm : a * (∫ r in 0..R, r^(d-1)*Q (r^2)) ≤ ∫ r in 0..R, r^2*(r^(d-1)*Q (r^2))) :
    (∫ r in 0..R, r^(d-1)*(angular r u * Q (r^2))) ≤
      angular (Real.sqrt a) u * (∫ r in 0..R, r^(d-1)*Q (r^2)) := by
  let f := fun t : ℝ => angular (Real.sqrt t) u
  let v := (f b-f a)/(b-a)
  let K := fun r : ℝ => r^(d-1)*Q (r^2)
  have hv : v ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (angular_anti_sqrt u Finset.univ hb.le)) (sub_nonneg.mpr hb.le)
  have ic : Continuous (fun r : ℝ => r^(d-1)*(angular r u * Q (r^2))) := by
    unfold angular
    fun_prop
  have kC : Continuous K := by unfold K; fun_prop
  have kC' : Continuous (fun r : ℝ => r^2*K r) := by fun_prop
  have zC : Continuous (fun r : ℝ => (f a-v*a)*K r) := by fun_prop
  have vC : Continuous (fun r : ℝ => v*(r^2*K r)) := by fun_prop
  calc
    _ ≤ ∫ r in 0..R, (f a-v*a)*K r + v*(r^2*K r) := by
      apply intervalIntegral.integral_mono_on hR (ic.intervalIntegrable _ _) ((zC.add vC).intervalIntegrable _ _)
      intro r hr
      obtain ⟨w, hwp, he⟩ := hw (r^2) ⟨sq_nonneg _, by nlinarith [hr.1, hr.2, mul_self_le_mul_self hr.1 hr.2]⟩
      have hh := signed_secant (angular_convex_sqrt u) ha hb (sq_nonneg r) hwp
      rw [←he, Real.sqrt_sq hr.1] at hh
      have hh' := mul_le_mul_of_nonneg_left hh (pow_nonneg hr.1 (d-1))
      simp only [Pi.add_apply, K, v, f]
      nlinarith only [hh']
    _ = (f a-v*a)*(∫ r in 0..R, K r) + v*(∫ r in 0..R, r^2*K r) := by
      rw [intervalIntegral.integral_add (zC.intervalIntegrable _ _) (vC.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonpos_left hm hv
      change _ ≤ f a * ∫ r in 0..R, K r
      change v*(∫ r in 0..R,r^2*K r) ≤ v*(a*∫ r in 0..R,K r) at h
      linarith only [h]

private theorem area_even_bound (d k : ℕ) (hd : 0 < d) (h : d = 2*k) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere).real univ ≤
      (d : ℝ) * ((3.14159265358979323847 : ℝ)^k / (k.factorial : ℕ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hd' : Module.finrank ℝ E = d := by simp [E]
  rw [Measure.toSphere_real_apply_univ, measureReal_def,
    InnerProductSpace.volume_ball_of_dim_even (hd'.trans h) (0:E) 1]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal
    (div_nonneg (pow_nonneg Real.pi_nonneg _) (Nat.cast_nonneg _)), hd']
  gcongr
  · exact hd'.le
  · exact Real.pi_lt_d20.le

private theorem area_odd_bound (d k : ℕ) (hd : 0 < d) (h : d = 2*k+1) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere).real univ ≤
      (d : ℝ) * ((3.14159265358979323847 : ℝ)^k * 2^(k+1) / (d.doubleFactorial : ℕ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hd' : Module.finrank ℝ E = d := by simp [E]
  rw [Measure.toSphere_real_apply_univ, measureReal_def,
    InnerProductSpace.volume_ball_of_dim_odd (hd'.trans h) (0:E) 1]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, hd', ENNReal.toReal_ofReal
    (div_nonneg (mul_nonneg (pow_nonneg Real.pi_nonneg _) (pow_nonneg (by norm_num : 0 ≤ (2:ℝ)) (k+1))) (Nat.cast_nonneg _))]
  gcongr
  · exact hd'.le
  · exact Real.pi_lt_d20.le
def triMom : ℕ → ℕ → ℚ
  | 0, k => if k = 0 then 1 else 0
  | d+1, k => ∑ j ∈ Finset.range (k+1),
      (k.choose j : ℚ) * (2 / ((2*(j : ℚ)+1)*(2*(j : ℚ)+2))) * triMom d (k-j)

private theorem triOne (k : ℕ) :
    (∫ t : ℝ, max 0 (1-|t|) * (t^2)^k) =
      2 / ((2*(k : ℝ)+1)*(2*(k : ℝ)+2)) := by
  have h := integral_comp_abs (f := fun x : ℝ => max 0 (1-x) * (x^2)^k)
  simp only [sq_abs] at h
  rw [h]
  have ht : (∫ t in Ioi (0 : ℝ), max 0 (1-t) * (t^2)^k) =
      ∫ t in (0 : ℝ)..1, (t^(2*k) - t^(2*k+1)) := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    congr 1
    funext x
    by_cases hp : 0 < x
    · by_cases hl : x ≤ 1
      · rw [Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hp),
          Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) 1 from ⟨hp, hl⟩),
          max_eq_right (sub_nonneg.mpr hl), ← pow_mul, pow_succ]
        ring
      · simp [hp, hl, max_eq_left (by linarith : 1-x ≤ 0)]
    · simp [hp]
  rw [ht, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_pow, integral_pow]
  simp only [one_pow, zero_pow (by omega : 2*k+1 ≠ 0),
    zero_pow (by omega : 2*k+1+1 ≠ 0), sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp
  ring

private noncomputable def triFactor {d : ℕ} (x : Fin d → ℝ) (k : ℕ) : ℝ :=
  (∏ i, max 0 (1-|x i|)) * (∑ i, (x i)^2)^k

private theorem triFactorIntegrable (d k : ℕ) :
    Integrable (fun x : Fin d → ℝ => triFactor x k) := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold triFactor
    fun_prop
  · apply HasCompactSupport.intro' (K := Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ => 1))
      isCompact_Icc isClosed_Icc
    intro x hx
    have hi : ∃ i, 1 ≤ |x i| := by
      by_contra! hn
      apply hx
      exact ⟨fun i => ((abs_lt.mp (hn i)).1).le, fun i => ((abs_lt.mp (hn i)).2).le⟩
    obtain ⟨i, hi⟩ := hi
    unfold triFactor
    rw [Finset.prod_eq_zero (f := fun i => max 0 (1-|x i|)) (Finset.mem_univ i) (max_eq_left (by linarith : 1-|x i| ≤ 0)), zero_mul]

private theorem triOneIntegrable (k : ℕ) :
    Integrable (fun t : ℝ => max 0 (1-|t|) * (t^2)^k) := by
  apply Continuous.integrable_of_hasCompactSupport
  · fun_prop
  · apply HasCompactSupport.intro' (K := Icc (-1 : ℝ) 1) isCompact_Icc isClosed_Icc
    intro x hx
    have hh : 1 ≤ |x| := by
      by_contra! hn
      exact hx ⟨(abs_lt.mp hn).1.le, (abs_lt.mp hn).2.le⟩
    rw [max_eq_left (by linarith : 1-|x| ≤ 0), zero_mul]

private theorem triFactorMoment (d k : ℕ) :
    (∫ x : Fin d → ℝ, triFactor x k) = (triMom d k : ℝ) := by
  induction d generalizing k with
  | zero =>
    cases k <;> simp [triMom, triFactor, measureReal_def, volume_pi]
  | succ d ih =>
    let term (j : ℕ) (x : ℝ × (Fin d → ℝ)) : ℝ :=
      (k.choose j : ℝ) * ((max 0 (1-|x.1|) * (x.1^2)^j) * triFactor x.2 (k-j))
    have termInt (j : ℕ) : Integrable (term j) := by
      exact ((triOneIntegrable j).mul_prod (triFactorIntegrable d (k-j))).const_mul _
    have step : (∫ x : Fin (d+1) → ℝ, triFactor x k) =
        ∫ x : ℝ × (Fin d → ℝ), ∑ j ∈ Finset.range (k+1), term j x := by
      rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm.integral_comp']
      congr 1
      funext x
      simp only [triFactor, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk,
        Fin.cons_succ, Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      unfold term triFactor
      ring
    rw [step, integral_finsetSum _ (fun j _ => termInt j)]
    simp only [triMom, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div,
      Rat.cast_ofNat, Rat.cast_add, Rat.cast_one]
    apply Finset.sum_congr rfl
    intro j _
    unfold term
    rw [integral_const_mul, Measure.volume_eq_prod ℝ (Fin d → ℝ), integral_prod_mul (μ := volume) (ν := volume)
      (fun t : ℝ => max 0 (1-|t|) * (t^2)^j) (fun x : Fin d → ℝ => triFactor x (k-j)), triOne, ih]
    ring

theorem triMoment (d k : ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin d), (∏ i, max 0 (1-|x i|)) * (‖x‖^2)^k) =
      (triMom d k : ℝ) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  simpa only [triFactor, Function.comp_def, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using
    triFactorMoment d k

theorem triMomentIntegrable (d k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      (∏ i, max 0 (1-|x i|)) * (‖x‖^2)^k) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  simpa only [triFactor, Function.comp_def, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using
    triFactorIntegrable d k
private noncomputable def packPoly : List ℕ → Polynomial ℕ
  | [] => 0
  | x::xs => Polynomial.C x + Polynomial.X * packPoly xs

private theorem packPoly_coeff (l : List ℕ) (k : ℕ) :
    (packPoly l).coeff k = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [packPoly, List.getD]
  | cons x xs ih => cases k <;> simp [packPoly, Polynomial.coeff_X_mul, ih, List.getD]

private theorem packPoly_eval_one (l : List ℕ) : (packPoly l).eval 1 = l.sum := by
  induction l <;> simp [packPoly, *]

private def packValLinear (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => x + (packValLinear w xs <<< w)

private theorem packValLinear_eq (w : ℕ) (l : List ℕ) :
    packValLinear w l = (packPoly l).eval (2^w) := by
  induction l with
  | nil => simp [packValLinear, packPoly]
  | cons x xs ih => simp [packValLinear, packPoly, Nat.shiftLeft_eq, ih, mul_comm]

private theorem pack_split (w n : ℕ) (l : List ℕ) :
    packValLinear w l = packValLinear w (l.take n) + (packValLinear w (l.drop n) <<< (w*n)) := by
  induction n generalizing l with
  | zero => simp [packValLinear]
  | succ n ih =>
    cases l with
    | nil => simp [packValLinear]
    | cons v vs =>
      simp only [packValLinear, List.take_succ_cons, List.drop_succ_cons, Nat.shiftLeft_eq]
      rw [ih vs, Nat.shiftLeft_eq, Nat.mul_succ, pow_add]
      ring

private def packBlock (w : ℕ) : ℕ → List ℕ → ℕ
  | 0, l => l.headD 0
  | k+1, l =>
      let m := 2^k
      packBlock w k (l.take m) + (packBlock w k (l.drop m) <<< (w*m))

private theorem packBlock_eq (w k : ℕ) (l : List ℕ) (h : l.length ≤ 2^k) :
    packBlock w k l = packValLinear w l := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp [packBlock, packValLinear]
    | cons a l =>
      have hz : l = [] := by simpa using h
      simp [hz, packBlock, packValLinear]
  | succ k ih =>
    rw [packBlock,
      ih (l.take (2^k)) (by simp),
      ih (l.drop (2^k)) (by rw [List.length_drop]; rw [pow_succ] at h; omega),
      ← pack_split]

private def packVal (w : ℕ) (l : List ℕ) : ℕ := packBlock w (l.length.log2+1) l

private theorem packVal_eq (w : ℕ) (l : List ℕ) :
    packVal w l = (packPoly l).eval (2^w) := by
  rw [packVal, packBlock_eq _ _ _ Nat.lt_log2_self.le, packValLinear_eq]

private theorem pack_digit (p : Polynomial ℕ) (B k : ℕ) (h : p.eval 1 < B) :
    (p.eval B / B^k) % B = p.coeff k := by
  have step (q : Polynomial ℕ) (z : ℕ) :
      q.eval z = q.coeff 0 + z*q.divX.eval z := by
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, add_comm] using (congrArg (Polynomial.eval z) (Polynomial.X_mul_divX_add q)).symm
  induction k generalizing p with
  | zero =>
    have hc : p.coeff 0 < B := by rw [step p 1] at h; simpa using lt_of_le_of_lt (Nat.le_add_right _ _) h
    simp [step p B, Nat.mod_eq_of_lt hc]
  | succ k ih =>
    have hu := step p 1
    simp only [one_mul] at hu
    have hc : p.coeff 0 < B := by omega
    have hb : 0 < B := by omega
    have hd : p.divX.eval 1 < B := by omega
    rw [pow_succ', ← Nat.div_div_eq_div_mul, step p B, Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt hc, zero_add, ih _ hd, Polynomial.coeff_divX]

private def packPow (a m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | n+1 => (packPow a m n * a) % m

private theorem packPow_eq (a m n : ℕ) : packPow a m n = a^n % m := by
  induction n with
  | zero => simp [packPow]
  | succ n ih => rw [packPow, ih, pow_succ, Nat.mod_mul_mod]

private def packedCoeff (l : List ℕ) (d w N k : ℕ) : ℕ :=
  let base := 1 <<< w
  let packed := packPow (packVal w l) (1 <<< (w*(N+1))) d
  (packed >>> (w*k)) % base

private theorem packedCoeff_eq (l : List ℕ) (d w N k : ℕ)
    (hB : l.sum^d < 1 <<< w) (hk : k ≤ N) :
    packedCoeff l d w N k = ((packPoly l)^d).coeff k := by
  rw [Nat.one_shiftLeft] at hB
  unfold packedCoeff
  simp only [packPow_eq, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, pow_mul, packVal_eq]
  let B := 2^w
  have he : N+1 = k + (N+1-k) := by omega
  have hd : B ∣ B^(N+1-k) := dvd_pow_self B (by omega : N+1-k ≠ 0)
  change (((packPoly l).eval B)^d % B^(N+1) / B^k) % B = _
  rw [he, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, ← Polynomial.eval_pow]
  exact pack_digit _ _ _ (by simpa [packPoly_eval_one, B] using hB)

open Finset

theorem triMom_packed (d k D : ℕ) (A : Polynomial ℕ) (hD : 0 < D)
    (hA : ∀ i ≤ k, (A.coeff i : ℚ) =
      (D : ℚ)/(((i+1).factorial : ℚ)*(2*(i : ℚ)+1))) :
    triMom d k = (k.factorial : ℚ) * ((A^d).coeff k : ℚ)/(D : ℚ)^d := by
  induction d generalizing k with
  | zero =>
    cases k <;> simp [triMom, Polynomial.coeff_one]
  | succ d ih =>
    rw [triMom, pow_succ' A, Polynomial.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik := Finset.mem_range_succ_iff.mp hi
    rw [Nat.cast_mul, hA i hik, ih (k-i) (fun j hj => hA j (by omega)),
      Nat.cast_choose ℚ hik, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
      pow_succ (D : ℚ)]
    have hDi : (D : ℚ) ≠ 0 := by positivity
    field_simp <;> ring
private def linForm (mom : ℕ → ℚ) : List ℚ → ℕ → ℚ
  | [], _ => 0
  | q :: qs, k => q * mom k + linForm mom qs (k+1)

private noncomputable def pval : List ℚ → ℝ → ℝ
  | [], _ => 0
  | q :: qs, x => q + x * pval qs x

private theorem pcontinu (p : List ℚ) : Continuous (pval p) := by
  induction p with
  | nil => exact continuous_const
  | cons v vs ih => exact continuous_const.add (continuous_id.mul ih)

private theorem integrate_poly {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w f : X → ℝ) (M : ℕ → ℚ)
    (hi : ∀ k : ℕ, Integrable (fun x => w x * (f x)^k) μ)
    (hm : ∀ k : ℕ, (∫ x, w x * (f x)^k ∂μ) = (M k : ℝ))
    (p : List ℚ) (k : ℕ) :
    Integrable (fun x => w x * (f x)^k * pval p (f x)) μ ∧
    (∫ x, w x * (f x)^k * pval p (f x) ∂μ) = (linForm M p k : ℝ) := by
  induction p generalizing k with
  | nil => simp [pval, linForm]
  | cons v vs ih =>
    have he : (fun x => w x * (f x)^k * pval (v::vs) (f x)) =
        fun x => (v:ℝ)*(w x*(f x)^k) + w x*(f x)^(k+1)*pval vs (f x) := by
      funext x
      simp only [pval,pow_succ]
      ring
    rw [he]
    obtain ⟨ih₁, ih₂⟩ := ih (k+1)
    exact ⟨((hi k).const_mul _).add ih₁, by
      rw [integral_add ((hi k).const_mul _) ih₁, integral_const_mul, hm, ih₂]
      simp [linForm]⟩

private def rayMoment (d : ℕ) (R : ℚ) (k : ℕ) : ℚ :=
  R^(d+2*k)/((d+2*k:ℕ):ℚ)

private theorem radial_poly (d : ℕ) (hd : 0 < d) (R : ℚ) (hR : 0 ≤ R) (p : List ℚ) (k : ℕ) :
    (∫ r in (0:ℝ)..R, r^(d-1) * (r^2)^k * pval p (r^2)) =
      (linForm (rayMoment d R) p k : ℝ) := by
  have hr : (0:ℝ) ≤ R := by exact_mod_cast hR
  rw [intervalIntegral.integral_of_le hr]
  apply (integrate_poly (volume.restrict (Ioc (0:ℝ) (R:ℝ))) (fun r => r^(d-1))
    (fun r => r^2) (rayMoment d R) ?_ ?_ p k).2
  · intro n
    exact ((show Continuous fun r : ℝ => r^(d-1)*(r^2)^n by fun_prop).intervalIntegrable 0 R).1
  · intro n
    simp only [← pow_mul, ← pow_add]
    rw [← intervalIntegral.integral_of_le hr, integral_pow]
    have he : d - 1 + 2*n + 1 = d + 2*n := by omega
    rw [he, zero_pow (by omega : d+2*n ≠ 0), sub_zero]
    simp [rayMoment, Nat.cast_sub (by omega : 1 ≤ d)] <;> ring

private theorem certificate_bound (l d : ℕ) (hd : 0 < d) (t R a b area : ℚ) (q : List ℚ)
    (hq : ∀ s : ℝ, ∃ w : ℝ, 0 ≤ w ∧ pval q s = (s-a)*(b-s)*w)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hc : ((l : ℚ)/10)^2 = a) (hb : a < b)
    (hR : 0 ≤ R) (hRd : (d : ℚ) ≤ R^2)
    (hArea : (volume.toSphere (E := Euc d)).real univ ≤ (area : ℝ))
    (hm : 0 < linForm (rayMoment d R) q 0)
    (hm1 : a * linForm (rayMoment d R) q 0 ≤
      linForm (rayMoment d R) q 1)
    (hn : t * area * linForm (rayMoment d R) q 0 ≤
      linForm (triMom d) q 0) :
    (t : ℝ) ≤ fitProbability l d := by
  let Q := pval q
  let M := (linForm (rayMoment d R) q 0 : ℝ)
  let A := (volume.toSphere (E := Euc d)).real univ
  have hQ : Continuous Q := pcontinu _
  have liftLE {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast h
  have hM : 0 < M := Rat.cast_pos.mpr hm
  have hA : 0 < A := by
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    letI : NeZero (volume.toSphere (E := Euc d)) := ⟨Measure.toSphere_ne_zero volume⟩
    exact measureReal_univ_pos
  have croot : Real.sqrt (a:ℝ) = (l:ℝ)/10 := by
    have hc' := congrArg (fun x : ℚ => (x:ℝ)) hc
    push_cast at hc'
    rw [← hc', Real.sqrt_sq (by positivity)]
  have iz : (∫ r in (0:ℝ)..R, r^(d-1)*Q (r^2)) = M := by
    simpa [Q,M] using radial_poly d hd R hR q 0
  have io : (∫ r in (0:ℝ)..R, r^2*(r^(d-1)*Q (r^2))) = (linForm (rayMoment d R) q 1 : ℝ) := by
    simpa [Q, mul_assoc, mul_left_comm, mul_comm] using radial_poly d hd R hR q 1
  have bound (u : Euc d) :
      (∫ r in (0:ℝ)..R, r^(d-1)*(angular r u*Q (r^2))) ≤ angular ((l:ℝ)/10) u * M := by
    rw [← croot, ← iz]
    apply angular_secant_integral u a b R (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast hR) Q hQ
    · intro s _
      exact hq s
    · rw [iz, io]
      simpa [M] using liftLE hm1
  have hit (k : ℕ) : Integrable (fun x : Euc d => angular 1 x*(‖x‖^2)^k) := by
    simpa [angular] using triMomentIntegrable d k
  have hmt (k : ℕ) : (∫ x : Euc d, angular 1 x*(‖x‖^2)^k) = (triMom d k : ℝ) := by
    simpa [angular] using triMoment d k
  obtain ⟨hi, hv⟩ := integrate_poly (volume : Measure (Euc d)) (angular 1) (fun x => ‖x‖^2)
    (triMom d) hit hmt q 0
  simp only [pow_zero, mul_one] at hi hv
  have hub : (linForm (triMom d) q 0 : ℝ) ≤ fitProbability l d * A * M := by
    rw [← hv, weighted_rays d hd Q hi R (by exact_mod_cast hR) (by simpa using liftLE hRd),
      ← angular_fit l d hd, ← integral_mul_const]
    apply integral_mono
    · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      dsimp [Function.uncurry,angular,Euc]
      fun_prop
    · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      dsimp [angular,Euc]
      fun_prop
    · exact fun u => bound u
  have hl : (t:ℝ)*area*M ≤ (linForm (triMom d) q 0 : ℝ) := by simpa [M] using liftLE hn
  have ht' : (0:ℝ) ≤ t := by exact_mod_cast ht
  exact (le_of_mul_le_mul_right · hA) ((le_of_mul_le_mul_right · hM)
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hArea ht') hM.le).trans (hl.trans hub)))

private theorem linForm_agree (m v : ℕ → ℚ) (p : List ℚ) (k N : ℕ)
    (h : k+p.length ≤ N+1) (hv : ∀ j ≤ N, m j = v j) :
    linForm m p k = linForm v p k := by
  induction p generalizing k with
  | nil => rfl
  | cons q qs ih =>
    simp only [linForm,List.length_cons] at *
    rw [hv k (by omega), ih (k+1) (by omega)]
private theorem packLin_div (p : List ℚ) (k : ℕ) (f : ℕ → ℚ) (z : ℚ) :
    linForm (fun j => f j / z) p k = linForm f p k / z := by
  induction p generalizing k with
  | nil => simp [linForm]
  | cons a as ih =>
    simp only [linForm, ih]
    ring

private def packedTerms (N D : ℕ) : List ℕ :=
  (List.range (N+1)).map fun i => D / ((i+1).factorial * (2*i+1))

private def packedDenOK (N D : ℕ) : Bool :=
  (List.range (N+1)).all fun i => D % ((i+1).factorial * (2*i+1)) == 0

private theorem packedTerms_coeff (N D j : ℕ) (h : packedDenOK N D = true) (hj : j ≤ N) :
    (((packPoly (packedTerms N D)).coeff j : ℕ) : ℚ) =
      (D : ℚ) / (((j+1).factorial : ℚ)*(2*(j:ℚ)+1)) := by
  have ha := (List.all_eq_true.mp h) j (List.mem_range.mpr (show j < N+1 by omega))
  have hd : (j+1).factorial*(2*j+1) ∣ D := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp ha)
  rw [packPoly_coeff, packedTerms, List.getD, List.getElem?_map,
      List.getElem?_range (show j < N+1 by omega)]
  simp only [Option.map_some, Option.getD_some]
  rw [Nat.cast_div hd (by positivity)]
  push_cast
  rfl

private def triExplicit (d N w D : ℕ) (p : List ℚ) (k : ℕ) : ℚ :=
  let u := packPow (packVal w (packedTerms N D)) (1 <<< (w*(N+1))) d
  let base := 1 <<< w
  let v := linForm (fun i => (i.factorial : ℚ) * (((u >>> (w*i)) % base : ℕ) : ℚ)) p k
  v / (D : ℚ)^d

private theorem triExplicit_eq (d N w D : ℕ) (p : List ℚ) (k : ℕ)
    (h : k+p.length ≤ N+1) (hD : 0 < D) (hcheck : packedDenOK N D = true)
    (hb : (packedTerms N D).sum ^ d < 1 <<< w) :
    linForm (triMom d) p k = triExplicit d N w D p k := by
  let c := fun i => (i.factorial : ℚ) * (packedCoeff (packedTerms N D) d w N i : ℚ)
  have hv (j : ℕ) (hj : j ≤ N) : triMom d j = c j / (D:ℚ)^d := by
    rw [triMom_packed d j D (packPoly (packedTerms N D)) hD
      (fun i hi => packedTerms_coeff N D i hcheck (hi.trans hj))]
    unfold c
    rw [packedCoeff_eq _ d w N j hb hj]
  rw [linForm_agree (triMom d) (fun j => c j / (D:ℚ)^d) p k N h hv, packLin_div]
  rfl
private def alternateCast : List ℕ → ℚ → List ℚ
  | [], _ => []
  | n::ns, sign => sign * n :: alternateCast ns (-sign)

private theorem alternate_val (l : List ℕ) (sign : ℚ) (x : ℝ) :
    pval (alternateCast l sign) x =
      (sign : ℝ) * (packPoly l).eval₂ (Nat.castRingHom ℝ) (-x) := by
  induction l generalizing sign with
  | nil => simp [alternateCast, pval, packPoly]
  | cons n ns ih =>
    simp only [alternateCast, pval, Rat.cast_mul, Rat.cast_natCast, ih, Rat.cast_neg,
      packPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C,
      Nat.coe_castRingHom]
    ring

private noncomputable def fullPoly (l : List ℕ) (A D B E : ℕ) : Polynomial ℕ :=
  (Polynomial.C A + Polynomial.X * Polynomial.C D) *
    (Polynomial.C B + Polynomial.X * Polynomial.C E) * (packPoly l)^2

private theorem full_given_weight (l v : List ℕ) (w A D B E : ℕ) (a b : ℝ)
    (hB : (A+D)*(B+E)*l.sum^2 < 1 <<< w) (hv : v.sum < 1 <<< w)
    (he : packVal w v = (A+(D <<< w))*(B+(E <<< w))*(packVal w l)^2)
    (ha : a*D = A) (hb : b*E = B) (s : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ pval (alternateCast v (-1)) s = (s-a)*(b-s)*t := by
  let q := fullPoly l A D B E
  have eval (z : ℕ) : q.eval z = (A+D*z)*(B+E*z)*(packPoly l).eval z^2 := by
    simp only [q, fullPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow]
    <;> ring
  rw [Nat.one_shiftLeft] at hv hB
  have hq : q.eval 1 < 2^w := by simpa only [eval, mul_one, packPoly_eval_one] using hB
  have he' : (packPoly v).eval (2^w) = q.eval (2^w) := by
    simpa only [eval, packVal_eq, Nat.shiftLeft_eq] using he
  have hpoly : packPoly v = q := by
    ext k
    have h₁ := pack_digit (packPoly v) (2^w) k (by simpa only [packPoly_eval_one] using hv)
    have h₂ := pack_digit q (2^w) k hq
    rw [he'] at h₁
    exact h₁.symm.trans h₂
  refine ⟨(D:ℝ)*E*((packPoly l).eval₂ (Nat.castRingHom ℝ) (-s))^2, by positivity, ?_⟩
  rw [alternate_val, hpoly]
  dsimp only [q, fullPoly]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_C,
    Polynomial.eval₂_X, Polynomial.eval₂_pow, Nat.coe_castRingHom, Rat.cast_neg, Rat.cast_one]
  rw [←ha, ←hb]
  ring
private def expandDigits (p q : ℕ) (xs : List (ℕ × ℕ × ℕ)) : List ℕ :=
  xs.map fun x => x.1 * p^x.2.1 * q^x.2.2
set_option maxRecDepth 100000 in
private def mag5 : List ℕ := expandDigits 32 81
  [(211242083895,0,12),
   (11627095355261,1,11),
   (199680676817149,2,10),
   (1551228327805940,3,9),
   (6424228747655466,4,8),
   (15668432823562224,5,7),
   (754570748538329,7,6),
   (24509312418065040,7,5),
   (520599775555801,9,4),
   (235084789491314,10,3),
   (67782365440240,11,2),
   (11308813435216,12,1),
   (831490405936,13,0)]

set_option maxRecDepth 100000 in
private def digits5 : List ℕ := expandDigits 32 81
  [(0x19e0b4bba72e669f9208448a5,0,25),
   (0x74284270e1150b1824c18c4f7b194,0,23),
   (0xa9744e41580d73a432d912ac89ba9,2,22),
   (0x21f013b6951c79c732a9a89701a7b75c,2,21),
   (0x1107ed24458450c174283c542f45950b,4,20),
   (0x1725bba3733e0c5a90a57f1fb5cff47f94,4,19),
   (0xb38237ee164c8b304637db869aeacde1d8,5,18),
   (0x406b464d3aaf7e2319f33fd9f074135f570,6,17),
   (0x8cd7daebadcdecc8893bc5faf80b9b627b,8,16),
   (0x3becca667462a2871dd8505876d8c67706d0,8,15),
   (0x50c572d116ea5e392fe428a487049c29475,10,14),
   (0x576937c1b1996c22c397e2f30d11a7a15d,12,13),
   (0x13313123868fb27789950560c8fe41f725a8,12,12),
   (0xdca534ec03f85d5252b672f6fa3a7cfd0e,14,11),
   (0x104eca08f243f90c07aa40ca30ab6fe0b46,15,10),
   (0xfeceab5fbd64ff4b45e33a7ba62431dee3,16,9),
   (0xcdc2d0bed2e2a37d04c622eb54f027a306,17,8),
   (0x8941ae6041344013b1de80cf530b6ce92c,18,7),
   (0x4b5cedc7b76f3a979f75416e31cabddd58,19,6),
   (0x21d50aad91c73bd98741ac80cf5164b9b0,20,5),
   (0x624ab9c2adff92698ebd92c2d4bd43bf,22,4),
   (0x1c6aaa115446f40b71ea9d321e552e88,23,3),
   (0x3313d0fd2186a66d0375fef518712f,25,2),
   (0x113014d751b2fb2ed4e7fb73581a410,25,1),
   (0x104bfda8d02ebbd81d6eb9f8f2b84,27,0),
   (0x3d586080aad5e2c52aa1ff45f9,28,0),
   (0x6d1477577b5b27c01638a52,29,0)]

private def den5 : ℕ := 0xf35d1c34bcd6538c1a947c42b3517800000
private def kernel5 := alternateCast digits5 (-1)
private def witness5_0 : ℚ := 0x93dc07164f75edb05405ed8789c640adb84caf57806c6f391ab5a65efe4a30753798b9a49eae2f25d2f/0xa4e3709538ff739fd000
private def witness5_1 : ℚ := 0x26cec4ffbf630f1cfef49ca93bae5fe32efc7525b5e9d411de23026f9a69a8515a722344d081d4517f4eb/0x23c4286ba98a3be75f0000
private def witness5_2 : ℚ := 0x5588e626390bb7fc9902dc0ffb9dd6ac1cfbff809fa0de7f33dfe72f3d7e14f4a284690d1b661e022f5ecd8eaa3/0x146f8e5e6cdd500f8589a88df8773
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad5_0 : linForm (rayMoment 5 (9/4)) kernel5 0 = witness5_0 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad5_1 : linForm (rayMoment 5 (9/4)) kernel5 1 = witness5_1 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem num5 : linForm (triMom 5) kernel5 0 = witness5_2 := by
  rw [triExplicit_eq 5 26 701 den5 kernel5 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case5 : (1/100 : ℝ) ≤ fitProbability 11 5 := by
  rw [show (1/100 : ℝ) = ((1/100 : ℚ) : ℝ) by norm_num]
  apply certificate_bound 11 5 (by decide) (1/100) (9/4) (121/100) (1922317/1000000) (5*(22/7)^2*2^3/15) kernel5 (full_given_weight mag5 digits5 280 121 100 1922317 1000000 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hh := area_odd_bound 5 2 (by decide) (by decide)
    refine hh.trans ?_
    norm_num [Nat.factorial,Nat.doubleFactorial]
  · rw [rad5_0]
    decide +kernel
  · rw [rad5_0, rad5_1]
    decide +kernel
  · rw [rad5_0, num5]
    decide +kernel

set_option maxRecDepth 100000 in
private def mag6 : List ℕ := expandDigits 8 25
  [(72909601289,0,40),
   (591062946209748,0,39),
   (13688128184624113,2,38),
   (141549677883327914,4,37),
   (6707568341780135347,5,36),
   (0xb29f68beb9edd0bfa,6,35),
   (0x1dea8422dbb991cd55,8,34),
   (0x1d713ed88f75969db44,9,33),
   (0x16148a44539ab3c036fe,10,32),
   (0x19f3562d3a88782b6c4d,12,31),
   (0xc36ce48f9997cfbeb935,13,30),
   (0x95f778ecc157016cb08a,15,29),
   (0x17cbd2349a5b5b9c4c4ca4,15,28),
   (0x6525cfd4d15cea1e6de5cc,16,27),
   (0x2d71eebda9ef692a5d2cc6,18,26),
   (0x1169dbb8de8fcaa00955fb,20,25),
   (0x16ed2e9fa097185b5bb1e64,20,24),
   (0x685850142afb6abc6daff3,22,23),
   (0xce40c078ed72be84113ca4,23,22),
   (0x58e709205fe1efa0c295d,26,21),
   (0x4313d4895e686a4b3f5e42,26,20),
   (0x58d3802198947fa05fe246,27,19),
   (0x676cc6dcea3984ce55c2cc,28,18),
   (0xd40988533ee929731f93e,30,17),
   (0xbf7857e922ada1ac5fa56,31,16),
   (0x1309606454233bbec66e7,33,15),
   (0xd5377b9175788eea9caf,34,14),
   (0x83260be82e3f7fbcb674,35,13),
   (0x46b4958eea1cb5c89824,36,12),
   (0x42965432ad83c36b276,38,11),
   (0x3683293f3eef5a3055,40,10),
   (0x1346d848e6a10941cd,41,9),
   (0xbaec39359d27d8b1,43,8),
   (0x180339139ff079d2c,43,7),
   (743320327343946165,45,6),
   (130964499860973237,46,5),
   (737138411983166,47,5),
   (1990932924630692,48,3),
   (19377819175585,50,2),
   (967822807818,51,1),
   (23281191748,52,0)]

set_option maxRecDepth 100000 in
private def digits6 : List ℕ := expandDigits 8 25
  [(0x14e120b4b473432d184087410c,0,80),
   (0x52cfa64c7edb0068375897bb7df9b,0,79),
   (0x8fcb03614c713ebf3a577d9dd15797,1,79),
   (0x81c8e97f69d8ebedf68bb51e07af56c356,1,77),
   (0xa9c1a05c71e927e07b869adc9d8de42c341,3,76),
   (0x488e1500b3c6664285f575042cf304f92aff3,4,75),
   (0x2c0e64d7a7a5403f053b21e17c71ac655fc592,6,74),
   (0x281f73e71f7c5b2a0b5ecfdd7a67dc3d827244,9,73),
   (0x1c780415aecec28543c1d67574740e3f725797474,8,72),
   (0x8187e9b9e41aceb8c343b240792d2f752f90f8a25,10,71),
   (0xf177bc3dd01b9ee29ba9d1fecaa6a735686fca2686,11,70),
   (0x1e08975cc5be04e0a92b8936c9b250eeec4e19c011,13,70),
   (0x3dbc479eb375da5664596be5d2cc11d33fe7980721d5,14,68),
   (0x458e7481c0a05d0d79ea201b502d32a579786cc299172,15,67),
   (0x43cf05f7eeef73d80436b9a063632d42f7760f24d7f3cc,16,66),
   (0x39b421d220d022624c9ffd744651252c5793f25b67c36bc,17,65),
   (0x3749851b1e78ff650d9d97e02ffbae38a71c99332974f3,19,65),
   (0xe50bd70a3c5d5290edf35b40a97b5217c5082bfb79db7b,22,63),
   (0x21cfbd7fa77eb70b4664184b9ae3df87d805fad79167e2ac4,21,62),
   (0x23c1f2cce2e0bfffefff45df31405591b311c39374d6986d6,23,61),
   (0x11032d0fdecc93451b4392e88874e7d9872d19b2917d3da36e,24,60),
   (0xea08c08ea1ac4dcce44eb0fe78acae924c8ceec0113c4740f,26,59),
   (0x5b4236c2ef301c56ba79401826b268877e18dc01139cbaf4d4,27,58),
   (0x2063cdef573e533145a6c4a2e66f3ab40e73b7cf6ce2527204a,28,57),
   (0xd6f975b0e53a676978a0af379a601c89281b9ac79fb783636,30,57),
   (0x63aeb75b0ca1ed8d8c6e0bfc6ad45b18e6b0127c5c07fff4ce7,31,55),
   (0x1b2919e9e99c1339f8a36d8746dbab5140fdbdca5996380451a2,32,54),
   (0x6cf9fd6945178cbc2a57692ab1bf8f162d4da56ad1a3310a907a,33,53),
   (0x3269ffb3762c0f3e683a08d98d57e0037f984a4a4d6c09b3ae33,35,52),
   (0xac72645cada7d43abebe9fd6246c8aecf85267c18bd14e181f22,36,51),
   (0x4446d1d0b6d665f9aa3afda7dc1be6f6c58534772db9ab93ebbc,38,50),
   (0xc898d5a02edbb18a7cfd3d574025aef63083976d8f97312c5caa,39,49),
   (0x2238634e91e2487e40c6ce144a5a34a463de036aaf5bb31eebf64,40,48),
   (0x56e612fc65f6687642a7a2e531b0aff14693baa443b5872561ad6,41,47),
   (0x19b25792fbbfb6149fae1d2c4499113198891af0e56bd20180e9b,43,46),
   (0x38b2ef3d00fce2e3adf0e1aa8aeca31ce42448f88216a4971beed,44,45),
   (0x74d06c1f9b16737b2302c61e0fba7d306f07430a5b77eb168b364,45,44),
   (0x1c1e217a3b64bd7a486d8f671c5549e30c69f2d216bb78dfc4ef7,47,43),
   (0x32a6f88a50ee4b0f09ee2bb410004074195fea5f3dbcffaff3be4,48,42),
   (0xaadc600273e89b2880689f977f6db3c9f4fb4d68cb262dfd9096,50,41),
   (0x10e000b4b3c592bb137733dbd1fe7737f73dd413d43ff2b067876,51,40),
   (0x19001fd79721eefa5ed6e5fe1e9ba0e409dce0c303a47e2bad0c6,52,39),
   (0x457cbc4b43c45ef4a302fa501147fcf9e4002daabd31e5149bc5,54,38),
   (0x2d50464a977e4f38c976df614bd7a0a50800c10f2df9aece212dc,54,37),
   (0xddf0e9d6718a50ed890310384fdf63d3d2350f00b2a2dc0730b,57,36),
   (0x7f9c75f11a1d67c7fd417d5b9618000f398ac22c697e86c10072,57,35),
   (0x227651a7f42c154eb93f8514e43a186bd49853c218be6aab8d9,60,34),
   (0x117ccb4394e763dcea7cd6001fade040b88f1ff4c1bda6151d7e,60,33),
   (0x10ace2a28f9eeed1adcfae64d61a50986fe18725556bcd7d82a4,61,32),
   (0xef0a864af5dcf1e3a4b026da478857978f96897f63276b9334c,62,31),
   (0x324d40adf3783303b1111b2ae4d15588a4c3cf84e68594f58f,65,30),
   (0x13e2be6eb1fad7937c1596e37ca8390416bd370a32e569c664c,65,29),
   (0x1d87aca0baf859d7b3e153c236b3a288c505921c138e3fc26e,67,28),
   (0x1495343735ed6edad0e2841418d6219bf3978f4d26b73894a7,68,27),
   (0xd76342b1bc727a65214668ad7380932948a69f661d2bcfc04,69,26),
   (0x108376d31fe42b242f975d0a9f0d3872e35a4ae62727f2261,71,25),
   (0x97e098d4547455a13edbdc27ba7d4a21581d3066d6d8e824,72,24),
   (0x51c108e262e803b63db93336d19fa342118e3f417867dd32,73,23),
   (0x52588b50c91ade951af389260adb76c02c53a6444c10b05,75,22),
   (0x26c24d7ab8a0cef58ef7098ce7e4ba605915a50068340dc,76,21),
   (0x110795c8634ec843bf2f1b9376114bbadbfff99dd16186c,77,20),
   (0xdf327c450db7cb5c73df724d8d91b49d72a57ee215975,79,19),
   (0x551501b6caba34a107e44d999cc03bdb4e4a17ff98584,80,18),
   (0x1e21b280e16fc281ac731da2754596e807e7f8a822d1c,81,17),
   (0x13c985f90e034d395a21022818adef8d2ccdb93ef42f,83,16),
   (0x60279c0264ecfe6f29ce892d784c039ebc5cfa6cb9a,84,15),
   (0x35e1d4103005b33f039e91b6642328ab38a895f1c7,86,14),
   (0x1bc50c7f7dbe5dc81a2bfb5b93d0e2c863345758f,88,13),
   (0x347783935c1788f2630b33e5fc607a1265bea3eb2,88,12),
   (0xb4f67d59e8fa41a7096cd683f4a66fbaa9bbbb6c,89,11),
   (0x46e092ad26b272e6753beaf00ac501a32ba789c,91,10),
   (0xc8a18962a559ae188b8a0690e7b3708e55da8f,92,9),
   (0x1fdaeeb334f640b8f552acc1a6e60825990464,93,8),
   (0x480d007d8e81536ac49b931c733441ab94684,94,7),
   (0x11f625bfa2848b41896724264482facd5784,96,6),
   (0x1f345f62e899599721f7526c94ec3a0c5ae,97,5),
   (0x5d010b19305d6c4707a41741554013a8d,99,4),
   (0x747f02bae6d446b93b23580febc7968b,100,3),
   (0xee8fe0ab4d07755c41ae72b457a732,102,2),
   (0x5fde71827c092e961ec89951d372e4,102,1),
   (0x716fd58ca0d9b169c6d41610746a,104,0),
   (0x11fdcfeefc944c1d2898f4146,105,1),
   (0x125d38995365d1124a,107,4)]

private def den6 : ℕ := 0x9d0e9f64f8db5eb526c3ef61941c5128e108af3e3a5d9b6090fd4d0721d02ee9b26e0fdb20004d9248d66dfeaac17067c8d8d5ee99c9d84b8b627702780000000000000000000
private def kernel6 := alternateCast digits6 (-1)
private def witness6_0 : ℚ := 0xf20f81b9460b11416598d31af360b2fe6a97108764c3ab459e4d017d4906f7f854e5b85af4cf14823d05fb31c2ce4424cdfcf2172edf2aa40e7b4858188936245afcaec97ecc758b2bd/0x15e0c2b150173d69a7cdf30d624800
private def witness6_1 : ℚ := 0x3df3d0696c6b34b9735e1d2418edd843821586fc44bf217ee51f03b8405447d51d67a2ac678031d0ed01e2b568e015c5c4484ffc720eb62e134461eaac16e0ed9949964b29ea7e0b5440f/0x3e3729a83bc216a47531ab2e0f7cc00
private def witness6_2 : ℚ := 0x32c100b77428336dda5fac6af2c0ebb49977e1893ab76a24c708a322f8d54d8da8202ece9c36c92366d16c5e7501b3c75d72f5a775a07e985048fdcf8e72ce9b0475ee00df3135ac30c3e4b588f7d5203ec2fefed5ad078d82a354322880887a660bf007b20bb90a147262c33585/0xd608c2bfff16ecaa428ba605f91f3f367662d479b1490b92f50836957877a921ad7e6800371711a068744738731daa201f49ef
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad6_0 : linForm (rayMoment 6 (5/2)) kernel6 0 = witness6_0 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad6_1 : linForm (rayMoment 6 (5/2)) kernel6 1 = witness6_1 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem num6 : linForm (triMom 6) kernel6 0 = witness6_2 := by
  rw [triExplicit_eq 6 82 3382 den6 kernel6 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case6 : (1/100 : ℝ) ≤ fitProbability 12 6 := by
  rw [show (1/100 : ℝ) = ((1/100 : ℚ) : ℝ) by norm_num]
  apply certificate_bound 12 6 (by decide) (1/100) (5/2) (36/25) (8644219/5000000) (6*(22/7)^3/6) kernel6 (full_given_weight mag6 digits6 556 36 25 8644219 5000000 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hh := area_even_bound 6 3 (by decide) (by decide)
    refine hh.trans ?_
    norm_num [Nat.factorial,Nat.doubleFactorial]
  · rw [rad6_0]
    decide +kernel
  · rw [rad6_0, rad6_1]
    decide +kernel
  · rw [rad6_0, num6]
    decide +kernel

set_option maxRecDepth 100000 in
private def mag8 : List ℕ := expandDigits 128 529
  [(292201234307,0,54),
   (429871200724939,1,53),
   (133354854929790002,2,52),
   (0x10458f0e43e5dbf18,3,51),
   (0x52a1491b28b8ccb0a8,4,50),
   (0x111f741e59dfdc6e6330,5,49),
   (0x27f4e7e4b0395e6188660,6,48),
   (0x8a1dc380183b7c98ff48,8,47),
   (0xb77aa1b0aa9db784e570e,9,46),
   (0x1816b42473b5b1fcd0e73,11,45),
   (0xa3a0271a024c66f7b8d5fe4,11,44),
   (0x7259b0b3d617ee8639ec7450,12,43),
   (0x85840aa101e4c23d72fc84b,14,42),
   (0x20f6ea894ab3e1e12c2cb57ca0,14,41),
   (0x1bd4089bb5920c6e41d261ade,16,40),
   (0xa21cb88a4f87586813daab597,17,39),
   (0x33503313cc92e0947555554ff4,18,38),
   (0xe3794438d314c4d7c7fffe1ff8,19,37),
   (0x377f472290a6921887aa7e4b218,20,36),
   (0xbfc2f8bde6a39227030f19f95d0,21,35),
   (0x24d395f45c05880a3292ef5e0160,22,34),
   (0x65086af06c371fa393f86f8de740,23,33),
   (0x1f0ba8775748cd80aa616ebca15,25,32),
   (0x44989148836d5f7626687be3d1a,26,31),
   (0x88992c990b0388b9c16ab1312e4,27,30),
   (0xf5ba62b1d032e066dba88b2bce0,28,29),
   (0x1901f9e006a2e71ced83f650a010,29,28),
   (0x24ebc10bd6bfdc1804f079b75a20,30,27),
   (0x317dbed5c238a6cb577c8b009f40,31,26),
   (0x789945527d6834fe8d05663614,33,25),
   (0x85a959202ee00c1a702555c11e,34,24),
   (0x86d3c81ef8a83d304251f4ad94,35,23),
   (0x7bcffb1573d87b04edacf85d38,36,22),
   (0x678093a8e40fa7f9f21737fc50,37,21),
   (0x4ebd37d6266d8fe2da8cbc8860,38,20),
   (0x6cf3e97a0d903fc9c488a97d,40,19),
   (0x447cc3fb98aba25524c4ca71,41,18),
   (0x270ff25fa42b4b923efd0cba,42,17),
   (0x142e26057fe7420890c958f4,43,16),
   (0x96c2cbd639c9520eabe22d8,44,15),
   (0x3f731aaf31041b73c7f73c0,45,14),
   (0x2ffae2f79e05bf429ccb5,47,13),
   (0x103b65e78c50005ddca6e,48,12),
   (0x4e3b6bf44088aebbb3d0,49,11),
   (0x14db707a1e7b75d9dacc,50,10),
   (0x4e2ac5ab8c8ed9d77c4,51,9),
   (0xff075443d456e32698,52,8),
   (0x2cc03b3a5d43633d10,53,7),
   (959404752797036740,55,6),
   (0xd2b4e61f5dd09e40,55,5),
   (11858615048529481,57,4),
   (920949047600364,58,3),
   (52121363350604,59,2),
   (1912059145112,60,1),
   (34120974688,61,0)]

set_option maxRecDepth 100000 in
private def digits8 : List ℕ := expandDigits 128 529
  [(0x2c61a209baa95363d2aa5f115e7,0,108),
   (0xff70e077844f97fe24e9e71e5645f1c,0,107),
   (0x41671a8149c2f5712304bc0d970ed97b1c,1,106),
   (0x7ac8611bf82132dd7620a59280f5b3cef3b4,2,105),
   (0x85cd0856f0f04e5449e555ede369606e362a24,3,104),
   (0x6055bd4e85d92424b986814400c2665a9f899160,4,103),
   (0x3192326a0fc8566668e28b589c0cdb09b368093750,5,102),
   (0x13361b64cc0ff829b398530051850f443e3daa5ffac0,6,101),
   (0xba4b00a310107ae89becc95d14f099867e939b9eaae,8,100),
   (0x2d66f11bbb618db1a86cc52ff8fcd69224f250cb15e3e,9,99),
   (0x918ce07253f8701fbbd33871790c0d849925e233ab6d5e,10,98),
   (0x186712b0b3efc8e2cbf84037f9dc17b249ff65d1046f4460,11,97),
   (0x37938e8a8247ad5c3fabe34f435332e5ad2b02f667b20edf8,12,96),
   (0x6cc6a1ac6f18dc1f99f052ea865c3efa8f16af8c59d1038f20,13,95),
   (0xb8dd10793495d300d6982ce5dda1bf5cea72544eebb32827660,14,94),
   (0x2267a77d24763bcb0372891512b004d106082c907b731126e1c,16,93),
   (0x2d39bb17980e29baabae563cf8c2de888ba30a00b16594af7234,17,92),
   (0x34d8627605ba57cc6c1c349fc5b65653415fca323b286c4fc6d30,18,91),
   (0x3738989d8a63f7a278ed67b06d5ade5fcd68b66811dcc542081eb0,19,90),
   (0x33e1b737e2f0a1309246e99678436366204f64de2281767096b7560,20,89),
   (0x2c09bf124b5393da3f4ebc26f86c119c660534ea7cd9c77e79282560,21,88),
   (0x43d6457eae7f083ea43ce5ab71740cd107aa65f888532a888b3bcd2,23,87),
   (0x17cc739e66337a924a840143c067c5eb4dc62d669d8ec689106d730ac0,23,86),
   (0x1e885ae9d8f3342bc74a2004d9e069d9cfb04a85eced091ed09253932,25,85),
   (0x11f728e92c0b03b464bfc39f8a21a1a355ffbcfb6f3a10e98f4a4420a4,26,84),
   (0x9b9ba598d9829937572b7ed32c061043f10760e7d9e64a812e922e7268,27,83),
   (0x4db722e136e2baed6bb4828f33edec2d44dcd43df44cbb91e07eceaaad0,28,82),
   (0x23e65e03109adccb7014ac49a8fe276c33ba6ac8d5617a9659aa679b6920,29,81),
   (0xf6000f7d6b02b328468c0cd148aa776eb9a64570c817f48ef49ee3137d20,30,80),
   (0xc3c88430cb638127442ee06bfa837d4f0fd63db19d83c5ddc51678515c4,32,79),
   (0x488950a11cde38989e75bcd4af64d3464b3d38d6c98ae3d0229b8b6f4346,33,78),
   (0x191187808a1bcb1fde225f242ca9c4293ba27a8f3ddc49369c5e749afc198,34,77),
   (0x81882b0f2f46367d4468c324f02766216a8cd6f0855d97893c6ebb4556d04,35,76),
   (0x27276efa53fbd4a31f0ea38d54d1bfcfe3e9117fed0705d826cff46ffb0750,36,75),
   (0xb183bfa54a84560f28693bb5e7918b98ea71bc96fe652c9da170bcf59ad9e0,37,74),
   (0x16da05f2295373354b303be418e5f4dd040e2b863bbf795c2b77f81585840,38,74),
   (0x179db696d71177e1e04cbacd650f2f7fa159ca87588f8b45794150865ccecd,40,72),
   (0x58eedf9183ad79b6defdcc8de8b0555887b8db1ce48174cd4cec2d66a93692,41,71),
   (0x13b96fad8bd45cbd92b5e08c8b3415105dc293478d4e47ab5774c9b3b2156ce,42,70),
   (0x4207dc1e9555654b5e6e4e5464472fe84d49534f55a5ff171708bf42c5945f8,43,69),
   (0xd0bf796fef07bb6026c5af9645018bced9b29ec26a75c4af42088a5e4710d68,44,68),
   (0x26fcfc1b7f2ac79aee05f7feb13d2cfa5b8edaf55f7d1fa3e658edc9d4d3c2e0,45,67),
   (0x6e3bd7928d68c3f7e5a2d51a8814a58fc3342a06a6b07f30c8b10e97dc59b020,46,66),
   (0x24e436e4ce14de8fdea93237d878bdadc12ef061870bb275e35dfda7882db88,48,65),
   (0x5d9a948399cab5ffd579d1ad7e281ebc07e87916cc53a86b62b78a87466e105,49,64),
   (0xe13e480162e9ef0bd2555dc19364e05164bf1c3bb15321ef1c1b075171d3e90,50,63),
   (0x202671babdea55801b1ac11316201c9ceab440b3bd449a60d334ec66c7d80f8c,51,62),
   (0x45ba7efffec18cb5414706cc255fc89adb0c20d96bf132b599bd08a6ef0aca60,52,61),
   (0x8fb4d122e17d368ea91377a101dac3593458cb49f60bc4f168510a903618f9d0,53,60),
   (0x23330677f673fd109161156194efdfc4fab9e9c519b76136e5b77231fc70315,55,59),
   (0x20ce8090e0949f02258f6d982f75cfd4e13ae505d195140757c5a502323e2e840,55,58),
   (0x74676c9492300ccd836e270758f61f9ee4abc26978e1bbefcccef2afc2665e8,57,57),
   (0xc4a1dca4ebd8dc3dac505e2a1b720fa2dd64aef527adebb22e73f4cb12a55e0,58,56),
   (0x13c64f83ddefdb03b8b117b38e25240911c4f8daed6b47f7829965390db71af0,59,55),
   (0x1e51f13131471dd7e87b8627d79f1c85fb69b41c1d581ae76455016b50228338,60,54),
   (0x2c507bceac3e35acc081e877cf3251b8c764022fd386bb7c754a2e6885f9df60,61,53),
   (0x3dc1a25da68cb5e73a810bed2989b059deb2fa130752a32a0fffb09c73e6fca0,62,52),
   (0xa42adb37fc3fed5e988857de4fc7f0b668e594449b487f411a271300c8d28c,64,51),
   (0xd029600ceae3b6c6b21e608726a4016809383714a99cd35157d79435b99959,65,50),
   (0xfbd9317e846cf7b782a92d45c2efd88110181a1bb6fcccc1f7f7f2883c5d6c,66,49),
   (0x122c9612c6fbf5aee3e6bc11ac7823540a31159adc1e8e5b68cabccedfe2128,67,48),
   (0x14073e2e977d4b2067282529350caa088758c84e8c502288707ef7e493f2230,68,47),
   (0x15118077742244baa3b4e3d17370fc9a643d28d89003f16883c542bc1a4cb50,69,46),
   (0x2a5022e7933571019e028eea736f9f922e01f8905a05b181ec93dca5cb5a9,71,45),
   (0x14480aa618c51826c62f48f146ca2bc29a041ab62255719cfb941b66584ae40,71,44),
   (0x251f0aed36cf3aba96b68b4875e03957606752426273783094fdb3c6b7ad6,73,43),
   (0x206dfeef3ceaf55b348124f4c5a4e4f3316ac196b52d2fe5c950601f71d02,74,42),
   (0x1b0b0c0731df946e71d664fb884eb33983757a1bdde30011894087bf79798,75,41),
   (0x15861ea2a4d70c917b4751ac77e42860450961fa99afdb323ad0a782a75e8,76,40),
   (0x105928471d50700c7f0cff7ed74f7c7670ee0b35b4ff65fa60fa9782f6840,77,39),
   (0xbd8fd847a774b6743668a33889b253c1fda7b25e350feda03bd978850360,78,38),
   (0x10617708b7af7ecc327498761edad15ca43c456bd96d5eac5cb1fdfe3df,80,37),
   (0xaccacfe60d3de3b88f8a14c8ebcf1baef3ed9af34206cc1924a116a242,81,36),
   (0x6c9badab72852f07f3a2c77a2e2ce5f3968d3f5155e1546e0a99afffe8,82,35),
   (0x410f68612a7e4bcb0804e1c06cc34b345e2eabe837a125460395d87734,83,34),
   (0x2520f741c26617d4c7edc3f219931ebffee2e355efe3915a8102c2c8e0,84,33),
   (0x142d46a08ddbc2cb0b537e96b0ca56ad43555105a157561433ba294250,85,32),
   (0x14df22bbfd2b079921d9ec018e673006ea39dd4402012f7d7a33139f,87,31),
   (0x52264fe64e2268968ae167935c2578b40987fe5d2d4367263d2324fc0,87,30),
   (0x4cd82ddc9de4f7dbc526290e61cee8341dbe64552cd64dafb540540,89,29),
   (0x2224bc94ff8ab0d0c7171a9cd870262061695bc02b6240dbda03316,90,28),
   (0xe66a8618be121f5e452559d215dc3f53ea2e3411cbbca7ffb01ee0,91,27),
   (0x5c2d5b2e2282c9698cd8a53ccf5f297ec3e691ac3b04d6276e8b40,92,26),
   (0x22f16376757ff7f3cd9acfae67040055c668e5b0d434f1acdd8e20,93,25),
   (0xc8a1b221a51d68c0dd2150fed4277bd79f9574703cf2bdf16fdc0,94,24),
   (0x8828d89056051cfb8f4fd0adf084afbc400004dff9b12b35f6d,96,23),
   (0x2ba26fa024135201285ace2ceed4a5af6250762b1a49839addc,97,22),
   (0xd302cf27489a7c0f9cadaa321d5476c2256c8b54408bdfe22c,98,21),
   (0x3c0f31051626f18dff6a91f68f96aa2d31b91f7e440ed69aa8,99,20),
   (0x10124a27e63fd4211f69fcb66feb821b7dff1c0df3fa007430,100,19),
   (0x40928c94c5237cfe63b6867a957116c1934304c362f085320,101,18),
   (0x1e5ef0eb3212a0f98db85e35221d7b27c588117cf383ea2,103,17),
   (0x3563386a1417287b536bf895bc6b93657a42a4657ed99540,103,16),
   (0x15dd9c48e986ec3693a8aa42a94d06471be0bfb45023bc,105,15),
   (0x429393b37c63f875ee6561bcdce2a36a3ae1f28d5701a,106,14),
   (0xbbc2dc6b6b6d85d27e7cbfc49951d28dcc75165b1820,107,13),
   (0x1e8a7c89f1a0897545d33814c163a3763725f2bc70f8,108,12),
   (0x9212ae5120466d4279555b51ed8e79cb548fffde7,110,11),
   (0x13f68a341d6741a856acbcf401b1e35704e178d1a,111,10),
   (0x27af55e3dfe0da6ce8cd1f174f424dda834a1573,112,9),
   (0x473c4a179ac293e24f9159158084d9af5008711,113,8),
   (0x7287318b569b32374d53755c6077f5af54ba30,114,7),
   (0xa34c56c1b9ad072728a1d4787974f152a39ac,115,6),
   (0xcbfa3a434602fe5df4ec5be36c2cb1d49970,116,5),
   (0xdbc23a22fe34aada26adb837a900f7ab240,117,4),
   (0x190254124bb81e8234d64446ab6b7bfc5,119,3),
   (0x95ac20328b1d7837be3d1228b43e64140,119,2),
   (0xb0accd8ac054caf92a747591069620,121,1),
   (0x4d232fd7f0323f414fd9a23121dca,122,0),
   (0xab7f619a34d9c75635f47b2f0,123,0),
   (0xbc17e027b6e06537f6b20,124,0)]

private def den8 : ℕ := 0x215403a011fb633f4c689ff495aa75fa7984d707564f82dccabf7f9aacdbeb293ed071f8249912c9e2ab614ae8f82ea4bc72f69fbc3b3d9f1be3035d7ec4b45b7676058907f2628c1a5ca978c2028dcdd484f4543fce5ba00000000000000000000000000
private def kernel8 := alternateCast digits8 (-1)
private def witness8_0 : ℚ := 0x530cf34b99b31969424ff116194d700e24874a98a7e200b5925c1e7709e927b4262d5a81ff7e9006e26b9019ec8285c75672ba9d5237a2db2eb553214d7c9a0160ea147bc1321fd79dfb3434688e2c5113d0f878a8f935dbf713ac39a01ced46ba1286429f264c261ebe475e026f98e3916451986eeaa3f47a3f2d298e766fb3c908be3b6b2333f986f29739216a8fbb0bd3011dc72bb0277b8a2e6ae44b1/0x2d7fb0e268591348cd959f9df14fd357c9f6ba1a0000000
private def witness8_1 : ℚ := 0x3a7b4205dfa0fb384546e2e2820cc329c42e3bbe0d57e6de14f29e6a7f6f186537459ae7147a5b14a36e7f9fe9c7ce1eb57ec7acbb181223151a25196afa7f2cebfbd0d22c95bbf198d4a3aba1f106af834c7ecb7a798742a9eaf03a6018251240b335a1175a94185e4b57ca453a638baebd2c16cc25bd02333c21da4ea91817ea003237f347b8dd4c9e99c5426f6aabfe2e67aea96c5612084d667f0a19921/0x12f5345e56251d5e55a90281cf36980f3ed17835800000000
private def witness8_2 : ℚ := 0x7627a94f6ca2f4a2b686c542f6d10a548ac0e099cbdf9a22d9a7098e5e74ae17c31bef9b625fc82cf2f047ed70d174ac55e6841ff1234d9c6aa2cf82481038dddbe355871a48ad8e384a7fa985b4944f97e35827ef866ef6b21ad5b9e16223e050e81fc267b1a449b637fca900620a9f2cd765da4632b28c65a8cc4db7eecc32b28a85f4511585c3ec6e0556361738ad3163d5c1861f4e013c838d6e498574a13493498a3b7a1d95b344106b4cbb94186907dbeaf1f7024f4ecee87a79e24edd3b5d11ca3e4b9a8f5073a5dbd22ced51/0x183c05f5efadd2a47f508be6f3d898dd59e1f9c629d4f18533164cca1b20492273b3cd2440aaf2e6778100bf409350d143f79242f4385205ec6bd2923ff760d315520a4d55e1d8cd269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad8_0 : linForm (rayMoment 8 (23/8)) kernel8 0 = witness8_0 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad8_1 : linForm (rayMoment 8 (23/8)) kernel8 1 = witness8_1 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem num8 : linForm (triMom 8) kernel8 0 = witness8_2 := by
  rw [triExplicit_eq 8 110 6411 den8 kernel8 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case8 : (1/200 : ℝ) ≤ fitProbability 13 8 := by
  rw [show (1/200 : ℝ) = ((1/200 : ℚ) : ℝ) by norm_num]
  apply certificate_bound 13 8 (by decide) (1/200) (23/8) (169/100) (3898967/2000000) (8*(22/7)^4/24) kernel8 (full_given_weight mag8 digits8 1180 169 100 3898967 2000000 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hh := area_even_bound 8 4 (by decide) (by decide)
    refine hh.trans ?_
    norm_num [Nat.factorial,Nat.doubleFactorial]
  · rw [rad8_0]
    decide +kernel
  · rw [rad8_0, rad8_1]
    decide +kernel
  · rw [rad8_0, num8]
    decide +kernel

set_option maxRecDepth 100000 in
private def mag9 : List ℕ := expandDigits 2 9
  [(2428464619211,0,50),
   (2882826515523057,0,49),
   (66550043176827477,4,48),
   (0xac119e22690dfccb,4,47),
   (0x21ef6687fa0998fcd,6,47),
   (0x16e351180fe7aebead7,8,45),
   (0x9e39cdd1b021dad7125,11,44),
   (0xce1b36fc43c70223a337,12,43),
   (0xb9e60b691b09212e7755,14,43),
   (0x2a630a704404f6808f4509,16,41),
   (0xc73289c0b06d982da1e87,19,41),
   (0xf56dc39e7e687685cdf161,22,39),
   (0xe1c0c1740d357430a77e713,22,38),
   (0x160ccbc0cd8d1f6aee0eee91,25,37),
   (0x763a5148b3a60fe04dec123d,26,36),
   (0x112220bd01c52c2b83b9fb51f,28,35),
   (0x114d9f3a45e7a5a025dc39675,31,34),
   (0x3d452069bb5466ffbfb6ffbf,36,33),
   (0x54facd77fafe6f9d10ce6339,35,33),
   (0x8416af26b7dbdb92d6e32be55,36,31),
   (0xa243ecb151489b41a37a34563,38,30),
   (0x9e1ae2a46ede000d188419e1,41,30),
   (0xae829597cf22caf3b4653aa67,42,28),
   (0x4cd373cd24ddd4617247e2cc9,45,27),
   (0x1e6b829fc87afc9934e6ed7f,52,26),
   (0x2b6a16ffd416f71bad05098f,53,25),
   (0x1bf4f58f0fda208a05e784011,51,24),
   (0x2087867a586d18ed3bcece3ef,52,23),
   (0x4471ed7e4c6958a7db8a717f,56,22),
   (0x1cf31a40fb3d0bc4755a75,63,22),
   (0x381473300b639a53970f0feb,58,20),
   (0x15d5c9175812c036de1a0b8d,60,19),
   (0x7af54e870c4b523352af7fd,62,18),
   (0x138a1627adb34c1966b84b,69,17),
   (0xb331f600c2e0eb88deb047,66,16),
   (0x2e38bee4689a6c580152ff,68,15),
   (0xab44a65e6fc90e6084afd,70,14),
   (0x4700b2416d5cb73e6667,75,13),
   (0x68fc9ee63a5c4f2525c7,74,12),
   (0x11389db4f0e7b9805243,76,11),
   (0x27e1113c9712050c523,78,10),
   (0x2872fdc326bb34b86b,81,9),
   (0x8e78fc75e69631e53,82,8),
   (0xd75af561338028b9,84,7),
   (154971225849028713,89,6),
   (82126201110614489,88,5),
   (4389273615976885,90,4),
   (11365210418317,96,3),
   (5479029960555,94,2),
   (13350265231,99,1),
   (505433825,99,0)]

set_option maxRecDepth 100000 in
private def digits9 : List ℕ := expandDigits 2 9
  [(0x744b5e0e144b388445b5189405f,0,101),
   (0x43a67bba52f3f3bceb8913077edc09,0,100),
   (0x1c6bdb5b39ff4e3b58cb06ca714dfc49,0,100),
   (0x3ae9fcd6a1ba632991e348f60788ed516f,0,99),
   (0x15f331ff68013eac1b96dc11be131756ffbf,5,97),
   (0x145c530712f834a31c4d50a2c03787bf1009a5,5,96),
   (0x3827c7bdc3c06be0910f18f561236afbfcfc8c5,7,95),
   (0xf018844327fbbaa9cc0be07bfb0adb94dd583911,8,94),
   (0xcd2a16a770b678760656210d40f068f8323e1a645,11,93),
   (0x3fc998dd6aef14c7f9adac3cbc7d2f7915b72750f7,12,93),
   (0x29e0a7c0ecb2b75d6e7f58c06e215d0b4ee18c511e9,18,91),
   (0x499af8ccd121863a13ec57f4e9c088c6fd2ce95bdbe7,16,91),
   (0x8c78a04a7825e1cea9790c4b5c2b48b9a592cfc47c21d,20,89),
   (0xcea391dfe253ca4af2cef42e014354483807b34472c125,21,88),
   (0x8502e878da76f55f531d5dcd2b09360c88f3c6e51d6511f,23,87),
   (0x970d11cd3a886032a91aa923da6ecf307aab86e995203a25,24,86),
   (0x2617b5b69fb9f047ab6109d3c51b69e6eccf164f62cb6f7c5,27,85),
   (0x3d0d21fa00388cbfcd08cf08110b87b1fa54547159c3abe21,28,85),
   (0x6f4789d6f59195a640c072fe22bba4917524c1d2f04dc548b3,31,83),
   (0x90b61c8b258cfe45d3bddab90e4b7a6e0ed11b42a592c6118f,32,83),
   (0xd801c6f2bde1f99e127e1224f8f1a96213ab44518ab8be52a97,35,81),
   (0x413d48ec04a3df5f9a1f06d78d49c0dbe626a29a84c9c2bbc02b,37,80),
   (0x12015e507819f409e54ccf1ea26ceef85e6e3532af3837c4395ab,39,79),
   (0x48e48ba727bbed1c8044da8ccb49cac7ab9d816e42cb462728707,41,78),
   (0x10f5b3607a3585a37b6902e88f2e3497572e2797dacaace48f0fed,43,77),
   (0x746e994a1394ddca7356dd5b1c9de73f5d83c925c4eac7cbcc089d,44,76),
   (0x5c5d1d581c6a6a02ca79f848fda376259f51a35cc647e58cd0888d,48,75),
   (0x21f2084f7bbf990441e6b14d273fc0913e854278b03bbc6b5f7e99d,49,74),
   (0x2e569e46938af050fef969abcebfd5c9438d4f7f67f1610293cfd2f,52,73),
   (0x1d6d866507474c6be8225c758fe3f8e1c0aa34a1e72398c79e49583d,52,72),
   (0x22d783f0eacba1669269e525261aeaf42b7241e5fcbff06d82451259,55,71),
   (0x9a14c7cb3693fd691318ddd3bba60c975659b8a2fba19def6d51f96f,56,70),
   (0x4fa976295ef862c65b0499d3365ac1ab4ffe80733cb2eba1a3887b1f,60,69),
   (0x134a0cd90324e261645ac102dcdef776c4f75e77ecac469e0b14ce48b,61,68),
   (0x3e4ef3c2a2f98be3e0d7208d76baafbb26a6d2c78b01cd98eb4a764b,63,68),
   (0x779fa8a08d9e8ee896eb65bd6bc44081aa6691f55848f73f86f68bc5,68,66),
   (0x2ffde43deff478c67b194f10fd65626127dc902b51bd3245269617c8f,68,65),
   (0x9101e2a6f5a717227a6bbb627b7402b4244802adf417f1d0ee12c101f,69,64),
   (0xce7497b86406de411b28f3be9eb741f7a5d1c9ca9aa05c3b00b095adf,71,63),
   (0x22a94584f8a9ed0f9d589d3a7f6d0bb7f1087457d9b8e9f9ce84ac9477,72,62),
   (0x15fa69deacccfd8cc1de481219f215ed413e074173ab315087ca924c25,75,61),
   (0x34adf4a25bc259e47e37c7f8a94a7ef2bbee8d7811bdacb1314d249149,76,60),
   (0x1ddaedf1e50a5dfdcfaaa95d436c5e4fe74a3ea240f937805d11a883b9,79,59),
   (0x20074ed5a80235a52dc4efd42b7acdd5399be7d37f57da25a004ba7623,81,58),
   (0x10458a9c0c61a67863a6d7c703cafce8329310e54e513f1cdd5640732f,84,57),
   (0x3eacee4c2f284a169c59a6f2e475d8c7bec160c45ad66865f6abda33b1,84,56),
   (0x1c9db7514a65199da8423e08c1b6bedf2168c958e01dd3c23014200e1,91,55),
   (0x2c135d07477a0a6892fc6127ff7637eef66a8adcfc09e76dd668795d1,89,55),
   (0x1463ccc46d5c7b569abb27b820751136dc93db46a25f942710be7da385,91,53),
   (0x7f6695e5dc484b64e21e25746adfec9e57cb3b7502d1e06c5d2aa4d5b,94,52),
   (0xbd119ceae0ef7509ed497f9d18893ceaf5fb1c964182734cf604b93cb,95,51),
   (0x8555c0530e01cddfb7cb8615905e13b005bdc68c9fd67b056b7a04b37,97,50),
   (0x2cb28b8bae7da1967398b5d4f9d043ecdfdb4cd80f0668147a5169467,100,49),
   (0x38ff092eeecb5c9b3d86b7baf3edee1dac1e9e025a59a9ef35940c637,101,48),
   (0x6d3ec66a22be1928f31d3674532e42a7ab00a0e57d48af8d3cde9af,103,49),
   (0x27e3172ea42c23e1eb540b2ed28e6cee840176ec32bcb5ff2aea1663f,104,46),
   (0x5797c25b1c1702bba3c5ff1d673124a13b2dd8a48ee8c2a1ae78c473,108,45),
   (0x16e1b3b59e1d59087ee82a643daa8e258f99180ef924b6161e95ad07,111,44),
   (0x2d826fcfc2e3766f66eb03b8d216dca6aa2d85e7f88fe895c05a3ec9,111,43),
   (0xac4b2cd372ba685b900d37c7802b07e5020ca2145101edc2b74b895,114,42),
   (0x4d99d3a7b582445e1bbdbab7d5aadd6449ab40307ce2cbcfc70741,120,41),
   (0x850d8f86c2ff72ff6af4fcc747aecf864f8bdd4959f6e826985f1b1,116,40),
   (0x1b22f509058fba48e18e17425c1f3ec137c7095a73f0f19ffbb6571,119,39),
   (0x15107dfa330ef0135a382b3f0e66edde733ee170507d9acd993ecbb,120,38),
   (0x374e94f89a54eb826438f139bcfaf90dee4c80ced3176052b9aa7,124,38),
   (0x2bb34f27bd67098cf7cf10dbe79093cfbba270a954721623e5acbd,124,36),
   (0x3a5e6d169387d8142e37f13983b0a0e6924f84476152c584441b3,128,35),
   (0x250d73f12f60f9d2d792d8cdf122f39969c4889dd67c5df40745b,129,34),
   (0xb2cb393eb7e57030c83b60ee5244c7cc0581adb46ab5bf600c55,131,33),
   (0x666d66a0582fe2446f773ed3476ff5d946b89d7b598c1f7ff37f,132,32),
   (0x1bda1043d131f7b39e2f6707e97fc829dcb69e21878477045e7,138,31),
   (0x72f77f50251f1e72213b2f4a774b26d648d0e89fcec3be05817,136,30),
   (0xe0fbb7ec55baefbef11e5342d850a64aecf86b21d23b20841b,139,29),
   (0x249fb7fc3f01dc7ac43f3efc632d1165b13d8b1e5b616633,140,31),
   (0xb71660f35182792361be057d96a50f119ba89b4362a80b483,143,27),
   (0x439088baaf217628c7d815d9840ba5530cf25a25e01c91f1,145,27),
   (0x77496e1aa7821793fa5c1b982d271d6ee71e401907f3ee43,147,25),
   (0x2c2e5c66a5f54c7f670cff2d26a1735c6b8f723bb506f8fb,148,24),
   (0x3db7b04feff0fe62c5eb7a7c0587b8c88eae6f2d06ad887,151,23),
   (0x144bdd205ad431b75a3829a7a7b28585e98ff6dd4ceace5,152,22),
   (0x32357a4f6ea924e0a6a44d2a3c9da33f8e2e60d5f9223,158,21),
   (0x7499f09dd88033214dac6dc9b79644d3e41e658ab9e83,156,20),
   (0x1fb7f0f104093cbf842754c66588d56086ec94fe773b,161,19),
   (0x811b0661e430abfc9f5319878e0b5580bd4f9d4d307,162,18),
   (0x1ea584c2da4448f47e3fa608a7a7c426ccaeb8ee1e9,163,17),
   (0x6c55801189946e40c591f1690d4b22460822b566d5,164,16),
   (0x58da894f88d02bce7ab32586a34eb8b68a355cd43,167,15),
   (0x10daafb76b224ca90ed7ece19967b5d4b1c19f6bf,168,14),
   (0x5e4ac98bc54741fe1858f7917dec7df8978d085,172,13),
   (0xf214090f20823119ec1db48afb3e4e85581c8d,173,12),
   (0x11bce8947e9a8776db09744f9f6aa64f662af5,175,11),
   (0x4324e7ea273b9827bfdb6178d6c46232d241,176,11),
   (0x9112626be5b28f4ef9a7fa5252df8020711,180,9),
   (0x37651e03066a769fedcb3760d5c10dbe03,180,9),
   (0xbdbc9adfb6db0980a7f695f2c980cde87,183,7),
   (0x7e63691b227115845ffd0b3804d0ee21,185,6),
   (0x1222b69bf598c56504467bb39714963,189,5),
   (0x464d0cd35482ff6067ea85fc60047b,188,4),
   (0xdfb63ecb713496972312b8b5be3,195,3),
   (0x231210b04a3ff2fa703bc01b67d,194,2),
   (0x2081d3015e581318b274e29c1,198,1),
   (0x13cc5b2a1a3e5f62b7612ea7,198,0),
   (0x1521a59a6a54ba861fa1,205,0)]

private def den9 : ℕ := 0x5d5a4946a9b9d13f8ca8f877b40e012c2ccd96a294d9df322954f88359a08d307ddc8faf14c4cdc0a4328798a228481e2d22a378f2381a15a823906303356407b4904260b3e8f98fd4b7e89d7b6a2fc000000000000000000000000
private def kernel9 := alternateCast digits9 (-1)
private def witness9_0 : ℚ := 0x31b23381ea12f49c5395f35305c4d6382af49ae06d2ae77283587cf15152c34e671bac75edbda4f44a8fcfe566f2e600ea5ee4f9106542bfea5b5bf358665dbbe861ea0576a8dc337def35051592d94c44ea4b5f88158b5098/0xdcd6ea733bf16c4df8735354d8df5578fa66d99e4ece6317461eafc34488c4fd394f050b5
private def witness9_1 : ℚ := 0x77e1de81a24710fbf40572327b0d959a0853a4a25ee7fc62ddf82f2d3f0bae5985f46b2a043377eff36fec6dc87c38af062f92b234d88fc13821d5d6044c2ba61f4ba84ad0c913d22c6ab19c97c83e6af002530c204dc23d8/0x10fcd6f52bfee0f24e30417cae38906bc47e10bd6886079f5429bec040594a3add0614149
private def witness9_2 : ℚ := 0xa96411a65c503a73db05cf53ef2381c90651af815a65d04d89bdf68fe9e3a22ee242ce4717589fd732a9b0e9673828bae1eb4cef2d6c50f067ebb1e663c2ee98412eda8e432977bb91744f6c23ce3fa250a984f4277f5cd7508d547a3413195a7b94b10e115ae9f661bfbf7857f53729c74670d5bb0e0401b7/0x302b70ba4f738b46b43c4301d8385f5885cc4f37e894d08894e7482395773b59fcc3a7bdd97c2960392a317c3983f7a83bf015b556c4e627c9077c8640b4899d2e54c8bbe14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad9_0 : linForm (rayMoment 9 (3)) kernel9 0 = witness9_0 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad9_1 : linForm (rayMoment 9 (3)) kernel9 1 = witness9_1 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem num9 : linForm (triMom 9) kernel9 0 = witness9_2 := by
  rw [triExplicit_eq 9 102 6578 den9 kernel9 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case9 : (1/500 : ℝ) ≤ fitProbability 14 9 := by
  rw [show (1/500 : ℝ) = ((1/500 : ℚ) : ℝ) by norm_num]
  apply certificate_bound 14 9 (by decide) (1/500) (3) (49/25) (4591359/2000000) (9*(22/7)^4*2^5/945) kernel9 (full_given_weight mag9 digits9 505 49 25 4591359 2000000 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hh := area_odd_bound 9 4 (by decide) (by decide)
    refine hh.trans ?_
    norm_num [Nat.factorial,Nat.doubleFactorial]
  · rw [rad9_0]
    decide +kernel
  · rw [rad9_0, rad9_1]
    decide +kernel
  · rw [rad9_0, num9]
    decide +kernel

set_option maxRecDepth 100000 in
private def mag11 : List ℕ := expandDigits 128 729
  [(184843220953,0,135),
   (3522057724741294,1,134),
   (8816712722935088246,2,133),
   (0x1dfda133f5ef58301f0,3,132),
   (0x3f4c53ea256aef9ea0510,4,131),
   (0x53a00f20b8370a278233250,5,130),
   (0x97ae4dc32788e1773c047ff,7,129),
   (0x647af075b8a4998b6c2183b3b,8,128),
   (0x32d576e4ddb4ea617927c7ac6e7,9,127),
   (0x144eae5ac8bb408cd92f0b52133dc,10,126),
   (0x692fe95d8efacc11a8362e546531b4,11,125),
   (0x1c2c24d9975608cdd62cb9d1f4752ce0,12,124),
   (0x65942ca4f31b7b92fbf07971e9b3f2cd0,13,123),
   (0x1388213deb73120d2f671deb69f8093a360,14,122),
   (0x33e1869c41341a24336dc158f6f117c54240,15,121),
   (0xf060ce86dcb3a3213a55f28cd32330b8a25,17,120),
   (0x1e9ec609c7f663d95e1d73de28b842a099be2,18,119),
   (0x37532c110aec073497295534b8725aa4e1bc4c,19,118),
   (0x59360b832fec46ed9fe7d1cfa0f5cf567454c40,20,117),
   (0x1024ab2ad8f3b1b3ec184e679cb4a5e1cd54d2b,22,116),
   (0xa8bc3f2b8d8584d619d1c79863e873b14f63fe920,22,115),
   (0x18fd83006e6273969da29dbf04502f99e7a8a9e2c,24,114),
   (0x1af75d35bf719df8a37b82a3720136d7661371b986,25,113),
   (0x1a9ac7f9a8a5a4e6742552c5562a3c0d0ec9e502bfa,26,112),
   (0x18156547050d5ba3f9fe6dc10c7ddd8bf591ca064f74,27,111),
   (0x1411a11f4d840f432bdee540c5c8b54138a63c53a04d8,28,110),
   (0xf70b9b8815ea345af2f4a262a29dfcf86b796bda40130,29,109),
   (0xaff7e5d2a7fab630db9f0d6cd4ff5a5a903e21340e9ea0,30,108),
   (0xe8ac7db2c36d0866b886e62e12162c8ddfe6869e6021b,32,107),
   (0x8f1c98a215b3278295c4a645bcd7eab3553412a88a23f2,33,106),
   (0x521267a9c6b153187c646c809bcf6bb7df069a51457f606,34,105),
   (0x2bf91979323b7b1587528a0be2eae675da9aad8214326724,35,104),
   (0x160da38e4334bb39e187d4daa3a30ef242c0911aa76a8b8d8,36,103),
   (0x14bdf802a6321eb917b598fff5ca37bc3cf9b94d237ef76d,38,102),
   (0x494b68a1c0031bd93b3ff50d2c07b10ebed289131592b68f20,38,101),
   (0x3ce8df388841c0c19db3a6ec23b3f283fdf25a5b87b21ecc0,40,100),
   (0x17d7c3038ab1e5639e21edb292949f38f58c49523dda7936ca,41,99),
   (0x8cdfbc36cdda5741007fb4b4ef0a96176207a2a350c1cd3ad0,42,98),
   (0x31238d80e200a7515efca44ebbd88d0e97463c220d66ab3a51c,43,97),
   (0x1035cfcd79d32bc75a997fa91752a7eac12d09345c828611cfb0,44,96),
   (0x510283fc165fe626854a34a82cf22a7934616e7e779634b74cc0,45,95),
   (0x2ff74592de5edeb00e9de29cdb661aa67fc7c07ad35328697cd,47,94),
   (0xd79301709df1d6f35358abdc269629d4639b57d4e4bf700c051,48,93),
   (0x3982706f8963aa51c865effc8287a7323d992c3bcf8171caa416,49,92),
   (0xe95846e036e0c1422beeae13bca73621db154e81eebaee936074,50,91),
   (0x384cc5a56325a201c43664aa7e998d72be6416272dba72e733750,51,90),
   (0xcef2f415248d3cae93c19029b4ed9672bf1e6df2198d203d1bd98,52,89),
   (0x2d4e848af8a732c21f94ad92bba5c02a213b37b27d76c3a4dd21b0,53,88),
   (0x12eafe32656f9e3ae565a47c425c2116916cae84ba63b2cc9e774,55,87),
   (0x1e272710b1befa0278b96d4b58879cf9302a4b9fbca076cbee575c0,55,86),
   (0xb7937d9045b165be35c3f601946fafa9d52d8e49286d60b621cf9,57,85),
   (0x215f7ad36da4db1f808bad63f164aa4f582717144aaf7f953c3f70,58,84),
   (0x5ccf3a62f490014eef1943095492fd6d5893b00bb4ac060823095c,59,83),
   (0xf6e7ffdab648baf7c09b07ddd22a2201c8fa269fac2838d58fe0d0,60,82),
   (0x274b37964e92862492f6dcaa0a0e8d5dd4519b0d15ee942d1850620,61,81),
   (0x5fd03e6a436bbe824ddb4b136f3ea6eb470f01d64fddd649c3879e0,62,80),
   (0xdfd553d83a111e3864c1ad47cd65f3ed7d883b6313324155a7a8bc0,63,79),
   (0x3ea67b156fe383706fe66a7bfb813d2245d67505b1f46b40f32bcf,65,78),
   (0x8685018b1b9c941c7defedca5667052f94564f39b3a43b5835ba8e,66,77),
   (0x11512a3b78cf2041df0950c0d749b84ccb719773a5d5f98f59a68c0,67,76),
   (0x223a90317fa9e9c7a10e91b26c2c1a1f04d9a813fe96ea587802850,68,75),
   (0x40f2d77a6ca2810870c91547b78998848a0b94f5c08e93a2ef38c90,69,74),
   (0x765882b4735995960e1b43fda532507f6b8bdad0a2351a28907c920,70,73),
   (0xcf24fc03a9fe6688196953cab7f46c90093e0a9227166d4cf449b40,71,72),
   (0x2b8c3df52fe3314004c622ece4a0c6bc81abdc1c2881eb848af40e,73,71),
   (0x466486d7ccd6debe8e838837c630a34a392b9f4d5b35f2913efb46,74,70),
   (0x6d6395515bd0402e7f0430df16a01de037a03da62aa4ffaf0edf5c,75,69),
   (0xa374f919f928cb19a465e5d3a52ddf1964c2ca4019785e5fdafa38,76,68),
   (0xeae9b0d2bc4571e1c2261e7079c2ea332fa2afebba6ba06d934f40,77,67),
   (0x144c33a8135bc28617564b6624727e270681de66da38231398da760,78,66),
   (0x35ff15c74ac047b21ff5a40932c90b496357d9c32192f728156cf,80,65),
   (0x451c84ba4daa7d5905fe0261cb009b2b41daba1152e52b84794e9,81,64),
   (0x55218e37dd74313d8d348ce21d73bed7f5bfcf2905ce679138ff4,82,63),
   (0x64eeb069be013b4c68a498c61b20d0f9a3c941f8207b6c9f9bc90,83,62),
   (0x7330f136858242b1050ef89cfe09632af06b2581b7065e88fdea0,84,61),
   (0x7e8eca97564203403d946181f8455b757f7ce4dc6bd3e094a5ce0,85,60),
   (0x85dd5da1a604ef72ca01a271e5a5e852cb8c0747f7a6f575654c0,86,59),
   (0x110a57fccb1a06e3aa27781ba8d7ac9868f13eb354cfd05ef31a,88,58),
   (0x10b53768650a9b5481dca100d0a95644f71de7573e9f44c9fa4c,89,57),
   (0xfc5c8e2bedf85715eafc779d2a922c7a9422e81b0f52c48a32c,90,56),
   (0xe55f44bf655ba3ba9f58d75f56f11f8804269f4aa5b30c61648,91,55),
   (0xc8b71f87abac12dfd1f5dd8e2981cc0e6ea3dddcb9f9329d310,92,54),
   (0xa9175efb8e2b1eb8a782776b8261071b641a63873d13c2d0450,93,53),
   (0x89214ea36cf3d8108508c6db71071e8ac8740f4ace332bc63a0,94,52),
   (0x6b0c2972742e18779c6851f82647c985a7603ecfe89e03f1540,95,51),
   (0xa0dae999962b9b788f2c4c54038fa7d66c214d621b089be98,97,50),
   (0x744d95468568ddc6e01f9edc50c4c7ed62af1b00f999d6ec8,98,49),
   (0x50e949ae5a458662d4575c8abceaab4f5903fa38b301bb46c,99,48),
   (0x3626db6d00049acb7a5a44fa49efd610396ecabbc4e9e7ed8,100,47),
   (0x22dbee1ca4c35bf807eaaa2b6b4c2ee3001e21e6fc8f94ca0,101,46),
   (0x15941d572cf35ce9ab9e81f8e5034ab0964f656c83f096f60,102,45),
   (0x19aefbf479d66c094120ef6036722aa76e7ce87d711795b,104,44),
   (0xeb0bd2b96a7042e242d77bfd732cc045c8c301900ac4b8,105,43),
   (0x812cafc4394289ccf472795f6858347f790284cc0b71fa,106,42),
   (0x442fe605ec273d586a36f7ba81d87a9305adaf3b4540a0,107,41),
   (0x228f521880f3c974ffb2642207170b16cb42dfc5ebf9b0,108,40),
   (0x219fa4d0ee8a4499bc5eea3dc0e8df47642902fa9f85,110,39),
   (0x7d88dba83daef2311b0610677214aaa6e1d298012f760,110,38),
   (0x382deb70b8e2d56238e3ece77047dc7d9d4e5857e7140,111,37),
   (0x303172192765263b668e2ee4efcbc56b84de59845fd,113,36),
   (0x13cd1a15eb5d4ff212f698ea9b8e6383a1c56d5ecde,114,35),
   (0x7c9eaa7f4a216047b53ced158f95086ff11842ea74,115,34),
   (0x2ee5e7c42b03d006d939378fa07caee9380f2d2710,116,33),
   (0x10dfb3c0afa44bfac93a7a678c8292b5debf2fbec0,117,32),
   (0x5ccd58b909c539972a3f30e51cef6050411365da0,118,31),
   (0x3ce6abbec43e010098aaeaa459dfcb948f4fc77,120,30),
   (0x130f051722edf2b7782d6de3407e3e36e5bc3ec,121,29),
   (0x5aed8e3466cbebe8d6d8e04320413d1a2e03a8,122,28),
   (0x19cec86307f2b2738c304913efd49bc363827c,123,27),
   (0x6f6e1a416efeb1120562e8e758b94a785daf8,124,26),
   (0x1c8e1a04c7f68ba2e7546554b9f8c8d462ce0,125,25),
   (0x6f088dd3956c302547a89da7d04248d523e0,126,24),
   (0x198d8b11de053d6621db9cd26ab2347b8e40,127,23),
   (0xb1eafcc80aa9930c02a0eb3b2f4e92e0e,129,22),
   (0x24896b2017684973fe00b645a8c5bf966,130,21),
   (0x7115a186e8aa635943f83c45e8800e60,131,20),
   (0x148feca94cbbba9b048bae95395fd358,132,19),
   (0x3818d75f8633f211246955a369107f0,133,18),
   (0x8f2279e4fdf64b606039fe4a2751e0,134,17),
   (0x2a91ff7029ed8311dd89315dbea0,136,16),
   (0x5e22b84aab499a11616653039fd,137,15),
   (0xc0baeafb373141443249dc955a,138,14),
   (0x16bc1ba632109eca84239c1a1c,139,13),
   (0x275bfd55092e399f880299d58,140,12),
   (0x3e23e1101d9edbe45704ba20,141,11),
   (0x58db2d6ca17037d38096520,142,10),
   (0x7223d3c3d2d8d4eba67dc0,143,9),
   (0x104d1149b55d7a4d36cd,145,8),
   (0x105cd3e659981550540,146,7),
   (2047270520637125135,148,6),
   (0xa735fe2990a58db8,148,5),
   (456435814642392176,149,4),
   (13677483241830336,150,3),
   (18553170422,153,2),
   (34798071223,153,1),
   (252162394,154,0)]

set_option maxRecDepth 100000 in
private def digits11 : List ℕ := expandDigits 128 729
  [(0x5d5e1f9897b360b1e899437d85,0,270),
   (0x1b26540c22e4e709bc83e64df41870d4,0,269),
   (0x4fc39e6c6490f475c7ea990521bc09e8de4,1,268),
   (0x5156f8b5e1cf032e7d22f0b8af83da637c2870,2,267),
   (0x2b2268ba098f5376b782b01fc6ae077be84159fe0,3,266),
   (0x4f84734753aaa5b620af1ad6cdc9e8e5d0431b970,4,266),
   (0x32ad953e134ff6e95811b6ad98f8c00cac284179cd6550,5,264),
   (0x107d3e312c79dcbb109591a4c7fbf936549e3063ab7882d,7,263),
   (0x20a4da3f5d3087ced7511c0a24a776586d5063fd41b41828a,8,262),
   (0x32da5c2cd5d756981ed5d585581f3d32138bc88d2246d78f9de,9,261),
   (0x4003cf98358c3265cd5a24b3930712eeeb4043c4590d7ecb3eea0,10,260),
   (0x42856464154f7cf5af6bd195dff6c7f12f358e1146a8b372c65d168,11,259),
   (0x3a11b8efee6ef5f01f6534dde60aeea51c148bb0ad2a76bc6d7773f18,12,258),
   (0x2b359ab344cc311bb2345b761eda74e02296ab36d982fea275aacca06c0,13,257),
   (0x1bbf457148ecacbaa176677027527bbf2c3f412c58da59da4622a1ee8f1c0,14,256),
   (0x1f14ab71ce7b6d3dccaa327a81ddf80121959bca305f567b16266148dfee1,16,255),
   (0xf526c4e46c313aec7b9ebce7f49c35f61de6c34cc70be0703a83d2b721d9da,17,254),
   (0x6b3aa6b970a3907beea1bff331f7a2fd67fbc7b60b132aadbb2a332bbc139f7c,18,253),
   (0x29e8aedca8e0367df52f9df176774c018a34960fbaa974335ca9733697b89a1a1c,19,252),
   (0xeba405d5e97b0947545a6948b01f8f2007e9e2cdbe4eb5d236732aaee0c353cd040,20,251),
   (0x4adf98b7217ab4de188a1ced3d05cae57a9800d9d836a9bd20f68a5550c5365d55de0,21,250),
   (0x159e72aad64ee5bc101b572ffa3091f08b76fba5c38a1e8d3cb03bbd963d38bce12c440,22,249),
   (0x5b2ba205424096cdcf9773d7310865395b196b390da8c4f259bff582c1033a6f1f3c4440,23,248),
   (0x2c0d1ba793747c76381e4e0c4e9ffe167b06d5ac66cd1639a2be3cbf5b33a9fe583f545c,25,247),
   (0x9ca7fbc19d9fb1725ade66c9f6d52953abe0b25351dd7f488a57f142c7cb6d569a9384aa8,26,246),
   (0x2024cda6c96778058e71b1d786f8026532b8c1746ec8cc3df60aab1e6b8d635852d20abce28,27,245),
   (0x61b9a850ed887d3808f88008d5ec98c418c578d868d80d3b6c61984970721c820d074579b4c8,28,244),
   (0x113f0158d0b3b0bdcbf9dd32bbe89966e5cd98bc778e6043e56f6b94893b2821e72919d86b97c0,29,243),
   (0x2d58d64a7ac30d6f232aee1448d8a57fe0f073be3513643e47edf14b37d82c63e0682fa27b9e560,30,242),
   (0xde9e7c99f68337e7e6b336c44edaacd1ff847e3552394c9008d6d5e22b8ef6e5716643c259829d,32,241),
   (0x1ff4ada6e8a2fdc5d6773741a92e9992bdc7a7d328be46921888575a1f7f33cd54b357f9ef6d6e63,33,240),
   (0x44d1a96aac1325794b818dc0b7be1c9189f6ad2988cd42b0815d20e5db245bf7966b83567dc9ab4e0,34,239),
   (0x8b3f46a2125b99c43ff5a00356bbb2adcfd2fb20adbfaf5639d5c2dcf0cbdf610d93c3e57947960894,35,238),
   (0x109368cd9d8d0eec70522ac9d1392182a5706675c9062837ee614a7c64db2b2e6339c98123134da23ab0,36,237),
   (0x1dc50c9d02d46a2f52f3cc8432a6634e8a65a46aa5a6e35883fc4ba69673b733a5c0fa4c73193b39a3570,37,236),
   (0x64ff5c966c5602ac4276d416148763a4b97eb0424bdb94f6c4aacf4f9052bc0ee4b1b2a92f0d6749de02,39,235),
   (0x51089b886c6811c6f01cdea5cbc347379947c03953443a213ef88db493331db27ede1e2ca19c0969c3d5840,39,234),
   (0xf65f74c97fbe430684d708a12cf3446dedfa8cc8256bee6057a288045019e4ffbd2fc348c3fe63a8a4cdf6,41,233),
   (0x1634e58695a0b2b8d36ca65192ef4546ccd4fea6318678c65b8ab9cc52a7fccd49f778097fab7f1c72c0a370,42,232),
   (0x1e6bbaec290c303e2c4d8edebc0c2a127359ab7fd84aaa375a7a2a280384cccd53636328228e5d267db744ff0,43,231),
   (0x27a275b17aa30f9fce9aeaa89296c9fc9e5068622758805b68fd830ce1f8c62dc6e303a475b432158a58340fd0,44,230),
   (0x312b96c9367630b5928478373197fa6a1ae4f32e3635e79aa58e59abadabab089024820723f1714d0d458693840,45,229),
   (0x3a2603cbbc510b3486f13f4027e18a21831b1a55c1ad87452a9ad08a4304969d279c48b5868b2a74738942e2caa0,46,228),
   (0x833de3b51be83630628df00e6d2e53d17964366fb46f14e283f96167dea621f23d11412fc9a9df7196c40651b53,48,227),
   (0x8d79b556f030ee7dfaa791c3a476f3caeea70f3167a1073f64aa83ed8fb56a2cd516166f78577144db3285b347c4,49,226),
   (0x91d18958345fcbac0f948410414dfba6f0b5582272495c9fddcf15bcd36d31244a40b1c724cdf235743c3c221fd18,50,225),
   (0x8fd5cca43333a05c81b13224f7202894ad9bd580d71c198b07628b1326a5fed79899cd2326a7aebcefa07308df0d50,51,224),
   (0x87e65286b92cebfe971b74c70a527e163e5f7127d2e82db790df59d0615e3111711fd033263b9e64ee6ffc0db3ad3b0,52,223),
   (0x7b1809800210ddedfa3e33aa6ce94f62995b797d5a2b0936742d07e13b77c8ea6840c9ef1eb20536afa557c80e4bae10,53,222),
   (0x6af8a2db21c28e2a3c6727a4deb2fc1baf3e59c7f10e0c2845e7e64938bcf61b4c747016039bc56376b33078252efe5c0,54,221),
   (0x5941d6b7acef92e5fb7497dfdad84bfcf64913850c4c66ff18b371e2eb5430bf91704e9c7c05e103c9fc50953c41c04a40,55,220),
   (0x8f1fe83d7367cd47ce9198bed4a574b53a641319042d8c665c9e2bfcf01ce4ebe64c42a0d18511f48320cab9153a74398,57,219),
   (0x6e56a872ef6f4c7bb2a0792a36881c04ed2f8a2080477cebb53a6239a1519c7a52490e5f8722a3c4edf776189c319d7606,58,218),
   (0x51d8f663593191d7b852c64b720ba26176efebb8911c75a29668bc90d5fd9a49f1e3c022886eca2edcd8a95ef01710af0d0,59,217),
   (0x3a74d73154234a8a8410b5e54f2f200d15fb59c017a981382747c810268dbed35c246fff38ca113fdc98b128a5a33616bf38,60,216),
   (0x2839311450ffefbb32b4c25b7655e95ad0dcf0a1b3c4df9e35aa26e1f23dcbb885815da705585cda38f5aff09f8eeed709dc0,61,215),
   (0x1aae69d53844c64806110611ea589854bd2690884a54198d47f6923b2513cdee2282939697c35cd70e3ded418f3be6320255e0,62,214),
   (0x22248abbd8849c29a38b918a671a525af3cf097d15c4f1ef4a5b6566cc12c9f719822a5d68d254117f854b3e6d025ed5a9fc4,64,213),
   (0x1515490a1aa379ec89fe7f44cc0b6c621cf759c041bd1804fe78fe8fbf2a2bfc1d70f623455e5f65d4697994cb4bc02d5f5f74,65,212),
   (0xc9243b3a5c56661a89a8ee6c7e770e4d5d97fce14c1f48cb253e686eb44ff9a2ed77004393589bb247f6d90c7543e9f3e4cd48,66,211),
   (0x73df86c63207e2b733e2f04b8fd8fc18c2ac3c93a259f7d73844356a40c2e80443f095e1145e94ca5644921df18304bf6b06758,67,210),
   (0x4085f218c6992a3f4c8170281653a62e50faf95891267010f48c58ca4ce91a627ada511e6c751b7d10f6c2b7fb295862f7a29c10,68,209),
   (0x22bf1cb37ba28cae46bc8497c09c142a0e03a14037f30e5b757e92aa1e6d5e3f3b8efaca9e834d81af52129febace7f1798e1c3f0,69,208),
   (0x2435306b0f83100c3b19c7a866021a3830f21ba2613ed633ae5ea4a3bc82006e47db6976872b10efd8f322885cb280b40f4302a1,71,207),
   (0x921664cd637cada496146a7c872189ccb92c8d249472d082aa6733046da7a3a886fbb9ea443b88042c168f0ae4e209d47d34803540,71,206),
   (0x8eb2686a2824936af713f926cdf869868052ee5a692770477f686d60fb33afd7d9714ae138bbd13acb8bbe0aea2ddb274741ee0f4,73,205),
   (0x43849d55da2fd31f16a4ff3a7ac513d9f9c7fd78f3e7d2c7b59bac26cea81002a494b45e84ee2143f502ced8b9c5e57d35615d3afa,74,204),
   (0x1ef66581758bbd6b5ca28db6cafcfbf03652e5f11006c8d38bce204a4c5c1ecdc34f0486ee4fe4cba564caf4d9e7693fb44c9e23f40,75,203),
   (0xdc4500e4e5fad491a5856141cfb37939510afaa1ea19daed30a8552e42f8eaf79e1c3765184ae436c98920cefcfdd421397a87cef20,76,202),
   (0x5efec82ff8cc38cdd97849bb1928f2d7a23b993a289bd00c00d156635622d8e2d1e87828df2536538552d36ba0eac42cc3108f104140,77,201),
   (0x27c0834216a2a7de8f58e954870f3ac886dd9b9cf7829bf32169bb41c323eeda554817697239df171a58f032366f5247ca3d269511d60,78,200),
   (0x204b136818533368272be271fb83c951938326da98d7aeb8ec6125971628f67d82333361d97a4c45a8f8415e14fa5597e763127ea22b,80,199),
   (0xcbc8ec5fac836c91de6e8ab6d8b3ffed3a74abf4ea19981e6d2e23ff0d31dbf3260e769e46da60b6912d2e6263966c949a217333877c,81,198),
   (0x4e118605d041b77cda01073ca9e7e4a8c56c3488d5fec717a2edd6b76df602a81f13787da8e5aa58dc03005ab612c74ba28deccf4e5e8,82,197),
   (0x1d0f2e525eba9cd84a176a5e4ed97bb85d9f018ca8254e5d56df93ea14eb00455d72c349f02d413c80e8f32ff70988d312cfaa79ff6188,83,196),
   (0xa8367138b320e14e0cb4033de364eab1b14996ab154d4100a4a5b9b1f7170806ded78050cc654ef55eee3bd4a3874778cfde7163ac5190,84,195),
   (0x3b2b1f3480008c60382491800bb93e506695762a44a535242ad0000d619097602b307acb40e77bbb798da0f90bde6e8eb0a38c9afba5920,85,194),
   (0x143daad96d76c6c6fdff45e1ffac40ab4aa16721547092361b1e15e8c35e79b10844218aeff115e845c93e3f6c2e9fbede0a86f3b884d840,86,193),
   (0x6bc6ba0aeb1d42148233e3e22f52513acefd0e319d003facfe1744e67ff4df1cdbac64a376b3b553cfb04de93ee87b711c3216c884921f40,87,192),
   (0x45cdf6145451519be0cca82864ea85731046496b4f0630e6a60b6c1ef364a8f9802dfc22808274e89d973a3754bd0cbe7a8710a00d0e466,89,191),
   (0x1600dfda81fc4887f4c9df111c365f75e684ddcfa109eb3a415eb4ce40e2e287b2d0f559e5b5513acebc781f9cfde389531e77c86a3682c0,90,190),
   (0x6c0bc009227fc2ef9b9d5e3b1ed356e0ebfff37eec995b10dd4cf651cc8f8a77c54d9a8b62058b2278430365d74104ae76d29d63ac69b190,91,189),
   (0x204b0d6d121b8c52ea735eab126be40aba9845d2aeeac0779b02c1247740759fd04874953078b1dacb3b5ac35442ba0c7ca694856f4b91860,92,188),
   (0x966f2b631631d38ddbc9ee2105aebec5b608e42710c43039f591b0228b1530b2dc487e438700b0e289ca9cda37b51c076f19cfa9f721aac20,93,187),
   (0x2aad07b43043003d4133410d1f05f085a328af5b5639362d16d3dbf3793869876e0706e482018ccbb3071b11aaf4cf8e426d37c52995fb7b40,94,186),
   (0x17990ab9737d4fffd71356d5e7f65b593879df16613cef67bbe30199a2f27dab58daaeed134788e588ea73d4d5a2ccf70698c406a17b7f028,96,185),
   (0x65c26d471afd0fe7269e11e97816efb9883410d7921b76e38610ce50227632b31b4af60b1871de1e18ae9f8ce0f142585cac1acbfc47e2478,97,184),
   (0x1abdb99075831227a5978fccdf9991d20acdd42662aeffd643a40b3c57a9ad519944f642cbfa0e414c1dc16ec0758290cfdc5449e6779fdccc,98,183),
   (0x6da72ed6fb563da288b5d2d04c16bd8b8d73e2af237c021c8fe2baf9641ead661aecad07d1384880444c2b6dfff618c40c9d44372ef9ae3920,99,182),
   (0x1b69a4765fb2b127710a73fa84492bcaf6c12c542210acbb2444788048138371364eb7a2aefa4ac50a27a5df4dcd0c8f8d1fb3bf4ff759756c0,100,181),
   (0x6afac81d100072573b80057d202305842e86627b7151e53c4bb79a6b3ac0d929a3c31e8ebaf594ec34c82e605aefd198ecfea6efe0268f83ac0,101,180),
   (0x32ed4cacf5f014822b53ebea2d57b90df6642708a0af976a79d1a05b2142dd9203fe978cbb475d714a36e163ff9a593ddbbd7405935e6d6ef7,103,179),
   (0xbd4d72cf6d3838712b224f082b1807d2556fe09dc9720719e048fb58e7607c6cb308822981e74eb30779b52fb186da1a10140e3e10b8ab7b4b,104,178),
   (0x55de274bc887937597aa602c65ab3235a8075eb75c92ca1605c308d3c0a84e6a53d86a1666468fee9827219c9a23ecf706522af9c9c02147d,106,177),
   (0x981ff10d48bfdd20bbdeaf32bb84831f1554af0ae094f009001dc25f627657782b009b25c1982b67a8492785055a219c9b598ba857cf43cc15e,106,176),
   (0x20e65d34c238d3782375c5a39de32aa1c07aa35c49f6444c09fcefa4e81ac79091288b50e4421df2459d6b3405e6479817914c6ea275129388b8,107,175),
   (0x6f32d2fd0ccc334a12293afff7753ad1d6f0d0f648f3e00a03c671567cc461866b532610e9e21c8d5ad5cf7049cbf90b91d12715e431e25beb28,108,174),
   (0x2de5803316cdb608834685d1bf5d0c63007d635ab1930384b649cda7e66adad762df93c59ffdf4def1ec55b60ccb8ff10fbb6559596c8af3237,110,173),
   (0x9413b7dd6eac799524de67b7abf43eb5e516fe89e91fa9bf2921581045582e7a3533e5de14b61ac5508c7d1d516df43a982d9f897ba3518efa5,111,172),
   (0x1d2e102f5ed33929cd69da2aec2882117868599711057a2cf57551443ee1c5b48b016c343ed5bb185ad12ee8f1de8d31daea8f8d24dcd88a5ab1,112,171),
   (0x59ecab4082a2425bfba9ae27ef67455758a4434c573ef202ef312e7b7852dacb0da4e43e2a82c303362b070bb47d04abf46e22500bfc43125651,113,170),
   (0x10ee77033870e689883ca06f3d5f755bf35053d3607c0def49a42166587caebc344e421feee817307296ee9bbed97aac8151382200bc297383948,114,169),
   (0x31decbdd7101c5f9e1befc761755d02c2648efd19dc5abe2127c89e61903434d5a9ca46c577d21620a2a1c4e21cc65a06e6dd24e6de5a96d9d2ec,115,168),
   (0x8fa29680593991c96a0ec0829792d0de961a6afa0fe56cb690f568b37986606ada386477dd52edda805f3962d8c23c426817bcb172c27d56868d0,116,167),
   (0x3292d141fe062eb3339ba1ef82479b40dc8795ae21cf05f76518ba52193143265284e866b54a836e32048956f93f35e2b401c51432072318053b,118,166),
   (0x45ab3fdece1e7aaa82c47c03c8de403b412bbbf4495ce944c5c3518915482ce2ef881850178d162c5096fbc24aec43b45facd093079012906eee40,118,165),
   (0xbbc65c654cadd68f5f682610921c91f21e7a40dab512f7a28eaff81c19bc0c9acb79545cf4982f30f77ce202bd58441c86dac8056ad398ffa8dcc0,119,164),
   (0x3de5139f74c262c92c7a1f67764814086d28c8bd3224e72e79f3deb505fc609edd1faffc462b38304a7bb2463d518a534e5b3d18f41d94936c71a,121,163),
   (0x9fb51d5545291573381b0490d164dbf6b6370dac8393c9c2fdc79c90e237277e7aeddae3d2d7bc0bc30254e8fcac45b8e1a20f4d67ec60040fb9c,122,162),
   (0x19349599dfce1fb737d0ba44f585a4442c9ffa713231237e6cffa8f306b8ceafed3f7c50da352d1f9f9dd949390561e9cdc46a73bda4f5dc864578,123,161),
   (0x3e4b7951b9f6734bd8fee86c12dffad49e038283737feee5bc582d95c6d4642c290404e51f4dc34e22d992d65232703c65fb1d0c16c39c4afe76b0,124,160),
   (0x96b4bdfb2a76218fc1fd59ff68420fd2bf9ea0b94f16fea216028c2ae2f377b326f43d96f2fdfd29abdfae4015dfe4c3515cccf165c4328d9c7960,125,159),
   (0x164ed3d0e2007e641fab92743e130bfbb2b4f15b8a22547cd2ab93b262fb18c0720d2e235458aee7ffe78a4dac26587c14a43bb6793350a16d88120,126,158),
   (0x6774b461da4f1984ade4ae04cb7047e82c545aac2cdbe6b528339ad81a2fe2d494c158be7e71d569a28839d06008b39e324bfc23e1dfa0ef341c5,128,157),
   (0xeae6bd2f432ea92c5e9594470db6f1d03ee3e137058508d2edbf059dbd01e823ce1ba3a561caaefd0b7f6cc0b36bc5ce706ec78b56662614b6f7b,129,156),
   (0xb76a890e05b4ab90890e9f87078b14e0ee55101c54e512dbc874ba48b6c233633a872dca2b994cdffb3b47ab7f5c39f4cee2ab8c5181901b438,130,156),
   (0x47169a8185899c5230838ffa49d5c80c5dac50e3bf2c52dc22726864b4eda15f75c3662862fb75faa99b911a8dc9faf043efb1bae838dc5745c014,131,154),
   (0x97a16f6423b4a60bad3f8fb3d7153fbf86500a63bcf05823fe996de75997f0a12d4c52cbb2d5f962755eba2a30e8d0e572a002a40d2321fcb84020,132,153),
   (0x13cd1f4fe8f00fd8090c38eaef457486b694da80007b2c5bad56fed7630cd7392ce841b1c11cc00dfeb0d1e7f4d9f366a9ebc2659d5cb2a6c27b5b0,133,152),
   (0x28882446e4bdc51d9bae880ca31de39c160cd3311442c5d363840e6116f10694f02ffb76b7af72b5ac9c86d5d636f5ef79f36cc44e90d935e82d340,134,151),
   (0xa2925e657f1647dcc375872f79d7c24e8127b56f3ceda71cfcd1b470e63332f8423206d77e3bb6aa3e93506a53736eef974cfb13bedcaef950959,136,150),
   (0x13f760784b1d82ffde77e6079c01a922466c709372d2d836488166842db1e1cf7362788df7198d1680bc10acf9af068a833065532271cec50a92e8,137,149),
   (0x2672655ccb7d76f8d8471b97df9458d9fb7f0ba02e89aa9a0a5212a63a1699741d92993bdc8ee9614b3d6a213e9ea24517644796b3cdf67e0e1ba8,138,148),
   (0x488d4d70c1f9c27c121eecddd67b718d9f65405636de485f69c763ce9677b177b366a9724ccd0969101f2dff2fc28d98f4d7b822ddd72db2bd3ca8,139,147),
   (0x862ecdf1d5c5269eaff099b2b1d816c44319117b2dfa9f98eaea4c1753f149c087d81afe5aeafc9f8cc2603b6870d5dcff552bf3d2d23ee1a3a2d8,140,146),
   (0x1e67b81e12bbabb6ab360d95dc19e49bb83576dd87ce2b633d41fb4de50f965329ef9017330496cb8b14494ef4dccd3529fc7b63931ca433faf95,142,145),
   (0x1b037858e3d6a9b497b533140bc705f8e2eceb977d16a50488a659bc0a735322d68841a8d2452784a0b501def3293ce169a269d7e91a2af80300be0,142,144),
   (0x5e1be9ef9729406d41284ecfa95a962a14bac819c79ecf869a5d462fd383398718a6fee5db7a39b6bb7054c4ab88feca117437e1e9251ef7a73f3,144,143),
   (0xa0b5126dedb464848469e3794d2835a75b289911c0d7eceebfedb51f5936450d02e3cea4a16deaeebeb8e9d07daee50a832006c089ebc4ef1efd1,145,142),
   (0x10d1001e2ef5e99188bfff9b280e410e481ccfbed1ab0d0a3853d2afecffbeef7bd9b67ac13c83758765a19cc0e38e321ca4ba4691efb06686211c,146,141),
   (0x1b9af1513ab66f8fd24376bad4393f1f5d9c53dd3836ab1a21c8e838234648ece4e50a20e075e8f082e67e462cd8ed70375b5249f4f76e700cadc8,147,140),
   (0x2c6f269b712009f0f4e18050f3677e2d04573db174475447715966d02e7d98006d8f05538fad6162d4cf01d6b345a4bdd17a384bd96fbc08ca67f0,148,139),
   (0x46229604d6063bb47c246d725df20873b4c13ca2d6091bc49de7eb59f34eda75fdb182ba96b399b58ef45d7b475c75d72f692edb2b2bafc7de3ab0,149,138),
   (0xd91ed3a735cbf1fd2ebfe3d18f0fa996a42e3464d638d6f693ef370b8af0bec8bc29238a0210f87958618283f57c1ba4fe7b613589fb6640c2fa,151,137),
   (0xa4cbbc804b2925c91d51a899dad8ff8309cac8715ad71732cae722bd7f818f0a4ec56ff9dbb551127b0427e8c098e46e6a501566c96a8499279340,151,136),
   (0x1eab2c16f676a82a6fafa08baf5afcd1c7c9906a41e03309c2c046b83d3398e90be01cd786f0ad110348171004ce902ac0ab13b34cdcc2be1f940,153,135),
   (0x2cc88b2e49882f505dcc59b2a98c87aa3d0fbe0c6ca03d1d17f4b1ba66afa6cd08fb5f238e801862e265458fde4523f9bfba6ee6a182d5c6fbd62,154,134),
   (0x8048c5ac655aacb2c83b2ef1c203abedb6af28a153b179de52b909c718ed070023ad7dc29ec46ce3532d31c2cefb7574e791b6c57188ae9a5b1,156,133),
   (0x5a1d41c6b9ed397b8af1e72fc9355883c0cb69b3e6e012943a13d53bf118e3ce4e079a15fd22b3d1647477de30f5d9dfe12ec90dc2590e1360560,156,132),
   (0xf8612b87649064c9a579e5d17078a58d23cfe3f84a618d6c7b586fc03614477524ef8be9658a0a61f15bacf839eef2904e13307ab4e80f78d43,158,131),
   (0xa7e51734ea15b28da21b6fb47cefc088396dcc4bb14414f520bedfc70dfd6762628b80d965b49b1f0994c474ab3755e353c7e3614e091c4533060,158,130),
   (0x1bd57d9d1c2c9012c3999ed2be9a9512bfe2fc9207301bfbd5f7767b7f7d13c04b378b9712668a189e384e40281de6fe321e7ee25b3f5315c73f,160,129),
   (0x24372486ec2085c3071282c5b593fc7b905c681014a2d0af866a33eb9874f37e1960d9e899badd14447627760e6d4256e2205d9b58a6ab471142,161,128),
   (0x2e3ab3f04eedfecffb60660696025920569b3868b8e33d2ffcbf6ca0ada060f297a713b9e8fbcc20e615eeaefef96b31c7f4170c59e20723e9f8,162,127),
   (0x39e5c9444f157b9b4886c3d7b017c2e2003a3c7e2c6ddabe14c5703aeed117496f0870efdb807a80e685df377c3de01055447ac3080b95d24a2c,163,126),
   (0x8e497c190088323274fc5090c604e3b5b94e5ce6dbb68e1169b74bfbf06c9b8c35f39fb25b7421364756826d97eebf9524377919ef6e5a8aa6,165,125),
   (0x55c6070c303cc0f5d7d18e55fab29b972a1d0ed16aa4f7114393fd69f993af42f501fb24c6d9901205c994a16095051e8060740aef7305afae40,165,124),
   (0x6577920d99fa648f4c1343a78e611ded07ca76aa2e5460ae4c8f1a44037e68a2f4cc3cfc867446d172ebf3ea7f2e93e48d2e3ae4410862f1b240,166,123),
   (0xeb8dcdb75a069fbef38e4b48673c17b704f0dc5b606ca9963eaf5ebe123045ae6bdb57a431ed49521313759d98bd4eb0b4a31ec160b22890d7,168,122),
   (0x10c492a1d2c3256eca54c460b869fe6f37b6eec023297a6c4ee379c81623212b7e0c72250d0201ef262251dcb6965ff37db7ef88998948a551e,169,121),
   (0x12bd63773092fa18a14178754bcf99b4b7c289d2c5cf4372d0fde296f744d9fc96e2963a2bfd96efafb2493ce6b84d96dad21426d4c9d08a65c,170,120),
   (0x148d207da7975177b062fca89f3a2217ce1088010d6a658f973d1194a7d632512c6ae2e809e630266829e4f2f1038771891d862ddbd99fe5570,171,119),
   (0x161dad8222adc5abaffa0dbfa822498314a38429e04c492db7c575ed0de906e4c642c14247dc72e9511dab6453d26106da8382441c3afc72020,172,118),
   (0x175aba9b9bdfec0cb4db4762ae4991a5dd1cc18bb745bd231cbaa11e2b09e39b27481786ed9bbbe22bef7c4951aa269267b19f6e2e4b5cccaa0,173,117),
   (0x3066ed7a40fd6057c56e99651014ed3747d4dd4e40148c57b692150ca349764ec8ad359fe29d9aa7317023ea9aa9916f08b1a2711900335b7,175,116),
   (0x313811ef69fc337ba21b033499b72ee6e34581491da56d02b92d1a4f94e42c0c144a9b6326c843512312e81f3471f034e878861ad3643e191,176,115),
   (0x311d4514805296232bd11c088d5955ebcc981ee7de3300ec40f7a34f0f7ccd380dd09b9899fa5e69d8f5455de66d0c3385c33e05bf4f73a4a,177,114),
   (0x30180eb71377e7e396a9569482b9bc4c0de709708b90c687d8d6883393236b6e7045365098474013b8bd9c9da2fc5b950cec3e745be021144,178,113),
   (0x2e36f6f281ace4e9f171b3b8bb46d8641347754cd9bc0b0851db8afe3d1b0aff653839531c7f6c16ad8d8ba3ca60045d039f37a2c643009b8,179,112),
   (0x2b9430135993b81ef01a59789a3eaeabfc80dd3b9c90a4fb3bc48a0cf8463a0a82ab1524aee25dc597a93bc2ad8e52ee18282e8a88a682960,180,111),
   (0x28533b10851b46404f6fe251477e697be3511f441a02716283a6fd566b2c07e877ebed775fd6fa1e8eda5395c5e9e02b2731bd6e408083ea0,181,110),
   (0x493ba4048a6ae46824115ac264256d3b7bd8f0ed940fdf0fb204e58654bd976762357e38081f63098f795fc40276ca2b3db6d89819c3517,183,109),
   (0x4140ef6685b56dc0f85c2429c51cb0c7193edc320118ab0aabb94e64933d50dee4d7923e3ce47dd97cc1582487c85dd7b847603d6115293,184,108),
   (0x390e210a0f498215c35a04f6fc5c423863189b465324b992500f533cdec09f0ad4525a28db06f4e3c994266070414f132337a9a72a6f6ba,185,107),
   (0x1130b916b24fd5edcfdb8d1a6318850a3701d2725b27afb07e1c7c754afbe484127ba6c88972e54abc50cb5dae2568dc45fb3586de434,186,107),
   (0x526cb610fe2409d4ca706e106f196aec7299a0cf5ada287ee70bcdb31747f5068f1d950a8ca5fea098b9f1f490f873d5347f0200d796a,188,105),
   (0x220b86227189d37cf157242155f76f2d64574b8f971fa3645149f4c3104dbef4389b3cf096464fec3acb2fdbc936ada83c2b86efc01fbc8,188,104),
   (0x1b9880bc3788b17246d39cb6cc94c5d82a4b2c455ae7a86c201cc466958b47a167f2d7bc8a0a788e1a951e61320f77b6498d0d119cf44c0,189,103),
   (0x15f28279eb88061be9600910b91663954acfce5c32b35fabd7dd1ab29d1adfbe1024d42ae8b33907a4868e9961bf75b253ebf0173f40960,190,102),
   (0x22409be978d4a93e8e583c36ed084885d50d4036d0ca140ba427846934886b85d258cb4a7ba7b28f9950c510d8f79de6728f4b4d79bea,192,101),
   (0x1a3953ee5cb78dbdf54be4d5c49d781af4e80e90a7dd8731e848e7a7a2b38cca72456ab540970ea113366e6a3995a0b5a4c5f521aaa83,193,100),
   (0x13b2a6dae72b9814a5280963e8b00928436dbcecbff76186ebbfde1b5ca4b38e147c0a72b77a9f6b888a8ce8cfa43f22fe178e60ca110,194,99),
   (0xe8407f017113d008cc59fd0069b50d032850dc0e3f06b2feb0b9d2a338e0104a7d2630609c1541a6dc7be8b820e67440ed4cc0c00708,195,98),
   (0xa7e79ec2aaa221b6bc795e8b2a3e39fed84ad410fcf03c49837d5fcfd070fbe684ff8cf426c0fd8f656d6296d848a96be9fcdea4b3d0,196,97),
   (0x7714114e62849b6e32278ae3d45fa2ec6077d1f9e7b4e3f6135fe3caab11124feb89f531682b3f7b548e45adc048e1a5717fcd18eec0,197,96),
   (0x3a2ec03d791781b0148a3814447f8b1514a4ab62fce2d7fc86dd4ff373f91305bb16d7da2cf7a3addd9a7cf344bbfd7adcd46267,199,96),
   (0x3888499b663669e488c1050948674edb07f6126f95f5d830d1c591c0b6df3a0be3c49dec7dea1408dd99fe140590cd3876c5b09dcdc0,199,94),
   (0x4bae16a5d18ab3991121da861f3d3801057604145c345ef66067a8b20eeac50d968274623f89cf56e29636dda1cdb0c42c509c44d8,201,93),
   (0x31af3cfcb7824627915bbd1ea11e587f657b60d187c08af77ba68a47b5004a1fc9a7f9119749ac45cd5d77e376bcce12c1925ad6da,202,92),
   (0x1ffd9cc3e3f0eab060c993e2cb72e3d1bc0e43e8c3dd62ca750168e9613a7a5d3d8aeb704f546bd0335d4af08e2c31441ad5970a50,203,91),
   (0x143357f2419a2b87f9757e9df1fbdb110835a588a332dfb081ba9c736411e712442a2622ccb678133c5a6156aa3e876d810435d020,204,90),
   (0xc82400da5bd1c1da7b709e845a782d94bb09d67b162787a081f27058a25a7b8f0f6ce0fd795690e9372173327d464f41803206260,205,89),
   (0x7986d48099012a783334f03d002ce3fe26324846ac1dfbea90b3664370faec8989d5dfa1b91e81c60ce5a54795c837e457c5937a0,206,88),
   (0x90b558e6115d353d3a904036065111616661d2c3eb251d6ec628adf00a114771aee54883148faf6fc5f0b36b08f34dfc1445051,208,87),
   (0x5478c229b6b132b534e87faca3a3655dabaec5d0d634a193111054a13666dcabedc84ab058426a3372b70342f163c0beaba4072,209,86),
   (0x30577f95d923281ab6d6e0d58ded9d549bd4754804d26bc3a9152584fb1132e0ecf400dc39d10db2f8d891cf1c5334123d5ee6c,210,85),
   (0x1b1ecd45e64d3c7d04f7fb63e2b06b52d094974315fdd4f663c8f61192c093bf33ea6c99e6dd934c7daa3efa7f1b111cfc1d2e0,211,84),
   (0xee9f8cfe99fc4f3f944aef9b0254f05c7760cf0b36a1a783ecd1aad2acceba8dea7d23e976fd4c6886d8e242efd273ddf462b0,212,83),
   (0x809e17ffc225a76f0735cf2ed3f1d890a132cf7e929dfc0aa31bb4f9ede6aa2bb40430b0ff7b6c64ec547dfc93e0a7f12ba170,213,82),
   (0x87e261940629a6e5ef6e9fd5586d8cadf303d7144c072c26ccd02340b71ec873e26a482e1b2af8546a5cbc4d14880ddb5c83,215,81),
   (0x4657c7998973ecebb8aeceed458048de20c94b0aee0293febac880c6983c0001652e425baea8a6e780016bbe9ce65e2751ff,216,80),
   (0x23ae6e988ef19315c808f8c70c41b904d4e234e5fd8e24e882f5111be5d2be3e75af45217e28cf4ddbdacc2601aa5f6145e4,217,79),
   (0x11bbbb54e9002cfc14642861c3c095d918e79431013e8e2e0160eaf0d765df8067df92f7718fb0d1a27e7053c0b0d303e974,218,78),
   (0x8a259a0626e1c04f650a9ec1b4488192acf118369248ea2a32db70e100de90faeab5cf19e4863875a61a5639c08238ce020,219,77),
   (0x41e35d4374760577fb7d70010983002f67589d4d480ce97c2742d1f2bba1dc48c7c4a3be5efccd1126550279d0493c6c210,220,76),
   (0x1ec78557c0d52978597aaccfb37e5e022cca01439cc5bae16e66809f09900735ae5e679b39865989f80e7d4bae4a02dc2c0,221,75),
   (0xe14db165aa66e09ab50f30cf7caa81b9ce6b78762d7f26755e279b1e464b5292bda965307a2ddd0af55e8934c209d84b20,222,74),
   (0xc9de548a38e66fc628b12cf6915fba35fcffd39b913ecccf89e8fce2dfca258aa85c6374157bb5547be71ec66b7dc35c,224,73),
   (0x588ba56e169a5488839cb5eaec1a259be67d067f19d66749b4010f63031d02aa0c1bea107d05d81aae910682a840f3d7,225,72),
   (0x26059e828d0b06ca9b81d316fecab658f68a8c9f421bc4b12a66fea3411a601dbf4f809e07f6aef1d948714f0067e774,226,71),
   (0xffb37a44401b4f509ddb1354793aa8ea170c66d04622ffa021fe659d522e61a92f84520542a644e6b0653d0ecfdc40c,227,70),
   (0x692fadd71ef446c88d6cd9b5076d521ce136223b278a243ec932362efef7588820b131b90a0f915a18b971d58ab24c0,228,69),
   (0x2a577de67a8bb0078a0348f65da77c6f018dde3a2abed417def436106870833696c2e20a38387b4185f9ffb573aa5d0,229,68),
   (0x10ad1735e2943d11be8cd4e80dd41f69892ac8a2015190fb529112aaa3887c46b170ecf135765bf7cfc537b4b4cd640,230,67),
   (0x66cc84eeff2ca71c8f4f4ccf19b6d9301ebc947d619bb9683a0a8e1fe008c20cf80af96ab859d921a8b31c12370240,231,66),
   (0x4d79c84e922387ca8f67a88a285bf6e3a3d5c2c2bb25e98434e4209f3d76be20805d98b72be9f6ba2d85d8ce5146,233,65),
   (0x1c8ce2ad7ed1c872281187da8b05ea94e1222539751f153f34b7a927ba9c9033d42d7b19bed3a10c7bcac7f5a00c,234,64),
   (0xa49664739af7cd3a10e1f3955714a0657c53e0279e500407788ece61c491171fed9e8334a2667be79b349d48858,235,63),
   (0x39f83b15fd8119e2b7279b729f4dd78c2e2051150648cf645943ae0df9f1b523d55968c702db43369d2e97eb930,236,62),
   (0x27e91b79f9f140ee06da216ff3111278a514419f3c5ed8f7ab3bdf321328c73939f9e2ee54454beee0a54bcc1,238,61),
   (0x6b66260521c841ff7f4913f8a789a13e8d28d75188e28cb8efa9219599ee3dd0cacd3366599c37782426a906a0,238,60),
   (0x46965062edd554f9698af5698f16fc3dd8e46fea2a9b29fafc96f826bfc882241e086afea8e59253b3e93eb2,240,59),
   (0x16a824228b85840deb3cae993b1638f64ff33ebe0a49dc578fcf0a51f0c02bce57c493659cc9cd2ff7e4fd76,241,58),
   (0x719fb14489d582996e653929d0ea82f0483e2aafbc556fb4edd103f34011b240bc4a074a98950069f7d7084,242,57),
   (0x22c4e7cbd2a18c2347ba83b069d2dd84a3d381061f35f622b5b1cff5adbea42d4cad579684ddbeb603794d8,243,56),
   (0x14c4dc81544a087fbc153b23cb1ae9d1639c00e494a5865caca952cc8f0c617a589bc70afdce15da7b509,245,55),
   (0x306c3f5e590381528f40475ec6f44273a198ea4f7eefae80152a611de9a170a885fe3b25820d3198e43bc0,245,54),
   (0x1b8894d566dafd30e1e4254aba353f41eac1d3edc7693d109bff64408fb303b0fb2b62b79e5c8b4db787,247,53),
   (0x3d12a0f51c342d889746537ade32e7bd3573b6cc8d60b8e1d7f52db651e0275cf8fc4be519dd4b0fc98c0,247,52),
   (0x2104cbd416dea758e19656c55ae939dac8c952c867d0aeba68fb351bea92a60d47bb417419ac81af8ec,249,51),
   (0x8b31659c329013f5853fff3a09a423abb17977bacb662b1987863bc62c2f6116528fd3004ea4d722b2,250,50),
   (0x47774a4b6ea3ccb9e5fac875c76eaf1a6bbbf926b91f9485d65f9e926187d44a69bf03bce8c34875,252,49),
   (0x8ef5857ea9279a4a13855115cb2bd942a77915663c1b91edf5b735953b1d89f856538234870d636f0,252,48),
   (0x22ce4fe0df3db9e9504334293b888151e68bc472e0d02c567135e38b308e9b9fc278a9952d99d3de0,253,47),
   (0x83f847322c760eff3dc7967290152cbaa1b313714fab522af66760bd46a168a056013800667cfea0,254,46),
   (0x3cdb0f46f3dad7f011408204f0f0310eb05241996044aa01974fa0c62a49c919d4c5443c1de2e9,256,45),
   (0xda57cf8e88883af5108203380c74b7444d71e8f703c2137f2407fd7398a7cb97e47ce3bc18c31,257,44),
   (0x2f9952cac09f3443bd3a73156b60f059283233746ef83507a39308874ef8f527f886943a1f958,258,43),
   (0xa155573e71f07c83b13f4324d9abb782d742677a86cb83be88e8342efc01d5b5e3ddcf2ed038,259,42),
   (0x21321420319a02679627c2cfd7c773220ad11060c6c4c40975448b46a2d4a56af3b4ab1d56a0,260,41),
   (0x6a187390fb2acd51f66c074404d6ff3db26ea4d9ef8e6cc8a43256c3041e502ecd50d960630,261,40),
   (0x149071477076279fb8591730464a3656db02758b225560b85ab9ccd2f03da4d8c1d6a8455c0,262,39),
   (0x7bb2daf2c34b66acedd711a174ea3826f021467ea7e788155ecff78ae8504ffbd10f8809,264,38),
   (0x1689a99ac022b017992273a9c093a22b3d7e80037f745e877f7518d2e421bc9341975bb6,265,37),
   (0x3fa50229f57c6350d337476dbc0deb043cb8c13911a0876f0c31ea048fac28cd3fe30ae,266,36),
   (0xadfd9a8d8a08bdb0d4928a721da06e272e1ccc8ca4396a32bbe1d34e9f7ad2104f89f8,267,35),
   (0x1cc2b2f2392b9420b8b7b40e1438043d687323b62dbad69fdc00628d192ed80c1af758,268,34),
   (0x4989b34ecbc78871cc4ad5686cc37753f386d792a77226de870077dc3891c00652f60,269,33),
   (0xb5a57226794b54250769a62461250097e462eda8a46e4ca4e45ff202b6a21dc5b4e0,270,32),
   (0x3623a2228427a3585434f87bc8fe0f7c834d2b12b827eff92ef9cdce35b6fcd387,272,31),
   (0x7c811b9acd05186632b3880552b95ba9bd4343cc5dadbf1914f0c3bba47e42d72,273,30),
   (0x113e92a795536ad95b592f41999331457ea5e96f4eaaba98111816746ef3a0a14,274,29),
   (0xceb646e38f0f09bea15f057cd353c7c8a0b4db8ad69bb1a5a20e7e435b554,275,29),
   (0x96f9f3ead6dd8ccf7679bbe9c7c21e767a8f7e000361f356957942ff93e70,277,27),
   (0x94cdee656c185e8353b6bc96b147f23cc1dcaaf6e38c5871a8c251f3467510,277,26),
   (0x119799799135d26dface57c6cc4d0e875fb716d590c18b0252b315c83024c0,278,25),
   (0x1fe47de13dba2db8175c5846a44cbb5ec8b836d933c013f117ab9d88b47c0,279,24),
   (0x6eacda9d793682f55b86fd4413095ef6e80414c7f74fbaeb6dc6457f2c,281,23),
   (0xb7884c793f4aabd9875d2ea57a268c27994f9239f48a7d8831b6870a6,282,22),
   (0x1226af8a7803df5dfc9dbff90eb97e59df83a00349ffe8ef7bf504a50,283,21),
   (0x1b5c3711a8b4e0c9d5f5ab8a7a0da5a7f87b717c5c65b0745a9c5460,284,20),
   (0x2736908ee94834771146d161e97ce361235aa50d95bba6fe0cec5e0,285,19),
   (0x3553e970df182897f2167a3f2ba5e1230d91fa3cba3135242383e0,286,18),
   (0x895281609cf3e5d693b6664968d7c392483e1d5c653a582d3ae,288,17),
   (0xa6fa54e42d6e02504f8cdb4535b8ba49f98ec804b9c9c9abc3,289,16),
   (0xbf3987c574d61a4dcbc535ac7d21252021875045715212ddc,290,15),
   (0xcd9ec0441caf28ec622173435af9932a3a82b4ae5e5be844,291,14),
   (0xcee2a4964f33281063ab576b0593053547133992d38d9b0,292,13),
   (0xc20546b24e745c5be90b1d47f090ca2c419713cdedaa40,293,12),
   (0x151b2612c92c1acc2c1488cfa0c57ea3cbd256ff6287,295,11),
   (0x10f544b07c941966437db5550303179d52d6b60e318,296,10),
   (0xc8167b9d30666531098323896d3625863d7c6fcc8,297,9),
   (0x867ceda02a6161ca7c9f27cf7b3edd3b9ac448aa,298,8),
   (0x51b69280c1a31902eea6a517394baa77a638bf0,299,7),
   (0x2c6e7fa539cd71535e3d5b3ccaffea3a3cd098,300,6),
   (0x2ab5c4c1a1d467f2548070c6ae01530ba7a,302,5),
   (0x8ee43409534c85412456082a2ad8c1fefc0,302,4),
   (0x65df58ed09899a0b226f4f9b84b359be,304,3),
   (0x1e1833f789315b7aeda7ae54aa6c66a,305,2),
   (0x712b7b9a35d7da4ce05aced22da8c,306,1),
   (0x13d6df89c51b768f3854aa87c724,307,0),
   (0xcf4dd65c5c1cc96eb27b8c0,308,0),
   (0x4352fc4300345555f50,309,0)]

private def den11 : ℕ := 0x37c7202e606936be34cc53de7147855e6ad45e6f8eccc4e4a11e8d6a52cbb285a893749a4dffece2b0ce9ef8d11d382d5afe61ee33d9f96d10907c43984fea64dc2458c2a1515bd7d186164d958c950752e63834ff9224f5d307c766f4e97329eafc428bc838097a4888dbdd90d727a605e79e1828349b98a1ef607a52e42e7e4c39afe8b7830043d1e8ddff295eae5572132aa76ca71e4a066fe917c15b71739baba35b89d80afb25131deffc9849ad88cce0eea3ddff61e3b81955751cbe29af802aa824aa5a41fa5c8979e5d50c9db1c61e87bbfc6f0caddee2cc0e7340905e61f2cd66d502742d18cf4927f3b95c23df86924799eddabcbab50ad751a91743b25f40000000000000000000000000000000000000000000000000000000000000000000
private def kernel11 := alternateCast digits11 (-1)
private def witness11_0 : ℚ := 0xcc4d53afc103ec859e09ebb4d67d4ea6d27fed647e389f48ef4e1fd10eb060733e4abf671b396dd44074112641f4ca2dbc780e5a805813782ef31cca7628dc8faddd10334be2ed899bff19c6b60e877d8e099dec8979fda3b13798b36a2beb5182f1be2d74c7d98515212f1cb662532701ac9742be6069eaca88614966c23f3f2e89ea8611702fbeb49b876b737a7ccae26ae21e329c11dc8b2486fc0deb3500c79d38f44c6e092a23b8f474f7471ac8b8feec6d1795ff4c612a469a4259eb9d336f3e531c768502c2117a07bdd64c87e55907a641ff347e7c06ca648d3683d0e67ea80447b5d22cb708926d8fffcc3a945707c921a729a19a1575d92ec3f4c6f2fbeda21b7f7b6615e80e0fd84ded3215f18085ebfda4826a8be8c698d402ed3ff057e3f69e948f2f83e238134cc1b3ede47f90c86eb34c1ce3ba04dd38759007e1a3eb03feadc69a7604f4862c8ad78c2c80304b47c98ac9965ecca33b17ceef0b375c86e19f6a5634c8b7cf72e889ea229112ce1e0e73b962ac4c65ea948c12ebb85c20e886a504f0901ccfe01202460319139a4ad86760dd9cb42ef7aa4eefa033d11d67896a9b115a8099bcba4c9a7d/0x1a565f1d02952b92a9a5f79c8557da4a3de441ec1b593abae095f6ee3d0d8f6c8a43468db17ab24130ecdb6e492b17faba91c0f25db5b4a1c140bca0319cede7e597512d36738237a98fff425fdbfde9449cea1e13aaae81ac31ea7ac64e21ba000000000
private def witness11_1 : ℚ := 0x6d648bea94dcb85f647a86f010c427eeb549e7fcdcb5b5ca94cbea2cd3514591da472c41b464cbca25fe46df77d6597f51e8fd21f7327d34c1844138c8fe6e7fcecc38c292fa80e1ebfcfbd2b791b303c1da8e8eca65961c6f70774fa991d784fbf0a7f5f83cf7f6a0553a5478b8c732ecf509ba4b2b9640d269f25a919c3c0e900fa8f6d9cd8abc39b04e8497996410c4e10f65f4a5ccf1380e09d6d822d8db3374cf671efcbafc9ad35a1f3d2e691bacd1e021b2dea050c56b5281fa101223dabc71500540bef05fcf93eb63f142390c4c26f1d6233fe53137a41ccac69f631cfefd1d2eb4312d8dd3ac1c16807436db79512f9a8b1886c7de066f5fb5330449d94be9daf5d9a938e6d47d1f56e59a759a0ced0303186a659016c8f95ff0add2ffd2c297fc4e54885acf3ca011e9225bb12ad6ce0047b120eb3fab3d91dd3e47777eb5ad2660fb2a2f7e91127b52d41afde8a25f01f290dc745e8a2ad42958daa7d06998edb942f6885dc917c7e8ab1ad92ec2798ccda383982054b9b742cd10adb4c63153b17d41cf6d24518f98d4c56fe4bbfc7c77e4a1a5e080d62061fc5b948d43ce4c13c9818505f71d0dab4030a29291d/0x64485ea7b5957ba8af74b08f38b8426a2f28de01c122005f0ea301f79ef761da8773a8e40385ee39b909dc822d18d58dede2796ad64f9d86e6953e36f4e846dab971e856e714501170e1092dfa7ee50bf200786e056223f43e670f8efa91feeaf780000000000
private def witness11_2 : ℚ := 0x12fd961e62a9a2048b1dfc754074f45ccc25e681be988a2667d08c2c14e7123d125c001de174a0286b48805e305fb87efe5e34c654e0ba49e76e90330e517fd8cf6fe0421a6af51d308a2cc1a3568f03b1cd3bfff54d042851846eeec639670d937f055b0e6216cb5597bced614edfffde27781b32f2d5847ecb322957ceb9247b30732620ffb1b78083f8f89a3d876f53d87ebf0ca847a8f31e9fe3cd201ba390a7501ad38f3f903b11bb6c3eecbbb6b26e120dd227c43c1d2ce2d75ded324b9f66b19e075e90a710ca2aaaaa7d9d7323257a4b56e2ba949c11c923365daf642b4a5aa8636c4c61f8a751ee3f7ad5249e46a4b66d53c326a8c2bff93643bfa2741ab7671dbcd8f8a0d62cd04d3e52fe02f7181dfb7d953083cf72428d4a384013e1f5f9d81940afd506d47a5ef6ef021488e90369fff5218956378d7582d6c97629897f9cb01fda1053808b7a88d206609a9e58e8798b78c033cf17134fb319eec8e43c8e3d3cbfd86c2fc5eddbdd592b63316639cc793f72c4625347cb6460c34139a54abd44227914bf5f3510f7bf991bc916efe9ca64a6f12f481aaea7ac53da5b9102b6cc0f58f383d8acd9e3685331361ca08d1f964efeccf9c0ef5e5787cf7e8ae2ca58cfd318698d58a953df80ea525f37d4f2368d73270e3a4e4724added398b49a0f04faa66afaa4727a01f97330eb32b3c06f0c906088029f7b492a9dff647f024e8020f86728238fa20ed22636f/0x73bc3efb253e74d08a414fd80bc63ece72ca1223c47325359de11508609d17143f591b7c3e84c6814fe8433b9e40612b6f24bc1d93e4c32646009b84c05dc95d36c4e2dbda64e8de89bbdc3625e74ebb7315699b645bcc163149840623a8e702d78ba193d23988780cc450df0ed35c2dd640349c070bedf0ef93470f3818d91c81dbe75bc5665e8e88ade664d7df607ae8d527d83b6b1aeeea9948bc30c5b570e76ecc22b76c7b632b86b3ff5c190a02725708152bb0da8f8afaa206499e3fdf73e29f528113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad11_0 : linForm (rayMoment 11 (27/8)) kernel11 0 = witness11_0 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad11_1 : linForm (rayMoment 11 (27/8)) kernel11 1 = witness11_1 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem num11 : linForm (triMom 11) kernel11 0 = witness11_2 := by
  rw [triExplicit_eq 11 272 25763 den11 kernel11 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case11 : (1/1000 : ℝ) ≤ fitProbability 15 11 := by
  rw [show (1/1000 : ℝ) = ((1/1000 : ℚ) : ℝ) by norm_num]
  apply certificate_bound 15 11 (by decide) (1/1000) (27/8) (9/4) (24056173/10000000) (11*(22/7)^5*2^6/10395) kernel11 (full_given_weight mag11 digits11 2886 9 4 24056173 10000000 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hh := area_odd_bound 11 5 (by decide) (by decide)
    refine hh.trans ?_
    norm_num [Nat.factorial,Nat.doubleFactorial]
  · rw [rad11_0]
    decide +kernel
  · rw [rad11_0, rad11_1]
    decide +kernel
  · rw [rad11_0, num11]
    decide +kernel

set_option maxRecDepth 100000 in
private def mag12 : List ℕ := expandDigits 8 49
  [(105482581887,0,240),
   (34272764808246956,0,239),
   (4407130914743468601,3,238),
   (0x18995f2c4335a5019fe2,3,237),
   (0x153c55bd1d1317fbf6233f,5,236),
   (0x5b766903e92e94b63f166185,6,235),
   (0x10d5a8f6a83369d1506ed7bdd7a,7,234),
   (0x24132ed98b7b29e074bdd3da0199c,8,233),
   (0x75aa6d7231d05aef35f1ddad2aea8a,10,232),
   (0x12e2594874f268ec8d4f5afcd55819e9,12,231),
   (0x9ccbf623b458875bb822c813eed1cdf09c,12,230),
   (0x10cbdfd37ba4602980dcbab72a9e7aabad1b,14,229),
   (0xc17e0d4e781033d63580465bb9a04c80b305a,15,228),
   (0x76bfe66758e083478af94f9be3824b510190004,16,227),
   (0x7dc5546761798be558d6e968f43d1121dcb51c57,18,226),
   (0x3a1343851c7f7b90c767d344fe1e1a6b8f79f2cb9c,19,225),
   (0x17986b23c07390ee71b90b2d97b1bd51aad9cab15474,20,224),
   (0x11010645711a6da1f2197ab380b5d43ce8174cffc9976,22,223),
   (0xaf189f7879b79ca15466000e3056c6db37d5c369d902e,24,222),
   (0x1950c1cb116ee7604447c555302a244e9dd0eab467e4e7bc,24,221),
   (0xd3a8490532256ed32319844e80b417f12e5ffd520da785fb,26,220),
   (0x646e85be5eb7ff6d7a3953a1f853b534857335d46fc936eba,28,219),
   (0x15bbcc0cb7e4438c7ac1b0fcc1433e3de4266e10ca0b2158ed3,29,218),
   (0x44eacdf3e3b597cc36d084a180d7d9a32382744e3477698e1aeb,30,217),
   (0xc8e2831ac2d4fbc959bf9ae65875c0be6f38cc97adc62f578fc2c,31,216),
   (0x21c153f75f4d3f5c9d7bc4f4c5d3a39af2f34806e7855f04bd347ac,32,215),
   (0xa7ee265336d8007e4fd30552478c5533699a429c68a411b6472d81a,34,214),
   (0x3073085db17e647e15e541d8ac8eb29651fd19c44e4a4b0cc695953a,36,213),
   (0x6808eb6aa431317541023c4976fa2578c8c8939a2b046376313a6d3ef,37,212),
   (0xd057e23ed105f7753ccbd9a68939441bf2ad7a1d2fa9e54b7dfe69388f,38,211),
   (0x186043b67d0933cba5f876765a5188b58ac78cd1493ec2af1a2b5703c4cc,39,210),
   (0x557dec03f76bc1cf98336b7b800ab3d63af80785d5cd01e912d345e3464d,41,209),
   (0x1196fa9f3920f0a78c73e2cd21d11554b27396037c94382921594e383f912,43,208),
   (0x1b39ec812332ef3309e78eb70d4dc76e30942673c98ec13db922a62b6bba3a,44,207),
   (0x4f65dddec43872b0ddc031b2287c658428b2c07682e97930d7c9ae7be8ad66,46,206),
   (0x369e955f6bb3ea728653fec840734578440bb5cff619d64e7ca92c0a9add37fe,46,205),
   (0x11c120122ddb7142cb5f2a87381190c8d4b1ae8c98202be84957f9fad3787079,49,204),
   (0xaec86fd2c57ba9c74f1ca16479cf64db3db8423d24956e43965df854783220003,49,203),
   (0xcbd6b874da40bc8723db97e3cbe6b5abfbb9d40ee797605a71cc255c5eb39f1796,50,202),
   (0xe197e893ed161320893be2fecee9d3bfecfed9c10e5b0c800d1058b1e896c94b69e,51,201),
   (0xed38ef8bdc3af7877ca9a999caffbf782faa9f121a9a6111a86210592304206f1d44,52,200),
   (0x1da96094bd551c6a1e906e8183155cf62fb5970cde1d5fb6039a90cda563ca52f2bd7,54,199),
   (0x388304897e0cdf24874da8ccbba156e2f295cd84a06c88d05d2c019b456652a30039d,56,198),
   (0x19a925698adef26997968f5a51f2940081c3f736fabbbbe8fa1d56eae4026a3c825ce54,56,197),
   (0x2c7a54b67c3851ec99e294c140a96ee361d6f0add2698efec65b79e8d53322e71196523,58,196),
   (0x24d21ac9888279c020e6ba21fb90c605a229903777f42b75f9c713dd9d6d211f3f2f83fe,59,195),
   (0x1d24c579a9f9fe778f94d6bad0126e7075dd9af2d0c41d3605503393205ca09caca3a75ec,60,194),
   (0x2c25db1b8581d473d794b41cbd01b06db9deae43d2ee10d9b532c72f2eba1d25bee23824f,62,193),
   (0x20068388e1b71b1cfa88a2a19d68c30e722cdc0b230ac2341a709f3c001bfb74f5216211ac,63,192),
   (0x2c8927c664ee81146bf2f13fd26b8ac234e32e31f2f2a30bb8b31dbae4211f46e1d7b61091,65,191),
   (0x1db467a6594f298e4370bf04e8c2c2bddee44a789a0f6611e53169938c8b79e1133015f3fba,66,190),
   (0x1304f123539dd3384397204164364af5aba37250cce57b026c998fc47a4db8f005eb03fdf744,67,189),
   (0xbb2c674fadc6e0624511022ef3e9f1f9fce4011e18da21a2773abef2276030ba8fc444c9988c,68,188),
   (0xdd56eea40be376e18f0d54e283cf7fcd2c4143f5ed6bf4874ca4dc9575241b3d57a31b89dcda,70,187),
   (0xfbc65df656d5670b583a128bf48b077a276c8787faf7b00aee7fad2cfbdc55c68ec69fe8d6fe,72,186),
   (0x44ea5918f4e6c10a3de8c705cd65f3c3292fa5acbf54f8a6c44bcb77308878b7ba54488c7398f4,72,185),
   (0x9156dacfefb10035db193847ca10bf935af6a7ba7bfa7ea3ef3379799bba8411cc9a30b469097,75,184),
   (0x24ec01cc0a1b74d446686ef0f3df2ee444eb8b3bb639d87301a20a190a8f18085fda679c83d1c24,75,183),
   (0x12167061e94f326ff3c7856b23d8f0a6770484f106be96732bf1236690e4be303d96a90c34c13ecc,76,182),
   (0x59523f7233e8aba902ee51d56abd967da9ef1e86031c362c5f0d452072cbbfdf6170f856649b5e,78,182),
   (0x7cc87a6f0c8b6ad89f2b6b24e58e5694f7c2e9ea6803514d003b90cfc8ba2476fab572491444dad6,79,180),
   (0x6df0828565d44d83bfb0df2a3ab492839d22c7ef097606e9dd60f7eae91a156a1b87c510b6015ae1,81,179),
   (0x5d95a5da5a339a8da30dd50172dc5f897543a2695971bdd64db9657c760af96a49c9e2af09d257b2,83,178),
   (0x13403682fc1aca2793c0cdae104c868779fa31489203be20d0d1acfd8da44a98657c3d0547a90cf9ec,83,177),
   (0xf516ec0d2bfef9a4e9f9c835de2a49490deecf15bb27b14768e3129219c515226561f4c5d925af6a1,85,176),
   (0x5e56a38fc95fedcf3451c3c57ce6617eb8e3305c8322c2330c497ef07b05001d4b9584e81b1bf4305a,86,175),
   (0x232552a6b2ae20e3a57472b18af2af8a49c6a58694dd8698d8ae7e8e635e672e12a1ffbd9d8f75b8bd4,87,174),
   (0xcad996ffbd4bb3cf4e677d566fd96bcf25c2ef920b707b16468e18351a3fd29132b4c69abb052134e74,88,173),
   (0x8dc29083366c786147a75beba475b500a90c7c1d2c559964f7d90c1a27412a74fbb026a3ca78ddc745a,90,172),
   (0x2fffcf957c99973afa766b126d3ec180c48adfaf51ac9c059aaa3ab19c4902d2539ad3cf5a93e7bd5f9a,91,171),
   (0x1f8257a1c4ffd53b35956d56a4184248d5d9599f54c5004189a0d54cefdb4c20788204fc253d8c240042,93,170),
   (0xa0767a9df6051fed5d1894c2954064db3ab954a21bb603a6ccc4eefe538acd94ccdc925b44c006e8fa17,94,169),
   (0x318b255dfc964a570e5e4a5c58cdf0b43a45d401837c57c3ef912a2ed6c9a586fded00fce2ea595ac31fe,95,168),
   (0x1dafebfc4fa43a4c65f237d2b735f3b668602310948a747f6bbed5116428ae927dc9fdc50a055df4ad489,97,167),
   (0x8a23f393442c59a0ff1e5a58f66aef8f69cc0803bd22c81b1e2fb290aba2f6a6ed94531a24f33dffc2835,98,166),
   (0x27025ec72a20ffa10eb3c5d232a59f01414ab9fa0faae0ac0b12e95a3f5aa35e589e93e860ea3e451553fc,99,165),
   (0xab30ec477184907bcdd8ab1b5d488619f7eec8225e99d1b885904244fb720cfcb5b56771c87363fd6acfbc,100,164),
   (0x5b3d166d483e93d6acabd70cdc4cc29a46fa565728d8dbbcfd12ac4bf455d3a28d4ca3c1e4a051ff27de44,102,163),
   (0x17a10067da1db6107a4d7370f656b2972a5606753e93058f577ba9c4bb86c1deab0616ab032dcd9e162813c,103,162),
   (0x5f2e170d84ea48ba35d31991ec4154016e1ea23c93e3a9a581b71efd3342036c7dbc7b26dead73c4805957c,104,161),
   (0x2e99beec8003117f4da3332125c93035a0c1b360c759a8c9d8fafa57f029988926e0ea1114912a2cf2f8712,106,160),
   (0xb187bb4427154db01922c5a2ad267293ae2e200932158807f8d2ad010a0190b1c159b4a53ccbdd08760855a,107,159),
   (0x291f9146988a37862c0270777062d4377d57a20b69b90ad171a9cebf127f1f650b16e8f68775eca3e4ccb9c4,108,158),
   (0x60dbcfb164fc71f408387875c716bbaf9c3aa5cd5d67f0582513dcbead8384b509beadae5263fc442bab7c,110,158),
   (0x4114bad23e71af2702062599f911d6c155bb66e7d046653fa186f6bb1c392b091512bc81b34f167750ed4334,111,156),
   (0xde6bd972107e4c32c88b45b21805b33f9d6b9c47afea3820f602dd5eaebeb7014df7cb3c54b789b273a91da4,112,155),
   (0x5c86e136187b228868fe8527b307e309fd6e3a1a453cc8305cc10f46da9b9e16d20790b8ab450019db57ebe5,114,154),
   (0x12beaf644921c0cb8b932a979afc462f3dbd1df14c85fac97c4b9e01c4d1924a8305189bb3000c21eae8dcda6,115,153),
   (0x3b310ee4d71bc1ef76561a66145d74bb7cc13cfbf1a42cecbdeb996900a5d8d96c928c528c6d9155996b5f5d4,116,152),
   (0x16c401c92f1756b80ba572966f994fd5280514b6abb5d908a2a61501ccaefed7dd0cd5d4419973f8476826e8c,118,151),
   (0x444432a9a58a361b76c05aef69e5f9484919d7b7efd19685fe2a3c4eb2cb1517aeb4734609d50258f2e2ae5ee,119,150),
   (0x18f1563fa04f71b6bb97fa1c616968791873504e721a339635e8e4f3bd0e39479a1c711d0893d20e1e1a634a3,121,149),
   (0x4714a10501bdcc0433c2e0e5b93edbe466d171b33407ecc6de6ccc75225c97bd54455c087aa9b0227a90cdf47,122,148),
   (0x18b0b715ddce50f02e619b4035c449fbef10a1bfd49475331f4afc7e9d089559a58dcc66cd10b0cd463c89f21,124,147),
   (0x2175272d1d741ef0e9a04fc84dc6797a05048846a7855d11ffa8c5ac3dd6d276f04cac8ef2f751b10867c0826c,124,146),
   (0xb0e6b7531b9c9ce1b6f486bd5370bce9e74e026894bab34efb0ae37d4d8f71011cfd176086b03defb9de01cbc,126,145),
   (0x39086231ddec0e32e666cca30f317d2ebf973ccb6ab606edfc08d055acdd846620d1b10536ff4a7b6b86447b6,128,144),
   (0x8f88a64250ab6770fa0d521c296f7a038cb2abff65dbb574987f3112e3536af922ae7acd74e78b6c36976a025,129,143),
   (0x16087dcc164a3dcafe6d88f6cdc4cd5cd32d8f4069199ef53ff1e266f012f54aac7f1471c7e3d68fa4cfd425b1,130,142),
   (0x34d1e214c38eed971b3733fcb5739ca3821166ce5bb7fda55423080af5a9cfcacaf554f53efad461d29337aa3c,131,141),
   (0xf738da741545307c078294314404203a0e3672c6860b586d10a40d0f9dacb841c8d992dd9b6ae3ab5fc8a6414,133,140),
   (0x234de63bd95c878e99d6de17cfcff84564c5e2bbd1c5ea0d6cb7eb17be3b479d7ed43bc09025916d0812084b95,134,139),
   (0x4ec4732de0a249658776f4a012cc1f4a5058ce44d25bba03ec797769e97274364393f8be0080f339dbc6208a54,135,138),
   (0x2ae7ff17d6608a282bf1c73ae8af0bd4dd67800dd8ba80b1f6b85a5094e967f5781b660d8c11193388d397162,138,137),
   (0x2da7d60ace39dbb93ec001ff801c9102a52c42cf7c3c2e773ff92b3b91c1e6f7137e5f523f71d42f8baf5f5e7d,138,136),
   (0xbdd2dbcce2cb10ae01d4ba2665c67e3387e9b7aba9d31d57427681cd5c98f33daf55b77cd2ff661351ad1955b,140,135),
   (0xc0c2e971e09c3d78a418e8e48ac945dc7fa2e395718df25f1baab55e150c55be72622bebf51e55be814aea0c44,140,134),
   (0x2fd04e2f357e152f9358f9b8392f37b39795d68611935c97cf2b51f2ae4e50be078457c011d16772428c568494,142,133),
   (0xb96d7cbf063dedd47856bab8c9a6ec6bc8dc6a269c1a61fd4b8c6e7d2b56744dd32447690daaf02f67398581b,144,132),
   (0xafb13754f87c4c440cd5690fc153bc9c6e8827afe55df2d81c145b41afc0fcb6b6ea9e2fe2c61dc56477a29d54,144,131),
   (0x28acde312e80408a1783327cefdace56cc5d65da7e2de951d625680a39dc4f0ceb4699243d75a236a4cbf07a1b,146,130),
   (0x49a340f7b841716d3fa23a93889a91322a5670e70fa8118ebc9f9271af9ab8642c848c24d98552e275a616772c,147,129),
   (0x825210f1f6cda321126f213acde829af24ff185fbf460cfd208fbf8e263bccc5b49a6cc9b9d046cea1954a7404,148,128),
   (0x385eb4ad4118246227283a7e9e630573d6ff3fd017fe85572cd9ae25221f4705bd3abb0107f723a6aa56d167a,151,127),
   (0x2fadf38fc9ec41a6c1c1a437e6db756b6b149aa209df79ed780794caccad4bce1c17887fe330be28ff9431b434,151,126),
   (0x9dbc714c585bd99598ab7b2eb73dcaf1fe5b42edcd9cc9d87894fb3bb70fa554d1efd4614cb408a74ce135a4f,153,125),
   (0xff259c6d968550e39d59caeee86d9503cdaf218688e34288b7bf1356e36285d36044951920cd054cfa9481b8e,154,124),
   (0x64e7a68dd46876723308032dd5ddba4c73b3dfe26fc514da4cee6ed811b9e5b52df5b289e2891e0755c2c546,157,123),
   (0x4e0ee06ac77d007a5c6033f83dc6a50c7e09a0310e059a1015d1fa47ec9983e7d0e9544451af809eb11207125,157,122),
   (0x761fb6fe1398bce44f04eb48a60a77c7a5735bbe373a022964018d88cfbac323d3e08480b49fc7df966ba6289,158,121),
   (0xaeda0296c4d778f8f3854aeff59e538952e9a48e03fa1fdf73fd7b67f667c771f2fa274f7bcdaa7d8f676706e,159,120),
   (0x1fa5f81bc62258c12ea2d5eedb58e5118ec271e7f8888680a5865fe8d4de991ac96bd7dc2ca91d1daa6177f9c,161,119),
   (0x2cd4f0b261f31aaa0bd49d108fb8098e902022728b16ba77f004a422a10f8fa4f20ed2775e679fb38c4dd834e,162,118),
   (0x3e219acc65caca2e845c713575d96ad65ac888a9e2932069188051b734d19a2728c631736554d3db73d9e089a,163,117),
   (0xa87d9001adddf1e419a45b7ef9811266a1a1f0d7babe3ddf0f6baf60b7954f1733cc55f438ecc43e51dffa8a,165,116),
   (0xdf8896f521a2999dcad865e8e1104112579df18ea508078bf92f0ea6ee99a8ef133a018919d15d61cd424121,166,115),
   (0x1222d244a2e37f6f60ba53a36cdb2016b28bed40d2193f7b73704de9300be00267cf412636ef6b9c8b3ad8c7a,167,114),
   (0x17098c23433244815ed0f0c6700feb112deb9e3afb2230bfdac40452ac15b123d4af1d506bde1cd2c69581cd4,168,113),
   (0x728af8a3ae199c3c5c8501e7c0a832077e8c1dfd1e5100b4b1aae2fd56e911763281624bd9d15fde8f69c14,171,112),
   (0x45aa574bf7087f5b71ef673e6ab13ae130edbdf54cd8dd691fd8a9c153ed84c437195a85f91618deae10acd4,171,111),
   (0xa5dc456137cad20868e1fe213642ebe2c0096c831d8511ed8d66e80cb5df4013de5f5cb829c3c6c67768562,173,110),
   (0xc13a1b967c572444d7050f0597675aa296f1177ffc81442ba8a92dc92442c79611b5f13dd7009936f69704a,174,109),
   (0xdc4f3da931b1cebe9cf5acbed5b398caaa32a237c113990eda8a2b669b1fd40d695865d36e153504e0144a6,175,108),
   (0x1ebad1d512e2c551c10742399949aff953f03906b3142d9275ce8bc0658dc492b30374628ba43bd0b28da45,177,107),
   (0x218f993f2e2eda8f798a9823b0d022fcda4c85d8b14879247dedf98cd351e8d821ee690dd996da307f20295,178,106),
   (0x23dfa2e8da5ae54360c460b9f06e6c0da3b05e968d7d9d56e46ad04287b6567672cd2dd289d45f597747e2a,179,105),
   (0x4b0fbb5a76499de68f9311e0e30ba12df40b2781c31642db037035bfea7a49abb6929da60bb08bf4644049,181,104),
   (0x99b8bd127ce228c5eeb5051531646755bfbbb06b50f927deb5eb1727c2aa5597fab704bea50756da48f4e,183,103),
   (0x4d08364d6003fa2a7655403719d4010b0c6fdf708a29a18848f863c45738b6fbfaae1036a10c290bea9744,183,102),
   (0x97210eb08fcb068489ebd0599b69660969c9da0ec6461518db3058dd504f79c969947704908cf9d31c122,185,101),
   (0x911a37d7fecf53e9b69807cb67a3616cf0a53ee7b2b8b5a843450ae24d0ad6372661d337d15af84d99704,186,100),
   (0x110b71bfef940ce24801344bdcf55827da75775381d6274760c188bc9aa40d5bf8f406148f771a6fd946f,188,99),
   (0xfad5fc724289c281fc5b4c81f8b4532edb37183a90bbaad4b4041972de985f1c488abada8835710af654,189,98),
   (0xe1cf0b60fec3228f433a3d59b730fec183338a7393c07d96ddfc4d1be99cad571441aa3cdb80238c3a41,190,97),
   (0xc6f4b8b510302d2882f8ed2e9f2433453a73b1529a0a82a2bf910bc80dfdc61bcc7dd5e493d08512c004,191,96),
   (0x15721a8729e14bf79f24c47c94fe8a800c31d868588cf90bb1532a403742185c7bad32abe63f96912f04,193,95),
   (0x12196e71fe9ae250dd34cbdc819abe2ecbaf568163b756f7cd769309039b87867065bd6d4439dbe33321,194,94),
   (0xef30a2ba4c01f25573535c1bbeaec91c7886e03b5d37d3b28ca62e9248d27928035c4f79b500ae1fbf4,195,93),
   (0xc157e3b1af12f59117f7598f805a6f5e5ac5cd22b29a25b8a0748cd629de39b69529858e1bf9102d08c,196,92),
   (0x131e27590a3fdf2644d25b87528e49645862f4bc4b7a98f0073cc66a3602dd61187f3a8e1a9a44d5bfe,198,91),
   (0xecc8ce2a65dbf31aa811e934487211bd7e3a6bdce6a8e3e3bb9b9ccf1a2a891595ea8a3bab66decf4a,199,90),
   (0xb35c7ac2c5406e5d3c90e0c9e4a037eaf85024f8ee6573d17116f70ee2d75fbdb0dfbb4559eb964e6c,200,89),
   (0x109e2d82b0b9291e513c3c1caed7e5979cf901fdbc4dc3a348bf161d392fce298688fdd2a4b035afe2,202,88),
   (0xc0d466e289e1ec80043ad7a9fd0c5444e422c66fdcfb579a2043f3aca1bd6f51aa77841c39ce7a48e,203,87),
   (0x2234eb76f5ab2224ec9a0abd43ff37294d4525d5c6b7a143c094b8d44cd257999f6042943cf5c823,206,86),
   (0xbdf95cda463f8a34eeb76c9e6a5083eb428fda13e09f78d3bf3d090981228e2e210c0c029f2a03e5,206,85),
   (0x1020a42af7d8806b6b54d499f446d9aec94b3560868b77375d7598f070ddb4f24baa72dde327a281,208,84),
   (0xab6ea774addbbe34561a999f39f98046a54d9e7afe4cd3bf24b398ccfc231b0b63b70805de9bedf,209,83),
   (0x6f68197cf7557e193abf5bf49d976fb204643e400d780ff450f3dff4f52e6933381e344dab189e4,210,82),
   (0x46d0129c936149bb8a9618392b354ad6374b13a679e17fbbe8548ead841d4a2ee29e9950a1ab0b4,211,81),
   (0x580ad0db81ec4f23f347fa7d10b749bb0decbcdc82abc26e43dc7ea6b5ab0be332df6e2c92a131,213,80),
   (0x35865311d4675c2b037860b15033d4e83064d2797df4392b52cbc49a1be08d74f11371e9f20ef9,214,79),
   (0x3fa39a80c8f6085bd4a6d4d5d0f7cd635f31cbd60f61f14bde87bc4079c08510a4addcb5b7a2f,216,78),
   (0x24fdcaf8f410e57e7ca69e7e751aea8337e59d1d16933fc1b2571285ebd71a08a0d5ba673493c,217,77),
   (0x15059d6cd641bbd76b8a4c4ec718a27685b8034bd4d14167e78a3f4fc415bb9d9f45a8ae22d35,218,76),
   (0xbadc2c3397d73656d9349a913cf1159b9dcc1c2034f986552b9497d6023514c6c594e512a83c,219,75),
   (0xcaf19e172efb1ad55306bcd3d7627404e58bc06c17ed99f4a70bfb9180c52c38a1a90cb509c,221,74),
   (0x6bb6277569eb1fb11ab87600de260c924e57f3bdcd88ca37d68dbbdf891a0cc3baed770f0b6,222,73),
   (0x37ddee28b19ebec28b5b5190149e5c319150a91b95f86e686b7afcc0bea4c7962f5d8e2560c,223,72),
   (0x38a0b75f100cc390e80a79929109324b53372585130d06241f5c7b4a4faf53374ce086cb6f,225,71),
   (0x38143fdcc600c0505a564bb6c3c328011fd2ce08442e6b2883b5f14405d238c4b7c1a7477,227,70),
   (0xd9014c3bb6eca894ae9940489959e7d5341773abfe78d9131d53d87a2e7be342ca3df8d4c,227,69),
   (0x6686158b9c0059fa1b0c97449a9d57665a78b0656a207da0ff9d5fade795b13ff3c3194ac,228,68),
   (0x5e9b3baa5cbf7449ed923d73368643877ab0778c0fdb594b5653028132c1dee7dea9f9f6,230,67),
   (0x2a9f21e301196ff694abe20e0928501ae1584544b50f4d28486f260e6d684317108f86be,231,66),
   (0x257e07536e241a0e03590eddaa9738a24723c42342273a1adb79221a87ba5ede8dcc1c1,233,65),
   (0x10189fc1ac6936f09d2ac45d5cfe77f3b3e7d56b12f6eb73b57f59665db2d4f1d37347d,234,64),
   (0x6be7e9ec1031c757b8d0ae5ab3911290cc31d697804b02f21d13b6cf65df4de7f23d42,235,63),
   (0x2c1d7a85be41488d44048360c6e2ffc29121df9828462b91cfd6484c2e681895b5d63c,236,62),
   (0x233091eebaca23d5e204a2111c58d6eb455e7819e6e139f1a30dcfb38d2d250053f16,238,61),
   (0xdb075ab130a21ba715824178619ace8987c74cede4d06f59419c9544c025ca3ecd56,239,60),
   (0xa62d4cd39b9c7d4ea58ec92a9d5fa7e11b73fa29adee8438590e0e7b41f5eac56b9,241,59),
   (0x3d759ab5704173fe954d14953fffbbae288e6c15272c44a84d013393348620bb81b,242,58),
   (0x2c4fa2b69907078ecedfbee9e58d239b573a94ae3a82a1dfd4583aa788267e46cb,244,57),
   (0xf90e5a8ecc2c4404d80e6d72354e7fe8fc0d8abe3d6b103532ce6686404efceca,245,56),
   (0x553c5ecd352c241fad322cd28a06fc1e593fc598b64e463f631ee705891c66885,246,55),
   (0x1c694d44ed84e33eb43899fee8fb99c579b4073275ec3c9636e891a8b61edd8e6,247,54),
   (0x1271391d86e31afa35c181763ab7bd94983f15f577f982dfe10ac7051c107c23,249,53),
   (0x5d39268214d8331d93a005e9229c5a1f8b3d8169a7d879653a2b5dd21e43319,250,52),
   (0x3951fb7e8f9896f956ec09741b226c8106ab5755bf148cc0481b6f3c3a1b1c,252,51),
   (0x8924e3ed000601402e1ec19512a7fa6e33d4734ef460d47d001b93ce4f8d2c,252,50),
   (0x4fc65dca032812d0f2957b4c14044f9dd640726b8cab8787bda02af839322,254,49),
   (0x168e353d9d68fba36f5e2948bc426054c4b7f4d275e8ad0f04c74b8bef21a,255,48),
   (0xc650bb148c1b8574453fc712a232701af7332386600f0be14311e3a6f12,257,47),
   (0x34ee55fbdc153f3b922f6e691ed85dea8fd4b6007642c20fc7eaac96d3d,258,46),
   (0xdb7c859ee7b150bbada64479d4b3e4aa9460dc16f4a61ad14d2705c3bc,259,45),
   (0x3735f7973613b8334aad8438a5f3b19575ef92ad47e05cd6c61a5b7f7c,260,44),
   (0x1af281b83d58e15b932fc0d9b4522edcdc4b57cd68d3810a985640ce1,262,43),
   (0x66082eaa31fb978f85134dc114f18297237ca276a61e384180a3b77a,263,42),
   (0x17670a47f8e9603d8bfead7bf39671c7028bcfa010a6ce624650352c,264,41),
   (0xa664be0920deaed8c567741575c499eb35c323122c194f7914d6a7,266,40),
   (0x23cb76568f360417abad7dd7d8aca6bd1717eb9600c19d8bfea2f6,267,39),
   (0xee6ddfe43e4be93c73c191645a5edae52e1951ec5a4f69ec47fa,269,38),
   (0x2ffe86daefeaf0e69497e217bbfbfe0a6f850f2172e4e6f157b9,270,37),
   (0x12ac34b5013f2289c82a48fad5870a528b81beed0dc2794535a,272,36),
   (0x70411a0400e41e47beb43cfdbbc7e71916e201393ce27c943,274,35),
   (0xa2cf6335a7cb53eac40c29d624cdb19761af5565e2f73e6ad,274,34),
   (0x1c766fa409fbf6e32823845b395f5d02d233e0e649f2d003c,275,33),
   (0x996a2001c8d57fdafd89a71a13c7481af1c0b37187e5f49,277,32),
   (0x18e029ea0a8476f431978b5aeb859a1721a68fb4bdb8d0c,278,31),
   (0x3e112e1177d79448cd25c4e4aef5422ea385da427e5a8a,279,30),
   (0x12994749c3a11e4588e3e8138b7b3bb6fb7d52b1c3715,281,29),
   (0x55951e2e7b032d1a59bfed4df2b48bb282bb492324e,283,28),
   (0x5e619adfa3ce1bf14c4b49715ecd2f9243b21ce6732,283,27),
   (0xc750818fe46c742e2b0b5bc7649c593f7c5ce8bc8c,284,26),
   (0x324f125b15250e47082353798c02681334f96d47f,286,25),
   (0x60ff2369cfc7877cc63aa7c3370431070c52c69a,287,24),
   (0x16490128d570e86498a9726c7fc10a234b02519,289,23),
   (0x4df6ca2f20d7b98836f77f83a5d38a4220064,291,22),
   (0x40c654e82bc11bb308bdb3950c6a99e994454,291,21),
   (0xcc12f76993e196492f279cadca6af9222f7,293,20),
   (0x130133648bc2fff9a8b6ba23bd53d535d4a,294,19),
   (0x1ab81b47e3b37a94d1d7227fd1deb1c27e,295,18),
   (0x235916feb2c73b01c31db105500a5d0ac,296,17),
   (0x57bd07a3b37b3274be33c1a07dd721e,298,16),
   (0x65ccc0ecff55e04faa6eaf7f36c754,299,15),
   (0x6dff4fc6e95f957411a19c38ef33c,300,14),
   (0xdc6593986e1d6a2381f0c2828a4,302,13),
   (0xcbae40ccb0ffd4e282cb8678ba,303,12),
   (0x1593bc7ce2e1da2f02946f86c,305,11),
   (0x10a7448e749d145724093852,306,10),
   (0xb9beee0f9912012244dc42,307,9),
   (0x73c8e9449037bc17288ac,308,8),
   (0x7f7cec877959be29abf,310,7),
   (0x3d05a2f300ade1b0ec,311,6),
   (3585107754556060252,313,5),
   (75640767882413639,314,4),
   (1268709592566306,315,3),
   (15860095413740,316,2),
   (16419405837,318,1),
   (67572746,319,0)]

set_option maxRecDepth 100000 in
private def digits12 : List ℕ := expandDigits 8 49
  [(0x3bb6b8df6830f28d2ed55b969,2,480),
   (0x94086641bfbfe6e1f3fdcd676be9171,0,479),
   (0x40774d038e5d10c8f2c66ba2ea0503634d5,1,478),
   (0x63ab8fe0c27503acaa085daf13699212e373e52,1,477),
   (0x2a83781b864931e0958035ca3b72ec9c2f77d5101,4,476),
   (0x16c0399d51b52e89c7c323178ab0175b2eb20ce5c2b26,4,475),
   (0x214b686e2598fc44b42db12d145f367b9bf42cc33a817fb,6,474),
   (0x8d8fc128a92b38859fc7fad7d2b3529171f3ab5f7363084fdc,6,473),
   (0x7240aa06e79d45997325d419a13f3ff15f5770bf5f9ea1b5d54a,8,472),
   (0x486b262cd29129bc5d8207c99b01452af68900e427e322ac57cb56,10,471),
   (0x1282138428a26246aaa16bcd85f1db697e66ec3ad06a9dda7202ecb09,11,470),
   (0x3e5871b0c03eb41eb6e14376d12fe302db9bbe0ef1ed49fa16133ce24b3,12,469),
   (0x1601f5662eb4aa4de82064e87e58fda85f0654b2ca208e9f59c00770f9295,14,468),
   (0x1a6f59a1215ea8b674db8d8f69226a5ed83797960e1b72a9c1b0638728b2bc64,14,467),
   (0x6d666820e60ef653af41ca8d7f29b10d2fb140a028ab6e0cbdb9e88a4370df126,16,466),
   (0xc513c854750a44fce481fcd36514a5e60c443295825caef4b263526a72814f2394a,17,465),
   (0x26fe8a543adf716096aca38f8188d8694300bb6715c14378309a20e802e156c536f05,19,464),
   (0x36adb6893f9dfa9fe09dc4d797d4549d833e7820ffd8c7277e83a902334ea3821b4761a,20,463),
   (0x44687f8d6ec69246a6ee0ad2819c2ee6143ca899be0aa0eb145fd43bc9047db96b0b39ef4,21,462),
   (0x99b31aaba5b59fa71f6bfbdf32e3a844e26294dff351608ec5189aa2fccf04af6dc09d7a9b,23,461),
   (0x9bedf8efc17041dc9b512536b41d75d0c2037ec6816b0b0224645723bc3b0097462fe2ac29f4,24,460),
   (0x8f97e73dd4fec70ea0a66e10c76fcbc43da62a874f6308945c50d7ccc461206b43aee5aa6d476e,25,459),
   (0xf12d63c50b2c71d1336c6b7e320e8dd9e729147988f052dc5b9fedefdc3fa3adc7231999426983c,27,458),
   (0xb97bdf6d5f2cd1e13194bef4cedcc0405a0c17bb727f9548562e3ae4d17afb75f6cf18f30f56f9f33,28,457),
   (0x106491f3c37284e9012ae2ee585e28fa6bcf7e797a428cbfa864e6e08693ece866c85d4d79bdacaf607,30,456),
   (0x558ade0f830d721b76fd80a3e81acdb0506fbc64ab7ae28c2df88fad5173ddda99c8f013c43ba82415894,30,455),
   (0x6749fb84e5404c2b6bf9133415194e6851113865befe30806da0d096a5156719c67a704d4f0ba3c00b9ecc,32,454),
   (0x39e3a8e8c0b7006c402c19e721b6bb08f557503a191553e06cf282fb766157e5dd62f18fbad1f6139e268fc2,33,453),
   (0x3c67b3ccc68b4ded68bb20b3250ada783df07b304e5a9aea259eac4e7a57b8be4598a9e5a51894916d3f79509,35,452),
   (0x1d6999780bcea761411cbc9925c633de483009fb39347baeeb6360f22395d60e3e7d2eae885c286a09dad8c9fff,36,451),
   (0xd65de5b6d3111f6e986cd5961f6a4b5a0e4b57dc8b76baf8bc23e9f0085757375b18f78a4e0aa7fff270e018fdbc,37,450),
   (0xb71b4e73f0b4e58741e74d9b7fa9b668811693f3108f438618f780be52f1101718f5534515c96cce5d79898e0b1c4,39,449),
   (0x497949047624a4d39f273457656505cb5d52631837e37a9af6f5e0c2bf27ff63301b3dc89402fd605235198ba7c081a,40,448),
   (0x1bc0da0164f9e6b2f6eddfeca67136a771bc17019392c6cfa8e288478f673d746d7eab44b5b380c181d408df79368ce42,41,447),
   (0x13c5e527ca1bf7114b6238d59d3de8c59a82aecf280d9daa5dab13011a132ce2eb7661cd50fa1dc38025eceaa72babb93f,43,446),
   (0x6a773de501bd63823fc1d219d772883400dcb3449c21607dabcf615ea801a08e658f88ca803576efa54c360b01ac97bb592,44,445),
   (0x879ae120bccb25bc41139eaaca27e70378965df2f4a984e5a4013a832c50606a92ee8287933e01e215439df0815c0687b3d,47,444),
   (0x1475b1ebcad75970c09ac0d9663b8a14ad5fc6a71471e1ee432d61885c03dded1a2212b249c734d6dff1ebb8cf3f73b4718912,47,443),
   (0x176fab73625f8406ddafdf6db1b6b33dfbaf100ff985ae96b5e844670d37341d50acc5bbd41fd20bc45ddae29110f0f5d3b27d,50,442),
   (0x1982f679d251919e8c7ea733e2d8d91660348d3537cef1a7b5b723300fbb0490aad76b4559db6cbecc8bf5509c251f73c2d36a31e,49,441),
   (0x1a6cb4e1b97125e2a3c0548f37e2e652d65126b388dc188e851c06e15fbca0533b58234f29f944295dc5bcfab718d622ce2e16c49,52,440),
   (0x3426ac3e15afe914046adf1f6c986acf21307b9bb3a7dde53baff0dc6dd7b7fbf760ebaa5e56ce86aff93bcbd1d377135828e71310d,52,439),
   (0xc456790175ee6d8ad55f95627d24eb4619a3818cb3305f0486cb7aac1a2ab9e5932ced6734c345dea3a79d37e3ddfd84cfa3811d2614,53,438),
   (0xb0731723d5e23c59f891327089b291cf01d2890d0ed653d5bcdb9956c2313986f4b7571cf39b21d2bf14838a18bb1a51499e1acf2ead,56,437),
   (0x12f26d6d9f712736cb7395e62635b6298604c17a2d3559b2ab43ae4e638ea6db3829c79c859b06bf717c874b48e053bf693ba45f7884f8e,56,436),
   (0x7c95e54b91774b485ff25687d03642e0b029bd42a396be5a8ac9ae528ba490e806801c43e8325280c8ed52b79e6cd4ef094ec69fdc5b5f4,58,435),
   (0x1884aa27835946981e2b46d7be0f80b1926ca09914104ef00075de6072f6891e779335af3cdaa849bbfe04316f8a0d6d782600df156ae1c5d,59,434),
   (0x4a01b92ee28fb3a34d6028bc288dac17526a37322eb7380a7deeb6dc0f4a230a5b69e2fe7f82c06e8d686054440dd23754df09ee33deca56df,60,433),
   (0x1aca6c3646781cae6101dcc173dbe414f0f5342fb950d5413a02f52a9247011eb540339f35a6d3155307c79d4ae0fc258e80eb9fe3cab3de4b1,62,432),
   (0x4a80ae2c8c68d2e97994d83a6cac9947ca02f02ce07b460f87d82a014243c6e0d077a3d9fdd1a3c2d70eafffc3e2cde57e3843adb81554ec666a,63,431),
   (0xc71c0d9666b8f5661f7d6591d502d2deb13929f373a3eec591d8dab91b3b38f69043ff2626e6f8ee074a308cf5930af84e9c6ec8cb2fb9709f08e,64,430),
   (0x1ffc69646f77894524365d1143573edbe15477f81c476f6a63797abde64972926fd0619a8e7a8d9fa8e7e5f051b4b3b2a992ea0cccf540c82a2ed22,65,429),
   (0x13c84004869c2cce021a543b7a2a29d4f6fdf2ab7da91806f09a202b675c7314858e2d4f3a612472e7cfe1923958b11dec6d84bf6efac3c35d12433,68,428),
   (0x17915344a4655b683748a8ba3ec1b1356ba605453341c5c04139304bc14c889635051d074bb2be62d9b67c05d450a967ba0cd7bf844a32446f433f816,68,427),
   (0x361f742c8329bcaad9807b12e5e0892e799d97104e6472efd9a7b06571a3f8cc807eab6ca25227468066cc500f3a2946f6fca893960d1df005225c795c,69,426),
   (0xefbf1b53f16e7a13f752a98664ebd629a4d1e791ec31d3e9c4b0690b7550a18e4815cd61572a3a8eb9f003b097adcb1623e65b8d4aa6f82877e161b14e,71,425),
   (0x20071786b16e0f7a8e47f4f701ecc1a71215cdbcab16c989d6ffebdd568423c6821bdd28e3edd69e1ad612bd9828960cfeda35f804b1cd6dd649f403fedc,72,424),
   (0x8435dde0c154d632a410a4776a5e84c9637a6fe3004ebdc50e82af12b3f72441969d2cd0a3a2b957a7b9df7801f94d5c1d588c9a7bfee500102a6e50bb47,74,423),
   (0x107a960c4282ab60e315f97606852df8162f21f922e84a0890bdebbf0a40ddcd18ecbafb94baae8f698018a2eeb13ed780a06b8238554af77f4ec0d8045f19,75,422),
   (0x1fc546b9b4e657b8f24e5204bc57eef596764c0129f29f47b29926f1fcce39d01a8524969a860468c118ba2febb53638e1a9c637bcddbe2d29311fbd8dd1c43,76,421),
   (0x767f57d1cd3b1d3d58105a51f36d628841d187beae3ae2222807696481eebe3005fa53f6b14711b06f3440c58124e44adddb91331794e8b47bd18dc7547a021,78,420),
   (0xd5de4aa0a6ecfd88cb450c5216e1ed5d3f8d3eccd477081f8853c0e60ca13855b9735ad07cbb52fa2084ef5fb1f58519c6a2f591696f9fe61121d020f1f6a70e,79,419),
   (0x175c1e47a0544e5e9f0d87cb33fec124dee3dd0a21d1009ece7fd6bf97c47eb013ae7ef09ad1192e1f6d0dd566d035428948a70b3a94a5b283dc989a1f874a3f1c,80,418),
   (0x278c7dedbe5dd76a241014e21ce922e7f29ba945ebd3a9f265106d5950fda9b78accb4a3163ee75a5b5122bb8c3dd3143f8498d4a7895d5e51228beaa862cc51e84,81,417),
   (0x81cb3ca624777017bde005702e25b8421e587a31f05b5b189681dfbbb02979abe016491f895342b6862b57597cab3146ad4fcbfc992a3336714e581c18378765651,83,416),
   (0xce8682f63c49e22c801d4c74dada482104b30653db7df2aa78ec4808bdd302d90a11c5b44776f9656297d4c55a23d7af73a35cf6cbee9fcbd6ce8637844ec2bfe60c,84,415),
   (0x13ecc4872e635195d1cb92473fba351764ab3232bb1bc6d05dce207c98caace5bc83b49180a29400ea95f7fd85ebd901d0ae76eda533121144052157eefcd67030811c,85,414),
   (0x3bb35ad3757d23ee92402a93db7d0843da9d450ffa8d64691e079fb0203bed521ba5861f2dac56e62445ccf4038ec62bc176c392dcd8eb947c2f24bfc2b83ab8f205e9,87,413),
   (0x56d7571e47b6bf2317a809e62b3db7b7e4df8dfd2a33781ce55deaa8c891fb79a3093e4de3c319e7ed52da63a8f5b4f9661725d67c63e945c91d2e3e8f2904850ceabfc,88,412),
   (0x7ab3212180df35c20ce3a72914c25f406990e0f29cdddc7e38d7dd9f71a1db054ca98fd672ddee7e22faeeadd18634d29a5ce9f5bf3c58ec76483086af9bb41ee0bbf534,89,411),
   (0x150ed04fa4dcf39533d2582e3f002413de4b54361ab38e1f7ed0659667ac51aa626fc3657a97119b0c5ad1fb131df1eaa181c64490490b7ca35e38b5b14fa8dd0f005b69f,91,410),
   (0x1c1ae6992e4d887876aa81208b117fac2427271c04cdf1cbb05572eea8cd54a486bd2bfd5ac44973365ef0fd23d4638a4fc56d607f3648f45b2b709993832642c656711a92,92,409),
   (0x247a48af48b7cff85b84622c0dd0b5841e09cf03112ad11503ea55181af43e25e9c9bb8ee16494b91607f88b55cd63d986a6eeea95c41440e8f5696b9ce91a15c51860872b4,93,408),
   (0xb83ab04de4fbfe34da28b4aef00e31e3f68aec0b1dfd8dea39955a70e102154e457a0b5889c51922c3892f4c454185ab9cb96b0d5d8b95bb67974f78b8a897ff8ac32799bf,96,407),
   (0x712eec6a356ff142fd8d7995e150b2e387bc4ab978d834672d3b182bcfe6597ce72fdde70cad7f55b6e39ff0fc84557f11f4630ca99c3a3953fc82171954523b12a65acddb5c,96,406),
   (0x876248e7ecfde4c3352da0a4b3797c92a739883f03224e3ea4316fe5501a9e9ec1ac4cb6e70c3dbde132d2e66139e4fdff810b86fd6ab5b2560c31df25bd80bfbf1a95644b9b4,97,405),
   (0x13b65a4283af1b7660edf05c23a4fbf945d834079c32400af2a27505090aef0db26cc7a5d7cd7ddf9b69942160c9f760ad7ea04e59290c94700b2799678deeb5baf4c79467a8c2,99,404),
   (0x165e0b2975cc0ab1f8f7d8b3a6280fc6c78d57aaf855ba70cf26d50599c0700e049619223ad0b65ae221edc9b9a79b1d4ea2e5a20334bd0b60f7e2d25d9d74e1ac006a5dc2f7c74,100,403),
   (0x18bb30815fca2f881efd236e37470d302497569f481283d31c1de117890b0c53d03650d43b353b76c684e6e7e8e80b37ddbef70cb0f89daf2364fbb450b6fd591c4a853f2df87834,101,402),
   (0x1aa76f2d2abeebd918a2d371896b2767e167a1eaa9292edfe62452434e0c01dc05a11506e490cf16481b725b385ddf47bd7b0ff66ab9e53dfda96bebedd9f274e4c7e7ad2f645920c,102,401),
   (0x38049cff06f1a1538adc6b4101d619d75745e8371b6a6a5aa9bae5694322eb869e37d8d1f6c3027f2659ea9bf18346f35f9537f25ded9b6c78fdedf636873088225e2493b0fcbd32a,104,400),
   (0x396996a4c313dbc4c0d6739b06c0f74a399a68788e8b0cd2702b03c1ed08a3339c54196c787430890a80747b3348ef13efe9b960019a9c43df030faa94decb7dcd6411878b357aac4e,105,399),
   (0x72cf7b8cecac53dc1d3dc10d578b52254e41d7b0c2665af3ed8aa15be63d67fd5a7d7801d3de920c8878a3a7df81518ef39519ab41ce8b07fb6664b31f8c3d6dd9894b1a351f95db64,107,398),
   (0x70065bada66809c2ee29d6da8b8eed5538def1aa907093622fc0e974d81eb25bc2a1246b56b43f39ddd043419cfbb2f18ce927351ce3e30f70bcffc9939d3db883fd3ed5befe1390fc3,108,397),
   (0xd564d0697f2439e6d3e80ed95cc5ba9dd05d232dbe31d8482377109a2b5d62e912dcb799fac610cf5778c052ff47aec6a6b0e97c51fd9f6f2df16bb00dc8764af3b14519d6e730ac124,110,396),
   (0xc671b87c81177b23cd69c3d64a7a14d915dc7a143bf9505bb2d932e6ccd42d8a09b6e86084533632f083569f2a5b8df9740c41e0b40023eba2c3c8e29ff6ff59b61fa93b07aaf486b2e7,111,395),
   (0xb43ac2183844d2c9dbc462d69ed5e47c90b7022e8b305112014260e84903d2f6b48fcc7f0e6c3a920ef1a72fd62347aae0a5cc81d3e87cc8b897a071bb7b51eda21a9c1bedfa42a5d0dec,112,394),
   (0x9fe6d9a68f290094cef3f2cff72c3daa7ed5f6dc46e2fb6dfe614df3019d453a06d0022b8c4f053e2c65824b65e3b458295fb79d32255fcb5e6fff1d2efe3b24611bfd15092f59ccd2092a,113,393),
   (0x1153d9583bb7f5088bcd2bdba10d5f7e936c0ca1474087ecc6c5036f2e3fe95aef1fae29b0b083bd74109e6a3b2e6050f7b4df2cc3b711e3ed7162e105aefe96579f2d282f89cb790908051,115,392),
   (0xeae60b4e583a42ad167644483ae14f3bd661d7f63539ab487343a00704d75034555f866bea15fd30558e7e972965186cfe5dc4a2fc78ff28c82f7902b16666074363fb6fb83977bfec82a41,116,391),
   (0xc28f9ca829fa62fb503641d94c24bda90a1b6cd74580860ebd7af7bee0230b6f888160c91fa80b171bfc9d8a92ffdbf150fbdcf223e91a16fcfa157f3c33b50a475b6ec50638901749e1369c,117,390),
   (0x9d92b147b613c32c1959e88102a523476175b98183f021c204021eafe520a4905fd0a38f5ee6e9eac1ae5c1f293ee2e6c9e7fb2926e4edbf92ae255a9054cbc012c4a889f10eb16194e5f014c,118,389),
   (0xf99fa3ff981135b22ef5e3ae00f5c9223f462358f0a42b6967f98f9fb30ff8f52c59918a5ce683fc77f90a2f0e3030b5dace3339de1a633b2caecf09c4f109996140348f63bf586b2c7003e3a,120,388),
   (0xc16b9243a75afd3567ef80e03e3c5b0c1685dc6e6a1aaff5d3670e0b98d6747cd3de8ae943872bf12ad9d728c22301192008956a4a064b6a2757ee2b7e42627800823ac3f1c2f6155599b22762,121,387),
   (0x12547c7b004ba82baa86d2d1926b1a1648a13f197cdfbf331af79de56e51be192c6a4f460f828950135a1af9369c02eb7722bc6f5430ea83d112b332ab06c8a840f98773efd41453c849addf1eb,123,386),
   (0xd999b71b0b8e75fccf2eb3eaac4fdc3ccd228ae20ac606b4b974e0cb8ba17640a742dfae8d2fac35910ec55f8001e2032f20358e7904d5b5d89dd71a68061d58a04a808ad66bf0aeebe0a357f29,124,385),
   (0x13c116fcf6772a20de90357746865127785bc802bd6580e6194d8c91257f1219c80049dd16cffabeb86d699da5e5dd5a5dd246aaf7454f47343405428a805d3a27c9beaad4da1b8a05c36effdbf2,126,384),
   (0xe0bc60f3457334084e311b45e7fe7c51db8688bbdee81ee59d78efa1556ebb780e72e5cbb25a284d7dd46986dda898b18794d70ed45ababc9809b78554c522fa78c58e1589e9699ecc9c1475e0d7,127,383),
   (0x9c7a07adb2a5edc6e83bc647923aebcd5e02f8084c2266c22bdcb6b26d3a789869f39ffdbfce448c30f31beba03bae40ef778ff280606663b1dd3747ee5362c7d422f44653331fa50e5fcf309e4ca,128,382),
   (0x6ab526a411b6bb274cd181130dbab374457763c8c1e9d250206aff68aa040821a5e60391d271f1e3288d08727d92802f1708a2b230140e21c5b9d938bad3cdbc5eec40e664371201de0961ea317f64,129,381),
   (0x8e91528951ba6ca93ba1b430668624094ca97d4825ccf4eeeef472f0d37a385b80a06c2cff74710dc1904808f4e7363e01a8f4524bdfc339b452e699417092a6da3f39543794514cfd185d253834cc,131,380),
   (0x5d50568631c504f2b1a780d39972670b68a7cef8fd0fc13fd01910be772f6d52371b780538b3f327380f70af9c92cc8cbb9cb59984bdc56d3572396aca923460e9c42734428f9bf598bba4cc7de94e6,132,379),
   (0x3bda17a5f05e0404500285149b9ecf3edd051998c45dcd6e4b25049ff9437a5ef2904bb44221a08533e71aca075d797623d5ca2ace47a5991d0e46e1f348b0c62bf90a81e6c26cf75c8fe332eee1af44,133,378),
   (0x4b40c3c07148479de4390738ce3f63b2d6e2c0348026039bc98a5a06e61c4462ae99d99f38cc87cbc24f2c31d7cadc83c609f9e191c0b237b6d88494212aa436c1dcd40601b163bdbbcb4fa7d4c552c5,135,377),
   (0x2e605fbc879ca65ba3a0c9747f77af9e07dd8b039a9f8578588c4d69f0138b2b7d741da59240af7be4449415fffcf96abd144db9024cf2907cf90bdd658dbbf5a0ee7135e805d56ec85decdc3efcb7a62,136,376),
   (0x9266e4a95e60dfc2c178e86481c1e4862a3963aa24f433a20f886e1d31c1727842c895a29dd0d4e2afed717ddb60800f582f080be3cb0e30aa8d198462d4342c828d256d0b8330d506b8a2e479955c96,137,376),
   (0x213538e10fa9112e35d55e188c63a110cdc6f5abbf39932d32e5a54f909b62426babccd6c2cc38c8780648dcf070842f13bb4ca7784977717fd33af4677b1cd0d7b4ce032abfacc2d19c98913b8298ee62,139,374),
   (0x134c6a1bc334e10e79080b9a2228653edae646f0f4054e88a1f575c70dacc5d14ba90e571be9cd6e48fb5b616bdd72c471e0b686e82708dbccb1ba588ca4252646a8472f5faf61f861e16364ddc47ee0e26,140,373),
   (0x1600b75029b65ae458224e45be92e0ca9cd1446dc7a89eaa4910275997ff822d0b05e6eccea2384280f4ae39e00ee01678a97c8b4bd83e32ccfac3c4c39c726211efd28e6fee66eef3e3fb57129cce202c1,142,372),
   (0xc4e4dacd9b7deac9387ba20a990552b0d14a5f79abd4b7800c802e5ccbb859a07720d695673c4b4c4f10d84251023431eef8dad2a31faf6f01b3d8e37a9fdd15604fdca74646530cab99b706e7332fe078f,143,371),
   (0x1b037e85986ee9708119318550c64da1d2dd3d5f158483688cc6afe51993e6075e86e93f83d9f4b015f385b040021e0ab3f5d0a840058def33b124739db6db3d6dacfdbcce600f71451de080c55dc78fb73,146,370),
   (0x3a32411925b39e64b24fede8ea251647832dce6872ebcc5c4bc9b56c011f07e07c8c5701fbce3d07141720b11a48d243a23c1f15a4fd022703befe7d2b783d7f66572b59f1cfd6937456af8c50aec712a649a,145,369),
   (0x3d87868c7a41f08c804920f109249256b654ae2516a58c04cacc95b704a4b3d8cdc2340c68bb206bc2521efb49c2cce8870d39d79f7d746504170dc6fafae973f88fe2715d2cb38b8114cd11683988669eb96,147,368),
   (0x1fee3def90de1f8468cdc1395eb03645886bf6e2d68485f62ca105f3a136f993acd4311937a48489ed62124ace01a389cba6a94788cf6487e5074d67bde84fb4068a855777aeadd325ac0ade66da2eb116bc42,148,367),
   (0x2089bce31c8917f06a71362b2397c5cf314b3e542c53ea53422190313eb862dc541f42a34143003b58c6f80db9494b12c7d60190585795e62aa18803cb855666f760c2b54f2200ee527065f756a720fe34106b,150,366),
   (0x208ef9fc76e464c10a177094058dc55e488739d17eb728225b92dbee37fc0df9aa98e10563a9e7c44a4d68e673975343e597c37d8aa61f86185cf86e150087c83f6073a987c6dcf6cb8755537f1a346678b0b6,152,365),
   (0xfff64f5bc4520768f9a5797bb70a09a82fa1651660d389cbb23257c517ff12f6fbfaed1431b4ca652bac32f1d8bdfb10dc747d2f9b5d28049760d26175facc0e3f49c63065ecf9d59bac8dd0d52b443478f465,153,364),
   (0x3dc3dff8477f5b19050e575b7bd6ffa9d2bbb73c89574bd86997bafabf0da9305d73c5a7c118bce22fbf08ad1f03ab59ea4886fc5a082baedbc4f88c640f2d23dc214cd98e743a87a42cf2b3e206a86b23362a4e,153,363),
   (0x63e88e21355c78a1d216e7b0790df00d9d7978059ef136d8efd5d9ab7ad6fb31e503c39f2e1170ab5abb7740fda88f4c80c263b1b275c98796ec5e9d6281dac1e4d8b4ac5ffdc41019694c24e236aade4b6fb,155,364),
   (0x1b47327fbb6532ec9a80b96f3b9652787cd83d8054597250b2db840e6ccbdf8cc93802b3b66af329dffb44596ab7adeb978aa1ddab407dc442eee6836807d1597d82b2dd7abaaf3b935431bd58c1113e410423e4e,156,361),
   (0x63e0188ca3a99f2997487e4be72b8c8f8cfc353a795ddcc073c885659bf1329909d6c9868456a967d3e52e162dee747cf15ab49c60588cb7f34966b6fbad47d2f70efadbb71355199ef7ecaaa40bd5d361ed87e,160,360),
   (0x59d713ddbd84d03f64adec0e80d908405569bb8561ee75e0769d66465dc126964733569eebe9b8d0a5d5033ebbb5cb73810f2267ea4f9043c9bdb35d8875ae52cd025c83851a5eb77502feef09bd3996d665627f94,158,359),
   (0x4f6d16852ef06d69b0af5ca4cafd5a92c8958ebf70dfdd16aee68d8c01aef36878926f811880543e34be3e7096ef33d82fe7c3b21f49f58aa8067186c155af24fe5e2d1572eef0208efb217753c552776363cab862,160,358),
   (0x8a0b65e036a8c9e07f06b88fbb64409da4f436aad61f802434ef6386fcdb1d3dbc6c57d101ecf973aee533a60fe3c996d3baea63d5fe79b45edccbab3a2c162c5607027a917c610c4b769999bf44054b038514af9,163,357),
   (0x1d7b99e2ba85e820d6bf0d374b05ec4039728a662e2f73c9b7a6f0f09cb0ee342506238908c4683bcedec6deb8b4ab6e48ece3aa88c21910e976011e38b8923cfad5a8e3c85632edac11ec0ed1f010f73827c7f4c07,163,356),
   (0xc61bc097258cfa5c2d970e3791cd89f7b93af8daa4a8833bc9af3f648c1a353a9c1432f3bf4d51d9ac45e6a294f648795b145d31c3d0f06e2a2187c321815e2f5294ed6a7c5cbd5c47a16ddd340d72f33a6f1817aa2,164,355),
   (0x51cf1148b78baabb185d455b2bf5c651f98b26640d930747f777769e90c7b17d6bed77e64b978ab7467c090e02b386e304ad556339f00a732b7e5f7622b10d3c407b601bdd0a1e555fc11f78f1fec15b9950c223d044,165,354),
   (0x4271d1190da4208902f7d5c633b06899d0fa3fb3a9c5e16c4d88835a8bd0bdc5a2f7c1af021840419e1efb3b6877054e3a82f071a053eaba83bf8aa62ecb68f0cbb3b313dd4ed8fe210d3bddbfac53e5f863fc34c222,167,353),
   (0x351377bc13858f470213e63566a2837403661e2530b1f2a4da58a4d95ffed2d324e9e618994c87f393a81f2dcc0ccbfd0ab0b57b95a5b686d520df6a6a451459a1a09bc07949927a9f83827afd62111b36f95e60deb7,169,352),
   (0xa6cf871dd139a04667fd4a644f32dba1a9d62c5491ae2198b64f6877731f2235411a773680d139db12157d58f1100d235c86772a8b30a71e63e155746997fd7cfe343a3482659dff0952c2269e17c93597bc8fdced394,169,351),
   (0x80eea46039ef6c36b9db32dbefcbd667fc43080a3d9598b1e236ace27eaf4ce5d080ecd543ddc27cc64f41bfc6a93193a6222c93517ef94ab1acc25cf5470d961097edf6b062b66d7bb168668bc92bfb792972de36bbd,171,350),
   (0x310580a9c83032fd9623828272e97c294a7e5f6308490efda4f71f0b40e5b1796714bc69670274099e1a402c49b696854bb6707af749ca1eddd327a6b7b8bc90ee9bed2a489d29a1ebf22f572005939f29372e566fcecc,172,349),
   (0x1256c3711bdb1fa4168b41db39871398e3ddaf8711f48f7b11ab6d4fadd9ecb2333bb9450872ce6e540d5d28486462b70ce26835c573454bae41545ece7382c49398f86165382405ef6a379585bebe404ff30a7d8725c7c,173,348),
   (0xd808031a23eca8ccfaa079cf4cf2b250659bd8e5a43caa91094eb60c4ec6f50098d77d4bc5b9050972575d05cc43ac7c784cad9f8fa8d33dd40c4f64595bfa2ca5bbadb5ceebc91ee2a14c4a44748610f8966150994a02,175,347),
   (0x4e4369dc633d2022490e0fccdc39e01dc56908690f2bfcc78453bc2d7e2ccd0da256d3a1f87faa1e22ea56a4792f61bc9a5d1af443f80265d226eb772d750704bbeed08b0dce278e1bbb9d35fe19bc2a9fd96aa9861f476,176,346),
   (0x1be7d3e4bd3250d8d42dc18bc95d2e0f296ec0f7cb747a1095a949bde5d1a192fa178caff2188078c23e7f42519249e0a9c3001e2efc29ae4ea1cb66ed15b37ed9ff24e7334103bb4d08d58ec9f64979c56fb06360f5af42,177,345),
   (0x13967bb58e482fb8cc657bf0e1f79afc2675820450609b28b7d3c6706c3bd5d59c2b7a159e5f498b1e8697a9b45648d598627f907f3ac5c956e64483a241c0f580762a382486b4c97915f471b9c74270a06006cd01b7e802,179,344),
   (0x1b11dda6e9fba3a8200e332f945dda48b2d712ede14880dfe7106286abe0523a971b8fe0adbd44528d3ed5ca387375be32ef69c3de969ef4e7ebf934994ea9690dd6f9ed7781a30426ed6effd40ef41b73cbff2e40a832a,182,343),
   (0x935185da78a2b473083947e5b4bb98aa042d430ab298aacf8d07985d8af8a8a8d3fef084cae42944734954aee364012aa90a1fdeee6d5487f60b981f4a71333df9720b3b786d2c672964f81c3ec8ad904cbe4029019f00d,183,342),
   (0xc557e9554ce2a3366f3cd1424a32cdd3b5d9d48cc1a6b5ca8df0426c87a6057b2824c5625fa557b231a47f4c69b45e47fad3f11e802ca98cd606b374a55975d5bec023df4f6b0696d90eb297f8a947c1be40d49ce87c4abd4,182,341),
   (0x1044db9876e05263fce70a19734d86ca47c09ada97c8445241a638a5f9f9174261d84f4ef3dc03d948e605a240ce6ab3b0a80bdf6c9018a02adf02ffb7ae0bb7fcecd640389d11ea0941eeebd14b26c76c8680a1f196ae144,185,340),
   (0x2a43c5c3a483b151903d11ebe26821d93b112d4aea22f08e1f5ff206ebea28b37fe97139f4a8bfa528fe92b4ec4affaacca4cc07fba3a641cd9753ba4174fc7f8f559071dd4b721019fc503d2111a5d7df6511a22e48c5c8a4,185,339),
   (0x36113649da8edad8f6510c0c7b35d184074b16fa7f7b9224e38ba03731f68bba094048adb8943f604d3d98f213dcaad489ff22765ee699935cb97a6a0d28ff5b080c4ecaefc18f5b1296e949107204a4c1483135945162c9f,188,338),
   (0x883f182701a2e678968ccaf5d985cfab453bf62658f6627ea9b76bc8d868c144dffaf3cdce16d8825f32b960c1bcb7d2fbe358ddd21b8db0e4df8b1a54c6a360f110c10c7c35cb79e338c624fff6f15090ef27aecbef989a9d,188,337),
   (0x2a4601f707cb5de59f25a3ae99a7f24b53b4297a7b88dc2a223d02fd04371a00f50c4a24e9d977fc0f76556374a903b654711addf9e64cd6974e4f98e4dff128dd32d69e1790709d4e70539de891ae0187092e04dd495f9a024,189,336),
   (0xcebb6af3a44e674c5435ff46c1ab3d1c0e80aee173e0d868cdb512c03939198aa63cdddac357378a5a21dc89d34eabf98e06b79dbb32dcd01563e403dbce37367e1636b2040d8aaa8fd126f07c9905d171d771decc976b79e54,190,335),
   (0x7c8019790f50a4b79d25a41f1fdda79c233fbb772dab58cc06028f7b78a7dba014eca3e13f4ad3611e48b8e28b6b6a44f42ba4d1c107a44811b9cceaab42344e1f5c21dacc2cda0950542de3cb591c115d9bc053f493ab93626,192,334),
   (0x93be8fb190cc0173690a94ab1a2457da7cca9113ca712691083fbc489b2c38e6aa2c4353e619906d5514de7e641f5f9811706f8d7ab2739244657068af1967879e36768d323dd64f3a271495a7e2c66c23cc835d01365ce261,195,333),
   (0x159830659c39b3b17468dc73639786d967964fb5d26e457be40884f8187b01d861cc421da83b25297c213147b63db6eff102d6e00d93ae1bfbddcf95869b677d5197f86a9209de36477ca264059d6b26bce8c1b9a55618db07f2,195,332),
   (0x6386de84e8dc9989f8772bf252bb78d4f315eeac567daf725707d1b8e6c242656e4fb7ea62f49328fbab3ae2a5ef0fc79adddcdd9c373b8ea18db932c698dad67db217e067f8ad53221c1fefdc787367fb5068886a36e84021a7,196,331),
   (0x388194ce6c5a5780820ac0fce7fe516469a80cb026c282f96bfb298a185c409f5227011ac6d1f2ded98b627ce87af1108dfc995d46d6e733948c3a30e9ed147e4b2ccdcc3a44c3f697c2e6feb16e98e4c1e33598003c0f3a949f,198,330),
   (0xfcf16acf3f5f343210cb83f703c572b2efe96ddcc38a2635ee2aa0f5fc37bc03626ab2b6479919a83c10f5dd6f29cd6670aa7780499e17a97ee16f7bedd00e932051a09857ac2a73f00799bef92236a37da1182530b2ea72deac,199,329),
   (0x45bff05880bd27ba5def347c515d8b6049d93387c22d014f0651713bbb6056c753f17e72019c9a9e15643cb6da59ba597bf73e8dceb7c09b67c05d77990beb26335295da74e020c17dbc4408b6dec79d18e9246c61663559a0c44,200,328),
   (0x12f56a5a703e212b9281d81b30ec1b14ecf6325989781a5827248fe86a6ae13ce0c129c642a42629249a31f5674f02279d76bd8e6f002c199110be110f2b91e7dc45207544ac9113c1c28edfa996934a6ad608aec101aa6ec5e00a,201,327),
   (0xa28ddef0c59183c154d1b08a7c05d9f0292132cb145ebe7877bd4d3510d80b7cfc796e535e0e75bd4bbd90e2992d82d37dddf3d289ff8a926ee63a7534802d16050afa66cd0994dbca50e90c0fe46a72f6968765a2807735ed655,203,326),
   (0x2af037a10d886cf894f65e0b06f6e2cf1b1fdb364da7c6fbd36b6e8dd5cec15a65680a15781b6752a6b83a5b80a9ebb5ebc598e93bc50d3ae2ab8be683419f3722ce1d80107d017d7babc4847fc3f6735036b838de3b16f0894382,204,325),
   (0xb2ea7f3b025c05824f6c76093b5cf40f17969e7c87b9f5a3652e7bd0104cb008e9f5539620c91370905d5e000a34ac3bec8953093948b9a71ee3d1bc462273bb6f2d3bc1ae522fe9586dd9a26097d17da51d44e3042155aeb62f7c,205,324),
   (0x5be1bc9c4c902af5493277c5773d9983d43f3509ec8f4546af95a9ca24f1d2c67a527fdf2103fb522c4eba8bab0cfaf3b0151e733af5e94a2c7fd74c1a57f44cbc8c9957ed54612982b6dd480ca259ed8ad53a1bb5b0a498fb880a,207,323),
   (0x1743757159c4b0c44c422a70fc185f1325722cd5c517ae988e6810d69aa93e09dc6a79682a5fad8c27087a2f87e9d61606a04b9e804e0dff433e1ee0fdc83328ce2719ee33de8574256dc374f2230794d835d5137abdf7419412416,208,322),
   (0x5cee9a0c1f3af1c4ae165e084cb1f5c95c27df3790438f372fd53b5ee2c167098e4fc53bf7c977fa084609a487ce8d1db88df2bf590eb0d87607a7e92eb843b805822dbaa4f899b8a7e89bb642ae56b573d0cab0918c0a873c70b7e,209,321),
   (0xef172a187bc9a4d10b21074424b107722f5c607d9725d46554aeda69f551dba1222092425531f31a8ffa39d7f49443c8cee540468f76db150704bc2beead31d33d4423e98deec08b0ecb7b929a419e3f444af251aecaea32d1931,211,321),
   (0xb1cddf33466201602f6093085e54e8e04d38db4c157490f146a8b28440476fb0b150ac36bb6f8b8f286ec580316a5a6bb8d2b6948cf6426816bb47ffed91675caa98e2393c703f87581679e95c4e3dee3a5804535dec1c4eb9b677a,212,319),
   (0x2a95af92de6f885196628056bcc11357e6c3d2a5805e34761af310d9b78e21f9df492839e84c79fcdb776b6231fd257b20c693bd27bb4e03dfa9a3070c0e169ec01813b604e31bebe9a9fa549e21d8c28b86734e2e3cdced07b013b4,213,318),
   (0xa0f602132dd9636f4556378fc9e0b99e01511ee53e59af8991120b1a9040679f3db045ddb5e5440d5da00b281b66c65adb027b86b3d136c39d6dd84710a4c3cc8108090d1e1dd3468fc53e94ad96008e7733eb2ca2c567a124f5b9b4,214,317),
   (0x9608ab89e68195ef50363be2a7117418e4545b73f99a290a918f606853d6b42ba35811c8aa82638d400cfd314c8449d3f5473818d4f155c7d4ef12691fa3d876f87feb8e89223269220b264bcf720305de7405aef5f73261f4db09b,217,316),
   (0x113ea5e93dee5cba5c92754bdfa8c9522d4c4a28eb1437832dbcc4f97b4abf4a40147bc4e39047f277cea25139b2d17880bd9b555a1f5a225fec7a11f8ea2047815eb1ebdb466390f4f69c6c8732aed76973189719ee02fb00cf91a42,217,315),
   (0x7d255ddab78e32b3a542271bf8964d3a8f25c994b6004dd4a6a13f38c6143f291dd3845a9c073aa64075e08d9768cc2081c4baeba22754fe73d1f31c1e05d9bbaa61ea645dc502518230294c56566498899d794573625a9dc6a604f9,219,314),
   (0x38004b86bda51b465088571773ac796f44804e5302663f92afea806a9b507c05ce10d7c32ef2e97d98a9463c310d813ad4cd07ca4a4f2d337e30c455b6f23ccd84c27e0ee432a3bee939ce9620143081874bd56536b20d7ff9315a42,221,313),
   (0xc5cd68e34be9121aa992927621f3039ca8c3c1e95f71d31f74eb1272e80cf08989f74bf7b7505c04515544b4729db660c547bf8405de4f49820dccea7860f269abd1e6ae310d259a426d4b6fea56ec09c4d016a14d43e99fa0959b62,222,312),
   (0x2b15fddd827f1fae32b0c17c3ed75a031d11eab58e989386310d59c27ab31520c9e05ccf816dffb58bce1c643d4926341cd793bead1f615acf329c1969364f1aa833d15a54b6af9cb7229852ae73e7fcd946e3715ac4aa35a36908383,223,311),
   (0x942c92ef2cfd30165b5068a3103ab3039181755eb2af0b3f03f9f64154328ac2455fced7891bcbfd3841d1492b22bc72127cd1b459c6ab66dd91d5fe2e18187a9b668a33f5d5fd263a9a11b064857e4e03131f4c96fbff15dc40dc516,224,310),
   (0x1f6dc17c30f2a010224c5c98cd94dbd17be2d7aab211549e65d51d11117d1b5c1ef7c7b8345a8c1f4357bc1395fad89320501cbd1680a08701c6be5cef7c9771478a74ed98a82ffdb97e348f951005675b4e98805abd4380ffc9f3719e,225,309),
   (0xd284fef0652e14410c13569a8294d6bb867445ea070215e9c1addffd34611872f380eda78faa9225c7fb54e919ed9655a85d1ffc23e7a11da01806779e1604239730c2c27e548a3119adfd5fd82cedd65dd63a07fb939150b7779e2f1,227,308),
   (0x2b7d81fd441d1d16ef826c9dd185ef3f432054a82ed52cdb40d1c97bb558f43e67b6b3ffa9957ef68ef91308f321a51a390e8daf3def50aca1f3d956d3ce69202045c8d03cf478849e83419bec64e3ac46f38ff033bcad355de95da87f,228,307),
   (0x11bc228c4b344867d077c72093b0008c7b80146510884ea4b5fc37fff79cbb29a1a4513d3f197f41c7f54974d61104d457da753fcadd8d70d6f23767a867917b2b449771a34ddf67f80df89380ddcf96eb8c1869297debadce9aaeb16f,230,306),
   (0x1c8d9fef54a5823ee225066778dce5fee4e77df671e6c7d28057fa11fae7e6ca5f984f77229fdae89e0d43266e4b95ddd15b2b20a06c65a9cba0478ce5e6b48f935c5c6be2802b64816b32ddd26d686be958eebf43b67b575f10271d1cc,230,305),
   (0xb581c5a6c3d8fc1e94653119ce4760fad49d67123b3f836c2fc348ac3b42c9e65f7e4a0d077c05646562127b7db9c993a85d7c0af58fb4a6216850f5228f23bad3bd61723619fadf488c29aefc15dc1a289af7f2c6723b7ad8e9abc90c,232,304),
   (0x23979ac5abc1c18c62702ea423b414e20a0860dd9a00f0ec760a311c5e573b51d421db158aa3f4e3b9ab54d41dd8baaa2fbb6a88d86eb8a5e04a43c844d0c6bf2c466850da598ebd30556d776cc63d334b392a08469bf00538d1eecf966,233,303),
   (0xdc79e7eb3c6389bdb98159d6ef9e3782bde115cfb295ed1e8e7d226677f6d68a591a47fe2a48050f780e46b8e78917c4a7ed05c7e8a686758757d0514b1a97df756f8c60adf25387cfa19d5692e3ab613f1eff1291665e51878ab0451a,235,302),
   (0xa8896df80f201e25e205bd5fb9b75c7fef8076899a66c4e6519a7aa5447a6da78f8e854a0adb0e7218a1f75e8d0e5910d3797c437f00012e03caf59daafe051664fc1d0005714fe66ade6900d843d6a4b1d6fc565e58ca8d4b042a0eb,238,301),
   (0x7f318d42df71ceeeda68da364eb642f8c69cef5d526de0a73b9792e1e1846af2d26ad3e9cbf31c025690829b1726d8fd7d8b462735292d59e9b369b4eae6a16fdc47d538fadc29e98baabc144c82fcad9dfdf2a6db255f465e86af95fdc,237,300),
   (0x17b197444e8d493f600298032914dd99b3a133633d7a56f61abdfdc4ee94e1a3f771585bf871118790df2f32b166a24cc538fe0a5cba985fd805cfc4f5ae7a21dea7de96b13557277d6ed35e4f97e83a2aadd8ff0a5faf35429257e8794c,238,299),
   (0x8b7411bef80ce305f52a737a137b05d6436d713a7eca2f69b669c19754d1efb32a50b87c0d80b2a48936fa82b95b49ec706cd438daead7c842127c98a96313fe9a3dd59047e9e2678428f796366e6aac40e4c98297a05b6cf14a7ceb972,240,298),
   (0x32a719d3499bcafee0f42117b7d5a9c9dc488e13236eee34a6f2c9549f9082079416d24ffcf2e4d298d4ad84746d81c6f0e5a7d278ff7e7d5bb558c59101db956455af4397a075339440b57a91863dbc91750900273c16a7768ca233372,242,297),
   (0x9156f5d83564dfaf2a1c431f3cd1fd7228bd9e04074db35df34abb712eaca2620ea4b8f9c0792baf40a895a69edad9bf2ff41876d796d5a3fdba72886600414d2ed5b1a97b7acbabc2c465ad0fb492863bc6ac9dfa315b1aa69e82e6e8d,243,296),
   (0x19bd0ae2daa39e8b5c226cd10d0975bb6889201a5eb410b3e934e3e05f6434767b86edcde01c6bc1cf98d6e816c022672216c7065f5b6698a52102d9f1b4d46fa5e77b3eacc94227cd4e4545ed66711b550e56b0c6ae095cef6af0215335,244,295),
   (0x900a81dfd57749540bd8b09bb495376cdd53941bda72fd89414981c7070dd1f94d1424ed9874cacff7e1546d2ab14e65683a632e06d01867a29070a2694bd1ae099f94e23ce46e65a7fa2dce73e5cdda9cd9fdaf4838bcbb2cd9e317944,246,294),
   (0x18e0c1e6f79249cb54541d830b1858b6a4179ca6eb8edd7538d92aff5a540eac30517986bdbc8395cc0f8f08eec7663aced203376d95182ae601d469c5fe7c4e4aeb00775a26bd78b0586430734ee3ea931748b5e25252be656f74c2c1f9,247,293),
   (0x21f2ed972df3b721b870414d146c7ea88cfd8b0532fbb3c80f689f31b98fdca046667411dd39ef403830c2c51015164379df390a728d64e9c4cde218077104b785976bedaad42bdb389d8b5622a22c8ce6b709e5be0e7a58095eebd49d,251,292),
   (0xb70638b2faa7960ea39c19c8bcb8de7655335ed1237c03e0091014d31ac4ab159a2c88d469fcf8bc5f82c5e1c6b3b3b98d11591cde1f45550fa9cfce1a6e1ae0c5d4bfd819f88feeb0fbdd6a18842d4f5e2ffaae37692a2fed0032c3bb4e,249,291),
   (0x79d2c3757d5fd3d018f2c73017d384392146ac3259dffea9ec56a584bda190079519740191e02ab9e3bc598b296c952832b00a1aaa306319845e473d81b6b111fd127721bb82ae6e935448b98e7631b9cd4c8a070a8ed0f4b534d8dc6b9,252,290),
   (0x1405ffa5337787a646f747f5aa6e28128a4f1784cfeeeb9089ef01fc84793af475b295614a0fbc0656b8bfbe21afaf29a291a0b1ec904f3516f8959aa80a1d4ba3ca6aa8b39f35ac0c6cabbde3e8c6e9ed5ff4df065627e39d691d9795fa,253,289),
   (0x3403e69284e61717521b53a4f27dab5745712e961ca28aac18debace13bd428fae00ee18df008f1b63f491703e6ddbd08977e7acfe0b2db4ec94a1b7d645ff9ae30ee9ef02b8769cd78cc814af8d0993d6ee8448fda83d58bbd73bfabc92,254,288),
   (0x8579e35180bf36adfdb908ad58853ad940d3e98776340db34dd4fa8b34c441bfd620d241ac4db187c72338b142df66b3eb59b3a0b9ee27e71235795da7490996bea28ac01cb2a1ae1d17c771b5fa974fd88dcb02dbb4ea8f85687ead4796,255,287),
   (0x1525b39069eced68746eb9074cf48bd39062d1e572ca25e3562d756ea7e7ee14823bd053f5a1093a8b85019f545a04ba2ad370cf44410bccd92411b63ae84b350b8cbe331b115d013e09c6afbcb4250d345a55a3d402ecd26f1818f1f2cae,256,286),
   (0x34f57d26538d4d7c948a2e61a0e61e98c63b080fb8e38d7844433b211d8ca8ec7a734ec88bc05f6bb60d87cdfb6f50b29138553a1188f6a66e6ef0316a590f9b9b76709a44988562d99e583863abf158c6bb7459d3386767338add3930294,257,285),
   (0x20c19c58abd66baf802398ac25b556521ba0214ca24a4fe2bc7aaf34ee4ca4a55ac176183d238819616447e22402a6e413c50c09ce230cacb5eef9c38e1a5d0cf021646e115bf3a7b04d0ef29ee56bbf2b2909857ec1778b10e05ea1548e,260,284),
   (0x2808a605e02cb28d2b9f14f40c276811465806e4a3c856d173c8cbd69c7baafa7cfeabe3d544873b8cafbd6299f2531e55c32bc189e8f66c7dbd8810d6109ffd85adf45294b2abd70c5d1ace1f2e1f92de920f7d49b7be0beaba5d08803ed,260,283),
   (0x60aee1fc53672c32a14a6ab7cdf741e562ceab66d0965a75fbfc3f292b7ed7c87394c20e1021b1c3ad6903018e16e8c75eed879119ac4b9f9279888b4c5d2e0688e6f80d5988380eacbc8c8f52f20912f0dcd9a971760e3b29e3f3fe0dbb4,261,282),
   (0x1cd67bbb2b1b64031759d89dbb8f01071aa5f62164ef41b501a3f6cbf6af77a47c157b1b323afd38eefd87f72fe2bc7edcf0e6c7cfc49c94e731805a97dee72eb0b6333e074fc9dfa41bf1d989d0fe8984284867df4135bed0b274bf54a51,263,281),
   (0x43fded340381af128a85edf16e78e20d8ea27553b21807ffcc65bfef31dd07b3d7a40440b6c7e0f5d30ddbfc6ff92ae3c2531e946112d0aba5e29e09a5f7560bd3e612ea3d5fcde0fd44bf31c9fee9419525db50596c7d83bfe2b0a02699c,264,280),
   (0x9e66d3712add199fbb903c7efe16f6f1249a04202be4fe5573d172ff26739b763ebf95db259b703f5842b3520eb754be7aa44076eec56309b6b1c8b19418b197f192fc5e34ada75b6c728f9b038b100c764fec21ffced6067c20b9d3e696c,265,279),
   (0x1dc497ed24634e8c40633aca30d05d9f52674faa1e639fc130011aec2a3d495f324ecd60fd3bef024195f477da7f9e4f902bccd658cbbb7222466a2d3cbd302af11223fd30d20b6083f3e15c9c02e73b8002ec15f23d6bf1b162c41e086,268,279),
   (0x67b1e23e1d1086d66f0139fccd4ce3a0e28d7a9c69448a6f60eccc6629e967958786118faded430c38d39782707d9afcf6ca43ea97ad3235d599782baa0c9dd6d30e69047b79088ab135d351d5eaaa2fd49a7ee16c5c478ea53d86f00d1ed,268,277),
   (0xe91d880ae7c06aceb158899ecc2141ec2a95b9b189a072daa3b9bdd8eb331eacc636399df107a6b18ef5b5be66b93251b94fd808053fa73080fb1afc6bf746e36f50071f154fb7c935f794e0af9f446e3db83478b043cab6fce62e4dc2264,269,276),
   (0x40bcf415b61b266d7240ee18ffe86b9fdc69e65ba28f63c3d5fb0fedbd306ff951a8bfcf3579ec3d886c4c838bc343f9ec3e42d3e986282e7eed4b48e4759dbc8273782aa8448e18e0f4be2c5e7cd32306c17a7743e51ba924050995d0a3f,271,275),
   (0x2388ffae1a4c66c888940bc10f8b6320d72849167c3099b5d96fb3208ebab87506e72a3ccec7f2dfc40b05328b4818334ffa880bd3efea1a2fed7b770bb59e2ad4f8314181b592d1c2be544ca3ab7e9846edc476fe9c84c19aecd3f7ae64,274,274),
   (0x268e0b2c3bcc1c808c7c7478fe319673a5a9d8ee7fb333217797d95cefaae397e12d7abaa79d4f88b7946e06bf3efdccc4e9133ba215abdbda6a1680186c90bfbdc26c66c8fae9b872db078f0388b25f33e91f2203fc9d29f01d616c9940d,274,273),
   (0x52afd0ce0cccf9fe431bbf98e6c06679a3ef032c73fd40110f91c41e9eb67c9157c11cb7846ba7df88ad0541c9290a1dc3f85d82da44855f26b6c7b67b9eb9956f10616f5c29735780670b25b1c3fa7f37b28c80f077f7caf8268e5b2e265,275,272),
   (0xaf4598379c7e56846c2d12f861b048782620c45d7bce92ac4d988fc9990fe43feee932500353f5abd54a259a70c3f3ceca0a371452aab68b044814bc07ed6d14a9f960b4708d01d77cb7a04fddca904afb1026bb239a68687bb019ffeb387,276,271),
   (0x16f3702be1318ef581d19b58cdf9f57b3170fc3af2f047c047ee344ee51226ace24d1852c68ebc7dc28b459a91289d283b060bf25a3f49661dd222feea30f150f13b5d741b696e9e5c69a376fe64d2a85fec88c7a08296efe225b16581e38c,277,270),
   (0x5f0e881b1682b026b22d36322a7e5341b99c4afcea1186c7961756b6033bf24bb1ab1e50c15fbf75dd49071aad8753cdbf0c2f8bf9e21d9ab340e7ce64e1019ad5356aecde5339df013ac3135e0e209f57fd8424894d09d8beef0b394ecdc,279,269),
   (0x18527ba1bcca3e35da2ebcff6730e20d07a0967b5e95a7db3f8741af19458938d117ea3619aa626ec7ee95795686e68483834760975ecb153adad0ef6cefa419cbd954d1566ad315ca0d106b468e11e7715fda89d56f987914604913f187e,281,268),
   (0x189b4b384f78a3069cf69a38d0f6821f0de23c5a354dcf54219467d1a67c90130315e2c1319c30f24b59282b6f9f40a137cf2c3c54fcc90edd66725819a7731cf90b74314b7cd3c5f8b19e2d03f2c0744ac99dc304a12b01797150ccd94526,281,267),
   (0x626eef1b5da09294658c0cdbbd97e255c6dfeb569233bf5b944ade82d4ed953375e03bb8e2c63b93aabbebb3a8f0e7681ad17619d576f2a8a6fe93d6ec2b26099d818cf4798b0617fd51c7d13050a01ed966f2090f239d33fef50d847bf19,283,266),
   (0xc29fa507bc3ada4bbfd3be9c7d53c83152ba12198922c5b32926f4c35210564e8ba6d3172f4f35eed6283c8294ae6615a4bea1b7a8db3c47dc936777bcdc6a8a4c70a8c540bbd74c8db6480020f1029fa6ab5110c6c6893f0743238de8c06,284,265),
   (0x17c694bdfe52cf342860f00a9ab6749469068e5023fae80825a83304629f8cf58e9a19e5f85b93985e4a5bdbe89fedc42c9d562394e2164e18211bf824f5a1521badac754e79e47aaf5a93f48fa86a97194699d9fb609c5d758f333fc8812c,285,264),
   (0x5be22932e7c28c11979777a5ff733ff4cf67710cc2f8a880ada827bb9c810a6007a8d16ff411a4e2486467f20e1caad169df2f780acc0dcd2f8e5c6d1a8ec67160c3009a5df4bda0bb957de248909879ad9e51d3da8ad7ef0cb8f3949d26a,287,263),
   (0xaf864f78eb0b29d16324925de777710f18cbafffcc35fad975e3002ae516e32d6d6b75aaf2ad311adc3001a05b467372c543e5f167c9918aa836af12b7c878fc2b3084104546c768e5af8495b9b1c97d68b40b0b854fe625fccd8819c4864,288,262),
   (0x14b7eb70f73a8119df5ab51010355bde0b883f3e5cfaca96361ea08102f67b52312f8d18b38452c8b6693d9e7208a4cd8b20ddce4fe025ac80a52c4578955da68c15fb965ccd9edff8da0085927653701b4e264762e2302efe2b989bae3e5e,289,261),
   (0x4d5ece9e8814885a9b18a3dd7f56843ab64d14b344d65c8b2ed05c6f3592e63f9c538a3c48278180665d16b7496d428962c20a8e7bdf41ab16969542106c48dfbddf03b16d873893543d93db7e4dd04121b86dc357c98b11e563d22856171,291,260),
   (0x8ed4a20cb9b9c35d3235122e2c8e9317c8eef7e848cacc7d153d2fe533d54ca73ba6b20dfba937f4fc3a9ad5db55e09aad1e5fc3c6bdde40f27f1944805c1f91152f86fb9179ad0c584a4bc2333b707602025a99f5d92d808f242a4413383,292,259),
   (0x20965523a1c628939d73668fd61fb36a042a24f0a3c0b62a4dd614b26593cc821873ba89c797076479f5ac552975ce76f2d53a095e17ef59c39d0a7b85c2b50ca1c6b610507368f99153fbc57e1c797d960aa363166a2122d32aa7a3b8129,294,258),
   (0x3acf1766ce96f1530635cf4fb34b1e88e6dee6d3b5765fec377ead565c65710af250ad9b190cd2fb70c12e35bf4e25be25a26a0a6a3a0b34dc1abdd10ba66c224ccb01eded9be76768dbe5fe9d8677b23dd5ebf9929abfd0ca0c43a20caa9,295,257),
   (0x68efe2c4784036ed69e6eeaf513ff9c07537ef694b0536ccf429c16fbbc674658d18ad19afa3c338a41b501b99960b75cedba7573a9591ca2edb72c29243474e300a5462a581dcda65299646ee10cf0c663040777386d6696205773666072,296,256),
   (0xb9254a67564bc364cc213081426d6a5f80031801f88fa06ba7396b77db1ac305e0a38ac021697ae660ba74463c77057f95e64d84c24bec451ad4a59fd66f6b0653e6caca6bfcae520c76aa3e3f5aecac836768ca8c139ea90d9175340248a,297,255),
   (0x28601b4206db67f45759218aa822402e9b4434252c433bdedcd298e2d8f1dd3914a1415de0da6f03dde549982fa6ca2cca41e8d4e9e1a95f914c07a7ed0fde1db6c1eb22a557811e3b4e157e6f881756f74a1aa04fdfb463cefad618cd91f,299,254),
   (0x45a6b446ff30de939e81e5a6c58c8a419b1f2bdd2c6b1ecc5ec62a3c60d12a1caf300b2f6ffc2f4e9267298fcc5ef309030503018d550911aa2f921c891eb0182f8f6312eb7956b59012407168466ef4e3db4b49f026bd1bfa520dd6377e6,300,253),
   (0xeda0b7691f5c1d7312b702cce0da2168547891ed8f4fbbfd91aac593802a2100d8b3191460e0e26355bcad1c4a11567a7c7616ff2acc36bc765c285eb5d150c68a0f44298da12d41292bba98d46f4732c52625ab41da89dfce5bef6efbc1,302,252),
   (0x190d748de1e01cef8100604331c99b4ded5c077850615d05b03d38ba528632a1ae7b642c6c419316bb03479adc3610f884ba511eba3386c5266571ca58564172bc4e273bdc583f9bccdd312b35fbc8480884550f47e77b5cb4d1f59a39ad1,303,251),
   (0x29ca39e81e8ce1ec58f97f60a44f31bbbc1c5c2a42c2cd8f1767b45c73d29e701196ee913eb7f87f2a10bec3548549a985858f3540f81baeb4b409e962f34766a0c20c8eeb42bf457ba14dbf3f0bcd6e6b8233578a4298c04ca343f754f72,304,250),
   (0x44ef91a1bccf965c2c1884e045642bec6db2a2fcf1bb8a14fdff6ea8bc2fc2bfd429bd02fa5315efece74e0c17c67387757f08e6b587c1ac8973bfbf3754757007ee53c68345a788d24ddbcdc8da651625365237b8605a455d47563c861e4,305,249),
   (0xe0e91852ec773346f630d553f9b6f1299f67948c839068f284b9637e8395a060cc86996c354ab9169e7feaab711b34b99b7fe342b735bb9316dd42378d81b19a7513baf92294f9a42d9406ce27d0de4b7798a2abd02dbbe1b9374128ce2a,307,248),
   (0x16ad6ea5b56499aff817176cda51358289d8c3ca41d46973b0d0ddf436089ae31294aaeb6c810f46aace93527b529653e9e2f66ac0fa849bc7ccd9d0f5000b4be09146c1098fc966029d9c10001759643a5dbf570abde53008ce13b866e4a,308,247),
   (0x485c88387fd8f8915d2aceb2e58c2c815748cd5a5718eadb1af30dadbf2124dd27942851c3cacb01b902acd6e67205b494ceb54f19354f9b9093d3c5f45635c90b620952606690b3f79238711ec099a19b6e53506a7d4fde0166ecf8f08f,310,246),
   (0x722d1cdc731c7ca050fa6a364f25acf539ac583b6e623c0ef2d8e034536fcc42f2acff34f1e85af2b3fc161f8ea2a3e73a57625bff27aae6b8c7d6689554fce959efbe38566423d3ad886d5d47a59d53de240b00f2f4b814220a31e71e16,311,245),
   (0xb22bcf8c6f5d4e90d8644064aba3ea0c29d2e99323beadb1ad40f2ffa5b49c4b6db21bdbc90326e8a9b895f8cdf7bec4c55835476c7bcacd3d2927691c9104fd1ee40054857ba936dcb3086c2e20c17327a0709231d020e125147be357fa,312,244),
   (0x112faa8c245b7cd6b51660fa29b82f9e592d5f596c430e2eb4590b889a6941c313f720c8fbea4e37d6019d6bbdcb284955d505366880ed2e5713768aca0b5818e345c04712af9ff4dd32544d30f44a89b119120f1072c3c02784cd7d85d4c,313,243),
   (0x34775cd1aca9c46b4f0034219182d4df9ccf4525608caa151217cba3ead883ee446037de5886ffdb6e7e3a14d594b4f5ae2840827d683ce112873a6588cde35e182a963ecc282318cd664344658a7a6a8f90d026661b6af54723073ff4f4,315,242),
   (0x4f35149ec5ce31faa58c758a087f2d862809feb48c7ac5f78daad51a948d75368aea6a5a5cbaf96087745840592b6c73c668519a3f6cf149d199356cb43305779772c636941d75b004ef05e70ba601fc9325c93190679d0d771c5c936311,316,241),
   (0xec89f959eba5a84ea24ad8d238b99845d0b0eb9e139d01af86b500d189d7bb16a394d2abe778513dac3801666b4446d9b01c9550264d6b2604095dab0ecd6268d9e9663721ec6d6917f4aaefbab3c618b5a6d36139df9165045fb266c97,318,240),
   (0xaeaa81c8465e6ce12c352b66622582e6c0c6eaa2c7766115c78c4e22490c74062d86c4334d2e8edbab51e1b05379a2677b8eaea4b49c7dc9bf2701e5a776a693d9c18c10710f5f0dec22c5601555ccae99b73d2b1e8a030d656a1e394944,318,239),
   (0x3fc8fd65e40167a2ec0a5858ac25118711f45f8cd40bb00a9f2aff6d6003420590bb24d504d737279b48e5ecae056096f609e57af16b128d66f1e6168c12adad5534d4aec913f6c16fb9bdf2671387cee1a6ee021fdca237908bebd35bd,321,238),
   (0x5c285ee15103e1ba213d2fbbbd99334afdebadfb781def6973d5781763e3a09f2be4e03ef175ac62a89ffc2d8237a11d73bb77acea99784e4491ed3b3b75959efe9f083e2a901bea7274e16e223839859b30a300c5fd3a886e54e368431,322,237),
   (0x83b3a3912e07ab83edd7440e84f345dc2f20d1c85d9533358a937ccee4904222f234ace8781b93b862cad90facd8047bc308efb3e9f2f527d30f38eb9ce5185405604dfd0bce016f1d0f83e86d3eaa93594c6944bc8f5bbbf828f4ba551,323,236),
   (0xba2afa5e32e069f12fb4197fb19cf8228009dc356d881855894ba37580a63d760ee358961cb79c34394e866adf45a57f8471a1e153a3b53821c21d06b2d245f9e19a17a994c06beee3f03781b73d8d502e4bd53a36e91bc801deb23f422,324,235),
   (0x411352f35914187f6fcf153f2cf257e1967d875cc904d483b8ae22c245ff1ea0024060fa066e61682e8b368b711c8f71b222d8633076a196933c0713fb54331ec12b1efcfa7cfe65c0763a8af94c35d09712c07d3f06b8c420422cad79,327,234),
   (0x16802a54d9223d512d702dfb1d0ab8f3ca6cece807e8e5afe22c135c17e31ae71145fa8c0aa494230f1a8fc47f319710036847e72b2950549e0fcfb1e5b7dc9b45a94c1a520d65f7616d5ccc5464f5ff55eeaf5117bb2612d979f213c964,326,233),
   (0x3d909acd67098fa7719d78d9ee84b973f8af7cfe519aa5d4c83852d10fd259524be679a6ac574b77591b2bb3587ec36204faef4b820962c6cfc78050bc4e656be99ff22087752e48ddece67c85c49ccbe6e0c56ade4a3d5c7657efbb484,328,232),
   (0x14d413cb74bbc167c928f06bfb080dc5cc75a6ec1628ad631eedd2bfd24379090445b223a81fffb4606b4962c14eaf0b75eafa0a9461e8df016254ce781ae860ea10757b8019be4334676a08685b83df3770d825eabe7525cad24bbe92,331,231),
   (0x1be1bd5835040bd4a33565790f670154e873837bfaca834792653e16ee6e280bb52a53e125763320f4a06963dd641afd82f56bc5bff573d32042ae7abc2ed978b8589ab43aa32dcf0153c8501d8e130f47fa250daf4126f9eb92672071,332,230),
   (0x1275db6c69e3178de20c134517ec10b2f149c17a0ecc3aa5b5090695fdf32f8e1c7e24c3db3f8721f3bed143a88ec6fa07a06c2c531d2bf4ef56899ff32c5a7473ae1207fde761e03cc11fb0ae198c44f7aada543f47aab25ae7c08021d,332,229),
   (0x182e6e193547a18a673580afd18c2579be6bce1542e9b80bfe059ed4981b67da4332b0e142870367bb2f1005e19284e548974e1f5805a478d979e6de83937973e6311b4d9b1d4a58a476dab8d53099dc0c18b9515b5a022d838b3fcca54,333,228),
   (0x1f5581ce00514a3e84537abe330c2e39ba2918e15549a485a206f18d3dcb3f816490ee459b977e73395bac410cf7e0e3654c9dcb987284c6b75c9e90db0ee780b49d1127f3fc2fdb4a4e7fc0cd33d9bad7973f4d1d444f5d41231401ff4,334,227),
   (0x50549b5842d8f6cd3f165926abbb16bd207696a885a97d957e5958c27e2abd47283622cb29894bddd50562a88bd1255691b5da449e94f8640bdf234c772135f4c63ead527bd0b42b67eecfecc94111616983b379f5c67d1600f4baa7ee,336,226),
   (0x65dd0b564efa7705b3bfc7cc37af936e1d568450fdb0ed759846d6231d75a4bd793eef1da44ad5ad2a8cb4557e5f77d42be8f1760597169a229d61d935ec7a1bce68c4536bb06c164ffa63087c29a26dc140e8dae6d84201078d72cb66,337,225),
   (0xff8f8351a5d5dcb787d56d8cebc37b8d5edf60707c680957210e5a078f9f3859c9458b01afec7b70d5ec684490be3da1b4275fbdb5069141988739e16e93b29a21879153d7957b550ccf8c3c55636e67105d20593e04bedd91c05047f,339,224),
   (0x13d23cc9d9c126daba5569b1910b461f606f354ad64dfcbcd3627c1537a11e90eac79da0bd3c4c2a32c97418f89fcfa79be1c756c56dfe1337b652b287d03b49105305e8be44855a6f87087007710e995f709275de92533dac45e41dd2,340,223),
   (0x30aab3a81396f16a0676bd6111a92954fbad4b91a1ed0c0430812c25dae13e58e0a0d686335e22e2b684e78a38df5a8f8540fdec2e8c3c2ae68e32e8d7f7e9068ef0d216ee6b78b71e62910845324ed5da12b11cb2c20a0261e4d19d3,342,222),
   (0x7635b4c5c22c58721122bd798284b7a97b37f2b0493a9dc3b27885d46b519bf9ff057c6b67b57f5a293947b2673d6f55a1ca6fd83439d5c648b757419e41d4e9c45e2b8d2f8e0f2926e4499979759ac3cf45f00ad2ea9a30fc0b4e37,344,221),
   (0x8e0680bb1436242f19311ac95ec08112e859e995df7674525a0cba9b5bd4f531f8cfb3a2ac652e74590d68390bd90c571cecc6a167b9324d459b84811ed47bf73f728b0547afc991807c64e1964ff47eeb162d239f3dd42943f9e16e,345,220),
   (0xa8cfe9fb3560ef8726ba5cab9b84c8c516d0d39dc12c399f09074597bfae87681f7f36ecd5d2eeb47c78ae1304131933f6a6446c81424e128524848d8afe9f29b99cab7d0148c91c15f0397ccdd6ff8142368ce92c1f19e8d1bf5184,346,219),
   (0xc6810f7309afcd243359f957e1b34deb7659a6b6b1a14d55c2131b20284c94c0eb8ed9688dd0f01811638408eca285cfeae3a532c18fd64bf1c0930abd1d7fda6b4239b7715e896b2e33bfdadddbcdb5d912e7414ba3f8f89c5adec2,347,218),
   (0x1cdd8596c480a5a7aebeb3bea3c27f6be0daa4ac9d111033f0793863f5f0516ff2d8949205ac2238659a978ea4f9e05d8197810462080ae7e02f316334c7cea41f319f7e3a0c02a81cf1f782b98bcb72a4551b5f940d307d38d90b8c,349,217),
   (0x213875a6cea2bed417541db422e8f280a8b9519805d6d0d41c906a260d89d54d871fd3fa8e7e842c7f7dcace235eeb78165373bd448e7c2ae9d04903d30c7d480775292011c0d7b1da236236cfd182f955d15f5d326b6a8fbbfb2071,350,216),
   (0x12e989470d0f253e1f2e5340631a373772628423bd7405b48188ccb770ab7f3358353ea9cf05bef08ca3f9ce59103d7e7457282b356076058a5849cb62e6cd7977e76dcd04c6c71dca8406bc9199ac90ca5500ef7ae921f4dda2946cc,350,215),
   (0x2a9b51baae6b81aa72ecb28e0be1653703f7b6e3617b14251d429bcfb8d26785b77a1b442efe5b4b266d547d4cf882fb290457f255889c26dbb5056e59be844587213536b15b1e1a69d6fd43ac9e0e0b5bb995944424e76d462b42e4,352,214),
   (0x5ef67897f9d74d911ea6180590d72188f5f03b216104b1641b797c414b00b08268b070ccaff8d4d980cd470881865ce0f8597e013a444c0bff179137755b79924051d5811ca933d6b3ccb8b72c46524a3527df7bc3c80eee6148dd4,354,213),
   (0x68b2dd1490ce003bdb6b0e839b12b8ce9f63fd443247e04846ba41a70038eb179d0f2f2034a90f5cbf13db31d1678b34cdbba64c194a6112193aea226bbb103ae56e4e0eb9363bb5f085830b8b2bd421d467cd224454d9e6ade1695,355,212),
   (0x7233af470f3dadb624fa9827a71fbf9a373b342d484c6ac84df10639872de1f384a4c54e3d63e4fb690f620388a349c32e104fd64e30aae396a5a3bbc5408fd119a960926591b009343df7f3f8482381985a19736a39198e5cfb34d,356,211),
   (0x7b3d68384bcdeb4cc7dbfb45c5d642b17adbac6dd11b97d07bd44bb28e393d1e68d53c4ca2165cfbec7ac853942979e08a9053a0dc6c1dd76aa3207205adde72438613433d7afb9601d31dff8907c8d073eed60df4d39e6141f0ffc,357,210),
   (0x83937078078343e318b732eafb797e88c16ab8b9e85071741b15ddff76308221303d78e067a155d8a12375e0c01024579d0c4239f23616135bec263f6802e7be442dd2716d57cf6466f13c62bdc4f810f5926e71088f383d3f7bdec,358,209),
   (0x115f56c1e35db795467e430b83dc99e1ee505f801fc14f486175dfd584e210caeee2a3325aeca921064cb25144a78c61240a48971891cb9df7940d031e822db9e16a59aff2eabd03e5e590ff2003f504d1912f7888fe2872df21214,360,208),
   (0x244f1745a800154116380816b69c5414391caacdd6837655448ef588b540d92db0b4fea7ef4371d877ab47ea0cbf4092c9ea2714fadefbd9c9840e7aa56cc9e9465bc07edc6284c402631c69365bf9b8923c1fa75da384d1975dad,362,207),
   (0x258a17ec99a420a5aa9467b7f30fdeceaf1be3e3d79964885904b1b7199f35ff71595b3b03c64f40d8ade77438aab450836e5b59f5e39f3d534372964e9a0e7843d4b3fbecb716e13f325900ae7287652c3fa3ad12bbaca30952e2,363,206),
   (0x2665fc3375a03f9448e8310eef055fcd942070b7e73fdeeccaf083b290e63ec7f6b5d2c341856b12d59a9d99e23ae00f8f7e4746f0fca28a6e1cd69b4b641218739c0d65c982fbd1d64a024203ebff7faccc95a67eea55e5fe6542,364,205),
   (0x26dbddd87a71047909e7ba67e7ff5c073a5dea3997309c87be8776210060477e6d2542aea7b69e71d493916a55e1d6e3221e3351d109d0646ac837354d4d5c9e6cf6dc29918359d85ada3c774648ffc4fc717aa172cba3a487aa14,365,204),
   (0x4dcfff16bdc60d419556692a5b9e73a1088bd1bb08482eb9ba1f5c57e9dfc70a9a9d4cb25558d341bf36b29b7ff8dd438543b880550e6af30ded5cabccbdb30fcf517563aa4b82fcf2e043b260f2e47a22cf1a427b6d6a3eec58d,367,203),
   (0x9a27fd34a2113dbb739fb012c408a2477f93d704c2aebfb88ddc697f255752027aca44d649f28535af4005c9641a27d5f85e043f9f6b8498882c24ec66342f738ff5fa8f336d0d4f3cec066d1ea02ca8f98920cb3d9659b7d895,369,202),
   (0x4b89b720744e45f0273c9114c840ba37396cc33c323be83c4522151feac64fd044b8d9298230490afddb24e0a37a85aa5db56416c52607900bbf9c63a92eb03edbd2c7ad613d47fc67386a5307548454874774f90faee7fa59e0c,369,201),
   (0x927b2ae43f5e1636e28261e9712211173baa8ee402aca09df743ba4bcb58b5595add437eb6b1afdeb84bafe598e0dd71ef5389ada6e2cb8ab258c26bae32a7b3dbc8942712a8e9bb56191e894541db6abb10b61eeee29a9e5db4,371,200),
   (0x8c839fec0ba7c004d8f04b5fcbfc040eaff51a5564db3fb37d6104c40deabb885160cf2108798b9deba1fcdeeaab3d46cc8f1cdecfc168a79a5816dbbe92cfaf26eb10c10ee021c48abd9fab436c03c7fe5845b5c13cd1575a7e,372,199),
   (0x10ab5dcfb387e902a3de18daa15d3f266c0db0513a1d3277341a50ed5c98538d850482f1c4a5ae6592ef5b5ae79c6cb8da56a50efa21c9a9e67e8af91eb2f6350ea490acf80215a3255996f5d04931e77e56afb5efa6b103d3a4,374,198),
   (0xfa6d3a3e1c85a5e852a2136b3db8d3450d20e715297ac79013bc2f2ad75c38be1b69906546aac82be803564f9c4eef21e8718b380a4e18d87335f3b8d3b84034125e9db6bad37960ba3ecc06d347dd997a97d06ee3bd0287e8c,375,197),
   (0xe8a203ad41f4334f097fb6a33eccb576efc4d8c36e704ddd0cd433fa13d89f67ddbc1dd5316c7b54dfc80af4425114772d02fa0354abdf8483c7030660863fa894bdad6fa43df2e4e9e9628fbdf043df3c15578b666ed40440a,376,196),
   (0xd5cd238e56574b012fa8f6652d09ef0dfb8be3d5f9b2c23b8fa2d71c9f2a3ef97518d28e2d7fbd26673fc17ab1b5479ed2b845982617bb59b98d5bb81cb3ffe1492e605747079335ee8a82f744d86f064011822854574705764,377,195),
   (0x184cd0883cc80a21225bc8e7ff5e4479c9a9cf79ea64ac7d275dbc185c65c7d3a02cf847094457d3c814ff92a926fefeb5b0f808097b108d51d7d83673ce09ebc4e18152c5f520caae6449f80ffcd6a1ee29666b5651b36bd43,379,194),
   (0x15dc088958c30cce20cce2a48ec23a7dcfffe54018eda96688612ed3158f67a10ca4ecab83df3f22d0e5ab97f8d7e1fe728dc1bfabc010493e83c916380f9286910ccdf6da390c24644e1071468a0bbe0ea3cb6689fd4db5955,380,193),
   (0x137453bd1fdaa13dc55deb14dd08dd43befb03c3ad229bec29ed95827d442362c46f63a2513837365f8c2f7625bbe51278384fe2111a0f7bf175851a49ae1d794f4851d924efc38bfae049161c0276b7d8bb41383649c0c9f9c,381,192),
   (0x22422c6008cb2d295aac2b81eea3e52dfb56d549749ebf90a1866d5cb7ccfe92732d2bcb5f8f468caecadcd702537a6d204f5c82e98ff6efe8219ead069436262f7e672099bf29d32e2942046d456049798c10282d877b69ae,383,191),
   (0x1dd79368b509d41c4f3d1628cc86e94b1a2e17f73bbbbc5ba9f95d9cd4df36b4b4992743fa66938686127e8cdbae97de22f6b79c7a286724aa12e4a9d013ca0f76654bd54409a7a8182b301e77f07a60008cf6cc27d8bb11d2,384,190),
   (0x19b7aec7c0593bb1973ea4e7779bfc7c280222abb800ba82d5c647d319fe3d3d7969103c32e1b986c4f1b14f3a34982879d35edaa2ae5fe248732f9ce72d469b960b3ecee4fd56253c9e36c446f9a6a74dc284b0db1f4b674c,385,189),
   (0x57b480a0116de867ed9120ce23a8c0520631526fcb4c47cbb98c415e7410aa5fe71f118a2070359673fe2aeba4e1b611b4cf7f6033e5ece6be5ace06d0c852ea00341e0f6bd8f04d647d4c3f0d8943a4c6eaee001d384e96,388,188),
   (0x24fd00f38c36254e1500ff36ee3f44e8a0e085f62e8e31835365a7b038b0843c802a3e4fcf105aa0ccdf4a9869b4020da90b42a080be9e3f7e086f27644b6bba6728240f9dd97493331c0373d298f6c01aad306b26545c975,388,187),
   (0x1edd6999378fce0f48ba220612f320c1406dab99fcc86107c22e4600f4ebb218d62f2064299e09a1f33057a235f561299319a4ae6e89943016534b0cd1eb86c00f53cff8e2adea48e8a43754756ac90c46867cd923a0bfad4,389,186),
   (0x32f592a98287aa2bf15287d499335d151cc1ba0d012ec390bbfefce647d8da66562fa023e033a678f987997a4f8284ac8eb4851a40adcd8a25258a902a87851ee270ca0406682e9fac889d57bea1ae30202dc2faa349b7a6,391,185),
   (0x533c2ee1144b910a880cb5878779b23d941971b70fca34cc25c0d7d287f9782009cf80ee2563f40a32ce55359628fb05ada5bd916c24b1eed6f94491cff3af22e4743c9885666478069b44b52a51ee20a71dc76ea03c1ab,393,184),
   (0x219fc7ebaecccbcfb5aea35d0450bd346e03bd8beb6b313373a8d58e412b469c5806b0da64b9407e271a92336b0cde900eb633b052ec64346d6801aba652c1790304a7aa05854a7bcaffa3dad4bf265a76b21b5de9ba39de,393,183),
   (0x35bfdbc5042ced6b7e037e7ea38b9d07f5c2c68d0b9d2b9034ee475941a6943d80cbb61bfe76172ad7c94c2fcbafcfa9b1ee43ed58fabc7b7da7b0e7d5e7e7d1624da6bcb6c877c2dba09164d9b3afdd9577e3bd36bce46,395,182),
   (0x2a7fcd4abf518e40d17530b03e3ff8fda8eb9c07b081435e21c57e15602904aa3c18b0743fdbab44bbcc60a18859beca73171072604ab6347b7139d9dd4c97e605d2948fe6b450485828bcf321e953a704132dc1d7ec69c,396,181),
   (0x427c5810e9c8b630f4600f4ffa91c992fd227eac2d6f01fccc22a20aec23574f94c12b471eb18bd1ae5ff1dc51d0aae7ef283123f500b52cec7299bf42b5b8a7e90cb0023bc4b6f8339ad6801ddb8016d22bfe9499d831,398,180),
   (0x19b917b2207080ab281feaaa69ab3a634270cd6415d8696c128a5d009c5732dac0b332f364b0756693c9c2fe79cb35ba25940a1c47e27718118b8cdb897869747f85099707d0d2a1891bb7d21388dbf34a69c252f19c194,398,179),
   (0x2761513f0326b18448ccce23c08584a14de34514ef6b5bd19d64b91c66803640c56223c033a21994b4cb3f4e5af5ff5369fd3703d97e828655e74ff9d8cfbf38999b17539d7b389ae49ff39d5d879b5d12663f07869772,400,178),
   (0x1dd1c95da96af5511e493313d4fc6a795d9ab1a41319d3313e15210988fcff1e2364587b33171b54884cc9f063ad2606ee9e0e96290ec59b69ec30f0b34ea0633c3a37915a1c94bd55b483cd3bd1b852d86111a765a976,401,177),
   (0x5958967dadf793554bf5393bd5a1e1193e56d56ccef634a4f1687a6484fa5cbecf51e076abaf72cd95224af22418d4d6a7e74b0e006f2c9fcba7caa394db668f0081c809eaa88137e649b85c56495068e1fa9d030e92,404,176),
   (0x2119fecd8feedd93e3003236bafee26653831f17792a376832e0050fe8956ff53d7e16a66fe670d8322779cc8dc7d3d389c7ea5db6b47f255e2370a6c89d0be7508b7bcce8f69a8c84aac124eff44b4c1eb08a48a6b52,404,175),
   (0x18432c18c61f6c1f2df10b4091b9a49f4a412ad6ba69f97736aef3ca4bad2d65868b5866db2b4b8ed4ae89d9f43eabcb4b32f3248b4d49bfd03b937238f27fcf3f790892eda1dbeb5d85bb828db1843952741a3aed04c,405,174),
   (0x11975a5a9b995f14096d808dbd7f63ed1dc03671795bfa11c47e82c640cd419f883dbc4fd5c12120ef51ff92d490fc4313a84b7a36b247146bba1adb9d25efc4c8ea62e887bc3ec0239db9a07ef64cf22d0f8f2fc84a4,406,173),
   (0x193b839da35df1c873975a061e80203ad570be1d689800139871c5d9bb57a23dbbd2e092e29ae9f0e23ea7cda2a58ec4b734642b708cd2109b42e3395fd383ffafe5c239c1bcb39c1bbb1249ac6576b6f6b5eb339b3a,408,172),
   (0x11e6779a08493e8ef98e4c3c50bfe7d74bdaa593f05368af75175f9687434776274d43d0f9f5f8501952402f33ea74bac291e93b39c6d647426b0c3ac93819d76421716da54e553de55e9533d91e87ec816ca1b443f4,409,171),
   (0x191f25c8870728d2136558778114fb7dddc2ad4c74d9a8e4ef21c0bf5b77435baf31536dcdb237f169b41ed87d813f2af6471d2a005d90f5459f2442386aed027bc142a654568c40f25c0e51c1db97547de3708225a,411,170),
   (0x116fc2d33e4684ae40860e5088268f53fb209818f2cc8ee64249b66b0fe5262eae3f71444ff46dd2963074e1f2250e10296558174ad93ba1dd551530a59ba4b84d8754d1002ccecffc58c4a180b7764a1f4bac0564b,412,169),
   (0xbf88123e0e7b1f6b732b1b31b47ec010d22a72eaafd06c9e8a3c8b051a356c92f53f6fec6a53b4db6b9fcce01555ede45a13d943f282a42d421176c5bc1702fa85e368ce257dd107c84dad8761e58e1800f075be54,413,168),
   (0x1041e1b01a0564e0879cff775f34ca8f0faf230e51d7c7da343324c6f0901d2de201c525650a154d4544a2c112d3abab80ddfd41c56fd5a844cc52860fdf707588d78b1f4fc35c52ba2bf5e309aa06e43a19d051bd,415,167),
   (0xaeb42dd325c377459291d7bca1cb923a6f0ed1ce35d5df833d5a759d3ad7294f2a39ad5512d0b25c3ea7317b7bf99599df4c686147ba64f9f52f5cfcbb1bf19d00cdfe18a30ed5cd2a046cd24f011a237b4b5c7c2,416,166),
   (0xe81bc9144cf06784269f16d60209d4c9b0d7039721e5665f88c7a892ccf9b0c6a009dd046397129443925364e11745d7ba47249f5f5da6b26bb5cb940bbee19f7980a112fcc58ba178fdf153cbf333bb743f51fc,418,165),
   (0x987fdfcfcba5c6e3546c28f00ca7cce2b39bffc835930830b8aecb4aed9ea31034049a1df7e9b065071e1ee3948d950b43aa0490717c312bdf967a94c2448db171321f1ce56a131b5ef9c922528ace6ac2fd5375,419,164),
   (0x63189cdc1571b03653fab7b9745cee2f10f678cff157b129862b336cf732aec72b1ec2c916f63a821e6a770f210a7adf36cbfc5edbbd6b7e31d7a6e38140e920595e9f3f37707e8a0c536db726bb052d5c42d584,420,163),
   (0x7f5f8bbcfdfbe206fd17fe0ed8b42cf7935d546f3aa0f710ffdb6468fd22f643ad2a576a720cc42cce003e0cc8bfe2bd2d393729c469f541944b4cbbc341fb951f4823bd459beb5059afb44e1b733fcf67e96e3,422,162),
   (0x50f5795c891d1d4aac13f2fa17ce43b18f0bdd795f49de9e21325cd165ff2006a9ef711a6efc123096e80f8fc4bcec67f3394eb8aef389332746a37d9b2bb9440f7a21c4ffb52ee8977108093422da5c8ba2091,423,161),
   (0x32e3fd702ff5ecc05c05aa1303f6e0425ca72f5caf8bd143736635102102783f103464274aa144b7e117729854933ddaff52534777e8c3821e8f771ff21c8b5bb4016ea4c9e7b1107c59a54d2ee3651d4c21046,424,160),
   (0x7e8bc521e351ac0ef6603b7ba253a0285967bcf5a19cc54a48f910b1e40ae9d3854ca7387f9bcbdd5c82e6b42e547751031fd41b1be115c7c879fac11c7aee5ab2f8b33e5374e24504d5228f7df4f52a4720e,427,159),
   (0x26e62433d89cd643920c937fec8d7b1eef116e48bbe3a331d0f84fe15a85da00604b8e63c39bd0256614127160685afb9db7688a20f0aaf58ed66e208d57c6d2b2878e4b6010a13b4660ab252fdd3ef9e3425f,427,158),
   (0x17a6385b81ddd9139f707333f07ae1ece68297ad3e545b875c67b493bcfab6e3b402c6001d70689fc941a5501b95c4c2bc5b71061baa2460bae0411671f576e13efa0e61b4aaa5f2739305ec4907984ca12033,428,157),
   (0xe37e4bba1903f3d258ab6daf739428399fc01962bfac48b843ebf0e287b96b3f4a069d29f33d3955f3527705848a9f6356303bcc7843c883d00a6cabb4273223168012b92278f0124940e83706b01b88eb274,429,156),
   (0x10e80713c8a0ba6bbd877bec5d4d4c4302ce6ed8c3836ca07d1566b00b8e5f7a440ed940c423f834b1aa327214ea295f6a705c1726798da76cdd13c3c9401cdbd7983f0701a42ceeb6593d5030d7a5998aa8e,431,155),
   (0x9f070d624f85c4d3f16cfe0805daf28cc45abee74d639e11301167dcc633b9db72dcf44b200c3b5d509600b9c7febdae499f7d578dd959f20901472f456ab5e3fd4ddf435646ccd93d5d9ba56c6cd8f29e62,432,154),
   (0x5c7293411e504d039feb55214fb6f1a0069260ac6767aa1ce8cda78b626c28a0b5047141f7f09a2e553a9ead3e06d591bfaed5a27f47bd841bfff9231f9a95073046c2b7bf406e8ab5470fb53a69e7475184,433,153),
   (0x6a4822f43ec85b254df5b2e1bb39fd0818e75539913f80cf75eb17a9277b6a46ca145e307e5b6c51ecdef2e649680725995ea7990678a8141a81354af46c477f1dbba8ade4904addc3daa9506391ed24244,435,152),
   (0x3c685a3451f3ef2226e74b9f9ba04718e9ce878dcac6c9ade9a9e90b8ebf4c9198e0ae6012198962c84cee06ab2e8bd3eb197e1d66ef49262acdcbd2ec7675a2ad431230c7066d11f59ab98d6a1849fd9d1,436,151),
   (0x87caacca42032ac4e87f5981dd029f19ef9788b2c50d715c0ebb025a6a08242b8fa11f5237687232f843223ff28e210aa2c4f57230860f4f8a6dd07c999b94438b1b79ef30c3d9e3209de7c2a531b0634,439,150),
   (0x25b9e192cb8354e63740b0b80d8388d70a3086d4947913c2546b2770d958026b54d52df54edb06f90f4ab71fb6b79eef9e4fe77ee0fed981209e8a813ffb6fd1b7c449e0c0d1cf1076e1650570896571e6,439,149),
   (0x14b9bdec10dbf34c24d955c115ab1d9caced950e2e7799ae12c85c432e283e285b96ff3fec3de61e85c477a27029b0dfa99c06780c828f0d20d311cb5b703ae4130efe36c83c205e7906a1e095a383df3e,440,148),
   (0xb41cd344494a046b4a4cf4e1b7d161dbc9951795d01b93707c3a4a80d934a9386b5100dd37fb299cd7d532507010e638d762f5a58ce6f6c77c7bae848a666a8d721e5ed9a3ddc5bfc5504f79e86c36bd4,441,147),
   (0x182de5f8484b01a854fa45b38c7d7533d7b2e2a49e8eb1267156362fa786d0e36cc49e5bed0c1084453b3b7e12d92a4266151e57c4081c58950e7020c078d74c80d184a8a5d8772d19905a2ae8cec065,444,146),
   (0x66b044051ffaaeddf3614cf74ae46c8eca768fe79fb09a3112db02b2f93d9c62516f2a853357ac1c69a4b44fdc820d71ca22a5f66fc39e9a72719d2fc08b9bf8b48cd3063e0b637487c14f36bdd0500a,444,145),
   (0x35e46c94dcc61d94f524262366099a1d40b0d9ec38f84103f258eb184810552c729a050cd1bf70bd00180668944f0401190a798298ae838a124893a17a63a3292ac2e1a61a60994a4f34a6f551c7f534,445,144),
   (0x37eb6c2cdc51a2d1368ed430e837b47677790bd29f791afd1fcbf36f6e50b3d4bbece88e1bc9434c20d6a20f6f5b15133281c239fcdfbd4fd48cc1c0a093ba3a6cbca9f9674828dfe5b197abfe17334,447,143),
   (0x395b8f9ef3e49690752d78b1aaea4a22d784b469fcd1c0931b93074bb6893e0feed81050a4501f3e044eb2b57cfab183647b2fc7727e13f1b8b26fb89d41851fa0c95448b27818bf12d9b90ceb2d91,449,142),
   (0xe89fbbfbe2c263c63349c3c5ee8602732aee1ddb55a48251c21348dda5bde57b35ac01ebd3e67cee63bd540b93a274b668fa383084fe36b94995e535ac9a39251740d061f66b096c3daaf8bb9fe70c,449,141),
   (0xe9242b1df3ed1290b539e0260babdeb74b824dc89f111b29f7528a88da074e6adaf374d63259b73262aacbaabc5df91fb264fd2ff65bb541af11c8502ffa6729e310b5f074c9c49796b7e285a64ed,451,140),
   (0x737a7fc6afd63e66d9ed0fefd5620052697db27497fc3bd8b3e580fe320218a668bcc70ff4d2eec252ad003da41c7330bc5d73c5ad1f64c20b8f8fc68fb3eed8aa52d4c97a05dd9b991a4ae545844,452,139),
   (0x3888e6e2f83343c663e23a059ee4a46109668d5ce84d37a49fcb05d833c9f0ecfcda76ef8d5b083152b22980a142cac3dbcd89856f078cd3c03f626ca1c128af77c3a290f4e85555cf597d0b4f6ac,453,138),
   (0x36b61b4e00a746809b5f97cd8182ea90e0cdf5d60fbb612468aa92ddacba7e5a3f6ad6e6c548476fd439b83b1fd8019635e20341ddfa41604e62f6f35d3ba000f109b8e68e1bff165ccd5f751b1c,455,137),
   (0x1a2a1783aa22d770ee38315ae22383a44ea229835ea2a9878c16f777d518aaf6a1f6af84c87404e228799b1766a8dd816a38a00c4a990fd4f9bab78fd5d815bebb5526f951f9e2e32bc57b4cbaac,456,136),
   (0xc5db519a06c157bc89485bdadbe7b52706136e99f2a308dd4f532d7c4c1ba472c69725ca65b42bf5bc8efbacf0a65da3152606c387588972d9be5c7a78e58a10f574f690de355edae1f3bd12546,457,135),
   (0x171a87a78708b7dd9801eb30a235a16bf3ea8c27e439e7116ba8dc35dc725bf02cbc2e20142f5836caf49d69444cbc394f7937ce637759647b55ff2593e219da6dac34d4bf26b47b8d3a63018a,460,134),
   (0x55500339faa00d0bd724c259e79681709031229b6b53b4c0a5f804d24f7c3601588abcc1e06c3fe594462724389fda5b12912fb0b8895b27c17c94b9e8ba9691b89fd0597727a23079ef2c3186,460,133),
   (0x26e9a956ff10e2df5d4de022466dc223f75c1638eb35b4bcb22c580f250996ec284fead329264a7efc61184973c2680576c2644582c0b10312e810b6e5b76451680b350f5ebfd83b4e885e0524,461,132),
   (0x1189d38ade06b0fb48a6b2a1253059a08b92ff80bf2c22e5b481dcc17af519c5974c048a936f250b6350c50930ffc9d257e0bd3c306ece40de72dd32702b6c7218f999ace5c11b2b43da6771cc,462,131),
   (0xf9f10871cc74c73dd07be4cfcebbdafb15041bd0c35690b783cc32f1e5d4e0c1cb781e17622c8cfdd74b45be3e1d9df8d999bd89fcc9fe14c6e89fdbb111b63a8f81e96b534c0ce9caf1e7ac,464,130),
   (0xdbf69be194a31db144b998466e6fbe430c95ceea74362409f059d5881c9fe02ecb186a454fd3b1e22e0c648e0e00bf2055be1ef7700ee50240d7cc40dbed7a7867104da4b2fdbe68ab789f7,466,129),
   (0x5fa16911a1a1d146cac98397fd4f3c6debc23c823ba77bc01d3d57dbf521a624f7797c8cdfe6ec6d5bd0a05da00a96928ca9e88b5f69dfeef86c1c719eda6f088b9e47da98ecff9b32db7f7,467,128),
   (0x29137445fb168181d299dff35b5cd9bb1ab348d0de7fd3b8948df5d0bcb82945305ef646dc1872fc0b4f1ca904331ca1864672aaa82198e5c70d8fe9106a36f483b9c3fef4776e768e5ed23,468,127),
   (0x116e2a30b4d76b6df8e5a9ac3043b2294ef43742a3863aeaaf54d7453642d7feb0b85a759827ecab5d463573d6c63a419d78636ee4d315d56833ebe9ed13ac715e7ee409c0cd04a55629f34,469,126),
   (0x74e8cc3aa08a273d794a8fd8b471aa005958fa5132d153d5ebad14519a6a27d1ac1d17969eb2aadfb9561d076cca6e97c501965ebc707896491528924adfbe038515f4ee2e299182c23a3c,470,125),
   (0x60d346008c2272d9a0b0720c8a2297e34cb4852ffd80c949d037a2bfdcdb0d007842e01fe64771143a1183c715c26fd29a93743678c3cd0ce7d26fa7b9018617c3734327295996c9b3bbe,472,124),
   (0x279b30d8e4eefceff1bfad18e2793f2637fbe840bb00fcc2ed75ca08ff96841b5ed1f7162eb6b6c779f99177643dc4be98b75b587432f98c5db3f6868557521fb466fd3b5cfba8c3b0d3e,473,123),
   (0x20012a01550731a5ed4cf05f342bf257e06c5326cbf142199615242f94e4500acb11bfa667c0abd0a69661081f6d71f8adc001810f5bf1a16117465030ecde44965eaaf0d1fb0fea397f,475,122),
   (0xcc594ccea9355be3dfe5c9680bac2749603effc8fa3cbee140ea1904b178c9bf949fd3c684fe4e1fb86727f73c903b3ada36b0244519745489bc4ba712bbf582072b5725d8ee3c4c152,476,121),
   (0x508a48e551b4a35ff177300d05f8373c997dd292a50cc038c42d318fdebf81f3284844aed3cc1c7fc711e99a764165fb0091fcafa577037e0010824abd2a64089fcbded9a577c172f74,477,120),
   (0x1f597703acf2e366a618edba2713a3c059c4cc78e49bb98a5db0258923681136a70e5eceee7e4cc5ea32bf2a9376daecbe5de9340fdcc43ea38bacc288fb974c420411101d3d31c44e4,478,119),
   (0x30339fab78125877d9437b864ef46c24a8ccd7b9216d500cac61908e47c6588c89560919eee024308fbfeb4f108ac5cfae2a457c3a8bdb597e8d8dfc79e499796834c591b950b0749,481,118),
   (0x925ee323afc91de6d949a6d024a90d3ebe2680bebafe21b65d258c509ad202b6a0fc636eed65d49d2f5cc0342882d9c76ae07098c525ac3e393711e721f85c46dbb8e747d2fce635c,481,117),
   (0x6db8bbaf0b9baf41c34bc7f7f14ee119775243b2a553e0b9cae7b78147e0ad22e48db56e9b82743bf1d3bab012102c19980be41d04c33a13a8859858cffbeb73d372d1e41b30e79c,483,116),
   (0x289aee977c75ab4c6222ad854a086e66a484131e1b01d9eee73e8625165db13e0b022193fcc1b645bb9f59a7b1e55ce4840e36803110f06f8991d667f31af816c3385fdb87acd317,484,115),
   (0x1dac3680d62d988998ed12e1ed952b269b1cfcbc16e7402878f74861cb83a0c89a8699bfa2c37c9149a3918c12419442873d8913eefd0c61b5e3328af690dd1fd1b05e9cf938caf,486,114),
   (0xab423b812cba14e70c89037bb3883313d85be9baba7b09da7c49b1c1c43bc4968e46dcbf5bf38b30bbeccc9c7684e984a8bd0f26e6edc3c2be76ec93dfadcaba3c43b6c70565bb,487,113),
   (0x3cfc79ddc0874cf117351ebfef68e3520eebd3dd0b8be35b8a57e8274fa9e7ec4d706b4ee73c0c9c0d0348fa199b41fb0f5898f0f8b3e548e3efbd78b0861fa0da896dcfb29ba2,488,112),
   (0x15702affd168ac55857cb409cb065ce6554f7c8f10e9da76987b70453892c12fb4d4897064aee4c23f1f1a55aca290dd6e33ccf5edd2224da310e509768970bfee2bc39fb97164,489,111),
   (0xee0918fe87453a6a7f565b458ce5979f908dd6f7d0a3af2b8eb7fb6d0269ff70d1c70bf23c9fbabfabe94fcdee792f49919828f68272c60876014c87afa92c047a6dde7ab7a5,491,110),
   (0x51853d2ccef0c0f4a8a4b9c43d6b3a9f24f1edc6edfa4af182699c0e97a256ecc721d60d21f4d57c3f770112724f5b30c2145fc9df8bac1922683cfdf82c005f41885f02a91f,492,109),
   (0x1b8dcbf76693d7c85f109c4d18533a610f640b23fcde8d049fbf7b62b8a32dc40645c3a4e6c4033772d154341840011dc84002c402c89d0dee7f3e54c3433362c4f09cae3cbc,493,108),
   (0x930e3252978b86fd62ddcc571dd2eb44ab8fcc7b2de8fd671de1047ba4ed45a12b4ef93cad581ea5f0cb99cbfc3f119411a142ac4e1331119ccee0f5d462bd264e9d0b2c21c,494,107),
   (0x60cf6591e85a480e97d0201b480fca3c0e1deb4bb6f2540aea07faee90d8a72ed46836d08b3500c4e9fc8b8470e177c7ac45d3d225f976f5330887bbe9accf1fef063e17fa,496,106),
   (0x1f718a71061e30ddd14d4371bde7d718e636c0d3c96fead191bfdd9a28c2e682b0c3672ab8ad9d8ea489f24eec71493f4a10aebf1f4c547e140728816b4dad009610a8f06c,497,105),
   (0x284e595224495d7a963b25d195537c9eeb44967489339141031dc11f2f1a38a6bc455fdf4ec7e6d7aeaf47674b08120e72fea14be8cf3b84f9d93fc9b5db6022be110e97,500,104),
   (0x65f2826c9e34a91858cb4751c2742697c4764c20816adc3e53f1b532b23bddaa0380c2d35709945287871c4c223d85e596e3b8b1a895d8dda1a34e8d899d6d84a83839b3,500,103),
   (0x1fcc300c0951cdb515e810ce2c427d4497cc38a081bcc05a68157c506e4acebd5b984f3fab6679effaa7c38d73d1294308385cbee28549657a3972d18a3bf48e8eeb6b64,501,102),
   (0x139103f478f86788c3fc3c4d13a946d6a759a7cbd2ff9017b8b767894495060271a16f880ddbf739bd5d8205c0293fa8b44413be47fbd7c4ddc0c7353d053680cc6c141,503,101),
   (0x5f01bfbcf1d7f02d5d656952f46d79f6e5c78bd2435fca946e196f89e2e4cf897d6f0cd7e7d54f44e7ff07f80b0f19abc01dff3814aeaff6b59ace3ba24f91cef0978a,504,100),
   (0x1c6fbec05c67b5103e1524d1ca5259ae62dc2b1ac2ccd1d75cfe1f8c38e86e7ba20e5b3f1b338c3ebefb063e19f6f4c7691fab902e76eb52f15070ba490346f5e57236,505,99),
   (0x10c9a3ea95b7aa501558e9c3b115c83982e9564ee4cec42b7b0db3b2c92cd667e02a9356bd94a7c1ca1b320a8e97b8c2c1b55dd010fe19b6406d0ce8574e84832a8d7,507,98),
   (0x4e2f2a81c0e36bc4b09eae617a241018737d91468a3630a2334398c050ac8a3ca08418677da1f9254c939d495027ed22d3a0b38f2915011c5d10ff35b218890bc646,508,97),
   (0x16708aeac688d5bb431e1309895b6cdc37ed9a4dd8986c79869d8babe7a134683c201744a90db1624e0db5107b81a6899a3b373054ca2ef57e1882db7084904bed6c,509,96),
   (0x6598c424ef2e461ce4d67e1e3296cfff767185d1b26087b5351c1a1980659bfda4eeb525592e47ba3084d1981959eb1c663f9339da0a4ebb246d96538789cf4ff2c,510,95),
   (0x38af28c48ad313211ce5bb34b2e5e92e51cc396e15a36e863e5a8507f6abb33101f1bd705d973b893e99e0229c7365b409f28a751d10149e6d8abf493c7cb91fa4,512,94),
   (0x1f2ce4eb3c7a5fa5caf463d44ecbfe009d1a6024ee048dffd7d6e0f64952994f55ce9d0954dea35e74616f30b825f891cb281083462b3e564a5d19d7b09ea195d,514,93),
   (0x10e6650610bea344922389ecf065fa74fd4f967e669e30d5f4f34c2e5163cac7952b18eb8b4120fb4edb7ab11338e188c0c51b83f0487952b047307586b44237,516,92),
   (0x241dc3cc18bc292f8326725714664550e5d55360c46fbca2b60e1666555923b9ce885a35cdaccba3bb29a5ff187a33c701e274fd0dbbc9e4bf01d7e531841de9,516,91),
   (0x1303dafab5501af4528e2249880b4ba15bba7d83409df9bcd2466ca3db920d2867ee511e678e1e93f8acd4bfc39e3a606176a05c9fd0f926895b38efc1fc545,518,90),
   (0x4eeafb1630ecfa76ccb9fabcb032d2a258231f5cd96ee91fb2b98c448fa54a1dd09c8b2c1b12d68b3aac478bd7a104fddf20d6fc55b956eb0deaecba690591,519,89),
   (0x142b364c164af29793e2b1bffa511c5dab3ba2d96e7f4c852c5899d67becd2c4c11aa8cec5b1b52c096525c876a848d84a75128e5f8ee736b2f02ff3468f1e,520,88),
   (0x513f0ff8ac3e13a27912abebb932306abcadf48eea699e52b086cba16b02f6281080138b7462fed2faf14a008da3397c5be921f1dcc3e34ba740b10f4869e,521,87),
   (0x284c66cdcceb18ce35024f6df077704f1f53db25b68718a1157bd069189566de58fa7282a8fde292c214d180eda5971e5efb1eec1ccc16fd42a93d2c3c7a,523,86),
   (0x9d7e6c10f4799c881c6dd37bd721f4354aba03d7c32ea280b51d649d7896eb3e0edc89cdb8655c9a8b42a9f88f2530622eeaf7773ca8f292f94f8fb3705,524,85),
   (0x4bc52d1e8d53053a4d342ec13a6ed5e7d68d67ac78439324129be91b685e3aa60374d7985267acce8889729cc3bbb0238c61bc4913d17c46a3a5410ab6,526,84),
   (0x8f9435759ed45bf763d08d1364da103f32707702028823b9386416aabe0ee01e6d8f64a1d3fc472f8186bbba7206fb397865131ec0276cfc69786e0f04,526,83),
   (0x42f7c4e9bb51be78b52245bb7052df2bfab4e2f5e11b59b5418c57ab30d49517b50ea737aa34cb1407c49e35fc15179ede479a50aa0f456ea26ec5924,528,82),
   (0xf5fdd2457c5599a0c890a183eb63f90b64a70507762b8f77c333e9313fff8843d70adf41dc4babaef108def221710249da0878a526cd3e28bdbd905e,529,81),
   (0x6f2d553cd1e3966b90749d22f5da4df972b602a83caf0cad395213dec37b2a01779c843290b4b94bacda5b3a391a62d3cc90d912c1cc5a979190a9e,531,80),
   (0x18b9da6b29d966593c097c144fd9064785b8b4984cdf59c3c9af2e0889e44887c4713642927ee9275f319b141ccec17daf975c79b6d47fb2c8bc77d,532,79),
   (0xad29c3c56f56359c89567b394297f816a7e5922fe6beeae4d4bd7cd26ca0c3ec0dac9f1f0616d992a01942594deaf35eea926dd270e20bbd32f13,534,78),
   (0x12a4c17e8bf6ce25e1dba56cafccf6aa4071eb0d75ce351d40cb89a2b5f1de5136cd2b17269d01fc316743f6abcbb40a57abef8feee308964e8a4c,534,77),
   (0xfcc19839f174a93518d612091c9235ec05ea158f164a6c4ebcab0c3866691370a570d75dba466e92bec50769ae98fa67ab6abb60efa179512e6,537,76),
   (0x34aa20d1314fad569a6eb3d1b987925e87d2dd4f717a42dc10cd3e3c4dfda847aa0acb73df5b9d56cdde9678bc7ade5926ad2704ee02605a92e,538,75),
   (0xacab0f6346d867bd322d57cfe7b52f7ec516bfe47280d12edfdb14f7de0004d1a9252e300f9bed26802373bce262601e4d243d147d21c3a625,539,74),
   (0x22caa941be4cc9a8446208b0f3ab3d72f4e97fdf70f79a08a4c3c2ca66a812dceafda80855d3df101d0bd00cf78416cc67f8c72b470ee744b7,540,73),
   (0x6e464f61e836cb14cf34148345cc3ff77c7850e27f894d585295229d10dac1ea94cdaf2df5af3434ea312b98cc08632af96de84c6a4ae5ae4,541,72),
   (0x55e4d1de269b087680d0d59201a29ed0681673de5b469a5897ab969a90610da725f286e36080235116eccf7dc49bd6ba6f4acccf73e30d4,544,71),
   (0x8381ce3bb7486000ae37433487f096a87f29fdd6c508df847d14360841bdeaebbb2ee845e7750b38624c236fdfd80b787401a42d2e6846e,544,70),
   (0x3176396b1a14a2f33becab51f98693aa65a7750b58541f4b9f7d8d12e7946d5d7ea4b9a6f9dd2797bf2482fe89b92024aab0d11eec7ecf,546,69),
   (0x92375cc4bcdfe609ceeaa44a17c33c293ea6958199028779f21f45cfa0a6a81f0ea054c832c1387b774d4adbb71ae9e8efa32ffc28b04,547,68),
   (0x1a8932cd12b2d356ab8c6ec7c28b495a7122e2229f79710c6b08b1d383209129a64ccb1e4ede8d3ed50a4aaef9c019544f43b6532f6f9,548,67),
   (0x9758a84763741681e077733bdb2b9b60edf89d2ba1e0287fb73f97c03db6431a7deecc19bf51da5b624f08ab1ce2d66305e589c87a3,550,66),
   (0x1a7c7f1a047dfd3527987e4d2a8ae40630b031e9e8913145fc2736b345a9658eb4ec199287b4a844e3c99eb0b7bf4ef34b44d79ccec,551,65),
   (0x919c62afa1e88b167c32d85f7b83fb3ad6b4b9110eb9d94799b0b292828ff618b431b8794f54d1ee3ce5ba2a8fe1b11055c5fbe77,553,64),
   (0x188d736eccbe30d2221e443fd971281beb6943d1a240db9592c3cb83d63244fe55e90764c552a53d0cd21ac8a8c2e29f3b66285be,554,63),
   (0x40ffa56c8af92c092d4d97e379806800170ceaad9d7c4d2ae69be93708ac7649a50c866c0146ca1eaf0a127857008256dbb61144,555,62),
   (0xa8cf61671a82241a27bc22a0ca25f2fe616260d1d59fd09729558c9a30e3034d54aa84fa8e49804520bfdf9cd6b9a66d1f3c3ca,556,61),
   (0x35c049d19c58d93ae5800fb82041a789ed15f4e3d4f9ef64a731194850533de79ba3bcaa74f533d52d5cc46b72910cfeeddd1c,558,60),
   (0x43214717f09243dbb23e3783db691e0cd20ddf76a7a71559f20eff7eda4e8be6ee86b6400289a9b1e4e17d3cefe5ea4eee1804,558,59),
   (0x148c221acca4d0e7a1909a176aa64f5df7b35043261a26f0288b7be2f22260c56982f6bacec89977d78e0aaed7ec8c409507a,560,58),
   (0x314faba2c8fc6d8bf2897936297d4f3d78061f5d30a9e8a5d55eded9142ebdb254005694d792afa6bb184a874042519ebcfc,561,57),
   (0x39f9cfbb3a588bf179f3254a482c32c5bf78b3997458dc6314dfa5b39b6060cb948089687c0a6a1bbc707e9e0555fe634,565,56),
   (0x42c4ac72713c97b31810f879c8d5fbb993dfaaf4db82e1de0ddac50beed459cce569916d9cebaf68228eecbb78750acc5,565,55),
   (0x4b4c95064b90b1cf704d06916f7a320c3a7a9ff7c8e9a1e28f3508c7b94e16c6f17c029eddcd87180ff8defebcabb1f4c,565,54),
   (0x364a9ca8bf72126f0d2012255453a7db0c9912abf8df4dad041406c05efa2dd08e708ce9f2deed4e30a82103f6c84d4,566,54),
   (0x2ce9a04a3f127dad36717b51fe086660019f3119d0fee981172b724c0aa846e36fe63c610a64658fdcda9ab8a7b5eaa,568,52),
   (0x5ef42fa661dc2e157000fa8c91f8df00c97d260b84b9bb519a68b13abc377e2d459605afc777a8319125e98ea72d6a,569,51),
   (0x188ad6805badc4ba6fd59f63ca366c4cc01767082f1e9ac742743d3f14472bc74016d2c0e5e89d8e18e41dcbf165c,571,50),
   (0x319d482ac1e4587696054a83a2887bc1c3b9a476c49faa85416ce2570f3072259c632a9156cbc767eac62c4fbbb3,572,49),
   (0x6206a64c9fdeeb1b5c20eba021aa4ee3f44c6d3f8982ece3efb0beb6dbdd86e033663396bfa9d5417cf1e948f74,573,48),
   (0xbd36d58e8c1e73a4602146eda70bf739a42151a2d9ff43c3722ec1cfd59f933bef7036e31ff6d88ff57bfe3b04,574,47),
   (0x592b59e3da39609e7e3e72e7ef6ac7c9d6810ab3e7f43e5660dda5e354456809be8d464637f2704dc614b26e,577,46),
   (0x520aec97d6152bedae5ce86f9002be10cd7b205dc9c415c26a157338a43fea6ac679decb4bbc7f83f549b66c,577,45),
   (0x24d40d0a624b0329d693e64098e05e885cbd5fdd4e5c74bfb3f554673fdcd6a2464db5f2b3ea6678b1723b,580,44),
   (0x203f9cfebd656f5ade43cc035bc3185b328b80c291639d7561048f62531ad35182535c9449e1762ef11f6a,580,43),
   (0x23f4ce3b83136d5d0a1661d819335288e5ce0273413613528eb06ca9ad9ce698fb3adfbc5f79ca48faf,582,43),
   (0x16e62194420e52c8922bcf0adcbdf7defb90761808a16ef01ffe5f1e004cc3f71806193904ac4eb0e67,584,41),
   (0x128d033a9f6b4b1b74fe372e40ffdb1dc3588c26a978d0801263328275bcd26f22875829baa1927dd3e,584,40),
   (0x3a83b2e208d2a74993f25f79bf38bc9772da6bfd7b3c8271daf3064b5802b42be087e6c25b0fa744e,586,39),
   (0x59c7d548ac4ae3db5c82a3e3447b2966f23a95bc81a85167ba5110ba352b8065920ec9fc15bd113f,587,38),
   (0x85ef96428794033589d5928413ebc893c5660b3c2f881be99bb46ef83e60a6249a46671ef1690f2,588,37),
   (0x1844d2279c74a8f704cf200db50b3f766e8117dbe2df31bf7de9b988296ebfe83978438f4aadd4,590,36),
   (0x1114aac37d3fd0ead1b365b7314528d7a4a64c1ed5dc8e5c945fccfd7d6245b217e67cdf93bfec,590,35),
   (0x2ea9ba5c3e330afa2c880e36eda6306c55d5c3cf1bcdd8fa2eb451a3e976bd1bdecf7cacd2e4,592,34),
   (0x3dced28425b805290a5658a499e57340e5700705ae2187cb370c073bf5e2f259f1e9d7f3b06,593,33),
   (0x9ea73bf5b6796dc0966b706f4079393d6c61245931101a0be7335547398a24c34e2565ad4,595,32),
   (0xc524143737db9d97718329f0b3dc30be14bf3091d47884cacf40250eaa21e3d391ef0a44,596,31),
   (0x1d9ee6530cb193991d26d89b10859d51fad5de0148e2c13ab732100def3ec8f7df709bc,598,30),
   (0x22690e0989fff1455f551071a26b7f421661bd29add6d93b8abae2752f3bf661109db6,599,29),
   (0x2698b606e7305e08a955e2fed44f86d272fff4409fe699a3107813d936b99e4eaa514,600,28),
   (0x29c1a6a7592eb14069cbcb3322ebb7b1b39779112f0c9750c9583d80e45e5d785dda,601,27),
   (0x570cab02696cd9bcf15983429f558e293da1f21712fe47f0706aa66e78074e1147,603,26),
   (0xaea2bff634a5ce700bda91144ea52df28f42d7aba08d0956bb3f9867e4f62c43,605,25),
   (0xa85ca2d52ea4b84d2ed499239947d3a17baf5b39df4ef44c274a51c234b5f02,606,24),
   (0x4de4ee0d49d053167bee71d1a7ce900d6c38fd98595dd251d8a69e1cfccc924,606,23),
   (0x8a27e00f6994148b81a31db11f3d5c2f6a14ad0296120080805d2069ebdf2,608,22),
   (0xea77ac033a965a0aa0ce14f0c1ebb148a8fe74f86ceac2539736f8181f6,610,21),
   (0x17c18fe72913d2fcb3914abc7d88bbbb6c7cbee738678d729cedb5a019,612,20),
   (0x92de539989104938c9d0f7d2381824f85c08f85a2207c8064633cb332,612,19),
   (0x6bfd176eff3c51bb10ab1622918728c5e0bdf545cc73dda301cd381c,613,18),
   (0x4b602dc439e3e1d03cd484151cddb13fae9ab190b3824b8c9a0d19c,614,17),
   (0x63a3e7a1edf6caf21fd383df1f3896d5b0c357b314c40861bdf06,616,16),
   (0x3e30e32ca4d1251dfebcb1db478e0414913801245078e134ed0e,617,15),
   (0x4915d397fe8a6e6884eab52ac721618dfe23ad8f42acd592ed,619,14),
   (0x2849d70afa85dcb1959d09e7c8b78718fb0979f318ad8cddd,620,13),
   (0x29825186a19ef7d353ac7b3a2e0312e64251c2c32cd62c2,622,12),
   (0x13e4e9093624e5cb268f6402fc5124bd3a6938ba7f38d7,623,11),
   (0x8d3578685716a24cff9c6766ba9cb3a7d4e1cf9208d2,624,10),
   (0x39a445152ad7eff56cf796bdeb3445e06fde60f1644,625,9),
   (0x2b003706c9ed3c0a61d221d31016e9afcb4bbb56f,627,8),
   (0xe89056d14f4a60405759f5f460ea392fcb090b9,628,7),
   (0x2e0f1c9ef10232d1c102eda7f95b35102d86,630,7),
   (0x12f3c88bd52a0ae7b15192cf8b435474becdc,630,5),
   (0x8e274e85778e34c0bbd9c691aba0ba8d14,632,4),
   (0x1c787fdc792f02b4aafd2dc5a7f9cb3d2,633,3),
   (0x12f2ab4b866427c560d9ecdd904009,636,2),
   (0x141d1df18d2c4bb3ac9eb2a0973c7,636,1),
   (0x1fed760ab265e1d4e78134c0bf4,637,0),
   (0xaff916bac1edd19e321f6a4,638,0),
   (0x78dcef3bd5b96782dd,641,0)]

private def den12 : ℕ := 0xc5cf64f0ed11eed61c7cd41bd56f9b1c4fefbe9b8c0f5e91f9ec43b81ee8fb82513c2ee48bf5cd423e2dbf292bea630276d549df1d7570ce9e9eccfdd34db949a8d0147e30683c98636190854e686e48ac0ce48fc1e4e9d7600edc6401ee920ca3a49d009b3324d92ba77045f7f6931e24855f129aea5b0c7a37b1b5ce33e76de319aeb9e26c6bcd1d78dd0afaa91126b1dcaeb37f9aa683ecdb6ba79f70525b50fcf3edb4fa108e789e5573922bcde0f9914850bea6f67882367f81c2a5313017809348aceb5a51c8b3cbbbcf281968f2e9c1f2023d1107dc4b00cae52ddf5cb834866195d4ed1dbbf8b7c1af6f6182c5bc9cfc587aecc909708a675ce66b67a3f77c206325285fa029f9b5507a1a19405f4da535035acf90cba4178c20bbbb5b8d299bac5eda353ce1da29532067b41d5327c40d1c614831fde12c647dd26c25b1c91ff0848b45bdcf9748e3865cb551b78bdfa4db8519ea2a6d936e62e32a8debe14c6b67d2680c9c49310df95ce5d82bd78c7a552082e3a3764bf931b322e272e934f3831598315d736c0dd68ab3ce04baa2e6471709f108fd03d242a58ef77be42e5828401d474f3bfd84d374b130214a68f5d9b389ddca9542edf3d072f33f88aaf4b2cb7710dc7642ccd6e42260d8ac35c832c2034cb5d8209c920b9630c42f3689565c35cf56799adeeea9e7c97b92135dd01938c4e20fa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def kernel12 := alternateCast digits12 (-1)
private def witness12_0 : ℚ := 0x78e2eb513f39a7d897d180ab3a58ef70ed8a2b4ad8a37d93d895309471bab134d73ca9787e405e36a39dc2d83cd6d08f38831ad6bb657688b0f5b80607876a5cc63b4b923292c2c4ffdd91ca1eb7edf19f69c0b71c786bb09207fb54405c2263930189be7799cf107cba4b30d989c64732f9514ce2bffae1c2d88d8f9f2c66a1a7e7746d25ed5228fb0a7519ba38cc3c026aad6fb6bd55d29ff0135bfda520c53808aceedfdc985eaae50d965e0ed914f2eb11199a78adff23cbfcd69bc269c2efab3c0092d6f3dfb08d875b45e8eb08770117008926442d0581ef740ed8e0d183be29b7f4a520991779fc786d7fbeed38d85001eaf80c9730d0443e792878ede9f68d62908c84729299131d3d66e2f4d0ea00a618228cb769af44b12e97451482d07d8973ca36fdc4a6081b05c289980d3f6d3ceb90796439aec0ad1a37912b04147106221655fc1a121d994c86ecc37d4b8a1eb188e63dde63d721ea8148a0d2beb74d6a11dcb4d12d0f5c6994bc56038c9df2101f880d80ceaa6c09cd0233d0cd05ced6b9cfd082926cde6716394b733178882c5797de214dea8e9652266611484a270928a7a225479a358755ec3d2515df64cf/0xd48347e2faae13b75cb64f4c82da56f8c923dd5119d3910c2a3c1c0c0a642c05b2c839edd5be17eda92cc647ae311c1cefde3967be0e0e5351cd45602770a469e4a2185be35a5c9438709aa0a58441b33d1c0631da0000
private def witness12_1 : ℚ := 0x4c04da1d8687558e67d1cea6cd079856072dfa2590cf2f6afc3ddecac794fac9c93b7447c0780f6700c5acc440ab386f012b31ec9cde879dd4f10f5ffea3f8a97ac4b9af32aa835536324fbcf7e99cf5958f8b70eac17f1a5cd3b9b2eb56eb044725f3706e91f47ff387c925a637d3150a25c80718300385ba0f9a6a0df1ff08bfe4a38188df8ec885a075d8224d17c37a36a74e5a6cdad2629f8aa2624e185a6720b864d3758a81d3604265d8791b116d58dc7e7e8afbb3c14d2415ce32fb27937dc8511fce7d3ebad1323cf3845fe05f5dae2f4c39340bcdbe6299a842bab7c1ccdeab0adc2b5d200b5332cf89651ec55ff21e240af8f75603f22a020c1045190e3f7eefa339daf83f8d6ddcdcfb396ac7f4bbc8974f1b57f317298f92e634201d1d66042c0230b8723df9855cf6047c7bd92cbd1f88222690292dc10dd776918320bcbbe620fc8aeb8982155562de626a4288c1d12e079ffce286f82e7cf04595edc43a0b581e752fdcc9649c514ded5fee573ac89b16c3dfa2a320c787746ff3060239dc175cec8297e7b3c6aeaf4ef5e67e6306b29c487216a8a9bed15d3fcad669b70cc7d2a41e26e1d78af2eeed8a1b4bdebcf/0x3433c963a3f6604e00d0038e5f10f0faba54ecdd6bff7848a45feb59e179c2a8f02f919d4e9ea81bcd84a70387e78667e09d3dded46a9b49c6494ed96d61668a79335b232fe2d9bdcb3fa90f62811099aebdec23178300000
private def witness12_2 : ℚ := 0x3ae8e27cf0aeb4df22c8a96d64ff2a7d1442002c05f0edb6f09348130f4dcc40b725e5db527d773b25bbb6382cd69db5dccd2aa3c7233f4c884f4c1c90f49d88802d125adb20e92cf1205fe8219ea68193f456481d1a989ec0ec133c201f72bab23c345e551714aadd0ac3c1fa99b1845cc78e9219c76c6062f6e68d588998701f8038a7dbb5cb47dd3145b88c5c0ed2f5d17263baded4855dfc5fd512294d77e31f110d6b3405cde1f2bc1133f7c6e8c10fce5378486c356b30be81e89bd8bd34fe289b8b6dc15bbb50d4ef8760f9357779b5390752ad292e5df45adf5fe08f0e68a03b1717acca212828d1e10e8dff41fe5969b5cb9168051058fb4d39134f3c3041d680e4530f67e4f649607e1a9b42d9644ca76a162004c6b234c196f2b86493eab85fa1d6d25343a9c793f6a83145f47b6446624d4ad37bf6a77e5d86e7197476657dcff3df68ace77511d17d6184c4b11f2b7b7574ab69972587704b18a325f674ce57130e50dff6a6285c3178ec356a01b0d27cd11a6e1654e6b7fc2be1724be9a550d0ebeeddfc1e14eeedf19c3e0a1bda5c0d926de1f231a1d6d77127806fa039401e4846e6f326a83439603e11bfd0cdc7d70328a7eae1911cde9b338d5ef39d0841bd07285801a51472731bfecc21e977beb61d405631f312d38e6cbb922c9f32e1d05e43de9abbdb91e97466d0866d75e646502817fd31fe1628569adb25ee0f74ba4ae931964ada53c3d8508b18411917ad851e0c32579bff02b62ed40147868c1e2d1526b9c3596d0612f325d66ba1c3377280c0f7d94d12477dddb0bdb65a9ff9eec502ffd0b991b0bf787cad79e90caee01c9ef49d5f89de88b2e9379b396d9a3d6d44a6a7851ba5d099c73956f734c7c696b4864f5e3ed0c6ae07def6694995bb89a591dd87334cd761cf804e9d788da038e13516a51184829cf50f5cc5d7422799b851e8b85825c7a4e51b687f71e5a9444a50a1e31fef0621ac3c555f7d06dcd6a7511129db241e/0x3ee112aeef63c73720d8028a2ae283a9d804d109c6cfbe35d1d7318bd66ada493718d550d4e4c7df603a2216c356735065fb1d8856ab4383f50c0b3db0ae5fb62c9ac6a8644b2d451bcdba482ebb3c65d5715afbd38d30a4770b1daeaa7e46796a8b4855b34dfbbaa04a2ff1e0a45442abc5c218e80af7382cf662b3868a2c44df5f3f0e4635d8306aeace1751849f50b2e9c43aaf269aa40c98ebb718e20f1adc07b4e3cae466078d2067b8ff932c612dbc7f089af25599fb1a1d4d608523e1e6c114b7b69ed0f433d1c0d9e6d2749dd41113398fb089737df91fa5abee2aa80d242fd4b6c3d9fce5e71fc699b5a11e0b5da12bf1a1490223cca5348808b8e9f3a5569e6619ff8b47017ff2b179a9df25625587cb880a2bac219a974ae474823b94bc41f7102f75c9966c3b9ade4dbf4cdf2c00fdbad7317f19e468439808b54322d813d3e1294c8378db23f6578e48733cbb67f76fe800d3972f152cd6fc0886bcc76519ce764d4906b3f0d8c130c788978a6b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad12_0 : linForm (rayMoment 12 (7/2)) kernel12 0 = witness12_0 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad12_1 : linForm (rayMoment 12 (7/2)) kernel12 1 = witness12_1 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem num12 : linForm (triMom 12) kernel12 0 = witness12_2 := by
  rw [triExplicit_eq 12 482 54431 den12 kernel12 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case12 : (1/2500 : ℝ) ≤ fitProbability 16 12 := by
  rw [show (1/2500 : ℝ) = ((1/2500 : ℚ) : ℝ) by norm_num]
  apply certificate_bound 16 12 (by decide) (1/2500) (7/2) (64/25) (26574953/10000000) (12*(22/7)^6/720) kernel12 (full_given_weight mag12 digits12 3174 64 25 26574953 10000000 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hh := area_even_bound 12 6 (by decide) (by decide)
    refine hh.trans ?_
    norm_num [Nat.factorial,Nat.doubleFactorial]
  · rw [rad12_0]
    decide +kernel
  · rw [rad12_0, rad12_1]
    decide +kernel
  · rw [rad12_0, num12]
    decide +kernel

theorem OMA.solution : OMA.R_oeis_a383856_R1.H1 := by
  exact ⟨case5, case6, case8, case9, case11, case12⟩
