import OMAStatements.S_mo_485574

open OMA.S_mo_485574 Set Filter MeasureTheory
open scoped Topology ComplexOrder Interval BoundedContinuousFunction

noncomputable def omac (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4^n
noncomputable def omad (n : ℕ) : ℝ := omac n / (2 * (n : ℝ) + 1)

lemma omac_rec (n : ℕ) : ((n : ℝ) + 1) * omac (n+1) = ((n : ℝ) + 1/2) * omac n := by
  have h := Nat.succ_mul_centralBinom_succ n
  have h' : ((n : ℝ) + 1) * ((n+1).centralBinom : ℝ) = 2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by exact_mod_cast h
  unfold omac
  rw [pow_succ]
  field_simp
  linarith

lemma omac_choose (n : ℕ) : Ring.choose ((1/2 : ℝ) + n - 1) n = omac n := by
  rw [← Ring.multichoose_eq]
  induction n with
  | zero => simp [omac]
  | succ n ih =>
    have hp (k : ℕ) : (k.factorial : ℝ) * Ring.multichoose (1/2 : ℝ) k = (ascPochhammer ℝ k).eval (1/2) := by
      simpa [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1/2 : ℝ) k
    have h := hp (n+1)
    rw [ascPochhammer_succ_eval, ← hp n, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at h
    apply mul_left_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)
    rw [omac_rec]
    apply mul_left_cancel₀ (show (n.factorial : ℝ) ≠ 0 by positivity)
    linear_combination h

lemma omac_nonneg (n : ℕ) : 0 ≤ omac n := by unfold omac; positivity
lemma omad_nonneg (n : ℕ) : 0 ≤ omad n := by unfold omad; positivity [omac_nonneg n]

lemma omad_sum : Summable omad := by
  apply summable_of_sum_range_le omad_nonneg (c := 2)
  suffices h : ∀ n, (∑ j ∈ Finset.range n, omad j) ≤ 2 * (1 - omac n) by
    intro n
    linarith [h n, omac_nonneg n]
  intro n
  induction n with
  | zero => norm_num [omac]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := omac_rec n
    have e : omac n - omac (n+1) = omac n / (2 * ((n : ℝ) + 1)) := by
      field_simp
      linarith
    have h' : omad n ≤ 2 * (omac n - omac (n+1)) := by
      rw [e, omad]
      have hn : 0 ≤ (n : ℝ) := by positivity
      calc
        _ ≤ omac n / ((n : ℝ) + 1) := div_le_div_of_nonneg_left (omac_nonneg n) (by positivity) (by linarith)
        _ = _ := by field_simp
    linarith

lemma omascalar : ∀ x ∈ Icc (-1 : ℝ) 1, (∑' n, omad n * x^(2*n+1)) = Real.arcsin x := by
  let f : ℕ → ℝ → ℝ := fun n x => omad n * x^(2*n+1)
  have hd (y : ℝ) (hy : |y| < 1) : HasSum (fun n => omac n * y^(2*n)) (1 / Real.sqrt (1-y^2)) := by
    have hy' : y^2 ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)]
      nlinarith [sq_abs y, mul_pos (sub_pos.mpr hy) (show 0 < 1 + |y| by positivity)]
    have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1/2)).hasSum hy'
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, omac_choose, zero_add, smul_eq_mul] at h
    rw [show (fun n : ℕ => omac n * y^(2*n)) = (fun n => omac n * (y^2)^n) from funext fun n => congrArg (omac n * ·) (pow_mul y 2 n), Real.sqrt_eq_rpow]
    simpa only [mul_comm (omac _) ((y^2)^_)] using h
  have hder (n : ℕ) (y : ℝ) : HasDerivAt (f n) (omac n * y^(2*n)) y := by
    convert ((hasDerivAt_pow (2*n+1) y).const_mul (omac n / (2 * (n : ℝ) + 1))) using 1 <;> push_cast <;> try rfl
    field_simp
  have hint : Set.EqOn (fun x => ∑' n, f n x) Real.arcsin (Ioo (-1 : ℝ) 1) := by
    intro x hx
    let r := (|x| + 1) / 2
    have hx' : |x| < 1 := abs_lt.mpr hx
    have hr : r < 1 := by dsimp [r]; linarith
    have hr' : 0 < r := by dsimp [r]; positivity
    have hxr : x ∈ Ioo (-r) r := abs_lt.mp (by dsimp [r]; linarith)
    have h0 : (0 : ℝ) ∈ Ioo (-r) r := by constructor <;> linarith
    have H (y : ℝ) (hy : y ∈ Ioo (-r) r) : HasDerivAt (fun x => ∑' n, f n x) (1 / Real.sqrt (1-y^2)) y := by
      have hys : |y| < r := abs_lt.mpr hy
      rw [← (hd y (hys.trans hr)).tsum_eq]
      refine hasDerivAt_tsum_of_isPreconnected (g' := fun n y => omac n * y^(2*n)) (hd r (by rwa [abs_of_pos hr'])).summable isOpen_Ioo isPreconnected_Ioo (fun n y _ => hder n y) ?_ h0 ?_ hy
      · intro n z hz
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (omac_nonneg n), abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hz).le _) (omac_nonneg n)
      · simp [f]
    have hc0 : (∑' n, f n 0) = Real.arcsin 0 := by simp [f]
    have hR (y : ℝ) (hy : y ∈ Ioo (-r) r) : HasDerivAt Real.arcsin (1 / Real.sqrt (1-y^2)) y := by
      have hys := abs_lt.mp ((abs_lt.mpr hy).trans hr)
      exact Real.hasDerivAt_arcsin (ne_of_gt hys.1) (ne_of_lt hys.2)
    exact IsOpen.eqOn_of_deriv_eq isOpen_Ioo isPreconnected_Ioo (fun y hy => (H y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hR y hy).differentiableAt.differentiableWithinAt) (fun y hy => by rw [(H y hy).deriv, (hR y hy).deriv]) h0 hc0 hxr
  have hcont : ContinuousOn (fun x => ∑' n, f n x) (Icc (-1 : ℝ) 1) := by
    apply continuousOn_tsum (u := omad) (fun n => by dsimp [f]; fun_prop) omad_sum
    intro n x hx
    change |omad n * x ^ (2*n+1)| ≤ omad n
    rw [abs_mul, abs_of_nonneg (omad_nonneg n), abs_pow]
    exact mul_le_of_le_one_right (omad_nonneg n) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx))
  exact hint.of_subset_closure hcont Real.continuous_arcsin.continuousOn Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)])

set_option maxHeartbeats 1400000 in
lemma oma_of_pos (U : Operator) (hu : U ∈ unitary Operator) (hp : 0 ≤ U + star U) :
    let B : Operator := (2 * Complex.I)⁻¹ • (U - star U)
    ∃ A : Operator, Tendsto (fun m : ℕ => ∑ n ∈ Finset.range m, (omad n : ℂ) • B ^ (2*n+1)) atTop (𝓝 A) ∧ IsSelfAdjoint A ∧ U = NormedSpace.exp (Complex.I • A) := by
  classical
  dsimp only
  have hU : IsStarNormal U := ⟨by change star U * U = U * star U; rw [hu.1, hu.2]⟩
  let S := spectrum ℂ U
  let F := cfcHom (R := ℂ) hU
  let Z := (ContinuousMap.id ℂ).restrict S
  have hZ : F Z = U := cfcHom_id hU
  have hZs : F (star Z) = star U := by rw [map_star, hZ]
  let Y : C(S, ℂ) := ⟨fun z => ((z : ℂ).im : ℂ), by fun_prop⟩
  have hY : Y = (2 * Complex.I)⁻¹ • (Z - star Z) := by
    ext z
    change ((z : ℂ).im : ℂ) = (2 * Complex.I)⁻¹ * ((z : ℂ) - star (z : ℂ))
    have h : (2 * Complex.I : ℂ) ≠ 0 := by simp
    apply (eq_inv_mul_iff_mul_eq₀ h).2
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im] <;> ring
  have him (z : S) : (z : ℂ).im ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    exact (Complex.abs_im_le_norm _).trans_eq (spectrum.norm_eq_one_of_unitary hu z.property)
  have hre (z : S) : 0 ≤ (z : ℂ).re := by
    have hpos : 0 ≤ F (Z + star Z) := by rw [map_add, hZ, hZs]; exact hp
    have he : 0 ≤ (Z + star Z) := (cfcHom_nonneg_iff hU).mp hpos
    have hz : (0 : ℂ) ≤ (z : ℂ) + star (z : ℂ) := he z
    have := (Complex.nonneg_iff.mp hz).1
    simp at this
    linarith
  let G : C(S, ℂ) := ⟨fun z => (Real.arcsin (z : ℂ).im : ℂ), by fun_prop⟩
  let v : ℕ → C(S, ℂ) := fun n => (omad n : ℂ) • Y ^ (2*n+1)
  have hv : Summable v := by
    refine Summable.of_norm_bounded (f := v) omad_sum ?_
    intro n
    apply (ContinuousMap.norm_le (v n) (omad_nonneg n)).2
    intro z
    change ‖(omad n : ℂ) * ((z : ℂ).im : ℂ) ^ (2*n+1)‖ ≤ omad n
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (omad_nonneg n), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (omad_nonneg n) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr (him z)))
  have hvG : (∑' n, v n) = G := by
    ext z
    have h := (ContinuousMap.evalCLM ℂ z).map_tsum hv
    change (∑' n, v n) z = ∑' n, v n z at h
    rw [h]
    have hs' : Summable (fun n => omad n * (z : ℂ).im ^ (2*n+1)) := by
      refine Summable.of_norm_bounded omad_sum ?_
      intro n
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (omad_nonneg n), abs_pow]
      exact mul_le_of_le_one_right (omad_nonneg n) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr (him z)))
    have e := Complex.ofRealCLM.map_tsum hs'
    rw [omascalar _ (him z)] at e
    simpa [v, Y, G] using e.symm
  refine ⟨F G, ?_, ?_, ?_⟩
  · have h' := hv.hasSum.tendsto_sum_nat
    rw [hvG] at h'
    have hf : Continuous F := cfcHom_continuous hU
    have ht := hf.continuousAt.tendsto.comp h'
    have hvF (n : ℕ) : F (v n) = (omad n : ℂ) • ((2 * Complex.I)⁻¹ • (U - star U)) ^ (2*n+1) := by
      change F ((omad n : ℂ) • Y ^ (2*n+1)) = _
      rw [map_smul, map_pow, hY, map_smul, map_sub, hZ, hZs]
    simpa only [Function.comp_def, map_sum, hvF] using ht
  · show star (F G) = F G
    rw [← map_star]
    congr 1
    ext z
    simp [G]
  · have hex : F (NormedSpace.exp (Complex.I • G)) = NormedSpace.exp (F (Complex.I • G)) := NormedSpace.map_exp F.toAlgHom.toRingHom (cfcHom_continuous hU) _
    rw [map_smul] at hex
    refine hZ.symm.trans (Eq.trans (congrArg F ?_) hex)
    ext z
    let ev : C(S, ℂ) →+* ℂ := {
      toFun := fun f => f z
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
    have ee : (NormedSpace.exp (Complex.I • G)) z = NormedSpace.exp ((Complex.I • G) z) := NormedSpace.map_exp ev (ContinuousMap.evalCLM ℂ z).continuous _
    rw [ee]
    change (z : ℂ) = NormedSpace.exp (Complex.I * (Real.arcsin (z : ℂ).im : ℂ))
    rw [← Complex.exp_eq_exp_ℂ, mul_comm, Complex.exp_ofReal_mul_I, Real.sin_arcsin (him z).1 (him z).2, Real.cos_arcsin]
    have hnorm := spectrum.norm_eq_one_of_unitary hu z.property
    have hsq : Complex.normSq (z : ℂ) = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    have e : 1 - (z : ℂ).im ^ 2 = (z : ℂ).re ^ 2 := by rw [Complex.normSq_apply] at hsq; linarith
    rw [e, Real.sqrt_sq (hre z)]
    exact (Complex.re_add_im _).symm

lemma oma_ae (f : ℝ → ℂ) (hf : Continuous f) : (toIntervalL2 f hf : ℝ → ℂ) =ᵐ[intervalMeasure] f := by
  unfold toIntervalL2
  exact MemLp.coeFn_toLp _

abbrev omaJ := Icc (0 : ℝ) (Real.pi/2)
lemma omahp : (0 : ℝ) ≤ Real.pi/2 := by positivity [Real.pi_pos]
noncomputable instance omafin : IsFiniteMeasure intervalMeasure := by
  unfold intervalMeasure
  exact isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])

noncomputable def omaB (w : ℝ → ℂ) (hw : Continuous w) (hb : ∀ t, ‖w t‖ ≤ 1) (f : C(omaJ, ℂ)) : ℝ →ᵇ ℂ :=
  ⟨⟨fun t => w t * f (projIcc 0 (Real.pi/2) omahp t), hw.mul (f.continuous.comp continuous_projIcc)⟩,
    ⟨2 * ‖f‖, fun x y => by
      rw [dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      have h (t : ℝ) : ‖w t * f (projIcc 0 (Real.pi/2) omahp t)‖ ≤ ‖f‖ := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hb t)).trans (ContinuousMap.norm_coe_le_norm f _)
      change ‖w x * f _‖ + ‖w y * f _‖ ≤ _
      linarith [h x, h y]⟩⟩

noncomputable def omaT (w : ℝ → ℂ) (hw : Continuous w) (hb : ∀ t, ‖w t‖ ≤ 1) : C(omaJ, ℂ) →L[ℂ] H :=
  (BoundedContinuousFunction.toLp 2 intervalMeasure ℂ).comp <|
  LinearMap.mkContinuous ({
    toFun := omaB w hw hb
    map_add' := by intro f g; ext t; exact mul_add _ _ _
    map_smul' := by
      intro c f
      ext t
      simp only [RingHom.id_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul]
      change w t * (c * f _) = c * (w t * f _)
      ring
  } : C(omaJ, ℂ) →ₗ[ℂ] (ℝ →ᵇ ℂ)) 1 (by
    intro f
    change ‖omaB w hw hb f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).2
    intro t
    change ‖w t * f _‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb t)).trans (ContinuousMap.norm_coe_le_norm f _))

lemma omaTae (w : ℝ → ℂ) (hw : Continuous w) (hb : ∀ t, ‖w t‖ ≤ 1) (g : C(omaJ, ℂ)) :
    (omaT w hw hb g : ℝ → ℂ) =ᵐ[intervalMeasure] fun t => w t * g (projIcc 0 (Real.pi/2) omahp t) :=
  BoundedContinuousFunction.coeFn_toLp 2 intervalMeasure ℂ (omaB w hw hb g)

lemma omaA (P : Submodule ℂ C(omaJ, ℂ)) (v : C(omaJ, ℂ)) (hv : star v = v)
    (hvi : Function.Injective v) (hn : ∀ n : ℕ, v ^ n ∈ P) (hP : IsClosed (P : Set C(omaJ, ℂ))) : P = ⊤ := by
  let A := StarAlgebra.adjoin ℂ {v}
  have hA : A.SeparatesPoints := by
    intro x y hxy
    exact ⟨v, ⟨v, StarAlgebra.subset_adjoin ℂ {v} (Set.mem_singleton v), rfl⟩, hvi.ne hxy⟩
  have hh : (A : Set C(omaJ, ℂ)) ⊆ P := by
    have he : A.toSubalgebra = Algebra.adjoin ℂ {v} := by
      rw [StarAlgebra.adjoin_toSubalgebra]
      have hs : star ({v} : Set C(omaJ, ℂ)) = {v} := by
        ext x
        change (star x ∈ ({v} : Set C(omaJ, ℂ))) ↔ x ∈ ({v} : Set C(omaJ, ℂ))
        simp only [mem_singleton_iff]
        nth_rw 1 [← hv]
        exact star_inj
      rw [hs, union_self]
    change (A.toSubalgebra : Set C(omaJ, ℂ)) ⊆ P
    rw [he]
    intro f hf
    exact Algebra.adjoin_singleton_induction ℂ v (M := fun f => (f : C(omaJ, ℂ)) ∈ P) ⟨f, hf⟩ (fun p => by
      change Polynomial.aeval v p ∈ P
      rw [Polynomial.aeval_eq_sum_range]
      refine P.sum_mem fun n _ => ?_
      change (algebraMap ℂ C(omaJ, ℂ) (p.coeff n) * v^n) ∈ P
      exact (Algebra.smul_def (p.coeff n) (v^n)) ▸ P.smul_mem _ (hn n))
  have hc := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA
  have hsub := closure_minimal hh hP
  change (A.topologicalClosure : Set C(omaJ, ℂ)) ⊆ P at hsub
  rw [hc] at hsub
  exact top_unique hsub

noncomputable def omav : C(omaJ, ℂ) := ⟨fun x => (Real.cos (2 * (x : ℝ)) : ℂ), by fun_prop⟩
noncomputable def omaw : ℝ → ℂ := fun x => (Real.cos x : ℂ)
lemma omawc : Continuous omaw := by unfold omaw; fun_prop
lemma omawb (x : ℝ) : ‖omaw x‖ ≤ 1 := by rw [omaw, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one x

lemma oma_rec (k : ℕ) (x : ℝ) :
    Real.cos (2*x) * Real.cos ((2*(k : ℝ)+1)*x) =
      (Real.cos ((2*((k+1 : ℕ) : ℝ)+1)*x) + Real.cos ((2*((k-1 : ℕ) : ℝ)+1)*x)) / 2 := by
  have h := Real.cos_add_cos ((2*(k : ℝ)+1)*x + 2*x) ((2*(k : ℝ)+1)*x - 2*x)
  have h1 : (((2*(k : ℝ)+1)*x + 2*x) + ((2*(k : ℝ)+1)*x - 2*x))/2 = (2*(k : ℝ)+1)*x := by ring
  have h2 : (((2*(k : ℝ)+1)*x + 2*x) - ((2*(k : ℝ)+1)*x - 2*x))/2 = 2*x := by ring
  rw [h1, h2] at h
  have h3 : (2*(k : ℝ)+1)*x + 2*x = (2*((k+1 : ℕ) : ℝ)+1)*x := by push_cast; ring
  rw [h3] at h
  have h4 : Real.cos ((2*(k : ℝ)+1)*x - 2*x) = Real.cos ((2*((k-1 : ℕ) : ℝ)+1)*x) := by
    cases k with
    | zero => simp; rw [show x - 2*x = -x by ring, Real.cos_neg]
    | succ k => rw [Nat.succ_sub_one, Nat.cast_succ]; congr 1; ring
  rw [h4] at h
  linarith

lemma oma_pow_mem (n k : ℕ) :
    toIntervalL2 (fun x => (Real.cos (2*x) : ℂ)^n * (Real.cos ((2*(k:ℝ)+1)*x) : ℂ)) (by fun_prop) ∈ Submodule.span ℂ (range oddCos) := by
  induction n generalizing k with
  | zero =>
    have e : toIntervalL2 (fun x => (Real.cos (2*x) : ℂ)^0 * (Real.cos ((2*(k:ℝ)+1)*x) : ℂ)) (by fun_prop) = oddCos k := by
      have h : (oddCos k : ℝ → ℂ) =ᵐ[intervalMeasure] (fun x => (Real.cos ((2*(k:ℝ)+1)*x) : ℂ)) := oma_ae _ _
      apply Lp.ext
      refine (oma_ae _ _).trans ?_
      simpa only [pow_zero, one_mul] using h.symm
    rw [e]
    exact Submodule.subset_span (mem_range_self k)
  | succ n ih =>
    let f := fun (k : ℕ) (x : ℝ) => (Real.cos (2*x) : ℂ)^n * (Real.cos ((2*(k:ℝ)+1)*x) : ℂ)
    have hf (k : ℕ) : Continuous (f k) := by dsimp [f]; fun_prop
    have e : toIntervalL2 (fun x => (Real.cos (2*x) : ℂ)^(n+1) * (Real.cos ((2*(k:ℝ)+1)*x) : ℂ)) (by fun_prop) =
        (1/2 : ℂ) • (toIntervalL2 (f (k+1)) (hf _) + toIntervalL2 (f (k-1)) (hf _)) := by
      apply Lp.ext
      refine (oma_ae _ _).trans ?_
      symm
      refine (Lp.coeFn_smul _ _).trans ?_
      filter_upwards [Lp.coeFn_add (toIntervalL2 (f (k+1)) (hf _)) (toIntervalL2 (f (k-1)) (hf _)), oma_ae _ (hf (k+1)), oma_ae _ (hf (k-1))] with x h ha hb
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at *
      rw [h,ha,hb]
      dsimp [f]
      have hr := congrArg Complex.ofReal (oma_rec k x)
      simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat] at hr
      rw [pow_succ, mul_assoc, hr]
      ring
    rw [e]
    exact (Submodule.span ℂ (range oddCos)).smul_mem _ ((Submodule.span ℂ (range oddCos)).add_mem (ih _) (ih _))

set_option maxHeartbeats 1600000 in
lemma oma_dense : (Submodule.span ℂ (range oddCos)).topologicalClosure = ⊤ := by
  let T := omaT omaw omawc omawb
  let T₀ := omaT (fun _ => 1) continuous_const (fun _ => by simp)
  have hT := omaTae omaw omawc omawb
  have hT₀ (g : C(omaJ, ℂ)) : (T₀ g : ℝ → ℂ) =ᵐ[intervalMeasure] fun t => g (projIcc 0 (Real.pi/2) omahp t) := by
    simpa only [one_mul] using omaTae (fun _ => 1) continuous_const (fun _ => by simp) g
  let M := (Submodule.span ℂ (range oddCos)).topologicalClosure
  have hMc : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  let P := M.comap T.toLinearMap
  have hI : ∀ᵐ x ∂intervalMeasure, x ∈ omaJ := ae_restrict_mem measurableSet_Icc
  have hP : P = ⊤ := by
    apply omaA P omav
    · ext x
      change star (Complex.ofReal (Real.cos (2 * (x : ℝ)))) = _
      exact Complex.conj_ofReal _
    · intro x y hxy
      apply Subtype.ext
      have h (z : omaJ) : 2 * (z : ℝ) ∈ Icc 0 Real.pi := ⟨by linarith [z.property.1], by linarith [z.property.2]⟩
      have he := Real.strictAntiOn_cos.injOn (h x) (h y) (Complex.ofReal_injective hxy)
      linarith
    · intro n
      let f : ℝ → ℂ := fun x => (Real.cos (2*x) : ℂ)^n * (Real.cos ((2*((0:ℕ):ℝ)+1)*x) : ℂ)
      have hf : Continuous f := by dsimp [f]; fun_prop
      have e : T (omav ^ n) = toIntervalL2 f hf := by
        apply Lp.ext
        filter_upwards [hT (omav^n), hI, oma_ae f hf] with x hx hi hy
        rw [hx,hy,projIcc_of_mem _ hi]
        change (Real.cos x : ℂ) * (Real.cos (2*x) : ℂ)^n = f x
        dsimp only [f]
        rw [show (2*((0:ℕ):ℝ)+1)*x = x by norm_num, mul_comm]
      change T (omav^n) ∈ M
      rw [e]
      exact Submodule.le_topologicalClosure _ (oma_pow_mem n 0)
    · exact hMc.preimage T.continuous
  have hM (g : C(omaJ, ℂ)) : T g ∈ M := Submodule.eq_top_iff'.mp hP g
  have hTD : DenseRange T₀ := by
    apply (BoundedContinuousFunction.toLp_denseRange ℂ intervalMeasure ℂ (by norm_num : (2 : ENNReal) ≠ ⊤)).mono
    rintro _ ⟨g, rfl⟩
    let f : C(omaJ, ℂ) := ⟨fun x => g x, g.continuous.comp continuous_subtype_val⟩
    refine ⟨f, Lp.ext ?_⟩
    filter_upwards [hT₀ f, hI, BoundedContinuousFunction.coeFn_toLp 2 intervalMeasure ℂ g] with x hx hi hg
    rw [hx,hg,projIcc_of_mem _ hi]
    rfl
  let : CompleteSpace M := hMc.completeSpace_coe
  change M = ⊤
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro x hx
  have hx' := (Submodule.mem_orthogonal' M x).mp hx
  have hmem : MemLp (fun t => omaw t * x t) 2 intervalMeasure := by
    refine (Lp.memLp x).mono (omawc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x)) (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (omawb t)
  let y : H := hmem.toLp _
  have hy (g : C(omaJ, ℂ)) : inner ℂ y (T₀ g) = 0 := by
    rw [← hx' (T g) (hM g), L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hmem.coeFn_toLp, hT g, hT₀ g] with t ht hg hg0
    rw [hg,hg0]
    change y t = _ at ht
    rw [ht]
    simp only [RCLike.inner_apply, map_mul, omaw, Complex.conj_ofReal]
    ring
  have hy0 : y = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    exact hTD.induction_on y (p := fun b : H => inner ℂ y b = 0) (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hy
  have hzero : ∀ᵐ t ∂intervalMeasure, omaw t * x t = 0 := by
    refine hmem.coeFn_toLp.symm.trans ?_
    change (y : ℝ → ℂ) =ᵐ[intervalMeasure] 0
    rw [hy0]
    exact Lp.coeFn_zero ℂ 2 intervalMeasure
  have hn : ∀ᵐ t ∂intervalMeasure, t ≠ Real.pi/2 := by
    unfold intervalMeasure
    rw [ae_restrict_iff' measurableSet_Icc]
    have h : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ Real.pi/2 := by rw [ae_iff]; simp
    filter_upwards [h] with t ht _
    exact ht
  rw [Submodule.mem_bot]
  apply Lp.ext
  filter_upwards [hzero,hI,hn,Lp.coeFn_zero ℂ 2 intervalMeasure] with t ht hi hnt h0
  rw [h0]
  have hpos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [hi.1, Real.pi_pos], lt_of_le_of_ne hi.2 hnt⟩
  exact (mul_eq_zero.mp ht).resolve_left (by unfold omaw; exact_mod_cast (ne_of_gt hpos))

lemma oma_mat (i j : ℕ) :
    inner ℂ (oddCos i) (oddSin j) + inner ℂ (oddSin i) (oddCos j) =
      (↑(∫ t in (-1:ℝ)..1, t^(i+j)) : ℂ) / 2 := by
  let p := Real.pi / 2
  have hp : 0 ≤ p := omahp
  let c : ℕ → ℝ → ℝ := fun k x => Real.cos ((2 * (k : ℝ) + 1) * x)
  let s : ℕ → ℝ → ℝ := fun k x => Real.sin ((2 * (k : ℝ) + 1) * x)
  have e (k : ℕ) : (oddCos k : ℝ → ℂ) =ᵐ[intervalMeasure] fun x => (c k x : ℂ) := oma_ae _ _
  have f (k : ℕ) : (oddSin k : ℝ → ℂ) =ᵐ[intervalMeasure] fun x => (s k x : ℂ) := oma_ae _ _
  have h1 : inner ℂ (oddCos i) (oddSin j) = ∫ x, ((c i x * s j x : ℝ) : ℂ) ∂intervalMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [e i, f j] with x hx hy
    rw [hx, hy]
    simp [RCLike.inner_apply, mul_comm]
  have h2 : inner ℂ (oddSin i) (oddCos j) = ∫ x, ((s i x * c j x : ℝ) : ℂ) ∂intervalMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [f i, e j] with x hx hy
    rw [hx, hy]
    simp [RCLike.inner_apply, mul_comm]
  have ht (g : ℝ → ℝ) : (∫ x, (g x : ℂ) ∂intervalMeasure) = Complex.ofReal (∫ x in 0..p, g x) := by
    rw [intervalIntegral.integral_of_le hp, integral_complex_ofReal]
    exact congrArg Complex.ofReal integral_Icc_eq_integral_Ioc
  rw [h1, h2, ht, ht, ← Complex.ofReal_add, ← intervalIntegral.integral_add (by dsimp [c, s]; apply Continuous.intervalIntegrable; fun_prop) (by dsimp [c, s]; apply Continuous.intervalIntegrable; fun_prop)]
  have hg (x : ℝ) : c i x * s j x + s i x * c j x = Real.sin ((2 * ((i+j : ℕ) + 1 : ℝ)) * x) := by
    rw [add_comm]
    dsimp [c,s]
    rw [← Real.sin_add]
    congr 1
    push_cast
    ring
  simp_rw [hg]
  have Hint : (∫ x in 0..p, Real.sin (2 * ((i+j : ℕ) + 1 : ℝ) * x)) = (1 - (-1 : ℝ)^(i+j+1)) / (2 * ((i+j : ℕ) + 1 : ℝ)) := by
    rw [intervalIntegral.integral_comp_mul_left (f := Real.sin), integral_sin]
    · have e' : 2 * ((i+j : ℕ) + 1 : ℝ) * p = ((i+j+1 : ℕ) : ℝ) * Real.pi := by dsimp [p]; push_cast; ring
      rw [e', Real.cos_nat_mul_pi]
      simp [div_eq_mul_inv, mul_comm]
    · positivity
  rw [Hint, integral_pow, one_pow]
  push_cast
  field_simp

lemma oma_fin_pos (U : Operator) (hU : ∀ n, U (oddCos n) = oddSin n)
    (s : Finset ℕ) (c : ℕ → ℂ) :
    0 ≤ inner ℂ (∑ n ∈ s, c n • oddCos n) ((U + star U) (∑ n ∈ s, c n • oddCos n)) := by
  classical
  have mat (i j : ℕ) : inner ℂ (oddCos i) ((U + star U) (oddCos j)) = (↑(∫ t in (-1:ℝ)..1, t^(i+j)) : ℂ) / 2 := by
    rw [add_apply, inner_add_right, hU]
    rw [show star U = U.adjoint by rfl, ContinuousLinearMap.adjoint_inner_right, hU]
    exact oma_mat i j
  let p : ℝ → ℂ := fun t => ∑ n ∈ s, c n * (t : ℂ)^n
  let g : ℕ → ℕ → ℝ → ℂ := fun i j t => star (c i * (t : ℂ)^i) * (c j * (t : ℂ)^j) / 2
  have hg (i j : ℕ) : Continuous (g i j) := by dsimp [g]; fun_prop
  have h (i j : ℕ) : star (c i) * (c j * ((↑(∫ t in (-1:ℝ)..1, t^(i+j)) : ℂ) / 2)) = ∫ t in (-1:ℝ)..1, g i j t := by
    calc
      _ = (star (c i) * c j / 2) * ∫ t in (-1:ℝ)..1, ((t^(i+j) : ℝ) : ℂ) := by rw [intervalIntegral.integral_ofReal]; ring
      _ = _ := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext t
        simp [g, pow_add]
        ring
  have he : inner ℂ (∑ n ∈ s, c n • oddCos n) ((U + star U) (∑ n ∈ s, c n • oddCos n)) = ∫ t in (-1:ℝ)..1, star (p t) * p t / 2 := by
    simp_rw [map_sum, inner_sum, sum_inner, map_smul, inner_smul_left, inner_smul_right, mat]
    change (∑ j ∈ s, ∑ i ∈ s, star (c i) * (c j * ((↑(∫ t in (-1:ℝ)..1, t^(i+j)) : ℂ) / 2))) = _
    simp_rw [h]
    have eg (j : ℕ) : (∑ i ∈ s, ∫ t in (-1:ℝ)..1, g i j t) = ∫ t in (-1:ℝ)..1, ∑ i ∈ s, g i j t :=
      (intervalIntegral.integral_finsetSum (fun i _ => (hg i j).intervalIntegrable _ _)).symm
    simp_rw [eg]
    rw [← intervalIntegral.integral_finsetSum (fun j _ => (continuous_finsetSum s (fun i _ => hg i j)).intervalIntegrable _ _)]
    congr 1
    funext t
    simp [g, p, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  rw [he]
  have e (t : ℝ) : star (p t) * p t / 2 = ((Complex.normSq (p t) / 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    exact congrArg (· / 2) (Complex.conj_mul' _)
  simp_rw [e, intervalIntegral.integral_ofReal, Complex.zero_le_real]
  exact intervalIntegral.integral_nonneg (by norm_num) (fun t _ => div_nonneg (Complex.normSq_nonneg _) (by norm_num))

lemma oma_pos (U : Operator) (hU : ∀ n, U (oddCos n) = oddSin n) : 0 ≤ U + star U := by
  apply (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
  apply (ContinuousLinearMap.isPositive_iff' _).mpr
  refine ⟨by change star (U + star U) = _; simp [add_comm], ?_⟩
  have hc : IsClosed {x : H | (0 : ℂ) ≤ inner ℂ x ((U + star U) x)} := isClosed_le continuous_const (continuous_id.inner (U + star U).continuous)
  have hs : ((Submodule.span ℂ (range oddCos) : Submodule ℂ H) : Set H) ⊆ {x : H | (0 : ℂ) ≤ inner ℂ x ((U + star U) x)} := by
    intro x hx
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    exact oma_fin_pos U hU c.support c
  have hall := closure_minimal hs hc
  change ((Submodule.span ℂ (range oddCos)).topologicalClosure : Set H) ⊆ _ at hall
  rw [oma_dense] at hall
  intro x
  have hh : 0 ≤ inner ℂ x ((U + star U) x) := hall (show x ∈ (⊤ : Submodule ℂ H) from Submodule.mem_top)
  have he : inner ℂ ((U + star U) x) x = inner ℂ x ((U + star U) x) := by
    rw [add_apply, inner_add_left, inner_add_right, show star U = U.adjoint by rfl, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left, add_comm]
  rwa [he]

theorem OMA.solution : type_of% @OMA.S_mo_485574.main := by
  intro U hu hU
  simpa only [omad, omac, Nat.centralBinom, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one, div_div] using oma_of_pos U hu (oma_pos U hU)
