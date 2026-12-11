import OMAStatements.S_mo_414036

/-!
# Proof for mo-414036

We use the linear real-coefficient vector field `P(x, y) = x`, `Q(x, y) = 2 y`,
i.e., `X₀(z, w) = (z, 2 w)` on `ℂ²`:

1. `P₀ = X 0` and `Q₀ = 2 * X 1` are relatively prime in `ℝ[x, y]`.
2. Along `z = 0`, every non-singular leaf contains `(0, 1) ∈ ℝ²`, and the loop
   `γ(s) = (0, exp(2πi s))` on `σ(u) = (u, 1)` has nontrivial holonomy `h(u) = -u`,
   realized by the global lifting `Γ(s, u) = (u exp(πi s), exp(2πi s))`.
3. Every leaf with `z ≠ 0` stays in `{z ≠ 0}` since `z' = z` solves to `z(t) = z(0) exp(t)`.
   The rational first integral `H(z, w) = w / z²` is constant along every flow box
   `Ψ(t, w) = (Ψ₁(0, w) exp(t), Ψ₂(0, w) exp(2t))`, so `H(σ(h(u))) = H(σ(u))` near `0`.
   Transversality gives `(H ∘ σ)'(0) ≠ 0`, forcing `h(u) = u` near `0`.
-/

open OMA.S_mo_414036 Metric Set Complex

namespace OMA.P_mo_414036

private noncomputable def P0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0

private noncomputable def Q0 : MvPolynomial (Fin 2) ℝ := 2 * MvPolynomial.X 1

private def X0 (p : ℂ × ℂ) : ℂ × ℂ := (p.1, 2 * p.2)

private lemma evalVec_P0_Q0 : evalVec P0 Q0 = X0 := by
  funext p; simp [evalVec, P0, Q0, X0]

private lemma isRelPrime_P0_Q0 : IsRelPrime P0 Q0 := by
  intro d hdP hdQ
  let e := MvPolynomial.finSuccEquiv ℝ 1
  have h1 : e d ∣ Polynomial.X := by
    simpa [e, P0, MvPolynomial.finSuccEquiv_X_zero] using map_dvd e hdP
  have h2 : e d ∣ Polynomial.C (2 * MvPolynomial.X 0) := by
    have heQ : e Q0 = Polynomial.C (2 * MvPolynomial.X 0) := by
      simp only [e, Q0, map_mul, map_ofNat]
      rw [show (1 : Fin 2) = Fin.succ 0 from rfl, MvPolynomial.finSuccEquiv_X_succ]
    simpa [heQ] using map_dvd e hdQ
  have hC : (Polynomial.C (2 * MvPolynomial.X (0 : Fin 1)) :
      Polynomial (MvPolynomial (Fin 1) ℝ)) ≠ 0 := by simp [MvPolynomial.X_ne_zero]
  have hed : e d = Polynomial.C ((e d).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero
      (Nat.eq_zero_of_le_zero ((Polynomial.natDegree_le_of_dvd h2 hC).trans (by rw [Polynomial.natDegree_C])))
  rcases h1 with ⟨f, hf⟩
  rw [hed] at hf
  have huc : IsUnit ((e d).coeff 0) :=
    isUnit_iff_exists_inv.mpr ⟨f.coeff 1, by simpa using (congr_arg (·.coeff 1) hf).symm⟩
  exact (MulEquiv.isUnit_map (f := e.toMulEquiv)).mp (hed ▸ huc.map Polynomial.C)

private lemma ode_exp {r : ℝ} {c : ℂ} {f : ℂ → ℂ}
    (hd : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (c * f z) z) :
    ∀ z ∈ ball (0 : ℂ) r, f z = f 0 * exp (c * z) := by
  let g : ℂ → ℂ := fun z => f z * exp (-(c * z))
  have hg : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt g 0 z := fun z hz => by
    refine ((hd z hz).fun_mul (((hasDerivAt_id z).const_mul c).neg.cexp)).congr_deriv ?_
    ring
  intro z hz
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r :=
    mem_ball_self (lt_of_le_of_lt dist_nonneg (mem_ball.mp hz))
  have hconst : g z = g 0 :=
    (convex_ball 0 r).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hg w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hw) (hg w hw).differentiableAt,
          (hg w hw).hasFDerivAt.fderiv]
        ext; simp) hz h0
  have hconst' : f z * exp (-(c * z)) = f 0 := by simpa [g] using hconst
  calc f z = f z * exp (-(c * z)) * exp (c * z) := by rw [mul_assoc, ← Complex.exp_add]; simp
    _ = f 0 * exp (c * z) := by rw [hconst']

private lemma leafPath_fst_ne_zero {γ : ℝ → ℂ × ℂ} (hγ : IsLeafPath X0 γ)
    (h0 : (γ 0).1 ≠ 0) : (γ 1).1 ≠ 0 := by
  let S : Set (Icc (0 : ℝ) 1) := {t | (γ t.1).1 = 0}
  have hclosed : IsClosed S :=
    isClosed_singleton.preimage
      (continuous_fst.comp (continuousOn_iff_continuous_domRestrict.mp hγ.1))
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro ⟨s₀, hs₀⟩ hS
    obtain ⟨δ, hδ, r, _, φ, τ, hφ0, hφd, _, _, hτeq⟩ := hγ.2.2 s₀ hs₀
    have hφz := ode_exp (f := fun z => (φ z).1) (c := 1) fun z hz => by
      have := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z (hφd z hz)
      simpa [X0, Function.comp_def] using this
    rw [Metric.mem_nhds_iff]
    refine ⟨δ, hδ, fun ⟨s, hs⟩ hd => ?_⟩
    obtain ⟨hτb, hγe⟩ := hτeq s ⟨hs, by simpa [mem_ball, Subtype.dist_eq] using hd⟩
    change (γ s).1 = 0
    rw [hγe, hφz _ hτb, hφ0, hS, zero_mul]
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with h | h
  · intro h1
    have : (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1) ∈ S := h1
    rw [h] at this; exact this
  · exact absurd (show (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ S by rw [h]; trivial) h0

private noncomputable def H (p : ℂ × ℂ) : ℂ := p.2 / p.1 ^ 2

private lemma chart_H_const {r : ℝ} {Ψ : ℂ × ℂ → ℂ × ℂ}
    (hΨ : ∀ t ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasDerivAt (fun z => Ψ (z, w)) (X0 (Ψ (t, w))) t)
    {t w : ℂ} (ht : t ∈ ball (0 : ℂ) r) (hw : w ∈ ball (0 : ℂ) r) :
    H (Ψ (t, w)) = H (Ψ (0, w)) := by
  have h1 := ode_exp (f := fun z => (Ψ (z, w)).1) (c := 1) (fun z hz => by
    have := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z (hΨ z hz w hw)
    simpa [X0, Function.comp_def] using this) t ht
  have h2 := ode_exp (f := fun z => (Ψ (z, w)).2) (c := 2) (fun z hz => by
    have := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z (hΨ z hz w hw)
    simpa [X0, Function.comp_def] using this) t ht
  simp only [H, h1, h2, one_mul, two_mul, Complex.exp_add, ← sq, mul_pow]
  exact mul_div_mul_right _ _ (pow_ne_zero 2 (Complex.exp_ne_zero t))

private lemma not_isComplexLimitCycle_of_fst_ne_zero {p₀ : ℂ × ℂ} (hp₀ : p₀.1 ≠ 0) :
    ¬ IsComplexLimitCycle X0 p₀ := by
  rintro ⟨_, p, ⟨α, hα, hα0, hα1⟩, γ, σ, h, _, _, _, ⟨rσ, hrσ, hσd, hσ0, hσt⟩,
    ⟨ρ, hρ, hhd, hh0, Γ, _, _, _, hΓe, hcharts⟩, hnt⟩
  have hp1 : p.1 ≠ 0 := hα1 ▸ leafPath_fst_ne_zero hα (by rwa [hα0])
  choose δ hδ r hr ρ' hρ' hρ'le Ψ τ η _ _ hΨode _ _ _ _ _ hΓeq using hcharts
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
    (fun s : Icc (0 : ℝ) 1 => ball s.1 (δ s.1 s.2)) (fun _ => isOpen_ball)
    (fun t ht => mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self (hδ t ht)⟩)
  have hFne : F.Nonempty := by
    by_contra hE
    have := hF (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    simp [Finset.not_nonempty_iff_eq_empty.mp hE] at this
  let ρ₂ := F.inf' hFne (fun s => ρ' s.1 s.2)
  have hρ₂ : 0 < ρ₂ := (Finset.lt_inf'_iff _).mpr (fun s _ => hρ' s.1 s.2)
  have hρ₂_le : ρ₂ ≤ ρ := by
    obtain ⟨s, hs⟩ := hFne
    exact (Finset.inf'_le _ hs).trans (hρ'le s.1 s.2)
  have hHeq : ∀ u ∈ ball (0 : ℂ) ρ₂, H (σ (h u)) = H (σ u) := by
    intro u hu
    have hloc : IsLocallyConstant (fun t : Icc (0 : ℝ) 1 => H (Γ (t.1, u))) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro ⟨s₀, hs₀⟩
      obtain ⟨sk, hskF, hs₀k⟩ := mem_iUnion₂.mp (hF hs₀)
      have huk : u ∈ ball (0 : ℂ) (ρ' sk.1 sk.2) := ball_subset_ball (Finset.inf'_le _ hskF) hu
      have hopen : {t : Icc (0 : ℝ) 1 | t.1 ∈ ball sk.1 (δ sk.1 sk.2)} ∈
          nhds (⟨s₀, hs₀⟩ : Icc (0 : ℝ) 1) :=
        (isOpen_ball.preimage continuous_subtype_val).mem_nhds hs₀k
      refine Filter.mem_of_superset hopen fun ⟨s, hs⟩ hsk => ?_
      have h1 := hΓeq sk.1 sk.2 s ⟨hs, hsk⟩ u huk
      have h0 := hΓeq sk.1 sk.2 s₀ ⟨hs₀, hs₀k⟩ u huk
      change H (Γ (s, u)) = H (Γ (s₀, u))
      rw [h1.2.2, h0.2.2, chart_H_const (hΨode sk.1 sk.2) h1.1 h1.2.1,
        chart_H_const (hΨode sk.1 sk.2) h0.1 h0.2.1]
    have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have he := hloc.apply_eq_of_isPreconnected isPreconnected_univ
      (mem_univ ⟨1, zero_le_one, le_rfl⟩) (mem_univ ⟨0, le_rfl, zero_le_one⟩)
    have hΓu := hΓe u (ball_subset_ball hρ₂_le hu)
    simpa [hΓu.1, hΓu.2] using he
  have hσ0d : DifferentiableAt ℂ σ 0 := hσd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hrσ))
  obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_self hrσ))
      ((continuous_fst.continuousAt.comp hσ0d.continuousAt).preimage_mem_nhds
        (isOpen_ne.mem_nhds (by simpa [hσ0] using hp1)))
  have hHσ_diff : DifferentiableOn ℂ (fun u => H (σ u)) (ball 0 r₁) := fun u hu => by
    have hσu := hσd.differentiableAt (isOpen_ball.mem_nhds (hr₁s hu).1)
    exact (((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiableAt.comp u hσu).div
      (((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiableAt.comp u hσu).pow 2)
      (pow_ne_zero 2 (hr₁s hu).2)).differentiableWithinAt
  have hHσ_ana : AnalyticAt ℂ (fun u => H (σ u)) 0 :=
    hHσ_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr₁))
  let c : ℂ := ((deriv σ 0).2 * p.1 - (deriv σ 0).1 * (2 * p.2)) / p.1 ^ 3
  have hHσ_deriv : HasDerivAt (fun u => H (σ u)) c 0 := by
    have h1 : HasDerivAt (fun u => (σ u).1) (deriv σ 0).1 0 :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hσ0d.hasDerivAt
    have h2 : HasDerivAt (fun u => (σ u).2) (deriv σ 0).2 0 :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hσ0d.hasDerivAt
    refine (h2.fun_div (h1.fun_pow 2) (pow_ne_zero 2 (by rwa [hσ0]))).congr_deriv ?_
    rw [hσ0]; dsimp only [c]; field_simp [hp1]; ring
  have hHσ_strict : HasStrictDerivAt (fun u => H (σ u)) c 0 := by
    have hs := hHσ_ana.hasStrictDerivAt
    rwa [hs.hasDerivAt.unique hHσ_deriv] at hs
  have hc : c ≠ 0 := div_ne_zero
    (fun h0 => hσt (by simp only [X0]; linear_combination -h0)) (pow_ne_zero 3 hp1)
  have hhc : ContinuousAt h 0 :=
    (hhd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).continuousAt
  have hb : ∀ᶠ u in nhds (0 : ℂ),
      ‖H (σ (h u)) - H (σ u) - (h u - u) * c‖ ≤ (‖c‖ / 2) * ‖h u - u‖ := by
    have h0 := hHσ_strict.isLittleO.bound (half_pos (norm_pos_iff.mpr hc))
    have ht : Filter.Tendsto (fun u => (h u, u)) (nhds (0 : ℂ)) (nhds (0, 0)) := by
      simpa [hh0] using (hhc.prodMk continuousAt_id).tendsto
    simpa [smul_eq_mul] using ht.eventually h0
  have hev : ∀ᶠ u in nhds (0 : ℂ), h u = u :=
    (hb.and (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hρ₂)) hHeq)).mono
      fun u ⟨hbu, heu⟩ => by
        rw [heu, sub_self, zero_sub, norm_neg, norm_mul] at hbu
        exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (h u - u), norm_pos_iff.mpr hc]))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨u, hu, hne⟩ := hnt ε hε
  exact hne (hball (by simpa [mem_ball] using hu))

private lemma hasDerivAt_cexp_two (a z : ℂ) :
    HasDerivAt (fun w => exp (a + 2 * w)) (2 * exp (a + 2 * z)) z := by
  simpa [mul_comm] using (((hasDerivAt_id z).const_mul 2).const_add a).cexp

private lemma isLeafPath_zero_exp (a b : ℂ) :
    IsLeafPath X0 (fun s : ℝ => (0, exp (a + b * s))) := by
  refine ⟨(continuous_const.prodMk (continuous_exp.comp
    (continuous_const.add (continuous_const.mul continuous_ofReal)))).continuousOn,
    fun s _ h0 => by have := congr_arg Prod.snd h0; simp [X0, exp_ne_zero] at this, fun s₀ _ => ?_⟩
  refine ⟨1, one_pos, 1 + ‖b‖, by positivity,
    fun z => (0, exp (a + b * s₀ + 2 * z)), fun s => b * ((s : ℂ) - s₀) / 2,
    by simp, fun z _ => by simpa [X0] using (hasDerivAt_const z (0 : ℂ)).prodMk (hasDerivAt_cexp_two _ z),
    ((continuous_const.mul (continuous_ofReal.sub continuous_const)).div_const 2).continuousOn,
    by simp, fun s ⟨_, hsb⟩ => ⟨?_, Prod.ext rfl (by simp only; congr 1; ring)⟩⟩
  rw [mem_ball, dist_zero_right, norm_div, norm_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs, norm_ofNat]
  have hd : |s - s₀| < 1 := by simpa [mem_ball, Real.dist_eq] using hsb
  nlinarith [abs_nonneg (s - s₀), norm_nonneg b]

private lemma leaf_intersects_real_of_fst_eq_zero {p₀ : ℂ × ℂ} (hne : X0 p₀ ≠ 0) (hp1 : p₀.1 = 0) :
    (((0 : ℝ) : ℂ), ((1 : ℝ) : ℂ)) ∈ Leaf X0 p₀ := by
  have hp2 : p₀.2 ≠ 0 := fun h2 => hne (Prod.ext (by simp [X0, hp1]) (by simp [X0, h2]))
  refine ⟨_, isLeafPath_zero_exp (log p₀.2) (-log p₀.2),
    Prod.ext (by simp [hp1]) (by simp [exp_log hp2]), Prod.ext rfl (by simp)⟩

private lemma isComplexLimitCycle_01 : IsComplexLimitCycle X0 (0, 1) := by
  have hX01 : X0 (0, 1) ≠ 0 := by intro h; simpa [X0] using congr_arg Prod.snd h
  refine ⟨hX01, (0, 1), ⟨_, isLeafPath_zero_exp 0 0, by simp, by simp⟩,
    fun s => (0, exp (0 + 2 * Real.pi * I * s)), fun u => (u, 1), fun u => -u,
    isLeafPath_zero_exp 0 (2 * Real.pi * I), by simp, by simp [exp_two_pi_mul_I], ?_, ?_, ?_⟩
  · refine ⟨1, one_pos, (differentiable_id.prodMk (differentiable_const (1 : ℂ))).differentiableOn,
      rfl, ?_⟩
    have hd : HasDerivAt (fun u : ℂ => (u, (1 : ℂ))) (1, 0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 1)
    rw [hd.deriv]; simp [X0]
  · refine ⟨1, one_pos, differentiable_neg.differentiableOn, by simp,
      fun q => (q.2 * exp (Real.pi * I * (q.1 : ℂ)), exp (2 * Real.pi * I * (q.1 : ℂ))),
      ?_, fun s _ u _ h0 => by have := congr_arg Prod.snd h0; simp [X0, exp_ne_zero] at this,
      fun _ _ => by simp, fun u _ => ⟨by simp, by simp [exp_pi_mul_I, exp_two_pi_mul_I]⟩, ?_⟩
    · exact ((continuous_snd.mul (continuous_exp.comp
        (continuous_const.mul (continuous_ofReal.comp continuous_fst)))).prodMk
        (continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp continuous_fst)))).continuousOn
    · intro s₀ _
      refine ⟨1, one_pos, 4, by norm_num, 1, one_pos, le_rfl,
        fun tw => (tw.2 * exp tw.1, exp (2 * Real.pi * I * s₀ + 2 * tw.1)),
        fun su => Real.pi * I * ((su.1 : ℂ) - s₀),
        fun u => u * exp (Real.pi * I * s₀),
        ((differentiable_snd.mul differentiable_fst.cexp).prodMk
          (((differentiable_const _).add (differentiable_fst.const_mul 2)).cexp)).differentiableOn,
        by simp, fun t _ w _ => by
          simpa [X0] using ((hasDerivAt_exp t).const_mul w).prodMk (hasDerivAt_cexp_two _ t),
        ?_, (continuous_const.mul
          ((continuous_ofReal.comp continuous_fst).sub continuous_const)).continuousOn,
        (continuous_id.mul continuous_const).continuousOn, by simp, by simp, ?_⟩
      · have hd1 : HasDerivAt (fun z : ℂ => ((0 : ℂ) * exp z, exp (2 * Real.pi * I * s₀ + 2 * z)))
            (0, 2 * exp (2 * Real.pi * I * s₀)) 0 :=
          HasDerivAt.prodMk (by simpa using hasDerivAt_const (0 : ℂ) (0 : ℂ))
            (by simpa using hasDerivAt_cexp_two _ 0)
        have hd2 : HasDerivAt (fun w : ℂ => (w * exp 0, exp (2 * Real.pi * I * s₀ + 2 * 0)))
            (1, 0) 0 :=
          HasDerivAt.prodMk (by simpa using hasDerivAt_id' (0 : ℂ)) (hasDerivAt_const 0 _)
        rw [hd1.deriv, hd2.deriv]; simp [exp_ne_zero]
      · intro s ⟨_, hsb⟩ u hu
        refine ⟨?_, ?_, Prod.ext (by simp only [mul_assoc, ← Complex.exp_add]; congr 2; ring)
          (by simp only; congr 1; ring)⟩
        · rw [mem_ball, dist_zero_right, norm_mul, norm_mul, ← ofReal_sub, norm_real, norm_real,
            norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
          have hd : |s - s₀| < 1 := by simpa [mem_ball, Real.dist_eq] using hsb
          nlinarith [Real.pi_lt_four, Real.pi_pos, abs_nonneg (s - s₀)]
        · rw [mem_ball, dist_zero_right, norm_mul]
          have he : ‖exp (Real.pi * I * (s₀ : ℂ))‖ = 1 := by
            have : Real.pi * I * (s₀ : ℂ) = ((Real.pi * s₀ : ℝ) : ℂ) * I := by push_cast; ring
            rw [this, norm_exp_ofReal_mul_I]
          have hu' : ‖u‖ < 1 := by simpa [mem_ball, dist_zero_right] using hu
          rw [he, mul_one]; linarith
  · intro ε hε
    refine ⟨((ε / 2 : ℝ) : ℂ), ?_, fun h => by
      have := congr_arg Complex.re h; simp at this; linarith⟩
    rw [mem_ball, dist_zero_right, norm_real, Real.norm_of_nonneg (half_pos hε).le]
    linarith

end OMA.P_mo_414036

theorem OMA.solution : type_of% @OMA.S_mo_414036.main := by
  refine ⟨OMA.P_mo_414036.P0, OMA.P_mo_414036.Q0, OMA.P_mo_414036.isRelPrime_P0_Q0, ?_, ?_⟩
  · rw [OMA.P_mo_414036.evalVec_P0_Q0]
    exact ⟨(0, 1), OMA.P_mo_414036.isComplexLimitCycle_01⟩
  · rw [OMA.P_mo_414036.evalVec_P0_Q0]
    intro p₀ hp₀
    by_cases h1 : p₀.1 = 0
    · exact ⟨0, 1, OMA.P_mo_414036.leaf_intersects_real_of_fst_eq_zero hp₀.1 h1⟩
    · exact (OMA.P_mo_414036.not_isComplexLimitCycle_of_fst_ne_zero h1 hp₀).elim
