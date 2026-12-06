import OMAStatements.S_mo_432233

-- Credit: @andreafulcheri

open MeasureTheory
open scoped ContDiff

namespace OMA.S_mo_432233_aux

open OMA.S_mo_432233

private lemma fderiv_eq_zero_of_notMem_tsupport {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hx : x ∉ tsupport f) :
    fderiv ℝ f x = 0 := by
  have hev : f =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [hev.fderiv_eq]
  simp

private lemma deriv_eq_zero_of_notMem_tsupport
    {f : ℝ → ℝ} {x : ℝ} (hx : x ∉ tsupport f) :
    deriv f x = 0 := by
  have hev : f =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [hev.deriv_eq]
  simp

private lemma part1 :
    ∀ (n : ℕ) (b : Space n → Space n) (X : ℝ → Space n → Space n),
      (∃ K : NNReal, LipschitzWith K b) → IsFlow b X → weakSign 1 b X := by
  intro n b X ⟨K, hb⟩ ⟨hX_cont, hX_zero, hX_add, hX_deriv⟩ φ ⟨hφ_smooth, hφ_supp, _⟩
  let g : ℝ → Space n → ℝ := fun t x => timeTest φ t x + 1 * transportTest b φ t x
  let G : ℝ → Space n → ℝ := fun t x => g t (X t x)
  have hXt_cont : ∀ t : ℝ, Continuous (X t) := fun t =>
    hX_cont.comp (continuous_const.prodMk continuous_id)
  have hφ_fderiv_cont : Continuous (fderiv ℝ φ) :=
    hφ_smooth.continuous_fderiv (by simp)
  have hg_uncurry_cont : Continuous (Function.uncurry g) := by
    have h1 : Continuous (fun p : ℝ × Space n => fderiv ℝ φ p (1, 0)) :=
      hφ_fderiv_cont.clm_apply continuous_const
    have h2 : Continuous (fun p : ℝ × Space n => fderiv ℝ φ p (0, b p.2)) :=
      hφ_fderiv_cont.clm_apply (continuous_const.prodMk (hb.continuous.comp continuous_snd))
    exact h1.add (continuous_const.mul h2)
  have hg_cont : ∀ t : ℝ, Continuous (g t) := fun t =>
    hg_uncurry_cont.comp (continuous_const.prodMk continuous_id)
  have hG_uncurry_cont : Continuous (Function.uncurry G) :=
    hg_uncurry_cont.comp (continuous_fst.prodMk hX_cont)
  have h_inner_eq : ∀ t : ℝ, (∫ x : Space n, g t x ∂Measure.map (X t) volume) = ∫ x : Space n, G t x := by
    intro t
    exact integral_map (hXt_cont t).measurable.aemeasurable (hg_cont t).aestronglyMeasurable
  change (∫ t : ℝ, ∫ x : Space n, g t x ∂Measure.map (X t) volume) = 0
  simp_rw [h_inner_eq]
  have h_notMem_g : ∀ t x, (t, x) ∉ tsupport φ → g t x = 0 := by
    intro t x htx
    have hfd : fderiv ℝ φ (t, x) = 0 := fderiv_eq_zero_of_notMem_tsupport htx
    simp [g, timeTest, transportTest, hfd]
  have hG_supp_compact : HasCompactSupport (Function.uncurry G) := by
    let K1 : Set ℝ := Prod.fst '' tsupport φ
    let K2 : Set (Space n) := Prod.snd '' tsupport φ
    have hK1 : IsCompact K1 := hφ_supp.isCompact.image continuous_fst
    have hK2 : IsCompact K2 := hφ_supp.isCompact.image continuous_snd
    let K3 : Set (Space n) := Function.uncurry X '' (K1.image Neg.neg ×ˢ K2)
    have hK3 : IsCompact K3 := ((hK1.image continuous_neg).prod hK2).image hX_cont
    refine HasCompactSupport.of_support_subset_isCompact (hK1.prod hK3) ?_
    rintro ⟨t, x⟩ htx
    have hmem : (t, X t x) ∈ tsupport φ := by
      by_contra hnot
      exact htx (h_notMem_g t (X t x) hnot)
    refine ⟨⟨(t, X t x), hmem, rfl⟩, ⟨(-t, X t x), ⟨⟨t, ⟨(t, X t x), hmem, rfl⟩, rfl⟩, ⟨(t, X t x), hmem, rfl⟩⟩, ?_⟩⟩
    change X (-t) (X t x) = x
    rw [← hX_add, neg_add_cancel, hX_zero]
  have hG_int : Integrable (Function.uncurry G) (volume.prod volume) :=
    hG_uncurry_cont.integrable_of_hasCompactSupport hG_supp_compact
  rw [integral_integral_swap hG_int]
  have h_inner_zero : ∀ x : Space n, (∫ t : ℝ, G t x) = 0 := by
    intro x
    have hK1_bdd : Bornology.IsBounded (Prod.fst '' tsupport φ) :=
      (hφ_supp.isCompact.image continuous_fst).isBounded
    obtain ⟨R, hR⟩ := hK1_bdd.subset_closedBall (0 : ℝ)
    let R' : ℝ := max R 0
    let a : ℝ := -(R' + 1)
    let b' : ℝ := R' + 1
    have hR'_nonneg : 0 ≤ R' := le_max_right R 0
    have hab : a ≤ b' := by dsimp [a, b']; linarith
    have h_outside : ∀ t : ℝ, t ∉ Set.Ioo a b' → (t, X t x) ∉ tsupport φ := by
      intro t ht hmem
      have ht_ball := hR ⟨(t, X t x), hmem, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at ht_ball
      have hRR' : R ≤ R' := le_max_left R 0
      exact ht ⟨by dsimp [a]; linarith, by dsimp [b']; linarith⟩
    have ha_out : (a, X a x) ∉ tsupport φ := h_outside a (by dsimp [a, b']; intro h; linarith [h.1])
    have hb_out : (b', X b' x) ∉ tsupport φ := h_outside b' (by dsimp [a, b']; intro h; linarith [h.2])
    have hφa : φ (a, X a x) = 0 := image_eq_zero_of_notMem_tsupport ha_out
    have hφb : φ (b', X b' x) = 0 := image_eq_zero_of_notMem_tsupport hb_out
    have hG_zero_out : ∀ t ∉ Set.Ioc a b', G t x = 0 := by
      intro t ht
      have hnt : t ∉ Set.Ioo a b' := fun hoo => ht ⟨hoo.1, hoo.2.le⟩
      exact h_notMem_g t (X t x) (h_outside t hnt)
    have h_deriv : ∀ t ∈ Set.uIcc a b', HasDerivAt (fun r => φ (r, X r x)) (G t x) t := by
      intro t _
      have hφ_diff : HasFDerivAt φ (fderiv ℝ φ (t, X t x)) (t, X t x) :=
        (hφ_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h_pair : HasDerivAt (fun r => (r, X r x)) (1, b (X t x)) t :=
        (hasDerivAt_id t).prodMk (hX_deriv t x)
      have hc := hφ_diff.comp_hasDerivAt t h_pair
      have h_eq : G t x = fderiv ℝ φ (t, X t x) (1, b (X t x)) := by
        dsimp [G, g, timeTest, transportTest]
        have hvec : ((1 : ℝ), b (X t x)) = (1, 0) + (0, b (X t x)) := by ext <;> simp
        rw [hvec, map_add, one_mul]
      rw [h_eq]
      exact hc
    have hGx_cont : Continuous (fun t => G t x) :=
      hG_uncurry_cont.comp (continuous_id.prodMk continuous_const)
    calc
      (∫ t : ℝ, G t x) = ∫ t in Set.Ioc a b', G t x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hG_zero_out).symm
      _ = ∫ t in a..b', G t x := (intervalIntegral.integral_of_le hab).symm
      _ = φ (b', X b' x) - φ (a, X a x) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (hGx_cont.intervalIntegrable a b')
      _ = 0 := by rw [hφa, hφb, sub_zero]
  simp [h_inner_zero]

private lemma part2 :
    ∃ (b : ℝ → ℝ) (X : ℝ → ℝ → ℝ),
      LipschitzWith 1 b ∧ IsFlow b X ∧ ¬ weakSign (-1) b X := by
  refine ⟨id, fun t x => x * Real.exp t, LipschitzWith.id, ?_, ?_⟩
  · refine ⟨continuous_snd.mul (Real.continuous_exp.comp continuous_fst), ?_, ?_, ?_⟩
    · intro x; simp
    · intro s t x; simp [Real.exp_add]; ring
    · intro t x
      simpa [id] using (Real.hasDerivAt_exp t).const_mul x
  · intro hweak
    let ρ : ContDiffBump (2 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
    let η : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
    let φ : ℝ × ℝ → ℝ := fun p => ρ p.1 * η p.2
    have hφ_smooth : ContDiff ℝ ∞ φ :=
      (ρ.contDiff.comp contDiff_fst).mul (η.contDiff.comp contDiff_snd)
    have hφ_supp_sub : Function.support φ ⊆ Metric.closedBall (2 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℝ) 1 := by
      rintro ⟨t, x⟩ htx
      rw [Function.mem_support] at htx
      have ht0 : ρ t ≠ 0 := fun h => htx (by simp [φ, h])
      have hx0 : η x ≠ 0 := fun h => htx (by simp [φ, h])
      have ht_ball : t ∈ Metric.ball (2 : ℝ) 1 := by
        rw [← ρ.support_eq]
        exact ht0
      have hx_ball : x ∈ Metric.ball (0 : ℝ) 1 := by
        rw [← η.support_eq]
        exact hx0
      exact ⟨Metric.ball_subset_closedBall ht_ball, Metric.ball_subset_closedBall hx_ball⟩
    have h_box_compact : IsCompact (Metric.closedBall (2 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℝ) 1) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have h_box_closed : IsClosed (Metric.closedBall (2 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℝ) 1) :=
      Metric.isClosed_closedBall.prod Metric.isClosed_closedBall
    have hφ_test : IsTest φ := by
      refine ⟨hφ_smooth, HasCompactSupport.of_support_subset_isCompact h_box_compact hφ_supp_sub, ?_⟩
      refine (closure_minimal hφ_supp_sub h_box_closed).trans ?_
      rintro ⟨t, x⟩ ⟨ht, _⟩
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
      change 0 < t
      linarith
    have h_eq0 := hweak φ hφ_test
    have hρ_diff : Differentiable ℝ ρ := (ρ.contDiff : ContDiff ℝ ∞ ρ).differentiable (by simp)
    have hη_diff : Differentiable ℝ η := (η.contDiff : ContDiff ℝ ∞ η).differentiable (by simp)
    have hφ_diff : Differentiable ℝ φ := hφ_smooth.differentiable (by simp)
    have h_time : ∀ t x : ℝ, timeTest φ t x = deriv ρ t * η x := by
      intro t x
      have h1 : HasDerivAt (fun r => φ (r, x)) (timeTest φ t x) t := by
        have hp : HasDerivAt (fun r : ℝ => (r, x)) (1, 0) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
        exact hφ_diff.differentiableAt.hasFDerivAt.comp_hasDerivAt t hp
      have h2 : HasDerivAt (fun r => ρ r * η x) (deriv ρ t * η x) t :=
        hρ_diff.differentiableAt.hasDerivAt.mul_const (η x)
      exact h1.unique h2
    have h_trans : ∀ t x : ℝ, transportTest id φ t x = x * (ρ t * deriv η x) := by
      intro t x
      have h1 : HasDerivAt (fun y => φ (t, y)) (fderiv ℝ φ (t, x) (0, 1)) x := by
        have hp : HasDerivAt (fun y : ℝ => (t, y)) (0, 1) x :=
          (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
        exact hφ_diff.differentiableAt.hasFDerivAt.comp_hasDerivAt x hp
      have h2 : HasDerivAt (fun y => ρ t * η y) (ρ t * deriv η x) x :=
        hη_diff.differentiableAt.hasDerivAt.const_mul (ρ t)
      have hfd : fderiv ℝ φ (t, x) (0, 1) = ρ t * deriv η x := h1.unique h2
      have hvec : ((0 : ℝ), id x) = x • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      change fderiv ℝ φ (t, x) (0, id x) = _
      rw [hvec, map_smul, hfd, smul_eq_mul]
    let Iη : ℝ := ∫ u : ℝ, η u
    let Iρ : ℝ := ∫ t : ℝ, Real.exp (-t) * ρ t
    have hη_cont : Continuous η := η.continuous
    have hdη_cont : Continuous (deriv η) := (η.contDiff : ContDiff ℝ ∞ η).continuous_deriv (by simp)
    have hη_int : Integrable η := hη_cont.integrable_of_hasCompactSupport η.hasCompactSupport
    have hudη_supp : HasCompactSupport (fun u => u * deriv η u) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) 1) ?_
      intro u hu
      by_contra hnot
      have hnot_ts : u ∉ tsupport η := by
        have hsub : tsupport η ⊆ Metric.closedBall (0 : ℝ) 1 := by
          rw [η.tsupport_eq]
        exact fun h => hnot (hsub h)
      rw [Function.mem_support] at hu
      exact hu (by simp [deriv_eq_zero_of_notMem_tsupport hnot_ts])
    have hudη_int : Integrable (fun u => u * deriv η u) :=
      (continuous_id.mul hdη_cont).integrable_of_hasCompactSupport hudη_supp
    have h_ibp_η : (∫ u : ℝ, u * deriv η u) = -Iη := by
      have h_out : ∀ u ∉ Set.Ioc (-2 : ℝ) 2, 1 * η u + u * deriv η u = 0 := by
        intro u hu
        have hnot_ts : u ∉ tsupport η := by
          rw [η.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
          intro hle
          exact hu ⟨by linarith, by linarith⟩
        simp [image_eq_zero_of_notMem_tsupport hnot_ts, deriv_eq_zero_of_notMem_tsupport hnot_ts]
      have h_deriv : ∀ u ∈ Set.uIcc (-2 : ℝ) 2, HasDerivAt (fun y => y * η y) (1 * η u + u * deriv η u) u := by
        intro u _
        exact (hasDerivAt_id u).mul hη_diff.differentiableAt.hasDerivAt
      have hηm2 : η (-2) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        rw [η.tsupport_eq, Metric.mem_closedBall, Real.dist_eq]
        norm_num
      have hη2 : η 2 = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        rw [η.tsupport_eq, Metric.mem_closedBall, Real.dist_eq]
        norm_num
      have h_sum_zero : (∫ u : ℝ, 1 * η u + u * deriv η u) = 0 := by
        calc
          (∫ u : ℝ, 1 * η u + u * deriv η u)
              = ∫ u in Set.Ioc (-2 : ℝ) 2, 1 * η u + u * deriv η u :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero h_out).symm
          _ = ∫ u in (-2 : ℝ)..2, 1 * η u + u * deriv η u :=
            (intervalIntegral.integral_of_le (by norm_num)).symm
          _ = 2 * η 2 - (-2) * η (-2) :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
              ((continuous_const.mul hη_cont |>.add (continuous_id.mul hdη_cont)).intervalIntegrable (-2) 2)
          _ = 0 := by rw [hη2, hηm2]; ring
      have h_add : (∫ u : ℝ, 1 * η u + u * deriv η u) = Iη + ∫ u : ℝ, u * deriv η u := by
        simpa [one_mul, Iη] using integral_add hη_int hudη_int
      linarith
    have hρ_cont : Continuous ρ := ρ.continuous
    have hdρ_cont : Continuous (deriv ρ) := (ρ.contDiff : ContDiff ℝ ∞ ρ).continuous_deriv (by simp)
    have hρe_supp : HasCompactSupport (fun t => Real.exp (-t) * ρ t) :=
      HasCompactSupport.mul_left ρ.hasCompactSupport
    have hρe_int : Integrable (fun t => Real.exp (-t) * ρ t) :=
      ((Real.continuous_exp.comp continuous_neg).mul hρ_cont).integrable_of_hasCompactSupport hρe_supp
    have hdρe_supp : HasCompactSupport (fun t => Real.exp (-t) * deriv ρ t) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (2 : ℝ) 1) ?_
      intro t ht
      by_contra hnot
      have hnot_ts : t ∉ tsupport ρ := by
        rw [ρ.tsupport_eq]
        exact hnot
      rw [Function.mem_support] at ht
      exact ht (by simp [deriv_eq_zero_of_notMem_tsupport hnot_ts])
    have hdρe_int : Integrable (fun t => Real.exp (-t) * deriv ρ t) :=
      ((Real.continuous_exp.comp continuous_neg).mul hdρ_cont).integrable_of_hasCompactSupport hdρe_supp
    have h_ibp_ρ : (∫ t : ℝ, Real.exp (-t) * deriv ρ t) = Iρ := by
      have h_out : ∀ t ∉ Set.Ioc (0 : ℝ) 4, (-Real.exp (-t)) * ρ t + Real.exp (-t) * deriv ρ t = 0 := by
        intro t ht
        have hnot_ts : t ∉ tsupport ρ := by
          rw [ρ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le]
          intro hle
          exact ht ⟨by linarith, by linarith⟩
        simp [image_eq_zero_of_notMem_tsupport hnot_ts, deriv_eq_zero_of_notMem_tsupport hnot_ts]
      have h_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 4,
          HasDerivAt (fun r => Real.exp (-r) * ρ r) ((-Real.exp (-t)) * ρ t + Real.exp (-t) * deriv ρ t) t := by
        intro t _
        have hexp : HasDerivAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-t)) t := by
          convert (hasDerivAt_neg t).exp using 1
          ring
        exact hexp.mul hρ_diff.differentiableAt.hasDerivAt
      have hρ0 : ρ 0 = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        rw [ρ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq]
        norm_num
      have hρ4 : ρ 4 = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        rw [ρ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq]
        norm_num
      have h_sum_zero : (∫ t : ℝ, (-Real.exp (-t)) * ρ t + Real.exp (-t) * deriv ρ t) = 0 := by
        have hcont : Continuous (fun t => (-Real.exp (-t)) * ρ t + Real.exp (-t) * deriv ρ t) :=
          ((Real.continuous_exp.comp continuous_neg).neg.mul hρ_cont).add
            ((Real.continuous_exp.comp continuous_neg).mul hdρ_cont)
        calc
          (∫ t : ℝ, (-Real.exp (-t)) * ρ t + Real.exp (-t) * deriv ρ t)
              = ∫ t in Set.Ioc (0 : ℝ) 4, (-Real.exp (-t)) * ρ t + Real.exp (-t) * deriv ρ t :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero h_out).symm
          _ = ∫ t in (0 : ℝ)..4, (-Real.exp (-t)) * ρ t + Real.exp (-t) * deriv ρ t :=
            (intervalIntegral.integral_of_le (by norm_num)).symm
          _ = Real.exp (-4) * ρ 4 - Real.exp (-0) * ρ 0 :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (hcont.intervalIntegrable 0 4)
          _ = 0 := by rw [hρ4, hρ0]; ring
      have hneg_int : Integrable (fun t => (-Real.exp (-t)) * ρ t) := by
        simpa [neg_mul] using hρe_int.neg
      have h_add : (∫ t : ℝ, (-Real.exp (-t)) * ρ t + Real.exp (-t) * deriv ρ t) =
          -Iρ + ∫ t : ℝ, Real.exp (-t) * deriv ρ t := by
        have h1 : (∫ t : ℝ, (-Real.exp (-t)) * ρ t) = -Iρ := by
          simpa [neg_mul, Iρ] using integral_neg (fun t => Real.exp (-t) * ρ t)
        rw [integral_add hneg_int hdρe_int, h1]
      linarith
    have h_inner_eval : ∀ t : ℝ,
        (∫ x : ℝ, timeTest φ t x + (-1) * transportTest id φ t x ∂Measure.map (fun x => x * Real.exp t) volume) =
          (Real.exp (-t) * deriv ρ t + Real.exp (-t) * ρ t) * Iη := by
      intro t
      have hm : AEMeasurable (fun x : ℝ => x * Real.exp t) volume :=
        (continuous_id.mul continuous_const).measurable.aemeasurable
      have hc : Continuous (fun x : ℝ => timeTest φ t x + (-1) * transportTest id φ t x) := by
        simp_rw [h_time, h_trans]
        exact (continuous_const.mul hη_cont).add (continuous_const.mul (continuous_id.mul (continuous_const.mul hdη_cont)))
      rw [integral_map hm hc.aestronglyMeasurable]
      let f : ℝ → ℝ := fun u => deriv ρ t * η u - ρ t * (u * deriv η u)
      have h_eq_f : (fun x : ℝ => timeTest φ t (x * Real.exp t) + (-1) * transportTest id φ t (x * Real.exp t)) =
          fun x => f (x * Real.exp t) := by
        ext x
        rw [h_time, h_trans]
        dsimp [f]
        ring
      rw [h_eq_f, Measure.integral_comp_mul_right f (Real.exp t)]
      have h_abs : |(Real.exp t)⁻¹| = Real.exp (-t) := by
        rw [abs_of_pos (inv_pos.mpr (Real.exp_pos t)), Real.exp_neg]
      rw [h_abs, smul_eq_mul]
      have hf_int : (∫ u : ℝ, f u) = (deriv ρ t + ρ t) * Iη := by
        have h1 : Integrable (fun u => deriv ρ t * η u) := hη_int.const_mul _
        have h2 : Integrable (fun u => ρ t * (u * deriv η u)) := hudη_int.const_mul _
        dsimp [f]
        rw [integral_sub h1 h2, integral_const_mul, integral_const_mul, h_ibp_η]
        change deriv ρ t * Iη - ρ t * -Iη = (deriv ρ t + ρ t) * Iη
        ring
      rw [hf_int]
      ring
    simp_rw [h_inner_eval] at h_eq0
    have h_outer_eval :
        (∫ t : ℝ, (Real.exp (-t) * deriv ρ t + Real.exp (-t) * ρ t) * Iη) = 2 * Iρ * Iη := by
      have h_comm : (fun t => (Real.exp (-t) * deriv ρ t + Real.exp (-t) * ρ t) * Iη) =
          fun t => Iη * (Real.exp (-t) * deriv ρ t + Real.exp (-t) * ρ t) := by
        ext t; ring
      rw [h_comm, integral_const_mul, integral_add hdρe_int hρe_int, h_ibp_ρ]
      ring
    rw [h_outer_eval] at h_eq0
    have hIρ_pos : 0 < Iρ := by
      refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
        ((Real.continuous_exp.comp continuous_neg).mul hρ_cont) hρe_supp ?_ (x := 2) ?_
      · intro t
        exact mul_nonneg (Real.exp_nonneg _) ρ.nonneg
      · have hρ2 : ρ 2 = 1 := ρ.one_of_mem_closedBall (by simp [ρ])
        rw [hρ2, mul_one]
        exact ne_of_gt (Real.exp_pos _)
    have hIη_pos : 0 < Iη := by
      refine η.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
        η.hasCompactSupport (fun u => η.nonneg) (x := 0) ?_
      have hη0 : η 0 = 1 := η.one_of_mem_closedBall (by simp [η])
      rw [hη0]
      norm_num
    have h_pos : 0 < 2 * Iρ * Iη := by positivity
    linarith

end OMA.S_mo_432233_aux

theorem OMA.solution : type_of% @OMA.S_mo_432233.main :=
  ⟨OMA.S_mo_432233_aux.part1, OMA.S_mo_432233_aux.part2⟩
