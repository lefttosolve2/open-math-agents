import OMAStatements.S_mo_295287

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

namespace OMA.R_mo_295287_R1
open Filter MeasureTheory Topology
open scoped InnerProductSpace
open OMA.S_mo_295287

lemma unit_decomp (u w : E 1) (hu : ‖u‖ = 1) : w = ⟪u, w⟫_ℝ • u := by
  have h0 : u 0 * u 0 = 1 := by
    have h : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply] at h
    simpa [mul_comm] using h
  ext i
  fin_cases i
  simp [PiLp.inner_apply]
  linear_combination (-(w.ofLp 0)) * h0

lemma contract {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : V → V) (D : Set V)
    (p : V) (L : V →L[ℝ] V) (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) (hL : ∀ v, ‖L v‖ ≤ r * ‖v‖)
    (hD : Set.MapsTo F D D) (hp : F p = p) (hd : HasFDerivWithinAt F L D p) :
    ∃ δ > 0, ∀ y ∈ D, ‖y - p‖ < δ → Tendsto (fun k => F^[k] y) atTop (𝓝 p) := by
  have hε : (0:ℝ) < (1 - r) / 2 := by linarith
  have h1 := hd.isLittleO.def hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨δ, hδ, hδ'⟩ := h1
  refine ⟨δ, hδ, fun y hy hyδ => ?_⟩
  set ρ := (1 + r) / 2 with hρ
  have step : ∀ x ∈ D, ‖x - p‖ < δ → ‖F x - p‖ ≤ ρ * ‖x - p‖ := by
    intro x hx hxδ
    have := hδ' (by rwa [dist_eq_norm]) hx
    rw [hp] at this
    have e : F x - p = (F x - p - L (x - p)) + L (x - p) := by abel
    rw [e]
    calc ‖(F x - p - L (x - p)) + L (x - p)‖ ≤ ‖F x - p - L (x - p)‖ + ‖L (x - p)‖ :=
          norm_add_le _ _
      _ ≤ (1 - r) / 2 * ‖x - p‖ + r * ‖x - p‖ := add_le_add this (hL _)
      _ = ρ * ‖x - p‖ := by rw [hρ]; ring
  have hρ0 : 0 ≤ ρ := by rw [hρ]; linarith
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have ind : ∀ k : ℕ, F^[k] y ∈ D ∧ ‖F^[k] y - p‖ ≤ ρ ^ k * ‖y - p‖ := by
    intro k
    induction k with
    | zero => simp [hy]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hlt : ‖F^[k] y - p‖ < δ := by
        calc ‖F^[k] y - p‖ ≤ ρ ^ k * ‖y - p‖ := ih.2
          _ ≤ 1 * ‖y - p‖ := by
              apply mul_le_mul_of_nonneg_right (pow_le_one₀ hρ0 hρ1.le) (norm_nonneg _)
          _ < δ := by rw [one_mul]; exact hyδ
      refine ⟨hD ih.1, ?_⟩
      calc ‖F (F^[k] y) - p‖ ≤ ρ * ‖F^[k] y - p‖ := step _ ih.1 hlt
        _ ≤ ρ * (ρ ^ k * ‖y - p‖) := mul_le_mul_of_nonneg_left ih.2 hρ0
        _ = ρ ^ (k + 1) * ‖y - p‖ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k : ℕ => ρ ^ k * ‖y - p‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const ‖y - p‖
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => (ind k).2) hlim

lemma key (f : E 1 → E 1) (hfD : Set.MapsTo f (Metric.closedBall 0 1) (Metric.closedBall 0 1))
    (hdiff : DifferentiableOn ℝ f (Metric.closedBall 0 1))
    (hω : ∀ x ∈ Metric.ball (0 : E 1) 1, ∃ y ∈ Metric.ball (0 : E 1) 1,
      MapClusterPt y atTop (fun k : ℕ => f^[k] x))
    (p : E 1) (hp : ‖p‖ = 1) (hfp : ‖f p‖ = 1) (hpp : f (f p) = p)
    (hc : |⟪f p, fderivWithin ℝ f (Metric.closedBall 0 1) p p⟫_ℝ *
      ⟪f (f p), fderivWithin ℝ f (Metric.closedBall 0 1) (f p) (f p)⟫_ℝ| < 1) : False := by
  set D : Set (E 1) := Metric.closedBall 0 1 with hDdef
  set L1 := fderivWithin ℝ f D p with hL1
  set L2 := fderivWithin ℝ f D (f p) with hL2
  set c1 := ⟪f p, L1 p⟫_ℝ with hc1
  set c2 := ⟪f (f p), L2 (f p)⟫_ℝ with hc2
  have hpD : p ∈ D := by simp [hDdef, hp]
  have hfpD : f p ∈ D := hfD hpD
  have hd : HasFDerivWithinAt (f^[2]) (L2.comp L1) D p := by
    have := (hdiff (f p) hfpD).hasFDerivWithinAt.comp p (hdiff p hpD).hasFDerivWithinAt hfD
    simpa [Function.comp_def] using this
  have hffp : ‖f (f p)‖ = 1 := by rw [hpp]; exact hp
  have hL : ∀ v, ‖(L2.comp L1) v‖ ≤ |c1 * c2| * ‖v‖ := by
    intro v
    have e1 : L1 p = c1 • f p := unit_decomp (f p) (L1 p) hfp
    have e2 : L2 (f p) = c2 • f (f p) := unit_decomp (f (f p)) (L2 (f p)) hffp
    have ev : v = ⟪p, v⟫_ℝ • p := unit_decomp p v hp
    have : (L2.comp L1) v = (⟪p, v⟫_ℝ * c1 * c2) • f (f p) := by
      rw [ContinuousLinearMap.comp_apply, ev, map_smul, e1, map_smul, map_smul, e2, smul_smul,
        smul_smul, ← ev]
    rw [this, norm_smul, hffp, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hcs : |⟪p, v⟫_ℝ| ≤ ‖v‖ := by
      have := abs_real_inner_le_norm p v
      rwa [hp, one_mul] at this
    nlinarith [abs_nonneg c1, abs_nonneg c2, abs_nonneg ⟪p, v⟫_ℝ,
      mul_nonneg (abs_nonneg c1) (abs_nonneg c2)]
  obtain ⟨δ, hδ, hconv⟩ := contract (f^[2]) D p (L2.comp L1) |c1 * c2| (abs_nonneg _) hc hL
    (hfD.iterate 2) (by simpa using hpp) hd
  set t : ℝ := min (δ / 2) (1 / 2) with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 / 2 := min_le_right _ _
  have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set y : E 1 := (1 - t) • p with hy
  have hynorm : ‖y‖ = 1 - t := by
    rw [hy, norm_smul, hp, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hyD : y ∈ D := by simp only [hDdef, Metric.mem_closedBall, dist_zero_right]; linarith
  have hyB : y ∈ Metric.ball (0 : E 1) 1 := by
    simp only [Metric.mem_ball, dist_zero_right]; linarith
  have hyp : ‖y - p‖ < δ := by
    have : y - p = (-t) • p := by rw [hy, sub_smul, one_smul, neg_smul]; abel
    rw [this, norm_smul, hp, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
    exact htδ
  have hlim := hconv y hyD hyp
  have hmemD : ∀ k, (f^[2])^[k] y ∈ D := fun k => (hfD.iterate 2).iterate k hyD
  have hlim2 : Tendsto (fun k => f ((f^[2])^[k] y)) atTop (𝓝 (f p)) := by
    have hw : Tendsto (fun k => (f^[2])^[k] y) atTop (𝓝[D] p) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hmemD⟩
    exact ((hdiff p hpD).continuousWithinAt.tendsto).comp hw
  have hn1 : Tendsto (fun k => ‖(f^[2])^[k] y‖) atTop (𝓝 1) := by
    rw [← hp]; exact hlim.norm
  have hn2 : Tendsto (fun k => ‖f ((f^[2])^[k] y)‖) atTop (𝓝 1) := by
    rw [← hfp]; exact hlim2.norm
  obtain ⟨z, hzB, hz⟩ := hω y hyB
  have hz1 : ‖z‖ < 1 := by simpa using hzB
  set ε := (1 - ‖z‖) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have ev1 := hn1.eventually (lt_mem_nhds (show 1 - ε < 1 by linarith))
  have ev2 := hn2.eventually (lt_mem_nhds (show 1 - ε < 1 by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ev1.and ev2)
  have hfr := hz.frequently (Metric.ball_mem_nhds z hε0)
  obtain ⟨m, hm, hmz⟩ := frequently_atTop.1 hfr (2 * N)
  have hmz' : ‖f^[m] y‖ < 1 - ε := by
    have h1 : dist (f^[m] y) z < ε := hmz
    rw [dist_eq_norm] at h1
    have h2 : ‖f^[m] y‖ ≤ ‖z‖ + ‖f^[m] y - z‖ := by
      have := norm_add_le z (f^[m] y - z); simpa [add_sub_cancel] using this
    rw [hε] at h1 ⊢; linarith
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' m
  · have hkN : N ≤ k := by omega
    have : f^[m] y = (f^[2])^[k] y := by rw [hk, Function.iterate_mul]
    rw [this] at hmz'
    linarith [(hN k hkN).1]
  · have hkN : N ≤ k := by omega
    have : f^[m] y = f ((f^[2])^[k] y) := by
      rw [hk, Function.iterate_succ_apply', Function.iterate_mul]
    rw [this] at hmz'
    linarith [(hN k hkN).2]

lemma log_abs_neg {a : ℝ} (h : Real.log |a| < 0) : |a * a| < 1 := by
  by_contra hc
  push Not at hc
  have ha : 1 ≤ |a| := by
    by_contra h2; push Not at h2
    rw [abs_mul] at hc; nlinarith [abs_nonneg a]
  linarith [Real.log_nonneg ha]

lemma log_abs_add_neg {a b : ℝ} (h : Real.log |a| + Real.log |b| < 0) : |a * b| < 1 := by
  by_contra hc
  push Not at hc
  have ha : a ≠ 0 := by rintro rfl; simp at hc; linarith
  have hb : b ≠ 0 := by rintro rfl; simp at hc; linarith
  have hm := Real.log_mul (abs_ne_zero.2 ha) (abs_ne_zero.2 hb)
  rw [abs_mul] at hc
  linarith [Real.log_nonneg hc]

theorem case_one : ∀ (f g : E 1 → E 1),
    let D : Set (E 1) := Metric.closedBall 0 1
    let B : Set (E 1) := Metric.ball 0 1
    let S : Set (E 1) := Metric.sphere 0 1
    Set.BijOn f D D →
    Set.LeftInvOn g f D →
    ContDiffOn ℝ 1 f D →
    ContDiffOn ℝ 1 g D →
    Set.MapsTo f S S →
    (∀ x ∈ B, ∃ y ∈ B, MapClusterPt y atTop (fun k : ℕ => f^[k] x)) →
    ∀ (μ : Measure (E 1)) [IsProbabilityMeasure μ],
      (∀ᵐ x ∂μ, x ∈ S) →
      Ergodic f μ →
      0 ≤ ∫ x, logNormalMultiplier f x ∂μ := by
  intro f g D B S hbij _ hf _ hS hω μ _ hμS herg
  have hdiff : DifferentiableOn ℝ f D := hf.differentiableOn (by norm_num)
  have hSD : S ⊆ D := Metric.sphere_subset_closedBall
  have hinj : Set.InjOn f S := hbij.injOn.mono hSD
  set e : E 1 := EuclideanSpace.single 0 1 with he
  have hen : ‖e‖ = 1 := by simp [he]
  have heS : e ∈ S := by simp [S, hen]
  have hmeS : -e ∈ S := by simp [S, hen]
  have hne : e ≠ -e := by
    intro h
    have : e = 0 := by
      have h2 : (2:ℝ) • e = 0 := by rw [two_smul]; nth_rewrite 2 [h]; simp
      exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
    rw [this] at hen; simp at hen
  have two : ∀ x ∈ S, x = e ∨ x = -e := by
    intro x hx
    have hxn : ‖x‖ = 1 := by simpa [S] using hx
    have hd := unit_decomp e x hen
    have : |⟪e, x⟫_ℝ| = 1 := by
      rw [hd, norm_smul, hen, mul_one, Real.norm_eq_abs] at hxn; exact hxn
    rcases abs_eq (zero_le_one) |>.1 this with h | h
    · left; rw [hd, h, one_smul]
    · right; rw [hd, h, neg_one_smul]
  have hSeq : S = ((({e, -e} : Finset (E 1))) : Set (E 1)) := by
    ext x; constructor
    · intro hx; rcases two x hx with h | h <;> simp [h]
    · intro hx; simp at hx; rcases hx with h | h <;> rw [h]; exacts [heS, hmeS]
  have hSmeas : MeasurableSet S := Metric.isClosed_sphere.measurableSet
  have hμr : μ.restrict S = μ := Measure.restrict_eq_self_of_ae_mem hμS
  set φ := fun x => logNormalMultiplier f x with hφ
  by_cases hint : Integrable φ μ
  swap
  · rw [integral_undef hint]
  have hsum : ∫ x, φ x ∂μ = μ.real {e} * φ e + μ.real {-e} * φ (-e) := by
    have h1 : ∫ x, φ x ∂μ = ∫ x in S, φ x ∂μ := by rw [hμr]
    rw [h1, hSeq, setIntegral_finset _ hint.integrableOn, Finset.sum_pair hne]
    simp only [smul_eq_mul]
  rw [hsum]
  have hfS : ∀ x ∈ S, ‖f x‖ = 1 := fun x hx => by simpa [S] using hS hx
  have hnS : ∀ x ∈ S, ‖x‖ = 1 := fun x hx => by simpa [S] using hx
  have hkey := fun p hp hpp hc => key f hbij.mapsTo hdiff hω p (hnS p hp) (hfS p hp) hpp hc
  have hφdef : ∀ x, φ x =
      Real.log |⟪f x, fderivWithin ℝ f (Metric.closedBall 0 1) x x⟫_ℝ| := fun x => rfl
  by_contra hneg
  push Not at hneg
  rcases two (f e) (hS heS) with hfe | hfe
  · have hfme : f (-e) = -e := by
      rcases two (f (-e)) (hS hmeS) with h | h
      · exact absurd (hinj hmeS heS (h.trans hfe.symm)) (Ne.symm hne)
      · exact h
    have : φ e < 0 ∨ φ (-e) < 0 := by
      by_contra h; push Not at h
      have := mul_nonneg (measureReal_nonneg (μ := μ) (s := {e})) h.1
      have := mul_nonneg (measureReal_nonneg (μ := μ) (s := {-e})) h.2
      linarith
    rcases this with h | h
    · have h' := h
      rw [hφdef, hfe] at h'
      apply hkey e heS (by rw [hfe, hfe])
      rw [hfe, hfe]; exact log_abs_neg h'
    · have h' := h
      rw [hφdef, hfme] at h'
      apply hkey (-e) hmeS (by rw [hfme, hfme])
      rw [hfme, hfme]; exact log_abs_neg h'
  · have hfme : f (-e) = e := by
      rcases two (f (-e)) (hS hmeS) with h | h
      · exact h
      · exact absurd (hinj hmeS heS (h.trans hfe.symm)) (Ne.symm hne)
    have hw : μ.real {e} = μ.real {-e} := by
      have hpre := herg.toMeasurePreserving.measure_preimage
        (s := {e}) (measurableSet_singleton e).nullMeasurableSet
      have hset : f ⁻¹' {e} ∩ S = {-e} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          rcases two x h2 with h | h
          · rw [h, hfe] at h1; exact absurd h1.symm hne
          · exact h
        · rintro rfl; exact ⟨hfme, hmeS⟩
      have : μ (f ⁻¹' {e}) = μ {-e} := by
        rw [show μ (f ⁻¹' {e}) = μ.restrict S (f ⁻¹' {e}) by rw [hμr],
          Measure.restrict_apply' hSmeas, hset]
      simp only [measureReal_def]; rw [← hpre, this]
    rw [hw] at hneg
    have hpos : φ e + φ (-e) < 0 := by
      by_contra h; push Not at h
      have := mul_nonneg (measureReal_nonneg (μ := μ) (s := {-e})) h
      linarith
    rw [hφdef, hφdef, hfe] at hpos
    apply hkey e heS (by rw [hfe, hfme])
    rw [hfe]; exact log_abs_add_neg hpos


/-- The planar case n = 2 of the question. -/
def H1 : Prop := ∀ (f g : E 2 → E 2),
    let D : Set (E 2) := Metric.closedBall 0 1
    let B : Set (E 2) := Metric.ball 0 1
    let S : Set (E 2) := Metric.sphere 0 1
    Set.BijOn f D D →
    Set.LeftInvOn g f D →
    ContDiffOn ℝ 1 f D →
    ContDiffOn ℝ 1 g D →
    Set.MapsTo f S S →
    (∀ x ∈ B, ∃ y ∈ B, MapClusterPt y atTop (fun k : ℕ => f^[k] x)) →
    ∀ (μ : Measure (E 2)) [IsProbabilityMeasure μ],
      (∀ᵐ x ∂μ, x ∈ S) →
      Ergodic f μ →
      0 ≤ ∫ x, logNormalMultiplier f x ∂μ

/-- The case of dimension n at least 3. -/
def H2 : Prop := ∀ (n : ℕ), 3 ≤ n → ∀ (f g : E n → E n),
    let D : Set (E n) := Metric.closedBall 0 1
    let B : Set (E n) := Metric.ball 0 1
    let S : Set (E n) := Metric.sphere 0 1
    Set.BijOn f D D →
    Set.LeftInvOn g f D →
    ContDiffOn ℝ 1 f D →
    ContDiffOn ℝ 1 g D →
    Set.MapsTo f S S →
    (∀ x ∈ B, ∃ y ∈ B, MapClusterPt y atTop (fun k : ℕ => f^[k] x)) →
    ∀ (μ : Measure (E n)) [IsProbabilityMeasure μ],
      (∀ᵐ x ∂μ, x ∈ S) →
      Ergodic f μ →
      0 ≤ ∫ x, logNormalMultiplier f x ∂μ

/-- The case n = 1 is proved above (`case_one`); the general statement reduces to n = 2 and
n at least 3. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_295287.main := by
  intro h1 h2 n hn f g
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
  · exact case_one f g
  · exact h1 f g
  · exact h2 n h3 f g

end OMA.R_mo_295287_R1

example : OMA.R_mo_295287_R1.H1 → OMA.R_mo_295287_R1.H2 →
    type_of% @_root_.OMA.S_mo_295287.main := OMA.R_mo_295287_R1.main

