import OMAStatements.S_mo_231663
import Mathlib

namespace OMA.P_mo_231663

open scoped Topology RealInnerProductSpace

lemma hasDerivAt_line_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x v : E} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv fun t : ℝ => f (x + t • v)) (iteratedFDeriv ℝ 2 f x ![v, v]) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun s : ℝ => f (x + s • v)) t := by
  let γ : ℝ → E := fun t => x + t • v
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t => by
    have h := (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)
    simpa [γ, Pi.add_def] using h
  have hγ_cont : Continuous γ := by fun_prop
  have hγ0 : γ 0 = x := by simp [γ]
  have hf_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hf_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (γ t) := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (γ t) :=
      hγ_cont.continuousAt.eventually (by simpa [hγ0] using hf_ev)
    filter_upwards [h1] with t ht
    exact ht.differentiableAt (by simp)
  have hcomp_deriv_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => f (γ s)) (fderiv ℝ f (γ t) v) t := by
    filter_upwards [hf_diff_ev] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hderiv_eq : (deriv fun s => f (γ s)) =ᶠ[𝓝 (0 : ℝ)] (fun t => fderiv ℝ f (γ t) v) := by
    filter_upwards [hcomp_deriv_ev] with t ht
    exact ht.deriv
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hL : HasDerivAt (fun t => fderiv ℝ f (γ t) v)
      (((fderiv ℝ (fderiv ℝ f) x) v) v) 0 := by
    have hcomp : HasDerivAt (fun t => fderiv ℝ f (γ t)) (fderiv ℝ (fderiv ℝ f) x v) 0 := by
      have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (γ 0) := by
        rw [hγ0]
        exact hfderiv_diff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 (hγ_deriv 0)
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hval : ((fderiv ℝ (fderiv ℝ f) x) v) v = iteratedFDeriv ℝ 2 f x ![v, v] := by
    rw [iteratedFDeriv_two_apply]
    rfl
  constructor
  · rw [← hval]
    exact hL.congr_of_eventuallyEq hderiv_eq
  · filter_upwards [hcomp_deriv_ev] with t ht
    exact ht.differentiableAt

lemma nonneg_iteratedFDeriv_two_of_isLocalMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x v : E} (hf : ContDiffAt ℝ 2 f x) (hmin : IsLocalMin f x) :
    0 ≤ iteratedFDeriv ℝ 2 f x ![v, v] := by
  by_contra hlt
  push Not at hlt
  let g : ℝ → ℝ := fun t => f (x + t • v)
  have hmin_g : IsLocalMin g 0 := by
    have hcont : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
    have h0 : x + (0 : ℝ) • v = x := by simp
    have hmin' : ∀ᶠ y in 𝓝 x, f x ≤ f y := hmin
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, f x ≤ f (x + t • v) :=
      hcont.eventually (by simpa [h0] using hmin')
    simpa [IsLocalMin, IsMinFilter, g, h0] using h1
  have hderiv0 : deriv g 0 = 0 := hmin_g.deriv_eq_zero
  obtain ⟨hd2, hdiff_ev⟩ := hasDerivAt_line_second (v := v) hf
  have hslope : Filter.Tendsto (fun t : ℝ => t⁻¹ * (deriv g t - deriv g 0))
      (𝓝[>] 0) (𝓝 (iteratedFDeriv ℝ 2 f x ![v, v])) := by
    have hle : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono 0 (fun _ ht => ne_of_gt ht)
    have h := (hasDerivAt_iff_tendsto_slope.mp hd2).mono_left hle
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [slope, smul_eq_mul, sub_zero, g]
  have hneg_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, deriv g t < 0 := by
    have hlt_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (deriv g t - deriv g 0) < 0 :=
      hslope.eventually (gt_mem_nhds hlt)
    filter_upwards [hlt_ev, self_mem_nhdsWithin] with t ht htpos
    rw [hderiv0, sub_zero] at ht
    have htpos' : (0 : ℝ) < t := htpos
    nlinarith [inv_pos.mpr htpos', mul_inv_cancel₀ (ne_of_gt htpos')]
  have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, deriv g t < 0 ∧ DifferentiableAt ℝ g t ∧ g 0 ≤ g t := by
    refine hneg_ev.and ?_
    refine (hdiff_ev.filter_mono nhdsWithin_le_nhds).and ?_
    exact (hmin_g.filter_mono nhdsWithin_le_nhds)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hall
  obtain ⟨δ, hδpos, hδ⟩ := hall
  have hdiff0 : DifferentiableAt ℝ g 0 := hdiff_ev.self_of_nhds
  have hcont_on : ContinuousOn g (Set.Icc 0 (δ / 2)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · exact hdiff0.continuousAt.continuousWithinAt
    · have hmem : t ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
        ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos]; linarith [ht.2], htpos⟩
      exact (hδ hmem).2.1.continuousAt.continuousWithinAt
  have hdiff_on : DifferentiableOn ℝ g (Set.Ioo 0 (δ / 2)) := by
    intro t ht
    have hmem : t ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2], ht.1⟩
    exact (hδ hmem).2.1.differentiableWithinAt
  obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope g (by positivity : (0 : ℝ) < δ / 2) hcont_on hdiff_on
  have hc_mem : c ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2], hc.1⟩
  have hc_neg : deriv g c < 0 := (hδ hc_mem).1
  have hhalf_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (div_pos hδpos zero_lt_two)]; linarith,
      div_pos hδpos zero_lt_two⟩
  have hle : g 0 ≤ g (δ / 2) := (hδ hhalf_mem).2.2
  rw [hceq] at hc_neg
  have hnum_nonneg : 0 ≤ (g (δ / 2) - g 0) / (δ / 2 - 0) :=
    div_nonneg (sub_nonneg.mpr hle) (by linarith)
  linarith

lemma nonneg_laplacian_of_isLocalMin {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hmin : IsLocalMin f x) :
    0 ≤ Laplacian.laplacian f x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact Finset.sum_nonneg fun i _ => nonneg_iteratedFDeriv_two_of_isLocalMin hf hmin

lemma contDiff_norm_sub_sq {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) => ‖x - z‖ ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) => ‖x - z‖ ^ 2) =
      (fun x => inner ℝ (x - z) (x - z)) := by
    ext x
    rw [real_inner_self_eq_norm_sq]
  rw [heq]
  exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)

lemma laplacian_norm_sub_sq {n : ℕ} (z x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin n) => ‖y - z‖ ^ 2) x = 2 * (n : ℝ) := by
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ‖y - z‖ ^ 2
  have hq : ContDiff ℝ 2 q := contDiff_norm_sub_sq z
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis q
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  have hterm : ∀ i : Fin n,
      iteratedFDeriv ℝ 2 q x ![EuclideanSpace.basisFun (Fin n) ℝ i,
        EuclideanSpace.basisFun (Fin n) ℝ i] = 2 := by
    intro i
    let v := EuclideanSpace.basisFun (Fin n) ℝ i
    have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i
    have hd2 : HasDerivAt (deriv fun t : ℝ => q (x + t • v))
        (iteratedFDeriv ℝ 2 q x ![v, v]) 0 :=
      (hasDerivAt_line_second (x := x) (v := v) hq.contDiffAt).1
    have hpoly : ∀ t : ℝ, q (x + t • v) = ‖x - z‖ ^ 2 + 2 * inner ℝ (x - z) v * t + t ^ 2 := by
      intro t
      have h1 : x + t • v - z = (x - z) + t • v := by abel
      simp only [q, h1, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hv,
        mul_one, sq_abs]
      ring
    have hderiv1 : (deriv fun t : ℝ => q (x + t • v)) =
        fun t : ℝ => 2 * inner ℝ (x - z) v + 2 * t := by
      ext t
      have hhd : HasDerivAt (fun s : ℝ => q (x + s • v)) (2 * inner ℝ (x - z) v + 2 * t) t := by
        have hhd' : HasDerivAt (fun s : ℝ => ‖x - z‖ ^ 2 + 2 * inner ℝ (x - z) v * s + s ^ 2)
            (0 + 2 * inner ℝ (x - z) v * 1 + (2 * t ^ (2 - 1) * 1)) t := by
          exact ((hasDerivAt_const t _).add
            ((hasDerivAt_id t).const_mul (2 * inner ℝ (x - z) v))).add
            ((hasDerivAt_pow 2 t).congr_deriv (by ring))
        have hhd'' : HasDerivAt (fun s : ℝ => ‖x - z‖ ^ 2 + 2 * inner ℝ (x - z) v * s + s ^ 2)
            (2 * inner ℝ (x - z) v + 2 * t) t := by
          convert hhd' using 1
          ring
        exact hhd''.congr_of_eventuallyEq (Filter.Eventually.of_forall hpoly)
      exact hhd.deriv
    have hd2' : HasDerivAt (deriv fun t : ℝ => q (x + t • v)) 2 0 := by
      rw [hderiv1]
      have h := (hasDerivAt_const (0 : ℝ) (2 * inner ℝ (x - z) v)).add
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ))
      simpa only [Pi.add_def, id_eq, zero_add, mul_one] using h
    exact hd2.unique hd2'
  dsimp only
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  simp [mul_comm]

lemma minimum_principle {n : ℕ} (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_cont : ContinuousOn w (closure U))
    (hw_diff : ContDiffOn ℝ 2 w U)
    (hw_bdry : ∀ y ∈ frontier U, 0 ≤ w y)
    (hw_lap : ∀ y ∈ U, Laplacian.laplacian w y ≤ 0) :
    ∀ x ∈ U, 0 ≤ w x := by
  intro x hx
  have hcomp : IsCompact (closure U) := hUbdd.isCompact_closure
  obtain ⟨R, hR⟩ := hUbdd.closure.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hR_nonneg : 0 ≤ R := by
    have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := hR (subset_closure hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact le_trans (norm_nonneg x) hmem
  by_contra hneg
  push Not at hneg
  let ε : ℝ := (-w x) / (2 * (R ^ 2 + 1))
  have hεpos : 0 < ε := div_pos (neg_pos.mpr hneg) (by positivity)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => w y - ε * ‖y - 0‖ ^ 2
  have hg_cont : ContinuousOn g (closure U) := by
    refine hw_cont.sub ?_
    exact (continuous_const.mul (contDiff_norm_sub_sq 0).continuous).continuousOn
  have hne : (closure U).Nonempty := ⟨x, subset_closure hx⟩
  obtain ⟨y₀, hy₀_cl, hy₀_min⟩ := hcomp.exists_isMinOn hne hg_cont
  have hy₀_not_U : y₀ ∉ U := by
    intro hy₀U
    have hloc : IsLocalMin g y₀ := by
      rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
      refine ⟨U, hUopen.mem_nhds hy₀U, fun y hy => hy₀_min (subset_closure hy)⟩
    have hg_diff : ContDiffAt ℝ 2 g y₀ := by
      have hw_at : ContDiffAt ℝ 2 w y₀ := hw_diff.contDiffAt (hUopen.mem_nhds hy₀U)
      exact hw_at.sub (contDiffAt_const.mul (contDiff_norm_sub_sq 0).contDiffAt)
    have hlap_nonneg : 0 ≤ Laplacian.laplacian g y₀ :=
      nonneg_laplacian_of_isLocalMin hg_diff hloc
    have hlap_g : Laplacian.laplacian g y₀ =
        Laplacian.laplacian w y₀ - ε * (2 * (n : ℝ)) := by
      have hw_at : ContDiffAt ℝ 2 w y₀ := hw_diff.contDiffAt (hUopen.mem_nhds hy₀U)
      have hq_at : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) => ‖y - 0‖ ^ 2) y₀ :=
        (contDiff_norm_sub_sq 0).contDiffAt
      have hsub : Laplacian.laplacian (w - ε • fun y : EuclideanSpace ℝ (Fin n) => ‖y - 0‖ ^ 2) y₀ =
          Laplacian.laplacian w y₀ -
            Laplacian.laplacian (ε • fun y : EuclideanSpace ℝ (Fin n) => ‖y - 0‖ ^ 2) y₀ :=
        hw_at.laplacian_sub (hq_at.const_smul ε)
      have hsmul : Laplacian.laplacian (ε • fun y : EuclideanSpace ℝ (Fin n) => ‖y - 0‖ ^ 2) y₀ =
          ε * Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin n) => ‖y - 0‖ ^ 2) y₀ :=
        InnerProductSpace.laplacian_smul ε hq_at
      change Laplacian.laplacian (w - ε • fun y : EuclideanSpace ℝ (Fin n) => ‖y - 0‖ ^ 2) y₀ = _
      rw [hsub, hsmul, laplacian_norm_sub_sq]
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hw_le : Laplacian.laplacian w y₀ ≤ 0 := hw_lap y₀ hy₀U
    nlinarith
  have hy₀_fr : y₀ ∈ frontier U := by
    rw [frontier, hUopen.interior_eq]
    exact ⟨hy₀_cl, hy₀_not_U⟩
  have hgx : g y₀ ≤ g x := hy₀_min (subset_closure hx)
  have hwy₀ : 0 ≤ w y₀ := hw_bdry y₀ hy₀_fr
  have hy₀_norm : ‖y₀‖ ≤ R := by
    have hmem := hR hy₀_cl
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  have hy₀_sq : ‖y₀ - 0‖ ^ 2 ≤ R ^ 2 := by
    simp only [sub_zero]
    nlinarith [norm_nonneg y₀]
  have hx_sq : 0 ≤ ‖x - 0‖ ^ 2 := sq_nonneg _
  have hstep : w x ≥ -ε * R ^ 2 := by
    dsimp [g] at hgx
    nlinarith
  have hεR : ε * R ^ 2 < -w x := by
    dsimp [ε]
    have hdenom : (0 : ℝ) < 2 * (R ^ 2 + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom]
    nlinarith
  linarith

lemma disjoint_balls_dist_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hdisj : Disjoint (Metric.ball a R₁) (Metric.ball b R₂)) :
    R₁ + R₂ ≤ dist a b := by
  by_contra hlt
  push Not at hlt
  let t : ℝ := R₁ / (R₁ + R₂)
  let w : E := a + t • (b - a)
  have hsum : 0 < R₁ + R₂ := by linarith
  have hw1 : w ∈ Metric.ball a R₁ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : w - a = t • (b - a) := by simp [w]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm]
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hsum]
    nlinarith
  have hw2 : w ∈ Metric.ball b R₂ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : 1 - t = R₂ / (R₁ + R₂) := by
      dsimp [t]
      field_simp [ne_of_gt hsum]
      ring
    have hsub : w - b = -(1 - t) • (b - a) := by
      simp only [w]
      module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by rw [h1]; positivity),
      h1, ← dist_eq_norm, dist_comm]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hsum]
    nlinarith
  exact Set.disjoint_left.mp hdisj hw1 hw2

lemma smul_eq_of_norm_add_ge {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)} {d r : ℝ}
    (hu : ‖u‖ = d) (hv : ‖v‖ = r) (hge : d + r ≤ ‖u + v‖) :
    r • u = d • v := by
  have hd : 0 ≤ d := hu ▸ norm_nonneg u
  have hr : 0 ≤ r := hv ▸ norm_nonneg v
  have hsq : (d + r) ^ 2 ≤ ‖u + v‖ ^ 2 := by nlinarith [norm_nonneg (u + v)]
  rw [norm_add_sq_real, hu, hv] at hsq
  have hinner : d * r ≤ inner ℝ u v := by linarith
  have hmul_inner : (r * d) * (d * r) ≤ (r * d) * inner ℝ u v :=
    mul_le_mul_of_nonneg_left hinner (mul_nonneg hr hd)
  have hdiff_sq : ‖r • u - d • v‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hr, Real.norm_of_nonneg hd,
      hu, hv, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    linarith
  have hzero : ‖r • u - d • v‖ = 0 := by
    nlinarith [norm_nonneg (r • u - d • v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

lemma exists_closest_frontier {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩopen : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) :
    ∃ y ∈ frontier Ω, dist x y = Metric.infDist x Ωᶜ ∧
      Metric.infDist x (frontier Ω) = Metric.infDist x Ωᶜ := by
  obtain ⟨R, hR⟩ := hΩbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let p : EuclideanSpace ℝ (Fin n) := (max R 0 + 1) • e0
  have hp : p ∈ Ωᶜ := by
    intro hpΩ
    have hmem := hR hpΩ
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hp_norm : ‖p‖ = max R 0 + 1 := by
      simp [p, norm_smul, he0_norm, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ max R 0 + 1)]
    have : max R 0 + 1 ≤ R := hp_norm ▸ hmem
    linarith [le_max_left R 0]
  let S : Set (EuclideanSpace ℝ (Fin n)) := Ωᶜ ∩ Metric.closedBall x (dist x p)
  have hS_comp : IsCompact S :=
    (isCompact_closedBall x (dist x p)).inter_left hΩopen.isClosed_compl
  have hS_ne : S.Nonempty := ⟨p, hp, Metric.mem_closedBall.mpr (by rw [dist_comm])⟩
  have hdist_cont : ContinuousOn (fun y => dist x y) S :=
    (continuous_const.dist continuous_id).continuousOn
  obtain ⟨y, hyS, hy_min⟩ := hS_comp.exists_isMinOn hS_ne hdist_cont
  have hy_le : ∀ w ∈ Ωᶜ, dist x y ≤ dist x w := by
    intro w hw
    by_cases hwball : dist x w ≤ dist x p
    · exact hy_min ⟨hw, by rwa [Metric.mem_closedBall, dist_comm]⟩
    · push Not at hwball
      have hyp : dist x y ≤ dist x p := by
        have := hyS.2
        rwa [Metric.mem_closedBall, dist_comm] at this
      linarith
  have hdist_eq : dist x y = Metric.infDist x Ωᶜ := by
    apply le_antisymm
    · exact (Metric.le_infDist ⟨p, hp⟩).mpr hy_le
    · exact Metric.infDist_le_dist_of_mem hyS.1
  have hy_cl : y ∈ closure Ω := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hxy : dist x y = 0
    · have : x = y := dist_eq_zero.mp hxy
      exact ⟨x, hx, by simpa [this] using hε⟩
    · have hxy_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
      let t : ℝ := max 0 (1 - ε / (2 * dist x y))
      have ht_lt : t < 1 := by
        dsimp [t]
        exact max_lt zero_lt_one (by linarith [div_pos hε (by positivity : 0 < 2 * dist x y)])
      have ht_nonneg : 0 ≤ t := le_max_left _ _
      let w : EuclideanSpace ℝ (Fin n) := x + t • (y - x)
      have hxw : dist x w = t * dist x y := by
        rw [dist_eq_norm, show x - w = -(t • (y - x)) by dsimp [w]; abel,
          norm_neg, norm_smul, Real.norm_of_nonneg ht_nonneg, ← dist_eq_norm, dist_comm]
      have hwΩ : w ∈ Ω := by
        by_contra hw_not
        have hle := hy_le w hw_not
        rw [hxw] at hle
        nlinarith
      have hyw : dist y w < ε := by
        have hsub : y - w = (1 - t) • (y - x) := by
          simp only [w]
          module
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by linarith),
          ← dist_eq_norm, dist_comm]
        have h1t : 1 - t ≤ ε / (2 * dist x y) := by
          have : 1 - ε / (2 * dist x y) ≤ t := le_max_right _ _
          linarith
        have hmul : (1 - t) * dist x y ≤ ε / 2 := by
          calc (1 - t) * dist x y ≤ (ε / (2 * dist x y)) * dist x y :=
                mul_le_mul_of_nonneg_right h1t (le_of_lt hxy_pos)
            _ = ε / 2 := by field_simp [ne_of_gt hxy_pos]
        linarith
      exact ⟨w, hwΩ, hyw⟩
  have hy_fr : y ∈ frontier Ω := by
    rw [frontier, hΩopen.interior_eq]
    exact ⟨hy_cl, hyS.1⟩
  have hinf_eq : Metric.infDist x (frontier Ω) = Metric.infDist x Ωᶜ := by
    apply le_antisymm
    · rw [← hdist_eq]
      exact Metric.infDist_le_dist_of_mem hy_fr
    · exact Metric.infDist_le_infDist_of_subset (by
        intro w hw
        rw [frontier, hΩopen.interior_eq] at hw
        exact hw.2) ⟨y, hy_fr⟩
  exact ⟨y, hy_fr, hdist_eq, hinf_eq⟩

lemma ball_barrier_le {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K r : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω))
    (hu_diff : ContDiffOn ℝ 2 u Ω)
    (hu_nonneg : ∀ y ∈ closure Ω, 0 ≤ u y)
    (hu_lap : ∀ y ∈ Ω, Laplacian.laplacian u y = -K)
    {z : EuclideanSpace ℝ (Fin n)} (hball : Metric.ball z r ⊆ Ω) :
    ∀ x ∈ Metric.ball z r, (K / (2 * (n : ℝ))) * (r ^ 2 - ‖x - z‖ ^ 2) ≤ u x := by
  let c : ℝ := K / (2 * (n : ℝ))
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun y => c * (r ^ 2 - ‖y - z‖ ^ 2)
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y => u y - v y
  have hw_cont : ContinuousOn w (closure (Metric.ball z r)) := by
    have hsub : closure (Metric.ball z r) ⊆ closure Ω := closure_mono hball
    refine (hu_cont.mono hsub).sub ?_
    exact (continuous_const.mul (continuous_const.sub (contDiff_norm_sub_sq z).continuous)).continuousOn
  have hv_diff : ContDiff ℝ 2 v :=
    contDiff_const.mul (contDiff_const.sub (contDiff_norm_sub_sq z))
  have hw_diff : ContDiffOn ℝ 2 w (Metric.ball z r) :=
    (hu_diff.mono hball).sub hv_diff.contDiffOn
  have hw_bdry : ∀ y ∈ frontier (Metric.ball z r), 0 ≤ w y := by
    intro y hy
    have hy_cl : y ∈ closure Ω := closure_mono hball hy.1
    have hy_u : 0 ≤ u y := hu_nonneg y hy_cl
    have hy_le : dist y z ≤ r := by
      have : y ∈ Metric.closedBall z r := Metric.closure_ball_subset_closedBall hy.1
      rwa [Metric.mem_closedBall] at this
    have hy_ge : r ≤ dist y z := by
      by_contra hlt
      push Not at hlt
      have : y ∈ Metric.ball z r := hlt
      rw [frontier, Metric.isOpen_ball.interior_eq] at hy
      exact hy.2 this
    have hy_eq : ‖y - z‖ = r := by
      rw [← dist_eq_norm]
      exact le_antisymm hy_le hy_ge
    have hyv : v y = 0 := by simp [v, hy_eq]
    simp [w, hyv, hy_u]
  have hw_lap : ∀ y ∈ Metric.ball z r, Laplacian.laplacian w y ≤ 0 := by
    intro y hy
    have hu_at : ContDiffAt ℝ 2 u y :=
      (hu_diff.mono hball).contDiffAt (Metric.isOpen_ball.mem_nhds hy)
    have hq_at : ContDiffAt ℝ 2 (fun t : EuclideanSpace ℝ (Fin n) => ‖t - z‖ ^ 2) y :=
      (contDiff_norm_sub_sq z).contDiffAt
    have hv_at : ContDiffAt ℝ 2 v y := hv_diff.contDiffAt
    have hsub : Laplacian.laplacian w y = Laplacian.laplacian u y - Laplacian.laplacian v y :=
      hu_at.laplacian_sub hv_at
    have hlap_v : Laplacian.laplacian v y = -K := by
      let f0 : EuclideanSpace ℝ (Fin n) → ℝ := fun _ => r ^ 2
      let q : EuclideanSpace ℝ (Fin n) → ℝ := fun t => ‖t - z‖ ^ 2
      have hf0 : ContDiffAt ℝ 2 f0 y := contDiffAt_const
      have hfq : ContDiffAt ℝ 2 (f0 - q) y := hf0.sub hq_at
      have hv_eq : v = c • (f0 - q) := by
        ext t
        simp [v, f0, q]
      rw [hv_eq, InnerProductSpace.laplacian_smul c hfq, hf0.laplacian_sub hq_at]
      have hlap_f0 : Laplacian.laplacian f0 y = 0 := by
        simp [f0, InnerProductSpace.laplacian_const]
      rw [hlap_f0, laplacian_norm_sub_sq]
      have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
      dsimp [c]
      field_simp [hnpos]
      ring
    rw [hsub, hu_lap y (hball hy), hlap_v]
    linarith
  have hmin := minimum_principle hn Metric.isOpen_ball Metric.isBounded_ball
    hw_cont hw_diff hw_bdry hw_lap
  intro x hx
  have := hmin x hx
  dsimp [w, v, c] at this
  linarith

end OMA.P_mo_231663

theorem OMA.solution : type_of% @OMA.S_mo_231663.main := by
  intro n hn Ω K r hK hr hΩopen hΩbdd hballs u hu_cont hu_diff hu_bdry hu_lap
  by_cases hΩempty : Ω = ∅
  · exact ⟨1, zero_lt_one, fun x hx => by simp [hΩempty] at hx⟩
  have hu_nonneg_U : ∀ x ∈ Ω, 0 ≤ u x :=
    OMA.P_mo_231663.minimum_principle hn hΩopen hΩbdd hu_cont hu_diff
      (fun y hy => by rw [hu_bdry y hy])
      (fun y hy => by rw [hu_lap y hy]; linarith)
  have hu_nonneg_cl : ∀ x ∈ closure Ω, 0 ≤ u x := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact hu_nonneg_U x hxΩ
    · have hxfr : x ∈ frontier Ω := by
        rw [frontier, hΩopen.interior_eq]
        exact ⟨hx, hxΩ⟩
      rw [hu_bdry x hxfr]
  obtain ⟨R, hR⟩ := hΩbdd.closure.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R' : ℝ := max R 1
  have hR_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let α : ℝ := min (K * r / (2 * (n : ℝ))) (K * r ^ 2 / (4 * (n : ℝ) * R'))
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  refine ⟨α, hα_pos, fun x hx => ?_⟩
  obtain ⟨y, hy_fr, hdist_eq, hinf_eq⟩ :=
    OMA.P_mo_231663.exists_closest_frontier hn hΩopen hΩbdd hx
  rw [hinf_eq]
  set d : ℝ := Metric.infDist x Ωᶜ
  by_cases hdr : r ≤ d
  · have hball_sub : Metric.ball x r ⊆ Ω := by
      intro w hw
      by_contra hw_not
      have hle : d ≤ dist x w := Metric.infDist_le_dist_of_mem hw_not
      rw [Metric.mem_ball, dist_comm] at hw
      linarith
    have hbar := OMA.P_mo_231663.ball_barrier_le hn hu_cont hu_diff
      hu_nonneg_cl hu_lap hball_sub x (Metric.mem_ball_self hr)
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero] at hbar
    have hball_y : y ∈ closure Ω := hy_fr.1
    have hx_norm : ‖x‖ ≤ R' := by
      have hmem := hR (subset_closure hx)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact le_trans hmem (le_max_left R 1)
    have hy_norm : ‖y‖ ≤ R' := by
      have hmem := hR hball_y
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact le_trans hmem (le_max_left R 1)
    have hd_le : d ≤ 2 * R' := by
      rw [← hdist_eq, dist_eq_norm]
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ R' + R' := add_le_add hx_norm hy_norm
        _ = 2 * R' := by ring
    have hα_le : α ≤ K * r ^ 2 / (4 * (n : ℝ) * R') := min_le_right _ _
    have hd_nonneg : 0 ≤ d := Metric.infDist_nonneg
    have hR'_ne : R' ≠ 0 := ne_of_gt hR_pos
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    calc α * d ≤ (K * r ^ 2 / (4 * (n : ℝ) * R')) * d :=
          mul_le_mul_of_nonneg_right hα_le hd_nonneg
      _ ≤ (K * r ^ 2 / (4 * (n : ℝ) * R')) * (2 * R') :=
          mul_le_mul_of_nonneg_left hd_le (by positivity)
      _ = K / (2 * (n : ℝ)) * r ^ 2 := by
          field_simp [hn_ne, hR'_ne]
          ring
      _ ≤ u x := hbar
  · push Not at hdr
    have hd_pos : 0 < d := by
      by_contra hle
      push Not at hle
      have hd0 : d = 0 := le_antisymm hle Metric.infDist_nonneg
      have hxy0 : dist x y = 0 := hdist_eq.trans hd0
      have hxy : x = y := dist_eq_zero.mp hxy0
      rw [hxy] at hx
      rw [frontier, hΩopen.interior_eq] at hy_fr
      exact hy_fr.2 hx
    have hball_x : Metric.ball x d ⊆ Ω := by
      intro w hw
      by_contra hw_not
      have hle : d ≤ dist x w := Metric.infDist_le_dist_of_mem hw_not
      rw [Metric.mem_ball, dist_comm] at hw
      linarith
    obtain ⟨⟨z, hzy, hball_z⟩, ⟨z', hz'y, hball_z'⟩⟩ := hballs y hy_fr
    have hdisj_xz' : Disjoint (Metric.ball x d) (Metric.ball z' r) :=
      Disjoint.mono hball_x hball_z' disjoint_compl_right
    have hdisj_zz' : Disjoint (Metric.ball z r) (Metric.ball z' r) :=
      Disjoint.mono hball_z hball_z' disjoint_compl_right
    have hdist_xz' : d + r ≤ dist x z' :=
      OMA.P_mo_231663.disjoint_balls_dist_ge hd_pos hr hdisj_xz'
    have hdist_zz' : r + r ≤ dist z z' :=
      OMA.P_mo_231663.disjoint_balls_dist_ge hr hr hdisj_zz'
    have h1 : r • (x - y) = d • (y - z') := by
      apply OMA.P_mo_231663.smul_eq_of_norm_add_ge
      · rw [← dist_eq_norm]; exact hdist_eq
      · rw [← dist_eq_norm, dist_comm]; exact hz'y
      · convert hdist_xz' using 1
        rw [dist_eq_norm, show (x - y) + (y - z') = x - z' by abel]
    have h2 : r • (z - y) = r • (y - z') := by
      apply OMA.P_mo_231663.smul_eq_of_norm_add_ge
      · rw [← dist_eq_norm]; exact hzy
      · rw [← dist_eq_norm, dist_comm]; exact hz'y
      · convert hdist_zz' using 1
        rw [dist_eq_norm, show (z - y) + (y - z') = z - z' by abel]
    have hzy_eq : z - y = y - z' := smul_right_injective _ (ne_of_gt hr) h2
    have hxz_vec : r • (x - z) = (d - r) • (z - y) := by
      calc r • (x - z) = r • (x - y) - r • (z - y) := by rw [← smul_sub]; congr 1; abel
        _ = d • (y - z') - r • (z - y) := by rw [h1]
        _ = d • (z - y) - r • (z - y) := by rw [hzy_eq]
        _ = (d - r) • (z - y) := by rw [sub_smul]
    have hxz_norm : ‖x - z‖ = r - d := by
      have hnorm_eq := congrArg norm hxz_vec
      simp only [norm_smul, Real.norm_of_nonneg (le_of_lt hr),
        Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hdr), neg_sub] at hnorm_eq
      have hzy_norm : ‖z - y‖ = r := by rw [← dist_eq_norm]; exact hzy
      rw [hzy_norm] at hnorm_eq
      nlinarith
    have hx_in_z : x ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm, hxz_norm]
      linarith
    have hbar := OMA.P_mo_231663.ball_barrier_le hn hu_cont hu_diff
      hu_nonneg_cl hu_lap hball_z x hx_in_z
    rw [hxz_norm] at hbar
    have hα_le : α ≤ K * r / (2 * (n : ℝ)) := min_le_left _ _
    have hcalc : (K * r / (2 * (n : ℝ))) * d ≤ (K / (2 * (n : ℝ))) * (r ^ 2 - (r - d) ^ 2) := by
      have hfac : r ^ 2 - (r - d) ^ 2 = d * (2 * r - d) := by ring
      rw [hfac]
      have h2rd : r ≤ 2 * r - d := by linarith
      have hcoef : 0 ≤ K / (2 * (n : ℝ)) * d := by positivity
      calc (K * r / (2 * (n : ℝ))) * d = (K / (2 * (n : ℝ)) * d) * r := by ring
        _ ≤ (K / (2 * (n : ℝ)) * d) * (2 * r - d) := mul_le_mul_of_nonneg_left h2rd hcoef
        _ = (K / (2 * (n : ℝ))) * (d * (2 * r - d)) := by ring
    calc α * d ≤ (K * r / (2 * (n : ℝ))) * d := mul_le_mul_of_nonneg_right hα_le (le_of_lt hd_pos)
      _ ≤ (K / (2 * (n : ℝ))) * (r ^ 2 - (r - d) ^ 2) := hcalc
      _ ≤ u x := hbar
