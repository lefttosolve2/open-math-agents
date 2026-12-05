import OMAReductions.R_wp_fatou_conjecture_R1

-- Step wp-fatou-conjecture.R1.H1: openness of hyperbolic parameters in the quadratic family
-- Credit: @walterreade

open Filter Topology Bornology
open OMA.S_wp_fatou_conjecture

namespace OMA_Fatou_H1

/-! ### Section 1: Explicit iterates and derivatives of `quadMap` -/

def iterVal : ℕ → ℂ → ℂ → ℂ
  | 0, _, z => z
  | n + 1, c, z => (iterVal n c z) ^ 2 + c

def iterDeriv : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 1
  | n + 1, c, z => 2 * iterVal n c z * iterDeriv n c z

lemma iterVal_eq (n : ℕ) (c z : ℂ) : iterVal n c z = (quadMap c)^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

lemma hasDerivAt_iterVal (n : ℕ) (c z : ℂ) :
    HasDerivAt (fun w => (quadMap c)^[n] w) (iterDeriv n c z) z := by
  induction n with
  | zero =>
    simpa [iterDeriv] using hasDerivAt_id' z
  | succ n ih =>
    have hfun : (fun w => (quadMap c)^[n + 1] w) = fun w => ((quadMap c)^[n] w) ^ 2 + c := by
      ext w
      rw [Function.iterate_succ_apply']
      rfl
    rw [hfun]
    have hpow := ih.fun_pow 2
    have hadd := hpow.add_const c
    have hmul : ((2 : ℕ) : ℂ) * ((quadMap c)^[n] z) ^ (2 - 1) * iterDeriv n c z =
        iterDeriv (n + 1) c z := by
      change ((2 : ℕ) : ℂ) * ((quadMap c)^[n] z) ^ (2 - 1) * iterDeriv n c z =
        2 * iterVal n c z * iterDeriv n c z
      rw [iterVal_eq]
      norm_num
    rwa [hmul] at hadd

lemma differentiableAt_iterate_quadMap (n : ℕ) (c z : ℂ) :
    DifferentiableAt ℂ ((quadMap c)^[n]) z :=
  (hasDerivAt_iterVal n c z).differentiableAt

lemma deriv_iterate_quadMap (n : ℕ) (c z : ℂ) :
    deriv ((quadMap c)^[n]) z = iterDeriv n c z :=
  (hasDerivAt_iterVal n c z).deriv

lemma continuous_iterVal (n : ℕ) : Continuous (fun q : ℂ × ℂ => iterVal n q.1 q.2) := by
  induction n with
  | zero =>
    exact continuous_snd
  | succ n ih =>
    exact (ih.pow 2).add continuous_fst

lemma continuous_iterDeriv (n : ℕ) : Continuous (fun q : ℂ × ℂ => iterDeriv n q.1 q.2) := by
  induction n with
  | zero =>
    exact continuous_const
  | succ n ih =>
    exact (continuous_const.mul (continuous_iterVal n)).mul ih

/-! ### Section 2: Openness of the escaping locus -/

lemma norm_quadMap_ge {c z : ℂ} (hz3 : 3 ≤ ‖z‖) (hzc : ‖c‖ + 2 ≤ ‖z‖) :
    ‖z‖ + 2 ≤ ‖quadMap c z‖ := by
  unfold quadMap
  have htr : ‖z ^ 2‖ - ‖c‖ ≤ ‖z ^ 2 + c‖ := by
    have h := norm_sub_norm_le (z ^ 2) (-c)
    rw [sub_neg_eq_add, norm_neg] at h
    exact h
  rw [norm_pow] at htr
  nlinarith

lemma norm_iterate_escape {c z : ℂ} (hz3 : 3 ≤ ‖z‖) (hzc : ‖c‖ + 2 ≤ ‖z‖) :
    ∀ k : ℕ, ‖z‖ + 2 * (k : ℝ) ≤ ‖(quadMap c)^[k] z‖ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 : 3 ≤ ‖(quadMap c)^[k] z‖ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : ‖c‖ + 2 ≤ ‖(quadMap c)^[k] z‖ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hstep := norm_quadMap_ge h1 h2
    push_cast
    linarith

lemma tendsto_cobounded_of_norm_atTop {u : ℕ → ℂ}
    (h : Tendsto (fun k => ‖u k‖) atTop atTop) :
    Tendsto u atTop (cobounded ℂ) := by
  rw [tendsto_def]
  intro s hs
  have hbdd : IsBounded sᶜ := isBounded_compl_iff.mpr hs
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
  have hev := h.eventually (Filter.eventually_gt_atTop R)
  filter_upwards [hev] with k hk
  by_contra hnot
  have hmem : u k ∈ Metric.closedBall (0 : ℂ) R := hR hnot
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  linarith

lemma exists_norm_gt_of_tendsto_cobounded {u : ℕ → ℂ}
    (h : Tendsto u atTop (cobounded ℂ)) (R : ℝ) :
    ∃ N : ℕ, R < ‖u N‖ := by
  have hmem : (Metric.closedBall (0 : ℂ) R)ᶜ ∈ cobounded ℂ :=
    isBounded_compl_iff.mp (by rw [compl_compl]; exact Metric.isBounded_closedBall)
  have hev : ∀ᶠ k in atTop, u k ∈ (Metric.closedBall (0 : ℂ) R)ᶜ := h hmem
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, ?_⟩
  have hnot := hN N (le_refl N)
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  exact hnot

lemma escape_open_nhds {c₀ : ℂ}
    (hesc : Tendsto (fun k => (quadMap c₀)^[k] 0) atTop (cobounded ℂ)) :
    ∀ᶠ c : ℂ in 𝓝 c₀, IsHyperbolicParam c := by
  set R : ℝ := max 3 (‖c₀‖ + 3)
  obtain ⟨N, hN⟩ := exists_norm_gt_of_tendsto_cobounded hesc R
  have hcont : Continuous (fun c : ℂ => (quadMap c)^[N] 0) := by
    have h1 : (fun c : ℂ => (quadMap c)^[N] 0) = fun c => iterVal N c 0 := by
      ext c; exact (iterVal_eq N c 0).symm
    rw [h1]
    exact (continuous_iterVal N).comp (continuous_id.prodMk continuous_const)
  have hgt : ∀ᶠ c : ℂ in 𝓝 c₀, R < ‖(quadMap c)^[N] 0‖ :=
    hcont.continuousAt.norm.eventually (lt_mem_nhds hN)
  have hclose : ∀ᶠ c : ℂ in 𝓝 c₀, ‖c - c₀‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds c₀ zero_lt_one] with c hc
    simpa [Metric.mem_ball, dist_eq_norm] using hc
  filter_upwards [hgt, hclose] with c hc_gt hc_close
  left
  have hc_norm : ‖c‖ < ‖c₀‖ + 1 := by
    have h1 : ‖c‖ ≤ ‖c - c₀‖ + ‖c₀‖ := by
      simpa using norm_add_le (c - c₀) c₀
    linarith
  have hz3 : 3 ≤ ‖(quadMap c)^[N] 0‖ := le_trans (le_max_left _ _) hc_gt.le
  have hzc : ‖c‖ + 2 ≤ ‖(quadMap c)^[N] 0‖ := by
    have h2 : ‖c₀‖ + 3 ≤ R := le_max_right _ _
    linarith
  apply tendsto_cobounded_of_norm_atTop
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_gt (B / 2)
  refine ⟨N + M, fun k hk => ?_⟩
  have hk_eq : (quadMap c)^[k] 0 = (quadMap c)^[k - N] ((quadMap c)^[N] 0) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  rw [hk_eq]
  have hlb := norm_iterate_escape hz3 hzc (k - N)
  have hMle : (M : ℝ) ≤ ((k - N : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ k - N)
  linarith

/-! ### Section 3: Openness of the attracting-cycle locus via Banach fixed point theorem -/

lemma attracting_open_nhds {c₀ : ℂ} {p : ℕ} {z₀ : ℂ}
    (hatt : IsAttractingCycle (quadMap c₀) p z₀)
    {j : ℕ} (hconv : Tendsto (fun k => (quadMap c₀)^[j + p * k] 0) atTop (𝓝 z₀)) :
    ∀ᶠ c : ℂ in 𝓝 c₀, IsHyperbolicParam c := by
  obtain ⟨hp_pos, hfix, _, hmult⟩ := hatt
  rw [deriv_iterate_quadMap] at hmult
  set θ : ℝ := (‖iterDeriv p c₀ z₀‖ + 1) / 2
  have hθ_nonneg : 0 ≤ θ := by
    dsimp only [θ]; linarith [norm_nonneg (iterDeriv p c₀ z₀)]
  have hθ_lt1 : θ < 1 := by
    dsimp only [θ]; linarith
  have hθ_gt : ‖iterDeriv p c₀ z₀‖ < θ := by
    dsimp only [θ]; linarith
  -- Joint neighborhood of (c₀, z₀) where ‖iterDeriv p c z‖ < θ
  have hderiv_nhd : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, z₀), ‖iterDeriv p q.1 q.2‖ < θ :=
    (continuous_iterDeriv p).continuousAt.norm.eventually (gt_mem_nhds hθ_gt)
  rw [Metric.eventually_nhds_iff] at hderiv_nhd
  obtain ⟨ρ, hρ_pos, hρ⟩ := hderiv_nhd
  set r : ℝ := ρ / 2
  have hr_pos : 0 < r := by positivity
  -- Neighborhood of c₀ where ‖(quadMap c)^[p] z₀ - z₀‖ < (1 - θ) * r
  have hcont_p : Continuous (fun c : ℂ => (quadMap c)^[p] z₀) := by
    have h1 : (fun c : ℂ => (quadMap c)^[p] z₀) = fun c => iterVal p c z₀ := by
      ext c; exact (iterVal_eq p c z₀).symm
    rw [h1]
    exact (continuous_iterVal p).comp (continuous_id.prodMk continuous_const)
  have hmove_pos : 0 < (1 - θ) * r := mul_pos (by linarith) hr_pos
  have hmove_nhd : ∀ᶠ c : ℂ in 𝓝 c₀, ‖(quadMap c)^[p] z₀ - z₀‖ < (1 - θ) * r := by
    have h1 : ContinuousAt (fun c : ℂ => ‖(quadMap c)^[p] z₀ - z₀‖) c₀ :=
      (hcont_p.sub continuous_const).continuousAt.norm
    have h0 : ‖(quadMap c₀)^[p] z₀ - z₀‖ = 0 := by rw [hfix, sub_self, norm_zero]
    exact h1.eventually (by dsimp only; rw [h0]; exact gt_mem_nhds hmove_pos)
  -- Pick K so that (quadMap c₀)^[j + p * K] 0 lies inside open ball B(z₀, r)
  have hball_mem : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr_pos
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hconv hball_mem)
  have hK_dist : ‖(quadMap c₀)^[j + p * K] 0 - z₀‖ < r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hK K (le_refl K)
  have hcont_orb : Continuous (fun c : ℂ => (quadMap c)^[j + p * K] 0) := by
    have h1 : (fun c : ℂ => (quadMap c)^[j + p * K] 0) = fun c => iterVal (j + p * K) c 0 := by
      ext c; exact (iterVal_eq (j + p * K) c 0).symm
    rw [h1]
    exact (continuous_iterVal (j + p * K)).comp (continuous_id.prodMk continuous_const)
  have horb_nhd : ∀ᶠ c : ℂ in 𝓝 c₀, ‖(quadMap c)^[j + p * K] 0 - z₀‖ < r :=
    ((hcont_orb.sub continuous_const).continuousAt.norm).eventually (gt_mem_nhds hK_dist)
  have hc_close : ∀ᶠ c : ℂ in 𝓝 c₀, dist c c₀ < ρ := Metric.ball_mem_nhds c₀ hρ_pos
  filter_upwards [hc_close, hmove_nhd, horb_nhd] with c hc_dist hc_move hc_orb
  right
  -- Contraction of (quadMap c)^[p] on Metric.closedBall z₀ r
  have hderiv_le : ∀ z ∈ Metric.closedBall z₀ r, ‖deriv ((quadMap c)^[p]) z‖ ≤ θ := by
    intro z hz
    rw [deriv_iterate_quadMap]
    have hdist_prod : dist (c, z) (c₀, z₀) < ρ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨hc_dist, ?_⟩
      rw [Metric.mem_closedBall] at hz
      have : r < ρ := by dsimp only [r]; linarith
      exact lt_of_le_of_lt hz this
    exact (hρ hdist_prod).le
  have hlip : ∀ x ∈ Metric.closedBall z₀ r, ∀ y ∈ Metric.closedBall z₀ r,
      ‖(quadMap c)^[p] y - (quadMap c)^[p] x‖ ≤ θ * ‖y - x‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => differentiableAt_iterate_quadMap p c z) hderiv_le
      (convex_closedBall z₀ r) hx hy
  have hmaps : ∀ z ∈ Metric.closedBall z₀ r, (quadMap c)^[p] z ∈ Metric.closedBall z₀ r := by
    intro z hz
    have h1 := hlip z₀ (Metric.mem_closedBall_self hr_pos.le) z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    calc ‖(quadMap c)^[p] z - z₀‖
        = ‖((quadMap c)^[p] z - (quadMap c)^[p] z₀) + ((quadMap c)^[p] z₀ - z₀)‖ := by ring_nf
      _ ≤ ‖(quadMap c)^[p] z - (quadMap c)^[p] z₀‖ + ‖(quadMap c)^[p] z₀ - z₀‖ := norm_add_le _ _
      _ ≤ θ * ‖z - z₀‖ + (1 - θ) * r := by linarith
      _ ≤ θ * r + (1 - θ) * r := by nlinarith
      _ = r := by ring
  let F : Metric.closedBall z₀ r → Metric.closedBall z₀ r :=
    fun x => ⟨(quadMap c)^[p] x.1, hmaps x.1 x.2⟩
  let Knn : NNReal := ⟨θ, hθ_nonneg⟩
  have hcontract : ContractingWith Knn F := by
    refine ⟨hθ_lt1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist ((quadMap c)^[p] x.1) ((quadMap c)^[p] y.1) ≤ θ * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    exact hlip y.1 y.2 x.1 x.2
  have : Nonempty (Metric.closedBall z₀ r) := ⟨⟨z₀, Metric.mem_closedBall_self hr_pos.le⟩⟩
  have : CompleteSpace (Metric.closedBall z₀ r) :=
    Metric.isClosed_closedBall.completeSpace_coe
  set zc_sub := ContractingWith.fixedPoint F hcontract
  refine ⟨p, zc_sub.1, ?_, j + p * K, ?_⟩
  · refine ⟨hp_pos, ?_, differentiableAt_iterate_quadMap p c zc_sub.1, ?_⟩
    · exact congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hcontract)
    · exact lt_of_le_of_lt (hderiv_le zc_sub.1 zc_sub.2) hθ_lt1
  · let w0 : Metric.closedBall z₀ r := ⟨(quadMap c)^[j + p * K] 0, by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hc_orb.le⟩
    have ht_sub := ContractingWith.tendsto_iterate_fixedPoint hcontract w0
    have ht_val : Tendsto (fun k => (F^[k] w0).1) atTop (𝓝 zc_sub.1) :=
      continuous_subtype_val.continuousAt.tendsto.comp ht_sub
    have hiter_eq : ∀ k : ℕ, (F^[k] w0).1 = (quadMap c)^[(j + p * K) + p * k] 0 := by
      intro k
      induction k with
      | zero => simp [w0]
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        change (quadMap c)^[p] (F^[k] w0).1 = _
        rw [ih, ← Function.iterate_add_apply]
        congr 1
        ring
    exact ht_val.congr hiter_eq

end OMA_Fatou_H1

theorem OMA.solution : OMA.R_wp_fatou_conjecture_R1.H1 := by
  rw [OMA.R_wp_fatou_conjecture_R1.H1, isOpen_iff_eventually]
  intro c₀ hc₀
  rcases hc₀ with hesc | ⟨p, z₀, hatt, j, hconv⟩
  · exact OMA_Fatou_H1.escape_open_nhds hesc
  · exact OMA_Fatou_H1.attracting_open_nhds hatt hconv
