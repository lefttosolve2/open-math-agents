import OMAStatements.S_mo_135350

/-!
# Disproof of MathOverflow 135350 (Zeta functions for infinite abelian extensions)

We prove that `Z = ⋃_{N ≥ 1} Z_N`, the union of non-trivial zeros of Dedekind zeta functions
of cyclotomic fields `ℚ(ζ_N)` in `0 < Re s < 1`, is NOT a closed discrete subset of `ℂ`.

If `Z` were closed and discrete, then `Z ∩ ([0, 1] × [1/4, 3/4])` would be finite, leaving
an open horizontal strip `t₀ - η < Im s < t₀ + η` completely free of zeros in `Z`. For
arbitrarily large primes `p ≡ 1 (mod 4)`, the Dedekind zeta function of `ℚ(ζ_p)` factors as
`ζ(s) · ∏_{χ ≠ 1} L(s, χ)`, so the completed L-function `Λ(s, χ_p)` of the primitive even
quadratic character modulo `p` would be holomorphic and zero-free on the convex rectangle
`S₀ = (-2, 3) × (t₀ - η, t₀ + η)`. Normalizing a holomorphic logarithm of `Λ(s, χ_p)` by
`log p`, Borel–Carathéodory and an iterated Hadamard three-circles chain propagate smallness
from `Re s = 5/2` across `S₀` to `z_L = -3/2 + i t₀`, contradicting the functional equation
lower bound `log ‖Λ(z_L, χ_p)‖ / log p > 3/2` for large `p`.
-/

namespace MO135350Disproof

noncomputable section

open Complex Real Filter Topology Set MeasureTheory
open scoped BigOperators

/-! ### Section 1: Holomorphic logarithm on convex open sets and Hadamard three-circles chain -/

private lemma exists_differentiableOn_exp_eq {U : Set ℂ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) (hU_ne : U.Nonempty) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    (hg0 : ∀ z ∈ U, g z ≠ 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ ∀ z ∈ U, Complex.exp (f z) = g z := by
  have : ContractibleSpace U := hU_conv.contractibleSpace hU_ne
  have hU_sc : IsSimplyConnected U := SimplyConnectedSpace.ofContractible U
  have h0_not : (0 : ℂ) ∉ g '' U := by
    rintro ⟨z, hz, hgz⟩
    exact hg0 z hz hgz
  obtain ⟨f, hfc, hfeq⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hU_sc hU_open hg.continuousOn h0_not
  refine ⟨f, ?_, fun z hz => hfeq hz⟩
  intro z hz
  have hcont_at : ContinuousAt f z := hfc.continuousAt (hU_open.mem_nhds hz)
  have hdg_at : DifferentiableAt ℂ g z := hg.differentiableAt (hU_open.mem_nhds hz)
  have hexp_deriv : HasStrictDerivAt Complex.exp (Complex.exp (f z)) (f z) :=
    Complex.hasStrictDerivAt_exp (f z)
  have hexp_ne : Complex.exp (f z) ≠ 0 := Complex.exp_ne_zero (f z)
  let h := hexp_deriv.localInverse Complex.exp (Complex.exp (f z)) (f z) hexp_ne
  have h_left : ∀ᶠ y in 𝓝 (f z), h (Complex.exp y) = y :=
    hexp_deriv.eventually_left_inverse hexp_ne
  have h_deriv : HasStrictDerivAt h (Complex.exp (f z))⁻¹ (Complex.exp (f z)) :=
    hexp_deriv.to_localInverse hexp_ne
  have h_ev : f =ᶠ[𝓝 z] fun w => h (g w) := by
    filter_upwards [hU_open.mem_nhds hz, hcont_at.eventually h_left] with w hwU hhw
    have heq : Complex.exp (f w) = g w := hfeq hwU
    rw [← heq, hhw]
  have h_comp : DifferentiableAt ℂ (fun w => h (g w)) z := by
    have hgz : g z = Complex.exp (f z) := (hfeq hz).symm
    rw [← hgz] at h_deriv
    exact h_deriv.hasDerivAt.differentiableAt.comp z hdg_at
  exact (h_comp.congr_of_eventuallyEq h_ev).differentiableWithinAt

private lemma three_circles_step {H : ℂ → ℂ} {c : ℂ} {r ε : ℝ} (hr : 0 < r)
    (hH : DifferentiableOn ℂ H (Metric.ball c (3 * r / 2)))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h_small : ∀ z ∈ Metric.closedBall c (r / 4), ‖H z‖ ≤ ε)
    (h_one : ∀ z ∈ Metric.closedBall c r, ‖H z‖ ≤ 1) :
    ∀ z ∈ Metric.closedBall c (r / 2), ‖H z‖ ≤ 2 * Real.sqrt ε := by
  let k : ℕ := Nat.floor (1 / ε)
  have hk_pos : 1 ≤ k := Nat.le_floor (by simpa using (one_le_div hε0).mpr hε1)
  let m : ℕ := Nat.log 4 k
  have hm_le : (4 : ℝ) ^ m ≤ 1 / ε := by
    have h1 : (4 : ℕ) ^ m ≤ k := Nat.pow_log_le_self 4 (by omega)
    have h2 : (k : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
    exact_mod_cast le_trans (by exact_mod_cast h1 : ((4 : ℕ) ^ m : ℝ) ≤ (k : ℝ)) h2
  have hm_gt : 1 / ε < (4 : ℝ) ^ (m + 1) := by
    have h1 : k < 4 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    have h2 : 1 / ε < (k : ℝ) + 1 := Nat.lt_floor_add_one (1 / ε)
    have h3 : (k : ℝ) + 1 ≤ ((4 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    exact_mod_cast lt_of_lt_of_le h2 h3
  have hε4 : ε * (4 : ℝ) ^ m ≤ 1 := by
    have h1 := (le_div_iff₀ hε0).mp hm_le
    linarith
  have h2m : ((1 / 2 : ℝ) ^ m) ≤ 2 * Real.sqrt ε := by
    have hsq : ((1 / 2 : ℝ) ^ m) ^ 2 ≤ (2 * Real.sqrt ε) ^ 2 := by
      have hL : ((1 / 2 : ℝ) ^ m) ^ 2 = 1 / (4 : ℝ) ^ m := by
        rw [← pow_mul, mul_comm, pow_mul, div_pow, one_pow, div_pow, one_pow,
          show (2 : ℝ) ^ 2 = 4 by norm_num]
      have hR : (2 * Real.sqrt ε) ^ 2 = 4 * ε := by
        rw [mul_pow, Real.sq_sqrt hε0.le]; norm_num
      rw [hL, hR, div_le_iff₀ (by positivity)]
      have h1 : 1 < (4 : ℝ) ^ (m + 1) * ε := (div_lt_iff₀ hε0).mp hm_gt
      rw [pow_succ] at h1
      linarith
    have hnonneg : 0 ≤ 2 * Real.sqrt ε := by positivity
    nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ m - 2 * Real.sqrt ε),
      show 0 ≤ (1 / 2 : ℝ) ^ m by positivity]
  let A : Set ℂ := Metric.ball c r \ Metric.closedBall c (r / 4)
  have hA_open : IsOpen A := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hA_bdd : Bornology.IsBounded A := Metric.isBounded_ball.subset Set.sdiff_subset
  have hA_cl : closure A ⊆ Metric.closedBall c r \ Metric.ball c (r / 4) := by
    intro z hz
    refine ⟨?_, ?_⟩
    · exact Metric.isClosed_closedBall.closure_subset_iff.mpr
        (Set.sdiff_subset.trans Metric.ball_subset_closedBall) hz
    · intro hzb
      have hsub : A ⊆ (Metric.ball c (r / 4))ᶜ := fun w hw hwb =>
        hw.2 (Metric.ball_subset_closedBall hwb)
      have hcl_sub : closure A ⊆ (Metric.ball c (r / 4))ᶜ :=
        Metric.isOpen_ball.isClosed_compl.closure_subset_iff.mpr hsub
      exact hcl_sub hz hzb
  have hA_sub : closure A ⊆ Metric.ball c (3 * r / 2) := by
    intro z hz
    have h1 : dist z c ≤ r := Metric.mem_closedBall.mp (hA_cl hz).1
    exact Metric.mem_ball.mpr (by linarith)
  let G : ℂ → ℂ := fun z => H z / (z - c) ^ m
  have hG_diff : DifferentiableOn ℂ G (closure A) := by
    refine (hH.mono hA_sub).div ?_ fun z hz => ?_
    · exact ((differentiableOn_id.sub (differentiableOn_const c)).pow m)
    · have hnot : z ∉ Metric.ball c (r / 4) := (hA_cl hz).2
      have hdist : r / 4 ≤ dist z c := not_lt.mp (by simpa [Metric.mem_ball] using hnot)
      have hne : z - c ≠ 0 := by
        intro h0
        have : dist z c = 0 := by rw [dist_eq_norm, h0, norm_zero]
        linarith
      exact pow_ne_zero m hne
  have hG_dc : DiffContOnCl ℂ G A :=
    ⟨hG_diff.mono subset_closure, hG_diff.continuousOn⟩
  have hG_front : ∀ z ∈ frontier A, ‖G z‖ ≤ 1 / r ^ m := by
    intro z hz
    have hcl : z ∈ closure A := hz.1
    have hnotA : z ∉ A := by
      have h2 := hz.2
      rwa [hA_open.interior_eq] at h2
    have hle : dist z c ≤ r := Metric.mem_closedBall.mp (hA_cl hcl).1
    have hge : r / 4 ≤ dist z c := not_lt.mp (by simpa [Metric.mem_ball] using (hA_cl hcl).2)
    have hcases : dist z c = r ∨ dist z c = r / 4 := by
      by_contra hne
      push Not at hne
      have hlt : dist z c < r := lt_of_le_of_ne hle hne.1
      have hgt : r / 4 < dist z c := lt_of_le_of_ne hge hne.2.symm
      exact hnotA ⟨Metric.mem_ball.mpr hlt, by simpa [Metric.mem_closedBall] using hgt⟩
    rcases hcases with hr_eq | hr4_eq
    · have hnorm_z : ‖z - c‖ = r := by rwa [← dist_eq_norm]
      simp only [G, norm_div, norm_pow, hnorm_z]
      exact div_le_div_of_nonneg_right (h_one z (Metric.mem_closedBall.mpr hle)) (by positivity)
    · have hnorm_z : ‖z - c‖ = r / 4 := by rwa [← dist_eq_norm]
      simp only [G, norm_div, norm_pow, hnorm_z]
      have hHz : ‖H z‖ ≤ ε := h_small z (Metric.mem_closedBall.mpr (le_of_eq hr4_eq))
      calc ‖H z‖ / (r / 4) ^ m
          ≤ ε / (r / 4) ^ m := div_le_div_of_nonneg_right hHz (by positivity)
        _ = (ε * (4 : ℝ) ^ m) / r ^ m := by rw [div_pow, div_div_eq_mul_div]
        _ ≤ 1 / r ^ m := div_le_div_of_nonneg_right hε4 (by positivity)
  have hG_bound : ∀ z ∈ closure A, ‖G z‖ ≤ 1 / r ^ m := fun z hz =>
    Complex.norm_le_of_forall_mem_frontier_norm_le hA_bdd hG_dc hG_front hz
  have hH_sphere : ∀ z ∈ frontier (Metric.ball c (r / 2)), ‖H z‖ ≤ 2 * Real.sqrt ε := by
    intro z hz
    have hdist : dist z c = r / 2 := by
      rw [frontier_ball c (by positivity)] at hz
      exact Metric.mem_sphere.mp hz
    have hzA : z ∈ A := ⟨Metric.mem_ball.mpr (by linarith),
      by simp [Metric.mem_closedBall, hdist]; linarith⟩
    have hGb : ‖G z‖ ≤ 1 / r ^ m := hG_bound z (subset_closure hzA)
    have hnorm_z : ‖z - c‖ = r / 2 := by rwa [← dist_eq_norm]
    simp only [G, norm_div, norm_pow, hnorm_z] at hGb
    have hHle : ‖H z‖ ≤ (r / 2) ^ m / r ^ m := by
      have := (div_le_iff₀ (show (0 : ℝ) < (r / 2) ^ m by positivity)).mp hGb
      linarith [show (1 / r ^ m) * (r / 2) ^ m = (r / 2) ^ m / r ^ m by ring]
    have hratio : (r / 2) ^ m / r ^ m = (1 / 2 : ℝ) ^ m := by
      rw [← div_pow, div_div, mul_comm (2 : ℝ) r, ← div_div, div_self hr.ne']
    exact (hHle.trans (le_of_eq hratio)).trans h2m
  have hB_sub : closure (Metric.ball c (r / 2)) ⊆ Metric.ball c (3 * r / 2) := by
    intro z hz
    rw [closure_ball c (by positivity)] at hz
    have h1 : dist z c ≤ r / 2 := Metric.mem_closedBall.mp hz
    exact Metric.mem_ball.mpr (by linarith)
  have hH_dc : DiffContOnCl ℂ H (Metric.ball c (r / 2)) :=
    ⟨hH.mono (subset_closure.trans hB_sub), (hH.mono hB_sub).continuousOn⟩
  intro z hz
  have hzcl : z ∈ closure (Metric.ball c (r / 2)) := by
    rwa [closure_ball c (by positivity)]
  exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hH_dc hH_sphere hzcl

private def stepBound : ℕ → ℝ → ℝ
  | 0, d => d
  | k + 1, d => 2 * Real.sqrt (stepBound k d)

private lemma stepBound_nonneg (k : ℕ) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ stepBound k d := by
  induction k with
  | zero => exact hd
  | succ k _ => exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

private lemma stepBound_pos (k : ℕ) {d : ℝ} (hd : 0 < d) : 0 < stepBound k d := by
  induction k with
  | zero => exact hd
  | succ k ih => exact mul_pos (by norm_num) (Real.sqrt_pos.mpr ih)

private lemma tendsto_stepBound (k : ℕ) : Tendsto (stepBound k) (𝓝 0) (𝓝 0) := by
  induction k with
  | zero => exact tendsto_id
  | succ k ih =>
    have h := (Real.continuous_sqrt.tendsto 0).comp ih
    simpa [stepBound] using h.const_mul (2 : ℝ)

private lemma propagate_small_chain {H : ℂ → ℂ} {c₀ : ℂ} {r ε : ℝ} (hr : 0 < r)
    (hε0 : 0 < ε) :
    ∀ K : ℕ,
      (∀ j ≤ K, stepBound j ε ≤ 1) →
      (∀ j < K, DifferentiableOn ℂ H (Metric.ball (c₀ - ((j : ℝ) * (r / 4) : ℂ)) (3 * r / 2))) →
      (∀ j < K, ∀ z ∈ Metric.closedBall (c₀ - ((j : ℝ) * (r / 4) : ℂ)) r, ‖H z‖ ≤ 1) →
      (∀ z ∈ Metric.closedBall c₀ (r / 4), ‖H z‖ ≤ ε) →
      ∀ z ∈ Metric.closedBall (c₀ - ((K : ℝ) * (r / 4) : ℂ)) (r / 4),
        ‖H z‖ ≤ stepBound K ε := by
  intro K
  induction K with
  | zero =>
    intro _ _ _ h0 z hz
    simp only [Nat.cast_zero, stepBound] at hz ⊢
    exact h0 z (by simpa using hz)
  | succ K ih =>
    intro hle hdiff hone h0 z hz
    have hprev := ih (fun j hj => hle j (Nat.le_succ_of_le hj))
      (fun j hj => hdiff j (Nat.lt_succ_of_lt hj))
      (fun j hj => hone j (Nat.lt_succ_of_lt hj)) h0
    let cK : ℂ := c₀ - ((K : ℝ) * (r / 4) : ℂ)
    have hstep := three_circles_step hr (hdiff K (Nat.lt_succ_self K))
      (stepBound_pos K hε0) (hle K (Nat.le_succ K)) hprev (hone K (Nat.lt_succ_self K))
    apply hstep
    have hdist_c : dist (c₀ - (((K + 1 : ℕ) : ℝ) * (r / 4) : ℂ)) cK = r / 4 := by
      simp only [cK, dist_eq_norm]
      have hsub : c₀ - (((K + 1 : ℕ) : ℝ) * (r / 4) : ℂ) - (c₀ - ((K : ℝ) * (r / 4) : ℂ)) =
          -((r / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hz_d : dist z (c₀ - (((K + 1 : ℕ) : ℝ) * (r / 4) : ℂ)) ≤ r / 4 :=
      Metric.mem_closedBall.mp hz
    have htri := dist_triangle z (c₀ - (((K + 1 : ℕ) : ℝ) * (r / 4) : ℂ)) cK
    exact Metric.mem_closedBall.mpr (by linarith)

private lemma exists_strip_contradiction_eps {t₀ η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ ε₀ > 0, ∀ {F : ℂ → ℂ},
      DifferentiableOn ℂ F {z | -2 < z.re ∧ z.re < 3 ∧ t₀ - η < z.im ∧ z.im < t₀ + η} →
      (∀ z ∈ {z : ℂ | -2 < z.re ∧ z.re < 3 ∧ t₀ - η < z.im ∧ z.im < t₀ + η},
        (F z).re ≤ 10) →
      (F ((5 / 2 : ℝ) + t₀ * I)).im = 0 →
      (∀ z ∈ Metric.closedBall ((5 / 2 : ℝ) + t₀ * I) (min (1 / 4) (η / 2)),
        |(F z).re| ≤ ε₀) →
      (F (-(3 / 2 : ℝ) + t₀ * I)).re < 3 / 2 := by
  let d₀ : ℝ := min (1 / 4) (η / 2)
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by positivity)
  let K : ℕ := Nat.ceil (16 / d₀) + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  let r : ℝ := 16 / (K : ℝ)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ d₀ := by
    have hceil : 16 / d₀ ≤ (K : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ hK_pos).mpr ((div_le_iff₀ hd₀).mp hceil |>.trans (by rw [mul_comm]))
  have h_all_tendsto : ∀ j ≤ K, Tendsto (stepBound j) (𝓝 0) (𝓝 0) :=
    fun j _ => tendsto_stepBound j
  have h_ev : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ j ≤ K, stepBound j d ≤ 1 / 20 := by
    have hstep_ind : ∀ n : ℕ, ∀ᶠ d in 𝓝 (0 : ℝ), ∀ j ≤ n, stepBound j d ≤ 1 / 20 := by
      intro n
      induction n with
      | zero =>
        have h0 := (tendsto_stepBound 0).eventually
          (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))
        filter_upwards [h0] with d hd j hj
        have : j = 0 := Nat.le_zero.mp hj
        subst this; exact hd
      | succ n ih =>
        have hs := (tendsto_stepBound (n + 1)).eventually
          (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))
        filter_upwards [ih, hs] with d h1 h2 j hj
        rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · exact h2
        · exact h1 j (Nat.lt_succ_iff.mp hlt)
    exact hstep_ind K
  obtain ⟨d_rad, hd_pos, hd_prop⟩ := Metric.eventually_nhds_iff.mp h_ev
  let ε₀ : ℝ := min (d_rad / 2) 1
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) one_pos
  have hε₀_lt_d : dist ε₀ 0 < d_rad := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε₀_le1 : ε₀ ≤ 1 := min_le_right _ _
  have hstep_le : ∀ j ≤ K, stepBound j ε₀ ≤ 1 / 20 := hd_prop hε₀_lt_d
  refine ⟨ε₀, hε₀_pos, ?_⟩
  intro F hF_diff hF_re_le hF_im0 hF_small
  let S₀ : Set ℂ := {z | -2 < z.re ∧ z.re < 3 ∧ t₀ - η < z.im ∧ z.im < t₀ + η}
  let c₀ : ℂ := (5 / 2 : ℝ) + t₀ * I
  have hball_sub_S₀ : ∀ j ≤ K, Metric.ball (c₀ - ((j : ℝ) * (r / 4) : ℂ)) (3 * r / 2) ⊆ S₀ := by
    intro j hj z hz
    have hdist : dist z (c₀ - ((j : ℝ) * (r / 4) : ℂ)) < 3 * r / 2 := Metric.mem_ball.mp hz
    have hre_d : |z.re - (5 / 2 - (j : ℝ) * (r / 4))| < 3 * r / 2 := by
      have h1 : |z.re - (c₀ - ((j : ℝ) * (r / 4) : ℂ)).re| ≤
          ‖z - (c₀ - ((j : ℝ) * (r / 4) : ℂ))‖ := by
        simpa [sub_re] using Complex.abs_re_le_norm (z - (c₀ - ((j : ℝ) * (r / 4) : ℂ)))
      have hcre : (c₀ - ((j : ℝ) * (r / 4) : ℂ)).re = 5 / 2 - (j : ℝ) * (r / 4) := by
        simp [c₀]
      rw [← hcre]
      exact lt_of_le_of_lt h1 (by rwa [← dist_eq_norm])
    have him_d : |z.im - t₀| < 3 * r / 2 := by
      have h1 : |z.im - (c₀ - ((j : ℝ) * (r / 4) : ℂ)).im| ≤
          ‖z - (c₀ - ((j : ℝ) * (r / 4) : ℂ))‖ := by
        simpa [sub_im] using Complex.abs_im_le_norm (z - (c₀ - ((j : ℝ) * (r / 4) : ℂ)))
      have hcim : (c₀ - ((j : ℝ) * (r / 4) : ℂ)).im = t₀ := by simp [c₀]
      rw [← hcim]
      exact lt_of_le_of_lt h1 (by rwa [← dist_eq_norm])
    have hjr_nonneg : 0 ≤ (j : ℝ) * (r / 4) := by positivity
    have hjr_le : (j : ℝ) * (r / 4) ≤ 4 := by
      calc (j : ℝ) * (r / 4) ≤ (K : ℝ) * (r / 4) := by gcongr
        _ = 4 := by simp only [r]; field_simp; norm_num
    have hr_le_q : r ≤ 1 / 4 := hr_le.trans (min_le_left _ _)
    have hr_le_h : r ≤ η / 2 := hr_le.trans (min_le_right _ _)
    rcases abs_lt.mp hre_d with ⟨hre1, hre2⟩
    rcases abs_lt.mp him_d with ⟨him1, him2⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hS₀_open : IsOpen S₀ := by
    have : S₀ = {z : ℂ | -2 < z.re} ∩ {z : ℂ | z.re < 3} ∩
        {z : ℂ | t₀ - η < z.im} ∩ {z : ℂ | z.im < t₀ + η} := by
      ext z; simp [S₀, and_assoc]
    rw [this]
    exact (((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).inter
      (isOpen_lt continuous_const continuous_im)).inter
      (isOpen_lt continuous_im continuous_const)
  have hF_norm_ball : ∀ z ∈ Metric.closedBall c₀ (r / 4), ‖F z‖ ≤ 3 * ε₀ := by
    intro z hz
    have hshift_diff : DifferentiableOn ℂ (fun w => F (c₀ + w)) (Metric.ball 0 r) := by
      intro w hw
      have hcw : c₀ + w ∈ S₀ := by
        apply hball_sub_S₀ 0 (Nat.zero_le K)
        have hw' : ‖w‖ < r := mem_ball_zero_iff.mp hw
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : c₀ + w - (c₀ - ((0 : ℕ) : ℝ) * ((r : ℂ) / 4)) = w := by simp
        rw [hsub]
        linarith
      have h1 := hF_diff.differentiableAt (hS₀_open.mem_nhds hcw)
      exact (h1.comp w (differentiableAt_const c₀ |>.add differentiableAt_id))
        |>.differentiableWithinAt
    have hshift_maps : Set.MapsTo (fun w => F (c₀ + w)) (Metric.ball 0 r) {u | u.re ≤ ε₀} := by
      intro w hw
      have hcw : c₀ + w ∈ Metric.closedBall c₀ d₀ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact le_trans (le_of_lt (mem_ball_zero_iff.mp hw)) hr_le
      exact (le_abs_self _).trans (hF_small _ hcw)
    have hzc : z - c₀ ∈ Metric.ball 0 r := by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith)
    have hbc := Complex.borelCaratheodory hε₀_pos hshift_diff hshift_maps hr_pos hzc
    simp only [add_sub_cancel, add_zero] at hbc
    have hFc0 : ‖F c₀‖ ≤ ε₀ := by
      have hnorm : ‖F c₀‖ = |(F c₀).re| := by
        rw [Complex.norm_def, Complex.normSq_apply, hF_im0, mul_zero, add_zero,
          Real.sqrt_mul_self_eq_abs]
      rw [hnorm]
      exact hF_small c₀ (Metric.mem_closedBall_self hd₀.le)
    have hnorm_d : ‖z - c₀‖ ≤ r / 4 := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    have hdenom : 3 * r / 4 ≤ r - ‖z - c₀‖ := by linarith
    have hdenom_pos : 0 < r - ‖z - c₀‖ := by linarith
    have hterm1 : 2 * ε₀ * ‖z - c₀‖ / (r - ‖z - c₀‖) ≤ 2 * ε₀ * (r / 4) / (3 * r / 4) := by
      apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hdenom
    have hterm2 : ‖F c₀‖ * (r + ‖z - c₀‖) / (r - ‖z - c₀‖) ≤
        ε₀ * (r + r / 4) / (3 * r / 4) := by
      apply div_le_div₀ (by positivity)
      · exact mul_le_mul hFc0 (by linarith) (by positivity) hε₀_pos.le
      · positivity
      · exact hdenom
    have hsum : 2 * ε₀ * (r / 4) / (3 * r / 4) + ε₀ * (r + r / 4) / (3 * r / 4) =
        (7 / 3 : ℝ) * ε₀ := by field_simp; ring
    linarith
  let M : ℝ := 10
  let H : ℂ → ℂ := fun z => F z / (2 * (M : ℂ) - F z)
  have hH_denom : ∀ z ∈ S₀, 2 * (M : ℂ) - F z ≠ 0 := by
    intro z hz h0
    have hre := congrArg Complex.re h0
    simp only [sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero,
      zero_re] at hre
    linarith [hF_re_le z hz]
  have hH_diff : DifferentiableOn ℂ H S₀ :=
    hF_diff.div ((differentiableOn_const _).sub hF_diff) hH_denom
  have hH_le1 : ∀ z ∈ S₀, ‖H z‖ ≤ 1 := by
    intro z hz
    simp only [H, norm_div]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    have hre : (F z).re ≤ M := hF_re_le z hz
    simp only [sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero,
      sub_im, mul_im]
    nlinarith
  have hH_small : ∀ z ∈ Metric.closedBall c₀ (r / 4), ‖H z‖ ≤ ε₀ := by
    intro z hz
    have hFz : ‖F z‖ ≤ 3 * ε₀ := hF_norm_ball z hz
    have hden_ge : 10 ≤ ‖2 * (M : ℂ) - F z‖ := by
      have h1 : ‖(2 * (M : ℂ))‖ - ‖F z‖ ≤ ‖2 * (M : ℂ) - F z‖ := norm_sub_norm_le _ _
      have h2 : ‖(2 * (M : ℂ))‖ = 20 := by
        rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < M)]
        norm_num [M]
      linarith
    simp only [H, norm_div]
    calc ‖F z‖ / ‖2 * (M : ℂ) - F z‖
        ≤ (3 * ε₀) / 10 := div_le_div₀ (by positivity) hFz (by norm_num) hden_ge
      _ ≤ ε₀ := by linarith
  have hchain := propagate_small_chain hr_pos hε₀_pos K
    (fun j hj => (hstep_le j hj).trans (by norm_num))
    (fun j hj => hH_diff.mono (hball_sub_S₀ j (le_of_lt hj)))
    (fun j hj z hz => hH_le1 z (hball_sub_S₀ j (le_of_lt hj)
      (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith)))))
    hH_small
  have hcK_eq : c₀ - ((K : ℝ) * (r / 4) : ℂ) = -(3 / 2 : ℝ) + t₀ * I := by
    have hKr : ((K : ℝ) * (r / 4) : ℂ) = (4 : ℂ) := by
      have : (K : ℝ) * (r / 4) = 4 := by simp only [r]; field_simp; norm_num
      exact_mod_cast this
    simp only [c₀, hKr]
    push_cast; ring
  have hH_end : ‖H (-(3 / 2 : ℝ) + t₀ * I)‖ ≤ 1 / 20 := by
    have := hchain (-(3 / 2 : ℝ) + t₀ * I)
      (by rw [hcK_eq]; exact Metric.mem_closedBall_self (by positivity))
    exact this.trans (hstep_le K le_rfl)
  have hz_mem : -(3 / 2 : ℝ) + t₀ * I ∈ S₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have h1pH_ne : 1 + H (-(3 / 2 : ℝ) + t₀ * I) ≠ 0 := by
    intro h0
    have h1 : ‖H (-(3 / 2 : ℝ) + t₀ * I)‖ = 1 := by
      have : H (-(3 / 2 : ℝ) + t₀ * I) = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one]
    linarith
  have hF_inv : F (-(3 / 2 : ℝ) + t₀ * I) =
      2 * (M : ℂ) * H (-(3 / 2 : ℝ) + t₀ * I) / (1 + H (-(3 / 2 : ℝ) + t₀ * I)) := by
    have hd := hH_denom _ hz_mem
    have hM0 : (M : ℂ) ≠ 0 := by norm_num [M]
    simp only [H]
    field_simp [hd, hM0]
    ring
  have hF_norm : ‖F (-(3 / 2 : ℝ) + t₀ * I)‖ ≤ 20 * (1 / 20 : ℝ) / (1 - 1 / 20) := by
    rw [hF_inv, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < M)]
    have hden : 1 - 1 / 20 ≤ ‖1 + H (-(3 / 2 : ℝ) + t₀ * I)‖ := by
      have h1 : ‖(1 : ℂ)‖ - ‖H (-(3 / 2 : ℝ) + t₀ * I)‖ ≤
          ‖(1 : ℂ) - (-H (-(3 / 2 : ℝ) + t₀ * I))‖ := by
        simpa [norm_neg] using norm_sub_norm_le (1 : ℂ) (-H (-(3 / 2 : ℝ) + t₀ * I))
      rw [sub_neg_eq_add, norm_one] at h1
      linarith
    calc 2 * M * ‖H (-(3 / 2 : ℝ) + t₀ * I)‖ / ‖1 + H (-(3 / 2 : ℝ) + t₀ * I)‖
        ≤ 2 * M * (1 / 20) / (1 - 1 / 20) :=
          div_le_div₀ (by positivity) (by gcongr) (by norm_num) hden
      _ = 20 * (1 / 20) / (1 - 1 / 20) := by norm_num [M]
  have hre_le : (F (-(3 / 2 : ℝ) + t₀ * I)).re ≤ ‖F (-(3 / 2 : ℝ) + t₀ * I)‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  linarith

/-! ### Section 2: Quadratic character and elementary bounds on `completedLFunction` -/

private def quadChar (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

private lemma quadChar_apply (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    quadChar p x = ((quadraticChar (ZMod p) x : ℤ) : ℂ) := rfl

private lemma quadChar_even {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    (quadChar p).Even := by
  have hp2 : p ≠ 2 := by omega
  have hrc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hp2m : p % 2 ≠ 0 := by omega
  change quadChar p (-1) = 1
  rw [quadChar_apply, quadraticChar_neg_one hrc, ZMod.card, ZMod.χ₄_nat_eq_if_mod_four]
  simp [hp4, hp2m]

private lemma quadChar_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    quadChar p ≠ 1 := by
  have hrc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hrc
  intro h1
  have hval := congrArg (fun (χ : DirichletCharacter ℂ p) => χ a) h1
  have ha0 : a ≠ 0 := fun h0 => ha (by rw [h0]; exact ⟨0, by simp⟩)
  have hu : IsUnit a := isUnit_iff_ne_zero.mpr ha0
  rw [quadChar_apply, quadraticChar_neg_one_iff_not_isSquare.mpr ha, MulChar.one_apply hu] at hval
  norm_num at hval

private lemma quadChar_inv (p : ℕ) [Fact p.Prime] :
    (quadChar p)⁻¹ = quadChar p := by
  ext x
  rw [MulChar.inv_apply']
  have hsq : quadChar p (x : ZMod p) * quadChar p (x : ZMod p) = 1 := by
    have hx : (x : ZMod p) ≠ 0 := x.ne_zero
    have h1 : (quadraticChar (ZMod p) (x : ZMod p)) ^ 2 = 1 := quadraticChar_sq_one hx
    rw [quadChar_apply, ← sq, ← Int.cast_pow, h1, Int.cast_one]
  have hmul : quadChar p ((x : ZMod p)⁻¹) * quadChar p (x : ZMod p) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ x.ne_zero, map_one]
  have hne : quadChar p (x : ZMod p) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hsq
    exact zero_ne_one hsq
  exact mul_right_cancel₀ hne (hmul.trans hsq.symm)

private lemma quadChar_isPrimitive {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (quadChar p).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : (quadChar p).conductor ∣ p := DirichletCharacter.conductor_dvd_level _
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hdvd with h1 | hp
  · exfalso
    apply quadChar_ne_one hp2
    have hfact := (quadChar p).factorsThrough_conductor
    rw [h1] at hfact
    rcases hfact with ⟨hd, ψ, hψ⟩
    have hψ1 : ψ = 1 := Subsingleton.elim _ _
    rw [hψ, hψ1, DirichletCharacter.changeLevel_one]
  · exact hp

private lemma norm_rootNumber_quadChar {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ‖DirichletCharacter.rootNumber (quadChar p)‖ = 1 := by
  have hprim : (quadChar p).IsPrimitive := quadChar_isPrimitive hp2
  have hfe1 := hprim.completedLFunction_one_sub (2 : ℂ)
  have hfe2 := hprim.completedLFunction_one_sub (1 - 2 : ℂ)
  rw [sub_sub_cancel] at hfe2
  rw [quadChar_inv] at hfe1 hfe2
  rw [hfe1] at hfe2
  have hne : DirichletCharacter.completedLFunction (quadChar p) 2 ≠ 0 := by
    have hL : DirichletCharacter.LFunction (quadChar p) 2 ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re (quadChar p) (Or.inl (quadChar_ne_one hp2))
        (by norm_num)
    have hG : DirichletCharacter.gammaFactor (quadChar p) 2 ≠ 0 := by
      unfold DirichletCharacter.gammaFactor
      split_ifs
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
    intro h0
    have := DirichletCharacter.LFunction_eq_completed_div_gammaFactor (quadChar p) 2
      (Or.inl (by norm_num))
    rw [h0, zero_div] at this
    exact hL this
  have hpow : (p : ℂ) ^ ((1 - 2 : ℂ) - 1 / 2) * (p : ℂ) ^ ((2 : ℂ) - 1 / 2) = 1 := by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [← Complex.cpow_add _ _ hp0]
    norm_num
  have hsq : DirichletCharacter.rootNumber (quadChar p) ^ 2 = 1 := by
    apply mul_right_cancel₀ hne
    calc DirichletCharacter.rootNumber (quadChar p) ^ 2 *
          DirichletCharacter.completedLFunction (quadChar p) 2
        = ((p : ℂ) ^ ((1 - 2 : ℂ) - 1 / 2) * (p : ℂ) ^ ((2 : ℂ) - 1 / 2)) *
            (DirichletCharacter.rootNumber (quadChar p) ^ 2 *
              DirichletCharacter.completedLFunction (quadChar p) 2) := by rw [hpow, one_mul]
      _ = (p : ℂ) ^ ((1 - 2 : ℂ) - 1 / 2) * DirichletCharacter.rootNumber (quadChar p) *
            ((p : ℂ) ^ ((2 : ℂ) - 1 / 2) * DirichletCharacter.rootNumber (quadChar p) *
              DirichletCharacter.completedLFunction (quadChar p) 2) := by ring
      _ = DirichletCharacter.completedLFunction (quadChar p) 2 := hfe2.symm
      _ = 1 * DirichletCharacter.completedLFunction (quadChar p) 2 := (one_mul _).symm
  have hnorm_sq : ‖DirichletCharacter.rootNumber (quadChar p)‖ ^ 2 = 1 := by
    rw [← norm_pow, hsq, norm_one]
  nlinarith [norm_nonneg (DirichletCharacter.rootNumber (quadChar p))]

private lemma sum_exp_neg_pi_nat_le {x : ℝ} (hx : 1 ≤ x) :
    ∑' n : ℕ, Real.exp (-π * ((n : ℝ) + 1) * x) ≤ 2 * Real.exp (-π * x) := by
  have hpi : (1 : ℝ) < π := by linarith [Real.pi_gt_three]
  have hq_pos : 0 < Real.exp (-π * x) := Real.exp_pos _
  have hq_le : Real.exp (-π * x) ≤ 1 / 2 := by
    have : 2 ≤ Real.exp (π * x) := by
      have h1 : π * x + 1 ≤ Real.exp (π * x) := Real.add_one_le_exp (π * x)
      nlinarith [Real.pi_gt_three]
    rw [show -π * x = -(π * x) by ring, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  have hq_lt : Real.exp (-π * x) < 1 := lt_of_le_of_lt hq_le (by norm_num)
  have hgeom : HasSum (fun n : ℕ => Real.exp (-π * x) * (Real.exp (-π * x)) ^ n)
      (Real.exp (-π * x) * (1 - Real.exp (-π * x))⁻¹) :=
    (hasSum_geometric_of_lt_one hq_pos.le hq_lt).mul_left _
  have heq : (fun n : ℕ => Real.exp (-π * ((n : ℝ) + 1) * x)) =
      (fun n : ℕ => Real.exp (-π * x) * (Real.exp (-π * x)) ^ n) := by
    funext n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  rw [heq, hgeom.tsum_eq]
  have hinv : (1 - Real.exp (-π * x))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  nlinarith

private lemma evenKernel_le_six_exp {p : ℕ} [Fact p.Prime] {j : ZMod p} (hj : j ≠ 0)
    {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ HurwitzZeta.evenKernel (ZMod.toAddCircle j) x ∧
      HurwitzZeta.evenKernel (ZMod.toAddCircle j) x ≤
        6 * Real.exp (-π * x / (p : ℝ) ^ 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  let a : ℝ := (j.val : ℝ) / (p : ℝ)
  have hja_pos : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj ((ZMod.val_eq_zero j).mp h))
  have hja_lt : j.val + 1 ≤ p := j.val_lt
  have ha_ge : 1 / (p : ℝ) ≤ a := div_le_div_of_nonneg_right (by exact_mod_cast hja_pos) hp_pos.le
  have h1a_ge : 1 / (p : ℝ) ≤ 1 - a := by
    have : 1 - a = ((p - j.val : ℕ) : ℝ) / (p : ℝ) := by
      rw [Nat.cast_sub j.val_lt.le, sub_div, div_self hp_pos.ne']
    rw [this]
    have hsub_pos : 1 ≤ p - j.val := Nat.sub_pos_of_lt j.val_lt
    exact div_le_div_of_nonneg_right (by exact_mod_cast hsub_pos) hp_pos.le
  have hto : ZMod.toAddCircle j = (a : UnitAddCircle) := ZMod.toAddCircle_apply j
  rw [hto]
  have hsum := HurwitzZeta.hasSum_int_evenKernel a (lt_of_lt_of_le zero_lt_one hx)
  refine ⟨?_, ?_⟩
  · rw [← hsum.tsum_eq]
    exact tsum_nonneg fun n => (Real.exp_pos _).le
  · have hsplit := hsum.nat_add_neg
    have hnat_summ : Summable (fun n : ℕ => Real.exp (-π * ((n : ℝ) + a) ^ 2 * x)) :=
      hsum.summable.comp_injective Int.ofNat_injective
    have hneg_summ : Summable (fun n : ℕ => Real.exp (-π * ((-(n : ℝ) - 1) + a) ^ 2 * x)) := by
      have hinj : Function.Injective (fun n : ℕ => -(n : ℤ) - 1) := by
        intro m n h
        have : (m : ℤ) = (n : ℤ) := by linarith
        exact Int.ofNat.inj this
      have := hsum.summable.comp_injective hinj
      simpa [Function.comp_def] using this
    have hnat_eq : ∑' n : ℕ, Real.exp (-π * ((n : ℝ) + a) ^ 2 * x) =
        Real.exp (-π * a ^ 2 * x) +
          ∑' n : ℕ, Real.exp (-π * (((n : ℝ) + 1) + a) ^ 2 * x) := by
      rw [hnat_summ.tsum_eq_zero_add]
      simp [Nat.cast_add, Nat.cast_one]
    have hneg_eq : ∑' n : ℕ, Real.exp (-π * ((-(n : ℝ) - 1) + a) ^ 2 * x) =
        Real.exp (-π * (a - 1) ^ 2 * x) +
          ∑' n : ℕ, Real.exp (-π * (-(n : ℝ) - 2 + a) ^ 2 * x) := by
      rw [hneg_summ.tsum_eq_zero_add]
      simp only [Nat.cast_zero, neg_zero, zero_sub, Nat.cast_add, Nat.cast_one]
      congr 1
      · congr 1; ring
      · refine tsum_congr fun n => ?_; congr 1; ring
    have htot : HurwitzZeta.evenKernel (a : UnitAddCircle) x =
        (∑' n : ℕ, Real.exp (-π * ((n : ℝ) + a) ^ 2 * x)) +
          (∑' n : ℕ, Real.exp (-π * ((-(n : ℝ) - 1) + a) ^ 2 * x)) := by
      have hsplit_eq : ∑' n : ℕ, (Real.exp (-π * ((n : ℤ) + a) ^ 2 * x) +
          Real.exp (-π * ((-(n : ℤ) - 1 : ℤ) + a) ^ 2 * x)) =
          HurwitzZeta.evenKernel (a : UnitAddCircle) x := by
        have h1 := hsplit.tsum_eq
        have h2 : ∑' n : ℕ, (Real.exp (-π * ((n : ℤ) + a) ^ 2 * x) +
            Real.exp (-π * ((-(n : ℤ) : ℤ) + a) ^ 2 * x)) =
            HurwitzZeta.evenKernel (a : UnitAddCircle) x + Real.exp (-π * a ^ 2 * x) := by
          simpa using h1
        have hneg0 : Summable (fun n : ℕ => Real.exp (-π * ((-(n : ℤ) : ℤ) + a) ^ 2 * x)) :=
          hsum.summable.comp_injective (fun m n h => by
            have : (m : ℤ) = (n : ℤ) := by linarith
            exact Int.ofNat.inj this)
        have hnat0 : Summable (fun n : ℕ => Real.exp (-π * ((n : ℤ) + a) ^ 2 * x)) :=
          hsum.summable.comp_injective Int.ofNat_injective
        rw [hnat0.tsum_add hneg0, hneg0.tsum_eq_zero_add] at h2
        simp only [Nat.cast_zero, neg_zero, Int.cast_zero, zero_add] at h2
        have hshift : ∑' b : ℕ, Real.exp (-π * ((-((b + 1 : ℕ) : ℤ) : ℤ) + a) ^ 2 * x) =
            ∑' n : ℕ, Real.exp (-π * ((-(n : ℤ) - 1 : ℤ) + a) ^ 2 * x) := by
          refine tsum_congr fun n => ?_; push_cast; congr 1; ring
        rw [hnat0.tsum_add (hneg_summ.congr fun n => by push_cast; rfl), ← hshift]
        linarith
      rw [← hsplit_eq, ← hnat_summ.tsum_add hneg_summ]
      refine tsum_congr fun n => ?_
      push_cast; rfl
    have hgeom_summ : Summable (fun n : ℕ => Real.exp (-π * ((n : ℝ) + 1) * x)) := by
      have hq_pos : 0 < Real.exp (-π * x) := Real.exp_pos _
      have hq_lt : Real.exp (-π * x) < 1 := by
        rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_gt_three]
      have h1 := ((hasSum_geometric_of_lt_one hq_pos.le hq_lt).mul_left
        (Real.exp (-π * x))).summable
      refine h1.congr fun n => ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have htail1 : ∑' n : ℕ, Real.exp (-π * (((n : ℝ) + 1) + a) ^ 2 * x) ≤
        2 * Real.exp (-π * x) := by
      calc ∑' n : ℕ, Real.exp (-π * (((n : ℝ) + 1) + a) ^ 2 * x)
          ≤ ∑' n : ℕ, Real.exp (-π * ((n : ℝ) + 1) * x) := by
            refine Summable.tsum_le_tsum (fun n => Real.exp_le_exp.mpr ?_) ?_ hgeom_summ
            · have ha0 : 0 ≤ a := by positivity
              have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
              have hsq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1 + a) ^ 2 := by nlinarith
              have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ π * x by positivity)
              linarith
            · exact (hnat_summ.comp_injective Nat.succ_injective).congr fun n => by
                simp [Nat.cast_add]
        _ ≤ 2 * Real.exp (-π * x) := sum_exp_neg_pi_nat_le hx
    have htail2 : ∑' n : ℕ, Real.exp (-π * (-(n : ℝ) - 2 + a) ^ 2 * x) ≤
        2 * Real.exp (-π * x) := by
      calc ∑' n : ℕ, Real.exp (-π * (-(n : ℝ) - 2 + a) ^ 2 * x)
          ≤ ∑' n : ℕ, Real.exp (-π * ((n : ℝ) + 1) * x) := by
            refine Summable.tsum_le_tsum (fun n => Real.exp_le_exp.mpr ?_) ?_ hgeom_summ
            · have ha1 : a ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast j.val_lt.le)
              have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
              have hsq : (n : ℝ) + 1 ≤ (-(n : ℝ) - 2 + a) ^ 2 := by nlinarith
              have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ π * x by positivity)
              linarith
            · exact (hneg_summ.comp_injective Nat.succ_injective).congr fun n => by
                dsimp only [Function.comp_def]; push_cast; congr 1; ring
        _ ≤ 2 * Real.exp (-π * x) := sum_exp_neg_pi_nat_le hx
    have h0_le : Real.exp (-π * a ^ 2 * x) ≤ Real.exp (-π * x / (p : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hsq : 1 / (p : ℝ) ^ 2 ≤ a ^ 2 := by
        have := mul_self_le_mul_self (by positivity) ha_ge
        simpa [one_div, inv_pow, sq] using this
      have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ π * x by positivity)
      linarith [show -π * x / (p : ℝ) ^ 2 = -(π * x * (1 / (p : ℝ) ^ 2)) by ring]
    have h1_le : Real.exp (-π * (a - 1) ^ 2 * x) ≤ Real.exp (-π * x / (p : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hsq : 1 / (p : ℝ) ^ 2 ≤ (a - 1) ^ 2 := by
        have := mul_self_le_mul_self (by positivity) h1a_ge
        have hsq' : (a - 1) ^ 2 = (1 - a) ^ 2 := by ring
        rw [hsq']
        simpa [one_div, inv_pow, sq] using this
      have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ π * x by positivity)
      linarith [show -π * x / (p : ℝ) ^ 2 = -(π * x * (1 / (p : ℝ) ^ 2)) by ring]
    have hexp_le : Real.exp (-π * x) ≤ Real.exp (-π * x / (p : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hp2_ge : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      rw [le_div_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hp2_ge (show 0 ≤ π * x by positivity)
      linarith
    rw [htot, hnat_eq, hneg_eq]
    linarith

private lemma abs_cosKernel_sub_one_le (a : UnitAddCircle) {u : ℝ} (hu : 1 ≤ u) :
    |HurwitzZeta.cosKernel a u - 1| ≤ 4 * Real.exp (-π * u) := by
  induction a using QuotientAddGroup.induction_on with
  | H a' =>
    have hsum := HurwitzZeta.hasSum_nat_cosKernel₀ a' (lt_of_lt_of_le zero_lt_one hu)
    rw [← hsum.tsum_eq]
    have hgeom_summ : Summable (fun n : ℕ => 2 * Real.exp (-π * ((n : ℝ) + 1) * u)) := by
      have hq_pos : 0 < Real.exp (-π * u) := Real.exp_pos _
      have hq_lt : Real.exp (-π * u) < 1 := by
        rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_gt_three]
      have h1 := ((hasSum_geometric_of_lt_one hq_pos.le hq_lt).mul_left
        (Real.exp (-π * u))).summable
      refine (h1.mul_left 2).congr fun n => ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 2; ring
    have hpt_le : ∀ n : ℕ,
        ‖2 * Real.cos (2 * π * a' * ((n : ℝ) + 1)) * Real.exp (-π * ((n : ℝ) + 1) ^ 2 * u)‖ ≤
        2 * Real.exp (-π * ((n : ℝ) + 1) * u) := by
      intro n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _)]
      have hcos : |Real.cos (2 * π * a' * ((n : ℝ) + 1))| ≤ 1 := Real.abs_cos_le_one _
      have hexp : Real.exp (-π * ((n : ℝ) + 1) ^ 2 * u) ≤ Real.exp (-π * ((n : ℝ) + 1) * u) := by
        apply Real.exp_le_exp.mpr
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hsq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ π * u by positivity)
        linarith
      nlinarith [Real.exp_pos (-π * ((n : ℝ) + 1) ^ 2 * u)]
    have hsumm_norm : Summable (fun n : ℕ =>
        ‖2 * Real.cos (2 * π * a' * ((n : ℝ) + 1)) * Real.exp (-π * ((n : ℝ) + 1) ^ 2 * u)‖) :=
      hgeom_summ.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_le
    have hle : |∑' n : ℕ, 2 * Real.cos (2 * π * a' * ((n : ℝ) + 1)) *
        Real.exp (-π * ((n : ℝ) + 1) ^ 2 * u)| ≤
        ∑' n : ℕ, 2 * Real.exp (-π * ((n : ℝ) + 1) * u) :=
      (norm_tsum_le_tsum_norm hsumm_norm).trans (Summable.tsum_le_tsum hpt_le hsumm_norm hgeom_summ)
    rw [tsum_mul_left] at hle
    linarith [sum_exp_neg_pi_nat_le hu]

private lemma integral_mul_exp_neg_Ioi_one {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-c * x)) (Ioi 1) ∧
      ∫ x in Ioi (1 : ℝ), x * Real.exp (-c * x) ≤ 2 / c ^ 2 := by
  let F : ℝ → ℝ := fun x => -(x / c + 1 / c ^ 2) * Real.exp (-c * x)
  have hderiv : ∀ x ∈ Ici (1 : ℝ), HasDerivAt F (x * Real.exp (-c * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -(t / c + 1 / c ^ 2)) (-(1 / c)) x :=
      ((hasDerivAt_id x).div_const c |>.add_const (1 / c ^ 2)).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-c * t))
        (Real.exp (-c * x) * (-c)) x := by
      have := (hasDerivAt_id x |>.const_mul (-c)).exp
      simpa [mul_comm, id] using this
    have hmul := h1.mul h2
    have heq_d : -(1 / c) * Real.exp (-c * x) + -(x / c + 1 / c ^ 2) * (Real.exp (-c * x) * (-c)) =
        x * Real.exp (-c * x) := by
      have hc0 : c ≠ 0 := hc.ne'
      field_simp [hc0]
      ring
    rwa [heq_d] at hmul
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x * Real.exp (-c * x)) atTop (𝓝 0) := by
      have h := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hcomp := (h.comp (tendsto_id.const_mul_atTop hc)).div_const c
      have h0 : (0 : ℝ) / c = 0 := zero_div c
      rw [h0] at hcomp
      refine hcomp.congr fun x => ?_
      dsimp only [Function.comp_def, id]
      have hc0 : c ≠ 0 := hc.ne'
      rw [pow_one, show -(c * x) = -c * x by ring]
      field_simp [hc0]
    have h2 : Tendsto (fun x : ℝ => Real.exp (-c * x)) atTop (𝓝 0) := by
      have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
      refine hcomp.congr fun x => ?_
      dsimp only [Function.comp_def, id]; congr 1; ring
    have heq : F = fun x => -(1 / c) * (x * Real.exp (-c * x)) -
        (1 / c ^ 2) * Real.exp (-c * x) := by
      funext x; simp only [F]; ring
    rw [heq]
    have hsub := (h1.const_mul (-(1 / c))).sub (h2.const_mul (1 / c ^ 2))
    simpa only [mul_zero, sub_self] using hsub
  have hnonneg : ∀ x ∈ Ioi (1 : ℝ), 0 ≤ x * Real.exp (-c * x) := fun x hx =>
    mul_nonneg (by linarith [mem_Ioi.mp hx]) (Real.exp_pos _).le
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun x hx => hnonneg x hx) hlim
  refine ⟨?_, ?_⟩
  · exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x hx => hnonneg x hx) hlim
  · rw [hint, zero_sub]
    have hF1 : -F 1 = (1 / c + 1 / c ^ 2) * Real.exp (-c) := by
      simp only [F, mul_one, neg_mul, neg_neg]
    rw [hF1]
    have hexp_le : Real.exp (-c) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    by_cases h1 : 1 ≤ c
    · have hce : c * Real.exp (-c) ≤ 1 := by
        have : c + 1 ≤ Real.exp c := Real.add_one_le_exp c
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos c)]
        linarith
      calc (1 / c + 1 / c ^ 2) * Real.exp (-c)
          = (c * Real.exp (-c) + Real.exp (-c)) / c ^ 2 := by
              have hc0 : c ≠ 0 := hc.ne'; field_simp [hc0]
        _ ≤ (1 + 1) / c ^ 2 := by gcongr
        _ = 2 / c ^ 2 := by norm_num
    · push Not at h1
      have : 1 / c ≤ 1 / c ^ 2 := by
        rw [div_le_div_iff₀ hc (by positivity)]; nlinarith
      calc (1 / c + 1 / c ^ 2) * Real.exp (-c)
          ≤ (1 / c ^ 2 + 1 / c ^ 2) * 1 := by
            exact mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by positivity)
        _ = 2 / c ^ 2 := by ring

private lemma norm_completedHurwitzZetaEven₀_le {p : ℕ} [Fact p.Prime]
    {j : ZMod p} (hj : j ≠ 0) {s : ℂ} (hs1 : -2 ≤ s.re) (hs2 : s.re ≤ 3) :
    ‖HurwitzZeta.completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖ ≤ 5 * (p : ℝ) ^ 4 := by
  let a : UnitAddCircle := ZMod.toAddCircle j
  have ha0 : a ≠ 0 := fun h => hj (ZMod.toAddCircle_eq_zero.mp h)
  let P := HurwitzZeta.hurwitzEvenFEPair a
  have hconv : MellinConvergent P.f_modif (s / 2) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1
  change ‖mellin P.f_modif (s / 2) / 2‖ ≤ 5 * (p : ℝ) ^ 4
  rw [norm_div, Complex.norm_ofNat]
  have hsplit : mellin P.f_modif (s / 2) =
      (∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (s / 2 - 1) • P.f_modif x) +
        (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s / 2 - 1) • P.f_modif x) := by
    unfold mellin
    have hIoi : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Ioo (0 : ℝ) 1 ∪ Ioi 1 : Set ℝ) := by
      have h1 : Ioi (0 : ℝ) = Ioo 0 1 ∪ {1} ∪ Ioi 1 := by
        ext x; simp only [mem_Ioi, mem_union, mem_Ioo, mem_singleton_iff]
        constructor
        · intro hx; rcases lt_trichotomy x 1 with h | rfl | h <;> tauto
        · rintro ((⟨h, _⟩ | rfl) | h) <;> linarith
      have h2 : Ioo (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 \ {1} := by
        ext x; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi, Set.mem_sdiff,
          Set.mem_singleton_iff]
        constructor
        · rintro (⟨h1, h2⟩ | h)
          · exact ⟨h1, ne_of_lt h2⟩
          · exact ⟨lt_trans zero_lt_one h, ne_of_gt h⟩
        · rintro ⟨h1, h2⟩; rcases lt_or_gt_of_ne h2 with h | h <;> tauto
      rw [h2]
      refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
      · have hsub : Ioi (0 : ℝ) \ (Ioi 0 \ {1}) ⊆ ({1} : Set ℝ) := fun x hx => by
          by_contra h1
          exact hx.2 ⟨hx.1, h1⟩
        exact measure_mono_null hsub (measure_singleton 1)
      · rw [Set.sdiff_eq_empty.mpr Set.sdiff_subset, measure_empty]
    have hInt_all : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s / 2 - 1) • P.f_modif x) (Ioi 0) :=
      hconv
    have hInt1 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s / 2 - 1) • P.f_modif x) (Ioo 0 1) :=
      hInt_all.mono_set Ioo_subset_Ioi_self
    have hInt2 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s / 2 - 1) • P.f_modif x) (Ioi 1) :=
      hInt_all.mono_set (Ioi_subset_Ioi zero_le_one)
    rw [setIntegral_congr_set hIoi, setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 =>
      not_lt.mpr (le_of_lt (mem_Ioi.mp h2)) (mem_Ioo.mp h1).2) measurableSet_Ioi hInt1 hInt2]
  have hB1 : ‖∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (s / 2 - 1) • P.f_modif x‖ ≤ 4 := by
    have hpt : ∀ x ∈ Ioo (0 : ℝ) 1,
        ‖(x : ℂ) ^ (s / 2 - 1) • P.f_modif x‖ ≤ (4 : ℝ) := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := hx.2
      have hfm : P.f_modif x =
          ((x ^ (-(1 / 2 : ℝ)) * (HurwitzZeta.cosKernel a (1 / x) - 1) : ℝ) : ℂ) := by
        simp only [WeakFEPair.f_modif, P, HurwitzZeta.hurwitzEvenFEPair, Pi.add_apply,
          indicator_of_notMem (notMem_Ioi.mpr hx1.le), zero_add,
          indicator_of_mem hx, Function.comp_apply, one_mul, smul_eq_mul, mul_one,
          HurwitzZeta.evenKernel_functional_equation a x]
        rw [Real.rpow_neg hx0.le, ← one_div]
        push_cast; ring
      rw [hfm, smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
        Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
      have hcos := abs_cosKernel_sub_one_le a (one_le_one_div hx0 hx1.le)
      have hre : (s / 2 - 1).re = s.re / 2 - 1 := by simp
      rw [hre]
      have hpow_le : x ^ (s.re / 2 - 1) * x ^ (-(1 / 2 : ℝ)) ≤ (1 / x) ^ (3 : ℕ) := by
        rw [← Real.rpow_add hx0]
        have hrhs : (1 / x) ^ (3 : ℕ) = x ^ (-3 : ℝ) := by
          rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hx0.le]; norm_num
        rw [hrhs]
        exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le (by linarith)
      have hu_exp : (1 / x) ^ (3 : ℕ) * Real.exp (-π * (1 / x)) ≤ 1 := by
        let u := 1 / x
        have hu_pos : 0 < u := one_div_pos.mpr hx0
        have htay : (π * u) ^ 3 / 6 ≤ Real.exp (π * u) := by
          have hsum4 := Real.sum_le_exp_of_nonneg (show 0 ≤ π * u by positivity) 4
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum4
          have h0 : 0 ≤ (1 : ℝ) + π * u + (π * u) ^ 2 / 2 := by positivity
          have h6 : (Nat.cast 6 : ℝ) = 6 := by norm_num
          norm_num at hsum4
          linarith [show (π * u) ^ 3 / 6 = (π * u) ^ 3 * (1 / 6) by ring,
            show (π * u) ^ 2 / 2 = (π * u) ^ 2 * (1 / 2) by ring]
        have hpi3 : (6 : ℝ) ≤ π ^ 3 := by
          have h3 : (3 : ℝ) ^ 3 ≤ π ^ 3 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 3
          norm_num at h3
          linarith
        rw [show -π * u = -(π * u) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_one (Real.exp_pos _)]
        have : u ^ 3 ≤ (π * u) ^ 3 / 6 := by
          rw [mul_pow]; nlinarith [pow_pos hu_pos 3]
        exact this.trans htay
      calc x ^ (s.re / 2 - 1) * (x ^ (-(1 / 2 : ℝ)) * |HurwitzZeta.cosKernel a (1 / x) - 1|)
          = (x ^ (s.re / 2 - 1) * x ^ (-(1 / 2 : ℝ))) *
              |HurwitzZeta.cosKernel a (1 / x) - 1| := by ring
        _ ≤ (1 / x) ^ 3 * (4 * Real.exp (-π * (1 / x))) :=
          mul_le_mul hpow_le hcos (abs_nonneg _) (by positivity)
        _ = 4 * ((1 / x) ^ 3 * Real.exp (-π * (1 / x))) := by ring
        _ ≤ 4 * 1 := by gcongr
        _ = 4 := mul_one 4
    have hvol : volume.real (Ioo (0 : ℝ) 1) = 1 := by
      simp [Measure.real, Real.volume_Ioo]
    calc ‖∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (s / 2 - 1) • P.f_modif x‖
        ≤ ∫ x in Ioo (0 : ℝ) 1, ‖(x : ℂ) ^ (s / 2 - 1) • P.f_modif x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioo (0 : ℝ) 1, (4 : ℝ) := by
          refine setIntegral_mono_on (hconv.mono_set Ioo_subset_Ioi_self).norm
            (integrableOn_const (by simp)) measurableSet_Ioo hpt
      _ = 4 := by simp [hvol]
  have hB2 : ‖∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s / 2 - 1) • P.f_modif x‖ ≤ 6 * (p : ℝ) ^ 4 := by
    let c : ℝ := π / (p : ℝ) ^ 2
    have hc : 0 < c := by
      have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      positivity
    have ⟨hint_c, hval_c⟩ := integral_mul_exp_neg_Ioi_one hc
    have hpt : ∀ x ∈ Ioi (1 : ℝ),
        ‖(x : ℂ) ^ (s / 2 - 1) • P.f_modif x‖ ≤ 6 * (x * Real.exp (-c * x)) := by
      intro x hx
      have hx1 : (1 : ℝ) < x := mem_Ioi.mp hx
      have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx1
      have hfm : P.f_modif x = ((HurwitzZeta.evenKernel a x : ℝ) : ℂ) := by
        simp only [WeakFEPair.f_modif, P, HurwitzZeta.hurwitzEvenFEPair, Pi.add_apply,
          indicator_of_mem hx, indicator_of_notMem (notMem_Ioo_of_ge hx1.le), add_zero,
          Function.comp_apply, ha0, ↓reduceIte, sub_zero]
      rw [hfm, smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
        Complex.norm_real, Real.norm_eq_abs]
      have ⟨hke0, hke_le⟩ := evenKernel_le_six_exp hj hx1.le
      rw [abs_of_nonneg hke0]
      have hre : (s / 2 - 1).re = s.re / 2 - 1 := by simp
      rw [hre]
      have hpow_le : x ^ (s.re / 2 - 1) ≤ x := by
        have h1 : x ^ (s.re / 2 - 1) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
        simpa using h1
      have hcx : -π * x / (p : ℝ) ^ 2 = -c * x := by simp only [c]; ring
      rw [hcx] at hke_le
      calc x ^ (s.re / 2 - 1) * HurwitzZeta.evenKernel a x
          ≤ x * (6 * Real.exp (-c * x)) :=
            mul_le_mul hpow_le hke_le hke0 hx0.le
        _ = 6 * (x * Real.exp (-c * x)) := by ring
    calc ‖∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s / 2 - 1) • P.f_modif x‖
        ≤ ∫ x in Ioi (1 : ℝ), ‖(x : ℂ) ^ (s / 2 - 1) • P.f_modif x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (1 : ℝ), 6 * (x * Real.exp (-c * x)) :=
          setIntegral_mono_on (hconv.mono_set (Ioi_subset_Ioi zero_le_one)).norm
            (hint_c.const_mul 6) measurableSet_Ioi hpt
      _ = 6 * ∫ x in Ioi (1 : ℝ), x * Real.exp (-c * x) := integral_const_mul _ _
      _ ≤ 6 * (2 / c ^ 2) := by gcongr
      _ = (12 / π ^ 2) * (p : ℝ) ^ 4 := by simp only [c]; field_simp; ring
      _ ≤ 6 * (p : ℝ) ^ 4 := by
        have hpi2 : (2 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
        have : 12 / π ^ 2 ≤ 6 := (div_le_iff₀ (by positivity)).mpr (by linarith)
        gcongr
  have htot : ‖mellin P.f_modif (s / 2)‖ ≤ 4 + 6 * (p : ℝ) ^ 4 := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hB1 hB2)
  have hp4 : (1 : ℝ) ≤ (p : ℝ) ^ 4 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    exact one_le_pow₀ hp1
  linarith

private lemma norm_completedLFunction_quadChar_le {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) {s : ℂ} (hs1 : -2 ≤ s.re) (hs2 : s.re ≤ 3) :
    ‖DirichletCharacter.completedLFunction (quadChar p) s‖ ≤ 5 * (p : ℝ) ^ 7 := by
  have hp2 : p ≠ 2 := by omega
  have heven : (quadChar p).Even := quadChar_even hp4
  have hsum0 : ∑ j : ZMod p, quadChar p j = 0 :=
    (quadChar p).sum_eq_zero_of_ne_one (quadChar_ne_one hp2)
  have hzero : quadChar p 0 = 0 := (quadChar p).map_zero' (Fact.out : p.Prime).ne_one
  have hdef : DirichletCharacter.completedLFunction (quadChar p) s =
      (p : ℂ) ^ (-s) * ∑ j : ZMod p, quadChar p j *
        HurwitzZeta.completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s := by
    rw [DirichletCharacter.completedLFunction, ZMod.completedLFunction_def_even heven.to_fun]
    congr 1
    simp only [HurwitzZeta.completedHurwitzZetaEven_eq, ZMod.toAddCircle_eq_zero,
      mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ j : ZMod p, quadChar p j * ((if j = 0 then (1 : ℂ) else 0) / s) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = 0 <;> simp [hj, hzero]
    have h2 : ∑ j : ZMod p, quadChar p j * (1 / (1 - s)) = 0 := by
      rw [← Finset.sum_mul, hsum0, zero_mul]
    rw [h1, h2, sub_zero, sub_zero]
  rw [hdef, norm_mul]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hpow : ‖(p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ 2 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
    calc (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      _ = (p : ℝ) ^ 2 := by norm_cast
  have hsum_le : ‖∑ j : ZMod p, quadChar p j *
      HurwitzZeta.completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖ ≤
      (p : ℝ) * (5 * (p : ℝ) ^ 4) := by
    calc ‖∑ j : ZMod p, quadChar p j *
            HurwitzZeta.completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖
        ≤ ∑ j : ZMod p, ‖quadChar p j *
            HurwitzZeta.completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖ := norm_sum_le _ _
      _ ≤ ∑ _j : ZMod p, (5 * (p : ℝ) ^ 4) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j = 0
        · rw [hj, hzero, zero_mul, norm_zero]; positivity
        · rw [norm_mul]
          have hq1 : ‖quadChar p j‖ ≤ 1 := (quadChar p).norm_le_one j
          exact (mul_le_mul hq1 (norm_completedHurwitzZetaEven₀_le hj hs1 hs2)
            (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      _ = (p : ℝ) * (5 * (p : ℝ) ^ 4) := by simp [ZMod.card]
  calc ‖(p : ℂ) ^ (-s)‖ * ‖∑ j : ZMod p, quadChar p j *
          HurwitzZeta.completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖
      ≤ (p : ℝ) ^ 2 * ((p : ℝ) * (5 * (p : ℝ) ^ 4)) :=
        mul_le_mul hpow hsum_le (norm_nonneg _) (by positivity)
    _ = 5 * (p : ℝ) ^ 7 := by ring

private lemma norm_LFunction_bounds_of_two_le_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 2 ≤ s.re) :
    1 / 4 ≤ ‖DirichletCharacter.LFunction χ s‖ ∧
      ‖DirichletCharacter.LFunction χ s‖ ≤ 7 / 4 := by
  have hs1 : 1 < s.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  have hsumm_norm : Summable (fun n : ℕ => ‖LSeries.term (fun k => χ k) s n‖) :=
    (ZMod.LSeriesSummable_of_one_lt_re χ hs1).norm
  have hsumm : Summable (fun n : ℕ => LSeries.term (fun k => χ k) s n) :=
    hsumm_norm.of_norm
  have hsplit : LSeries (fun k => χ k) s =
      1 + ∑' n : ℕ, LSeries.term (fun k => χ k) s (n + 2) := by
    rw [LSeries, hsumm.tsum_eq_zero_add]
    have h2 := (hsumm.comp_injective Nat.succ_injective).tsum_eq_zero_add
    dsimp only [Function.comp_def] at h2
    rw [h2]
    simp [Nat.add_assoc]
  have htail_le : ‖∑' n : ℕ, LSeries.term (fun k => χ k) s (n + 2)‖ ≤ 3 / 4 := by
    have hinj2 : Function.Injective (fun n : ℕ => n + 2) := fun a b h => Nat.add_right_cancel h
    have hsumm_t : Summable (fun n : ℕ => ‖LSeries.term (fun k => χ k) s (n + 2)‖) :=
      hsumm_norm.comp_injective hinj2
    have hsq_summ : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) := by
      have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective hinj2
      simpa [Function.comp_def, one_div] using h
    have hterm_le : ∀ n : ℕ, ‖LSeries.term (fun k => χ k) s (n + 2)‖ ≤
        (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
      intro n
      rw [LSeries.term_of_ne_zero (by omega), norm_div, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      have h1 : ‖χ ((n + 2 : ℕ) : ZMod N)‖ ≤ 1 := χ.norm_le_one (n + 2 : ℕ)
      have h2 : ((n + 2 : ℕ) : ℝ) ^ 2 ≤ ((n + 2 : ℕ) : ℝ) ^ s.re := by
        have hge : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
        simpa using Real.rpow_le_rpow_of_exponent_le hge hs
      exact div_le_div₀ zero_le_one h1 (by positivity) h2
    have hsq_le : ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤ 3 / 4 := by
      rw [hsq_summ.tsum_eq_zero_add]
      have h0 : (1 : ℝ) / ((0 + 2 : ℕ) : ℝ) ^ 2 = 1 / 4 := by norm_num
      rw [h0]
      have htele : ∀ M : ℕ,
          ∑ n ∈ Finset.range M, (1 : ℝ) / ((n + 3 : ℕ) : ℝ) ^ 2 ≤ 1 / 2 := by
        intro M
        have h2 : ∑ n ∈ Finset.range M, ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) -
            (1 : ℝ) / ((n + 3 : ℕ) : ℝ)) = 1 / 2 - 1 / ((M + 2 : ℕ) : ℝ) := by
          induction M with
          | zero => norm_num
          | succ M ih =>
            rw [Finset.sum_range_succ, ih]
            simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
            rw [show (M : ℝ) + 1 + 2 = (M : ℝ) + 3 by ring]
            ring
        have h1 : ∑ n ∈ Finset.range M, (1 : ℝ) / ((n + 3 : ℕ) : ℝ) ^ 2 ≤
            ∑ n ∈ Finset.range M, ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) -
              (1 : ℝ) / ((n + 3 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have h2' : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have h3' : (0 : ℝ) < (n : ℝ) + 3 := by positivity
          push_cast
          rw [div_sub_div _ _ h2'.ne' h3'.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith [h1, h2, show (0 : ℝ) ≤ 1 / ((M + 2 : ℕ) : ℝ) by positivity]
      have hrest : ∑' n : ℕ, (1 : ℝ) / ((n + 1 + 2 : ℕ) : ℝ) ^ 2 ≤ 1 / 2 := by
        have hsumm3 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 3 : ℕ) : ℝ) ^ 2) :=
          hsq_summ.comp_injective Nat.succ_injective
        have hlim := hsumm3.hasSum.tendsto_sum_nat
        have hle := le_of_tendsto hlim (Eventually.of_forall htele)
        simpa [Nat.add_assoc] using hle
      linarith
    exact (norm_tsum_le_tsum_norm hsumm_t).trans
      ((Summable.tsum_le_tsum hterm_le hsumm_t hsq_summ).trans hsq_le)
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · have := norm_sub_norm_le (1 : ℂ) (-∑' n : ℕ, LSeries.term (fun k => χ k) s (n + 2))
    simp only [sub_neg_eq_add, norm_one, norm_neg] at this
    linarith
  · exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)

/-! ### Section 3: Dedekind zeta factorization for prime cyclotomic fields -/

private def idealCount (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (NumberField.RingOfIntegers K) // Ideal.absNorm I = n}

private lemma idealCount_zero (K : Type*) [Field K] [NumberField K] :
    idealCount K 0 = 1 := by
  unfold idealCount
  have : Unique {I : Ideal (NumberField.RingOfIntegers K) // Ideal.absNorm I = 0} :=
    { default := ⟨⊥, Ideal.absNorm_bot⟩
      uniq := fun ⟨I, hI⟩ => Subtype.ext (Ideal.absNorm_eq_zero_iff.mp hI) }
  exact Nat.card_unique

private lemma idealCount_one (K : Type*) [Field K] [NumberField K] :
    idealCount K 1 = 1 := by
  unfold idealCount
  have : Unique {I : Ideal (NumberField.RingOfIntegers K) // Ideal.absNorm I = 1} :=
    { default := ⟨⊤, Ideal.absNorm_top⟩
      uniq := fun ⟨I, hI⟩ => Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI) }
  exact Nat.card_unique

private lemma multiset_prod_coprime_left {s : Multiset ℕ} {n : ℕ}
    (h : ∀ x ∈ s, x.Coprime n) : s.prod.Coprime n := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self a s)).mul_left
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

private lemma idealCount_mul_of_coprime (K : Type*) [Field K] [NumberField K]
    {m n : ℕ} (hmn : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0) :
    idealCount K (m * n) = idealCount K m * idealCount K n := by
  classical
  let R := NumberField.RingOfIntegers K
  let Sm := {I : Ideal R // Ideal.absNorm I = m}
  let Sn := {I : Ideal R // Ideal.absNorm I = n}
  let Smn := {I : Ideal R // Ideal.absNorm I = m * n}
  have hprod_nf : ∀ (I : Ideal R), I ≠ 0 →
      (UniqueFactorizationMonoid.normalizedFactors I).prod = I := fun I hI =>
    Ideal.prod_normalizedFactors_eq_self hI
  have h_absNorm_prod : ∀ s : Multiset (Ideal R),
      Ideal.absNorm s.prod = (s.map Ideal.absNorm).prod := by
    intro s
    induction s using Multiset.induction with
    | empty => simp [Ideal.one_eq_top, Ideal.absNorm_top]
    | cons a s ih => simp [map_mul, ih]
  let toFun : Sm × Sn → Smn := fun ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩ =>
    ⟨I * J, by rw [map_mul, hI, hJ]⟩
  let invFun : Smn → Sm × Sn := fun ⟨I, hI⟩ =>
    let nf := UniqueFactorizationMonoid.normalizedFactors I
    let nf1 := nf.filter (fun P => Ideal.absNorm P ∣ m)
    let nf2 := nf.filter (fun P => ¬ Ideal.absNorm P ∣ m)
    have hI0 : I ≠ 0 := by
      intro h0; rw [h0, Ideal.zero_eq_bot, Ideal.absNorm_bot] at hI
      exact mul_ne_zero hm hn hI.symm
    have hmul : nf1.prod * nf2.prod = I := by
      rw [← Multiset.prod_add, Multiset.filter_add_not, hprod_nf I hI0]
    have hdvd_prime : ∀ P ∈ nf, Ideal.absNorm P ∣ m ∨ Ideal.absNorm P ∣ n := by
      intro P hP
      have hP_irred : Irreducible P :=
        UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
      have hP_prime : P.IsPrime := Ideal.isPrime_of_prime hP_irred.prime
      have hP_ne0 : P ≠ 0 := hP_irred.ne_zero
      have hP_max : P.IsMaximal := hP_prime.isMaximal hP_ne0
      have hcomap_prime : (P.comap (algebraMap ℤ R)).IsPrime := Ideal.IsPrime.comap _
      have hcomap_ne0 : P.comap (algebraMap ℤ R) ≠ ⊥ := by
        intro hbot
        have hmem : (Ideal.absNorm P : ℤ) ∈ P.comap (algebraMap ℤ R) := by
          rw [Ideal.mem_comap, map_natCast]
          exact Ideal.absNorm_mem P
        rw [hbot, Ideal.mem_bot] at hmem
        exact (Ideal.absNorm_eq_zero_iff.not.mpr hP_ne0) (Int.natCast_eq_zero.mp hmem)
      obtain ⟨q, hq_prime, hq_eq⟩ : ∃ q : ℕ, q.Prime ∧
          P.comap (algebraMap ℤ R) = Ideal.span {(q : ℤ)} := by
        have hprin := Submodule.IsPrincipal.generator_mem (P.comap (algebraMap ℤ R))
        let g := Submodule.IsPrincipal.generator (P.comap (algebraMap ℤ R))
        have hgen : P.comap (algebraMap ℤ R) = Ideal.span {g} :=
          (Submodule.IsPrincipal.span_singleton_generator _).symm
        have hg0 : g ≠ 0 := fun h0 => hcomap_ne0 (by rw [hgen, h0, Ideal.span_singleton_eq_bot])
        have hg_prime : Prime g := (Ideal.span_singleton_prime hg0).mp (hgen ▸ hcomap_prime)
        refine ⟨g.natAbs, Int.prime_iff_natAbs_prime.mp hg_prime, ?_⟩
        rw [hgen, Ideal.span_singleton_eq_span_singleton]
        exact Int.associated_natAbs g
      have : Fact q.Prime := ⟨hq_prime⟩
      have : (Ideal.span {(q : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime q
      have : P.LiesOver (Ideal.span {(q : ℤ)}) := ⟨hq_eq.symm⟩
      have hnormP : Ideal.absNorm P = q ^ Ideal.inertiaDeg P ℤ := by
        rw [Ideal.absNorm_eq_pow_inertiaDeg' P hq_prime, Ideal.inertiaDeg'_eq_inertiaDeg]
      have hPdvd : Ideal.absNorm P ∣ m * n := by
        have : P ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
        rcases this with ⟨Q, rfl⟩
        rw [map_mul] at hI
        exact ⟨Ideal.absNorm Q, hI.symm⟩
      have hqdvd : q ∣ m * n := by
        have hf_pos : 0 < Ideal.inertiaDeg P ℤ := by
          by_contra h0
          have hf0 : Ideal.inertiaDeg P ℤ = 0 := by omega
          rw [hf0, pow_zero] at hnormP
          exact hP_prime.ne_top (Ideal.absNorm_eq_one_iff.mp hnormP)
        exact (dvd_pow_self q hf_pos.ne').trans (hnormP ▸ hPdvd)
      rcases hq_prime.dvd_mul.mp hqdvd with hqm | hqn
      · left
        have hcop : (Ideal.absNorm P).Coprime n := by
          rw [hnormP]
          exact ((hq_prime.coprime_iff_not_dvd.mpr fun h =>
            hq_prime.not_dvd_one (hmn.gcd_eq_one ▸ Nat.dvd_gcd hqm h))).pow_left _
        exact hcop.dvd_of_dvd_mul_right hPdvd
      · right
        have hcop : (Ideal.absNorm P).Coprime m := by
          rw [hnormP]
          exact ((hq_prime.coprime_iff_not_dvd.mpr fun h =>
            hq_prime.not_dvd_one (hmn.gcd_eq_one ▸ Nat.dvd_gcd h hqn))).pow_left _
        exact hcop.dvd_of_dvd_mul_left hPdvd
    have hcop1 : (Ideal.absNorm nf1.prod).Coprime n := by
      rw [h_absNorm_prod]
      refine multiset_prod_coprime_left fun x hx => ?_
      rcases Multiset.mem_map.mp hx with ⟨P, hP, rfl⟩
      exact Nat.Coprime.coprime_dvd_left (Multiset.mem_filter.mp hP).2 hmn
    have hcop2 : (Ideal.absNorm nf2.prod).Coprime m := by
      rw [h_absNorm_prod]
      refine multiset_prod_coprime_left fun x hx => ?_
      rcases Multiset.mem_map.mp hx with ⟨P, hP, rfl⟩
      have hP' := Multiset.mem_filter.mp hP
      have hdvdn : Ideal.absNorm P ∣ n := (hdvd_prime P hP'.1).resolve_left hP'.2
      exact Nat.Coprime.coprime_dvd_left hdvdn hmn.symm
    have hprod_eq : Ideal.absNorm nf1.prod * Ideal.absNorm nf2.prod = m * n := by
      rw [← map_mul, hmul, hI]
    have h1 : Ideal.absNorm nf1.prod = m := by
      apply Nat.dvd_antisymm
      · exact hcop1.dvd_of_dvd_mul_right ⟨Ideal.absNorm nf2.prod, hprod_eq.symm⟩
      · exact hcop2.symm.dvd_of_dvd_mul_right ⟨n, hprod_eq⟩
    have h2 : Ideal.absNorm nf2.prod = n := by
      rw [h1] at hprod_eq
      exact mul_left_cancel₀ hm hprod_eq
    (⟨nf1.prod, h1⟩, ⟨nf2.prod, h2⟩)
  have hleft : Function.LeftInverse invFun toFun := by
    rintro ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩
    have hI0 : I ≠ 0 := fun h0 => hm (by rw [← hI, h0, Ideal.zero_eq_bot, Ideal.absNorm_bot])
    have hJ0 : J ≠ 0 := fun h0 => hn (by rw [← hJ, h0, Ideal.zero_eq_bot, Ideal.absNorm_bot])
    have hnf_mul := UniqueFactorizationMonoid.normalizedFactors_mul hI0 hJ0
    have hI_all : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, Ideal.absNorm P ∣ m := by
      intro P hP
      rcases UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP with ⟨Q, hQ⟩
      rw [hQ, map_mul] at hI
      exact ⟨Ideal.absNorm Q, hI.symm⟩
    have hJ_none : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors J, ¬ Ideal.absNorm P ∣ m := by
      intro P hP hPm
      have hPn : Ideal.absNorm P ∣ n := by
        rcases UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP with ⟨Q, hQ⟩
        rw [hQ, map_mul] at hJ
        exact ⟨Ideal.absNorm Q, hJ.symm⟩
      have hP1 : Ideal.absNorm P = 1 := Nat.dvd_one.mp (hmn.gcd_eq_one ▸ Nat.dvd_gcd hPm hPn)
      have hP_irred := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
      exact hP_irred.not_isUnit (by
        rw [Ideal.absNorm_eq_one_iff.mp hP1, ← Ideal.one_eq_top]
        exact isUnit_one)
    have hf1 : (UniqueFactorizationMonoid.normalizedFactors (I * J)).filter
        (fun P => Ideal.absNorm P ∣ m) = UniqueFactorizationMonoid.normalizedFactors I := by
      rw [hnf_mul, Multiset.filter_add, Multiset.filter_eq_self.mpr hI_all,
        Multiset.filter_eq_nil.mpr hJ_none, add_zero]
    have hf2 : (UniqueFactorizationMonoid.normalizedFactors (I * J)).filter
        (fun P => ¬ Ideal.absNorm P ∣ m) = UniqueFactorizationMonoid.normalizedFactors J := by
      rw [hnf_mul, Multiset.filter_add,
        Multiset.filter_eq_nil.mpr (fun P hP => not_not.mpr (hI_all P hP)),
        Multiset.filter_eq_self.mpr hJ_none, zero_add]
    exact Prod.ext (Subtype.ext (by dsimp only [invFun, toFun]; rw [hf1, hprod_nf I hI0]))
      (Subtype.ext (by dsimp only [invFun, toFun]; rw [hf2, hprod_nf J hJ0]))
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨I, hI⟩
    have hI0 : I ≠ 0 := fun h0 =>
      mul_ne_zero hm hn (by rw [← hI, h0, Ideal.zero_eq_bot, Ideal.absNorm_bot])
    apply Subtype.ext
    dsimp only [toFun, invFun]
    rw [← Multiset.prod_add, Multiset.filter_add_not, hprod_nf I hI0]
  unfold idealCount
  rw [← Nat.card_prod]
  exact Nat.card_congr ⟨invFun, toFun, hright, hleft⟩

private lemma multiset_prod_eq_finset_prod_count {α : Type*} [CommMonoid α] [DecidableEq α]
    (s : Multiset α) : s.prod = ∏ x ∈ s.toFinset, x ^ s.count x := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      rw [← Finset.mul_prod_erase s.toFinset _ ha, ← Finset.mul_prod_erase s.toFinset _ ha]
      rw [Multiset.count_cons_self, pow_succ', ← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
      rw [Multiset.count_cons_of_ne hxa]
    · rw [Finset.prod_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr (fun hm => ha (Multiset.mem_toFinset.mpr hm)), pow_one]
      congr 1
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxa : x ≠ a := fun h => ha (h ▸ hx)
      rw [Multiset.count_cons_of_ne hxa]

private lemma idealCount_prime_pow_eq (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (k : ℕ) :
    let f : ℕ := if q = p then 1 else orderOf (q : ZMod p)
    let g : ℕ := if q = p then 1 else (p - 1) / orderOf (q : ZMod p)
    idealCount (CyclotomicField p ℚ) (q ^ k) =
      Nat.card {e : Fin g → ℕ // ∑ i : Fin g, f * e i = k} := by
  classical
  intro f g
  let R := NumberField.RingOfIntegers (CyclotomicField p ℚ)
  let qI : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hqI_max : qI.IsMaximal := Int.ideal_span_isMaximal_of_prime q
  have hprimes_fin : (qI.primesOver R).Finite := by
    let qR : Ideal R := Ideal.span {(q : R)}
    have hqR_ne0 : qR ≠ 0 := by
      intro h0
      have hmem : (q : R) ∈ (⊥ : Ideal R) := by
        rw [← Ideal.zero_eq_bot, ← h0]; exact Ideal.subset_span rfl
      exact (Nat.cast_ne_zero.mpr hq.out.ne_zero) (Ideal.mem_bot.mp hmem)
    refine (UniqueFactorizationMonoid.normalizedFactors qR).toFinset.finite_toSet.subset ?_
    intro P hP
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    have hP_prime : P.IsPrime := hP.1
    have hP_over : qI = P.comap (algebraMap ℤ R) := hP.2.over
    have hq_mem : (q : R) ∈ P := by
      have : (q : ℤ) ∈ P.comap (algebraMap ℤ R) := by
        rw [← hP_over]; exact Ideal.subset_span rfl
      simpa [Ideal.mem_comap] using this
    have hle : qR ≤ P := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hq_mem
    have hdvd : P ∣ qR := Ideal.dvd_iff_le.mpr hle
    have hP_ne0 : P ≠ 0 := fun h0 => hqR_ne0 (le_antisymm (h0 ▸ hle) bot_le)
    have hP_irred : Irreducible P := (Ideal.prime_of_isPrime hP_ne0 hP_prime).irreducible
    obtain ⟨Q, hQ_mem, hQ_ass⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hqR_ne0 hP_irred hdvd
    rwa [← associated_iff_eq.mp hQ_ass] at hQ_mem
  have hcyc : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    @CyclotomicField.isCyclotomicExtension p ⟨hp.out.ne_zero⟩ ℚ _
      ⟨Nat.cast_ne_zero.mpr hp.out.ne_zero⟩
  have hcard_primes : (qI.primesOver R).ncard = g := by
    by_cases hqp : q = p
    · subst hqp
      simp only [g, ↓reduceIte]
      exact IsCyclotomicExtension.Rat.ncard_primesOver_of_prime q (CyclotomicField q ℚ)
    · simp only [g, hqp, ↓reduceIte]
      have hndvd : ¬ q ∣ p := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp h)
      have : IsGalois ℚ (CyclotomicField p ℚ) := IsCyclotomicExtension.isGalois {p} ℚ _
      have h_main := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn qI R
        Gal(CyclotomicField p ℚ/ℚ)
      rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd q (CyclotomicField p ℚ) hndvd,
        IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd q (CyclotomicField p ℚ) hndvd, one_mul,
        IsGaloisGroup.card_eq_finrank Gal(CyclotomicField p ℚ/ℚ) ℚ (CyclotomicField p ℚ),
        IsCyclotomicExtension.Rat.finrank p (CyclotomicField p ℚ),
        Nat.totient_prime hp.out] at h_main
      have hf_pos : 0 < orderOf (q : ZMod p) := by
        have hu : IsUnit (q : ZMod p) := (ZMod.isUnit_prime_iff_not_dvd hq.out).mpr hndvd
        have hord_eq : orderOf (q : ZMod p) = orderOf hu.unit := by
          simpa [hu.unit_spec] using
            (orderOf_injective (Units.coeHom (ZMod p)) Units.coeHom_injective hu.unit)
        rw [hord_eq]; exact orderOf_pos _
      exact Nat.eq_div_of_mul_eq_left hf_pos.ne' h_main
  have hnorm_of_mem : ∀ P ∈ qI.primesOver R, Ideal.absNorm P = q ^ f := by
    intro P hP
    have : P.IsPrime := hP.1
    have : P.LiesOver qI := hP.2
    have : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P qI
    rw [Ideal.absNorm_eq_pow_inertiaDeg' P hq.out, Ideal.inertiaDeg'_eq_inertiaDeg]
    congr 1
    by_cases hqp : q = p
    · subst hqp
      simp only [f, ↓reduceIte]
      exact IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime q (CyclotomicField q ℚ) P
    · simp only [f, hqp, ↓reduceIte]
      have hndvd : ¬ q ∣ p := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp h)
      exact IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd q (CyclotomicField p ℚ) P hndvd
  have hf_pos : 0 < f := by
    by_cases hqp : q = p
    · simp [f, hqp]
    · simp only [f, hqp, ↓reduceIte]
      have hndvd : ¬ q ∣ p := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp h)
      have hu : IsUnit (q : ZMod p) := (ZMod.isUnit_prime_iff_not_dvd hq.out).mpr hndvd
      have : orderOf (q : ZMod p) = orderOf hu.unit := by
        simpa [hu.unit_spec] using
          (orderOf_injective (Units.coeHom (ZMod p)) Units.coeHom_injective hu.unit)
      rw [this]; exact orderOf_pos _
  let Fset := hprimes_fin.toFinset
  have hFcard : Fset.card = g := by
    rw [← Set.ncard_eq_toFinset_card _ hprimes_fin]
    exact hcard_primes
  let eFin : Fin g ≃ Fset :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hFcard)).symm
  have hprod_nf : ∀ (I : Ideal R), I ≠ 0 →
      (UniqueFactorizationMonoid.normalizedFactors I).prod = I := fun I hI =>
    Ideal.prod_normalizedFactors_eq_self hI
  have hmem_Fset_of_factor : ∀ {I : Ideal R}, Ideal.absNorm I = q ^ k →
      ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, P ∈ Fset := by
    intro I hI P hP
    rw [Set.Finite.mem_toFinset]
    have hP_irred := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
    have hP_prime : P.IsPrime := Ideal.isPrime_of_prime hP_irred.prime
    have hP_ne0 : P ≠ 0 := hP_irred.ne_zero
    refine ⟨hP_prime, ⟨?_⟩⟩
    have hcomap_prime : (P.comap (algebraMap ℤ R)).IsPrime := Ideal.IsPrime.comap _
    have hcomap_ne0 : P.comap (algebraMap ℤ R) ≠ ⊥ := by
      intro hbot
      have hmem : (Ideal.absNorm P : ℤ) ∈ P.comap (algebraMap ℤ R) := by
        rw [Ideal.mem_comap, map_natCast]; exact Ideal.absNorm_mem P
      rw [hbot, Ideal.mem_bot] at hmem
      exact (Ideal.absNorm_eq_zero_iff.not.mpr hP_ne0) (Int.natCast_eq_zero.mp hmem)
    obtain ⟨r, hr_prime, hr_eq⟩ : ∃ r : ℕ, r.Prime ∧
        P.comap (algebraMap ℤ R) = Ideal.span {(r : ℤ)} := by
      let gen := Submodule.IsPrincipal.generator (P.comap (algebraMap ℤ R))
      have hgen : P.comap (algebraMap ℤ R) = Ideal.span {gen} :=
        (Submodule.IsPrincipal.span_singleton_generator _).symm
      have hg0 : gen ≠ 0 := fun h0 => hcomap_ne0 (by rw [hgen, h0, Ideal.span_singleton_eq_bot])
      have hg_prime : Prime gen := (Ideal.span_singleton_prime hg0).mp (hgen ▸ hcomap_prime)
      refine ⟨gen.natAbs, Int.prime_iff_natAbs_prime.mp hg_prime, ?_⟩
      rw [hgen, Ideal.span_singleton_eq_span_singleton]
      exact Int.associated_natAbs gen
    have : Fact r.Prime := ⟨hr_prime⟩
    have : (Ideal.span {(r : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime r
    have : P.LiesOver (Ideal.span {(r : ℤ)}) := ⟨hr_eq.symm⟩
    have : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P (Ideal.span {(r : ℤ)})
    have hnormP : Ideal.absNorm P = r ^ Ideal.inertiaDeg P ℤ := by
      rw [Ideal.absNorm_eq_pow_inertiaDeg' P hr_prime, Ideal.inertiaDeg'_eq_inertiaDeg]
    have hPdvd : Ideal.absNorm P ∣ q ^ k := by
      rcases UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP with ⟨Q, rfl⟩
      rw [map_mul] at hI
      exact ⟨Ideal.absNorm Q, hI.symm⟩
    have hdeg_pos : 0 < Ideal.inertiaDeg P ℤ := by
      by_contra h0
      have hf0 : Ideal.inertiaDeg P ℤ = 0 := by omega
      rw [hf0, pow_zero] at hnormP
      exact hP_prime.ne_top (Ideal.absNorm_eq_one_iff.mp hnormP)
    have hrdvd : r ∣ q ^ k := (dvd_pow_self r hdeg_pos.ne').trans (hnormP ▸ hPdvd)
    have hrq : r = q :=
      (Nat.prime_dvd_prime_iff_eq hr_prime hq.out).mp (hr_prime.dvd_of_dvd_pow hrdvd)
    exact (hr_eq.trans (by rw [hrq])).symm
  let toIdeal : {e : Fin g → ℕ // ∑ i : Fin g, f * e i = k} →
      {I : Ideal R // Ideal.absNorm I = q ^ k} := fun ⟨e, he⟩ =>
    ⟨∏ i : Fin g, (eFin i : Ideal R) ^ e i, by
      rw [map_prod]
      have hterm : ∀ i : Fin g, Ideal.absNorm ((eFin i : Ideal R) ^ e i) = q ^ (f * e i) := by
        intro i
        rw [map_pow, hnorm_of_mem (eFin i).1 (hprimes_fin.mem_toFinset.mp (eFin i).2), ← pow_mul]
      simp_rw [hterm, Finset.prod_pow_eq_pow_sum, he]⟩
  let toExp : {I : Ideal R // Ideal.absNorm I = q ^ k} →
      {e : Fin g → ℕ // ∑ i : Fin g, f * e i = k} := fun ⟨I, hI⟩ =>
    ⟨fun i => (UniqueFactorizationMonoid.normalizedFactors I).count (eFin i).1, by
      have hI0 : I ≠ 0 := fun h0 => by
        rw [h0, Ideal.zero_eq_bot, Ideal.absNorm_bot] at hI
        exact (pow_ne_zero k hq.out.ne_zero) hI.symm
      have hI_prod : I = ∏ i : Fin g, (eFin i : Ideal R) ^
          ((UniqueFactorizationMonoid.normalizedFactors I).count (eFin i).1) := by
        conv_lhs => rw [← hprod_nf I hI0]
        have hsub : (UniqueFactorizationMonoid.normalizedFactors I).toFinset ⊆ Fset := by
          intro P hP
          exact hmem_Fset_of_factor hI P (Multiset.mem_toFinset.mp hP)
        rw [multiset_prod_eq_finset_prod_count]
        rw [Finset.prod_subset hsub (fun P _ hPnot => by
          have : (UniqueFactorizationMonoid.normalizedFactors I).count P = 0 :=
            Multiset.count_eq_zero.mpr (fun hm => hPnot (Multiset.mem_toFinset.mpr hm))
          rw [this, pow_zero])]
        rw [← Finset.prod_coe_sort Fset (fun P : Ideal R =>
          P ^ (UniqueFactorizationMonoid.normalizedFactors I).count P)]
        exact (Equiv.prod_comp eFin (fun P : Fset =>
          (P : Ideal R) ^ (UniqueFactorizationMonoid.normalizedFactors I).count P.1)).symm
      have hnorm : Ideal.absNorm I = q ^ (∑ i : Fin g, f *
          (UniqueFactorizationMonoid.normalizedFactors I).count (eFin i).1) := by
        conv_lhs => rw [hI_prod]
        rw [map_prod]
        have hterm : ∀ i : Fin g, Ideal.absNorm ((eFin i : Ideal R) ^
            (UniqueFactorizationMonoid.normalizedFactors I).count (eFin i).1) =
            q ^ (f * (UniqueFactorizationMonoid.normalizedFactors I).count (eFin i).1) := by
          intro i
          rw [map_pow, hnorm_of_mem (eFin i).1 (hprimes_fin.mem_toFinset.mp (eFin i).2), ← pow_mul]
        simp_rw [hterm, Finset.prod_pow_eq_pow_sum]
      rw [hI] at hnorm
      exact (Nat.pow_right_injective hq.out.one_lt hnorm).symm⟩
  have hLR : Function.LeftInverse toExp toIdeal := by
    rintro ⟨e, he⟩
    apply Subtype.ext; funext j
    dsimp only [toExp, toIdeal]
    have hnf_prod : UniqueFactorizationMonoid.normalizedFactors
        (∏ i : Fin g, (eFin i : Ideal R) ^ e i) =
        ∑ i : Fin g, Multiset.replicate (e i) (eFin i).1 := by
      have hP_ne0 : ∀ i : Fin g, (eFin i : Ideal R) ≠ 0 := fun i => by
        have hmem := hprimes_fin.mem_toFinset.mp (eFin i).2
        have hnorm := hnorm_of_mem (eFin i).1 hmem
        intro h0; rw [h0, Ideal.zero_eq_bot, Ideal.absNorm_bot] at hnorm
        exact (pow_ne_zero f hq.out.ne_zero) hnorm.symm
      have hP_irred : ∀ i : Fin g, Irreducible (eFin i : Ideal R) := fun i => by
        have hmem := hprimes_fin.mem_toFinset.mp (eFin i).2
        exact (Ideal.prime_of_isPrime (hP_ne0 i) hmem.1).irreducible
      have hP_norm : ∀ i : Fin g, normalize (eFin i : Ideal R) = (eFin i).1 := fun i =>
        associated_iff_eq.mp (normalize_associated _)
      have hstep : ∀ s : Finset (Fin g),
          UniqueFactorizationMonoid.normalizedFactors (∏ i ∈ s, (eFin i : Ideal R) ^ e i) =
          ∑ i ∈ s, Multiset.replicate (e i) (eFin i).1 := by
        intro s
        induction s using Finset.induction with
        | empty =>
          rw [Finset.prod_empty, Finset.sum_empty, UniqueFactorizationMonoid.normalizedFactors_one]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha,
            UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ (hP_ne0 a))
              (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hP_ne0 i)),
            UniqueFactorizationMonoid.normalizedFactors_pow,
            UniqueFactorizationMonoid.normalizedFactors_irreducible (hP_irred a),
            hP_norm a, Multiset.nsmul_singleton, ih]
      exact hstep Finset.univ
    rw [hnf_prod, Multiset.count_sum']
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Multiset.count_replicate, if_neg (fun h => hij (eFin.injective (Subtype.ext h)))]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hRL : Function.RightInverse toExp toIdeal := by
    rintro ⟨I, hI⟩
    apply Subtype.ext
    dsimp only [toIdeal, toExp]
    have hI0 : I ≠ 0 := fun h0 => by
      rw [h0, Ideal.zero_eq_bot, Ideal.absNorm_bot] at hI
      exact (pow_ne_zero k hq.out.ne_zero) hI.symm
    have hsub : (UniqueFactorizationMonoid.normalizedFactors I).toFinset ⊆ Fset := fun P hP =>
      hmem_Fset_of_factor hI P (Multiset.mem_toFinset.mp hP)
    conv_rhs => rw [← hprod_nf I hI0, multiset_prod_eq_finset_prod_count]
    rw [Finset.prod_subset hsub (fun P _ hPnot => by
      have : (UniqueFactorizationMonoid.normalizedFactors I).count P = 0 :=
        Multiset.count_eq_zero.mpr (fun hm => hPnot (Multiset.mem_toFinset.mpr hm))
      rw [this, pow_zero])]
    rw [← Finset.prod_coe_sort Fset (fun P : Ideal R =>
      P ^ (UniqueFactorizationMonoid.normalizedFactors I).count P)]
    exact Equiv.prod_comp eFin (fun P : Fset =>
      (P : Ideal R) ^ (UniqueFactorizationMonoid.normalizedFactors I).count P.1)
  unfold idealCount
  exact Nat.card_congr ⟨toExp, toIdeal, hRL, hLR⟩

private lemma prod_one_sub_dirichletChar_eq {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hqp : q ≠ p) :
    let f : ℕ := orderOf (q : ZMod p)
    let g : ℕ := (p - 1) / f
    ∏ χ : DirichletCharacter ℂ p,
      ((1 : PowerSeries ℂ) - PowerSeries.C (χ q) * PowerSeries.X) =
      (1 - PowerSeries.X ^ f) ^ g := by
  classical
  intro f g
  have hndvd : ¬ q ∣ p := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp h)
  have hu : IsUnit (q : ZMod p) := (ZMod.isUnit_prime_iff_not_dvd hq.out).mpr hndvd
  let n : ℕ := p - 1
  have hn_pos : 0 < n := Nat.sub_pos_of_lt hp.out.one_lt
  have hcardU : Fintype.card (ZMod p)ˣ = n := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_α : orderOf α = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hα, Nat.card_eq_fintype_card, hcardU]
  let ζ₀ : ℂ := Complex.exp (2 * π * I / (n : ℂ))
  have hζ₀ : IsPrimitiveRoot ζ₀ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
  have hα_mem : hu.unit ∈ Subgroup.zpowers α := hα hu.unit
  obtain ⟨r0, hr0⟩ := Subgroup.mem_zpowers_iff.mp hα_mem
  let r : ℕ := (r0 % (n : ℤ)).toNat
  have hr_eq : α ^ r = hu.unit := by
    have h1 : (r : ℤ) = r0 % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg r0 (by exact_mod_cast hn_pos.ne'))
    rw [← zpow_natCast, h1, ← hord_α, zpow_mod_orderOf, hr0]
  have hf_eq : f = orderOf hu.unit := by
    simpa [f, hu.unit_spec] using
      (orderOf_injective (Units.coeHom (ZMod p)) Units.coeHom_injective hu.unit)
  have hf_ord : f = n / n.gcd r := by
    rw [hf_eq, ← hr_eq, orderOf_pow, hord_α]
  have hdvd_f : f ∣ n := by rw [hf_ord]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n r)
  have hfg : f * g = n := Nat.mul_div_cancel' hdvd_f
  have hg_eq : g = n.gcd r := by
    have hf_pos : 0 < f := by rw [hf_eq]; exact orderOf_pos _
    have h1 : f * n.gcd r = n := by rw [hf_ord]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left n r)
    exact mul_left_cancel₀ hf_pos.ne' (hfg.trans h1.symm)
  -- Bijection `Fin n ≃ DirichletCharacter ℂ p` via evaluation at `α`.
  let mkChar : Fin n → DirichletCharacter ℂ p := fun k =>
    MulChar.ofUnitHom
      { toFun := fun u =>
          let m := Classical.choose (Subgroup.mem_zpowers_iff.mp (hα u))
          Units.mk0 (ζ₀ ^ ((k.1 : ℤ) * m)) (zpow_ne_zero _ (hζ₀.ne_zero hn_pos.ne'))
        map_one' := by
          apply Units.ext; dsimp only [Units.val_mk0, Units.val_one]
          have hm := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hα 1))
          have hdvd : (n : ℤ) ∣ Classical.choose (Subgroup.mem_zpowers_iff.mp (hα 1)) := by
            rw [← hord_α]; exact orderOf_dvd_iff_zpow_eq_one.mpr hm
          rcases hdvd with ⟨t, ht⟩
          rw [ht, mul_left_comm, mul_comm (k.1 : ℤ), zpow_mul, zpow_natCast, hζ₀.pow_eq_one,
            one_zpow]
        map_mul' := fun u v => by
          apply Units.ext; dsimp only [Units.val_mk0, Units.val_mul]
          let mu := Classical.choose (Subgroup.mem_zpowers_iff.mp (hα u))
          let mv := Classical.choose (Subgroup.mem_zpowers_iff.mp (hα v))
          let muv := Classical.choose (Subgroup.mem_zpowers_iff.mp (hα (u * v)))
          have hmu : α ^ mu = u := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hα u))
          have hmv : α ^ mv = v := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hα v))
          have hmuv : α ^ muv = u * v :=
            Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hα (u * v)))
          have hdvd : (n : ℤ) ∣ muv - (mu + mv) := by
            rw [← hord_α, orderOf_dvd_iff_zpow_eq_one, zpow_sub, zpow_add, hmuv, hmu, hmv,
              mul_inv_cancel]
          rcases hdvd with ⟨t, ht⟩
          have heq : muv = mu + mv + n * t := by linarith
          change ζ₀ ^ ((k.1 : ℤ) * muv) = ζ₀ ^ ((k.1 : ℤ) * mu) * ζ₀ ^ ((k.1 : ℤ) * mv)
          have htail : ζ₀ ^ ((k.1 : ℤ) * ((n : ℤ) * t)) = 1 := by
            rw [show (k.1 : ℤ) * ((n : ℤ) * t) = (n : ℤ) * ((k.1 : ℤ) * t) by ring,
              zpow_mul, zpow_natCast, hζ₀.pow_eq_one, one_zpow]
          rw [heq, mul_add, mul_add, zpow_add₀ (hζ₀.ne_zero hn_pos.ne'),
            zpow_add₀ (hζ₀.ne_zero hn_pos.ne'), htail, mul_one] }
  have hmkChar_pow : ∀ (k : Fin n) (m : ℕ), mkChar k ((α ^ m : (ZMod p)ˣ) : ZMod p) =
      ζ₀ ^ (k.1 * m) := by
    intro k m
    simp only [mkChar, MulChar.ofUnitHom_coe, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
    let m' := Classical.choose (Subgroup.mem_zpowers_iff.mp (hα (α ^ m)))
    have hm' : α ^ m' = α ^ m :=
      Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hα (α ^ m)))
    have hdvd : (n : ℤ) ∣ m' - (m : ℤ) := by
      rw [← hord_α, orderOf_dvd_iff_zpow_eq_one, zpow_sub, hm', zpow_natCast, mul_inv_cancel]
    rcases hdvd with ⟨t, ht⟩
    have heq : m' = (m : ℤ) + n * t := by linarith
    change ζ₀ ^ ((k.1 : ℤ) * m') = ζ₀ ^ (k.1 * m)
    rw [heq, mul_add, zpow_add₀ (hζ₀.ne_zero hn_pos.ne')]
    have htail : ζ₀ ^ ((k.1 : ℤ) * ((n : ℤ) * t)) = 1 := by
      rw [show (k.1 : ℤ) * ((n : ℤ) * t) = (n : ℤ) * ((k.1 : ℤ) * t) by ring,
        zpow_mul, zpow_natCast, hζ₀.pow_eq_one, one_zpow]
    rw [htail, mul_one, ← Nat.cast_mul, zpow_natCast]
  have hmkChar_inj : Function.Injective mkChar := by
    intro k₁ k₂ h
    have h1 := congrArg (fun χ : DirichletCharacter ℂ p => χ (α : ZMod p)) h
    have h1' : ζ₀ ^ k₁.1 = ζ₀ ^ k₂.1 := by
      have ha1 := hmkChar_pow k₁ 1
      have ha2 := hmkChar_pow k₂ 1
      simp only [pow_one, mul_one] at ha1 ha2
      rwa [ha1, ha2] at h1
    exact Fin.ext (hζ₀.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr k₁.2))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr k₂.2)) h1')
  have hmkChar_surj : Function.Surjective mkChar := by
    intro χ
    have : NeZero n := ⟨hn_pos.ne'⟩
    have hroot : (χ (α : ZMod p)) ^ n = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hord_α, pow_orderOf_eq_one,
        Units.val_one, map_one]
    obtain ⟨k, hk_lt, hk_eq⟩ := hζ₀.eq_pow_of_pow_eq_one hroot
    refine ⟨⟨k, hk_lt⟩, ?_⟩
    ext x
    obtain ⟨m0, hm0⟩ := Subgroup.mem_zpowers_iff.mp (hα x)
    let m := (m0 % (n : ℤ)).toNat
    have hm_eq : α ^ m = x := by
      have h1 : (m : ℤ) = m0 % (n : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg m0 (by exact_mod_cast hn_pos.ne'))
      rw [← zpow_natCast, h1, ← hord_α, zpow_mod_orderOf, hm0]
    rw [← hm_eq, hmkChar_pow, Units.val_pow_eq_pow_val, map_pow, ← hk_eq, pow_mul]
  let eChar : Fin n ≃ DirichletCharacter ℂ p := Equiv.ofBijective mkChar ⟨hmkChar_inj, hmkChar_surj⟩
  rw [← Equiv.prod_comp eChar]
  have hval : ∀ k : Fin n, eChar k q = (ζ₀ ^ r) ^ k.1 := by
    intro k
    change mkChar k (q : ZMod p) = (ζ₀ ^ r) ^ k.1
    rw [← hu.unit_spec, ← hr_eq, hmkChar_pow, mul_comm, pow_mul]
  simp_rw [hval]
  let η : ℂ := ζ₀ ^ r
  have hη : IsPrimitiveRoot η f := by
    have hg_pos : 0 < g := by
      rw [hg_eq]; exact Nat.gcd_pos_of_pos_left r hn_pos
    have hζg : IsPrimitiveRoot (ζ₀ ^ g) f := hζ₀.pow hn_pos (by rw [mul_comm, hfg])
    have hr_div : g * (r / g) = r := by
      rw [hg_eq]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right n r)
    have hcop : Nat.Coprime (r / g) f := by
      have h1 := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left r hn_pos)
      have hnf : n / g = f := by rw [hg_eq, hf_ord]
      rw [← hg_eq, hnf] at h1
      exact h1.symm
    have hpow := hζg.pow_of_coprime (r / g) hcop
    rwa [← pow_mul, hr_div] at hpow
  let hfin_equiv : Fin g × Fin f ≃ Fin n :=
    (finProdFinEquiv).trans (finCongr (by rw [mul_comm, hfg]))
  rw [← Equiv.prod_comp hfin_equiv, Fintype.prod_prod_type]
  have hη_mod : ∀ (b : Fin g) (a : Fin f), η ^ (hfin_equiv (b, a)).1 = η ^ a.1 := by
    intro b a
    have hval_e : (hfin_equiv (b, a)).1 = b.1 * f + a.1 := by
      simp [hfin_equiv, finProdFinEquiv]; ring
    rw [hval_e, pow_add, mul_comm b.1 f, pow_mul, hη.pow_eq_one, one_pow, one_mul]
  have hprod_eq : ∏ b : Fin g, ∏ a : Fin f,
      ((1 : PowerSeries ℂ) - PowerSeries.C (η ^ (hfin_equiv (b, a)).1) * PowerSeries.X) =
      ∏ _b : Fin g, ∏ a : Fin f,
        ((1 : PowerSeries ℂ) - PowerSeries.C (η ^ a.1) * PowerSeries.X) :=
    Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun a _ => by rw [hη_mod b a]
  rw [hprod_eq]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  -- Prove `∏ a : Fin f, (1 - C (η ^ a.1) * X) = 1 - X ^ f` in `Polynomial ℂ`, then cast.
  have hf_pos : 0 < f := by rw [hf_eq]; exact orderOf_pos _
  have hpoly : ∏ a : Fin f, ((1 : Polynomial ℂ) - Polynomial.C (η ^ a.1) * Polynomial.X) =
      1 - Polynomial.X ^ f := by
    have hη_ne : η ≠ 0 := hη.ne_zero hf_pos.ne'
    have hXsub : ∏ a : Fin f, (Polynomial.X - Polynomial.C (η ^ a.1)) =
        Polynomial.X ^ f - 1 := by
      have hroot : ∀ a : Fin f,
          (Polynomial.X - Polynomial.C (η ^ a.1)) ∣ (Polynomial.X ^ f - 1) := by
        intro a
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm,
          pow_mul, hη.pow_eq_one, one_pow, sub_self]
      have hcop : Pairwise (fun a b : Fin f =>
          IsCoprime (Polynomial.X - Polynomial.C (η ^ a.1))
            (Polynomial.X - Polynomial.C (η ^ b.1))) := by
        intro a b hab
        have hne : η ^ a.1 ≠ η ^ b.1 := fun h =>
          hab (Fin.ext (hη.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.2))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr b.2)) h))
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr hne))
      have hdvd : (∏ a : Fin f, (Polynomial.X - Polynomial.C (η ^ a.1))) ∣
          (Polynomial.X ^ f - 1) :=
        Finset.prod_dvd_of_coprime (fun a _ b _ hab => hcop hab) (fun a _ => hroot a)
      have hmonic1 : (∏ a : Fin f, (Polynomial.X - Polynomial.C (η ^ a.1))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _
      have hmonic2 : (Polynomial.X ^ f - (1 : Polynomial ℂ)).Monic := by
        rw [← Polynomial.C_1]
        exact Polynomial.monic_X_pow_sub_C (1 : ℂ) hf_pos.ne'
      have hdeg1 : (∏ a : Fin f, (Polynomial.X - Polynomial.C (η ^ a.1))).natDegree = f := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C _)]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      have hdeg2 : (Polynomial.X ^ f - (1 : Polynomial ℂ)).natDegree = f := by
        rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
      rcases hdvd with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hq
        exact hmonic2.ne_zero hq
      have hq_deg : q.natDegree = 0 := by
        have h1 := congrArg Polynomial.natDegree hq
        rw [hdeg2, Polynomial.natDegree_mul hmonic1.ne_zero hq_ne, hdeg1] at h1
        omega
      have hq_lc : q.leadingCoeff = 1 := by
        have h1 := congrArg Polynomial.leadingCoeff hq
        rw [hmonic2.leadingCoeff, Polynomial.leadingCoeff_mul, hmonic1.leadingCoeff, one_mul] at h1
        exact h1.symm
      have hq_one : q = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
        simpa [Polynomial.leadingCoeff, hq_deg] using congrArg Polynomial.C hq_lc
      rw [hq, hq_one, mul_one]
    have hfactor : ∀ a : Fin f,
        (1 : Polynomial ℂ) - Polynomial.C (η ^ a.1) * Polynomial.X =
          Polynomial.C (-(η ^ a.1)) * (Polynomial.X - Polynomial.C ((η ^ a.1)⁻¹)) := by
      intro a
      have hne : η ^ a.1 ≠ 0 := pow_ne_zero _ hη_ne
      simp only [mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hne, map_neg, map_one]
      ring
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, ← map_prod]
    let eNeg : Fin f ≃ Fin f :=
      { toFun := fun a => ⟨(f - a.1) % f, Nat.mod_lt _ hf_pos⟩
        invFun := fun a => ⟨(f - a.1) % f, Nat.mod_lt _ hf_pos⟩
        left_inv := fun ⟨a, ha⟩ => by
          apply Fin.ext; dsimp only
          by_cases h0 : a = 0
          · subst h0; simp
          · have hlt : f - a < f := Nat.sub_lt hf_pos (Nat.pos_of_ne_zero h0)
            rw [Nat.mod_eq_of_lt hlt, Nat.sub_sub_self ha.le, Nat.mod_eq_of_lt ha]
        right_inv := fun ⟨a, ha⟩ => by
          apply Fin.ext; dsimp only
          by_cases h0 : a = 0
          · subst h0; simp
          · have hlt : f - a < f := Nat.sub_lt hf_pos (Nat.pos_of_ne_zero h0)
            rw [Nat.mod_eq_of_lt hlt, Nat.sub_sub_self ha.le, Nat.mod_eq_of_lt ha] }
    have hinv_eq : ∀ a : Fin f, (η ^ a.1)⁻¹ = η ^ (eNeg a).1 := by
      intro ⟨a, ha⟩
      apply inv_eq_of_mul_eq_one_right
      simp only [eNeg, Equiv.coe_fn_mk]
      by_cases h0 : a = 0
      · subst h0; simp
      · have hlt : f - a < f := Nat.sub_lt hf_pos (Nat.pos_of_ne_zero h0)
        rw [Nat.mod_eq_of_lt hlt, ← pow_add, Nat.add_sub_of_le ha.le, hη.pow_eq_one]
    simp_rw [hinv_eq]
    rw [Equiv.prod_comp eNeg (fun a : Fin f => Polynomial.X - Polynomial.C (η ^ a.1)), hXsub]
    have hconst : (∏ a : Fin f, -(η ^ a.1)) = -1 := by
      have heval := congrArg (Polynomial.eval 0)
        (show (∏ a : Fin f, ((1 : Polynomial ℂ) - Polynomial.C (η ^ a.1) * Polynomial.X)) =
            Polynomial.C (∏ a : Fin f, -(η ^ a.1)) * (Polynomial.X ^ f - 1) by
          simp_rw [hfactor]
          rw [Finset.prod_mul_distrib, ← map_prod]
          simp_rw [hinv_eq]
          rw [Equiv.prod_comp eNeg (fun a : Fin f => Polynomial.X - Polynomial.C (η ^ a.1)), hXsub])
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, sub_zero,
        Finset.prod_const_one, Polynomial.eval_pow, zero_pow hf_pos.ne', zero_sub,
        mul_neg_one] at heval
      linear_combination heval
    rw [hconst, map_neg, map_one, neg_one_mul, neg_sub]
  have hcast := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) hpoly
  simpa [map_prod, map_sub, map_one, map_mul, map_pow] using hcast

private lemma count_exp_eq_coeff_powerSeries (f g : ℕ) (hf : 0 < f) (k : ℕ) :
    ((Nat.card {e : Fin g → ℕ // ∑ i : Fin g, f * e i = k} : ℕ) : ℂ) =
      PowerSeries.coeff k ((PowerSeries.mk fun m =>
        if f ∣ m then (1 : ℂ) else 0) ^ g) := by
  classical
  let S : PowerSeries ℂ := PowerSeries.mk fun m => if f ∣ m then (1 : ℂ) else 0
  have hS_pow : ∀ (h : ℕ) (m : ℕ),
      PowerSeries.coeff m (S ^ h) =
        ((Nat.card {e : Fin h → ℕ // ∑ i : Fin h, f * e i = m} : ℕ) : ℂ) := by
    intro h
    induction h with
    | zero =>
      intro m
      rw [pow_zero, PowerSeries.coeff_one]
      by_cases hm : m = 0
      · subst hm
        have : Unique {e : Fin 0 → ℕ // ∑ i : Fin 0, f * e i = 0} :=
          { default := ⟨Fin.elim0, by simp⟩
            uniq := fun ⟨e, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i) }
        simp
      · simp only [hm, ↓reduceIte]
        have hempty : IsEmpty {e : Fin 0 → ℕ // ∑ i : Fin 0, f * e i = m} :=
          ⟨fun ⟨_, he⟩ => hm (by simpa using he.symm)⟩
        rw [Nat.card_eq_zero.mpr (Or.inl hempty), Nat.cast_zero]
    | succ h ih =>
      intro m
      rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a (S ^ h) * PowerSeries.coeff b S) m]
      have hterm_eq : ∀ a : ℕ, PowerSeries.coeff a (S ^ h) * PowerSeries.coeff (m - a) S =
          ((Nat.card {e : Fin h → ℕ // ∑ i : Fin h, f * e i = a} : ℕ) : ℂ) *
            (if f ∣ (m - a) then (1 : ℂ) else 0) := fun a => by
        rw [ih a, PowerSeries.coeff_mk]
      simp_rw [hterm_eq]
      have hcard_eq :
          Nat.card {e : Fin (h + 1) → ℕ // ∑ i : Fin (h + 1), f * e i = m} =
          ∑ a ∈ Finset.range (m + 1),
            if f ∣ (m - a) then
              Nat.card {e : Fin h → ℕ // ∑ i : Fin h, f * e i = a}
            else 0 := by
        let T := {e : Fin (h + 1) → ℕ // ∑ i : Fin (h + 1), f * e i = m}
        let U := Σ a : Finset.range (m + 1),
          {e : Fin h → ℕ // ∑ i : Fin h, f * e i = a.1 ∧ f ∣ (m - a.1)}
        let toU : T → U := fun ⟨e, he⟩ =>
          let a := ∑ i : Fin h, f * e (Fin.castSucc i)
          have ha_add : a + f * e (Fin.last h) = m := by
            simpa [a, Fin.sum_univ_castSucc] using he
          ⟨⟨a, Finset.mem_range.mpr (by omega)⟩,
            ⟨fun i => e (Fin.castSucc i), rfl, ⟨e (Fin.last h), by
              have : m - a = f * e (Fin.last h) := Nat.sub_eq_of_eq_add' ha_add.symm
              exact this⟩⟩⟩
        let toT : U → T := fun ⟨⟨a, ha⟩, ⟨e, he, hdvd⟩⟩ =>
          ⟨Fin.snoc (α := fun _ => ℕ) e ((m - a) / f), by
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last, he]
            have hmul : f * ((m - a) / f) = m - a := Nat.mul_div_cancel' hdvd
            have hale : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            omega⟩
        have hLR : Function.LeftInverse toT toU := by
          rintro ⟨e, he⟩
          apply Subtype.ext; funext i
          refine Fin.lastCases ?_ ?_ i
          · dsimp only [toT, toU]
            rw [Fin.snoc_last]
            have ha_add : (∑ j : Fin h, f * e (Fin.castSucc j)) + f * e (Fin.last h) = m := by
              simpa [Fin.sum_univ_castSucc] using he
            have hsub : m - ∑ j : Fin h, f * e (Fin.castSucc j) = f * e (Fin.last h) := by omega
            rw [hsub, Nat.mul_div_cancel_left _ hf]
          · intro j
            dsimp only [toT, toU]
            rw [Fin.snoc_castSucc]
        have hRL : Function.RightInverse toT toU := by
          rintro ⟨⟨a, ha⟩, ⟨e, he, hdvd⟩⟩
          dsimp only at he hdvd
          dsimp only [toT, toU]
          have hstep : ∀ (a' : ℕ) (ha' : a' ∈ Finset.range (m + 1)) (e' : Fin h → ℕ)
              (hprop' : ∑ i : Fin h, f * e' i = a' ∧ f ∣ m - a'),
              a' = a → e' = e →
              (⟨⟨a', ha'⟩, ⟨e', hprop'⟩⟩ : U) = ⟨⟨a, ha⟩, ⟨e, he, hdvd⟩⟩ := by
            rintro _ _ _ _ rfl rfl; rfl
          exact hstep _ _ _ _ (by simpa [Fin.snoc_castSucc] using he)
            (funext fun i => Fin.snoc_castSucc _ _ _)
        have hfin_fiber : ∀ a : Finset.range (m + 1),
            Finite {e : Fin h → ℕ // ∑ i : Fin h, f * e i = a.1} := fun ⟨a, _⟩ => by
          refine Finite.of_injective
            (fun x : {e : Fin h → ℕ // ∑ i : Fin h, f * e i = a} =>
              (fun i : Fin h => (⟨x.1 i, by
                have hle : f * x.1 i ≤ ∑ j : Fin h, f * x.1 j :=
                  Finset.single_le_sum (f := fun j => f * x.1 j)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                have h1 : x.1 i ≤ f * x.1 i := Nat.le_mul_of_pos_left _ hf
                have hsum : ∑ j : Fin h, f * x.1 j = a := x.2
                omega⟩ : Fin (a + 1))))
            (fun x y hxy => Subtype.ext (funext fun i => by
              simpa using congrArg (fun g => (g i).1) hxy))
        have hfin_fiber' : ∀ a : Finset.range (m + 1),
            Finite {e : Fin h → ℕ // ∑ i : Fin h, f * e i = a.1 ∧ f ∣ (m - a.1)} := fun a =>
          Finite.of_injective
            (fun x : {e : Fin h → ℕ // ∑ i : Fin h, f * e i = a.1 ∧ f ∣ (m - a.1)} =>
              (⟨x.1, x.2.1⟩ : {e : Fin h → ℕ // ∑ i : Fin h, f * e i = a.1}))
            (fun x y hxy => Subtype.ext
              (congrArg (fun z : {e : Fin h → ℕ // ∑ i : Fin h, f * e i = a.1} => z.1) hxy))
        rw [Nat.card_congr ⟨toU, toT, hLR, hRL⟩, Nat.card_sigma,
          ← Finset.sum_coe_sort (Finset.range (m + 1))]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hdvd : f ∣ (m - a.1)
        · rw [if_pos hdvd]
          exact Nat.card_congr
            { toFun := fun x => ⟨x.1, x.2.1⟩
              invFun := fun x => ⟨x.1, x.2, hdvd⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        · rw [if_neg hdvd]
          have hempty : IsEmpty {e : Fin h → ℕ // ∑ i : Fin h, f * e i = a.1 ∧ f ∣ (m - a.1)} :=
            ⟨fun x => hdvd x.2.2⟩
          exact Nat.card_eq_zero.mpr (Or.inl hempty)
      rw [hcard_eq, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
  exact (hS_pow g k).symm

private lemma one_sub_X_pow_mul_div_series (f : ℕ) (hf : 0 < f) :
    ((1 : PowerSeries ℂ) - PowerSeries.X ^ f) *
      (PowerSeries.mk fun m => if f ∣ m then (1 : ℂ) else 0) = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hm : m < f
  · rw [PowerSeries.coeff_X_pow_mul', if_neg (not_le.mpr hm), sub_zero]
    by_cases h0 : m = 0
    · subst h0; simp
    · have hnd : ¬ f ∣ m := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) hm
      simp [h0, hnd]
  · push Not at hm
    rw [PowerSeries.coeff_X_pow_mul', if_pos hm, PowerSeries.coeff_mk]
    have h0 : m ≠ 0 := by omega
    rw [if_neg h0]
    have hiff : f ∣ m ↔ f ∣ (m - f) := by
      constructor
      · intro h; exact (Nat.dvd_sub_iff_left hm dvd_rfl).mpr h
      · intro h; have := dvd_add h dvd_rfl; rwa [Nat.sub_add_cancel hm] at this
    by_cases hd : f ∣ m
    · rw [if_pos hd, if_pos (hiff.mp hd), sub_self]
    · rw [if_neg hd, if_neg (mt hiff.mpr hd), sub_self]

private def charArith {N : ℕ} (χ : DirichletCharacter ℂ N) : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun n => χ n)

private lemma isMultiplicative_charArith {N : ℕ} (χ : DirichletCharacter ℂ N) :
    (charArith χ).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [charArith, toArithmeticFunction]
  · intro m n _
    by_cases hm : m = 0
    · simp [charArith, toArithmeticFunction, hm]
    · by_cases hn : n = 0
      · simp [charArith, toArithmeticFunction, hn]
      · simp [charArith, toArithmeticFunction, hm, hn, mul_ne_zero hm hn]

private lemma isMultiplicative_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ArithmeticFunction ℂ) (hf : ∀ i ∈ s, (f i).IsMultiplicative) :
    (∏ i ∈ s, f i).IsMultiplicative := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    exact ArithmeticFunction.isMultiplicative_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma prime_pow_series_mul {f g : ArithmeticFunction ℂ} {q : ℕ} (hq : q.Prime) :
    PowerSeries.mk (fun k => (f * g) (q ^ k)) =
      PowerSeries.mk (fun k => f (q ^ k)) * PowerSeries.mk (fun k => g (q ^ k)) := by
  ext k
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, ArithmeticFunction.mul_apply]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a (PowerSeries.mk fun m => f (q ^ m)) *
      PowerSeries.coeff b (PowerSeries.mk fun m => g (q ^ m))) k]
  symm
  refine Finset.sum_nbij (fun i => (q ^ i, q ^ (k - i))) ?_ ?_ ?_ ?_
  · intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨by rw [← pow_add, Nat.add_sub_cancel' hik], pow_ne_zero k hq.ne_zero⟩
  · intro i _ j _ hij
    exact Nat.pow_right_injective hq.one_lt (congrArg Prod.fst hij)
  · rintro ⟨x1, x2⟩ hx
    rw [Finset.mem_coe, Nat.mem_divisorsAntidiagonal] at hx
    have hdvd1 : x1 ∣ q ^ k := ⟨x2, hx.1.symm⟩
    obtain ⟨i, hik, rfl⟩ := (Nat.dvd_prime_pow hq).mp hdvd1
    have hx2 : x2 = q ^ (k - i) := by
      apply mul_left_cancel₀ (pow_ne_zero i hq.ne_zero)
      rw [hx.1, ← pow_add, Nat.add_sub_cancel' hik]
    exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hik), Prod.ext rfl hx2.symm⟩
  · intro i _
    simp [PowerSeries.coeff_mk]

private lemma prime_pow_series_finset_prod {ι : Type*} (s : Finset ι)
    (F : ι → ArithmeticFunction ℂ) {q : ℕ} (hq : q.Prime) :
    PowerSeries.mk (fun k => (∏ i ∈ s, F i) (q ^ k)) =
      ∏ i ∈ s, PowerSeries.mk (fun k => F i (q ^ k)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext k
    rw [Finset.prod_empty, Finset.prod_empty, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hk : k = 0
    · subst hk; simp
    · have hne1 : q ^ k ≠ 1 := by
        intro h
        have := Nat.eq_one_of_dvd_one (h ▸ dvd_pow_self q hk)
        exact hq.ne_one this
      rw [ArithmeticFunction.one_apply, if_neg hne1, if_neg hk]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, prime_pow_series_mul hq, ih]

private lemma geom_powerSeries_mul (c : ℂ) :
    ((1 : PowerSeries ℂ) - PowerSeries.C c * PowerSeries.X) *
      PowerSeries.mk (fun k => c ^ k) = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one,
    mul_assoc, PowerSeries.coeff_C_mul]
  cases k with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, pow_succ', sub_self]
    simp

private noncomputable def zetaCyclotomicPrime (p : ℕ) [NeZero p] (s : ℂ) : ℂ :=
  riemannZeta s *
    ∏ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ ≠ 1),
      DirichletCharacter.LFunction χ s

private lemma isDedekindZetaContinuation_prime (p : ℕ) [hp : Fact p.Prime] :
    OMA.S_mo_135350.IsDedekindZetaContinuation p (zetaCyclotomicPrime p) := by
  classical
  refine ⟨?_, ?_⟩
  · intro s hs
    have h1 : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs
    have h2 : DifferentiableAt ℂ (fun z =>
        ∏ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ ≠ 1),
          DirichletCharacter.LFunction χ z) s :=
      DifferentiableAt.fun_finsetProd fun χ hχ =>
        DirichletCharacter.differentiable_LFunction (Finset.mem_filter.mp hχ).2 s
    exact (h1.mul h2).differentiableWithinAt
  · intro s hs
    let K := CyclotomicField p ℚ
    let nontrivialChars : Finset (DirichletCharacter ℂ p) :=
      Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ ≠ 1)
    let aArith : ArithmeticFunction ℂ :=
      toArithmeticFunction (fun n => ((idealCount K n : ℕ) : ℂ))
    let bArith : ArithmeticFunction ℂ :=
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
        ∏ χ ∈ nontrivialChars, charArith χ
    have ha_mult : aArith.IsMultiplicative := by
      refine ⟨?_, ?_⟩
      · simp [aArith, toArithmeticFunction, idealCount_one]
      · intro m n hmn
        by_cases hm : m = 0
        · simp [aArith, toArithmeticFunction, hm]
        · by_cases hn : n = 0
          · simp [aArith, toArithmeticFunction, hn]
          · change (if m * n = 0 then (0 : ℂ) else ((idealCount K (m * n) : ℕ) : ℂ)) =
              (if m = 0 then (0 : ℂ) else ((idealCount K m : ℕ) : ℂ)) *
                (if n = 0 then (0 : ℂ) else ((idealCount K n : ℕ) : ℂ))
            rw [if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn]
            exact_mod_cast idealCount_mul_of_coprime K hmn hm hn
    have hb_mult : bArith.IsMultiplicative := by
      have hz_mult : (ArithmeticFunction.zeta : ArithmeticFunction ℂ).IsMultiplicative :=
        ArithmeticFunction.isMultiplicative_zeta.natCast
      exact hz_mult.mul
        (isMultiplicative_finset_prod nontrivialChars charArith fun χ _ =>
          isMultiplicative_charArith χ)
    have hab : aArith = bArith := by
      rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
        aArith ha_mult bArith hb_mult]
      intro q k hq
      have : Fact q.Prime := ⟨hq⟩
      have hseries_eq : PowerSeries.mk (fun m => aArith (q ^ m)) =
          PowerSeries.mk (fun m => bArith (q ^ m)) := by
        let f : ℕ := if q = p then 1 else orderOf (q : ZMod p)
        let g : ℕ := if q = p then 1 else (p - 1) / orderOf (q : ZMod p)
        have hf_pos : 0 < f := by
          by_cases hqp : q = p
          · simp [f, hqp]
          · simp only [f, hqp, ↓reduceIte]
            have hndvd : ¬ q ∣ p := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp h)
            have hu : IsUnit (q : ZMod p) := (ZMod.isUnit_prime_iff_not_dvd hq).mpr hndvd
            have : orderOf (q : ZMod p) = orderOf hu.unit := by
              simpa [hu.unit_spec] using
                (orderOf_injective (Units.coeHom (ZMod p)) Units.coeHom_injective hu.unit)
            rw [this]; exact orderOf_pos _
        have ha_inv : ((1 : PowerSeries ℂ) - PowerSeries.X ^ f) ^ g *
            PowerSeries.mk (fun m => aArith (q ^ m)) = 1 := by
          have ha_eq : PowerSeries.mk (fun m => aArith (q ^ m)) =
              (PowerSeries.mk fun m => if f ∣ m then (1 : ℂ) else 0) ^ g := by
            ext m
            rw [PowerSeries.coeff_mk, ← count_exp_eq_coeff_powerSeries f g hf_pos m]
            have hne0 : q ^ m ≠ 0 := pow_ne_zero m hq.ne_zero
            change (if q ^ m = 0 then (0 : ℂ) else ((idealCount K (q ^ m) : ℕ) : ℂ)) = _
            rw [if_neg hne0]
            exact_mod_cast idealCount_prime_pow_eq p q m
          rw [ha_eq, ← mul_pow, one_sub_X_pow_mul_div_series f hf_pos, one_pow]
        have hb_inv : ((1 : PowerSeries ℂ) - PowerSeries.X ^ f) ^ g *
            PowerSeries.mk (fun m => bArith (q ^ m)) = 1 := by
          have hb_ser : PowerSeries.mk (fun m => bArith (q ^ m)) =
              PowerSeries.mk (fun m => (1 : ℂ) ^ m) *
                ∏ χ ∈ nontrivialChars, PowerSeries.mk (fun m => (χ q) ^ m) := by
            dsimp only [bArith]
            rw [prime_pow_series_mul hq, prime_pow_series_finset_prod nontrivialChars _ hq]
            congr 1
            · ext m
              simp [PowerSeries.coeff_mk, hq.ne_zero]
            · refine Finset.prod_congr rfl fun χ _ => ?_
              ext m
              simp [PowerSeries.coeff_mk, charArith, toArithmeticFunction, hq.ne_zero]
          rw [hb_ser]
          by_cases hqp : q = p
          · subst hqp
            simp only [f, g, ↓reduceIte, pow_one]
            have hchars_one : ∏ χ ∈ nontrivialChars, PowerSeries.mk (fun m => (χ q) ^ m) = 1 := by
              refine Finset.prod_eq_one fun χ _ => ?_
              have h0 : χ q = 0 := by
                have hnu : ¬ IsUnit (q : ZMod q) := by simp
                exact MulChar.map_nonunit χ hnu
              ext m
              cases m with
              | zero => simp [PowerSeries.coeff_mk, PowerSeries.coeff_one]
              | succ m =>
                rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, h0, zero_pow (Nat.succ_ne_zero m),
                  if_neg (Nat.succ_ne_zero m)]
            rw [hchars_one, mul_one]
            simpa using geom_powerSeries_mul (1 : ℂ)
          · simp only [f, g, hqp, ↓reduceIte]
            have hndvd : ¬ q ∣ p := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp h)
            have hu : IsUnit (q : ZMod p) := (ZMod.isUnit_prime_iff_not_dvd hq).mpr hndvd
            rw [← prod_one_sub_dirichletChar_eq hqp]
            have huniv : (Finset.univ : Finset (DirichletCharacter ℂ p)) =
                insert 1 nontrivialChars := by
              ext χ
              simp only [Finset.mem_univ, Finset.mem_insert, nontrivialChars, Finset.mem_filter,
                true_and, true_iff]
              exact eq_or_ne χ 1
            have hnotmem : (1 : DirichletCharacter ℂ p) ∉ nontrivialChars := by
              simp [nontrivialChars]
            rw [huniv, Finset.prod_insert hnotmem, MulChar.one_apply hu]
            calc (((1 : PowerSeries ℂ) - PowerSeries.C 1 * PowerSeries.X) *
                    ∏ χ ∈ nontrivialChars, (1 - PowerSeries.C (χ q) * PowerSeries.X)) *
                  (PowerSeries.mk (fun m => (1 : ℂ) ^ m) *
                    ∏ χ ∈ nontrivialChars, PowerSeries.mk (fun m => (χ q) ^ m))
                = (((1 : PowerSeries ℂ) - PowerSeries.C 1 * PowerSeries.X) *
                    PowerSeries.mk (fun m => (1 : ℂ) ^ m)) *
                  ((∏ χ ∈ nontrivialChars, (1 - PowerSeries.C (χ q) * PowerSeries.X)) *
                    ∏ χ ∈ nontrivialChars, PowerSeries.mk (fun m => (χ q) ^ m)) := by ring
              _ = 1 * ∏ χ ∈ nontrivialChars,
                    (((1 : PowerSeries ℂ) - PowerSeries.C (χ q) * PowerSeries.X) *
                      PowerSeries.mk (fun m => (χ q) ^ m)) := by
                  rw [geom_powerSeries_mul 1, ← Finset.prod_mul_distrib]
              _ = 1 := by
                  rw [one_mul]
                  exact Finset.prod_eq_one fun χ _ => geom_powerSeries_mul (χ q)
        calc PowerSeries.mk (fun m => aArith (q ^ m))
            = 1 * PowerSeries.mk (fun m => aArith (q ^ m)) := (one_mul _).symm
          _ = (((1 : PowerSeries ℂ) - PowerSeries.X ^ f) ^ g *
                PowerSeries.mk (fun m => bArith (q ^ m))) *
              PowerSeries.mk (fun m => aArith (q ^ m)) := by rw [hb_inv]
          _ = PowerSeries.mk (fun m => bArith (q ^ m)) *
              (((1 : PowerSeries ℂ) - PowerSeries.X ^ f) ^ g *
                PowerSeries.mk (fun m => aArith (q ^ m))) := by ring
          _ = PowerSeries.mk (fun m => bArith (q ^ m)) * 1 := by rw [ha_inv]
          _ = PowerSeries.mk (fun m => bArith (q ^ m)) := mul_one _
      have := congrArg (PowerSeries.coeff k) hseries_eq
      simpa [PowerSeries.coeff_mk] using this
    -- Now equate the L-series via `LSeries_convolution'` on `1 < s.re`.
    have hL_prod : ∀ t : Finset (DirichletCharacter ℂ p),
        LSeriesSummable (fun n => (∏ χ ∈ t, charArith χ) n) s ∧
          LSeries (fun n => (∏ χ ∈ t, charArith χ) n) s =
            ∏ χ ∈ t, DirichletCharacter.LFunction χ s := by
      intro t
      induction t using Finset.induction with
      | empty =>
        rw [Finset.prod_empty, Finset.prod_empty]
        refine ⟨?_, ?_⟩
        · refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
          have hn1 : n ≠ 1 := by simpa using hn
          by_cases h0 : n = 0
          · simp [h0]
          · simp [LSeries.term_of_ne_zero h0, ArithmeticFunction.one_apply, hn1]
        · rw [LSeries, tsum_eq_single 1]
          · simp
          · intro n hn
            by_cases h0 : n = 0
            · simp [h0]
            · simp [LSeries.term_of_ne_zero h0, ArithmeticFunction.one_apply, hn]
      | insert χ t hχt ih =>
        rw [Finset.prod_insert hχt, Finset.prod_insert hχt]
        have hχ_summ : LSeriesSummable (fun n => (charArith χ) n) s := by
          refine (ZMod.LSeriesSummable_of_one_lt_re χ hs).congr fun n => ?_
          by_cases h0 : n = 0
          · simp [h0]
          · simp [charArith, toArithmeticFunction, h0]
        have hconv := LSeriesHasSum.convolution hχ_summ.LSeriesHasSum ih.1.LSeriesHasSum
        have hconv_eq :
            LSeries.convolution (fun n => (charArith χ) n)
              (fun n => (∏ ψ ∈ t, charArith ψ) n) =
            fun n => (charArith χ * ∏ ψ ∈ t, charArith ψ) n :=
          ArithmeticFunction.coe_mul (charArith χ) (∏ ψ ∈ t, charArith ψ)
        rw [hconv_eq] at hconv
        refine ⟨hconv.summable, ?_⟩
        rw [hconv.LSeries_eq, ih.2]
        congr 1
        rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
        exact LSeries_congr (fun {_} hn => by simp [charArith, toArithmeticFunction, hn]) s
    have hzeta_summ :
        LSeriesSummable (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s := by
      refine (LSeriesSummable_one_iff.mpr hs).congr fun n => ?_
      by_cases h0 : n = 0
      · simp [h0]
      · simp [ArithmeticFunction.zeta_apply, h0]
    have hzeta_eq : LSeries (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s =
        riemannZeta s := by
      rw [← LSeries_one_eq_riemannZeta hs]
      exact LSeries_congr (fun {_} hn => by simp [ArithmeticFunction.zeta_apply, hn]) s
    have hfull := LSeriesHasSum.convolution hzeta_summ.LSeriesHasSum
      (hL_prod nontrivialChars).1.LSeriesHasSum
    have hfull_eq :
        LSeries.convolution (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n)
          (fun n => (∏ χ ∈ nontrivialChars, charArith χ) n) = fun n => bArith n :=
      ArithmeticFunction.coe_mul _ _
    rw [hfull_eq] at hfull
    rw [zetaCyclotomicPrime, ← hzeta_eq, ← (hL_prod nontrivialChars).2, ← hfull.LSeries_eq, ← hab]
    unfold NumberField.dedekindZeta
    exact LSeries_congr (fun {m} hm => by
      have h1 : aArith m = ((idealCount (CyclotomicField p ℚ) m : ℕ) : ℂ) := by
        simp [aArith, toArithmeticFunction, hm, K]
      rw [h1]
      unfold idealCount
      congr 1) s

private lemma zero_mem_cyclotomicAllZeros_of_quadChar {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hzero : DirichletCharacter.LFunction (quadChar p) s = 0) :
    s ∈ OMA.S_mo_135350.cyclotomicAllZeros := by
  let pPos : ℕ+ := ⟨p, hp.out.pos⟩
  refine Set.mem_iUnion.mpr ⟨pPos, hs0, hs1, zetaCyclotomicPrime p,
    isDedekindZetaContinuation_prime p, ?_⟩
  unfold zetaCyclotomicPrime
  have hmem : quadChar p ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ ≠ 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, quadChar_ne_one hp2⟩
  rw [Finset.prod_eq_zero hmem hzero, mul_zero]

/-! ### Section 4: Final disproof of MO 135350 -/

lemma disproof_aux : ¬ (type_of% @OMA.S_mo_135350.main) := by
  intro hmain
  rcases hmain with ⟨hZ_closed, hZ_disc⟩
  let Z := OMA.S_mo_135350.cyclotomicAllZeros
  let Kbox : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ (1 / 4 : ℝ) ≤ z.im ∧ z.im ≤ 3 / 4}
  have hKbox_compact : IsCompact Kbox := by
    have heq : Kbox = Complex.equivRealProdCLM.symm ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
      ext z
      simp only [Kbox, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc]
      constructor
      · intro h
        exact ⟨(z.re, z.im), ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩, by
          apply Complex.ext <;> simp⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, rfl⟩
        exact ⟨by simpa using hx0, by simpa using hx1, by simpa using hy0, by simpa using hy1⟩
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hZK_finite : (Z ∩ Kbox).Finite := by
    have hcomp : IsCompact (Z ∩ Kbox) := hKbox_compact.inter_left hZ_closed
    have hsub_disc : DiscreteTopology (Z ∩ Kbox : Set ℂ) := by
      let emb : (Z ∩ Kbox : Set ℂ) → Z := fun x => ⟨x.1, x.2.1⟩
      have hcont_emb : Continuous emb := continuous_subtype_val.subtype_mk _
      have hinj : Function.Injective emb := fun x y h =>
        Subtype.ext (congrArg (fun u : Z => u.1) h)
      exact discreteTopology_iff_isOpen_singleton.mpr fun x => by
        have hopen : IsOpen ({emb x} : Set Z) := isOpen_discrete _
        have hpre : emb ⁻¹' {emb x} = {x} := by
          ext y; simp [hinj.eq_iff]
        rw [← hpre]
        exact hopen.preimage hcont_emb
    have : CompactSpace (Z ∩ Kbox : Set ℂ) := isCompact_iff_compactSpace.mp hcomp
    have : Finite (Z ∩ Kbox : Set ℂ) := finite_of_compact_of_discrete
    exact Set.toFinite (Z ∩ Kbox)
  let Ims : Set ℝ := Complex.im '' (Z ∩ Kbox)
  have hIms_fin : Ims.Finite := hZK_finite.image Complex.im
  have hIoo_inf : (Set.Ioo (1 / 4 : ℝ) (3 / 4)).Infinite := Set.Ioo_infinite (by norm_num)
  obtain ⟨t₀, ht₀_mem, ht₀_not⟩ := (hIoo_inf.sdiff hIms_fin).nonempty
  have ht₀_open : IsOpen (Set.Ioo (1 / 4 : ℝ) (3 / 4) \ Ims) :=
    isOpen_Ioo.sdiff hIms_fin.isClosed
  obtain ⟨η₀, hη₀_pos, hη₀_sub⟩ := Metric.isOpen_iff.mp ht₀_open t₀ ⟨ht₀_mem, ht₀_not⟩
  let η : ℝ := min η₀ (1 / 8)
  have hη_pos : 0 < η := lt_min hη₀_pos (by norm_num)
  have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hno_zero : ∀ z ∈ Z, ¬ (t₀ - η < z.im ∧ z.im < t₀ + η) := by
    intro z hz hzim
    have hz_ball : z.im ∈ Metric.ball t₀ η₀ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hle : η ≤ η₀ := min_le_left _ _
      exact ⟨by linarith, by linarith⟩
    have hz_im_mem := hη₀_sub hz_ball
    have hz_re : 0 < z.re ∧ z.re < 1 := by
      rcases Set.mem_iUnion.mp hz with ⟨N, hN⟩
      exact ⟨hN.1, hN.2.1⟩
    have hz_K : z ∈ Kbox := ⟨hz_re.1.le, hz_re.2.le, hz_im_mem.1.1.le, hz_im_mem.1.2.le⟩
    exact hz_im_mem.2 ⟨z, ⟨hz, hz_K⟩, rfl⟩
  -- Compact bounds on `‖Gammaℝ s‖` over `[2, 3] × [t₀ - η, t₀ + η]`.
  let Rbox : Set ℂ := {z : ℂ | 2 ≤ z.re ∧ z.re ≤ 3 ∧ t₀ - η ≤ z.im ∧ z.im ≤ t₀ + η}
  have hRbox_comp : IsCompact Rbox := by
    have heq : Rbox = Complex.equivRealProdCLM.symm ''
        (Set.Icc (2 : ℝ) 3 ×ˢ Set.Icc (t₀ - η) (t₀ + η)) := by
      ext z
      simp only [Rbox, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc]
      constructor
      · intro h
        exact ⟨(z.re, z.im), ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩, by
          apply Complex.ext <;> simp⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, rfl⟩
        exact ⟨by simpa using hx0, by simpa using hx1, by simpa using hy0, by simpa using hy1⟩
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hRbox_ne : Rbox.Nonempty := ⟨(5 / 2 : ℝ) + t₀ * I, by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith⟩
  have hGamma_cont : ContinuousOn (fun s : ℂ => ‖Complex.Gammaℝ s‖) Rbox := by
    refine ContinuousOn.norm (continuousOn_of_forall_continuousAt fun s hs => ?_)
    have hre : 0 < s.re := by linarith [hs.1]
    have h1 : ContinuousAt (fun z : ℂ => ((π : ℂ) ^ (-z / 2))) s :=
      (continuousAt_id.neg.div_const 2).const_cpow (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
    have h2 : ContinuousAt (fun z : ℂ => Complex.Gamma (z / 2)) s := by
      have hd : DifferentiableAt ℂ Complex.Gamma (s / 2) :=
        Complex.differentiableAt_Gamma (s / 2) fun m => by
          intro h0
          have := congrArg Complex.re h0
          simp at this
          linarith
      have hdiv : ContinuousAt (fun z : ℂ => z / 2) s :=
        continuousAt_id.div_const (2 : ℂ)
      exact ContinuousAt.comp (f := fun z : ℂ => z / 2) (g := Complex.Gamma) hd.continuousAt hdiv
    have hmul : ContinuousAt (fun z : ℂ => ((π : ℂ) ^ (-z / 2)) * Complex.Gamma (z / 2)) s :=
      h1.mul h2
    exact hmul.congr (Eventually.of_forall fun z => (Complex.Gammaℝ_def z).symm)
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := hRbox_comp.exists_isMinOn hRbox_ne hGamma_cont
  obtain ⟨s_max, hs_max_mem, hs_max⟩ := hRbox_comp.exists_isMaxOn hRbox_ne hGamma_cont
  let mΓ : ℝ := ‖Complex.Gammaℝ s_min‖
  let MΓ : ℝ := ‖Complex.Gammaℝ s_max‖
  have hmΓ_pos : 0 < mΓ :=
    norm_pos_iff.mpr (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith [hs_min_mem.1]))
  have hMΓ_pos : 0 < MΓ :=
    norm_pos_iff.mpr (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith [hs_max_mem.1]))
  obtain ⟨ε₀, hε₀_pos, hprop⟩ := exists_strip_contradiction_eps hη_pos hη_lt1
  let C₀ : ℝ := max (|Real.log (mΓ / 4)|) (|Real.log (7 / 4 * MΓ)|) + 1
  have hC₀_pos : 0 < C₀ := by positivity
  let B_p : ℕ := Nat.ceil (Real.exp (max (max (C₀ / ε₀) (2 * |Real.log (mΓ / 4)|)) 5)) + 5
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq B_p (by norm_num : (4 : ℕ) ≠ 0)
      (by norm_num : Nat.Coprime 1 4)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp4 : p % 4 = 1 := hp_mod
  have hp2 : p ≠ 2 := by omega
  have hp_ge5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 5 ≤ p)
  have hlogp_gt : max (max (C₀ / ε₀) (2 * |Real.log (mΓ / 4)|)) 5 < Real.log (p : ℝ) := by
    have h1 : Real.exp (max (max (C₀ / ε₀) (2 * |Real.log (mΓ / 4)|)) 5) < (p : ℝ) := by
      have hceil : Real.exp (max (max (C₀ / ε₀) (2 * |Real.log (mΓ / 4)|)) 5) ≤
          (Nat.ceil (Real.exp (max (max (C₀ / ε₀) (2 * |Real.log (mΓ / 4)|)) 5)) : ℝ) :=
        Nat.le_ceil _
      have hlt : (B_p : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
      have hBp : (Nat.ceil (Real.exp (max (max (C₀ / ε₀) (2 * |Real.log (mΓ / 4)|)) 5)) : ℝ) <
          (B_p : ℝ) := by
        simp only [B_p, Nat.cast_add, Nat.cast_ofNat]; linarith
      linarith
    rwa [Real.lt_log_iff_exp_lt (by positivity)]
  have hlogp_pos : 0 < Real.log (p : ℝ) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5) (le_trans (le_max_right _ _) hlogp_gt.le)
  have hC₀_div : C₀ / Real.log (p : ℝ) ≤ ε₀ := by
    rw [div_le_iff₀ hlogp_pos]
    have h1 : C₀ / ε₀ < Real.log (p : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hlogp_gt
    exact le_of_lt ((div_lt_iff₀ hε₀_pos).mp h1 |>.trans_eq (mul_comm _ _))
  let S₀ : Set ℂ := {z | -2 < z.re ∧ z.re < 3 ∧ t₀ - η < z.im ∧ z.im < t₀ + η}
  have hS₀_open : IsOpen S₀ := by
    have : S₀ = {z : ℂ | -2 < z.re} ∩ {z : ℂ | z.re < 3} ∩
        {z : ℂ | t₀ - η < z.im} ∩ {z : ℂ | z.im < t₀ + η} := by
      ext z; simp [S₀, and_assoc]
    rw [this]
    exact (((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).inter
      (isOpen_lt continuous_const continuous_im)).inter
      (isOpen_lt continuous_im continuous_const)
  have hS₀_conv : Convex ℝ S₀ := by
    intro x hx y hy a b ha hb hab
    have hre_smul : (a • x + b • y).re = a * x.re + b * y.re := by
      simp [Complex.real_smul]
    have him_smul : (a • x + b • y).im = a * x.im + b * y.im := by
      simp [Complex.real_smul]
    have hcomb_lt : ∀ {u v c : ℝ}, c < u → c < v → c < a * u + b * v := fun {u v c} hu hv => by
      by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
        linarith [mul_lt_mul_of_pos_left hu hap, mul_le_mul_of_nonneg_left hv.le hb, hc]
    have hcomb_gt : ∀ {u v c : ℝ}, u < c → v < c → a * u + b * v < c := fun {u v c} hu hv => by
      by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
        linarith [mul_lt_mul_of_pos_left hu hap, mul_le_mul_of_nonneg_left hv.le hb, hc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hre_smul]; exact hcomb_lt hx.1 hy.1
    · rw [hre_smul]; exact hcomb_gt hx.2.1 hy.2.1
    · rw [him_smul]; exact hcomb_lt hx.2.2.1 hy.2.2.1
    · rw [him_smul]; exact hcomb_gt hx.2.2.2 hy.2.2.2
  have hS₀_ne : S₀.Nonempty := ⟨(5 / 2 : ℝ) + t₀ * I, by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith⟩
  let Λ : ℂ → ℂ := DirichletCharacter.completedLFunction (quadChar p)
  have hΛ_diff : DifferentiableOn ℂ Λ S₀ :=
    (DirichletCharacter.differentiable_completedLFunction (quadChar_ne_one hp2)).differentiableOn
  have hΛ_ne0 : ∀ z ∈ S₀, Λ z ≠ 0 := by
    intro z hz
    by_cases hz_pos : 0 < z.re
    · intro h0
      have h0' : DirichletCharacter.completedLFunction (quadChar p) z = 0 := h0
      have hL0 : DirichletCharacter.LFunction (quadChar p) z = 0 := by
        have := DirichletCharacter.LFunction_eq_completed_div_gammaFactor (quadChar p) z
          (Or.inr hp_prime.ne_one)
        rw [this, h0', zero_div]
      by_cases hz1 : 1 ≤ z.re
      · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (quadChar p)
          (Or.inl (quadChar_ne_one hp2)) hz1 hL0
      · push Not at hz1
        exact hno_zero z (zero_mem_cyclotomicAllZeros_of_quadChar hp2 hz_pos hz1 hL0)
          ⟨hz.2.2.1, hz.2.2.2⟩
    · push Not at hz_pos
      have h1z_ge : 1 ≤ (1 - z).re := by simp; linarith
      have hfe := (quadChar_isPrimitive hp2).completedLFunction_one_sub (1 - z)
      rw [sub_sub_cancel, quadChar_inv] at hfe
      change Λ z = (p : ℂ) ^ ((1 - z) - 1 / 2) *
        DirichletCharacter.rootNumber (quadChar p) * Λ (1 - z) at hfe
      rw [hfe]
      have hpow_ne : (p : ℂ) ^ ((1 - z) - 1 / 2) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        rintro ⟨hp0, _⟩
        exact Nat.cast_ne_zero.mpr hp_prime.ne_zero hp0
      have hroot_ne : DirichletCharacter.rootNumber (quadChar p) ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_rootNumber_quadChar hp2]; exact one_ne_zero
      have hΛ1z_ne : Λ (1 - z) ≠ 0 := by
        intro h0
        have h0' : DirichletCharacter.completedLFunction (quadChar p) (1 - z) = 0 := h0
        have hL0 : DirichletCharacter.LFunction (quadChar p) (1 - z) = 0 := by
          have := DirichletCharacter.LFunction_eq_completed_div_gammaFactor (quadChar p) (1 - z)
            (Or.inr hp_prime.ne_one)
          rw [this, h0', zero_div]
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (quadChar p)
          (Or.inl (quadChar_ne_one hp2)) h1z_ge hL0
      exact mul_ne_zero (mul_ne_zero hpow_ne hroot_ne) hΛ1z_ne
  obtain ⟨g, hg_diff, hg_exp⟩ :=
    exists_differentiableOn_exp_eq hS₀_open hS₀_conv hS₀_ne hΛ_diff hΛ_ne0
  let c₀ : ℂ := (5 / 2 : ℝ) + t₀ * I
  let F : ℂ → ℂ := fun z => (g z - ((g c₀).im : ℂ) * I) / (Real.log (p : ℝ) : ℂ)
  have hF_diff : DifferentiableOn ℂ F S₀ :=
    (hg_diff.sub (differentiableOn_const _)).div_const _
  have hF_re : ∀ z ∈ S₀, (F z).re = Real.log ‖Λ z‖ / Real.log (p : ℝ) := by
    intro z hz
    have hre1 : (g z).re = Real.log ‖Λ z‖ := by
      rw [← hg_exp z hz, Complex.norm_exp, Real.log_exp]
    dsimp only [F]
    rw [Complex.div_ofReal_re, sub_re, mul_re, ofReal_re, I_re, ofReal_im, I_im, mul_zero,
      zero_mul, sub_self, sub_zero, hre1]
  have hF_im0 : (F c₀).im = 0 := by
    dsimp only [F]
    rw [Complex.div_ofReal_im, sub_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one,
      zero_mul, add_zero, sub_self, zero_div]
  have hF_le10 : ∀ z ∈ S₀, (F z).re ≤ 10 := by
    intro z hz
    rw [hF_re z hz, div_le_iff₀ hlogp_pos]
    have hnorm := norm_completedLFunction_quadChar_le hp4 hz.1.le hz.2.1.le
    have hpos : 0 < ‖Λ z‖ := norm_pos_iff.mpr (hΛ_ne0 z hz)
    calc Real.log ‖Λ z‖
        ≤ Real.log (5 * (p : ℝ) ^ 7) := Real.log_le_log hpos hnorm
      _ = Real.log 5 + 7 * Real.log (p : ℝ) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          push_cast; ring
      _ ≤ 10 * Real.log (p : ℝ) := by
          have h5 : Real.log 5 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp_ge5
          linarith
  have hF_small : ∀ z ∈ Metric.closedBall c₀ (min (1 / 4) (η / 2)), |(F z).re| ≤ ε₀ := by
    intro z hz
    have hdist : dist z c₀ ≤ min (1 / 4) (η / 2) := Metric.mem_closedBall.mp hz
    have hre_d : |z.re - 5 / 2| ≤ 1 / 4 := by
      have h1 : |z.re - c₀.re| ≤ ‖z - c₀‖ := by
        simpa [sub_re] using Complex.abs_re_le_norm (z - c₀)
      have hc : c₀.re = 5 / 2 := by simp [c₀]
      rw [← hc]
      exact h1.trans (by rw [← dist_eq_norm]; exact hdist.trans (min_le_left _ _))
    have him_d : |z.im - t₀| ≤ η / 2 := by
      have h1 : |z.im - c₀.im| ≤ ‖z - c₀‖ := by
        simpa [sub_im] using Complex.abs_im_le_norm (z - c₀)
      have hc : c₀.im = t₀ := by simp [c₀]
      rw [← hc]
      exact h1.trans (by rw [← dist_eq_norm]; exact hdist.trans (min_le_right _ _))
    rcases abs_le.mp hre_d with ⟨hre1, hre2⟩
    rcases abs_le.mp him_d with ⟨him1, him2⟩
    have hzS₀ : z ∈ S₀ := ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hzR : z ∈ Rbox := ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hΛ_eq : Λ z = DirichletCharacter.LFunction (quadChar p) z * Complex.Gammaℝ z := by
      have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor (quadChar p) z
        (Or.inr hp_prime.ne_one)
      rw [(quadChar_even hp4).gammaFactor_def] at h1
      have hGne : Complex.Gammaℝ z ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
      exact ((eq_div_iff hGne).mp h1).symm
    have ⟨hL_lo, hL_hi⟩ := norm_LFunction_bounds_of_two_le_re (quadChar p) (s := z) (by linarith)
    have hG_lo : mΓ ≤ ‖Complex.Gammaℝ z‖ := hs_min hzR
    have hG_hi : ‖Complex.Gammaℝ z‖ ≤ MΓ := hs_max hzR
    have hΛ_lo : mΓ / 4 ≤ ‖Λ z‖ := by
      rw [hΛ_eq, norm_mul]
      calc mΓ / 4 = (1 / 4) * mΓ := by ring
        _ ≤ ‖DirichletCharacter.LFunction (quadChar p) z‖ * ‖Complex.Gammaℝ z‖ :=
          mul_le_mul hL_lo hG_lo hmΓ_pos.le (by positivity)
    have hΛ_hi : ‖Λ z‖ ≤ 7 / 4 * MΓ := by
      rw [hΛ_eq, norm_mul]
      exact mul_le_mul hL_hi hG_hi (norm_nonneg _) (by positivity)
    have hlog_abs : |Real.log ‖Λ z‖| ≤ C₀ := by
      rw [abs_le]
      have hlo := Real.log_le_log (by positivity) hΛ_lo
      have hhi := Real.log_le_log (norm_pos_iff.mpr (hΛ_ne0 z hzS₀)) hΛ_hi
      have h1 : -C₀ ≤ Real.log (mΓ / 4) := by
        have := neg_abs_le (Real.log (mΓ / 4))
        have := le_max_left (|Real.log (mΓ / 4)|) (|Real.log (7 / 4 * MΓ)|)
        linarith
      have h2 : Real.log (7 / 4 * MΓ) ≤ C₀ := by
        have := le_abs_self (Real.log (7 / 4 * MΓ))
        have := le_max_right (|Real.log (mΓ / 4)|) (|Real.log (7 / 4 * MΓ)|)
        linarith
      exact ⟨h1.trans hlo, hhi.trans h2⟩
    rw [hF_re z hzS₀, abs_div, abs_of_pos hlogp_pos]
    exact (div_le_div_of_nonneg_right hlog_abs hlogp_pos.le).trans hC₀_div
  have hF_upper : (F (-(3 / 2 : ℝ) + t₀ * I)).re < 3 / 2 :=
    hprop hF_diff hF_le10 hF_im0 hF_small
  -- Lower bound at `z_L = -3/2 + t₀ * I` from the functional equation.
  let zL : ℂ := -(3 / 2 : ℝ) + t₀ * I
  have hzL_mem : zL ∈ S₀ := by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [zL] <;> linarith
  have hfeL := (quadChar_isPrimitive hp2).completedLFunction_one_sub (1 - zL)
  rw [sub_sub_cancel, quadChar_inv] at hfeL
  have h1zL : 1 - zL = (5 / 2 : ℝ) - t₀ * I := by
    dsimp only [zL]; push_cast; ring
  have h1zL_conj : 1 - zL = starRingEnd ℂ c₀ := by
    rw [h1zL]
    dsimp only [c₀]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hnorm_G : ‖Complex.Gammaℝ (1 - zL)‖ = ‖Complex.Gammaℝ c₀‖ := by
    rw [h1zL_conj, Complex.Gammaℝ_def, Complex.Gammaℝ_def]
    have hconj_two : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    have h1 : (π : ℂ) ^ (-starRingEnd ℂ c₀ / 2) = starRingEnd ℂ ((π : ℂ) ^ (-c₀ / 2)) := by
      have hexp : -starRingEnd ℂ c₀ / 2 = starRingEnd ℂ (-c₀ / 2) := by
        rw [map_div₀, map_neg, hconj_two]
      rw [hexp]
      have harg : (π : ℂ).arg ≠ π := by
        rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
        exact Real.pi_ne_zero.symm
      have hcp := Complex.cpow_conj (π : ℂ) (-c₀ / 2) harg
      simpa [Complex.conj_ofReal] using hcp
    have h2 : Complex.Gamma (starRingEnd ℂ c₀ / 2) = starRingEnd ℂ (Complex.Gamma (c₀ / 2)) := by
      have hexp : starRingEnd ℂ c₀ / 2 = starRingEnd ℂ (c₀ / 2) := by
        rw [map_div₀, hconj_two]
      rw [hexp, Complex.Gamma_conj]
    rw [h1, h2, ← map_mul, Complex.norm_conj]
  have hΛ_1zL : Λ (1 - zL) =
      DirichletCharacter.LFunction (quadChar p) (1 - zL) * Complex.Gammaℝ (1 - zL) := by
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor (quadChar p) (1 - zL)
      (Or.inr hp_prime.ne_one)
    rw [(quadChar_even hp4).gammaFactor_def] at h1
    have hGne : Complex.Gammaℝ (1 - zL) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by rw [h1zL]; simp)
    exact ((eq_div_iff hGne).mp h1).symm
  have hΛ_zL_norm : (p : ℝ) ^ 2 * (mΓ / 4) ≤ ‖Λ zL‖ := by
    change Λ zL = (p : ℂ) ^ ((1 - zL) - 1 / 2) *
      DirichletCharacter.rootNumber (quadChar p) * Λ (1 - zL) at hfeL
    rw [hfeL, norm_mul, norm_mul, norm_rootNumber_quadChar hp2, mul_one]
    have hpow_norm : ‖(p : ℂ) ^ ((1 - zL) - 1 / 2)‖ = (p : ℝ) ^ 2 := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
      have hre : ((1 - zL) - 1 / 2).re = 2 := by rw [h1zL]; simp; norm_num
      rw [hre]; norm_cast
    rw [hpow_norm, hΛ_1zL, norm_mul, hnorm_G]
    have h1zL_re : 2 ≤ (1 - zL).re := by rw [h1zL]; simp; norm_num
    have hL_lo := (norm_LFunction_bounds_of_two_le_re (quadChar p) h1zL_re).1
    have hc0_R : c₀ ∈ Rbox := by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [c₀] <;> linarith
    have hG_lo : mΓ ≤ ‖Complex.Gammaℝ c₀‖ := hs_min hc0_R
    have hmul : mΓ / 4 ≤ ‖DirichletCharacter.LFunction (quadChar p) (1 - zL)‖ *
        ‖Complex.Gammaℝ c₀‖ := by
      calc mΓ / 4 = (1 / 4) * mΓ := by ring
        _ ≤ _ := mul_le_mul hL_lo hG_lo hmΓ_pos.le (by positivity)
    exact mul_le_mul_of_nonneg_left hmul (by positivity)
  have hF_lower : 3 / 2 < (F zL).re := by
    rw [hF_re zL hzL_mem, lt_div_iff₀ hlogp_pos]
    have hlog := Real.log_le_log (by positivity) hΛ_zL_norm
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    have hbig : 2 * |Real.log (mΓ / 4)| < Real.log (p : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hlogp_gt
    have hneg : -|Real.log (mΓ / 4)| ≤ Real.log (mΓ / 4) := neg_abs_le _
    push_cast at hlog
    linarith
  linarith

end

end MO135350Disproof


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135350.main) :=
  MO135350Disproof.disproof_aux
