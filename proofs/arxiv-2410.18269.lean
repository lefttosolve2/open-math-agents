import OMAStatements.S_arxiv_2410_18269
import Mathlib

open OMA.S_arxiv_2410_18269

namespace OMA.P_arxiv_2410_18269

lemma hderiv (γ x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => -(y ^ (-γ))) (γ * x ^ (-γ - 1)) x := by
  have h : HasDerivAt (fun y : ℝ => -(y ^ (-γ))) (-(-γ * x ^ (-γ - 1))) x :=
    (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hx.ne')).neg
  rw [show γ * x ^ (-γ - 1) = -(-γ * x ^ (-γ - 1)) by ring]
  exact h

lemma contOn (γ v u : ℝ) (hv : 0 < v) :
    ContinuousOn (fun y : ℝ => -(y ^ (-γ))) (Set.Icc v u) := fun y hy =>
  (hderiv γ y (lt_of_lt_of_le hv hy.1)).continuousAt.continuousWithinAt

lemma diffOn (γ v u : ℝ) (hv : 0 < v) :
    DifferentiableOn ℝ (fun y : ℝ => -(y ^ (-γ))) (interior (Set.Icc v u)) := by
  rw [interior_Icc]
  exact fun y hy => (hderiv γ y (lt_trans hv hy.1)).differentiableAt.differentiableWithinAt

/-- Mean value theorem, lower bound: γ u^(−γ−1) (u − v) ≤ v^(−γ) − u^(−γ). -/
lemma lowerMVT (γ u v : ℝ) (hγ : 0 < γ) (hv : 0 < v) (hvu : v ≤ u) :
    γ * u ^ (-γ - 1) * (u - v) ≤ v ^ (-γ) - u ^ (-γ) := by
  have key := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc v u) (contOn γ v u hv)
    (diffOn γ v u hv) (C := γ * u ^ (-γ - 1)) ?_ v ⟨le_rfl, hvu⟩ u ⟨hvu, le_rfl⟩ hvu
  · linarith
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := lt_trans hv hx.1
    rw [(hderiv γ x hx0).deriv]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx0 hx.2.le (by linarith)) hγ.le

/-- Mean value theorem, upper bound: v^(−γ) − u^(−γ) ≤ γ v^(−γ−1) (u − v). -/
lemma upperMVT (γ u v : ℝ) (hγ : 0 < γ) (hv : 0 < v) (hvu : v ≤ u) :
    v ^ (-γ) - u ^ (-γ) ≤ γ * v ^ (-γ - 1) * (u - v) := by
  have key := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc v u) (contOn γ v u hv)
    (diffOn γ v u hv) (C := γ * v ^ (-γ - 1)) ?_ v ⟨le_rfl, hvu⟩ u ⟨hvu, le_rfl⟩ hvu
  · linarith
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := lt_trans hv hx.1
    rw [(hderiv γ x hx0).deriv]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hv hx.1.le (by linarith)) hγ.le

lemma fix_ratio (γ u v : ℝ) : cFix γ u / cFix γ v = Real.exp (u ^ (-γ) - v ^ (-γ)) := by
  unfold cFix; rw [Real.exp_sub]

lemma run_ratio (n : ℕ) (α u v : ℝ) :
    cRun n α u / cRun n α v = Real.exp (-((n : ℝ) ^ α * (u - v))) := by
  unfold cRun; rw [← Real.exp_sub]; congr 1; ring

lemma partB : (∀ γ : ℝ, 0 < γ →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, 1 ≤ n → ∀ u v : ℝ, 2 / (n : ℝ) ≤ v → v ≤ u → u ≤ 1 →
        0 ≤ (cRun n (γ + 1) u / cRun n (γ + 1) v) ^ c₀ ∧
        (cRun n (γ + 1) u / cRun n (γ + 1) v) ^ c₀ ≤ cFix γ u / cFix γ v ∧
        cFix γ u / cFix γ v ≤ 1) := by
  intro γ hγ
  refine ⟨γ / 2 ^ (γ + 1), by positivity, ?_⟩
  intro n hn u v hv hvu hu1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hv0 : 0 < v := lt_of_lt_of_le (div_pos two_pos hn0) hv
  have hu0 : 0 < u := lt_of_lt_of_le hv0 hvu
  refine ⟨Real.rpow_nonneg (by unfold cRun; positivity) _, ?_, ?_⟩
  · rw [run_ratio, fix_ratio, ← Real.exp_mul, Real.exp_le_exp]
    have h1 := upperMVT γ u v hγ hv0 hvu
    -- v^(−γ−1) ≤ (2/n)^(−γ−1) = n^(γ+1) / 2^(γ+1)
    have h2 : v ^ (-γ - 1) ≤ (2 / (n : ℝ)) ^ (-γ - 1) :=
      Real.rpow_le_rpow_of_nonpos (div_pos two_pos hn0) hv (by linarith)
    have h3 : (2 / (n : ℝ)) ^ (-γ - 1) = (n : ℝ) ^ (γ + 1) / 2 ^ (γ + 1) := by
      rw [show -γ - 1 = -(γ + 1) by ring, Real.rpow_neg (by positivity),
        Real.div_rpow (by norm_num) hn0.le, inv_div]
    rw [h3] at h2
    have h4 : γ * v ^ (-γ - 1) * (u - v) ≤ γ * ((n : ℝ) ^ (γ + 1) / 2 ^ (γ + 1)) * (u - v) := by
      have : 0 ≤ u - v := by linarith
      gcongr
    have h5 : γ * ((n : ℝ) ^ (γ + 1) / 2 ^ (γ + 1)) * (u - v)
        = (n : ℝ) ^ (γ + 1) * (u - v) * (γ / 2 ^ (γ + 1)) := by ring
    nlinarith
  · rw [fix_ratio, Real.exp_le_one_iff, sub_nonpos]
    exact Real.rpow_le_rpow_of_nonpos hv0 hvu (by linarith)

lemma partA : (∀ γ α : ℝ, 0 < α - 1 → α - 1 < γ →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ u v : ℝ, 0 < v → v ≤ u → u ≤ 2 * Real.log n / n →
        0 ≤ cFix γ u / cFix γ v ∧
        cFix γ u / cFix γ v ≤ cRun n α u / cRun n α v ∧
        cRun n α u / cRun n α v ≤ 1) := by
  intro γ α hα hαγ
  have hγ : 0 < γ := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = γ + 1 - α := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hγ1 : 0 < γ + 1 := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = δ / (γ + 1) := ⟨_, rfl⟩
  have hrpos : 0 < r := by rw [hr]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = γ ^ (γ + 1)⁻¹ / 2 := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; positivity
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 ((isLittleO_log_rpow_atTop hrpos).bound hεpos)
  refine ⟨⌈a⌉₊ + 1, ?_⟩
  intro n hn u v hv hvu hu
  have hna : a ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil a
    have h2 : ((⌈a⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hn0 : (0 : ℝ) < n := by
    have h1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast h1
    linarith
  have hu0 : 0 < u := lt_of_lt_of_le hv hvu
  have hw : 0 < 2 * Real.log n / n := lt_of_lt_of_le hu0 hu
  have hlog : 0 < Real.log n := by
    have := (div_pos_iff_of_pos_right hn0).1 hw
    linarith
  have hbound := ha n hna
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (by positivity)] at hbound
  refine ⟨by unfold cFix; positivity, ?_, ?_⟩
  · rw [fix_ratio, run_ratio, Real.exp_le_exp]
    have h1 := lowerMVT γ u v hγ hv hvu
    have key : (n : ℝ) ^ α ≤ γ * u ^ (-γ - 1) := by
      have h2 : (2 * Real.log n / n) ^ (-γ - 1) ≤ u ^ (-γ - 1) :=
        Real.rpow_le_rpow_of_nonpos hu0 hu (by linarith)
      have h3 : (2 * Real.log n / n) ^ (-γ - 1)
          = (n : ℝ) ^ (γ + 1) / (2 * Real.log n) ^ (γ + 1) := by
        rw [show -γ - 1 = -(γ + 1) by ring, Real.rpow_neg hw.le,
          Real.div_rpow (by positivity) hn0.le, inv_div]
      have h2ε : 2 * ε = γ ^ (γ + 1)⁻¹ := by rw [hε]; ring
      have h4 : (2 * Real.log n) ^ (γ + 1) ≤ γ * (n : ℝ) ^ δ := by
        calc (2 * Real.log n) ^ (γ + 1) ≤ (2 * ε * (n : ℝ) ^ r) ^ (γ + 1) := by
              apply Real.rpow_le_rpow (by positivity) (by linarith) hγ1.le
          _ = (2 * ε) ^ (γ + 1) * ((n : ℝ) ^ r) ^ (γ + 1) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = γ * (n : ℝ) ^ δ := by
              congr 1
              · rw [h2ε]
                exact Real.rpow_inv_rpow hγ.le hγ1.ne'
              · rw [← Real.rpow_mul hn0.le, hr, div_mul_cancel₀ _ hγ1.ne']
      have hαδ : α + δ = γ + 1 := by rw [hδ]; ring
      have h5 : (n : ℝ) ^ α * (2 * Real.log n) ^ (γ + 1) ≤ γ * (n : ℝ) ^ (γ + 1) := by
        calc (n : ℝ) ^ α * (2 * Real.log n) ^ (γ + 1) ≤ (n : ℝ) ^ α * (γ * (n : ℝ) ^ δ) := by
              gcongr
          _ = γ * (n : ℝ) ^ (α + δ) := by rw [Real.rpow_add hn0]; ring
          _ = γ * (n : ℝ) ^ (γ + 1) := by rw [hαδ]
      have hpos : 0 < (2 * Real.log n) ^ (γ + 1) := by positivity
      rw [h3] at h2
      calc (n : ℝ) ^ α ≤ γ * ((n : ℝ) ^ (γ + 1) / (2 * Real.log n) ^ (γ + 1)) := by
            rw [← mul_div_assoc, le_div_iff₀ hpos]
            exact h5
        _ ≤ γ * u ^ (-γ - 1) := by gcongr
    have : (n : ℝ) ^ α * (u - v) ≤ γ * u ^ (-γ - 1) * (u - v) :=
      mul_le_mul_of_nonneg_right key (by linarith)
    linarith
  · rw [run_ratio, Real.exp_le_one_iff]
    have : 0 ≤ (n : ℝ) ^ α * (u - v) := mul_nonneg (by positivity) (by linarith)
    linarith

end OMA.P_arxiv_2410_18269

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18269.main :=
  ⟨OMA.P_arxiv_2410_18269.partA, OMA.P_arxiv_2410_18269.partB⟩
