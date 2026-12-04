import OMAStatements.S_mo_166285

namespace OMA.P_mo_166285

open OMA.S_mo_166285 Filter
open scoped Topology

theorem solution : type_of% @OMA.S_mo_166285.main := by
  intro a L hsum hlim
  classical
  -- Step 1: radius a n → ∞ as n → ∞!
  have hrad_top : Tendsto (fun n => (radius a n : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    let R : ℕ := Nat.ceil (max B 0)
    have hR_ge : B ≤ (R : ℝ) := (le_max_left B 0).trans (Nat.le_ceil _)
    -- Since ∑ a k * (2*R)^k converges, |a k * (2*R)^k| → 0, hence eventually ≤ 1!
    have h0 : Tendsto (fun k => a k * (2 * (R : ℝ)) ^ k) atTop (𝓝 0) :=
      (hsum (2 * (R : ℝ))).tendsto_atTop_zero
    have hev : ∀ᶠ k in atTop, |a k * (2 * (R : ℝ)) ^ k| ≤ 1 := by
      have hball : Metric.closedBall (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
        Metric.closedBall_mem_nhds 0 zero_lt_one
      filter_upwards [h0.eventually hball] with k hk
      simpa [Real.dist_eq] using hk
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨max N R, fun n hn => ?_⟩
    have hR_mem : R ∈ (Finset.range (n + 1)).filter fun r : ℕ =>
        ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1 := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, fun k hk => ?_⟩
      have h1 := hN k (by omega)
      rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (R : ℝ))] at h1
      exact h1
    have hle : R ≤ radius a n := by
      unfold radius
      exact Finset.le_sup (f := id) hR_mem
    exact hR_ge.trans (Nat.cast_le.mpr hle)
  -- Step 2: |approximation a n - ∑' k, a k * (radius a n)^k| ≤ (1/2)^n → 0!
  have hrad_prop : ∀ n : ℕ, ∀ k > n, |a k| * (2 * (radius a n : ℝ)) ^ k ≤ 1 := by
    intro n
    let S := (Finset.range (n + 1)).filter fun r : ℕ =>
      ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1
    have h0S : 0 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.zero_lt_succ n, fun k hk => ?_⟩
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    have hS_ne : S.Nonempty := ⟨0, h0S⟩
    obtain ⟨r₀, hr₀S, hr₀_max⟩ := S.exists_max_image id hS_ne
    have hrad_eq : radius a n = r₀ := by
      unfold radius
      apply le_antisymm
      · exact Finset.sup_le fun r hr => hr₀_max r hr
      · exact Finset.le_sup (f := id) hr₀S
    rw [hrad_eq]
    exact (Finset.mem_filter.mp hr₀S).2
  have htail_bound : ∀ n : ℕ,
      |approximation a n - ∑' k, a k * (radius a n : ℝ) ^ k| ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    set r : ℝ := (radius a n : ℝ)
    have htsum_split : (∑' k, a k * r ^ k) =
        (∑ k ∈ Finset.range (n + 1), a k * r ^ k) + ∑' k, a (k + (n + 1)) * r ^ (k + (n + 1)) := by
      exact ((hsum r).sum_add_tsum_nat_add (n + 1)).symm
    have hdiff : approximation a n - ∑' k, a k * r ^ k =
        - ∑' k, a (k + (n + 1)) * r ^ (k + (n + 1)) := by
      unfold approximation
      dsimp only [r] at htsum_split ⊢
      linarith
    rw [hdiff, abs_neg]
    have hterm_le : ∀ k : ℕ, ‖a (k + (n + 1)) * r ^ (k + (n + 1))‖ ≤ (1 / 2 : ℝ) ^ (k + (n + 1)) := by
      intro k
      rw [Real.norm_eq_abs, abs_mul, abs_pow, show |r| = r from abs_of_nonneg (Nat.cast_nonneg _)]
      have hb := hrad_prop n (k + (n + 1)) (by omega)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + (n + 1)) := by positivity
      rw [mul_pow] at hb
      calc |a (k + (n + 1))| * r ^ (k + (n + 1))
          = (|a (k + (n + 1))| * ((2 : ℝ) ^ (k + (n + 1)) * r ^ (k + (n + 1)))) /
              (2 : ℝ) ^ (k + (n + 1)) := by field_simp
        _ ≤ 1 / (2 : ℝ) ^ (k + (n + 1)) := div_le_div_of_nonneg_right hb h2pos.le
        _ = (1 / 2 : ℝ) ^ (k + (n + 1)) := by rw [one_div_pow]
    have hgeom : Summable fun k : ℕ => (1 / 2 : ℝ) ^ (k + (n + 1)) := by
      have h1 : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + (n + 1))) =
          fun k => (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ k := by
        ext k; rw [pow_add, mul_comm]
      rw [h1]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum_tail : Summable fun k : ℕ => a (k + (n + 1)) * r ^ (k + (n + 1)) :=
      Summable.of_norm_bounded hgeom hterm_le
    calc |∑' k, a (k + (n + 1)) * r ^ (k + (n + 1))|
        = ‖∑' k, a (k + (n + 1)) * r ^ (k + (n + 1))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k, ‖a (k + (n + 1)) * r ^ (k + (n + 1))‖ := norm_tsum_le_tsum_norm hsum_tail.norm
      _ ≤ ∑' k, (1 / 2 : ℝ) ^ (k + (n + 1)) :=
          Summable.tsum_le_tsum hterm_le hsum_tail.norm hgeom
      _ = (1 / 2 : ℝ) ^ n := by
          have h1 : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + (n + 1))) =
              fun k => (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ k := by
            ext k; rw [pow_add, mul_comm]
          rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
          ring
  -- Step 3: combine (∑' k, a k * (radius a n)^k) → L and diff → 0!
  have hmain_lim : Tendsto (fun n => ∑' k, a k * (radius a n : ℝ) ^ k) atTop (𝓝 L) :=
    hlim.comp hrad_top
  have hdiff_zero : Tendsto (fun n => approximation a n - ∑' k, a k * (radius a n : ℝ) ^ k)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => (1 / 2 : ℝ) ^ n) ?_ ?_
    · intro n
      rw [Real.norm_eq_abs]
      exact htail_bound n
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsum_lim := hmain_lim.add hdiff_zero
  rw [add_zero] at hsum_lim
  refine hsum_lim.congr fun n => ?_
  ring

end OMA.P_mo_166285

theorem OMA.solution : type_of% @OMA.S_mo_166285.main :=
  OMA.P_mo_166285.solution
