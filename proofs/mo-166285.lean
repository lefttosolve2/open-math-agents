import OMAStatements.S_mo_166285

open Filter Finset OMA.S_mo_166285
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_166285.main := by
  classical
  intro a L hs hL
  let S (n : ℕ) := (Finset.range (n + 1)).filter fun r : ℕ =>
    ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1
  have zero_mem_S (n : ℕ) : 0 ∈ S n := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun k hk => ?_⟩
    simp [zero_pow (by omega : k ≠ 0)]
  have hr (n : ℕ) : radius a n ∈ S n := by
    have he := (Finset.sup_mem_of_nonempty (f := id) ⟨0, zero_mem_S n⟩)
    simpa [radius, S] using he
  have hradius : Tendsto (radius a) atTop atTop := by
    refine tendsto_atTop.mpr fun r => ?_
    have h := (hs (2 * (r : ℝ))).tendsto_atTop_zero.abs
    rw [abs_zero] at h
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp h).2 1 (by norm_num))
    refine eventually_atTop.mpr ⟨max r N, fun n hn => ?_⟩
    have hn₁ : r ≤ n := (le_max_left _ _).trans hn
    have hn₂ : N ≤ n := (le_max_right _ _).trans hn
    have hmem : r ∈ S n := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun k hk => ?_⟩
      have he := hN k (by omega)
      simpa [abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ 2 * (r : ℝ) by positivity)] using he.le
    exact le_sup (f := id) hmem
  have hl : Tendsto (fun n : ℕ => ∑' k, a k * (radius a n : ℝ) ^ k) atTop (𝓝 L) :=
    hL.comp (tendsto_natCast_atTop_atTop.comp hradius)
  have herr : Tendsto (fun n => approximation a n -
      ∑' k, a k * (radius a n : ℝ) ^ k) atTop (𝓝 0) := by
    have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    apply squeeze_zero_norm (a := fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * 2)
    · intro n
      let r := (radius a n : ℝ)
      let f (i : ℕ) := a i * r ^ i
      let g (i : ℕ) := f (i + (n + 1))
      have hf : Summable f := hs r
      have hcut : approximation a n + ∑' j, g j = ∑' j, f j :=
        hf.sum_add_tsum_nat_add (n + 1)
      have hdiff : approximation a n - ∑' j, f j = -(∑' j, g j) := by rw [← hcut]; abel
      have hcomp (j : ℕ) : ‖g j‖ ≤ (1 / 2 : ℝ) ^ (j + (n + 1)) := by
        let k := j + (n + 1)
        have hb : |a k| * (2 * r) ^ k ≤ 1 :=
          (Finset.mem_filter.mp (hr n)).2 k (by dsimp [k]; omega)
        have hpos : 0 ≤ r := by dsimp [r]; positivity
        change ‖a k * r ^ k‖ ≤ (1 / 2 : ℝ) ^ k
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hpos]
        have he : |a k| * r ^ k = (|a k| * (2 * r) ^ k) * (1 / 2 : ℝ) ^ k := by
          rw [mul_assoc, ← mul_pow]
          congr 2
          ring
        rw [he]
        exact mul_le_of_le_one_left (by positivity) hb
      have hz : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + (n + 1))) :=
        (summable_nat_add_iff (n + 1)).mpr hgeom
      have hnorm : Summable (fun j => ‖g j‖) := hz.of_nonneg_of_le (fun _ => norm_nonneg _) hcomp
      change ‖approximation a n - ∑' j, f j‖ ≤ _
      rw [hdiff, norm_neg]
      calc
        _ ≤ ∑' j, ‖g j‖ := norm_tsum_le_tsum_norm hnorm
        _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + (n + 1)) := hnorm.tsum_le_tsum hcomp hz
        _ = _ := by
          simp_rw [pow_add]
          rw [hgeom.tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
          ring
    · have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) < 1 by norm_num)
      simpa [pow_succ, mul_assoc] using hpow
  have h := herr.add hl
  simpa only [sub_add_cancel, zero_add] using h
