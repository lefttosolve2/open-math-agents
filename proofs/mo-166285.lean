import OMAStatements.S_mo_166285

open Filter OMA.S_mo_166285
open scoped Topology

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_166285.main := by
  intro a L hs hL
  classical
  let s (n : ℕ) := (Finset.range (n + 1)).filter fun (r : ℕ) =>
    ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1
  have hz (n : ℕ) : 0 ∈ s n := by
    simp only [s, Finset.mem_filter, Finset.mem_range, Nat.cast_zero]
    exact ⟨by omega, fun k hk => by simp [zero_pow (by omega : k ≠ 0)]⟩
  have hr (n : ℕ) : radius a n ∈ s n := by
    change (s n).sup id ∈ s n
    have hn : (s n).Nonempty := ⟨0, hz n⟩
    have he : (s n).max' hn = (s n).sup id := Finset.sup'_eq_sup hn id
    exact he ▸ Finset.max'_mem _ hn
  have hNat : Tendsto (radius a) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro r
    have he := ((hs (2 * r)).tendsto_atTop_zero.norm.eventually
      (gt_mem_nhds (by simp : ‖(0 : ℝ)‖ < (1 : ℝ))))
    obtain ⟨N, hN⟩ := eventually_atTop.mp he
    refine ⟨max N r, fun n hn => Finset.le_sup (f := id) ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, fun k hk => ?_⟩
    have hh := hN k (by omega)
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ (2 : ℝ) * r by positivity)]
      using hh.le
  have hReal : Tendsto (fun n => (radius a n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNat
  have hEval := hL.comp hReal
  have htail (n : ℕ) : ‖(∑' k, a k * (radius a n : ℝ) ^ k) - approximation a n‖ ≤
      (1 / 2 : ℝ) ^ n := by
    let x : ℝ := radius a n
    have hx : 0 ≤ x := by positivity
    have hrb := (Finset.mem_filter.mp (hr n)).2
    have term (j : ℕ) : ‖a (j + (n + 1)) * x ^ (j + (n + 1))‖ ≤
        (1 / 2 : ℝ) ^ (j + (n + 1)) := by
      let k := j + (n + 1)
      have hk := hrb k (by dsimp [k]; omega)
      change |a k| * (2 * x) ^ k ≤ 1 at hk
      rw [mul_pow] at hk
      change ‖a k * x ^ k‖ ≤ (1 / 2 : ℝ) ^ k
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx]
      rw [div_pow, le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)]
      simpa only [one_pow, mul_assoc, mul_comm, mul_left_comm] using hk
    have hgeo : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (j + (n + 1))) ((1 / 2 : ℝ) ^ n) := by
      have h := hasSum_geometric_two.mul_right ((1 / 2 : ℝ) ^ (n + 1))
      rw [show (2 : ℝ) * (1 / 2) ^ (n + 1) = (1 / 2) ^ n by rw [pow_succ]; ring] at h
      simpa only [pow_add] using h
    have ha : Summable (fun j : ℕ => a (j + (n + 1)) * x ^ (j + (n + 1))) :=
      (summable_nat_add_iff (n + 1)).2 (hs x)
    have hsplit := (hs x).sum_add_tsum_nat_add (n + 1)
    change approximation a n + (∑' j, a (j + (n + 1)) * x ^ (j + (n + 1))) = _ at hsplit
    change ‖(∑' k, a k * x ^ k) - approximation a n‖ ≤ _
    rw [← hsplit, add_sub_cancel_left]
    exact (norm_tsum_le_tsum_norm ha.norm).trans ((ha.norm.tsum_le_tsum term hgeo.summable).trans_eq hgeo.tsum_eq)
  have he : Tendsto (fun n => (∑' k, a k * (radius a n : ℝ) ^ k) - approximation a n)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) htail
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  convert hEval.sub he using 1
  · ext n
    simp
  · simp
