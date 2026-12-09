import OMAStatements.S_mo_53067

open Filter Topology

noncomputable def hh (s : ℝ) (k : ℕ) : ℝ := Real.log (((k : ℝ) + 1) / ((k : ℝ) + 1 + s))

noncomputable def aa (s : ℝ) (k : ℕ) : ℝ := s / (((k : ℝ) + 1) * ((k : ℝ) + 1 + s))

lemma aa_nonneg {s : ℝ} (hs : 0 < s) (k : ℕ) : 0 ≤ aa s k := by
  unfold aa
  positivity

lemma hh_diff {s : ℝ} (hs : 0 < s) (k : ℕ) :
    hh s (k + 1) - hh s k
      = Real.log (((k : ℝ) + 2) * ((k : ℝ) + 1 + s) / (((k : ℝ) + 1) * ((k : ℝ) + 2 + s))) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold hh
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  push_cast
  field_simp
  ring

lemma diff_le {s : ℝ} (hs : 0 < s) (k : ℕ) : hh s (k + 1) - hh s k ≤ aa s k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [hh_diff hs]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  have e : ((k : ℝ) + 2) * ((k : ℝ) + 1 + s) / (((k : ℝ) + 1) * ((k : ℝ) + 2 + s)) - 1
      = s / (((k : ℝ) + 1) * ((k : ℝ) + 2 + s)) := by
    field_simp
    ring
  rw [e]
  unfold aa
  apply div_le_div_of_nonneg_left hs.le (by positivity)
  nlinarith

lemma le_diff {s : ℝ} (hs : 0 < s) (k : ℕ) : aa s (k + 1) ≤ hh s (k + 1) - hh s k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [hh_diff hs]
  set A := ((k : ℝ) + 2) * ((k : ℝ) + 1 + s) / (((k : ℝ) + 1) * ((k : ℝ) + 2 + s)) with hA
  have hApos : 0 < A := by rw [hA]; positivity
  have h1 : Real.log A⁻¹ ≤ A⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hApos)
  rw [Real.log_inv] at h1
  have e : 1 - A⁻¹ = s / (((k : ℝ) + 2) * ((k : ℝ) + 1 + s)) := by
    rw [hA]
    field_simp
    ring
  have h2 : aa s (k + 1) ≤ s / (((k : ℝ) + 2) * ((k : ℝ) + 1 + s)) := by
    unfold aa
    push_cast
    have : ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 := by ring
    rw [this]
    apply div_le_div_of_nonneg_left hs.le (by positivity)
    nlinarith
  linarith

lemma hh_zero (s : ℝ) : hh s 0 = -Real.log (1 + s) := by
  unfold hh
  simp only [Nat.cast_zero, zero_add]
  rw [one_div, Real.log_inv]

lemma hh_nonpos {s : ℝ} (hs : 0 < s) (k : ℕ) : hh s k ≤ 0 := by
  unfold hh
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  apply Real.log_nonpos (by positivity)
  rw [div_le_one (by positivity)]
  linarith

lemma sum_lower {s : ℝ} (hs : 0 < s) (N : ℕ) :
    hh s N - hh s 0 ≤ ∑ k ∈ Finset.range N, aa s k := by
  rw [← Finset.sum_range_sub (fun k => hh s k) N]
  exact Finset.sum_le_sum (fun k _ => diff_le hs k)

lemma sum_upper {s : ℝ} (hs : 0 < s) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), aa s k ≤ 1 + Real.log (1 + s) := by
  rw [Finset.sum_range_succ']
  have h1 : ∑ k ∈ Finset.range N, aa s (k + 1) ≤ hh s N - hh s 0 := by
    rw [← Finset.sum_range_sub (fun k => hh s k) N]
    exact Finset.sum_le_sum (fun k _ => le_diff hs k)
  have h2 : aa s 0 ≤ 1 := by
    unfold aa
    simp only [Nat.cast_zero, zero_add]
    rw [div_le_one (by positivity)]
    linarith
  have h3 := hh_nonpos hs N
  rw [hh_zero s] at h1
  linarith

lemma aa_summable {s : ℝ} (hs : 0 < s) : Summable (aa s) := by
  apply summable_of_sum_range_le (c := 1 + Real.log (1 + s)) (aa_nonneg hs)
  intro N
  have h := sum_upper hs N
  have : ∑ k ∈ Finset.range N, aa s k ≤ ∑ k ∈ Finset.range (N + 1), aa s k := by
    rw [Finset.sum_range_succ]
    linarith [aa_nonneg hs N]
  linarith

lemma aa_tsum_le {s : ℝ} (hs : 0 < s) : ∑' k, aa s k ≤ 1 + Real.log (1 + s) := by
  apply Real.tsum_le_of_sum_range_le (aa_nonneg hs)
  intro N
  have h := sum_upper hs N
  have : ∑ k ∈ Finset.range N, aa s k ≤ ∑ k ∈ Finset.range (N + 1), aa s k := by
    rw [Finset.sum_range_succ]
    linarith [aa_nonneg hs N]
  linarith

lemma le_aa_tsum {s : ℝ} (hs : 0 < s) : Real.log (1 + s) ≤ ∑' k, aa s k := by
  have hlim : Tendsto (fun N : ℕ => Real.log (1 + s) - s * (1 / ((N : ℝ) + 1))) atTop
      (𝓝 (Real.log (1 + s))) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s
    have h2 := (tendsto_const_nhds (x := Real.log (1 + s))).sub this
    simpa using h2
  refine le_of_tendsto' hlim (fun N => ?_)
  have h1 := sum_lower hs N
  have h2 : ∑ k ∈ Finset.range N, aa s k ≤ ∑' k, aa s k :=
    (aa_summable hs).sum_le_tsum _ (fun i _ => aa_nonneg hs i)
  have h3 : -hh s N ≤ s * (1 / ((N : ℝ) + 1)) := by
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    unfold hh
    have : -Real.log (((N : ℝ) + 1) / ((N : ℝ) + 1 + s))
        = Real.log (((N : ℝ) + 1 + s) / ((N : ℝ) + 1)) := by
      rw [← Real.log_inv, inv_div]
    rw [this]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    apply le_of_eq
    field_simp
    ring
  rw [hh_zero s] at h1
  linarith

lemma ratio_tendsto : Tendsto (fun s : ℝ => (∑' k, aa s k) / Real.log s) atTop (𝓝 1) := by
  have hup : Tendsto (fun s : ℝ => 1 + (1 + 1 / s) / Real.log s) atTop (𝓝 1) := by
    have h1 : Tendsto (fun s : ℝ => 1 + 1 / s) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ)) : Tendsto (fun s : ℝ => 1 / s) atTop _)
      simpa using this
    have h2 := h1.div_atTop Real.tendsto_log_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    have hs0 : 0 < s := by linarith
    have hl : 0 < Real.log s := Real.log_pos hs
    rw [le_div_iff₀ hl]
    have h1 : Real.log s ≤ Real.log (1 + s) := Real.log_le_log hs0 (by linarith)
    linarith [le_aa_tsum hs0]
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    have hs0 : 0 < s := by linarith
    have hl : 0 < Real.log s := Real.log_pos hs
    rw [div_le_iff₀ hl]
    have h1 : Real.log (1 + s) ≤ Real.log s + 1 / s := by
      have : Real.log (1 + s) = Real.log s + Real.log (1 + 1 / s) := by
        rw [← Real.log_mul hs0.ne' (by positivity)]
        congr 1
        field_simp
        ring
      rw [this]
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / s by positivity)
      linarith
    have h2 := aa_tsum_le hs0
    have : (1 + (1 + 1 / s) / Real.log s) * Real.log s = Real.log s + (1 + 1 / s) := by
      field_simp
    rw [this]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_53067.main := by
  intro c hc
  refine ⟨fun i => (i : ℝ) + 1, fun _ => c, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  · intro i
    positivity
  · intro _
    exact hc
  · intro s hs
    have hterm : ∀ i : ℕ, c * (1 / (s + ((i : ℝ) + 1)) - 1 / ((i : ℝ) + 1))
        = (-c) * aa s i := by
      intro i
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      unfold aa
      field_simp
      ring
    simp_rw [hterm]
    exact (aa_summable hs).mul_left (-c)
  · have hterm : ∀ s : ℝ, 0 < s → (∑' i : ℕ, c * (1 / (s + ((i : ℝ) + 1)) - 1 / ((i : ℝ) + 1)))
        = (-c) * ∑' k, aa s k := by
      intro s hs
      rw [← tsum_mul_left]
      apply tsum_congr
      intro i
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      unfold aa
      field_simp
      ring
    have h := ratio_tendsto.const_mul (-c)
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [hterm s hs]
    ring
