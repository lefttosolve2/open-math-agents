import OMAStatements.S_mo_455929

open Filter Set Topology

private noncomputable def c (n : ℕ) : ℝ := n / ((n : ℝ) + 1)
private noncomputable def clip (n : ℕ) (x : ℝ) := min (max x 0) (n : ℝ)
private noncomputable def drift (n : ℕ) (x : ℝ) := c n * (1 + clip n x)^2
private noncomputable def path (n : ℕ) (t : ℝ) := (1 - c n * t)⁻¹ - 1

private lemma clip_bounds (n : ℕ) (x : ℝ) : 0 ≤ clip n x ∧ clip n x ≤ n :=
  ⟨le_min (le_max_right ..) (Nat.cast_nonneg _), min_le_right ..⟩

private lemma drift_lip (n : ℕ) : ∃ K, LipschitzWith K (drift n) := by
  have hc : 0 ≤ c n := by unfold c; positivity
  refine ⟨⟨c n * (2 + 2 * n), by positivity⟩, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x y
  simp only [Real.dist_eq, drift]
  have hxy : |clip n x - clip n y| ≤ |x-y| := by
    apply (abs_min_sub_min_le_max ..).trans
    simpa using (abs_max_sub_max_le_max x 0 y 0)
  obtain ⟨hx, hx'⟩ := clip_bounds n x
  obtain ⟨hy, hy'⟩ := clip_bounds n y
  rw [show c n * (1 + clip n x)^2 - c n * (1 + clip n y)^2 =
    c n * (2 + clip n x + clip n y) * (clip n x - clip n y) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ c n * (2 + clip n x + clip n y))]
  apply mul_le_mul _ hxy (abs_nonneg _) (NNReal.coe_nonneg _)
  change c n * _ ≤ c n * _
  exact mul_le_mul_of_nonneg_left (by linarith) hc

private lemma endpoint (n : ℕ) : path n 1 = n := by
  unfold path c
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [mul_one, show 1 - (n : ℝ) / (n + 1) = 1 / (n + 1) by field_simp; ring]
  simp

private lemma trajectory (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (path n) (drift n (path n t)) t := by
  have hc : 0 ≤ c n := by unfold c; positivity
  have hc' : c n < 1 := by unfold c; apply (div_lt_one (by positivity)).2; linarith
  have hct := mul_le_mul_of_nonneg_left ht.2 hc
  have hd : 0 < 1 - c n * t := by linarith
  have hp : 0 ≤ path n t := by
    unfold path
    rw [sub_nonneg, le_inv_comm₀ (by norm_num) hd]
    simp
    exact mul_nonneg hc ht.1
  have hp' : path n t ≤ n := by
    rw [← endpoint n]
    unfold path
    gcongr
    linarith
  have hclip : clip n (path n t) = path n t := by
    simp [clip, max_eq_left hp, min_eq_left hp']
  have h := (((hasDerivAt_const t (1 : ℝ)).sub
    ((hasDerivAt_id t).const_mul (c n))).inv hd.ne').sub_const 1
  apply h.congr_deriv
  change -(0 - c n * 1) / (1 - c n * t)^2 = drift n (path n t)
  rw [drift, hclip, path]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_455929.main := by
  refine ⟨fun x => (1 + max x 0)^2, drift, path, drift_lip, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨B, hB⟩ := hK.bddAbove
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max (max B 0) ((1 + max B 0)^2 / ε))
    filter_upwards [eventually_ge_atTop N] with n hn
    intro x hx
    have hbound : max x 0 ≤ max B 0 := max_le_max_right 0 (hB hx)
    have hlarge : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hclip : clip n x = max x 0 := min_eq_left (by
      exact hbound.trans ((le_max_left ..).trans (hN.le.trans hlarge)))
    have hεn : (1 + max B 0)^2 < ε * ((n : ℝ) + 1) := by
      have hh := (div_lt_iff₀ hε).mp ((le_max_right ..).trans_lt (hN.trans_le hlarge))
      linarith
    have hx2 : (1 + max x 0)^2 ≤ (1 + max B 0)^2 := by gcongr
    have hd : (0 : ℝ) < n + 1 := by positivity
    simp only [Real.dist_eq, drift, hclip, c]
    rw [show (1 + max x 0)^2 - (n : ℝ) / (n + 1) * (1 + max x 0)^2 =
      (1 + max x 0)^2 / (n + 1) by field_simp; ring, abs_of_nonneg (by positivity)]
    exact (div_lt_iff₀ hd).2 (hx2.trans_lt hεn)
  · intro n
    exact ⟨by simp [path], fun t ht => (trajectory n t ht).hasDerivWithinAt⟩
  · rintro ⟨y, hy⟩
    simp only [endpoint] at hy
    have hlt := hy.eventually (gt_mem_nhds (show y < y + 1 by linarith))
    obtain ⟨N, hN⟩ := exists_nat_gt (y + 1)
    obtain ⟨n, hn, hn'⟩ := (hlt.and (eventually_ge_atTop N)).exists
    exact (not_lt_of_ge (hN.le.trans (by exact_mod_cast hn'))) hn

