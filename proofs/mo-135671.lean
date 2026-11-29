import OMAStatements.S_mo_135671

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_mo_135671 Filter

private lemma weierstrass_prod (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => (hfs i hi).1
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 : (1 - f a) * (1 - ∑ i ∈ s, f i) ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

private lemma geom_Ico_sum (q : ℝ) (N m : ℕ) :
    (1 - q) * ∑ j ∈ Finset.Ico N (N + m), q ^ (j + 1) = q ^ (N + 1) - q ^ (N + m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmem : N + m ∉ Finset.Ico N (N + m) := by simp
    have hset : Finset.Ico N (N + (m + 1)) = insert (N + m) (Finset.Ico N (N + m)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert hmem, mul_add, ih]
    ring

private lemma poch_real_eq (q : ℝ) (n : ℕ) :
    poch (q : ℂ) q n = ((∏ j ∈ Finset.range n, (1 - q ^ (j + 1)) : ℝ) : ℂ) := by
  simp only [poch, Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

private lemma real_poch_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < ∏ j ∈ Finset.range n, (1 - q ^ (j + 1)) := by
  refine Finset.prod_pos fun j _ => ?_
  have : q ^ (j + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero j)
  linarith

private lemma real_poch_le_one (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 - q ^ (j + 1)) ≤ 1 := by
  refine Finset.prod_le_one (fun j _ => ?_) (fun j _ => ?_)
  · have : q ^ (j + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero j)
    linarith
  · have : 0 ≤ q ^ (j + 1) := pow_nonneg hq0.le _
    linarith

private lemma real_poch_pos_lower_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ ∏ j ∈ Finset.range n, (1 - q ^ (j + 1)) := by
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have hpos : (0 : ℝ) < (1 - q) / 2 := by linarith
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
  set P_N := ∏ j ∈ Finset.range N, (1 - q ^ (j + 1))
  have hPN_pos : 0 < P_N := real_poch_pos q hq0 hq1 N
  refine ⟨P_N / 2, by linarith, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have hsplit : Finset.range N = Finset.range n ∪ Finset.Ico n N := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range n) (Finset.Ico n N) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    have hPN_le : P_N ≤ ∏ j ∈ Finset.range n, (1 - q ^ (j + 1)) := by
      change ∏ j ∈ Finset.range N, (1 - q ^ (j + 1)) ≤ _
      rw [hsplit, Finset.prod_union hdisj]
      have htail : ∏ j ∈ Finset.Ico n N, (1 - q ^ (j + 1)) ≤ 1 :=
        Finset.prod_le_one
          (fun j _ => by have : q ^ (j + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero j); linarith)
          (fun j _ => by have : 0 ≤ q ^ (j + 1) := pow_nonneg hq0.le (j + 1); linarith)
      have hhead : 0 ≤ ∏ j ∈ Finset.range n, (1 - q ^ (j + 1)) :=
        (real_poch_pos q hq0 hq1 n).le
      nlinarith
    linarith
  · have hNn : N ≤ n := le_of_not_ge hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNn
    have hsplit : Finset.range (N + m) = Finset.range N ∪ Finset.Ico N (N + m) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range N) (Finset.Ico N (N + m)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    rw [hsplit, Finset.prod_union hdisj]
    have hweier : 1 - ∑ j ∈ Finset.Ico N (N + m), q ^ (j + 1) ≤
        ∏ j ∈ Finset.Ico N (N + m), (1 - q ^ (j + 1)) := by
      refine weierstrass_prod _ _ fun j _ => ?_
      exact ⟨pow_nonneg hq0.le _, (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero j)).le⟩
    have hgeom := geom_Ico_sum q N m
    have hqN1 : q ^ (N + 1) ≤ q ^ N := by
      rw [pow_succ]
      nlinarith [pow_nonneg hq0.le N]
    have hsum_le : ∑ j ∈ Finset.Ico N (N + m), q ^ (j + 1) ≤ 1 / 2 := by
      have h1 : (1 - q) * ∑ j ∈ Finset.Ico N (N + m), q ^ (j + 1) ≤ (1 - q) * (1 / 2) := by
        have hnn : 0 ≤ q ^ (N + m + 1) := pow_nonneg hq0.le _
        linarith
      nlinarith
    have htail_ge : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.Ico N (N + m), (1 - q ^ (j + 1)) := by
      linarith
    have : P_N * (1 / 2) ≤ P_N * ∏ j ∈ Finset.Ico N (N + m), (1 - q ^ (j + 1)) :=
      mul_le_mul_of_nonneg_left htail_ge hPN_pos.le
    linarith

private lemma phi21_eq_tsum (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    phi21 (q : ℂ) (q : ℂ) 0 q z = ∑' n : ℕ, z ^ n * poch (q : ℂ) q n := by
  unfold phi21
  congr 1
  ext n
  have hpoch0 : poch 0 q n = 1 := by
    simp [poch]
  have hpochq_ne : poch (q : ℂ) q n ≠ 0 := by
    rw [poch_real_eq]
    exact Complex.ofReal_ne_zero.mpr (real_poch_pos q hq0 hq1 n).ne'
  rw [hpoch0, one_mul, mul_div_cancel_right₀ _ hpochq_ne, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_135671.main := by
  intro q hq0 hq1 t
  set z : ℂ := t * (q : ℂ)
  rw [phi21_eq_tsum q hq0 hq1 z]
  have hiff : HasSum (fun n : ℕ => z ^ n * poch (q : ℂ) q n)
      (∑' n : ℕ, z ^ n * poch (q : ℂ) q n) ↔
      Summable (fun n : ℕ => z ^ n * poch (q : ℂ) q n) :=
    ⟨HasSum.summable, Summable.hasSum⟩
  rw [hiff]
  constructor
  · intro hs
    by_contra hlt
    have hge : 1 ≤ ‖z‖ := le_of_not_gt hlt
    obtain ⟨c, hc0, hclb⟩ := real_poch_pos_lower_bound q hq0 hq1
    have htend : Tendsto (fun n : ℕ => ‖z ^ n * poch (q : ℂ) q n‖) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hs.tendsto_atTop_zero
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hc0)).exists
    have hnorm : ‖z ^ n * poch (q : ℂ) q n‖ =
        ‖z‖ ^ n * ∏ j ∈ Finset.range n, (1 - q ^ (j + 1)) := by
      rw [norm_mul, norm_pow, poch_real_eq, Complex.norm_real,
        Real.norm_of_nonneg (real_poch_pos q hq0 hq1 n).le]
    have hzn : 1 ≤ ‖z‖ ^ n := one_le_pow₀ hge
    have hPn := hclb n
    have hge_c : c ≤ ‖z ^ n * poch (q : ℂ) q n‖ := by
      rw [hnorm]
      nlinarith
    linarith
  · intro hz
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) fun n => ?_
    rw [norm_mul, norm_pow, poch_real_eq, Complex.norm_real,
      Real.norm_of_nonneg (real_poch_pos q hq0 hq1 n).le]
    have hle := real_poch_le_one q hq0 hq1 n
    have hnn : 0 ≤ ‖z‖ ^ n := pow_nonneg (norm_nonneg z) n
    nlinarith
