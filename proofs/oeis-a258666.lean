import OMAStatements.S_oeis_a258666

open Filter Topology BigOperators

namespace OMA.S_oeis_a258666_Proof

open OMA.S_oeis_a258666

private lemma descFactorial_mul_factorial_eq (n k : ℕ) (hk : k ≤ n) :
    n.descFactorial k * (n - k).factorial = n.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    rw [Nat.descFactorial_succ]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hfac : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
      conv_lhs => rw [hsub]
      rw [Nat.factorial_succ, ← hsub]
    calc (n - k) * n.descFactorial k * (n - (k + 1)).factorial
        = n.descFactorial k * ((n - k) * (n - (k + 1)).factorial) := by ring
      _ = n.descFactorial k * (n - k).factorial := by rw [← hfac]
      _ = n.factorial := ih hk'

private lemma descFactorial_le_two_pow_mul (n k j : ℕ) (hjk : j ≤ k) (hkn : k < n) :
    (2 * n + j - (k + 8)).descFactorial (k - j) ≤ 2 ^ (k - j) * (n - 1).descFactorial k := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  have h1 : ∏ i ∈ Finset.range (k - j), (2 * n + j - (k + 8) - i) ≤
      ∏ i ∈ Finset.range (k - j), (2 * (n - 1 - i)) := by
    apply Finset.prod_le_prod'
    intro i hi
    rw [Finset.mem_range] at hi
    omega
  have h2 : ∏ i ∈ Finset.range (k - j), (2 * (n - 1 - i)) =
      2 ^ (k - j) * ∏ i ∈ Finset.range (k - j), (n - 1 - i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have h3 : ∏ i ∈ Finset.range (k - j), (n - 1 - i) ≤ ∏ i ∈ Finset.range k, (n - 1 - i) := by
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · exact Finset.range_mono (Nat.sub_le k j)
    · intro i hi _
      rw [Finset.mem_range] at hi
      omega
  calc ∏ i ∈ Finset.range (k - j), (2 * n + j - (k + 8) - i)
      ≤ ∏ i ∈ Finset.range (k - j), (2 * (n - 1 - i)) := h1
    _ = 2 ^ (k - j) * ∏ i ∈ Finset.range (k - j), (n - 1 - i) := h2
    _ ≤ 2 ^ (k - j) * ∏ i ∈ Finset.range k, (n - 1 - i) := Nat.mul_le_mul_left _ h3

private lemma choose_ratio_le (n k j : ℕ) (hjk : j ≤ k) (hkn : k < n) :
    (((n - k - 1).factorial : ℝ) / ((n - 1).factorial : ℝ)) *
      (Nat.choose (2 * n + j - (k + 8)) (k - j) : ℝ) ≤
      (2 : ℝ) ^ (k - j) / ((k - j).factorial : ℝ) := by
  have hpos1 : (0 : ℝ) < ((n - 1).factorial : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < ((k - j).factorial : ℝ) := by positivity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos1 hpos2]
  have hnat : (n - k - 1).factorial * Nat.choose (2 * n + j - (k + 8)) (k - j) *
      (k - j).factorial ≤ 2 ^ (k - j) * (n - 1).factorial := by
    have hdesc : (k - j).factorial * Nat.choose (2 * n + j - (k + 8)) (k - j) =
        (2 * n + j - (k + 8)).descFactorial (k - j) :=
      (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    have hfac : (n - 1).descFactorial k * (n - 1 - k).factorial = (n - 1).factorial :=
      descFactorial_mul_factorial_eq (n - 1) k (by omega)
    have hsub : n - k - 1 = n - 1 - k := by omega
    rw [hsub]
    calc (n - 1 - k).factorial * Nat.choose (2 * n + j - (k + 8)) (k - j) * (k - j).factorial
        = (n - 1 - k).factorial * ((k - j).factorial * Nat.choose (2 * n + j - (k + 8)) (k - j)) := by ring
      _ = (n - 1 - k).factorial * (2 * n + j - (k + 8)).descFactorial (k - j) := by rw [hdesc]
      _ ≤ (n - 1 - k).factorial * (2 ^ (k - j) * (n - 1).descFactorial k) :=
          Nat.mul_le_mul_left _ (descFactorial_le_two_pow_mul n k j hjk hkn)
      _ = 2 ^ (k - j) * ((n - 1).descFactorial k * (n - 1 - k).factorial) := by ring
      _ = 2 ^ (k - j) * (n - 1).factorial := by rw [hfac]
  exact_mod_cast hnat

private noncomputable def term (n k : ℕ) : ℝ :=
  if k < n then
    (-1 : ℝ) ^ k * (((n - k - 1).factorial : ℝ) / ((n - 1).factorial : ℝ)) *
      ∑ j ∈ Finset.Icc (k + 4 - n) (min k 3),
        ((Nat.choose (6 - j) j : ℝ) * (Nat.choose (2 * n + j - (k + 8)) (k - j) : ℝ))
  else 0

private noncomputable def bound (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range 4,
    if j ≤ k then (Nat.choose (6 - j) j : ℝ) * ((2 : ℝ) ^ (k - j) / ((k - j).factorial : ℝ))
    else 0

private lemma summable_bound : Summable bound := by
  unfold bound
  refine summable_sum (fun j _ => ?_)
  rw [← summable_nat_add_iff j]
  have h : (fun m : ℕ => if j ≤ m + j then
      (Nat.choose (6 - j) j : ℝ) * ((2 : ℝ) ^ (m + j - j) / ((m + j - j).factorial : ℝ))
      else 0) = fun m : ℕ => (Nat.choose (6 - j) j : ℝ) * ((2 : ℝ) ^ m / (m.factorial : ℝ)) := by
    ext m
    simp [Nat.le_add_left]
  rw [h]
  exact (Real.summable_pow_div_factorial 2).mul_left _

private lemma norm_term_le_bound (n k : ℕ) : ‖term n k‖ ≤ bound k := by
  unfold term bound
  split_ifs with hkn
  · have hnonneg : 0 ≤ (((n - k - 1).factorial : ℝ) / ((n - 1).factorial : ℝ)) *
        ∑ j ∈ Finset.Icc (k + 4 - n) (min k 3),
          ((Nat.choose (6 - j) j : ℝ) * (Nat.choose (2 * n + j - (k + 8)) (k - j) : ℝ)) := by
      positivity
    rw [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg hnonneg, Finset.mul_sum]
    have hsub : Finset.Icc (k + 4 - n) (min k 3) ⊆ Finset.range 4 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    calc ∑ j ∈ Finset.Icc (k + 4 - n) (min k 3),
          (((n - k - 1).factorial : ℝ) / ((n - 1).factorial : ℝ)) *
            ((Nat.choose (6 - j) j : ℝ) * (Nat.choose (2 * n + j - (k + 8)) (k - j) : ℝ))
        ≤ ∑ j ∈ Finset.Icc (k + 4 - n) (min k 3),
          (if j ≤ k then (Nat.choose (6 - j) j : ℝ) * ((2 : ℝ) ^ (k - j) / ((k - j).factorial : ℝ)) else 0) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_Icc] at hj
          have hjk : j ≤ k := by omega
          rw [if_pos hjk]
          calc (((n - k - 1).factorial : ℝ) / ((n - 1).factorial : ℝ)) *
                ((Nat.choose (6 - j) j : ℝ) * (Nat.choose (2 * n + j - (k + 8)) (k - j) : ℝ))
              = (Nat.choose (6 - j) j : ℝ) *
                ((((n - k - 1).factorial : ℝ) / ((n - 1).factorial : ℝ)) *
                  (Nat.choose (2 * n + j - (k + 8)) (k - j) : ℝ)) := by ring
            _ ≤ (Nat.choose (6 - j) j : ℝ) * ((2 : ℝ) ^ (k - j) / ((k - j).factorial : ℝ)) := by
                apply mul_le_mul_of_nonneg_left (choose_ratio_le n k j hjk hkn)
                positivity
      _ ≤ ∑ j ∈ Finset.range 4,
          (if j ≤ k then (Nat.choose (6 - j) j : ℝ) * ((2 : ℝ) ^ (k - j) / ((k - j).factorial : ℝ)) else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro j _ _
          split_ifs <;> positivity
  · rw [norm_zero]
    apply Finset.sum_nonneg
    intro j _
    split_ifs <;> positivity

private lemma tendsto_descFactorial_div_pow (k : ℕ) :
    Tendsto (fun n : ℕ => ((n - 1).descFactorial k : ℝ) / (n : ℝ) ^ k) atTop (nhds 1) := by
  have heq : (fun n : ℕ => ((n - 1).descFactorial k : ℝ) / (n : ℝ) ^ k) =
      fun n : ℕ => ∏ i ∈ Finset.range k, (((n - 1 - i : ℕ) : ℝ) / (n : ℝ)) := by
    ext n
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_range]
  rw [heq]
  have h1 : (1 : ℝ) = ∏ _i ∈ Finset.range k, (1 : ℝ) := by simp
  rw [h1]
  refine tendsto_finset_prod (Finset.range k) (fun i _ => ?_)
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) - ((1 + i : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 + i + 1)] with n hn
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((n - 1 - i : ℕ) : ℝ) = (n : ℝ) - ((1 + i : ℕ) : ℝ) := by
    have hle : 1 + i ≤ n := by omega
    have hsub : n - 1 - i = n - (1 + i) := by omega
    rw [hsub, Nat.cast_sub hle]
  rw [hcast, sub_div, div_self hnpos]

private lemma tendsto_num_descFactorial_div_pow (k j : ℕ) :
    Tendsto (fun n : ℕ => ((2 * n + j - (k + 8)).descFactorial (k - j) : ℝ) / (n : ℝ) ^ (k - j))
      atTop (nhds ((2 : ℝ) ^ (k - j))) := by
  have heq : (fun n : ℕ => ((2 * n + j - (k + 8)).descFactorial (k - j) : ℝ) / (n : ℝ) ^ (k - j)) =
      fun n : ℕ => ∏ i ∈ Finset.range (k - j), (((2 * n + j - (k + 8) - i : ℕ) : ℝ) / (n : ℝ)) := by
    ext n
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_range]
  rw [heq]
  have h2 : (2 : ℝ) ^ (k - j) = ∏ _i ∈ Finset.range (k - j), (2 : ℝ) := by simp
  rw [h2]
  refine tendsto_finset_prod (Finset.range (k - j)) (fun i _ => ?_)
  have hlim : Tendsto (fun n : ℕ => (2 : ℝ) + ((j : ℝ) - ((k + 8 + i : ℕ) : ℝ)) / (n : ℝ))
      atTop (nhds (2 + 0)) := by
    refine tendsto_const_nhds.add ?_
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 8 + i + 1)] with n hn
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((2 * n + j - (k + 8) - i : ℕ) : ℝ) =
      2 * (n : ℝ) + (j : ℝ) - ((k + 8 + i : ℕ) : ℝ) := by
    have hle : k + 8 + i ≤ 2 * n + j := by omega
    have hsub : 2 * n + j - (k + 8) - i = (2 * n + j) - (k + 8 + i) := by omega
    rw [hsub, Nat.cast_sub hle]
    push_cast
    ring
  rw [hcast]
  field_simp [hnpos]
  ring

private lemma tendsto_choose_ratio (k j : ℕ) (hjk : j ≤ k) :
    Tendsto (fun n : ℕ => (((n - k - 1).factorial : ℝ) / ((n - 1).factorial : ℝ)) *
      (Nat.choose (2 * n + j - (k + 8)) (k - j) : ℝ))
      atTop (nhds (if j = 0 then (2 : ℝ) ^ k / (k.factorial : ℝ) else 0)) := by
  have hpow : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ j) atTop (nhds (if j = 0 then 1 else 0)) := by
    cases j with
    | zero => simp [tendsto_const_nhds]
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hnp : Tendsto (fun n : ℕ => (n : ℝ) ^ (j + 1)) atTop atTop :=
        (tendsto_pow_atTop (Nat.succ_ne_zero j)).comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hnp
  have hlim : Tendsto (fun n : ℕ =>
      ((1 : ℝ) / (n : ℝ) ^ j) *
      ((((2 * n + j - (k + 8)).descFactorial (k - j) : ℝ) / (n : ℝ) ^ (k - j)) /
        (((n - 1).descFactorial k : ℝ) / (n : ℝ) ^ k)) / ((k - j).factorial : ℝ))
      atTop (nhds ((if j = 0 then (1 : ℝ) else 0) * (((2 : ℝ) ^ (k - j)) / 1) / ((k - j).factorial : ℝ))) := by
    refine ((hpow.mul ((tendsto_num_descFactorial_div_pow k j).div
      (tendsto_descFactorial_div_pow k) one_ne_zero)).div_const _)
  have htarget : (if j = 0 then (1 : ℝ) else 0) * (((2 : ℝ) ^ (k - j)) / 1) / ((k - j).factorial : ℝ) =
      if j = 0 then (2 : ℝ) ^ k / (k.factorial : ℝ) else 0 := by
    split_ifs with hj
    · subst hj; simp
    · simp
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdesc_pos : ((n - 1).descFactorial k : ℝ) ≠ 0 := by
    have : 0 < (n - 1).descFactorial k := Nat.descFactorial_pos.mpr (by omega)
    exact_mod_cast this.ne'
  have hfac_eq : (((n - 1).descFactorial k : ℝ) * ((n - k - 1).factorial : ℝ)) =
      ((n - 1).factorial : ℝ) := by
    have h := descFactorial_mul_factorial_eq (n - 1) k (by omega)
    have hsub : n - k - 1 = n - 1 - k := by omega
    rw [hsub]
    exact_mod_cast h
  have hchoose_eq : (((k - j).factorial : ℝ) * (Nat.choose (2 * n + j - (k + 8)) (k - j) : ℝ)) =
      ((2 * n + j - (k + 8)).descFactorial (k - j) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
  have hpow_eq : (n : ℝ) ^ j * (n : ℝ) ^ (k - j) = (n : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_cancel' hjk]
  have hkj_pos : ((k - j).factorial : ℝ) ≠ 0 := by positivity
  rw [← hfac_eq, ← hchoose_eq]
  have hsub_pos : ((n - k - 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hnpos, hdesc_pos, hkj_pos, hsub_pos]
  rw [← hpow_eq]
  ring

private lemma tendsto_term (k : ℕ) :
    Tendsto (fun n : ℕ => term n k) atTop (nhds ((-2 : ℝ) ^ k / (k.factorial : ℝ))) := by
  have hsum : Tendsto (fun n : ℕ =>
      (-1 : ℝ) ^ k * ∑ j ∈ Finset.range (min k 3 + 1),
        (Nat.choose (6 - j) j : ℝ) *
          ((((n - k - 1).factorial : ℝ) / ((n - 1).factorial : ℝ)) *
            (Nat.choose (2 * n + j - (k + 8)) (k - j) : ℝ)))
      atTop
      (nhds ((-1 : ℝ) ^ k * ∑ j ∈ Finset.range (min k 3 + 1),
        (Nat.choose (6 - j) j : ℝ) * (if j = 0 then (2 : ℝ) ^ k / (k.factorial : ℝ) else 0))) := by
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ (fun j hj => ?_))
    rw [Finset.mem_range] at hj
    exact tendsto_const_nhds.mul (tendsto_choose_ratio k j (by omega))
  have hval : (-1 : ℝ) ^ k * ∑ j ∈ Finset.range (min k 3 + 1),
      (Nat.choose (6 - j) j : ℝ) * (if j = 0 then (2 : ℝ) ^ k / (k.factorial : ℝ) else 0) =
      (-2 : ℝ) ^ k / (k.factorial : ℝ) := by
    have h0 : 0 ∈ Finset.range (min k 3 + 1) := by simp
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, ↓reduceIte, one_mul]
      rw [← mul_div_assoc, ← mul_pow]
      norm_num
    · intro j _ hj
      simp [hj]
    · intro habs
      exact absurd h0 habs
  rw [hval] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 5)] with n hn
  unfold term
  rw [if_pos (by omega)]
  have hIcc : Finset.Icc (k + 4 - n) (min k 3) = Finset.range (min k 3 + 1) := by
    have h0 : k + 4 - n = 0 := by omega
    rw [h0]
    ext j
    simp
  rw [hIcc, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma tendsto_a_div_factorial :
    Tendsto (fun n : ℕ => (a n : ℝ) / ((n - 1).factorial : ℝ)) atTop (nhds (Real.exp (-2))) := by
  have htsum : Tendsto (fun n : ℕ => ∑' k : ℕ, term n k) atTop
      (nhds (∑' k : ℕ, (-2 : ℝ) ^ k / (k.factorial : ℝ))) :=
    tendsto_tsum_of_dominated_convergence summable_bound tendsto_term
      (Eventually.of_forall norm_term_le_bound)
  have hexp : (∑' k : ℕ, (-2 : ℝ) ^ k / (k.factorial : ℝ)) = Real.exp (-2) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp] at htsum
  refine htsum.congr' ?_
  filter_upwards [eventually_ge_atTop 5] with n hn
  have hsum : (∑' k : ℕ, term n k) = ∑ k ∈ Finset.range n, term n k := by
    refine tsum_eq_sum (fun k hk => ?_)
    rw [Finset.mem_range, not_lt] at hk
    unfold term
    rw [if_neg (not_lt.mpr hk)]
  rw [hsum]
  unfold a
  rw [if_neg (by omega)]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  unfold term
  rw [if_pos hk]
  ring

private lemma two_pow_pred_le_factorial (k : ℕ) (hk : 1 ≤ k) : 2 ^ (k - 1) ≤ k.factorial := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have h := ih hk1
      simp only [Nat.add_sub_cancel] at h ⊢
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul (by omega) h

private lemma tendsto_asym_tail :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 (n - 1),
      (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ)))
      atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ (show Tendsto (fun n : ℕ => (2 : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (nhds 0) from ?_)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 0 < n - 1 := by omega
      exact_mod_cast this
    calc ‖∑ k ∈ Finset.Icc 1 (n - 1),
            (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ))‖
        ≤ ∑ k ∈ Finset.Icc 1 (n - 1),
            ‖(-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 (n - 1),
            ((1 / 2 : ℝ) ^ (k - 1)) / ((n - 1 : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Icc] at hk
          rw [norm_div, norm_pow, norm_neg, norm_one, one_pow]
          have hdesc_ge : n - 1 ≤ (n - 1).descFactorial k := by
            rw [Nat.descFactorial_eq_prod_range]
            have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
            have hle := Finset.single_le_prod' (f := fun i => n - 1 - i)
              (fun i hi => by rw [Finset.mem_range] at hi; omega) h0
            simpa using hle
          have hfac_ge : (2 : ℝ) ^ (k - 1) ≤ (k.factorial : ℝ) :=
            by exact_mod_cast two_pow_pred_le_factorial k hk.1
          have hdesc_ge' : ((n - 1 : ℕ) : ℝ) ≤ ((n - 1).descFactorial k : ℝ) :=
            by exact_mod_cast hdesc_ge
          have hden_pos : (0 : ℝ) < (k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ) := by
            have : 0 < (n - 1).descFactorial k := lt_of_lt_of_le (by omega) hdesc_ge
            positivity
          rw [Real.norm_of_nonneg hden_pos.le, one_div_pow, div_div]
          rw [div_le_div_iff₀ hden_pos (by positivity)]
          calc 1 * ((2 : ℝ) ^ (k - 1) * ((n - 1 : ℕ) : ℝ))
              = (2 : ℝ) ^ (k - 1) * ((n - 1 : ℕ) : ℝ) := one_mul _
            _ ≤ (k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ) :=
                mul_le_mul hfac_ge hdesc_ge' hnm1.le (by positivity)
            _ = 1 * ((k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ)) := (one_mul _).symm
      _ = (∑ k ∈ Finset.Icc 1 (n - 1), (1 / 2 : ℝ) ^ (k - 1)) / ((n - 1 : ℕ) : ℝ) := by
          rw [Finset.sum_div]
      _ ≤ 2 / ((n - 1 : ℕ) : ℝ) := by
          apply div_le_div_of_nonneg_right _ hnm1.le
          have hshift : ∑ k ∈ Finset.Icc 1 (n - 1), (1 / 2 : ℝ) ^ (k - 1) =
              ∑ j ∈ Finset.range (n - 1), (1 / 2 : ℝ) ^ j := by
            refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
            · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k _; rfl
          rw [hshift, geom_sum_eq (by norm_num)]
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n - 1) := by positivity
          have hgeom : ((1 / 2 : ℝ) ^ (n - 1) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (n - 1) := by ring
          linarith
  · have hsub : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_natCast_atTop_atTop.comp ?_
      exact tendsto_atTop_atTop.mpr (fun b => ⟨b + 1, fun n hn => by omega⟩)
    exact tendsto_const_nhds.div_atTop hsub

private lemma tendsto_asym_div_target :
    Tendsto (fun n : ℕ => asym n / (Real.exp (-2) * ((n - 1).factorial : ℝ))) atTop (nhds 1) := by
  have hfrac : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 2)) atTop (nhds 1) := by
    have h : Tendsto (fun n : ℕ => (1 : ℝ) / (1 - 2 / (n : ℝ))) atTop (nhds (1 / (1 - 0))) := by
      refine tendsto_const_nhds.div (tendsto_const_nhds.sub ?_) (by norm_num)
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [sub_zero, div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2 : (n : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp [hnpos, hn2]
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) - 2)) *
      (1 + ∑ k ∈ Finset.Icc 1 (n - 1),
        (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ))))
      atTop (nhds (1 * (1 + 0))) :=
    hfrac.mul (tendsto_const_nhds.add tendsto_asym_tail)
  rw [add_zero, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  unfold asym
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    have h : n.factorial = n * (n - 1).factorial := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    exact_mod_cast h
  have hexp : Real.exp (-2) ≠ 0 := Real.exp_ne_zero _
  have hfm : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  rw [hfac]
  field_simp [hexp, hfm]

end OMA.S_oeis_a258666_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a258666.main := by
  have h1 : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (OMA.S_oeis_a258666.a n : ℝ))
      (fun n : ℕ => Real.exp (-2) * ((n - 1).factorial : ℝ)) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one]
    · have h := OMA.S_oeis_a258666_Proof.tendsto_a_div_factorial.div_const (Real.exp (-2))
      rw [div_self (Real.exp_ne_zero _)] at h
      refine h.congr (fun n => ?_)
      simp only [Pi.div_apply]
      rw [div_mul_eq_div_div, div_right_comm]
    · refine Filter.Eventually.of_forall (fun n => ?_)
      have hne : Real.exp (-2) * ((n - 1).factorial : ℝ) ≠ 0 :=
        mul_ne_zero (Real.exp_ne_zero _) (by positivity)
      exact fun h => absurd h hne
  have h2 : Asymptotics.IsEquivalent Filter.atTop
      OMA.S_oeis_a258666.asym
      (fun n : ℕ => Real.exp (-2) * ((n - 1).factorial : ℝ)) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one]
    · exact OMA.S_oeis_a258666_Proof.tendsto_asym_div_target
    · refine Filter.Eventually.of_forall (fun n => ?_)
      have hne : Real.exp (-2) * ((n - 1).factorial : ℝ) ≠ 0 :=
        mul_ne_zero (Real.exp_ne_zero _) (by positivity)
      exact fun h => absurd h hne
  exact h1.trans h2.symm
