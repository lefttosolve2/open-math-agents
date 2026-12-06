import OMAStatements.S_arxiv_2008_13149

/-!
# Proof of arxiv-2008.13149

Proves the complex trace identity for `q = exp(πi / 2ⁿ)` from Benson--Etingof:
1. When `z ^ 2 ≠ 1`, `(1 - z ^ 2) * ∑ j < 2^(n-1), z ^ (2 * j) = 1 - z ^ (2^n)` by `geom_sum_eq`.
2. For each `u` with `u ^ (2^n) = -1` and `z ^ (2^n) ≠ -1`, multiplying the `u`-term by
   `(1 - z ^ 2)` yields `(1 + z ^ (2^n)) / (1 - u * z) + u⁻¹ * z * (1 + z ^ (2^n)) / (1 - u⁻¹ * z)`,
   whose geometric expansions cancel over `k < 2^(n-1)` for all intermediate powers `1 ≤ m < 2^n`,
   leaving `2^(n-1) * (1 - z ^ (2^n))`.
3. Continuity at `z` along `w m = z + 1 / (m + 1)` extends equality across `z = ±1`.
-/

namespace OMA.P_arxiv_2008_13149

open Filter Finset Topology

private lemma exp_pi_div_pow_two_ne_one {n m : ℕ} (hm0 : 1 ≤ m) (hm : m < 2 ^ n) :
    Complex.exp (Real.pi * Complex.I / 2 ^ n) ^ (2 * m) ≠ 1 := by
  intro h
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hpow_ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hmul : (((2 * m : ℕ) : ℂ) / (2 : ℂ) ^ n) * (Real.pi * Complex.I) =
      (2 * (k : ℂ)) * (Real.pi * Complex.I) := by
    calc
      (((2 * m : ℕ) : ℂ) / (2 : ℂ) ^ n) * (Real.pi * Complex.I)
        = ((2 * m : ℕ) : ℂ) * (Real.pi * Complex.I / 2 ^ n) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = (2 * (k : ℂ)) * (Real.pi * Complex.I) := by ring
  have hdiv := mul_right_cancel₀ (mul_ne_zero hpi hI) hmul
  have hreal : ((2 * m : ℕ) : ℂ) = ((2 * k * (2 ^ n : ℕ) : ℤ) : ℂ) := by
    push_cast
    calc
      2 * (m : ℂ) = (((2 * m : ℕ) : ℂ) / (2 : ℂ) ^ n) * (2 : ℂ) ^ n := by
          push_cast; rw [div_mul_cancel₀ _ hpow_ne]
      _ = (2 * (k : ℂ)) * (2 : ℂ) ^ n := by rw [hdiv]
      _ = 2 * (k : ℂ) * (2 : ℂ) ^ n := by ring
  have hint : (2 * m : ℤ) = 2 * k * (2 ^ n : ℕ) := by exact_mod_cast hreal
  have hk_pos : 1 ≤ k := by
    have h2n : (0 : ℤ) < (2 ^ n : ℕ) := by positivity
    nlinarith
  have hm_eq : (m : ℤ) = k * (2 ^ n : ℕ) := by linarith
  have hle : ((2 ^ n : ℕ) : ℤ) ≤ m := by nlinarith
  have : 2 ^ n ≤ m := Int.ofNat_le.mp hle
  omega

private lemma one_sub_mul_ne_zero {u z : ℂ} {N : ℕ} (hu : u ^ N = -1) (hz : z ^ N ≠ -1) :
    1 - u * z ≠ 0 := by
  intro h
  have huz : u * z = 1 := (sub_eq_zero.mp h).symm
  have hpow : (u * z) ^ N = 1 := by rw [huz, one_pow]
  rw [mul_pow, hu, neg_one_mul] at hpow
  apply hz
  linear_combination -hpow

private lemma geom_div_neg_one {u z : ℂ} {N : ℕ} (hu : u ^ N = -1) (hz : z ^ N ≠ -1) :
    (1 + z ^ N) / (1 - u * z) = ∑ j ∈ range N, (u * z) ^ j := by
  have hne := one_sub_mul_ne_zero hu hz
  rw [div_eq_iff hne]
  have hsum := geom_sum_mul_neg (u * z) N
  rw [mul_pow, hu, neg_one_mul] at hsum
  linear_combination -hsum

private lemma split_pair_fraction {u w : ℂ} {N : ℕ} (hu0 : u ≠ 0)
    (hd1 : 1 - u * w ≠ 0) (hd2 : 1 - u⁻¹ * w ≠ 0) :
    (1 - w ^ 2) * ((1 + w ^ N) / ((1 - u * w) * (1 - u⁻¹ * w))) =
      (1 + w ^ N) / (1 - u * w) + (u⁻¹ * w) * ((1 + w ^ N) / (1 - u⁻¹ * w)) := by
  have hnum : (1 - u⁻¹ * w) + (1 - u * w) * (u⁻¹ * w) = 1 - w ^ 2 := by
    calc
      (1 - u⁻¹ * w) + (1 - u * w) * (u⁻¹ * w) = 1 - u * u⁻¹ * w ^ 2 := by ring
      _ = 1 - w ^ 2 := by rw [mul_inv_cancel₀ hu0, one_mul]
  rw [mul_div_assoc', ← hnum]
  rw [mul_div_assoc', div_add_div _ _ hd1 hd2]
  congr 1
  ring

private lemma cancel_pair_sum {q : ℂ} {n m : ℕ} (hn : 1 ≤ n)
    (hq_pow : q ^ (2 ^ n) = -1) (hm0 : 1 ≤ m) (hm : m < 2 ^ n)
    (hq_expr : q = Complex.exp (Real.pi * Complex.I / 2 ^ n)) :
    (∑ k ∈ range (2 ^ (n - 1)), (q ^ (2 * k + 1)) ^ m) +
      (∑ k ∈ range (2 ^ (n - 1)), ((q ^ (2 * k + 1))⁻¹) ^ m) = 0 := by
  set M := 2 ^ (n - 1)
  have h2M : 2 * M = 2 ^ n := by
    cases n with
    | zero => omega
    | succ d => simp [M, pow_succ]; ring
  have hq0 : q ≠ 0 := by rw [hq_expr]; exact Complex.exp_ne_zero _
  set r : ℂ := q ^ (2 * m)
  have hr_ne : r ≠ 1 := by
    dsimp [r]
    rw [hq_expr]
    exact exp_pi_div_pow_two_ne_one hm0 hm
  have hr0 : r ≠ 0 := pow_ne_zero _ hq0
  have hr_inv_ne : r⁻¹ ≠ 1 := by
    intro h
    apply hr_ne
    simpa using congrArg Inv.inv h
  have hrM : r ^ M = (-1 : ℂ) ^ m := by
    calc
      r ^ M = q ^ (2 * m * M) := by dsimp [r]; rw [← pow_mul]
      _ = q ^ (2 ^ n * m) := by rw [mul_right_comm, h2M]
      _ = (q ^ (2 ^ n)) ^ m := by rw [pow_mul]
      _ = (-1 : ℂ) ^ m := by rw [hq_pow]
  have hrInvM : (r⁻¹) ^ M = (-1 : ℂ) ^ m := by
    rw [inv_pow, hrM]
    rcases Nat.even_or_odd m with hev | hod
    · simp [hev.neg_one_pow]
    · simp [hod.neg_one_pow]
  have hs1 : ∑ k ∈ range M, (q ^ (2 * k + 1)) ^ m = q ^ m * ∑ k ∈ range M, r ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [r]
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hs2 : ∑ k ∈ range M, ((q ^ (2 * k + 1))⁻¹) ^ m = q⁻¹ ^ m * ∑ k ∈ range M, (r⁻¹) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [r]
    rw [← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hs1, hs2, geom_sum_eq hr_ne, geom_sum_eq hr_inv_ne, hrM, hrInvM]
  have hqm : q⁻¹ ^ m * r = q ^ m := by
    dsimp [r]
    rw [inv_pow, two_mul, pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hq0), one_mul]
  have hr_inv_sub : r⁻¹ - 1 = (1 - r) / r := by field_simp [hr0]
  rw [hr_inv_sub]
  have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
  rw [div_div_eq_mul_div, mul_div_assoc', ← hqm]
  have hden : 1 - r = -(r - 1) := by ring
  rw [hden]
  field_simp [h1, hr0]
  ring

end OMA.P_arxiv_2008_13149

open OMA.S_arxiv_2008_13149 OMA.P_arxiv_2008_13149 Filter Finset Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_13149.main := by
  intro n hn z hz
  set M := 2 ^ (n - 1)
  have h2M : 2 * M = 2 ^ n := by
    cases n with
    | zero => omega
    | succ d => simp [M, pow_succ]; ring
  set q : ℂ := Complex.exp (Real.pi * Complex.I / 2 ^ n)
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  have hq_pow : q ^ (2 ^ n) = -1 := by
    dsimp [q]
    rw [← Complex.exp_nat_mul]
    have hmul : ((2 ^ n : ℕ) : ℂ) * (Real.pi * Complex.I / 2 ^ n) = Real.pi * Complex.I := by
      have hne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast
      field_simp [hne]
    rw [hmul, Complex.exp_pi_mul_I]
  have hu_pow : ∀ k : ℕ, (q ^ (2 * k + 1)) ^ (2 ^ n) = -1 := fun k => by
    rw [← pow_mul, mul_comm, pow_mul, hq_pow]
    exact Odd.neg_one_pow (by simp)
  have huinv_pow : ∀ k : ℕ, ((q ^ (2 * k + 1))⁻¹) ^ (2 ^ n) = -1 := fun k => by
    rw [inv_pow, hu_pow k]
    norm_num
  have h_part2 : ∀ w : ℂ, w ^ 2 ≠ 1 →
      (1 - w ^ (2 ^ n)) / (1 - w ^ 2) = ∑ j ∈ range M, w ^ (2 * j) := by
    intro w hw2
    have hgeom := geom_sum_eq hw2 M
    have heq : (∑ j ∈ range M, w ^ (2 * j)) = ∑ j ∈ range M, (w ^ 2) ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_mul]
    rw [heq, hgeom, ← pow_mul, h2M]
    have h1 : w ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hw2
    have h2 : 1 - w ^ 2 ≠ 0 := sub_ne_zero.mpr hw2.symm
    field_simp [h1, h2]
    ring
  have h_part1_ne : ∀ w : ℂ, w ^ (2 ^ n) ≠ -1 → w ^ 2 ≠ 1 →
      (1 / (2 ^ (n - 1) : ℂ)) * ∑ k ∈ range M,
          (1 + w ^ (2 ^ n)) /
            ((1 - q ^ (2 * k + 1) * w) * (1 - (q ^ (2 * k + 1))⁻¹ * w)) =
        ∑ j ∈ range M, w ^ (2 * j) := by
    intro w hw hw2
    have h1w2 : 1 - w ^ 2 ≠ 0 := sub_ne_zero.mpr hw2.symm
    have hM_ne : (2 : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [← h_part2 w hw2]
    have hmul_eq : (1 - w ^ 2) * ∑ k ∈ range M,
        (1 + w ^ (2 ^ n)) /
          ((1 - q ^ (2 * k + 1) * w) * (1 - (q ^ (2 * k + 1))⁻¹ * w)) =
        (M : ℂ) * (1 - w ^ (2 ^ n)) := by
      rw [Finset.mul_sum]
      have hterm : ∀ k ∈ range M,
          (1 - w ^ 2) * ((1 + w ^ (2 ^ n)) /
            ((1 - q ^ (2 * k + 1) * w) * (1 - (q ^ (2 * k + 1))⁻¹ * w))) =
            (∑ j ∈ range (2 ^ n), (q ^ (2 * k + 1) * w) ^ j) +
            ((q ^ (2 * k + 1))⁻¹ * w) *
              ∑ j ∈ range (2 ^ n), ((q ^ (2 * k + 1))⁻¹ * w) ^ j := by
        intro k _
        have hd1 := one_sub_mul_ne_zero (hu_pow k) hw
        have hd2 := one_sub_mul_ne_zero (huinv_pow k) hw
        rw [split_pair_fraction (pow_ne_zero _ hq_ne) hd1 hd2,
          geom_div_neg_one (hu_pow k) hw, geom_div_neg_one (huinv_pow k) hw]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hsum_split1 : ∀ k ∈ range M,
          ∑ j ∈ range (2 ^ n), (q ^ (2 * k + 1) * w) ^ j =
            1 + ∑ j ∈ range (2 ^ n - 1), (q ^ (2 * k + 1)) ^ (j + 1) * w ^ (j + 1) := by
        intro k _
        have hlen : 2 ^ n = (2 ^ n - 1) + 1 := (Nat.sub_add_cancel hpow_pos).symm
        conv_lhs => rw [hlen, Finset.sum_range_succ']
        simp only [pow_zero, mul_pow]
        ring
      have hsum_split2 : ∀ k ∈ range M,
          ((q ^ (2 * k + 1))⁻¹ * w) *
              ∑ j ∈ range (2 ^ n), ((q ^ (2 * k + 1))⁻¹ * w) ^ j =
            (∑ j ∈ range (2 ^ n - 1), ((q ^ (2 * k + 1))⁻¹) ^ (j + 1) * w ^ (j + 1)) -
              w ^ (2 ^ n) := by
        intro k _
        rw [Finset.mul_sum]
        have heach : ∀ j ∈ range (2 ^ n),
            ((q ^ (2 * k + 1))⁻¹ * w) * ((q ^ (2 * k + 1))⁻¹ * w) ^ j =
              ((q ^ (2 * k + 1))⁻¹) ^ (j + 1) * w ^ (j + 1) := by
          intro j _
          rw [← pow_succ', mul_pow]
        rw [Finset.sum_congr rfl heach]
        have hlen : 2 ^ n = (2 ^ n - 1) + 1 := (Nat.sub_add_cancel hpow_pos).symm
        conv_lhs => rw [hlen, Finset.sum_range_succ]
        rw [Nat.sub_add_cancel hpow_pos, huinv_pow k]
        ring
      rw [Finset.sum_congr rfl hsum_split1, Finset.sum_congr rfl hsum_split2]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
      have hswap :
          (∑ k ∈ range M, ∑ j ∈ range (2 ^ n - 1), (q ^ (2 * k + 1)) ^ (j + 1) * w ^ (j + 1)) +
            (∑ k ∈ range M, ∑ j ∈ range (2 ^ n - 1), ((q ^ (2 * k + 1))⁻¹) ^ (j + 1) * w ^ (j + 1)) =
          0 := by
        rw [Finset.sum_comm, Finset.sum_comm (s := range M), ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjlt : j + 1 < 2 ^ n := by
          have := Finset.mem_range.mp hj
          omega
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
        have hcan := cancel_pair_sum hn hq_pow (by omega : 1 ≤ j + 1) hjlt rfl
        rw [hcan, zero_mul]
      linear_combination hswap
    have hM_eq : (M : ℂ) = (2 : ℂ) ^ (n - 1) := by push_cast [M]; rfl
    rw [hM_eq] at hmul_eq
    rw [eq_div_iff h1w2]
    calc
      (1 / (2 ^ (n - 1) : ℂ)) * (∑ k ∈ range M,
          (1 + w ^ (2 ^ n)) /
            ((1 - q ^ (2 * k + 1) * w) * (1 - (q ^ (2 * k + 1))⁻¹ * w))) * (1 - w ^ 2)
        = (1 / (2 ^ (n - 1) : ℂ)) * ((1 - w ^ 2) * ∑ k ∈ range M,
          (1 + w ^ (2 ^ n)) /
            ((1 - q ^ (2 * k + 1) * w) * (1 - (q ^ (2 * k + 1))⁻¹ * w))) := by ring
      _ = (1 / (2 ^ (n - 1) : ℂ)) * ((2 : ℂ) ^ (n - 1) * (1 - w ^ (2 ^ n))) := by rw [hmul_eq]
      _ = 1 - w ^ (2 ^ n) := by field_simp [hM_ne]
  refine ⟨?_, h_part2 z⟩
  by_cases hz2 : z ^ 2 = 1
  · let lhs : ℂ → ℂ := fun w =>
      (1 / (2 ^ (n - 1) : ℂ)) * ∑ k ∈ range M,
        (1 + w ^ (2 ^ n)) /
          ((1 - q ^ (2 * k + 1) * w) * (1 - (q ^ (2 * k + 1))⁻¹ * w))
    let rhs : ℂ → ℂ := fun w => ∑ j ∈ range M, w ^ (2 * j)
    let seq : ℕ → ℂ := fun m => z + (1 : ℂ) / ((m : ℂ) + 1)
    have hseq_lim : Tendsto seq atTop (𝓝 z) := by
      have h1 : Tendsto (fun m : ℕ => (1 : ℂ) / ((m : ℂ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [seq] using tendsto_const_nhds.add h1
    have hseq_inj : Function.Injective seq := by
      intro a b hab
      have : (1 : ℂ) / ((a : ℂ) + 1) = 1 / ((b : ℂ) + 1) := by
        dsimp [seq] at hab; exact add_left_cancel hab
      have hab' : (a : ℂ) + 1 = (b : ℂ) + 1 := by simpa using congrArg Inv.inv this
      exact_mod_cast add_right_cancel hab'
    have h_ev_ne_val : ∀ v : ℂ, ∀ᶠ m in atTop, seq m ≠ v := by
      intro v
      have hfin : ({m : ℕ | seq m = v}).Finite :=
        Set.Finite.preimage (hseq_inj.injOn) (Set.finite_singleton v)
      rw [eventually_atTop]
      by_cases hnon : ({m : ℕ | seq m = v}).Nonempty
      · refine ⟨hfin.toFinset.sup (fun x => x) + 1, fun m hm heq => ?_⟩
        have hmem : m ∈ hfin.toFinset := hfin.mem_toFinset.mpr heq
        have hle := Finset.le_sup (f := fun x : ℕ => x) hmem
        omega
      · rw [Set.not_nonempty_iff_eq_empty] at hnon
        exact ⟨0, fun m _ heq => by
          have : m ∈ ({m : ℕ | seq m = v} : Set ℕ) := heq
          rw [hnon] at this
          exact this⟩
    have h_ev_ne : ∀ᶠ m in atTop, (seq m) ^ 2 ≠ 1 := by
      filter_upwards [h_ev_ne_val 1, h_ev_ne_val (-1)] with m hm1 hm2 hsq
      rcases sq_eq_one_iff.mp hsq with h1 | h2
      · exact hm1 h1
      · exact hm2 h2
    have h_ev_pow : ∀ᶠ m in atTop, (seq m) ^ (2 ^ n) ≠ -1 := by
      have hpow_lim : Tendsto (fun m => (seq m) ^ (2 ^ n)) atTop (𝓝 (z ^ (2 ^ n))) :=
        (continuous_pow (2 ^ n)).tendsto z |>.comp hseq_lim
      exact hpow_lim.eventually (isOpen_compl_singleton.mem_nhds hz)
    have h_ev_eq : ∀ᶠ m in atTop, lhs (seq m) = rhs (seq m) := by
      filter_upwards [h_ev_ne, h_ev_pow] with m hm2 hmp
      exact h_part1_ne (seq m) hmp hm2
    have hlhs_lim : Tendsto (fun m => lhs (seq m)) atTop (𝓝 (lhs z)) := by
      refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun k _ => ?_)
      refine Tendsto.div (tendsto_const_nhds.add ((continuous_pow (2 ^ n)).tendsto z |>.comp hseq_lim)) ?_ ?_
      · exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul hseq_lim)).mul
          (tendsto_const_nhds.sub (tendsto_const_nhds.mul hseq_lim))
      · exact mul_ne_zero (one_sub_mul_ne_zero (hu_pow k) hz) (one_sub_mul_ne_zero (huinv_pow k) hz)
    have hrhs_lim : Tendsto (fun m => rhs (seq m)) atTop (𝓝 (rhs z)) :=
      tendsto_finsetSum _ fun j _ => (continuous_pow (2 * j)).tendsto z |>.comp hseq_lim
    exact tendsto_nhds_unique (hlhs_lim.congr' h_ev_eq) hrhs_lim
  · exact h_part1_ne z hz hz2
