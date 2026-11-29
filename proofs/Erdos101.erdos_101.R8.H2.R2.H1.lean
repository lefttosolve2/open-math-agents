import OMAReductions.R_Erdos101_erdos_101_R8_H2_R2

/-! Dyadic point-degree bucketing for dense four-point origin-circle families. -/

open EuclideanGeometry
open scoped Classical Finset

namespace OMA.P_Erdos101_R8_H2_R2_H1

private lemma dyadic_bucket_exists {d0 K x : ℕ} (hd0 : 0 < d0) (hlo : d0 ≤ x)
    (hhi : x < 2 ^ K * d0) :
    ∃ j ∈ Finset.range K, 2 ^ j * d0 ≤ x ∧ x < 2 * (2 ^ j * d0) := by
  let q := x / d0
  have hq_pos : 0 < q := Nat.div_pos hlo hd0
  have hq_lt : q < 2 ^ K := (Nat.div_lt_iff_lt_mul hd0).mpr hhi
  let j := Nat.log 2 q
  have hj_le : 2 ^ j ≤ q := Nat.pow_log_le_self 2 hq_pos.ne'
  have hj_lt : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have hjK : j < K := by
    by_contra! hge
    have hpow : 2 ^ K ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hge
    omega
  refine ⟨j, Finset.mem_range.mpr hjK, ?_, ?_⟩
  · exact (Nat.mul_le_mul_right d0 hj_le).trans (Nat.div_mul_le_self x d0)
  · have hx_lt : x < (q + 1) * d0 := by
      have hrem := Nat.mod_lt x hd0
      have hdiv : d0 * q + x % d0 = x := Nat.div_add_mod x d0
      nlinarith
    have hq1 : q + 1 ≤ 2 ^ (j + 1) := hj_lt
    have hmul : (q + 1) * d0 ≤ 2 ^ (j + 1) * d0 := Nat.mul_le_mul_right d0 hq1
    have hpow2 : 2 ^ (j + 1) * d0 = 2 * (2 ^ j * d0) := by rw [pow_succ']; ring
    omega

end OMA.P_Erdos101_R8_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R2.H1 := by
  intro ε hε
  let K : ℕ := ⌈1 / ε⌉₊ + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
  have hK_gt : 1 / ε < (K : ℝ) := by
    have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
    have h2 : (K : ℝ) = (⌈1 / ε⌉₊ : ℝ) + 1 := by simp [K]
    linarith
  have h2K_gt : 1 / ε < (2 : ℝ) ^ K := by
    have hnat : K < 2 ^ K := Nat.lt_two_pow_self
    have hreal : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast hnat
    linarith
  have hε2K : 1 < ε * (2 : ℝ) ^ K := by
    have := (div_lt_iff₀ hε).mp h2K_gt
    linarith
  let c : ℝ := ε / (K : ℝ)
  have hc_pos : 0 < c := div_pos hε hK_real_pos
  refine ⟨c, hc_pos, K, ?_⟩
  intro Sstar U hN h0 hU4 hdense
  let n : ℕ := Sstar.card
  have hn_ge : K ≤ n := hN
  have hn_pos : 0 < n := lt_of_lt_of_le hK_pos hn_ge
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hεn : 1 ≤ ε * (n : ℝ) := by
    have hKn : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have h1 : 1 / ε < (n : ℝ) := lt_of_lt_of_le hK_gt hKn
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  let deg : ℝ² → ℕ :=
    fun q => (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card
  have hsum_nat : ∑ q ∈ Sstar, deg q = 4 * U.card :=
    OMA.R_Erdos101_erdos_101_R8_H2_R2.origin_circle_sum_deg hU4
  have hsum_real : ∑ q ∈ Sstar, (deg q : ℝ) = 4 * (U.card : ℝ) := by
    exact_mod_cast hsum_nat
  have hstar : ∀ q ∈ Sstar, 3 * deg q ≤ n - 1 := fun q hq =>
    OMA.R_Erdos101_erdos_101_R8_H2_R2.origin_circle_star_cap h0 hU4 hq
  let d0 : ℕ := ⌊2 * ε * (n : ℝ)⌋₊
  have hd0_le : (d0 : ℝ) ≤ 2 * ε * (n : ℝ) := Nat.floor_le (by positivity)
  have hd0_ge : ε * (n : ℝ) ≤ (d0 : ℝ) := by
    have hsub : 2 * ε * (n : ℝ) - 1 < (d0 : ℝ) := Nat.sub_one_lt_floor (2 * ε * (n : ℝ))
    linarith
  have hd0_pos : 0 < d0 := by
    have h1 : (0 : ℝ) < (d0 : ℝ) := lt_of_lt_of_le (by linarith) hd0_ge
    exact_mod_cast h1
  let S_hi : Finset ℝ² := Sstar.filter (fun q => d0 ≤ deg q)
  let S_lo : Finset ℝ² := Sstar.filter (fun q => ¬ (d0 ≤ deg q))
  have hsum_split :
      ∑ q ∈ S_hi, (deg q : ℝ) + ∑ q ∈ S_lo, (deg q : ℝ) = ∑ q ∈ Sstar, (deg q : ℝ) :=
    Finset.sum_filter_add_sum_filter_not Sstar (fun q => d0 ≤ deg q) (fun q => (deg q : ℝ))
  have hlo_le : ∑ q ∈ S_lo, (deg q : ℝ) ≤ 2 * ε * (n : ℝ) ^ 2 := by
    have h1 : ∑ q ∈ S_lo, (deg q : ℝ) ≤ ∑ _q ∈ S_lo, (2 * ε * (n : ℝ)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hlt : deg q < d0 := Nat.lt_of_not_ge (Finset.mem_filter.mp hq).2
      have hlt_r : (deg q : ℝ) < (d0 : ℝ) := by exact_mod_cast hlt
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard : (S_lo.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ Sstar)
    have hnonneg : 0 ≤ 2 * ε * (n : ℝ) := by positivity
    nlinarith
  have hhi_gt : 2 * ε * (n : ℝ) ^ 2 < ∑ q ∈ S_hi, (deg q : ℝ) := by
    have htot : 4 * ε * (n : ℝ) ^ 2 < ∑ q ∈ Sstar, (deg q : ℝ) := by
      rw [hsum_real]
      linarith
    linarith
  let D_of : ℕ → ℕ := fun j => 2 ^ j * d0
  let W_of : ℕ → Finset ℝ² :=
    fun j => S_hi.filter (fun q => D_of j ≤ deg q ∧ deg q < 2 * D_of j)
  have hcover : S_hi ⊆ (Finset.range K).biUnion W_of := by
    intro q hq
    have hqS : q ∈ Sstar := (Finset.mem_filter.mp hq).1
    have hlo_q : d0 ≤ deg q := (Finset.mem_filter.mp hq).2
    have hdeg_le_n : deg q ≤ n := by
      have := hstar q hqS
      omega
    have hdeg_lt : deg q < 2 ^ K * d0 := by
      have h1 : (deg q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdeg_le_n
      have h2 : (n : ℝ) < (2 : ℝ) ^ K * (ε * (n : ℝ)) := by nlinarith
      have h3 : (2 : ℝ) ^ K * (ε * (n : ℝ)) ≤ (2 : ℝ) ^ K * (d0 : ℝ) :=
        mul_le_mul_of_nonneg_left hd0_ge (by positivity)
      have h4 : (deg q : ℝ) < ((2 ^ K * d0 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h4
    obtain ⟨j, hjK, hj1, hj2⟩ :=
      OMA.P_Erdos101_R8_H2_R2_H1.dyadic_bucket_exists hd0_pos hlo_q hdeg_lt
    exact Finset.mem_biUnion.mpr ⟨j, hjK, Finset.mem_filter.mpr ⟨hq, hj1, hj2⟩⟩
  have hdisj : ((Finset.range K) : Set ℕ).PairwiseDisjoint W_of := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro q hqi hqj
    have hi := (Finset.mem_filter.mp hqi).2
    have hj := (Finset.mem_filter.mp hqj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : 2 * 2 ^ i ≤ 2 ^ j := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) hlt
      have hmul : 2 * D_of i ≤ D_of j := by
        dsimp only [D_of]
        calc 2 * (2 ^ i * d0) = (2 * 2 ^ i) * d0 := by ring
          _ ≤ 2 ^ j * d0 := Nat.mul_le_mul_right d0 hpow
      omega
    · have hpow : 2 * 2 ^ j ≤ 2 ^ i := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) hgt
      have hmul : 2 * D_of j ≤ D_of i := by
        dsimp only [D_of]
        calc 2 * (2 ^ j * d0) = (2 * 2 ^ j) * d0 := by ring
          _ ≤ 2 ^ i * d0 := Nat.mul_le_mul_right d0 hpow
      omega
  have hsub_eq : (Finset.range K).biUnion W_of ⊆ S_hi := by
    intro q hq
    obtain ⟨_, _, hqW⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hqW).1
  have hEq : S_hi = (Finset.range K).biUnion W_of := Finset.Subset.antisymm hcover hsub_eq
  have hsum_buckets :
      ∑ q ∈ S_hi, (deg q : ℝ) ≤
        ∑ j ∈ Finset.range K, ((W_of j).card : ℝ) * (2 * (D_of j : ℝ)) := by
    rw [hEq, Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : ∑ q ∈ W_of j, (deg q : ℝ) ≤ ∑ _q ∈ W_of j, (2 * (D_of j : ℝ)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hlt : deg q < 2 * D_of j := (Finset.mem_filter.mp hq).2.2
      have hlt_r : (deg q : ℝ) < ((2 * D_of j : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at hlt_r
      linarith
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hex_j : ∃ j ∈ Finset.range K,
      2 * c * (n : ℝ) ^ 2 < ((W_of j).card : ℝ) * (2 * (D_of j : ℝ)) := by
    by_contra! hall
    have hle : ∑ j ∈ Finset.range K, ((W_of j).card : ℝ) * (2 * (D_of j : ℝ)) ≤
        ∑ _j ∈ Finset.range K, (2 * c * (n : ℝ) ^ 2) := Finset.sum_le_sum hall
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    have hKc : (K : ℝ) * (2 * c * (n : ℝ) ^ 2) = 2 * ε * (n : ℝ) ^ 2 := by
      dsimp only [c]
      field_simp [hK_real_pos.ne']
    linarith
  obtain ⟨j, _, hj_gt⟩ := hex_j
  let W := W_of j
  let D := D_of j
  have hWD : c * (n : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) := by
    change 2 * c * (n : ℝ) ^ 2 < (W.card : ℝ) * (2 * (D : ℝ)) at hj_gt
    linarith
  have hW_sub : W ⊆ Sstar := (Finset.filter_subset _ S_hi).trans (Finset.filter_subset _ Sstar)
  have hW_ne : W.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hzero : (W.card : ℝ) = 0 := by rw [hempty, Finset.card_empty, Nat.cast_zero]
    rw [hzero, zero_mul] at hWD
    have hpos : 0 < c * (n : ℝ) ^ 2 := mul_pos hc_pos (sq_pos_of_pos hn_real_pos)
    linarith
  obtain ⟨q0, hq0W⟩ := hW_ne
  have h3D : 3 * D ≤ n := by
    have hq0S : q0 ∈ Sstar := hW_sub hq0W
    have hD_le_deg : D ≤ deg q0 := (Finset.mem_filter.mp hq0W).2.1
    have hcap := hstar q0 hq0S
    omega
  have hD_ge : c * (n : ℝ) ≤ (D : ℝ) := by
    have hc_le : c ≤ ε := by
      dsimp only [c]
      exact div_le_self hε.le hK_ge1
    have h1 : c * (n : ℝ) ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_right hc_le hn_real_pos.le
    have hd0_le_D : d0 ≤ D := by
      dsimp only [D, D_of]
      have h1pow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      calc d0 = 1 * d0 := (one_mul d0).symm
        _ ≤ 2 ^ j * d0 := Nat.mul_le_mul_right d0 h1pow
    have hd0_le_D_r : (d0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hd0_le_D
    linarith
  have hW_ge : c * (n : ℝ) ≤ (W.card : ℝ) := by
    have hD_le_n : (D : ℝ) ≤ (n : ℝ) := by
      have : D ≤ n := by omega
      exact_mod_cast this
    have hmul : c * (n : ℝ) * (n : ℝ) ≤ (W.card : ℝ) * (n : ℝ) := by
      have h1 : (W.card : ℝ) * (D : ℝ) ≤ (W.card : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hD_le_n (Nat.cast_nonneg _)
      nlinarith
    exact le_of_mul_le_mul_right hmul hn_real_pos
  refine ⟨W, D, hW_sub, hW_ge, hD_ge, h3D, hWD, ?_⟩
  intro q hq
  exact (Finset.mem_filter.mp hq).2
