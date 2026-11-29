import OMAStatements.S_oeis_a309341

/-!
# Proof of OEIS A309341

We prove that a(n) ~ c * n^4 where c = pi^2 / 12 - 1 / 2, which lies in [0.32246, 0.32247).
Reindexing m = n + j in [n + 1, n^2] and partitioning by q = (n^2 - 1) / m turns a(n)
into an exact sum of arithmetic progressions over Ioc ((n^2 - 1) / (q + 1)) ((n^2 - 1) / q)
for 1 <= q <= n - 1. Approximating each bucket by n^4 / (2 * q^2 * (q + 1)) with error O(n^2)
yields a(n) / n^4 -> (1 / 2) * sum_{q >= 1} 1 / (q^2 * (q + 1)) = pi^2 / 12 - 1 / 2.
-/

open Finset Filter Topology

namespace OMA.P_oeis_a309341

private def bucket (n q : ℕ) : Finset ℕ := Ioc ((n ^ 2 - 1) / (q + 1)) ((n ^ 2 - 1) / q)

private lemma div_eq_of_mem_bucket {n q m : ℕ} (hq : 1 ≤ q) (hm : m ∈ bucket n q) :
    (n ^ 2 - 1) / m = q := by
  simp only [bucket, mem_Ioc] at hm
  have h1 : m * q ≤ n ^ 2 - 1 := (Nat.le_div_iff_mul_le (by omega)).mp hm.2
  have h2 : n ^ 2 - 1 < m * (q + 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp hm.1
  apply Nat.div_eq_of_lt_le
  · linarith
  · linarith

private lemma rem_eq_exact {n m : ℕ} (hn : 2 ≤ n) (hm1 : n + 1 ≤ m) :
    (n * m - n ^ 2) % m = ((n ^ 2 - 1) / m + 1) * m - n ^ 2 := by
  set q := (n ^ 2 - 1) / m
  have hm0 : 0 < m := by omega
  have h1 : q * m ≤ n ^ 2 - 1 := Nat.div_mul_le_self (n ^ 2 - 1) m
  have h2 : n ^ 2 - 1 < (q + 1) * m := by
    simpa [q, mul_comm] using Nat.lt_mul_div_succ (n ^ 2 - 1) hm0
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  have hqm_lt : q * m < n ^ 2 := by omega
  have hn2_le : n ^ 2 ≤ (q + 1) * m := by omega
  have hq_lt : q < n := by
    by_contra h
    have hnq : n ≤ q := Nat.le_of_not_lt h
    have : n * m ≤ q * m := Nat.mul_le_mul_right m hnq
    nlinarith
  have hsub : n * m - n ^ 2 = (n - (q + 1)) * m + ((q + 1) * m - n ^ 2) := by
    have hmul : (n - (q + 1)) * m + (q + 1) * m = n * m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt]
  have hq1m : (q + 1) * m = q * m + m := by ring
  omega

private lemma sum_Ioc_nat_cast (L U : ℕ) (hLU : L ≤ U) :
    ∑ m ∈ Ioc L U, (m : ℝ) = ((U : ℝ) * ((U : ℝ) + 1) - (L : ℝ) * ((L : ℝ) + 1)) / 2 := by
  induction U, hLU using Nat.le_induction with
  | base => simp
  | succ k hLk ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih]
    push_cast
    ring

private lemma a_eq_bucket_sum {n : ℕ} (hn : 2 ≤ n) :
    (OMA.S_oeis_a309341.a n : ℝ) =
      ∑ q ∈ Icc 1 (n - 1),
        ∑ m ∈ bucket n q, (((q : ℝ) + 1) * (m : ℝ) - (n : ℝ) ^ 2) := by
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  have hnn2 : n + 1 ≤ n ^ 2 := by nlinarith
  have hmul_sub : n * (n - 1) = n ^ 2 - n := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, sq]
  have hmul_add : n * (n - 1) + n = n ^ 2 := by
    rw [hmul_sub, Nat.sub_add_cancel (by omega)]
  have hdivn : (n ^ 2 - 1) / n = n - 1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul, Nat.one_mul, ← sq]
      omega
    · rw [Nat.sub_add_cancel (by omega), ← sq]
      omega
  have h1 : OMA.S_oeis_a309341.a n =
      ∑ m ∈ Icc (n + 1) (n ^ 2), (n * m - n ^ 2) % m := by
    unfold OMA.S_oeis_a309341.a
    apply Finset.sum_nbij (fun j => n + j)
    · intro j hj
      simp only [mem_Icc] at hj ⊢
      omega
    · intro j1 _ j2 _ h
      dsimp only at h
      omega
    · intro m hm
      simp only [mem_coe, mem_Icc] at hm
      refine ⟨m - n, ?_, by dsimp only; omega⟩
      simp only [mem_coe, mem_Icc]
      omega
    · intro j _
      have : n * (n + j) - n ^ 2 = n * j := by
        rw [Nat.mul_add, ← sq, Nat.add_sub_cancel_left]
      rw [this]
  have h2 : ∑ m ∈ Icc (n + 1) (n ^ 2), (n * m - n ^ 2) % m =
      ∑ m ∈ Icc (n + 1) (n ^ 2 - 1), (n * m - n ^ 2) % m := by
    have hlast : n ^ 2 = (n ^ 2 - 1) + 1 := by omega
    conv_lhs => rw [hlast]
    rw [Finset.sum_Icc_succ_top (by nlinarith)]
    rw [← hlast]
    have hzero : (n * n ^ 2 - n ^ 2) % n ^ 2 = 0 := by
      have : n * n ^ 2 - n ^ 2 = (n - 1) * n ^ 2 := by
        rw [Nat.sub_mul, Nat.one_mul]
      rw [this, Nat.mul_mod_left]
    rw [hzero, add_zero]
  have h3 : ∑ m ∈ Icc (n + 1) (n ^ 2 - 1), (n * m - n ^ 2) % m =
      ∑ m ∈ Icc n (n ^ 2 - 1), (((n ^ 2 - 1) / m + 1) * m - n ^ 2) := by
    have hsplit : Icc n (n ^ 2 - 1) = insert n (Icc (n + 1) (n ^ 2 - 1)) := by
      ext m
      simp only [mem_Icc, mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    rw [hdivn, Nat.sub_add_cancel (by omega), ← sq, Nat.sub_self, zero_add]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [mem_Icc] at hm
    exact rem_eq_exact hn hm.1
  have hpart : Icc n (n ^ 2 - 1) = (Icc 1 (n - 1)).biUnion (bucket n) := by
    ext m
    simp only [mem_Icc, mem_biUnion, bucket, mem_Ioc]
    constructor
    · intro ⟨hm1, hm2⟩
      have hm0 : 0 < m := by omega
      have hq_pos : 0 < (n ^ 2 - 1) / m := Nat.div_pos hm2 hm0
      have hq_lt : (n ^ 2 - 1) / m < n := by
        rw [Nat.div_lt_iff_lt_mul hm0]
        have : n * n ≤ n * m := Nat.mul_le_mul_left n hm1
        rw [← sq] at this
        omega
      refine ⟨(n ^ 2 - 1) / m, ⟨hq_pos, by omega⟩, ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (by omega)]
        have := Nat.lt_mul_div_succ (n ^ 2 - 1) hm0
        linarith
      · rw [Nat.le_div_iff_mul_le hq_pos]
        have := Nat.div_mul_le_self (n ^ 2 - 1) m
        linarith
    · rintro ⟨q, ⟨hq1, hq2⟩, hml, hmu⟩
      have h1' : n - 1 ≤ (n ^ 2 - 1) / (q + 1) := by
        rw [← hdivn]
        exact Nat.div_le_div_left (by omega) (by omega)
      have h2' : (n ^ 2 - 1) / q ≤ n ^ 2 - 1 := Nat.div_le_self _ _
      omega
  have hdisj : Set.PairwiseDisjoint (Icc 1 (n - 1) : Set ℕ) (bucket n) := by
    intro q1 hq1 q2 hq2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [mem_coe, mem_Icc] at hq1 hq2
    exact hne ((div_eq_of_mem_bucket hq1.1 hm1).symm.trans (div_eq_of_mem_bucket hq2.1 hm2))
  have h4 : OMA.S_oeis_a309341.a n =
      ∑ q ∈ Icc 1 (n - 1), ∑ m ∈ bucket n q, ((q + 1) * m - n ^ 2) := by
    rw [h1, h2, h3, hpart, Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro m hm
    simp only [mem_Icc] at hq
    rw [div_eq_of_mem_bucket hq.1 hm]
  rw [h4]
  push_cast
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro m hm
  simp only [mem_Icc] at hq
  simp only [bucket, mem_Ioc] at hm
  have hle : n ^ 2 ≤ (q + 1) * m := by
    have hlt : n ^ 2 - 1 < m * (q + 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp hm.1
    have : m * (q + 1) = (q + 1) * m := Nat.mul_comm _ _
    omega
  rw [Nat.cast_sub hle]
  push_cast
  ring

private lemma bucket_error {n q : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hq2 : q ≤ n - 1) :
    |(∑ m ∈ bucket n q, (((q : ℝ) + 1) * (m : ℝ) - (n : ℝ) ^ 2)) -
      (n : ℝ) ^ 4 / (2 * (q : ℝ) ^ 2 * ((q : ℝ) + 1))| ≤ 5 * (n : ℝ) ^ 2 := by
  set U := (n ^ 2 - 1) / q
  set L := (n ^ 2 - 1) / (q + 1)
  have hLU : L ≤ U := Nat.div_le_div_left (by omega) (by omega)
  have hsum : ∑ m ∈ bucket n q, (((q : ℝ) + 1) * (m : ℝ) - (n : ℝ) ^ 2) =
      ((q : ℝ) + 1) * ((U : ℝ) * ((U : ℝ) + 1) - (L : ℝ) * ((L : ℝ) + 1)) / 2 -
        (n : ℝ) ^ 2 * ((U : ℝ) - (L : ℝ)) := by
    simp only [bucket]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Ioc_nat_cast L U hLU,
        Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hLU]
    ring
  rw [hsum]
  set x : ℝ := (n : ℝ) ^ 2 / (q : ℝ)
  set y : ℝ := (n : ℝ) ^ 2 / ((q : ℝ) + 1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmain : (n : ℝ) ^ 4 / (2 * (q : ℝ) ^ 2 * ((q : ℝ) + 1)) =
      ((q : ℝ) + 1) * (x ^ 2 - y ^ 2) / 2 - (n : ℝ) ^ 2 * (x - y) := by
    simp only [x, y]
    field_simp
    ring
  rw [hmain]
  have hU_le : (U : ℝ) ≤ x := by
    rw [le_div_iff₀ hq_pos]
    have : U * q ≤ n ^ 2 - 1 := Nat.div_mul_le_self (n ^ 2 - 1) q
    have h1 : U * q ≤ n ^ 2 := le_trans this (Nat.sub_le _ _)
    exact_mod_cast h1
  have hU_ge : x - 1 ≤ (U : ℝ) := by
    have : n ^ 2 - 1 < (U + 1) * q := by
      simpa [U, mul_comm] using Nat.lt_mul_div_succ (n ^ 2 - 1) (by omega : 0 < q)
    have h1 : n ^ 2 ≤ (U + 1) * q := by omega
    have h2 : (n : ℝ) ^ 2 ≤ ((U : ℝ) + 1) * (q : ℝ) := by exact_mod_cast h1
    have h3 : x ≤ (U : ℝ) + 1 := (div_le_iff₀ hq_pos).mpr h2
    linarith
  have hL_le : (L : ℝ) ≤ y := by
    rw [le_div_iff₀ hq1_pos]
    have : L * (q + 1) ≤ n ^ 2 - 1 := Nat.div_mul_le_self (n ^ 2 - 1) (q + 1)
    have h1 : L * (q + 1) ≤ n ^ 2 := le_trans this (Nat.sub_le _ _)
    exact_mod_cast h1
  have hL_ge : y - 1 ≤ (L : ℝ) := by
    have : n ^ 2 - 1 < (L + 1) * (q + 1) := by
      simpa [L, mul_comm] using Nat.lt_mul_div_succ (n ^ 2 - 1) (by omega : 0 < q + 1)
    have h1 : n ^ 2 ≤ (L + 1) * (q + 1) := by omega
    have h2 : (n : ℝ) ^ 2 ≤ ((L : ℝ) + 1) * ((q : ℝ) + 1) := by exact_mod_cast h1
    have h3 : y ≤ (L : ℝ) + 1 := (div_le_iff₀ hq1_pos).mpr h2
    linarith
  set u : ℝ := x - (U : ℝ)
  set v : ℝ := y - (L : ℝ)
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hqx : ((q : ℝ) + 1) * x ≤ 2 * (n : ℝ) ^ 2 := by
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hx : x * (q : ℝ) = (n : ℝ) ^ 2 := div_mul_cancel₀ _ (ne_of_gt hq_pos)
    have hx_le : x ≤ (n : ℝ) ^ 2 := by nlinarith only [hq_ge1, hx, hn_pos]
    nlinarith only [hx, hx_le]
  have hqy : ((q : ℝ) + 1) * y = (n : ℝ) ^ 2 := mul_div_cancel₀ _ (ne_of_gt hq1_pos)
  have hqn : (q : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
    have h1 : q + 1 ≤ n := by omega
    have h2 : (q : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    have h3 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith only [h2, h3]
  have hdiff : ((q : ℝ) + 1) * ((U : ℝ) * ((U : ℝ) + 1) - (L : ℝ) * ((L : ℝ) + 1)) / 2 -
      (n : ℝ) ^ 2 * ((U : ℝ) - (L : ℝ)) -
      (((q : ℝ) + 1) * (x ^ 2 - y ^ 2) / 2 - (n : ℝ) ^ 2 * (x - y)) =
      ((q : ℝ) + 1) * x * (1 - 2 * u) / 2 - ((q : ℝ) + 1) * y * (1 - 2 * v) / 2 +
      ((q : ℝ) + 1) * (u ^ 2 - u - v ^ 2 + v) / 2 - (n : ℝ) ^ 2 * (v - u) := by
    have hU : (U : ℝ) = x - u := by linarith
    have hL : (L : ℝ) = y - v := by linarith
    rw [hU, hL]
    ring
  rw [hdiff, abs_le]
  have hqx0 : 0 ≤ ((q : ℝ) + 1) * x := by positivity
  have hu2 : -1 ≤ u ^ 2 - u ∧ u ^ 2 - u ≤ 0 := ⟨by nlinarith only [hu0, hu1], by nlinarith only [hu0, hu1]⟩
  have hv2 : -1 ≤ v ^ 2 - v ∧ v ^ 2 - v ≤ 0 := ⟨by nlinarith only [hv0, hv1], by nlinarith only [hv0, hv1]⟩
  have ha : -(n : ℝ) ^ 2 ≤ ((q : ℝ) + 1) * x * (1 - 2 * u) / 2 ∧
      ((q : ℝ) + 1) * x * (1 - 2 * u) / 2 ≤ (n : ℝ) ^ 2 :=
    ⟨by nlinarith only [hqx0, hqx, hu0, hu1], by nlinarith only [hqx0, hqx, hu0, hu1]⟩
  have hb : -(n : ℝ) ^ 2 ≤ ((q : ℝ) + 1) * y * (1 - 2 * v) / 2 ∧
      ((q : ℝ) + 1) * y * (1 - 2 * v) / 2 ≤ (n : ℝ) ^ 2 :=
    ⟨by nlinarith only [hqy, hv0, hv1], by nlinarith only [hqy, hv0, hv1]⟩
  have hc : -(n : ℝ) ^ 2 ≤ ((q : ℝ) + 1) * (u ^ 2 - u - v ^ 2 + v) / 2 ∧
      ((q : ℝ) + 1) * (u ^ 2 - u - v ^ 2 + v) / 2 ≤ (n : ℝ) ^ 2 :=
    ⟨by nlinarith only [hq1_pos, hqn, hu2.1, hu2.2, hv2.1, hv2.2],
     by nlinarith only [hq1_pos, hqn, hu2.1, hu2.2, hv2.1, hv2.2]⟩
  have hd : -(n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (v - u) ∧ (n : ℝ) ^ 2 * (v - u) ≤ (n : ℝ) ^ 2 :=
    ⟨by nlinarith only [hn_pos, hu0, hu1, hv0, hv1], by nlinarith only [hn_pos, hu0, hu1, hv0, hv1]⟩
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2, sq_nonneg (n : ℝ)]

private lemma sum_telescope (n : ℕ) (hn : 1 ≤ n) :
    ∑ q ∈ Icc 1 (n - 1), (1 / (q : ℝ) - 1 / ((q : ℝ) + 1)) = 1 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h1 : k + 1 - 1 = k := by omega
    rw [h1]
    cases k with
    | zero => omega
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have h2 : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [h2, Finset.sum_insert (by simp)]
      have h3 : m + 1 - 1 = m := by omega
      rw [h3] at ih
      rw [ih]
      push_cast
      ring

private lemma tendsto_main_sum :
    Tendsto (fun n : ℕ => (1 / 2 : ℝ) * ∑ q ∈ Icc 1 (n - 1), 1 / ((q : ℝ) ^ 2 * ((q : ℝ) + 1)))
      atTop (nhds (Real.pi ^ 2 / 12 - 1 / 2)) := by
  have hzeta : Tendsto (fun n : ℕ => ∑ q ∈ range n, (1 : ℝ) / (q : ℝ) ^ 2)
      atTop (nhds (Real.pi ^ 2 / 6)) := hasSum_zeta_two.tendsto_sum_nat
  have htel : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    simpa using tendsto_const_nhds.sub h0
  have hcomb : Tendsto (fun n : ℕ =>
      (1 / 2 : ℝ) * ((∑ q ∈ range n, (1 : ℝ) / (q : ℝ) ^ 2) - (1 - 1 / (n : ℝ))))
      atTop (nhds ((1 / 2 : ℝ) * (Real.pi ^ 2 / 6 - 1))) :=
    (hzeta.sub htel).const_mul (1 / 2 : ℝ)
  have hlim : (1 / 2 : ℝ) * (Real.pi ^ 2 / 6 - 1) = Real.pi ^ 2 / 12 - 1 / 2 := by ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  congr 1
  have hpf : ∑ q ∈ Icc 1 (n - 1), 1 / ((q : ℝ) ^ 2 * ((q : ℝ) + 1)) =
      (∑ q ∈ Icc 1 (n - 1), (1 : ℝ) / (q : ℝ) ^ 2) -
      ∑ q ∈ Icc 1 (n - 1), (1 / (q : ℝ) - 1 / ((q : ℝ) + 1)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    simp only [mem_Icc] at hq
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hpf, sum_telescope n hn]
  congr 1
  have hrange : range n = insert 0 (Icc 1 (n - 1)) := by
    ext q
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp

private lemma tendsto_a_div :
    Tendsto (fun n : ℕ => (OMA.S_oeis_a309341.a n : ℝ) / (n : ℝ) ^ 4)
      atTop (nhds (Real.pi ^ 2 / 12 - 1 / 2)) := by
  set S : ℕ → ℝ := fun n => (1 / 2 : ℝ) * ∑ q ∈ Icc 1 (n - 1), 1 / ((q : ℝ) ^ 2 * ((q : ℝ) + 1))
  have herr : Tendsto (fun n : ℕ => (OMA.S_oeis_a309341.a n : ℝ) / (n : ℝ) ^ 4 - S n)
      atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => (5 : ℝ) / (n : ℝ)) ?_
      (tendsto_const_div_atTop_nhds_zero_nat 5)
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Real.norm_eq_abs]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
    have hrew : (OMA.S_oeis_a309341.a n : ℝ) / (n : ℝ) ^ 4 - S n =
        ((OMA.S_oeis_a309341.a n : ℝ) -
          ∑ q ∈ Icc 1 (n - 1), (n : ℝ) ^ 4 / (2 * (q : ℝ) ^ 2 * ((q : ℝ) + 1))) / (n : ℝ) ^ 4 := by
      simp only [S]
      rw [sub_div, Finset.sum_div]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      field_simp
    rw [hrew, abs_div, abs_of_pos hn4_pos, div_le_iff₀ hn4_pos]
    rw [a_eq_bucket_sum hn, ← Finset.sum_sub_distrib]
    calc |∑ q ∈ Icc 1 (n - 1),
            ((∑ m ∈ bucket n q, (((q : ℝ) + 1) * (m : ℝ) - (n : ℝ) ^ 2)) -
              (n : ℝ) ^ 4 / (2 * (q : ℝ) ^ 2 * ((q : ℝ) + 1)))|
        ≤ ∑ q ∈ Icc 1 (n - 1),
            |(∑ m ∈ bucket n q, (((q : ℝ) + 1) * (m : ℝ) - (n : ℝ) ^ 2)) -
              (n : ℝ) ^ 4 / (2 * (q : ℝ) ^ 2 * ((q : ℝ) + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ Icc 1 (n - 1), (5 * (n : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro q hq
          simp only [mem_Icc] at hq
          exact bucket_error hn hq.1 hq.2
      _ = ((n - 1 : ℕ) : ℝ) * (5 * (n : ℝ) ^ 2) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : n - 1 + 1 - 1 = n - 1 := by omega
          rw [this]
      _ ≤ 5 / (n : ℝ) * (n : ℝ) ^ 4 := by
          have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
          have hsimp : 5 / (n : ℝ) * (n : ℝ) ^ 4 = 5 * (n : ℝ) ^ 3 := by
            field_simp
          rw [hsimp]
          nlinarith
  have hsum : Tendsto (fun n : ℕ => ((OMA.S_oeis_a309341.a n : ℝ) / (n : ℝ) ^ 4 - S n) + S n)
      atTop (nhds (0 + (Real.pi ^ 2 / 12 - 1 / 2))) := herr.add tendsto_main_sum
  simpa using hsum

end OMA.P_oeis_a309341

theorem OMA.solution : type_of% @OMA.S_oeis_a309341.main := by
  refine ⟨Real.pi ^ 2 / 12 - 1 / 2, ?_, ?_, ?_⟩
  · nlinarith [Real.pi_gt_d6]
  · nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  · set c : ℝ := Real.pi ^ 2 / 12 - 1 / 2
    have hc : 0 < c := by
      show 0 < Real.pi ^ 2 / 12 - 1 / 2
      nlinarith [Real.pi_gt_d6]
    rw [Asymptotics.isEquivalent_iff_tendsto_one]
    · have h := OMA.P_oeis_a309341.tendsto_a_div.div_const c
      rw [div_self (ne_of_gt hc)] at h
      refine h.congr (fun n => ?_)
      simp only [Pi.div_apply]
      rw [div_div, mul_comm]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
