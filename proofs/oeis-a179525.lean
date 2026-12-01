import OMAStatements.S_oeis_a179525

-- Problem: A179525
-- Credit: @thejaytang

namespace A179525Proof
open PowerSeries Finset OMA.S_oeis_a179525

private abbrev Series := PowerSeries ℤ

private noncomputable def q : Series := 1 + X

private lemma q_mul_u : q * u = 1 := by
  unfold q
  rw [add_mul, one_mul]
  ext n
  cases n with
  | zero => simp [u]
  | succ n =>
    simp only [map_add, coeff_succ_X_mul, coeff_one, Nat.succ_ne_zero, ↓reduceIte,
      u, coeff_mk, pow_succ]
    ring

private lemma x_dvd_q_pow_sub_one (k : ℕ) : (X : Series) ∣ q ^ k - 1 := by
  rw [X_dvd_iff]
  simp [q]

private lemma x_dvd_one_sub_u_pow (k : ℕ) : (X : Series) ∣ 1 - u ^ k := by
  have hu : constantCoeff u = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [u]
  rw [X_dvd_iff]
  simp [hu]

private lemma T0_zero : T0 0 = 1 := by simp [T0]

private lemma T0_succ (n : ℕ) : T0 (n + 1) = T0 n * (q ^ (n + 1) - 1) :=
  prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)) _

private lemma T0_order (n : ℕ) : (X : Series) ^ n ∣ T0 n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [T0_succ, pow_succ]
    exact mul_dvd_mul ih (x_dvd_q_pow_sub_one (n + 1))

private lemma coeff_sum_T0 (m N : ℕ) (hN : m + 1 ≤ N) :
    (∑ n ∈ range N, T0 n).coeff m = a m := by
  rw [a, map_sum, map_sum]
  refine (sum_subset (range_mono hN) ?_).symm
  intro n _ hn
  rw [mem_range] at hn
  exact X_pow_dvd_iff.mp (T0_order n) m (by omega)

private lemma even_product (n : ℕ) :
    (∏ k ∈ Icc 1 (2 * n), (1 - q ^ k)) = T0 (2 * n) := by
  calc
    _ = ∏ k ∈ Icc 1 (2 * n), -(q ^ k - 1) := by simp only [neg_sub]
    _ = _ := by
      rw [prod_neg, Nat.card_Icc, Nat.add_sub_cancel, pow_mul]
      norm_num [T0, q]

private lemma pair_T0 (n : ℕ) : T0 (2 * n) + T0 (2 * n + 1) = T2 n := by
  rw [T0_succ]
  change _ = q ^ (2 * n + 1) * ∏ k ∈ Icc 1 (2 * n), (1 - q ^ k)
  rw [even_product]
  ring

private lemma sum_T2 (N : ℕ) :
    (∑ n ∈ range N, T2 n) = ∑ n ∈ range (2 * N), T0 n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    have h : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
    rw [h, sum_range_succ, sum_range_succ, add_assoc, pair_T0]

private lemma coeff_sum_T2 (m : ℕ) :
    (∑ n ∈ range (m + 1), T2 n).coeff m = a m := by
  rw [sum_T2]
  exact coeff_sum_T0 m _ (by omega)

-- A shifted product gives a contiguous relation for the first series.

private noncomputable def leftProduct (k n : ℕ) : Series :=
  ∏ i ∈ range n, (1 - u ^ (k + i))

private noncomputable def rightProduct (n : ℕ) : Series :=
  ∏ i ∈ range n, (1 + u ^ (i + 1))

private noncomputable def product (k n : ℕ) : Series :=
  leftProduct k n * rightProduct n

private noncomputable def weightedTerm (k n : ℕ) : Series :=
  u ^ (k + n) * product k n

private noncomputable def weightedSum (N k : ℕ) : Series :=
  ∑ n ∈ range N, weightedTerm k n

private lemma leftProduct_head (k n : ℕ) :
    leftProduct k (n + 1) = (1 - u ^ k) * leftProduct (k + 1) n := by
  unfold leftProduct
  rw [prod_range_succ', mul_comm, Nat.add_zero]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [show k + (i + 1) = k + 1 + i by omega]

private lemma leftProduct_last (k n : ℕ) :
    leftProduct k (n + 1) = leftProduct k n * (1 - u ^ (k + n)) :=
  prod_range_succ _ _

private lemma rightProduct_last (n : ℕ) :
    rightProduct (n + 1) = rightProduct n * (1 + u ^ (n + 1)) :=
  prod_range_succ _ _

private lemma product_order (k n : ℕ) : (X : Series) ^ n ∣ product k n := by
  apply dvd_mul_of_dvd_left _ (rightProduct n)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [leftProduct_last, pow_succ]
    exact mul_dvd_mul ih (x_dvd_one_sub_u_pow (k + n))

private lemma product_one (n : ℕ) :
    product 1 n = ∏ i ∈ Icc 1 n, (1 - u ^ (2 * i)) := by
  induction n with
  | zero => simp [product, leftProduct, rightProduct]
  | succ n ih =>
    rw [prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ← ih]
    unfold product
    rw [leftProduct_last, rightProduct_last, Nat.add_comm 1 n, two_mul, pow_add]
    ring

private lemma weightedSum_one (N : ℕ) : weightedSum N 1 = ∑ n ∈ range N, T1 n := by
  apply sum_congr rfl
  intro n _
  unfold weightedTerm T1
  rw [product_one, Nat.add_comm 1 n]

private lemma weightedTerm_sub_next (k n : ℕ) :
    weightedTerm k n - (q ^ k - 1) * weightedTerm (k + 1) n =
      product k n - product k (n + 1) := by
  have hpow : q ^ k * u ^ k = 1 := by rw [← mul_pow, q_mul_u, one_pow]
  have hcancel : (q ^ k - 1) * u ^ (k + 1 + n) = (1 - u ^ k) * u ^ (n + 1) := by
    rw [show k + 1 + n = k + (n + 1) by omega, pow_add, ← mul_assoc, sub_mul,
      hpow, one_mul]
  calc
    _ = (u ^ (k + n) * leftProduct k n -
        u ^ (n + 1) * leftProduct k (n + 1)) * rightProduct n := by
      unfold weightedTerm product
      rw [← mul_assoc (q ^ k - 1), hcancel, leftProduct_head]
      ring
    _ = _ := by
      unfold product
      rw [rightProduct_last, leftProduct_last]
      ring

private lemma weightedSum_sub_next (N k : ℕ) :
    weightedSum N k - (q ^ k - 1) * weightedSum N (k + 1) =
      1 - product k N := by
  unfold weightedSum
  rw [mul_sum, ← sum_sub_distrib]
  simp_rw [weightedTerm_sub_next]
  rw [sum_range_sub' (product k)]
  simp [product, leftProduct, rightProduct]

-- Multiplying by T0 k turns the contiguous relation into a second telescoping sum.
-- Both boundary terms are divisible by X ^ N.
private lemma weightedSum_sub_T0 (N : ℕ) :
    (X : Series) ^ N ∣ weightedSum N 1 - ∑ k ∈ range N, T0 k := by
  have hsum : (X : Series) ^ N ∣
      ∑ k ∈ range N,
        (T0 k * weightedSum N (k + 1) - T0 (k + 1) * weightedSum N (k + 2) - T0 k) := by
    apply dvd_sum
    intro k _
    have hterm :
        T0 k * weightedSum N (k + 1) - T0 (k + 1) * weightedSum N (k + 2) - T0 k =
          -(T0 k * product (k + 1) N) := by
      rw [T0_succ]
      linear_combination T0 k * weightedSum_sub_next N (k + 1)
    rw [hterm, dvd_neg]
    exact dvd_mul_of_dvd_right (product_order (k + 1) N) (T0 k)
  rw [sum_sub_distrib, sum_range_sub' (fun k => T0 k * weightedSum N (k + 1)),
    T0_zero, one_mul] at hsum
  have htail := dvd_mul_of_dvd_left (T0_order N) (weightedSum N (N + 1))
  convert dvd_add hsum htail using 1
  ring

private lemma coeff_sum_T1 (m : ℕ) :
    (∑ n ∈ range (m + 1), T1 n).coeff m = a m := by
  have h := X_pow_dvd_iff.mp (weightedSum_sub_T0 (m + 1)) m (Nat.lt_succ_self m)
  rw [weightedSum_one, map_sub, sub_eq_zero] at h
  exact h

end A179525Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a179525.main := by
  intro m
  exact ⟨A179525Proof.coeff_sum_T1 m, A179525Proof.coeff_sum_T2 m⟩
