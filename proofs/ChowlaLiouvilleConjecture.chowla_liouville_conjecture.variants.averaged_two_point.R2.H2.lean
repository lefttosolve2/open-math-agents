import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R2

/-!
# Proof of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point.R2.H2`

We prove the finite Cauchy-Schwarz correlation shift inequality: for any sequence `a : ℕ → ℝ`
bounded by `1`, and `K N q : ℕ` with `0 < K` and `q + K ≤ N`, writing
`C h = |∑ n ∈ Icc 1 N, a n * a (n + h)|`, we have
`(∑ j ∈ range K, C (q + j + 1))^2 ≤ 2 * K * N^2 + 4 * K * N * (∑ j ∈ range K, C (j + 1)) + K^3 * N`.

Introducing signs `s j ∈ {-1, 1}` matching each shifted correlation and shifting the inner
index to `r = n + j ∈ range (N + K)`, Cauchy-Schwarz splits the square into a first factor
bounded by `N + K ≤ 2 * N` and a Gram sum over `i, j ∈ range K`. The diagonal contributes at
most `K * N`, while each off-diagonal pair `i < j` with `d = j - i` equals the correlation
`C d` truncated by `d` terms, bounded by `C d + d`. Applying `4 * (K - d) * d ≤ K^2` to the
truncation error gives the exact upper bound.
-/

open Finset
open scoped BigOperators

private lemma sum_square_split (f : ℕ → ℕ → ℝ) (hf : ∀ i j, f i j = f j i) (K : ℕ) :
    ∑ i ∈ range K, ∑ j ∈ range K, f i j =
      (∑ i ∈ range K, f i i) +
        2 * ∑ k ∈ range K, ∑ i ∈ range (K - (k + 1)), f i (i + (k + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ (fun i => ∑ j ∈ range (K + 1), f i j),
      Finset.sum_range_succ (fun i => f i i)]
    have h1 : ∑ i ∈ range K, ∑ j ∈ range (K + 1), f i j =
        (∑ i ∈ range K, ∑ j ∈ range K, f i j) + ∑ i ∈ range K, f i K := by
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    have h2 : ∑ j ∈ range (K + 1), f K j = (∑ i ∈ range K, f i K) + f K K := by
      rw [Finset.sum_range_succ]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => hf K i)
    rw [h1, h2, ih]
    have h3 : ∑ k ∈ range (K + 1), ∑ i ∈ range (K + 1 - (k + 1)), f i (i + (k + 1)) =
        (∑ k ∈ range K, ∑ i ∈ range (K - (k + 1)), f i (i + (k + 1))) +
          ∑ i ∈ range K, f i K := by
      rw [Finset.sum_range_succ]
      have hlast : K + 1 - (K + 1) = 0 := Nat.sub_self _
      rw [hlast, Finset.range_zero, Finset.sum_empty, add_zero]
      have hstep : ∀ k ∈ range K,
          ∑ i ∈ range (K + 1 - (k + 1)), f i (i + (k + 1)) =
            (∑ i ∈ range (K - (k + 1)), f i (i + (k + 1))) + f (K - 1 - k) K := by
        intro k hk
        have hkK : k < K := mem_range.mp hk
        have hsub : K + 1 - (k + 1) = (K - (k + 1)) + 1 := by omega
        rw [hsub, Finset.sum_range_succ]
        have heq1 : K - (k + 1) = K - 1 - k := by omega
        have heq2 : K - (k + 1) + (k + 1) = K := by omega
        rw [heq2, heq1]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_bij (fun k _ => K - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [mem_range] at hk₁ hk₂; omega
      · intro i hi; simp only [mem_range] at hi; exact ⟨K - 1 - i, mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [h3]
    ring

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R2.H2 := by
  intro a ha K N q _ hqK
  dsimp only
  let C (h : ℕ) : ℝ := |∑ n ∈ Icc 1 N, a n * a (n + h)|
  let s (j : ℕ) : ℝ :=
    if 0 ≤ ∑ n ∈ Icc 1 N, a n * a (n + (q + j + 1)) then 1 else -1
  have hs_abs (j : ℕ) : |s j| = 1 := by
    dsimp only [s]
    split_ifs <;> norm_num
  have hs_mul (j : ℕ) : C (q + j + 1) = s j * ∑ n ∈ Icc 1 N, a n * a (n + (q + j + 1)) := by
    dsimp only [C, s]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  let g (j r : ℕ) : ℝ := if j < r ∧ r ≤ N + j then a (r - j) else 0
  have hsum_j (j : ℕ) (hj : j ∈ range K) :
      ∑ n ∈ Icc 1 N, a n * a (n + (q + j + 1)) =
        ∑ r ∈ range (N + K), a (r + (q + 1)) * g j r := by
    have hjK : j < K := mem_range.mp hj
    have hfilt : ∑ r ∈ range (N + K), a (r + (q + 1)) * g j r =
        ∑ r ∈ (range (N + K)).filter (fun r => j < r ∧ r ≤ N + j),
          a (r + (q + 1)) * a (r - j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      dsimp only [g]
      split_ifs <;> ring
    rw [hfilt]
    refine Finset.sum_bij (fun n _ => n + j) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [mem_filter, mem_range, mem_Icc] at hn ⊢
      omega
    · intro n₁ _ n₂ _ h
      omega
    · intro r hr
      simp only [mem_filter, mem_range] at hr
      exact ⟨r - j, by simp only [mem_Icc]; omega, by omega⟩
    · intro n _
      have h1 : n + j - j = n := by omega
      have h2 : n + j + (q + 1) = n + (q + j + 1) := by omega
      rw [h1, h2, mul_comm]
  have hLHS : ∑ j ∈ range K, C (q + j + 1) =
      ∑ r ∈ range (N + K), a (r + (q + 1)) * (∑ j ∈ range K, s j * g j r) := by
    calc ∑ j ∈ range K, C (q + j + 1)
        = ∑ j ∈ range K, s j * ∑ r ∈ range (N + K), a (r + (q + 1)) * g j r := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [hs_mul j, hsum_j j hj]
      _ = ∑ j ∈ range K, ∑ r ∈ range (N + K), a (r + (q + 1)) * (s j * g j r) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => by ring)
      _ = ∑ r ∈ range (N + K), ∑ j ∈ range K, a (r + (q + 1)) * (s j * g j r) :=
          Finset.sum_comm
      _ = ∑ r ∈ range (N + K), a (r + (q + 1)) * (∑ j ∈ range K, s j * g j r) := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [← Finset.mul_sum]
  have hCS : (∑ j ∈ range K, C (q + j + 1)) ^ 2 ≤
      (∑ r ∈ range (N + K), (a (r + (q + 1))) ^ 2) *
        (∑ r ∈ range (N + K), (∑ j ∈ range K, s j * g j r) ^ 2) := by
    rw [hLHS]
    exact Finset.sum_mul_sq_le_sq_mul_sq (range (N + K))
      (fun r => a (r + (q + 1))) (fun r => ∑ j ∈ range K, s j * g j r)
  have ha_sq (n : ℕ) : (a n) ^ 2 ≤ 1 := by
    have h := ha n
    nlinarith [sq_abs (a n), abs_nonneg (a n)]
  have hF1 : ∑ r ∈ range (N + K), (a (r + (q + 1))) ^ 2 ≤ 2 * (N : ℝ) := by
    have h1 : ∑ r ∈ range (N + K), (a (r + (q + 1))) ^ 2 ≤
        ∑ _r ∈ range (N + K), (1 : ℝ) :=
      Finset.sum_le_sum (fun r _ => ha_sq (r + (q + 1)))
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
    have hKN : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show K ≤ N by omega)
    push_cast at h1
    linarith
  let G (i j : ℕ) : ℝ := ∑ r ∈ range (N + K), g i r * g j r
  have hF2_eq : ∑ r ∈ range (N + K), (∑ j ∈ range K, s j * g j r) ^ 2 =
      ∑ i ∈ range K, ∑ j ∈ range K, s i * s j * G i j := by
    calc ∑ r ∈ range (N + K), (∑ j ∈ range K, s j * g j r) ^ 2
        = ∑ r ∈ range (N + K), ∑ i ∈ range K, ∑ j ∈ range K,
            (s i * s j) * (g i r * g j r) := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = ∑ i ∈ range K, ∑ r ∈ range (N + K), ∑ j ∈ range K,
            (s i * s j) * (g i r * g j r) := Finset.sum_comm
      _ = ∑ i ∈ range K, ∑ j ∈ range K, ∑ r ∈ range (N + K),
            (s i * s j) * (g i r * g j r) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ i ∈ range K, ∑ j ∈ range K, s i * s j * G i j := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [← Finset.mul_sum]
  have hF2_abs : ∑ r ∈ range (N + K), (∑ j ∈ range K, s j * g j r) ^ 2 ≤
      ∑ i ∈ range K, ∑ j ∈ range K, |G i j| := by
    rw [hF2_eq]
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    calc s i * s j * G i j
        ≤ |s i * s j * G i j| := le_abs_self _
      _ = |s i| * |s j| * |G i j| := by rw [abs_mul, abs_mul]
      _ = |G i j| := by rw [hs_abs i, hs_abs j, one_mul, one_mul]
  have hG_symm (i j : ℕ) : |G i j| = |G j i| := by
    congr 1
    dsimp only [G]
    refine Finset.sum_congr rfl (fun r _ => mul_comm _ _)
  have hG_diag (i : ℕ) (hi : i ∈ range K) : |G i i| ≤ (N : ℝ) := by
    have hiK : i < K := mem_range.mp hi
    have hGe : G i i = ∑ n ∈ Icc 1 N, (a n) ^ 2 := by
      have hfilt : G i i =
          ∑ r ∈ (range (N + K)).filter (fun r => i < r ∧ r ≤ N + i),
            (a (r - i)) ^ 2 := by
        dsimp only [G]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        dsimp only [g]
        split_ifs <;> ring
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun n _ => n + i) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [mem_filter, mem_range, mem_Icc] at hn ⊢
        omega
      · intro n₁ _ n₂ _ h
        omega
      · intro r hr
        simp only [mem_filter, mem_range] at hr
        exact ⟨r - i, by simp only [mem_Icc]; omega, by omega⟩
      · intro n _
        have h1 : n + i - i = n := by omega
        rw [h1]
    have hnonneg : 0 ≤ G i i := by
      rw [hGe]
      exact Finset.sum_nonneg (fun n _ => sq_nonneg _)
    rw [abs_of_nonneg hnonneg, hGe]
    calc ∑ n ∈ Icc 1 N, (a n) ^ 2
        ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := Finset.sum_le_sum (fun n _ => ha_sq n)
      _ = (N : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          exact_mod_cast (show N + 1 - 1 = N by omega)
  have hG_off (i j : ℕ) (hj : j < K) (hij : i < j) :
      |G i j| ≤ C (j - i) + ((j - i : ℕ) : ℝ) := by
    set d := j - i
    have hdN : d ≤ N := by omega
    have hG_eq : G i j = ∑ u ∈ Icc 1 (N - d), a u * a (u + d) := by
      have hfilt : G i j =
          ∑ r ∈ (range (N + K)).filter (fun r => j < r ∧ r ≤ N + i),
            a (r - i) * a (r - j) := by
        dsimp only [G]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        dsimp only [g]
        by_cases h1 : j < r ∧ r ≤ N + i
        · have h2 : i < r ∧ r ≤ N + i := ⟨by omega, h1.2⟩
          have h3 : j < r ∧ r ≤ N + j := ⟨h1.1, by omega⟩
          simp [h1, h2, h3]
        · have hnot : ¬((i < r ∧ r ≤ N + i) ∧ (j < r ∧ r ≤ N + j)) := by omega
          split_ifs <;> simp_all
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun u _ => u + j) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [mem_filter, mem_range, mem_Icc] at hu ⊢
        omega
      · intro u₁ _ u₂ _ h
        omega
      · intro r hr
        simp only [mem_filter, mem_range] at hr
        exact ⟨r - j, by simp only [mem_Icc]; omega, by omega⟩
      · intro u _
        have h1 : u + j - i = u + d := by omega
        have h2 : u + j - j = u := by omega
        rw [h1, h2, mul_comm]
    have hsplit : Icc 1 N = Icc 1 (N - d) ∪ Ioc (N - d) N := by
      ext u
      simp only [mem_Icc, mem_union, mem_Ioc]
      omega
    have hdisj : Disjoint (Icc 1 (N - d)) (Ioc (N - d) N) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [mem_Icc, mem_Ioc] at hu1 hu2
      omega
    have hsum_split : ∑ u ∈ Icc 1 N, a u * a (u + d) =
        (∑ u ∈ Icc 1 (N - d), a u * a (u + d)) +
          (∑ u ∈ Ioc (N - d) N, a u * a (u + d)) := by
      rw [hsplit, Finset.sum_union hdisj]
    have htail : |∑ u ∈ Ioc (N - d) N, a u * a (u + d)| ≤ (d : ℝ) := by
      calc |∑ u ∈ Ioc (N - d) N, a u * a (u + d)|
          ≤ ∑ u ∈ Ioc (N - d) N, |a u * a (u + d)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u ∈ Ioc (N - d) N, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun u _ => ?_)
            rw [abs_mul]
            have h1 := ha u
            have h2 := ha (u + d)
            nlinarith [abs_nonneg (a u), abs_nonneg (a (u + d))]
        _ = (d : ℝ) := by
            simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
            exact_mod_cast (show N - (N - d) = d by omega)
    rw [hG_eq]
    have hsub : ∑ u ∈ Icc 1 (N - d), a u * a (u + d) =
        (∑ u ∈ Icc 1 N, a u * a (u + d)) + -(∑ u ∈ Ioc (N - d) N, a u * a (u + d)) := by
      linarith
    rw [hsub]
    have htri : |(∑ u ∈ Icc 1 N, a u * a (u + d)) +
        -(∑ u ∈ Ioc (N - d) N, a u * a (u + d))| ≤
        |∑ u ∈ Icc 1 N, a u * a (u + d)| + |∑ u ∈ Ioc (N - d) N, a u * a (u + d)| := by
      calc |(∑ u ∈ Icc 1 N, a u * a (u + d)) + -(∑ u ∈ Ioc (N - d) N, a u * a (u + d))|
          ≤ |∑ u ∈ Icc 1 N, a u * a (u + d)| + |-(∑ u ∈ Ioc (N - d) N, a u * a (u + d))| :=
            abs_add_le _ _
        _ = |∑ u ∈ Icc 1 N, a u * a (u + d)| + |∑ u ∈ Ioc (N - d) N, a u * a (u + d)| := by
            rw [abs_neg]
    dsimp only [C]
    linarith
  have hdiag_sum : ∑ i ∈ range K, |G i i| ≤ (K : ℝ) * (N : ℝ) := by
    calc ∑ i ∈ range K, |G i i|
        ≤ ∑ _i ∈ range K, (N : ℝ) := Finset.sum_le_sum hG_diag
      _ = (K : ℝ) * (N : ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hoff_sum :
      2 * ∑ k ∈ range K, ∑ i ∈ range (K - (k + 1)), |G i (i + (k + 1))| ≤
        2 * (K : ℝ) * (∑ k ∈ range K, C (k + 1)) + (K : ℝ) ^ 3 / 2 := by
    have hinner (k : ℕ) (hk : k ∈ range K) :
        ∑ i ∈ range (K - (k + 1)), |G i (i + (k + 1))| ≤
          ((K - (k + 1) : ℕ) : ℝ) * C (k + 1) +
            ((K - (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have hkK : k < K := mem_range.mp hk
      calc ∑ i ∈ range (K - (k + 1)), |G i (i + (k + 1))|
          ≤ ∑ _i ∈ range (K - (k + 1)), (C (k + 1) + ((k + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hi' : i < K - (k + 1) := mem_range.mp hi
            have h1 := hG_off i (i + (k + 1)) (by omega) (by omega)
            have h2 : i + (k + 1) - i = k + 1 := by omega
            rwa [h2] at h1
        _ = ((K - (k + 1) : ℕ) : ℝ) * (C (k + 1) + ((k + 1 : ℕ) : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ((K - (k + 1) : ℕ) : ℝ) * C (k + 1) +
              ((K - (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by ring
    have hsum1 : ∑ k ∈ range K, ((K - (k + 1) : ℕ) : ℝ) * C (k + 1) ≤
        (K : ℝ) * ∑ k ∈ range K, C (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hle : ((K - (k + 1) : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K (k + 1)
      have hC0 : 0 ≤ C (k + 1) := abs_nonneg _
      exact mul_le_mul_of_nonneg_right hle hC0
    have hsum2 : ∑ k ∈ range K, ((K - (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤
        (K : ℝ) ^ 3 / 4 := by
      have hterm (k : ℕ) (hk : k ∈ range K) :
          ((K - (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 / 4 := by
        have hkK : k + 1 ≤ K := mem_range.mp hk
        have hcast : ((K - (k + 1) : ℕ) : ℝ) = (K : ℝ) - ((k + 1 : ℕ) : ℝ) :=
          Nat.cast_sub hkK
        rw [hcast]
        nlinarith [sq_nonneg ((K : ℝ) - 2 * ((k + 1 : ℕ) : ℝ))]
      calc ∑ k ∈ range K, ((K - (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)
          ≤ ∑ _k ∈ range K, ((K : ℝ) ^ 2 / 4) := Finset.sum_le_sum hterm
        _ = (K : ℝ) * ((K : ℝ) ^ 2 / 4) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (K : ℝ) ^ 3 / 4 := by ring
    have htot := Finset.sum_le_sum hinner
    rw [Finset.sum_add_distrib] at htot
    linarith
  have hF2 : ∑ r ∈ range (N + K), (∑ j ∈ range K, s j * g j r) ^ 2 ≤
      (K : ℝ) * (N : ℝ) + 2 * (K : ℝ) * (∑ j ∈ range K, C (j + 1)) + (K : ℝ) ^ 3 / 2 := by
    calc ∑ r ∈ range (N + K), (∑ j ∈ range K, s j * g j r) ^ 2
        ≤ ∑ i ∈ range K, ∑ j ∈ range K, |G i j| := hF2_abs
      _ = (∑ i ∈ range K, |G i i|) +
            2 * ∑ k ∈ range K, ∑ i ∈ range (K - (k + 1)), |G i (i + (k + 1))| :=
          sum_square_split (fun i j => |G i j|) hG_symm K
      _ ≤ (K : ℝ) * (N : ℝ) + 2 * (K : ℝ) * (∑ j ∈ range K, C (j + 1)) + (K : ℝ) ^ 3 / 2 := by
          linarith
  have hF2_nonneg : 0 ≤ ∑ r ∈ range (N + K), (∑ j ∈ range K, s j * g j r) ^ 2 :=
    Finset.sum_nonneg (fun r _ => sq_nonneg _)
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hRHS_eq : (2 * (N : ℝ)) *
      ((K : ℝ) * (N : ℝ) + 2 * (K : ℝ) * (∑ j ∈ range K, C (j + 1)) + (K : ℝ) ^ 3 / 2) =
      2 * (K : ℝ) * (N : ℝ) ^ 2 + 4 * (K : ℝ) * (N : ℝ) * (∑ j ∈ range K, C (j + 1)) +
        (K : ℝ) ^ 3 * (N : ℝ) := by ring
  have hmul : (∑ r ∈ range (N + K), (a (r + (q + 1))) ^ 2) *
        (∑ r ∈ range (N + K), (∑ j ∈ range K, s j * g j r) ^ 2) ≤
      (2 * (N : ℝ)) *
        ((K : ℝ) * (N : ℝ) + 2 * (K : ℝ) * (∑ j ∈ range K, C (j + 1)) + (K : ℝ) ^ 3 / 2) :=
    mul_le_mul hF1 hF2 hF2_nonneg (by linarith)
  exact hCS.trans (hmul.trans_eq hRHS_eq)
