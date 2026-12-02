import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H3_R1

-- Credit: @Oceanswave

/-!
# Proof of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R5.H3.R1.H1`

Splits the `(p * 1_{p∣n} - 1)`-weighted sum over `Icc 1 N` into `p` times the filtered sum over
multiples of `p` minus the unweighted sum, reindexes `(Icc 1 N).filter (p ∣ ·)` via `m ↦ p * m`
from `Icc 1 (N / p)`, and uses `liouville (p * x) = -liouville x` together with `(-1) ^ k = 1`
for even `k`.
-/

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H3_R1.H1 := by
  intro k hk g a p N hp
  let F : ℕ → ℝ := fun n =>
    (ArithmeticFunction.liouville n : ℝ) *
      ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ)
  have hsplit : ∑ n ∈ Finset.Icc (1 : ℕ) N,
      ((p : ℝ) * (if p ∣ n then 1 else 0) - 1) *
        (ArithmeticFunction.liouville n : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ) =
      (p : ℝ) * (∑ n ∈ (Finset.Icc (1 : ℕ) N).filter (fun n => p ∣ n), F n) -
        ∑ n ∈ Finset.Icc (1 : ℕ) N, F n := by
    have hterm : ∀ n : ℕ,
        ((p : ℝ) * (if p ∣ n then 1 else 0) - 1) *
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ) =
        (p : ℝ) * (if p ∣ n then F n else 0) - F n := by
      intro n
      dsimp only [F]
      by_cases hd : p ∣ n
      · rw [if_pos hd, if_pos hd]
        ring
      · rw [if_neg hd, if_neg hd]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  have hfilt : (Finset.Icc (1 : ℕ) N).filter (fun n => p ∣ n) =
      (Finset.Icc (1 : ℕ) (N / p)).image (fun m => p * m) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, ⟨m, rfl⟩⟩
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hn1
        omega
      have hmp : m ≤ N / p :=
        (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact hnN)
      exact ⟨m, ⟨hm1, hmp⟩, rfl⟩
    · rintro ⟨m, ⟨hm1, hmp⟩, rfl⟩
      have hpm1 : 1 ≤ p * m := Nat.mul_pos hp.pos hm1
      have hpmN : p * m ≤ N := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hp.pos).mp hmp
      exact ⟨⟨hpm1, hpmN⟩, dvd_mul_right p m⟩
  have hp_liouv : (ArithmeticFunction.liouville p : ℝ) = -1 := by
    rw [ArithmeticFunction.liouville_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp,
      pow_one]
    norm_num
  have hFmul : ∀ m : ℕ, F (p * m) =
      -((ArithmeticFunction.liouville m : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (m + a * g i) : ℝ)) := by
    intro m
    dsimp only [F]
    have hl1 : (ArithmeticFunction.liouville (p * m) : ℝ) =
        -(ArithmeticFunction.liouville m : ℝ) := by
      rw [ArithmeticFunction.liouville_apply_mul, Int.cast_mul, hp_liouv]
      ring
    have hprod : ∏ i : Fin k, (ArithmeticFunction.liouville (p * m + a * p * g i) : ℝ) =
        ∏ i : Fin k, (ArithmeticFunction.liouville (m + a * g i) : ℝ) := by
      have hfac : ∀ i : Fin k,
          (ArithmeticFunction.liouville (p * m + a * p * g i) : ℝ) =
            (-1 : ℝ) * (ArithmeticFunction.liouville (m + a * g i) : ℝ) := by
        intro i
        have harg : p * m + a * p * g i = p * (m + a * g i) := by ring
        rw [harg, ArithmeticFunction.liouville_apply_mul, Int.cast_mul, hp_liouv]
      simp_rw [hfac]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hk.neg_one_pow, one_mul]
    rw [hl1, hprod]
    ring
  rw [hsplit, hfilt, Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hp.ne_zero hxy)]
  simp_rw [hFmul]
  rw [Finset.sum_neg_distrib]
  ring
