import OMAReductions.R_oeis_a371898_R1

-- Step oeis-a371898.R1.H2: hypothesis H2 of reduction oeis-a371898.R1
-- Credit: @josephabickel
-- H2 := ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * (T n k : ℤ) = (numDerangements n : ℤ)

open OMA.S_oeis_a371898

private lemma T_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → T n k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, _ + 1, h => by simp [T, h]

private lemma T_succ_succ (n k : ℕ) :
    T (n + 1) (k + 1) = (n + 1) * (k + 1) * (T n k + T n (k + 1)) := by
  conv_lhs => unfold T
  split_ifs with h
  · rw [T_eq_zero_of_lt (by omega : n < k), T_eq_zero_of_lt (by omega : n < k + 1)]
    simp
  · rfl

private lemma numDerangements_succ_int (n : ℕ) :
    (numDerangements (n + 1) : ℤ) = (n + 1 : ℤ) * (numDerangements n : ℤ) + (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => simp [numDerangements]
  | succ n ih =>
    have hrec : (numDerangements (n + 2) : ℤ) =
        ((n + 1 : ℕ) : ℤ) * ((numDerangements n : ℤ) + (numDerangements (n + 1) : ℤ)) := by
      exact_mod_cast numDerangements_add_two n
    push_cast at hrec
    have hpow : (-1 : ℤ) ^ (n + 2) = -((-1 : ℤ) ^ (n + 1)) := by
      rw [pow_succ]; ring
    push_cast
    linear_combination hrec - ih - hpow

private def D (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * (T n k : ℤ)

private lemma D_succ (n : ℕ) :
    D (n + 1) = (n + 1 : ℤ) * D n + (-1 : ℤ) ^ (n + 1) := by
  unfold D
  rw [Finset.sum_range_succ']
  have h0 : (-1 : ℤ) ^ (n + 1 - 0) * (T (n + 1) 0 : ℤ) = (-1 : ℤ) ^ (n + 1) := by
    simp [T]
  rw [h0]
  have hmain :
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + 1 - (k + 1)) * (T (n + 1) (k + 1) : ℤ) =
      (n + 1 : ℤ) * ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) * (T n j : ℤ) := by
    have hstep :
        ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + 1 - (k + 1)) * (T (n + 1) (k + 1) : ℤ) =
        (n + 1 : ℤ) *
          ((∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * ((k + 1 : ℤ) * (T n k : ℤ))) +
           (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * ((k + 1 : ℤ) * (T n (k + 1) : ℤ)))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Nat.succ_sub_succ, T_succ_succ]
      push_cast
      ring
    rw [hstep]
    congr 1
    have hS2 :
        ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * ((k + 1 : ℤ) * (T n (k + 1) : ℤ)) =
        -(∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) * ((j : ℤ) * (T n j : ℤ))) := by
      rw [Finset.sum_range_succ, T_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      rw [Finset.sum_range_succ' (fun j => (-1 : ℤ) ^ (n - j) * ((j : ℤ) * (T n j : ℤ)))]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.mem_range] at hk
      have hpow : (-1 : ℤ) ^ (n - k) = -((-1 : ℤ) ^ (n - (k + 1))) := by
        rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ]
        ring
      rw [hpow]
      push_cast
      ring
    rw [hS2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [hmain]

theorem OMA.solution : OMA.R_oeis_a371898_R1.H2 := by
  intro n
  change D n = (numDerangements n : ℤ)
  induction n with
  | zero => simp [D, T, numDerangements]
  | succ n ih =>
    rw [D_succ, ih, numDerangements_succ_int]
