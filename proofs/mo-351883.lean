import OMAStatements.S_mo_351883

open PowerSeries Finset

private lemma recurrence_ps (a : ℕ → ℕ → ℝ)
    (hrec : ∀ n k, a (n + 1) (k + 1) =
      ∑ i ∈ range (n + 1), ((n.factorial : ℝ) / i.factorial) * a i k) (n : ℕ) :
    PowerSeries.mk (a (n + 1)) =
      (C (n : ℝ) + X) * PowerSeries.mk (a n) +
        C (a (n + 1) 0 - (n : ℝ) * a n 0) := by
  ext m
  cases m with
  | zero =>
    simp
  | succ k =>
    have hcoeff : coeff (k + 1) (PowerSeries.mk (a (n + 1))) = a (n + 1) (k + 1) := by simp
    have hrhs : coeff (k + 1) ((C (n : ℝ) + X) * PowerSeries.mk (a n) +
        C (a (n + 1) 0 - (n : ℝ) * a n 0)) =
        (n : ℝ) * a n (k + 1) + a n k := by
      rw [map_add, coeff_C, if_neg (Nat.succ_ne_zero k), add_zero]
      rw [add_mul, map_add, coeff_C_mul, PowerSeries.coeff_mk, coeff_succ_X_mul,
        PowerSeries.coeff_mk]
    rw [hcoeff, hrhs, hrec n k, sum_range_succ]
    have hnn : (n.factorial : ℝ) / (n.factorial : ℝ) * a n k = a n k := by
      have hpos : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp
    cases n with
    | zero =>
      simp
    | succ m =>
      have hm := hrec m k
      have hsum : ∑ i ∈ range (m + 1), ((Nat.factorial (m + 1) : ℝ) / i.factorial) * a i k =
          ((m + 1 : ℕ) : ℝ) * a (m + 1) (k + 1) := by
        rw [hm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.factorial_succ, Nat.cast_mul]
        ring
      rw [hsum, hnn]

theorem OMA.solution : type_of% @OMA.S_mo_351883.main := by
  intro a _h00 hrec n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [recurrence_ps a hrec n, ih]
    rw [Finset.prod_range_succ (fun j => C (j : ℝ) + X) n]
    rw [Finset.sum_range_succ]
    have hsum : (C (n : ℝ) + X) *
        (∑ i ∈ range n, C (a (i + 1) 0 - (i : ℝ) * a i 0) * ∏ j ∈ Ico (i + 1) n, (C (j : ℝ) + X)) =
        ∑ i ∈ range n, C (a (i + 1) 0 - (i : ℝ) * a i 0) *
          ∏ j ∈ Ico (i + 1) (n + 1), (C (j : ℝ) + X) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i + 1 ≤ n := Finset.mem_range.mp hi
      have hprod : ∏ j ∈ Ico (i + 1) (n + 1), (C (j : ℝ) + X) =
          (∏ j ∈ Ico (i + 1) n, (C (j : ℝ) + X)) * (C (n : ℝ) + X) :=
        Finset.prod_Ico_succ_top hi' (fun j => C (j : ℝ) + X)
      rw [hprod]
      ring
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
    rw [mul_add, hsum]
    ring
