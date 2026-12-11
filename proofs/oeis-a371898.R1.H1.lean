import OMAReductions.R_oeis_a371898_R1

-- Step oeis-a371898.R1.H1: hypothesis H1 of reduction oeis-a371898.R1
-- Credit: @josephabickel
-- H1 := (∀ k : ℕ, PowerSeries.mk (fun n => (T n k : ℚ) / (n.factorial : ℚ)) * ∏ i ∈ Finset.range (k + 1), (1 - (i : PowerSeries ℚ) * PowerSeries.X) = (k.factorial : PowerSeries ℚ) * PowerSeries.X ^ k * PowerSeries.exp ℚ)

open OMA.S_oeis_a371898

private noncomputable def E (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (T n k : ℚ) / (n.factorial : ℚ))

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

private lemma E_zero : E 0 = PowerSeries.exp ℚ := by
  ext n
  simp [E, T, PowerSeries.coeff_exp, one_div]

private lemma E_succ_rec (k : ℕ) :
    E (k + 1) = PowerSeries.C ((k + 1 : ℕ) : ℚ) * PowerSeries.X * (E k + E (k + 1)) := by
  ext n
  cases n with
  | zero =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
    simp [E, T]
  | succ n =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_add]
    simp only [E, PowerSeries.coeff_mk, T_succ_succ, Nat.factorial_succ]
    push_cast
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn1, hnf]

private lemma E_succ_mul (k : ℕ) :
    E (k + 1) * (1 - ((k + 1 : ℕ) : PowerSeries ℚ) * PowerSeries.X) =
      ((k + 1 : ℕ) : PowerSeries ℚ) * PowerSeries.X * E k := by
  have hrec := E_succ_rec k
  have hcast : PowerSeries.C ((k + 1 : ℕ) : ℚ) = ((k + 1 : ℕ) : PowerSeries ℚ) := by
    simp
  rw [hcast] at hrec
  linear_combination hrec

theorem OMA.solution : OMA.R_oeis_a371898_R1.H1 := by
  intro k
  change E k * ∏ i ∈ Finset.range (k + 1), (1 - (i : PowerSeries ℚ) * PowerSeries.X) =
    (k.factorial : PowerSeries ℚ) * PowerSeries.X ^ k * PowerSeries.exp ℚ
  induction k with
  | zero =>
    simp [E_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ]
    calc E (k + 1) * ((∏ i ∈ Finset.range (k + 1), (1 - (i : PowerSeries ℚ) * PowerSeries.X)) *
            (1 - ((k + 1 : ℕ) : PowerSeries ℚ) * PowerSeries.X))
        = (E (k + 1) * (1 - ((k + 1 : ℕ) : PowerSeries ℚ) * PowerSeries.X)) *
            ∏ i ∈ Finset.range (k + 1), (1 - (i : PowerSeries ℚ) * PowerSeries.X) := by ring
      _ = (((k + 1 : ℕ) : PowerSeries ℚ) * PowerSeries.X * E k) *
            ∏ i ∈ Finset.range (k + 1), (1 - (i : PowerSeries ℚ) * PowerSeries.X) := by
          rw [E_succ_mul]
      _ = ((k + 1 : ℕ) : PowerSeries ℚ) * PowerSeries.X *
            (E k * ∏ i ∈ Finset.range (k + 1), (1 - (i : PowerSeries ℚ) * PowerSeries.X)) := by ring
      _ = ((k + 1 : ℕ) : PowerSeries ℚ) * PowerSeries.X *
            ((k.factorial : PowerSeries ℚ) * PowerSeries.X ^ k * PowerSeries.exp ℚ) := by
          rw [ih]
      _ = (((k + 1).factorial : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (k + 1) * PowerSeries.exp ℚ := by
          rw [Nat.factorial_succ, pow_succ]
          push_cast
          ring
