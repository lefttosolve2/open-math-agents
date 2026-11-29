import OMAStatements.S_mo_487937

/-!
# Closed form expression for the following Polynomial

Source: https://mathoverflow.net/questions/487937
Credit: @marcusbuffett

Proof: We establish two binomial hockey-stick identities by induction on `i` and
then prove the closed form `(rho n).coeff k = ((n + k).choose (2 * k) : ℤ)` by
strong induction on `n`.
-/

open Polynomial OMA.S_mo_487937

private lemma hockey_stick (i k : ℕ) :
    ∑ m ∈ Finset.range (i + 1), (m + k).choose (2 * k) =
      (i + k + 1).choose (2 * k + 1) := by
  induction i with
  | zero =>
    simp only [Finset.sum_range_one, zero_add]
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : i + 1 + k + 1 = (i + k + 1) + 1 := by omega
    have h2 : i + 1 + k = i + k + 1 := by omega
    rw [h1, h2, add_comm, ← Nat.choose_succ_succ]

private lemma weighted_hockey_stick (i k : ℕ) :
    ∑ m ∈ Finset.range (i + 1), (i + 1 - m) * (m + k).choose (2 * k) =
      (i + 1 + (k + 1)).choose (2 * (k + 1)) := by
  induction i with
  | zero =>
    simp only [Finset.sum_range_one, zero_add, tsub_zero, one_mul]
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  | succ i ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ m ∈ Finset.range (i + 1), (i + 1 + 1 - m) * (m + k).choose (2 * k) =
        ∑ m ∈ Finset.range (i + 1), (i + 1 - m) * (m + k).choose (2 * k) +
        ∑ m ∈ Finset.range (i + 1), (m + k).choose (2 * k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m < i + 1 := Finset.mem_range.mp hm
      have : i + 1 + 1 - m = (i + 1 - m) + 1 := by omega
      rw [this, add_mul, one_mul]
    rw [hsplit, ih]
    have htail :
        (i + 1 + 1 - (i + 1)) * (i + 1 + k).choose (2 * k) = (i + 1 + k).choose (2 * k) := by
      simp
    rw [htail, add_assoc, ← Finset.sum_range_succ, hockey_stick (i + 1) k]
    have h1 : i + 1 + (k + 1) = i + 1 + k + 1 := by omega
    have h2 : i + 1 + 1 + (k + 1) = (i + 1 + k + 1) + 1 := by omega
    have h3 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, h2, h3, add_comm, ← Nat.choose_succ_succ]

theorem OMA.solution : type_of% @OMA.S_mo_487937.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    cases n with
    | zero =>
      simp only [rho, zero_add]
      cases k with
      | zero => simp
      | succ k =>
        simp [coeff_one, Nat.choose_eq_zero_of_lt (show k + 1 < 2 * (k + 1) by omega)]
    | succ i =>
      rw [rho, coeff_add, finsetSum_coeff]
      cases k with
      | zero =>
        simp [mul_assoc]
      | succ k =>
        simp only [coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add]
        have hterm : ∀ j : Fin (i + 1),
            (C (((j : ℕ) : ℤ) + 1) * X * rho (i - j)).coeff (k + 1) =
              ((((j : ℕ) + 1) * (i - (j : ℕ) + k).choose (2 * k) : ℕ) : ℤ) := by
          intro j
          rw [mul_assoc, coeff_C_mul, coeff_X_mul, ih (i - j) (by omega) k]
          push_cast
          ring
        simp_rw [hterm]
        rw [Fin.sum_univ_eq_sum_range (fun j => (((j + 1) * (i - j + k).choose (2 * k) : ℕ) : ℤ))]
        rw [← Nat.cast_sum]
        congr 1
        have hrefl :
            ∑ j ∈ Finset.range (i + 1), (j + 1) * (i - j + k).choose (2 * k) =
              ∑ j ∈ Finset.range (i + 1),
                (i + 1 - (i + 1 - 1 - j)) * ((i + 1 - 1 - j) + k).choose (2 * k) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j < i + 1 := Finset.mem_range.mp hj
          have h1 : i + 1 - (i + 1 - 1 - j) = j + 1 := by omega
          have h2 : i + 1 - 1 - j = i - j := by omega
          rw [h1, h2]
        rw [hrefl,
          Finset.sum_range_reflect (fun m => (i + 1 - m) * (m + k).choose (2 * k)) (i + 1)]
        exact weighted_hockey_stick i k
