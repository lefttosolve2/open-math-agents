import OMAStatements.S_oeis_a350557
import Mathlib

open OMA.S_oeis_a350557 Finset

private lemma df_succ (n : ℕ) : df (n + 1) = (2 * (n : ℚ) + 1) * df n := by
  unfold df
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ,
    Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp [pow_succ]
  ring

private def cc (k i : ℕ) : ℚ :=
  ((i - 1).choose (k - 1) : ℚ) * 2 ^ i * (i.factorial : ℚ) / ((2 * i).factorial : ℚ)

private lemma T_pos (n k : ℕ) (hk : k ≠ 0) : T n k = (∑ i ∈ Icc k n, cc k i) * df n := by
  simp [T, cc, hk]

private lemma T_zero_lt {n k : ℕ} (h : n < k) : T n k = 0 := by
  simp [T_pos _ _ (show k ≠ 0 by omega), Icc_eq_empty h.not_ge]

private lemma T_rec (n k : ℕ) (hk : k ≠ 0) :
    T (n + 1) k = (n.choose (k - 1) : ℚ) + (2 * (n : ℚ) + 1) * T n k := by
  by_cases h : k ≤ n + 1
  · have hc : cc k (n + 1) * df (n + 1) = (n.choose (k - 1) : ℚ) := by
      simp only [cc, df, Nat.add_sub_cancel]
      field_simp
    rw [T_pos _ _ hk, T_pos _ _ hk, sum_Icc_succ_top h, add_mul, hc, df_succ]
    ring
  · rw [T_zero_lt (by omega), T_zero_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma Mrec (j m : ℕ) :
    M (j + 1) (m + 1) + (2 * (j : ℚ) + 1) * M j (m + 1) =
      (if m ≤ j then (-1) ^ (j - m) * (j.choose m : ℚ) else 0) := by
  rcases lt_trichotomy j m with h | rfl | h
  · simp [M, show ¬ m + 1 ≤ j + 1 by omega, show ¬ m + 1 ≤ j by omega, h.not_ge]
  · simp [M, T_rec _ _ (Nat.succ_ne_zero _), T_zero_lt (Nat.lt_succ_self j)]
  · simp [M, show m + 1 ≤ j by omega, h.le, T_rec _ _ (Nat.succ_ne_zero _),
      show j - m = (j - (m + 1)) + 1 by omega, pow_succ]
    ring

private lemma Mrec0 (j : ℕ) : M (j + 1) 0 + (2 * (j : ℚ) + 1) * M j 0 = 0 := by
  simp [M, T, df_succ, pow_succ]
  ring

private lemma Ldec (N j : ℕ) (hj : j ≤ N + 1) :
    L (N + 1) j = (if j = 0 then 0 else (N.choose (j - 1) : ℚ)) +
      (2 * (j : ℚ) + 1) * (N.choose j : ℚ) := by
  cases j with
  | zero => simp [L]
  | succ i =>
    have hi : i ≤ N := by omega
    have hc := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq N i)
    push_cast [Nat.cast_sub hi] at hc
    simp [L, hj]
    field_simp
    linear_combination -(2 * (i : ℚ) + 3) * hc

private lemma binomial_inverse (N m : ℕ) :
    ∑ j ∈ range (N + 1), (N.choose j : ℚ) *
      (if m ≤ j then (-1) ^ (j - m) * (j.choose m : ℚ) else 0) = (if N = m then 1 else 0) := by
  rcases Nat.lt_or_ge N m with h | h
  · rw [if_neg (by omega)]
    apply sum_eq_zero
    intro j hj; simp at hj
    rw [if_neg (by omega)]; ring
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_assoc, sum_range_add]
    rw [sum_eq_zero (fun j hj => by simp at hj; rw [if_neg (by omega)]; ring), zero_add]
    have key : ∀ t ∈ range (r + 1), ((m + r).choose (m + t) : ℚ) *
        (if m ≤ m + t then (-1) ^ (m + t - m) * ((m + t).choose m : ℚ) else 0) =
        ((m + r).choose m : ℚ) * ((-1) ^ t * (r.choose t : ℚ)) := by
      intro t _
      simp only [Nat.le_add_right, if_true, Nat.add_sub_cancel_left]
      have hm := congrArg (fun x : ℕ => (x : ℚ)) (@Nat.choose_mul (m + r) (m + t) m (by omega))
      push_cast at hm
      simp only [Nat.add_sub_cancel_left] at hm
      linear_combination (-1 : ℚ) ^ t * hm
    rw [sum_congr rfl key, ← mul_sum]
    have ha := congrArg (fun z : ℤ => (z : ℚ)) (@Int.alternating_sum_range_choose r)
    push_cast at ha
    rw [ha]
    cases r <;> simp

private lemma prod1 (n k : ℕ) : (∑ j ∈ range (n + 1), L n j * M j k) = (if n = k then 1 else 0) := by
  cases n with
  | zero => cases k <;> simp [L, M, T, df]
  | succ N =>
    let c (j : ℕ) : ℚ := N.choose j
    let w (j : ℕ) := 2 * (j : ℚ) + 1
    calc
      _ = ∑ j ∈ range (N + 2), ((if j = 0 then 0 else c (j - 1)) * M j k +
          w j * c j * M j k) := by
        apply sum_congr rfl
        intro j hj
        rw [Ldec N j (by simp at hj; omega), add_mul]
      _ = ∑ j ∈ range (N + 1), c j * (M (j + 1) k + w j * M j k) := by
        rw [sum_add_distrib, sum_range_succ', sum_range_succ (f := fun j => w j * c j * M j k)]
        simp [c, mul_add, mul_left_comm, mul_assoc, ← sum_add_distrib]
      _ = _ := by
        cases k with
        | zero => simp [w, Mrec0]
        | succ m => simpa only [w, Mrec, c, Nat.succ.injEq] using binomial_inverse N m

private lemma prod2 (n k : ℕ) : (∑ j ∈ range (n + 1), M n j * L j k) = (if n = k then 1 else 0) := by
  by_cases hk : k ≤ n
  · let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := fun i j => L i j
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := fun i j => M i j
    have hab : A * B = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_eq_sum_range (fun l => L i l * M l j)]
      rw [← sum_range_add_sum_Ico _ (show (i : ℕ) + 1 ≤ n + 1 by omega),
        sum_eq_zero (s := Ico _ _) (fun l hl => by
          simp at hl
          simp [L, show ¬ l ≤ i.val by omega]), add_zero, prod1]
      simp [Fin.ext_iff]
    have hba : B * A = 1 := mul_eq_one_comm.mp hab
    have h := congrFun (congrFun hba ⟨n, by omega⟩) ⟨k, by omega⟩
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_eq_sum_range (fun l => M n l * L l k)] at h
    simpa [Fin.ext_iff] using h
  · rw [if_neg (by omega)]
    exact sum_eq_zero fun j hj => by simp at hj; simp [L, show ¬ k ≤ j by omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a350557.main := fun n k => ⟨prod1 n k, prod2 n k⟩
