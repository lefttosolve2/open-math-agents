import OMAStatements.S_oeis_a229795

/-!
# OEIS A229795: a closed form for `2 × 2` arrays with lexicographically ordered rows and columns

Writing an array as `[[p, q], [r, s]]`, the conditions are `(p, q) ≤ (r, s)` and `(p, r) ≤ (q, s)`
lexicographically. Splitting into the four cases `p < r, p < q` / `p < r, p = q, r ≤ s` /
`p = r, p < q, q ≤ s` / `p = r = q ≤ s` and summing gives, with `K = n + 1`,
`6 a(n) = 2K^4 - K^3 + 4K^2 + K`. A degree-four polynomial has vanishing fifth difference, which is
the recurrence; the generating function identity follows coefficientwise.
-/

namespace OMA.A229795Proof

open Finset PowerSeries OMA.S_oeis_a229795

/-- The defining condition on the entries `p q r s`. -/
abbrev Cnd (p q r s : ℕ) : Prop := (p < r ∨ (p = r ∧ q ≤ s)) ∧ (p < q ∨ (p = q ∧ r ≤ s))

/-- Entries of a `2 × 2` array. -/
def e (n : ℕ) :
    (Fin 2 → Fin 2 → Fin (n + 1)) ≃ Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) where
  toFun x := (x 0 0, x 0 1, x 1 0, x 1 1)
  invFun y := ![![y.1, y.2.1], ![y.2.2.1, y.2.2.2]]
  left_inv x := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv y := rfl

lemma a_eq (n : ℕ) : (a n : ℤ) = ∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1), ∑ r ∈ range (n + 1),
    ∑ s ∈ range (n + 1), if Cnd p q r s then 1 else 0 := by
  simp only [Finset.sum_range]
  rw [a, ← Finset.sum_boole]
  rw [Fintype.sum_equiv (e n) _
    (fun y => if Cnd (y.1 : ℕ) (y.2.1 : ℕ) (y.2.2.1 : ℕ) (y.2.2.2 : ℕ) then (1 : ℤ) else 0) ?_]
  · simp only [Fintype.sum_prod_type]
  · intro x
    simp only [Cnd, lexLE, Fin.lt_def, Fin.le_def, Fin.ext_iff]
    rfl

/-! ## Indicator sums -/

lemma L_lt (N p : ℕ) (hp : p < N) :
    ∑ x ∈ range N, (if p < x then (1 : ℤ) else 0) = N - 1 - p := by
  rw [Finset.sum_boole]
  have : (range N).filter (fun x => p < x) = Ioo p N := by
    ext x
    simp only [mem_filter, mem_range, mem_Ioo]
    omega
  rw [this, Nat.card_Ioo]
  omega

lemma L_le (N r : ℕ) (hr : r ≤ N) :
    ∑ x ∈ range N, (if r ≤ x then (1 : ℤ) else 0) = N - r := by
  rw [Finset.sum_boole]
  have : (range N).filter (fun x => r ≤ x) = Ico r N := by
    ext x
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [this, Nat.card_Ico]
  omega

lemma L_eq (N p : ℕ) (hp : p < N) (f : ℕ → ℤ) :
    ∑ x ∈ range N, (if p = x then (1 : ℤ) else 0) * f x = f p := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (mem_range.mpr hp)]

lemma gauss (n : ℕ) : 2 * ∑ x ∈ range n, (x : ℤ) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma L_W (N p : ℕ) (hp : p < N) :
    2 * ∑ x ∈ range N, (if p < x then (1 : ℤ) else 0) * ((N : ℤ) - x) =
      ((N : ℤ) - 1 - p) * ((N : ℤ) - p) := by
  have h1 : ∑ x ∈ range N, (if p < x then (1 : ℤ) else 0) * ((N : ℤ) - x) =
      N * ((N : ℤ) - 1 - p) - ∑ x ∈ range N, (if p < x then (x : ℤ) else 0) := by
    rw [← L_lt N p hp, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have h2 : ∑ x ∈ range N, (if p < x then (x : ℤ) else 0) + ∑ x ∈ range (p + 1), (x : ℤ) =
      ∑ x ∈ range N, (x : ℤ) := by
    have h3 : ∑ x ∈ range (p + 1), (x : ℤ) = ∑ x ∈ range N, (if x ≤ p then (x : ℤ) else 0) := by
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp only [mem_filter, mem_range]
      omega
    rw [h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> omega
  have g1 := gauss N
  have g2 := gauss (p + 1)
  push_cast at g2
  linear_combination 2 * h1 - 2 * h2 - g1 + g2

/-! ## Evaluating the quadruple sum -/

lemma ind_split (p q r s : ℕ) : (if Cnd p q r s then (1 : ℤ) else 0) =
    (if p < q then (1 : ℤ) else 0) * (if p < r then (1 : ℤ) else 0) +
    (if p = q then (1 : ℤ) else 0) * (if p < r then (1 : ℤ) else 0) * (if r ≤ s then 1 else 0) +
    (if p < q then (1 : ℤ) else 0) * (if p = r then (1 : ℤ) else 0) * (if q ≤ s then 1 else 0) +
    (if p = q then (1 : ℤ) else 0) * (if p = r then (1 : ℤ) else 0) * (if p ≤ s then 1 else 0) := by
  simp only [Cnd]
  split_ifs <;> omega

lemma sum_s (N p q r : ℕ) (hp : p < N) (hq : q < N) (hr : r < N) :
    ∑ s ∈ range N, (if Cnd p q r s then (1 : ℤ) else 0) =
      (if p < q then (1 : ℤ) else 0) * N * (if p < r then (1 : ℤ) else 0) +
      (if p = q then (1 : ℤ) else 0) * ((if p < r then (1 : ℤ) else 0) * ((N : ℤ) - r)) +
      (if p < q then (1 : ℤ) else 0) * ((N : ℤ) - q) * (if p = r then (1 : ℤ) else 0) +
      (if p = q then (1 : ℤ) else 0) * ((N : ℤ) - p) * (if p = r then (1 : ℤ) else 0) := by
  rw [Finset.sum_congr rfl (fun s _ => ind_split p q r s)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_range,
    nsmul_eq_mul]
  rw [L_le N r hr.le, L_le N q hq.le, L_le N p hp.le]
  ring

lemma sum_r (N p q : ℕ) (hp : p < N) (hq : q < N) :
    ∑ r ∈ range N, ∑ s ∈ range N, (if Cnd p q r s then (1 : ℤ) else 0) =
      (if p < q then (1 : ℤ) else 0) * N * ((N : ℤ) - 1 - p) +
      (if p = q then (1 : ℤ) else 0) *
        ∑ x ∈ range N, (if p < x then (1 : ℤ) else 0) * ((N : ℤ) - x) +
      (if p < q then (1 : ℤ) else 0) * ((N : ℤ) - q) +
      (if p = q then (1 : ℤ) else 0) * ((N : ℤ) - p) := by
  rw [Finset.sum_congr rfl (fun r hr => sum_s N p q r hp hq (mem_range.mp hr))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [L_lt N p hp]
  have he := L_eq N p hp (fun _ => (1 : ℤ))
  simp only [mul_one] at he
  have he' : ∑ x ∈ range N, (if p = x then (1 : ℤ) else 0) =
      ∑ x ∈ range N, (if p = x then (1 : ℤ) else 0) := rfl
  rw [show ∑ x ∈ range N, (if p = x then (1 : ℤ) else 0) = 1 from he]
  ring

lemma sum_q (N p : ℕ) (hp : p < N) :
    ∑ q ∈ range N, ∑ r ∈ range N, ∑ s ∈ range N, (if Cnd p q r s then (1 : ℤ) else 0) =
      (N : ℤ) ^ 3 - N ^ 2 + N - 2 * N ^ 2 * p + (N + 1) * p ^ 2 := by
  rw [Finset.sum_congr rfl (fun q hq => sum_r N p q hp (mem_range.mp hq))]
  simp only [Finset.sum_add_distrib]
  have hW := L_W N p hp
  have e1 : ∑ q ∈ range N, (if p < q then (1 : ℤ) else 0) * N * ((N : ℤ) - 1 - p) =
      ((N : ℤ) - 1 - p) * N * ((N : ℤ) - 1 - p) := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, L_lt N p hp]
  have e2 : ∑ q ∈ range N, (if p = q then (1 : ℤ) else 0) *
      ∑ x ∈ range N, (if p < x then (1 : ℤ) else 0) * ((N : ℤ) - x) =
      ∑ x ∈ range N, (if p < x then (1 : ℤ) else 0) * ((N : ℤ) - x) :=
    L_eq N p hp (fun _ => ∑ x ∈ range N, (if p < x then (1 : ℤ) else 0) * ((N : ℤ) - x))
  have e4 : ∑ q ∈ range N, (if p = q then (1 : ℤ) else 0) * ((N : ℤ) - p) = (N : ℤ) - p :=
    L_eq N p hp (fun _ => (N : ℤ) - p)
  rw [e1, e2, e4]
  linear_combination hW

lemma closed (K L : ℕ) :
    6 * ∑ p ∈ range L, ((K : ℤ) ^ 3 - K ^ 2 + K - 2 * K ^ 2 * p + (K + 1) * p ^ 2) =
      6 * L * ((K : ℤ) ^ 3 - K ^ 2 + K) - 6 * K ^ 2 * L * (L - 1) +
        (K + 1) * (L - 1) * L * (2 * L - 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma six_a (n : ℕ) :
    6 * (a n : ℤ) = 2 * ((n : ℤ) + 1) ^ 4 - ((n : ℤ) + 1) ^ 3 + 4 * ((n : ℤ) + 1) ^ 2 + ((n : ℤ) + 1) := by
  rw [a_eq, Finset.sum_congr rfl (fun p hp => sum_q (n + 1) p (mem_range.mp hp)), closed]
  push_cast
  ring

lemma recurrence (m : ℕ) :
    (a (m + 6) : ℤ) = 5 * a (m + 5) - 10 * a (m + 4) + 10 * a (m + 3) - 5 * a (m + 2)
      + a (m + 1) := by
  have h6 := six_a (m + 6)
  have h5 := six_a (m + 5)
  have h4 := six_a (m + 4)
  have h3 := six_a (m + 3)
  have h2 := six_a (m + 2)
  have h1 := six_a (m + 1)
  push_cast at h6 h5 h4 h3 h2 h1
  have key : (6 : ℤ) * ((a (m + 6) : ℤ) - (5 * a (m + 5) - 10 * a (m + 4) + 10 * a (m + 3)
      - 5 * a (m + 2) + a (m + 1))) = 0 := by
    linear_combination h6 - 5 * h5 + 10 * h4 - 10 * h3 + 5 * h2 - h1
  have := (mul_eq_zero.mp key).resolve_left (by norm_num)
  linarith

end OMA.A229795Proof

open Finset PowerSeries OMA.S_oeis_a229795 OMA.A229795Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a229795.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    exact recurrence m
  · have v1 : a 1 = 7 := by have := six_a 1; push_cast at this; omega
    have v2 : a 2 = 29 := by have := six_a 2; push_cast at this; omega
    have v3 : a 3 = 86 := by have := six_a 3; push_cast at this; omega
    have v4 : a 4 = 205 := by have := six_a 4; push_cast at this; omega
    have v5 : a 5 = 421 := by have := six_a 5; push_cast at this; omega
    set D : PowerSeries ℤ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) with hD
    have hL : (1 - X) ^ 5 * D = D - C 5 * (X ^ 1 * D) + C 10 * (X ^ 2 * D) - C 10 * (X ^ 3 * D)
        + C 5 * (X ^ 4 * D) - X ^ 5 * D := by
      rw [show (C 5 : PowerSeries ℤ) = 5 from map_ofNat _ 5,
        show (C 10 : PowerSeries ℤ) = 10 from map_ofNat _ 10]
      ring
    have hR : (X : PowerSeries ℤ) * (7 - 6 * X + 11 * X ^ 2 - 5 * X ^ 3 + X ^ 4) =
        C 7 * X ^ 1 - C 6 * X ^ 2 + C 11 * X ^ 3 - C 5 * X ^ 4 + X ^ 5 := by
      rw [show (C 5 : PowerSeries ℤ) = 5 from map_ofNat _ 5,
        show (C 6 : PowerSeries ℤ) = 6 from map_ofNat _ 6,
        show (C 7 : PowerSeries ℤ) = 7 from map_ofNat _ 7,
        show (C 11 : PowerSeries ℤ) = 11 from map_ofNat _ 11]
      ring
    rw [hL, hR]
    ext k
    simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, hD, coeff_mk]
    rcases lt_or_ge k 6 with hk | hk
    · interval_cases k <;> simp [v1, v2, v3, v4, v5]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 6 := ⟨k - 6, by omega⟩
      have hr := recurrence m
      simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
        show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega,
        show m + 6 - 5 = m + 1 by omega]
      simp
      linarith
