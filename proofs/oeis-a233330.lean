import OMAStatements.S_oeis_a233330

/-!
# OEIS A233330: each column is a quartic polynomial in `n`

Write `m = n - 1` and `s = n - k`. The four gap tests fail exactly on the events
`E₁ : d + k < a`, `E₂ : a + s < b`, `E₃ : b + k < c`, `E₄ : c + s < d`. Since every variable is
`< m ≤ k + s`, two cyclically adjacent events never occur together, so pointwise
`[all tests] = 1 - E₁ - E₂ - E₃ - E₄ + E₁E₃ + E₂E₄`. Summing,
`T = m⁴ - 2m²(D k + D s) + (D k)² + (D s)²` with `D t = #{(x, y) : y + t < x}` and
`2 D t = (m - t)(m - t - 1)`. For `1 ≤ k ≤ n - 1` this is a polynomial of degree `4` in `n`,
so its fifth forward difference vanishes.
-/

-- Problem: OEIS A233330 (column recurrence)
-- Credit: @SulkBash

open Finset OMA.S_oeis_a233330

namespace A233330

/-- `ite` as an integer indicator. -/
abbrev I (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

lemma pt {m k s : ℕ} (h : m ≤ k + s) (a b c d : Fin m) :
    I (a.val ≤ d.val + k ∧ b.val ≤ a.val + s ∧ c.val ≤ b.val + k ∧ d.val ≤ c.val + s) =
      1 - I (d.val + k < a.val) - I (a.val + s < b.val) - I (b.val + k < c.val)
        - I (c.val + s < d.val) + I (d.val + k < a.val) * I (b.val + k < c.val)
        + I (a.val + s < b.val) * I (c.val + s < d.val) := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  unfold I
  by_cases h1 : d.val + k < a.val <;> by_cases h2 : a.val + s < b.val <;>
    by_cases h3 : b.val + k < c.val <;> by_cases h4 : c.val + s < d.val <;>
    simp only [h1, h2, h3, h4, if_true, if_false] <;>
    first
    | (exfalso; omega)
    | (rw [if_pos (by omega)]; norm_num)
    | (rw [if_neg (by omega)]; norm_num)

/-- The pair count `D t = #{(x, y) : y + t < x}`. -/
def D (m t : ℕ) : ℤ := ∑ x : Fin m, ∑ y : Fin m, I (y.val + t < x.val)

lemma count_lt (m t : ℕ) : ∑ y ∈ range m, I (y < t) = (min m t : ℕ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    unfold I
    split_ifs with h
    · rw [show min (m + 1) t = min m t + 1 by omega]; push_cast; ring
    · rw [show min (m + 1) t = min m t by omega]; ring

lemma sum_sub (m t : ℕ) : 2 * ∑ x ∈ range m, (x - t) = (m - t) * (m - t - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    rcases le_or_gt t m with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show t + j + 1 - t = j + 1 by omega, show t + j - t = j by omega,
        show j + 1 - 1 = j by omega]
      rcases j with _ | j
      · simp
      · rw [show j + 1 - 1 = j by omega]; ring
    · rw [show m - t = 0 by omega, show m + 1 - t = 0 by omega]

lemma D_eq (m t : ℕ) (ht : t ≤ m) : 2 * D m t = ((m : ℤ) - t) * ((m : ℤ) - t - 1) := by
  have h1 : D m t = ∑ x ∈ range m, ((x - t : ℕ) : ℤ) := by
    unfold D
    rw [Fin.sum_univ_eq_sum_range (fun x => ∑ y : Fin m, I (y.val + t < x)) m]
    refine sum_congr rfl fun x hx => ?_
    rw [Fin.sum_univ_eq_sum_range (fun y => I (y + t < x)) m]
    have : ∑ y ∈ range m, I (y + t < x) = ∑ y ∈ range m, I (y < x - t) := by
      refine sum_congr rfl fun y _ => ?_
      unfold I
      by_cases hy : y + t < x
      · rw [if_pos hy, if_pos (by omega)]
      · rw [if_neg hy, if_neg (by omega)]
    rw [this, count_lt]
    have hx' := mem_range.mp hx
    rw [show min m (x - t) = x - t by omega]
  rw [h1]
  have h2 := sum_sub m t
  have h3 : ((2 * ∑ x ∈ range m, (x - t) : ℕ) : ℤ) = (((m - t) * (m - t - 1) : ℕ) : ℤ) := by
    rw [h2]
  push_cast at h3
  rw [h3]
  rcases Nat.eq_zero_or_pos (m - t) with h0 | h0
  · have : m = t := by omega
    subst this; simp
  · have e : (((m - t - 1 : ℕ)) : ℤ) = (m : ℤ) - t - 1 := by omega
    have e' : (((m - t : ℕ)) : ℤ) = (m : ℤ) - t := by omega
    rw [e]; try rw [e']

lemma sum4_one (m : ℕ) : ∑ _a : Fin m, ∑ _b : Fin m, ∑ _c : Fin m, ∑ _d : Fin m, (1 : ℤ) =
    (m : ℤ) ^ 4 := by
  simp; ring

lemma sum4_E1 (m k : ℕ) : ∑ a : Fin m, ∑ _b : Fin m, ∑ _c : Fin m, ∑ d : Fin m,
    I (d.val + k < a.val) = (m : ℤ) ^ 2 * D m k := by
  unfold D
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  ring

lemma sum4_E2 (m s : ℕ) : ∑ a : Fin m, ∑ b : Fin m, ∑ _c : Fin m, ∑ _d : Fin m,
    I (a.val + s < b.val) = (m : ℤ) ^ 2 * D m s := by
  unfold D
  rw [Finset.sum_comm]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  ring

lemma sum4_E3 (m k : ℕ) : ∑ _a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ _d : Fin m,
    I (b.val + k < c.val) = (m : ℤ) ^ 2 * D m k := by
  unfold D
  conv_rhs => rw [Finset.sum_comm]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  ring

lemma sum4_E4 (m s : ℕ) : ∑ _a : Fin m, ∑ _b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
    I (c.val + s < d.val) = (m : ℤ) ^ 2 * D m s := by
  unfold D
  conv_rhs => rw [Finset.sum_comm]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  ring

lemma sum4_E13 (m k : ℕ) : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
    I (d.val + k < a.val) * I (b.val + k < c.val) = D m k * D m k := by
  unfold D
  simp only [← sum_mul, ← mul_sum]
  congr 1
  rw [Finset.sum_comm]

lemma sum4_E24 (m s : ℕ) : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
    I (a.val + s < b.val) * I (c.val + s < d.val) = D m s * D m s := by
  unfold D
  simp only [← sum_mul, ← mul_sum]
  congr 1 <;> rw [Finset.sum_comm]

lemma T_formula (n k : ℕ) (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    4 * (T n k : ℤ) = 4 * ((n : ℤ) - 1) ^ 4
      - 4 * ((n : ℤ) - 1) ^ 2 * (((n : ℤ) - 1 - k) * ((n : ℤ) - 2 - k) + ((k : ℤ) - 1) * ((k : ℤ) - 2))
      + (((n : ℤ) - 1 - k) * ((n : ℤ) - 2 - k)) ^ 2 + (((k : ℤ) - 1) * ((k : ℤ) - 2)) ^ 2 := by
  have hT : (T n k : ℤ) = ∑ a : Fin (n - 1), ∑ b : Fin (n - 1), ∑ c : Fin (n - 1),
      ∑ d : Fin (n - 1), I (a.val ≤ d.val + k ∧ b.val ≤ a.val + (n - k) ∧
        c.val ≤ b.val + k ∧ d.val ≤ c.val + (n - k)) := by
    unfold T I; push_cast; rfl
  have hm : n - 1 ≤ k + (n - k) := by omega
  simp only [pt hm] at hT
  simp only [sum_add_distrib, sum_sub_distrib, sum4_one, sum4_E1, sum4_E2, sum4_E3, sum4_E4,
    sum4_E13, sum4_E24] at hT
  have hDk := D_eq (n - 1) k (by omega)
  have hDs := D_eq (n - 1) (n - k) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n)] at hDk hDs hT
  rw [Nat.cast_sub (by omega : k ≤ n)] at hDs
  push_cast at hDk hDs hT
  rw [hT]
  have e1 : ((n : ℤ) - 1 - k) * ((n : ℤ) - 2 - k) = 2 * D (n - 1) k := by
    rw [hDk]; ring
  have e2 : ((k : ℤ) - 1) * ((k : ℤ) - 2) = 2 * D (n - 1) (n - k) := by
    rw [hDs]; ring
  rw [e1, e2]
  ring

end A233330

open A233330 in
theorem OMA.solution : type_of% @OMA.S_oeis_a233330.main := by
  intro n k hk hkn
  have key : ∀ j : ℕ, j ≤ 5 → 4 * (T (n + j) k : ℤ) = 4 * ((n : ℤ) + j - 1) ^ 4
      - 4 * ((n : ℤ) + j - 1) ^ 2 * (((n : ℤ) + j - 1 - k) * ((n : ℤ) + j - 2 - k)
        + ((k : ℤ) - 1) * ((k : ℤ) - 2))
      + (((n : ℤ) + j - 1 - k) * ((n : ℤ) + j - 2 - k)) ^ 2
      + (((k : ℤ) - 1) * ((k : ℤ) - 2)) ^ 2 := by
    intro j _
    have := T_formula (n + j) k hk (by omega)
    push_cast at this
    rw [this]
  have k0 := key 0 (by norm_num)
  have k1 := key 1 (by norm_num)
  have k2 := key 2 (by norm_num)
  have k3 := key 3 (by norm_num)
  have k4 := key 4 (by norm_num)
  have k5 := key 5 (by norm_num)
  simp only [add_zero, Nat.cast_zero] at k0
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, show n + 5 - 1 = n + 4 by omega,
    show n + 5 - 2 = n + 3 by omega, show n + 5 - 3 = n + 2 by omega,
    show n + 5 - 4 = n + 1 by omega, show n + 5 - 5 = n by omega]
  norm_num [Nat.choose]
  have h4 : 4 * ((T (n + 5) k : ℤ) - 5 * T (n + 4) k + 10 * T (n + 3) k - 10 * T (n + 2) k
      + 5 * T (n + 1) k - T n k) = 0 := by
    push_cast at k1 k2 k3 k4 k5
    linear_combination k5 - 5 * k4 + 10 * k3 - 10 * k2 + 5 * k1 - k0
  linarith
