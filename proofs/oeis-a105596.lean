import OMAStatements.S_oeis_a105596

namespace OMA.P_oeis_a105596
open OMA.S_oeis_a105596

lemma choose_sum (n j : ℕ) (hj : j ≤ n) :
    ∑ k ∈ Finset.range (n + 1), j.choose k = 2 ^ j := by
  rw [← Finset.sum_range_add_sum_Ico _ (show j + 1 ≤ n + 1 by omega), Nat.sum_range_choose]
  rw [Finset.sum_eq_zero (fun k hk => Nat.choose_eq_zero_of_lt (by simp at hk; omega))]
  simp

lemma b_odd (n : ℕ) : b n % 2 = 1 := by
  have h : ((b n : ℕ) : ZMod 2) = 1 := by
    unfold b T
    push_cast
    simp only [ZMod.natCast_mod]
    push_cast
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ j ∈ Finset.range (n + 1),
        (((ArithmeticFunction.moebius (n.choose j)).natAbs : ℕ) : ZMod 2) *
          ∑ k ∈ Finset.range (n + 1), (((j.choose k % 2 : ℕ)) : ZMod 2) =
        (((ArithmeticFunction.moebius (n.choose j)).natAbs : ℕ) : ZMod 2) * (2 : ZMod 2) ^ j := by
      intro j hj
      congr 1
      simp only [ZMod.natCast_mod]
      rw [← Nat.cast_sum, choose_sum n j (by simp at hj; omega)]
      push_cast; rfl
    rw [Finset.sum_congr rfl this, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, pow_zero, mul_one]
    rw [Finset.sum_eq_zero (fun x _ => by rw [pow_succ, show (2 : ZMod 2) = 0 from rfl]; simp)]
    simp
  have := (ZMod.natCast_eq_natCast_iff' (b n) 1 2).mp (by simpa using h)
  simpa using this

lemma reflect (g : ℕ → ℤ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), g (m - k) = ∑ k ∈ Finset.range (m + 1), g k := by
  have := Finset.sum_range_reflect g (m + 1)
  simpa using this

lemma sq_one (k : ℕ) : ((-1 : ℤ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; simp

lemma E (n : ℕ) : ∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul]

theorem sol : ∀ n : ℕ, c (2 * n) % 4 = 1 ∧ c (2 * n + 1) = 0 := by
  intro n
  set f : ℕ → ℤ := fun k => (b k : ℤ) with hfdef
  have hf : ∀ k, f k = 2 * ((b k / 2 : ℕ) : ℤ) + 1 := by
    intro k; have := b_odd k; simp only [hfdef]; omega
  set u : ℕ → ℤ := fun k => ((b k / 2 : ℕ) : ℤ) with hu
  constructor
  · have key : ∀ k, f k * (-1) ^ k * f (2 * n - k) =
        4 * ((-1) ^ k * u k * u (2 * n - k)) + 2 * ((-1) ^ k * u k) +
          2 * ((-1) ^ k * u (2 * n - k)) + (-1) ^ k := by
      intro k; rw [hf k, hf (2 * n - k)]; ring
    have hA : ∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k * u (2 * n - k) =
        ∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k * u k := by
      rw [← reflect (fun k => (-1 : ℤ) ^ k * u k) (2 * n)]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ 2 * n := by simp at hk; omega
      congr 1
      calc (-1 : ℤ) ^ k = (-1) ^ k * ((-1) ^ (2 * n - k)) ^ 2 := by rw [sq_one, mul_one]
        _ = (-1) ^ (k + (2 * n - k)) * (-1) ^ (2 * n - k) := by ring
        _ = (-1) ^ (2 * n - k) := by rw [Nat.add_sub_cancel' hk', pow_mul]; simp
    have : c (2 * n) = ∑ k ∈ Finset.range (2 * n + 1), f k * (-1) ^ k * f (2 * n - k) := rfl
    rw [this, Finset.sum_congr rfl (fun k _ => key k), Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hA, E]
    omega
  · have h : c (2 * n + 1) = -c (2 * n + 1) := by
      unfold c
      conv_lhs => rw [← reflect]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ 2 * n + 1 := by simp at hk; omega
      rw [Nat.sub_sub_self hk']
      have : (-1 : ℤ) ^ (2 * n + 1 - k) = -(-1) ^ k := by
        calc (-1 : ℤ) ^ (2 * n + 1 - k) = (-1) ^ (2 * n + 1 - k) * ((-1) ^ k) ^ 2 := by
              rw [sq_one, mul_one]
          _ = (-1) ^ (2 * n + 1 - k + k) * (-1) ^ k := by ring
          _ = -(-1) ^ k := by rw [Nat.sub_add_cancel hk', pow_succ, pow_mul]; simp
      rw [this]; ring
    linarith
end OMA.P_oeis_a105596

theorem OMA.solution : type_of% @OMA.S_oeis_a105596.main := OMA.P_oeis_a105596.sol
