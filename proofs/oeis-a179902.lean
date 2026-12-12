import OMAStatements.S_oeis_a179902

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a179902.lean (via LTS Wiki)
-- Credit: @ivillar. Retain the convolution identity and count the odd
-- entries on the antidiagonal directly, starting after its first two cells.
open OMA.S_oeis_a179902 Finset

private lemma wsum (r j : ℕ) : ∑ i ∈ range (j + 2), w r i = 1 + r * j := by
  induction j with
  | zero => simp [sum_range_succ, w]
  | succ j ih =>
    rw [show j + 1 + 2 = (j + 2) + 1 by omega, sum_range_succ, ih]
    simp [w, Nat.mul_succ, add_assoc]

private lemma entry (r j : ℕ) : arr r j = r * (∑ i ∈ range j, w r i) + w r j := by
  unfold arr
  rw [sum_range_succ']
  have h : ∀ i ∈ range j, u r (i+1) * w r (j-(i+1)) = r * w r (j-1-i) := by
    intro i _
    rw [show j-(i+1) = j-1-i by omega, u, if_neg (by omega)]
  rw [sum_congr rfl h, ← mul_sum, sum_range_reflect (w r) j, u, if_pos rfl,
    one_mul, Nat.sub_zero]

private lemma parity (x i : ℕ) :
    arr x (i+2) % 2 = if x % 2 = 1 ∧ i % 2 = 1 then 1 else 0 := by
  rw [entry, wsum, show w x (i+2) = x by simp [w]]
  rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod 1, Nat.mul_mod x i]
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> norm_num [hx, hi]

private lemma tail_parity (t k : ℕ) (hk : k ≤ t) :
    (∑ i ∈ range k, arr (t-i) (i+2)) % 2 = if t % 2 = 0 then (k/2)%2 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_mod, ih (by omega), parity]
    split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a179902.main := by
  intro n hn
  by_cases h : n = 1
  · subst n; decide
  obtain ⟨t, rfl⟩ : ∃ t, n = t+2 := ⟨n-2, by omega⟩
  have h0 : arr (t+2) 0 = 1 := by simp [entry, w]
  have h1 : arr (t+1) 1 = t+1 := by simp [entry, w]
  unfold a
  rw [sum_range_succ', sum_range_succ', show t+2-(0+1) = t+1 by omega,
    Nat.sub_zero, show (0:ℕ)+1 = 1 from rfl, h1, h0]
  simp only [show ∀ i : ℕ, t+2-(i+1+1) = t-i from fun i => by omega]
  change ((∑ i ∈ range t, arr (t-i) (i+2)) + (t+1) + 1) % 2 = _
  have hp := tail_parity t t le_rfl
  split_ifs at * <;> omega
