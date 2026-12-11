import OMAStatements.S_oeis_a338040

-- First proof in PR 18776.
-- j! S(n,j) is the j-th forward difference of x^n at zero.
-- Thus Fermat's congruence on functions applies to the whole column at once.
open OMA.S_oeis_a338040 Finset

variable {p : ℕ}

private def diff : ℕ → (ZMod p → ZMod p) → ZMod p → ZMod p
  | 0, f, x => f x
  | j + 1, f, x => diff j f (x + 1) - diff j f x

private lemma diff_mul (f : ZMod p → ZMod p) (j : ℕ) (x : ZMod p) :
    diff (j + 1) (fun t => t * f t) x =
      (x + (j + 1 : ℕ)) * diff (j + 1) f x + (j + 1 : ℕ) * diff j f x := by
  induction j generalizing x with
  | zero => simp [diff]; ring
  | succ j ih =>
    rw [diff, ih, ih]
    simp only [diff, Nat.cast_add, Nat.cast_one]
    ring

private lemma diff_const (j : ℕ) (x : ZMod p) :
    diff (j + 1) (fun _ => 1) x = 0 := by
  induction j generalizing x with
  | zero => simp [diff]
  | succ j ih => rw [diff, ih, ih, sub_self]

private lemma column (p n j : ℕ) :
    (j.factorial : ZMod p) * stirling2 n j = diff j (fun x : ZMod p => x ^ n) 0 := by
  induction n generalizing j with
  | zero =>
    cases j
    · simp [diff, stirling2]
    · simp [stirling2, diff_const]
  | succ n ih =>
    cases j
    · simp [diff, stirling2]
    · simp only [pow_succ', diff_mul, zero_add, ← ih, stirling2, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring

private lemma above (n j : ℕ) (h : n < j) : stirling2 n j = 0 := by
  induction n generalizing j with
  | zero => cases j <;> first | omega | rfl
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => simp [stirling2, ih j (by omega), ih (j + 1) (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a338040.main := by
  intro p n hp hn
  let _ : Fact p.Prime := ⟨hp⟩
  have period (x : ZMod p) : x ^ (n + (p - 1)) = x ^ n := by
    have := hp.pos
    rw [show n + (p - 1) = n - 1 + p by omega, pow_add, ZMod.pow_card, ← pow_succ,
      Nat.sub_add_cancel hn]
  have pad : a n = ∑ j ∈ range (n + (p - 1) + 1), 4 ^ j * j ^ n * j.factorial * stirling2 n j := by
    refine sum_subset (range_subset_range.mpr (by omega)) fun j _ hj => ?_
    simp only [mem_range] at hj
    rw [above n j (by omega), mul_zero]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [pad, a]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_assoc, column, period]
