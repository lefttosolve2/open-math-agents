import OMAReductions.R_oeis_a389835_R2

/-! Step H1 of reduction oeis-a389835.R2: `4366 ∈ S`, that is
`4366 < wt (fib 4366) * e`.

The binary weight of `fib 4366` is `1611`, computed by the kernel through a structurally
recursive Fibonacci pair and a fuelled popcount (both proved equal to the library functions),
and `1611 * 2.7182818283 > 4366`. -/

namespace OMA_A389835_R2_H1

/-- `(fib n, fib (n + 1))` by structural recursion. -/
def fibPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => ((fibPair n).2, (fibPair n).1 + (fibPair n).2)

lemma fibPair_eq (n : ℕ) : fibPair n = (Nat.fib n, Nat.fib (n + 1)) := by
  induction n with
  | zero => simp [fibPair]
  | succ n ih =>
    rw [fibPair, ih, Nat.fib_add_two]

/-- Sum of the lowest `f` binary digits. -/
def popc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, x => x % 2 + popc f (x / 2)

lemma popc_zero (f : ℕ) : popc f 0 = 0 := by
  induction f with
  | zero => rfl
  | succ f ih => simp [popc, ih]

lemma popc_eq (f x : ℕ) (h : x < 2 ^ f) : popc f x = (Nat.digits 2 x).sum := by
  induction f generalizing x with
  | zero =>
    have : x = 0 := by simpa using h
    subst this; simp [popc]
  | succ f ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [popc_zero]
    · rw [Nat.digits_def' (by norm_num) hx, List.sum_cons, popc, ih]
      rw [pow_succ] at h
      omega

set_option maxRecDepth 200000 in
lemma fib_lt : (fibPair 4366).1 < 2 ^ 3100 := by decide

set_option maxRecDepth 200000 in
lemma popc_fib : popc 3100 (fibPair 4366).1 = 1611 := by decide

lemma wt_fib : OMA.S_oeis_a389835.wt (Nat.fib 4366) = 1611 := by
  have h1 : (fibPair 4366).1 = Nat.fib 4366 := by rw [fibPair_eq]
  have h2 := popc_eq 3100 _ fib_lt
  rw [popc_fib, h1] at h2
  unfold OMA.S_oeis_a389835.wt
  exact h2.symm

end OMA_A389835_R2_H1

theorem OMA.solution : OMA.R_oeis_a389835_R2.H1 := by
  show 4366 ∈ OMA.S_oeis_a389835.S
  refine ⟨by norm_num, ?_⟩
  rw [OMA_A389835_R2_H1.wt_fib]
  have := Real.exp_one_gt_d9
  push_cast
  nlinarith
