import OMAReductions.R_oeis_a375286_R1

-- Step oeis-a375286.R1.H1
-- Credit: @shingokmg
-- Method: the partial sums a(n) are accumulated term by term in one kernel pass over n ≤ 10000
-- (Ω(k) via Nat.primeFactorsList), checking |a(n)| < n for every 3078 ≤ n ≤ 10000.

namespace OMA.P_oeis_a375286_R1_H1

open OMA.S_oeis_a375286

def f (k : ℕ) : ℤ := (-2 : ℤ) ^ (Nat.primeFactorsList k).length

lemma a_succ (n : ℕ) : a (n + 1) = a n + f (n + 1) := by
  unfold a f
  rw [Finset.sum_Icc_succ_top (by omega)]

def go : ℕ → ℤ → ℕ → Bool
  | _, _, 0 => true
  | n, S, k + 1 =>
      (decide (n + 1 < 3078) || decide (|S + f (n + 1)| < ((n + 1 : ℕ) : ℤ))) && go (n + 1) (S + f (n + 1)) k

lemma go_sound : ∀ k n, go n (a n) k = true → ∀ i < k, 3078 ≤ n + i + 1 →
    |a (n + i + 1)| < ((n + i + 1 : ℕ) : ℤ) := by
  intro k
  induction k with
  | zero => intro n _ i hi; omega
  | succ k ih =>
    intro n h i hi hb
    simp only [go, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rw [← a_succ] at h
    rcases i with _ | i
    · rcases h.1 with h1 | h1
      · omega
      · simpa using h1
    · have := ih (n + 1) h.2 i (by omega) (by omega)
      rwa [show n + 1 + i + 1 = n + (i + 1) + 1 by omega] at this

lemma a_zero : a 0 = 0 := by simp [a]

set_option maxRecDepth 200000 in
lemma table : go 0 0 10000 = true := by decide +kernel

end OMA.P_oeis_a375286_R1_H1

open OMA.P_oeis_a375286_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a375286_R1.H1 := by
  intro n h1 h2
  have := go_sound 10000 0 (by rw [a_zero]; exact table) (n - 1) (by omega) (by omega)
  rwa [show 0 + (n - 1) + 1 = n by omega] at this
