import OMAReductions.R_oeis_a196660_R1_H2_R1_H2_R1

-- Step oeis-a196660.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a196660.R1.H2.R1.H2.R1
-- Credit: @shayan621993
-- For each n in (3000, 3500] the least k with k*n + n - 1 prime is tabulated (all k are at
-- most 39). The kernel checks the table with a fuel-bounded trial-division test, which is
-- proved equivalent to Nat.Prime.

namespace A196660Aux

/-- Trial division from `d` upwards, with explicit fuel. -/
def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, d => if n < d * d then true else if n % d = 0 then false else noDivFrom n f (d+1)

theorem noDivFrom_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d + f) * (d + f) →
    (noDivFrom n f d = true ↔ ∀ e, d ≤ e → e * e ≤ n → ¬ e ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd hf
    simp only [noDivFrom, true_iff]
    intro e he hee
    exact absurd (lt_of_lt_of_le hf (Nat.mul_le_mul he he)) (not_lt.2 hee)
  | succ f ih =>
    intro d hd hf
    simp only [noDivFrom]
    split_ifs with h1 h2
    · simp only [true_iff]
      intro e he hee
      exact absurd (lt_of_lt_of_le h1 (Nat.mul_le_mul he he)) (not_lt.2 hee)
    · simp only [false_iff, not_forall, not_not]
      exact ⟨d, le_rfl, not_lt.1 h1, Nat.dvd_of_mod_eq_zero h2⟩
    · rw [ih (d+1) (by omega) (by rw [show d + 1 + f = d + (f + 1) by omega]; exact hf)]
      constructor
      · intro h e he hee
        rcases Nat.eq_or_lt_of_le he with rfl | hlt
        · exact fun hd' => h2 (Nat.mod_eq_zero_of_dvd hd')
        · exact h e hlt hee
      · intro h e he hee
        exact h e (by omega) hee

def primeB (n : ℕ) : Bool := 2 ≤ n && noDivFrom n n 2

theorem primeB_iff (n : ℕ) : primeB n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_right
  intro hn
  rw [noDivFrom_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · intro h m hm hms
    exact h m hm (Nat.le_sqrt.1 hms)
  · intro h e he hee
    exact h e he (Nat.le_sqrt.2 hee)

/-- The least witness k for n = 3001 + i, for i < 500. -/
def ks : List ℕ := [
    7, 3, 3, 1, 15, 1, 5, 5, 7, 2, 3, 8, 5, 2, 1, 8, 9, 3, 1, 2, 11, 1, 17, 1, 5,
    9, 1, 4, 15, 3, 7, 5, 13, 1, 17, 3, 1, 14, 5, 1, 3, 5, 5, 11, 1, 1, 9, 5, 7, 8,
    1, 4, 3, 2, 5, 6, 1, 2, 5, 3, 1, 5, 3, 4, 9, 1, 1, 2, 5, 2, 39, 1, 17, 2, 11,
    1, 5, 7, 7, 2, 3, 1, 9, 5, 11, 2, 1, 4, 21, 5, 19, 8, 17, 2, 3, 7, 31, 2, 1, 1,
    17, 1, 5, 2, 17, 1, 9, 2, 1, 12, 1, 4, 3, 2, 1, 9, 5, 7, 5, 3, 7, 3, 3, 1, 5,
    2, 13, 3, 1, 4, 11, 1, 5, 5, 1, 1, 3, 2, 1, 2, 7, 8, 15, 1, 5, 2, 9, 4, 9, 1,
    1, 5, 3, 2, 3, 1, 23, 2, 1, 2, 17, 1, 7, 2, 1, 2, 5, 3, 1, 6, 7, 1, 5, 2, 13,
    3, 1, 2, 5, 1, 1, 6, 7, 1, 3, 3, 1, 12, 21, 1, 3, 4, 5, 5, 1, 2, 5, 3, 1, 3,
    9, 5, 9, 11, 7, 3, 9, 2, 9, 2, 1, 6, 7, 1, 5, 6, 5, 8, 9, 5, 11, 15, 13, 6, 1,
    1, 3, 3, 5, 2, 3, 5, 17, 5, 1, 6, 1, 4, 5, 2, 1, 3, 5, 5, 3, 1, 25, 2, 17, 2,
    3, 3, 13, 6, 13, 2, 5, 9, 5, 5, 1, 5, 5, 2, 1, 3, 13, 2, 11, 4, 11, 9, 7, 1, 3,
    1, 1, 2, 9, 2, 11, 1, 5, 2, 1, 1, 3, 3, 1, 3, 1, 5, 3, 5, 19, 2, 3, 10, 5, 1,
    7, 8, 7, 1, 3, 4, 5, 2, 5, 1, 27, 9, 13, 2, 3, 11, 3, 9, 1, 5, 21, 10, 3, 4, 5,
    12, 1, 10, 5, 1, 1, 3, 3, 26, 3, 2, 1, 14, 7, 1, 9, 3, 23, 5, 1, 1, 9, 7, 29, 3,
    1, 1, 3, 2, 1, 2, 9, 5, 9, 1, 17, 9, 3, 2, 27, 3, 1, 2, 1, 5, 21, 3, 13, 9, 3,
    4, 5, 2, 7, 2, 1, 1, 5, 2, 13, 12, 13, 2, 5, 1, 1, 3, 5, 2, 5, 1, 1, 2, 5, 5,
    21, 1, 17, 2, 3, 4, 3, 2, 7, 6, 19, 1, 5, 1, 1, 2, 1, 2, 21, 2, 1, 3, 3, 2, 5,
    6, 13, 3, 1, 2, 3, 1, 19, 2, 1, 1, 9, 2, 25, 3, 3, 1, 9, 2, 19, 2, 5, 2, 5, 1,
    11, 3, 5, 1, 9, 1, 13, 3, 1, 4, 17, 5, 13, 2, 3, 8, 11, 5, 7, 3, 3, 4, 9, 1, 1,
    2, 3, 2, 5, 1, 1, 6, 3, 1, 9, 1, 5, 2, 1, 4, 3, 1, 7, 5, 9, 1, 5, 4, 1, 2]

def good (n k : ℕ) : Bool := decide (0 < k) && decide (k < n) && primeB (k * n + (n - 1))

theorem table_ok : ∀ i, i < 500 → good (3001 + i) (ks.getD i 0) = true := by
  decide +kernel

end A196660Aux

open A196660Aux in
theorem OMA.solution : OMA.R_oeis_a196660_R1_H2_R1_H2_R1.H1 := by
  intro n _ _ h3 h4
  have h := table_ok (n - 3001) (by omega)
  rw [show 3001 + (n - 3001) = n by omega] at h
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, primeB_iff] at h
  exact ⟨_, h.1.1, h.1.2, h.2⟩
