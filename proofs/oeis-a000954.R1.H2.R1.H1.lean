import OMAReductions.R_oeis_a000954_R1_H2_R1

-- Step oeis-a000954.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a000954.R1.H2.R1
-- Credit: @shayan621993
-- For each even n in (1002, 1152] the least prime p with n - p prime is tabulated. The kernel
-- checks the table with a fuel-bounded trial-division test, which is proved equivalent to Nat.Prime.

namespace A000954Aux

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

/-- The least prime p with 1004 + 2 * i - p prime, for i < 75. -/
def ps : List ℕ := [
    7, 23, 11, 13, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3,
    3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 3, 3, 5, 3, 5,
    7, 3, 5, 7, 3, 5, 7, 31, 3, 5, 7, 3, 5, 7, 3, 5, 7, 29, 11, 13, 41, 17, 19, 41, 23]

def good (n p : ℕ) : Bool := decide (p ≤ n) && primeB p && primeB (n - p)

theorem table_ok : ∀ i, i < 75 → good (1004 + 2 * i) (ps.getD i 0) = true := by
  decide +kernel

end A000954Aux

open A000954Aux in
theorem OMA.solution : OMA.R_oeis_a000954_R1_H2_R1.H1 := by
  intro n _ hev h1 h2
  obtain ⟨k, hk⟩ := hev
  have h := table_ok ((n - 1004) / 2) (by omega)
  rw [show 1004 + 2 * ((n - 1004) / 2) = n by omega] at h
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, primeB_iff] at h
  have hle := h.1.1
  exact ⟨_, _, h.1.2, h.2, by omega⟩
