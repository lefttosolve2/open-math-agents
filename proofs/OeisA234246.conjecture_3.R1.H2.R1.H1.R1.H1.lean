import OMAReductions.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1

-- Step OeisA234246.conjecture_3.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA234246.conjecture_3.R1.H2.R1.H1.R1
-- Credit: @shayan621993
-- Each such e is a multiple of 6 in [12, 5370]. The least prime p with e - p prime is
-- tabulated (all are at most 41). The kernel checks the table with a fuel-bounded
-- trial-division test, which is proved equivalent to Nat.Prime.

namespace A234246Aux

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

/-- The least prime p with 6 * (i + 2) - p prime, for i < 894. -/
def ps : List ℕ := [
    5, 5, 5, 7, 5, 5, 5, 7, 7, 5, 5, 5, 5, 7, 7, 5, 5, 5, 7, 13, 5, 7, 5, 11, 5, 5, 5, 7, 7, 5,
    11, 5, 5, 11, 5, 11, 5, 5, 7, 5, 11, 7, 7, 7, 5, 5, 5, 11, 7, 13, 5, 5, 7, 13, 5, 5, 11, 5, 7, 7,
    5, 5, 5, 7, 7, 5, 7, 5, 11, 5, 11, 5, 5, 7, 7, 5, 5, 7, 13, 7, 5, 7, 5, 7, 7, 13, 5, 11, 17, 5,
    5, 11, 7, 7, 5, 5, 11, 7, 7, 5, 5, 5, 5, 11, 5, 11, 5, 7, 7, 5, 11, 5, 7, 7, 5, 11, 7, 5, 11, 7,
    5, 5, 5, 7, 5, 5, 7, 5, 7, 13, 5, 11, 7, 13, 5, 11, 5, 5, 11, 7, 13, 5, 5, 7, 13, 5, 5, 7, 13, 19,
    5, 7, 5, 11, 7, 5, 7, 7, 7, 13, 5, 7, 7, 7, 5, 5, 11, 5, 7, 5, 11, 5, 5, 11, 5, 11, 5, 5, 11, 17,
    5, 5, 7, 7, 7, 5, 5, 5, 11, 17, 23, 5, 11, 7, 5, 11, 7, 7, 7, 5, 11, 5, 7, 7, 5, 5, 11, 5, 11, 7,
    13, 19, 5, 7, 5, 5, 5, 7, 13, 5, 5, 11, 17, 23, 29, 41, 7, 7, 7, 5, 11, 17, 5, 11, 7, 13, 5, 5, 7, 7,
    5, 5, 5, 11, 5, 11, 5, 5, 7, 7, 13, 7, 13, 7, 5, 11, 5, 5, 7, 7, 5, 7, 5, 7, 13, 5, 7, 5, 7, 5,
    5, 11, 7, 13, 19, 5, 5, 5, 11, 17, 23, 5, 5, 11, 7, 13, 5, 11, 7, 5, 5, 5, 5, 11, 17, 5, 5, 5, 11, 5,
    11, 7, 13, 7, 5, 11, 17, 7, 13, 5, 5, 5, 5, 11, 7, 13, 7, 7, 7, 13, 19, 5, 11, 17, 5, 11, 17, 23, 7, 7,
    5, 5, 5, 7, 5, 5, 11, 5, 11, 7, 13, 5, 11, 7, 7, 13, 5, 5, 11, 7, 13, 5, 11, 17, 5, 5, 5, 11, 7, 5,
    11, 17, 5, 11, 17, 23, 5, 7, 7, 5, 11, 17, 5, 7, 5, 11, 17, 5, 7, 5, 5, 5, 7, 13, 5, 11, 17, 23, 7, 5,
    5, 7, 7, 13, 5, 5, 5, 5, 7, 7, 13, 7, 7, 7, 13, 5, 7, 7, 13, 7, 5, 5, 7, 13, 19, 29, 5, 11, 17, 5,
    11, 7, 5, 7, 5, 5, 11, 17, 23, 7, 13, 5, 11, 17, 7, 5, 7, 13, 7, 13, 5, 11, 5, 7, 5, 5, 5, 5, 7, 7,
    5, 5, 5, 11, 5, 11, 7, 5, 7, 13, 5, 11, 7, 13, 5, 5, 5, 11, 17, 7, 13, 5, 7, 7, 5, 5, 7, 13, 19, 7,
    5, 11, 7, 7, 7, 5, 11, 7, 13, 7, 13, 5, 7, 7, 5, 11, 17, 23, 29, 5, 11, 7, 5, 7, 13, 5, 7, 5, 11, 5,
    5, 11, 5, 7, 7, 13, 19, 5, 11, 5, 11, 17, 7, 13, 19, 41, 5, 5, 11, 5, 5, 7, 13, 7, 7, 5, 7, 5, 11, 17,
    23, 5, 5, 11, 5, 11, 17, 23, 29, 5, 5, 5, 5, 7, 5, 11, 5, 7, 13, 5, 11, 5, 11, 17, 5, 11, 17, 7, 7, 13,
    19, 5, 11, 17, 7, 5, 5, 5, 11, 17, 23, 7, 5, 11, 5, 5, 11, 5, 7, 5, 5, 11, 5, 11, 5, 11, 5, 11, 7, 13,
    5, 5, 7, 7, 5, 5, 5, 11, 17, 7, 13, 5, 7, 13, 5, 5, 7, 5, 11, 7, 5, 5, 5, 11, 17, 23, 7, 5, 11, 7,
    13, 5, 7, 7, 13, 19, 5, 11, 7, 13, 5, 5, 11, 7, 13, 5, 7, 5, 11, 17, 5, 7, 5, 7, 5, 11, 5, 7, 13, 19,
    5, 11, 17, 23, 7, 13, 5, 7, 7, 5, 5, 11, 17, 23, 5, 5, 11, 17, 7, 7, 13, 5, 5, 11, 5, 11, 17, 5, 7, 7,
    13, 5, 5, 11, 17, 5, 11, 17, 23, 5, 11, 7, 5, 11, 5, 11, 5, 11, 7, 5, 11, 5, 11, 7, 7, 5, 11, 17, 23, 29,
    5, 11, 5, 11, 7, 5, 5, 11, 7, 13, 19, 7, 7, 13, 7, 13, 5, 11, 17, 5, 5, 7, 7, 7, 13, 19, 5, 11, 7, 13,
    5, 5, 5, 7, 13, 19, 29, 5, 11, 5, 5, 11, 17, 7, 5, 5, 5, 11, 17, 5, 11, 17, 5, 7, 5, 5, 5, 11, 7, 7,
    13, 7, 13, 7, 13, 19, 5, 5, 7, 13, 19, 7, 5, 11, 17, 23, 5, 5, 7, 5, 11, 5, 7, 13, 5, 11, 17, 23, 29, 5,
    11, 7, 7, 13, 7, 13, 5, 5, 11, 7, 13, 5, 7, 7, 5, 5, 11, 5, 7, 13, 5, 5, 5, 7, 5, 11, 5, 11, 17, 7,
    13, 7, 5, 11, 17, 5, 7, 7, 13, 5, 5, 5, 5, 11, 17, 23, 29, 7, 7, 13, 5, 7, 5, 11, 7, 5, 11, 5, 11, 17,
    5, 5, 7, 13, 19, 29, 7, 13, 7, 5, 11, 17, 7, 7, 7, 13, 5, 11, 7, 13, 5, 7, 13, 19]

def good (e p : ℕ) : Bool := decide (p ≤ 103) && decide (p ≤ e) && primeB p && primeB (e - p)

theorem table_ok : ∀ i, i < 894 → good (6 * (i + 2)) (ps.getD i 0) = true := by
  decide +kernel

end A234246Aux

open A234246Aux in
theorem OMA.solution : OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1.H1 := by
  intro e h8 h5372 hev h3
  obtain ⟨k, hk⟩ := hev
  obtain ⟨m, hm⟩ := h3
  have h := table_ok (e / 6 - 2) (by omega)
  rw [show 6 * (e / 6 - 2 + 2) = e by omega] at h
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, primeB_iff] at h
  have hle := h.1.1.2
  exact ⟨_, _, h.1.2, h.2, by omega, h.1.1.1⟩
