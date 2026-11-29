import OMAStatements.S_oeis_a262147

namespace OMA.S_oeis_a262147

private theorem phase_shift (n k : ℕ) : phase (n + 6 * k) = phase n := by
  apply Fin.ext
  change (n + 6 * k) % 6 = n % 6
  omega

private theorem terms_shift (n k : ℕ) : terms (n + 6 * k) = block (n / 6 + k) (phase n) := by
  unfold terms
  rw [phase_shift, show (n + 6 * k) / 6 = n / 6 + k by omega]

private theorem power_shift (n c : ℕ) : (7 : ℤ)^(2 * (n + 1) + c) = 49 * 7^(2 * n + c) := by
  rw [show 2 * (n + 1) + c = 2 * n + c + 2 by omega, pow_add]
  ring

private theorem regular (k : ℕ) :
    base (2 * k) = 3 * (7 : ℤ)^(2 * k + 1) - 18 ∧
    base (2 * k + 1) = 3 * (7 : ℤ)^(2 * k + 2) - 32 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
      have half : base (2 * (k + 1)) = 3 * (7 : ℤ)^(2 * (k + 1) + 1) - 18 := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, base.eq_2, ih.2]
        rw [if_neg (by omega), show 2 * k + 1 + 1 + 1 = (2 * k + 2) + 1 by omega,
            pow_succ (7 : ℤ) (2 * k + 2)]
        ring
      refine ⟨half, ?_⟩
      rw [base.eq_2, half, if_pos (by omega)]
      rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by omega,
          pow_succ (7 : ℤ) (2 * (k + 1) + 1)]
      ring

private theorem even_base (k : ℕ) : base (2 * k) = 3 * (7 : ℤ)^(2 * k + 1) - 18 := (regular k).1

private theorem odd_base (k : ℕ) : base (2 * k + 1) = 3 * (7 : ℤ)^(2 * k + 2) - 32 := (regular k).2

private theorem reduced (k : ℕ) :
    (base (2 * k + 1) + 18) / 7 = 3 * (7 : ℤ)^(2 * k + 1) - 2 := by
  rw [(regular k).2, show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
  have e : 3 * ((7 : ℤ)^(2 * k + 1) * 7) - 32 + 18 =
      7 * (3 * (7 : ℤ)^(2 * k + 1) - 2) := by ring
  rw [e]
  omega

private theorem block_recurrence (k : ℕ) (p : Fin 6) :
    block (k + 2) p = 50 * block (k + 1) p - 49 * block k p := by
  fin_cases p
  case «4» =>
    change (base (2 * (k + 2) + 1) + 18) / 7 =
      50 * ((base (2 * (k + 1) + 1) + 18) / 7) - 49 * ((base (2 * k + 1) + 18) / 7)
    rw [reduced (k + 2), reduced (k + 1), reduced k, power_shift (k + 1), power_shift k]
    ring
  all_goals
    simp [block, even_base, odd_base]
    rw [power_shift (k + 1), power_shift k]
    ring

end OMA.S_oeis_a262147

open OMA.S_oeis_a262147

theorem OMA.solution : type_of% @OMA.S_oeis_a262147.main := by
  intro n
  rw [terms_shift n 2, terms_shift n 1]
  exact block_recurrence (n / 6) (phase n)
