import OMAStatements.S_mo_70548

open OMA.S_mo_70548

def OMA.sqPow (b : ℕ) : ℕ → ℕ
  | 0 => b
  | n + 1 =>
      let x := OMA.sqPow b n
      x * x

lemma OMA.sqPow_eq (b n : ℕ) : OMA.sqPow b n = b ^ (2 ^ n) := by
  induction n with
  | zero => simp [OMA.sqPow]
  | succ n ih =>
      change OMA.sqPow b n * OMA.sqPow b n = b ^ (2 ^ (n + 1))
      simp only [ih]
      rw [pow_succ, pow_mul, pow_two]

lemma OMA.a_sqPow (n : ℕ) :
    a n = Nat.gcd (OMA.sqPow 2 n - 1) (OMA.sqPow 3 n - 1) := by
  unfold a
  rw [← OMA.sqPow_eq, ← OMA.sqPow_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_70548.main := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  have h : n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by
    omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [OMA.a_sqPow]
    decide
