import OMAStatements.S_mo_335539
open Polynomial OMA.S_mo_335539

private def upd (f : ℕ → ℤ) (i : ℕ) : ℕ → ℕ → ℤ
  | 0, k => f k
  | n+1, k => upd f i n k - (if i ≤ k then upd f i n (k-i) else 0)

private theorem upd_spec (p : ℤ[X]) (i n k : ℕ) :
    (p * (1-X^i)^n).coeff k = upd p.coeff i n k := by
  induction n generalizing k with
  | zero => simp [upd]
  | succ n ih => rw [pow_succ, ← mul_assoc, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']; simp only [upd, ih]

private def vals : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => upd (vals n) (n+1) (n+1) k

private theorem vals_spec (n k : ℕ) : (∏ i ∈ Finset.Icc 1 n, (1-X^i)^i : ℤ[X]).coeff k = vals n k := by
  induction n generalizing k with
  | zero => simp [vals, coeff_one]
  | succ n ih => rw [Finset.prod_Icc_succ_top (by omega), upd_spec]; exact congrArg (fun f => upd f (n+1) (n+1) k) (funext ih)

private theorem upd_lt (f : ℕ → ℤ) (i n k : ℕ) (h : k < i) : upd f i n k = f k := by
  induction n with
  | zero => rfl
  | succ n ih => simp [upd, not_le.mpr h, ih]

set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_335539.main := by
  intro N h k hk
  rw [vals_spec]
  induction N, h using Nat.le_induction with
  | base => interval_cases k <;> decide
  | succ n hn ih => change upd (vals n) (n+1) (n+1) k = _; rw [upd_lt _ _ _ _ (by omega), ih]
