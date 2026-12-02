import OMAStatements.S_arxiv_2005_03128
import Mathlib

open Polynomial

namespace A200503128

open OMA.S_arxiv_2005_03128

lemma dM_mono (a c : ℤ) (n : ℕ) :
    dM a (C c * X ^ n) = C (c * ((n : ℤ) + a)) * X ^ (n + 1) := by
  unfold dM d
  rw [derivative_C_mul_X_pow]
  cases n with
  | zero => simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul, zero_add, pow_zero, mul_one,
      CharP.cast_eq_zero, map_mul]; ring
  | succ m =>
    simp only [map_mul, map_add, map_natCast, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring

lemma fact_choose (r : ℤ) (k : ℕ) :
    (k.factorial : ℤ) * Ring.choose r k = (descPochhammer ℤ k).eval r := by
  rw [eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

lemma desc_succ (r : ℤ) (k : ℕ) :
    (descPochhammer ℤ (k + 1)).eval (r + 1) = (r + 1) * (descPochhammer ℤ k).eval r := by
  rw [descPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_sub, eval_X, eval_one,
    add_sub_cancel_right]

theorem final : ∀ (a : ℤ) (ℓ k : ℕ),
    (dM a)^[k] (X ^ ℓ) =
      C ((k.factorial : ℤ) * Ring.choose ((ℓ : ℤ) + k + a - 1) k) * X ^ (ℓ + k) := by
  intro a ℓ k
  induction k with
  | zero => simp [Ring.choose_zero_right]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, dM_mono, fact_choose, fact_choose]
    congr 1
    congr 1
    have : ((ℓ : ℤ) + ↑(k + 1) + a - 1) = ((ℓ : ℤ) + k + a - 1) + 1 := by push_cast; ring
    rw [this, desc_succ]
    push_cast; ring

end A200503128

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_03128.main := A200503128.final
