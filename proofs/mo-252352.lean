import OMAStatements.S_mo_252352
import Mathlib

open Polynomial

/-- `p = X²` is even, of degree `2`, with both roots real, but `q(x) q(-x)` has leading
coefficient `-a²` for `q = a X + b`, so it never equals `X²`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by
  intro h
  obtain ⟨q, hq1, -, hp⟩ := h 1 (X ^ 2) one_pos (by simp) (by simp [neg_sq])
    (by simp [roots_X_pow])
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, q = C a * X + C b :=
    ⟨q.coeff 1, q.coeff 0, eq_X_add_C_of_natDegree_le_one hq1.le⟩
  subst hab
  have h0 := congrArg (eval 0) hp
  have h1 := congrArg (eval 1) hp
  simp only [eval_pow, eval_X, eval_mul, eval_add, eval_C, eval_comp, eval_neg] at h0 h1
  nlinarith [sq_nonneg a, sq_nonneg b]
