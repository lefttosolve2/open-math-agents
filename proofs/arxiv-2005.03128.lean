import OMAStatements.S_arxiv_2005_03128

open Polynomial

namespace P2005

lemma key (r : ℤ) (k : ℕ) :
    ((k + 1).factorial : ℤ) * Ring.choose (r + 1) (k + 1) = (r + 1) * ((k.factorial : ℤ) * Ring.choose r k) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose (r + 1) (k + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose r k
  rw [nsmul_eq_mul] at h1 h2
  rw [← h1, ← h2, ← Polynomial.eval_eq_smeval, ← Polynomial.eval_eq_smeval,
    descPochhammer_succ_left, eval_mul, eval_comp, eval_X, eval_sub, eval_X, eval_one]
  ring_nf

lemma step (a c : ℤ) (n : ℕ) :
    OMA.S_arxiv_2005_03128.dM a (C c * X ^ n) = C (((n : ℤ) + a) * c) * X ^ (n + 1) := by
  unfold OMA.S_arxiv_2005_03128.dM OMA.S_arxiv_2005_03128.d
  rcases n with _ | m
  · simp
    ring
  · rw [derivative_C_mul_X_pow]
    simp only [Nat.add_sub_cancel, map_mul, map_add]
    ring

end P2005

open P2005 OMA.S_arxiv_2005_03128

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_03128.main := by
  intro a ℓ k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, step]
    have := key ((ℓ : ℤ) + k + a - 1) k
    have e : ((ℓ : ℤ) + ((k + 1 : ℕ) : ℤ) + a - 1) = ((ℓ : ℤ) + k + a - 1) + 1 := by push_cast; ring
    rw [e, this, ← add_assoc]
    congr 2
    push_cast
    ring

