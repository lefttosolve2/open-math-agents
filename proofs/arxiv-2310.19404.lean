import OMAStatements.S_arxiv_2310_19404
import Mathlib
open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_19404.main := by
  intro k
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set p : ℝ[X] := ∑ j : Fin (k+1), C (g j) * X ^ (j : ℕ) with hp
  have hev : ∀ x : ℝ, p.eval x = 0 := by
    intro x
    have h := congrFun hg (Real.arctan x)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    have hc := Real.cos_arctan_pos x
    have hs : Real.sin (Real.arctan x) = x * Real.cos (Real.arctan x) := by
      have := Real.tan_arctan x
      rw [Real.tan_eq_sin_div_cos] at this
      field_simp at this
      linarith
    have h2 : (∑ j : Fin (k+1), g j * x ^ (j:ℕ)) * Real.cos (Real.arctan x) ^ k = 0 := by
      rw [← h, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hs, mul_pow]
      have hj : (j:ℕ) ≤ k := Nat.lt_succ_iff.mp j.isLt
      have e : Real.cos (Real.arctan x) ^ k = Real.cos (Real.arctan x) ^ (j:ℕ) * Real.cos (Real.arctan x) ^ (k - (j:ℕ)) := by
        rw [← pow_add, Nat.add_sub_cancel' hj]
      rw [e]; ring
    have hck : Real.cos (Real.arctan x) ^ k ≠ 0 := pow_ne_zero _ hc.ne'
    have h3 := (mul_eq_zero.mp h2).resolve_right hck
    rw [hp, eval_finsetSum]
    simpa using h3
  have hp0 : p = 0 := Polynomial.funext (fun x => by simpa using hev x)
  intro i
  have := congrArg (fun q => q.coeff (i:ℕ)) hp0
  simp only [hp, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single i] at this
  · simpa using this
  · intro b _ hb
    rw [if_neg]
    intro h; exact hb (Fin.ext h.symm)
  · simp
