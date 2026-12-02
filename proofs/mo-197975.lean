import OMAStatements.S_mo_197975
import Mathlib

open Polynomial OMA.S_mo_197975

theorem OMA.solution : type_of% @OMA.S_mo_197975.main := by
  have key : ∀ r : ℕ, ∀ p : ℂ[X], p.natDegree ≤ r →
      ∀ z t : ℂ, truncTaylor r p z t = p.eval (z+t) := by
    intro r p hp z t
    unfold truncTaylor
    have h1 : (taylor z p).natDegree < r + 1 := by
      rw [natDegree_taylor]; omega
    rw [add_comm z t, ← taylor_eval, eval_eq_sum_range' h1]
    simp only [taylor_coeff]
  refine ⟨fun r p hp => ⟨key r p hp, ?_⟩, ?_, ?_⟩
  · intro hs z t hz ht
    rw [key r p hp]
    apply hs
    simp only [Complex.add_im]
    linarith
  · intro z hz
    simp only [eval_pow, eval_X]
    apply pow_ne_zero
    intro h
    rw [h] at hz
    simp at hz
  · refine ⟨⟨-3/2, Real.sqrt 3 / 2⟩, ?_, ?_⟩
    · show 0 < Real.sqrt 3 / 2
      positivity
    · unfold truncTaylor
      rw [X_pow_eq_monomial]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_monomial, eval_monomial]
      norm_num
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have h4 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, pow_two, h3]
      have h5 : Real.sqrt 3 ^ 2 = 3 := by rw [pow_two, h3]
      apply Complex.ext <;> simp [pow_succ, Complex.mul_re, Complex.mul_im] <;> ring_nf <;> nlinarith [h3, h4, h5]
