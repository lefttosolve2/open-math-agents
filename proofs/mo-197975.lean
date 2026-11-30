import OMAStatements.S_mo_197975

namespace OMA.X_mo_197975
open OMA.S_mo_197975 Polynomial

theorem taylor_ok (r : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ r) (z t : ℂ) :
    truncTaylor r p z t = p.eval (z + t) := by
  unfold truncTaylor
  rw [show z + t = t + z from add_comm z t, ← Polynomial.taylor_eval,
    Polynomial.eval_eq_sum_range' (n := r + 1) (by rw [Polynomial.natDegree_taylor]; omega)]
  simp [Polynomial.taylor_coeff]

end OMA.X_mo_197975

open OMA.X_mo_197975 OMA.S_mo_197975 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_197975.main := by
  refine ⟨fun r p hp => ⟨taylor_ok r p hp, fun hs z t hz ht => ?_⟩, ?_, ?_⟩
  · rw [taylor_ok r p hp]
    apply hs
    simp; linarith
  · intro z hz
    simp only [eval_pow, eval_X]
    apply pow_ne_zero
    intro h; rw [h] at hz; simp at hz
  · refine ⟨⟨-3/2, Real.sqrt 3 / 2⟩, by simp, ?_⟩
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    unfold truncTaylor
    rw [Polynomial.X_pow_eq_monomial]
    simp [Finset.sum_range_succ, Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial,
      Nat.choose]
    apply Complex.ext
    · simp [pow_succ]; nlinarith
    · simp [pow_succ]; linear_combination (-(Real.sqrt 3) / 8) * h3
