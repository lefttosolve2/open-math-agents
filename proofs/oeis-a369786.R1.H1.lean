import OMAReductions.R_oeis_a369786_R1

namespace A9Poly
open Polynomial

theorem rev_one_add (m : ℕ) : (1 + X ^ m : ℕ[X]).reverse = 1 + X ^ m := by
  have hdeg : (1 + X ^ m : ℕ[X]).natDegree = m := by
    rw [add_comm]; exact natDegree_X_pow_add_C (n := m) (r := (1 : ℕ)) |>.trans rfl
  unfold reverse
  rw [hdeg, reflect_add]
  simp [reflect_one, reflect_monomial, add_comm]

theorem deg_one_add (m : ℕ) : (1 + X ^ m : ℕ[X]).natDegree = m := by
  rw [add_comm]; exact natDegree_X_pow_add_C

theorem poly_succ (n : ℕ) : OMA.S_oeis_a369786.poly (n + 1) = OMA.S_oeis_a369786.poly n * (1 + X ^ ((n + 1) ^ 2)) := by
  unfold OMA.S_oeis_a369786.poly
  rw [Finset.prod_Icc_succ_top (by omega)]

theorem rows (n : ℕ) : 6 * (OMA.S_oeis_a369786.poly n).natDegree = n * (n + 1) * (2 * n + 1) ∧
    (OMA.S_oeis_a369786.poly n).reverse = OMA.S_oeis_a369786.poly n := by
  induction n with
  | zero =>
    refine ⟨by simp [OMA.S_oeis_a369786.poly], ?_⟩
    simpa [OMA.S_oeis_a369786.poly] using Polynomial.reverse_C (1 : ℕ)
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hne : OMA.S_oeis_a369786.poly n ≠ 0 := by
      unfold OMA.S_oeis_a369786.poly
      rw [Finset.prod_ne_zero_iff]
      intro k _ h
      have := congrArg (fun p => p.coeff 0) h
      simp at this
    have hne2 : (1 + X ^ ((n + 1) ^ 2) : ℕ[X]) ≠ 0 := by
      intro h
      have := congrArg (fun p => p.coeff 0) h
      simp at this
    rw [poly_succ]
    constructor
    · rw [natDegree_mul hne hne2, deg_one_add]
      rw [mul_add, h1]
      ring
    · rw [reverse_mul_of_domain, h2, rev_one_add]

end A9Poly

theorem OMA.solution : OMA.R_oeis_a369786_R1.H1 := A9Poly.rows
