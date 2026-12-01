import OMAStatements.S_arxiv_2007_02732

/-!
Proof. Write `P(Y) = f(X + nY/2) g(X - mY/2)`; substituting `-Y` for `Y` turns `P` into the
second product, so `E = P(Y) - P(-Y)` and the coefficient of `Y^j` in `E` is
`(1 - (-1)^j) P_j`. Hence `E` has no constant term and only odd powers of `Y`, so
`E = Y * expand 2 (contract 2 (divX E))`. For `f = X^r`, `g = X^s` the coefficient of `Y` in
`E` is `2 P_1`, computed with the derivative in `Y` at `Y = 0`:
`P_1 = (r n / 2 - s m / 2) X^(r+s-1)`.
-/

namespace OMA.S_arxiv_2007_02732

open Polynomial

theorem shift_neg {𝕜 : Type*} [Field 𝕜] (c : 𝕜) (f : Polynomial 𝕜) :
    shift (-c) f = (shift c f).comp (C (-1) * X) := by
  induction f using Polynomial.induction_on with
  | C a => simp [shift]
  | add p q hp hq => simp only [shift, map_add] at *; rw [hp, hq, add_comp]
  | monomial n a h =>
    simp only [shift, map_mul, map_pow, aeval_C, aeval_X, Polynomial.algebraMap_apply,
      mul_comp, pow_comp, C_comp, add_comp, X_comp, map_neg, map_one, algebraMap_eq]
    ring

theorem E_eq {𝕜 : Type*} [Field 𝕜] (f g : Polynomial 𝕜) (m n : ℤ) :
    E f g m n = shift ((n : 𝕜) / 2) f * shift (-((m : 𝕜) / 2)) g -
      (shift ((n : 𝕜) / 2) f * shift (-((m : 𝕜) / 2)) g).comp (C (-1) * X) := by
  unfold E
  rw [mul_comp, ← shift_neg, ← shift_neg, neg_neg]

theorem odd_coeff {R : Type*} [CommRing R] (P : Polynomial R) (j : ℕ) :
    (P - P.comp (C (-1) * X)).coeff j = P.coeff j * (1 - (-1) ^ j) := by
  rw [coeff_sub, comp_C_mul_X_coeff]; ring

theorem odd_form {R : Type*} [CommRing R] (P : Polynomial R) :
    P - P.comp (C (-1) * X) = X * expand R 2 (contract 2 (divX (P - P.comp (C (-1) * X)))) := by
  set Q := P - P.comp (C (-1) * X) with hQ
  have h0 : Q.coeff 0 = 0 := by rw [hQ, odd_coeff]; ring
  have hD : divX Q = expand R 2 (contract 2 (divX Q)) := by
    ext k
    rw [coeff_expand (by norm_num)]
    split_ifs with hk
    · rw [coeff_contract (by norm_num), Nat.div_mul_cancel hk]
    · rw [coeff_divX, hQ, odd_coeff]
      have : Even (k + 1) := by
        rcases Nat.even_or_odd k with he | ho
        · exact absurd (even_iff_two_dvd.1 he) hk
        · exact ho.add_one
      rw [this.neg_one_pow]; ring
  rw [← hD]
  conv_lhs => rw [← divX_mul_X_add Q, h0]
  simp [mul_comm]

theorem coeff_one_shift {𝕜 : Type*} [Field 𝕜] (r s : ℕ) (a b : 𝕜) :
    (shift a (X ^ r) * shift b (X ^ s)).coeff 1 = C ((r : 𝕜) * a + s * b) * X ^ (r + s - 1) := by
  have hc : ∀ p : Polynomial (Polynomial 𝕜), p.coeff 1 = (derivative p).eval 0 := by
    intro p; rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp
  rw [hc]
  simp only [shift, map_pow, aeval_X, derivative_mul, derivative_pow, derivative_add,
    derivative_C, derivative_X, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  simp
  rcases r with _ | r <;> rcases s with _ | s <;> simp <;> ring

end OMA.S_arxiv_2007_02732

open Polynomial in
open OMA.S_arxiv_2007_02732 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_02732.main := by
  intro 𝕜 _ _
  refine ⟨fun f g m n => ?_, fun r s m n h hE => ?_⟩
  · rw [E_eq]
    exact ⟨_, odd_form _⟩
  · have h1 : (E (X ^ r : Polynomial 𝕜) (X ^ s) m n).coeff 1 = h.coeff 0 := by
      rw [hE, show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul, coeff_expand (by norm_num)]
      simp
    rw [← h1, E_eq, odd_coeff, coeff_one_shift]
    have h2 : (1 - (-1) ^ 1 : Polynomial 𝕜) = C 2 := by
      rw [pow_one, sub_neg_eq_add, show (1 : Polynomial 𝕜) + 1 = C (1 + 1) by simp]; norm_num
    rw [h2, mul_comm, ← mul_assoc, ← C_mul]
    congr 2
    ring
