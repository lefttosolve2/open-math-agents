import OMAStatements.S_mo_202036
open OMA.S_mo_202036
namespace OMAAux_S_mo_202036

theorem main_aux :
    P 0 = 1 ∧ P 1 = Polynomial.X + 2 ∧
    (∀ n : ℕ, P n ≠ 0 ∧ (∃ f : R, P n = f.comp (P 1)) ∧
      P n * P (n+2) = P (n+1)^2 - 1) ∧
    ¬ (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ∣
      (MvPolynomial.X (1 : Fin 2))^2 - 1  := by
  have h0 : P 0 = 1 := rfl
  have h1 : P 1 = Polynomial.X + 2 := by
    show (1 + Polynomial.X) * (1 : R) + 1 = _
    ring
  have hrec : ∀ n, P (n+2) = (Polynomial.X + 2) * P (n+1) - P n := by
    intro n
    show (1 + Polynomial.X) * ((1 + Polynomial.X) * (walks n).1 + (walks n).2)
        + (Polynomial.X * (walks n).1 + (walks n).2)
      = (Polynomial.X + 2) * ((1 + Polynomial.X) * (walks n).1 + (walks n).2) - (walks n).1
    ring
  have h2 : P 2 = (Polynomial.X + 2)^2 - 1 := by rw [hrec 0, h1, h0]; ring
  have hcass : ∀ n, P n * P (n+2) = P (n+1)^2 - 1 := by
    intro n
    induction n with
    | zero => rw [h0, h2, h1]; ring
    | succ n ih =>
      show P (n+1) * P (n+1+2) = P (n+2)^2 - 1
      rw [show n+1+2 = (n+1)+2 from rfl, hrec (n+1)]
      show P (n+1) * ((Polynomial.X + 2) * P (n+2) - P (n+1)) = P (n+2)^2 - 1
      rw [hrec n] at ih ⊢
      linear_combination ih
  have hcomp : ∀ n : ℕ, P n = (Polynomial.Chebyshev.S ℤ n).comp (P 1) ∧
      P (n+1) = (Polynomial.Chebyshev.S ℤ ((n:ℤ)+1)).comp (P 1) := by
    intro n
    induction n with
    | zero => simp [h0, Polynomial.Chebyshev.S_zero, Polynomial.Chebyshev.S_one]
    | succ n ih =>
      refine ⟨by simpa using ih.2, ?_⟩
      have e : (((n+1 : ℕ) : ℤ) + 1) = (n:ℤ) + 2 := by push_cast; ring
      rw [e, Polynomial.Chebyshev.S_add_two, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp,
        ← ih.1, ← ih.2, show n+1+1 = n+2 from rfl, hrec n, h1]
  have hne : ∀ n : ℕ, (P n).eval 0 = (n:ℤ) + 1 ∧ (P (n+1)).eval 0 = (n:ℤ) + 2 := by
    intro n
    induction n with
    | zero => simp [h0, h1]
    | succ n ih =>
      refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
      rw [show n+1+1 = n+2 from rfl, hrec n]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_ofNat, ih.1, ih.2]
      push_cast; ring
  refine ⟨h0, h1, fun n => ⟨?_, ⟨_, (hcomp n).1⟩, hcass n⟩, ?_⟩
  · intro h
    have := (hne n).1
    rw [h, Polynomial.eval_zero] at this
    omega
  · rintro ⟨g, hg⟩
    have := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → ℤ)) hg
    simp at this
end OMAAux_S_mo_202036

theorem OMA.solution : type_of% @OMA.S_mo_202036.main := by exact @OMAAux_S_mo_202036.main_aux
