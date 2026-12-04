import OMAStatements.S_mo_202036

namespace OMA.P_mo_202036

open OMA.S_mo_202036

private lemma walks_snd_eq (n : ℕ) :
    (walks (n + 1)).2 = Polynomial.X * P n + (walks n).2 := rfl

private lemma P_succ_eq (n : ℕ) :
    P (n + 1) = (1 + Polynomial.X) * P n + (walks n).2 := rfl

private lemma P_recurrence (n : ℕ) :
    P (n + 2) = (Polynomial.X + 2) * P (n + 1) - P n := by
  have h1 : P (n + 2) = (1 + Polynomial.X) * P (n + 1) + (walks (n + 1)).2 := rfl
  have h2 : (walks (n + 1)).2 = Polynomial.X * P n + (walks n).2 := rfl
  have h3 : (walks n).2 = P (n + 1) - (1 + Polynomial.X) * P n := by
    have := P_succ_eq n
    linear_combination -this
  rw [h1, h2, h3]
  ring

private lemma P_zero : P 0 = 1 := rfl

private lemma P_one : P 1 = Polynomial.X + 2 := by
  simp only [P, walks]
  ring

private lemma P_eval_zero (n : ℕ) : (P n).eval 0 = (n + 1 : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [P_zero]
    | 1 => simp [P_one]
    | k + 2 =>
      rw [P_recurrence, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_ofNat, ih (k + 1) (by omega), ih k (by omega)]
      push_cast
      ring

private lemma P_ne_zero (n : ℕ) : P n ≠ 0 := by
  intro h
  have h0 := P_eval_zero n
  rw [h, Polynomial.eval_zero] at h0
  omega

private lemma P_exists_comp (n : ℕ) : ∃ f : R, P n = f.comp (P 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact ⟨1, by simp [P_zero]⟩
    | 1 => exact ⟨Polynomial.X, by simp⟩
    | k + 2 =>
      rcases ih (k + 1) (by omega) with ⟨f1, hf1⟩
      rcases ih k (by omega) with ⟨f0, hf0⟩
      refine ⟨Polynomial.X * f1 - f0, ?_⟩
      rw [P_recurrence, ← P_one, hf1, hf0]
      simp [Polynomial.sub_comp, Polynomial.mul_comp]

private lemma P_cassini (n : ℕ) : P n * P (n + 2) = P (n + 1) ^ 2 - 1 := by
  induction n with
  | zero =>
    have h2 : P 2 = (Polynomial.X + 2) ^ 2 - 1 := by
      rw [P_recurrence 0, P_one, P_zero]
      ring
    rw [P_zero, P_one, h2]
    ring
  | succ k ih =>
    have hrec : P (k + 3) = (Polynomial.X + 2) * P (k + 2) - P (k + 1) := P_recurrence (k + 1)
    have hrec' : P (k + 2) = (Polynomial.X + 2) * P (k + 1) - P k := P_recurrence k
    rw [hrec]
    linear_combination ih - P (k + 2) * hrec'

theorem solution : type_of% @OMA.S_mo_202036.main := by
  refine ⟨P_zero, P_one, ?_, ?_⟩
  · intro n
    exact ⟨P_ne_zero n, P_exists_comp n, P_cassini n⟩
  · rintro ⟨q, hq⟩
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℤ))) hq
    simp at hev

end OMA.P_mo_202036

theorem OMA.solution : type_of% @OMA.S_mo_202036.main :=
  OMA.P_mo_202036.solution
