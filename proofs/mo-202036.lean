import OMAStatements.S_mo_202036
import Mathlib

namespace OMA.S_mo_202036

theorem walks_succ_fst (n : ℕ) :
    (walks (n+1)).1 = (1 + Polynomial.X) * (walks n).1 + (walks n).2 := rfl

theorem walks_succ_snd (n : ℕ) :
    (walks (n+1)).2 = Polynomial.X * (walks n).1 + (walks n).2 := rfl

theorem P_def (n : ℕ) : P n = (walks n).1 := rfl

theorem P_succ (n : ℕ) :
    P (n+1) = (1 + Polynomial.X) * (walks n).1 + (walks n).2 := rfl

theorem P_succ_succ (n : ℕ) :
    P (n+2) = (1 + Polynomial.X) * ((1 + Polynomial.X) * (walks n).1 + (walks n).2)
      + (Polynomial.X * (walks n).1 + (walks n).2) := rfl

theorem walks_inv (n : ℕ) :
    (walks n).2 ^ 2 + Polynomial.X * (walks n).1 * (walks n).2
      - Polynomial.X * (walks n).1 ^ 2 = 1 := by
  induction n with
  | zero =>
    show (1 : R) ^ 2 + Polynomial.X * 1 * 1 - Polynomial.X * 1 ^ 2 = 1
    ring
  | succ n ih =>
    rw [walks_succ_fst, walks_succ_snd]
    linear_combination ih

theorem walks_eval (n : ℕ) :
    (walks n).1.eval 0 = (n : ℤ) + 1 ∧ (walks n).2.eval 0 = 1 := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · show (1 : R).eval 0 = ((0 : ℕ) : ℤ) + 1
      simp
    · show (1 : R).eval 0 = 1
      simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [walks_succ_fst, walks_succ_snd]
    refine ⟨?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_one, h1, h2]
      push_cast
      ring
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_one, h1, h2]
      ring

theorem P_one : P 1 = Polynomial.X + 2 := by
  show (1 + Polynomial.X) * (1 : R) + 1 = Polynomial.X + 2
  ring

theorem P_ne_zero (n : ℕ) : P n ≠ 0 := by
  intro h
  have hE := (walks_eval n).1
  rw [← P_def, h, Polynomial.eval_zero] at hE
  omega

theorem P_comp (n : ℕ) : ∃ f : R, P n = f.comp (P 1) := by
  refine ⟨(P n).comp (Polynomial.X - Polynomial.C 2), ?_⟩
  rw [P_one, Polynomial.comp_assoc]
  have h : (Polynomial.X - Polynomial.C 2 : Polynomial ℤ).comp (Polynomial.X + 2)
      = Polynomial.X := by
    simp
  rw [h, Polynomial.comp_X]

theorem P_rec (n : ℕ) : P n * P (n+2) = P (n+1)^2 - 1 := by
  have hJ := walks_inv n
  rw [P_succ_succ, P_succ, P_def]
  linear_combination (-1 : R) * hJ

end OMA.S_mo_202036

theorem OMA.solution : type_of% @OMA.S_mo_202036.main := by
  refine ⟨rfl, OMA.S_mo_202036.P_one, ?_, ?_⟩
  · intro n
    exact ⟨OMA.S_mo_202036.P_ne_zero n, OMA.S_mo_202036.P_comp n, OMA.S_mo_202036.P_rec n⟩
  · rintro ⟨q, hq⟩
    have h := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) hq
    simp at h
