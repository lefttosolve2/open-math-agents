import OMAStatements.S_mo_202036
import Mathlib

/-!
Write u n = P n and w n = (walks n).2. Then u (n+2) = (X + 2) u (n+1) - u n, and the quantity
u n ^ 2 + u (n+1) ^ 2 - (X + 2) u n u (n+1) is constantly 1, which gives the identity.
Evaluating at 0 gives u n (0) = n + 1, so P n is nonzero; P n is (P n).comp (X - 2) composed with X + 2.
Finally X 0 does not divide X 1 ^ 2 - 1 since evaluating at 0 gives 0 = -1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_202036.main := by
  have hw : ∀ n, OMA.S_mo_202036.walks (n+1) =
      ((1 + Polynomial.X) * (OMA.S_mo_202036.walks n).1 + (OMA.S_mo_202036.walks n).2,
        Polynomial.X * (OMA.S_mo_202036.walks n).1 + (OMA.S_mo_202036.walks n).2) := fun n => rfl
  have hP0 : OMA.S_mo_202036.P 0 = 1 := rfl
  have hP1 : OMA.S_mo_202036.P 1 = Polynomial.X + 2 := by
    show (1 + Polynomial.X) * (1 : Polynomial ℤ) + 1 = Polynomial.X + 2
    ring
  have hP : ∀ n, OMA.S_mo_202036.P (n+1) =
      (1 + Polynomial.X) * OMA.S_mo_202036.P n + (OMA.S_mo_202036.walks n).2 := fun n => rfl
  have hW : ∀ n, (OMA.S_mo_202036.walks (n+1)).2 =
      Polynomial.X * OMA.S_mo_202036.P n + (OMA.S_mo_202036.walks n).2 := fun n => rfl
  have hrec : ∀ n, OMA.S_mo_202036.P (n+2) =
      (Polynomial.X + 2) * OMA.S_mo_202036.P (n+1) - OMA.S_mo_202036.P n := by
    intro n
    have h1 : OMA.S_mo_202036.P (n+2) = (1 + Polynomial.X) * OMA.S_mo_202036.P (n+1)
        + (OMA.S_mo_202036.walks (n+1)).2 := rfl
    linear_combination h1 + hW n - hP n
  have hinv : ∀ n, OMA.S_mo_202036.P n ^ 2 + OMA.S_mo_202036.P (n+1) ^ 2
      - (Polynomial.X + 2) * OMA.S_mo_202036.P n * OMA.S_mo_202036.P (n+1) = 1 := by
    intro n
    induction n with
    | zero => rw [hP0, hP1]; ring
    | succ n ih =>
      show OMA.S_mo_202036.P (n+1) ^ 2 + OMA.S_mo_202036.P (n+2) ^ 2
        - (Polynomial.X + 2) * OMA.S_mo_202036.P (n+1) * OMA.S_mo_202036.P (n+2) = 1
      rw [hrec n]
      linear_combination ih
  have hev : ∀ n : ℕ, (OMA.S_mo_202036.walks n).1.eval 0 = (n : ℤ) + 1 ∧
      (OMA.S_mo_202036.walks n).2.eval 0 = 1 := by
    intro n
    induction n with
    | zero => exact ⟨by simp [OMA.S_mo_202036.walks], by simp [OMA.S_mo_202036.walks]⟩
    | succ n ih =>
      rw [hw]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X,
        ih.1, ih.2, Nat.cast_add, Nat.cast_one]
      constructor <;> ring
  refine ⟨hP0, hP1, fun n => ⟨?_, ?_, ?_⟩, ?_⟩
  · intro h
    have h2 := (hev n).1
    rw [show (OMA.S_mo_202036.walks n).1 = OMA.S_mo_202036.P n from rfl, h,
      Polynomial.eval_zero] at h2
    omega
  · refine ⟨(OMA.S_mo_202036.P n).comp (Polynomial.X - 2), ?_⟩
    rw [hP1, Polynomial.comp_assoc]
    simp
  · rw [hrec n]
    linear_combination -(hinv n)
  · rintro ⟨q, hq⟩
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) hq
    simp at this
