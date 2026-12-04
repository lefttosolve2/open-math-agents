import OMAStatements.S_mo_385917

-- Credit: @Oceanswave

/-!
Every additive term of `F` lies in the square of the maximal ideal `(X 0, X 1)`, so `F` and both
formal partial derivatives `pderiv 0 F`, `pderiv 1 F` vanish at the origin `(0, 0)`.
-/

open MvPolynomial

private lemma eval_zero_pderiv_mul {i : Fin 2} {p q : MvPolynomial (Fin 2) ℚ}
    (hp : eval (fun _ => 0) p = 0) (hq : eval (fun _ => 0) q = 0) :
    eval (fun _ => 0) (pderiv i (p * q)) = 0 := by
  rw [pderiv_mul, map_add, map_mul, map_mul, hp, hq]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_385917.main := by
  have hF : OMA.S_mo_385917.F =
      X 1 * X 1 ^ 3 -
      ((2 * X 0 ^ 8 + X 0 ^ 4 + 2) * X 1) * X 1 ^ 2 +
      ((2 * X 0 ^ 16 + 4 * X 0 ^ 14 + 3 * X 0 ^ 12 + 4 * X 0 ^ 2 + 2) * X 1) * X 1 -
      (4 * X 0 ^ 2 * (X 0 ^ 20 + X 0 ^ 16 + 4)) * X 1 +
      X 0 * (X 0 ^ 3 * (4 * X 0 ^ 24 - 3 * X 0 ^ 20 + 4)) := by
    rw [OMA.S_mo_385917.F]
    ring
  have hpderiv : ∀ i : Fin 2, eval (fun _ => 0) (pderiv i OMA.S_mo_385917.F) = 0 := by
    intro i
    rw [hF]
    simp only [map_add, map_sub]
    rw [eval_zero_pderiv_mul (by simp) (by simp)]
    rw [eval_zero_pderiv_mul (by simp) (by simp)]
    rw [eval_zero_pderiv_mul (by simp) (by simp)]
    rw [eval_zero_pderiv_mul (by simp) (by simp)]
    rw [eval_zero_pderiv_mul (by simp) (by simp)]
    ring
  refine ⟨?_, hpderiv 0, hpderiv 1⟩
  simp [OMA.S_mo_385917.F]
