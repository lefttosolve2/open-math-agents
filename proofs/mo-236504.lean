import OMAStatements.S_mo_236504
import Mathlib

namespace CosAux

theorem evalx (P : MvPolynomial (Fin 2) ℝ) (y0 x : ℝ) :
    (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C y0] P).eval x =
      MvPolynomial.eval ![x, y0] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, hp,
      map_mul, MvPolynomial.eval_X]
    congr 1
    fin_cases i <;> simp

theorem evaly (P : MvPolynomial (Fin 2) ℝ) (x0 y : ℝ) :
    (MvPolynomial.eval₂ Polynomial.C ![Polynomial.C x0, Polynomial.X] P).eval y =
      MvPolynomial.eval ![x0, y] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, hp,
      map_mul, MvPolynomial.eval_X]
    congr 1
    fin_cases i <;> simp

theorem vanish (P : MvPolynomial (Fin 2) ℝ)
    (hP : ∀ x : ℝ, MvPolynomial.eval ![x, Real.cos x] P = 0) :
    ∀ x y : ℝ, MvPolynomial.eval ![x, y] P = 0 := by
  have step1 : ∀ y0 ∈ Set.Icc (-1 : ℝ) 1, ∀ x, MvPolynomial.eval ![x, y0] P = 0 := by
    intro y0 hy0 x
    set Q := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C y0] P with hQ
    have hQ0 : Q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply Set.infinite_of_injective_forall_mem
        (f := fun k : ℕ => Real.arccos y0 + k * (2 * Real.pi))
      · intro a b hab
        simp only [add_right_inj] at hab
        have := mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) hab
        exact_mod_cast this
      · intro k
        simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
        rw [hQ, evalx]
        have hc : Real.cos (Real.arccos y0 + k * (2 * Real.pi)) = y0 := by
          rw [Real.cos_add_nat_mul_two_pi, Real.cos_arccos hy0.1 hy0.2]
        have := hP (Real.arccos y0 + k * (2 * Real.pi))
        rwa [hc] at this
    rw [← evalx, ← hQ, hQ0, Polynomial.eval_zero]
  intro x y
  set Q := MvPolynomial.eval₂ Polynomial.C ![Polynomial.C x, Polynomial.X] P with hQ
  have hQ0 : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1))
    intro y0 hy0
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    rw [hQ, evaly]
    exact step1 y0 hy0 x
  rw [← evaly, ← hQ, hQ0, Polynomial.eval_zero]

end CosAux

theorem OMA.solution : type_of% @OMA.S_mo_236504.main := by
  refine ⟨fun P hP => ?_, ?_⟩
  · apply MvPolynomial.funext
    intro v
    have h := CosAux.vanish P hP (v 0) (v 1)
    have hv : (![v 0, v 1] : Fin 2 → ℝ) = v := by
      ext i; fin_cases i <;> rfl
    rw [hv] at h
    simpa using h
  · rintro ⟨P, hP⟩
    have hv : ∀ x, MvPolynomial.eval ![x, Real.cos x] P = 0 := fun x => (hP x _).2 rfl
    have h := (hP 0 2).1 (CosAux.vanish P hv 0 2)
    rw [Real.cos_zero] at h
    norm_num at h
