import OMAStatements.S_mo_165165
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_165165.main := by
  intro H
  obtain ⟨h, q, hhom, hharm, hev, -⟩ := H 1 1 Nat.one_pos ![0, 1] (by
    intro i; fin_cases i <;> simp)
  -- the degree two component in one variable
  have h2 : (h 1).IsHomogeneous 2 := by simpa using hhom 1
  have hh : MvPolynomial.pderiv (0 : Fin 1) (MvPolynomial.pderiv (0 : Fin 1) (h 1)) = 0 := by
    have := hharm 1
    rwa [Fin.sum_univ_one] at this
  have hψ : (MvPolynomial.pderiv (0 : Fin 1) (h 1)).IsHomogeneous 1 := h2.pderiv
  -- Euler identity for the derivative, then for the polynomial itself
  have e1 := hψ.sum_X_mul_pderiv
  have e2 := h2.sum_X_mul_pderiv
  rw [Fin.sum_univ_one] at e1 e2
  rw [hh, mul_zero, one_smul] at e1
  rw [← e1, mul_zero] at e2
  have e3 := congrArg (MvPolynomial.eval (Pi.single (⟨0, Nat.one_pos⟩ : Fin 1) (1 : ℝ))) e2
  rw [map_zero, map_nsmul, hev 1] at e3
  simp at e3
