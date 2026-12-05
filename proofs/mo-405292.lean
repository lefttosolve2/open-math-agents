import OMAStatements.S_mo_405292
import Mathlib

/-- The triangular map `x ↦ x + c y^n`, `y ↦ y` (with `c = 1` or `c = -1`). -/
noncomputable def OMA.sig405292 (R : Type) [CommRing R] (c : R) (n : ℕ) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 ^ n, MvPolynomial.X 1]

theorem OMA.comp405292 (R : Type) [CommRing R] (c d : R) (h : c + d = 0) (n : ℕ) :
    (OMA.sig405292 R c n).comp (OMA.sig405292 R d n) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro i
  have hd : MvPolynomial.C d = -(MvPolynomial.C c : MvPolynomial (Fin 2) R) := by
    rw [← map_neg]
    congr 1
    linear_combination h
  fin_cases i
  · simp [OMA.sig405292, hd]
  · simp [OMA.sig405292]

theorem OMA.solution : type_of% @OMA.S_mo_405292.main := by
  intro p _
  have hinj : Function.Injective (fun n : ℕ =>
      AlgEquiv.ofAlgHom (OMA.sig405292 (ZMod p) 1 n) (OMA.sig405292 (ZMod p) (-1) n)
        (OMA.comp405292 (ZMod p) 1 (-1) (by ring) n)
        (OMA.comp405292 (ZMod p) (-1) 1 (by ring) n)) := by
    intro n m h
    have h1 := congrArg (fun e : MvPolynomial (Fin 2) (ZMod p) ≃ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p)
      => e (MvPolynomial.X 0)) h
    simp only [AlgEquiv.ofAlgHom_apply, OMA.sig405292, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      map_one, one_mul] at h1
    have h2 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ n = MvPolynomial.X 1 ^ m :=
      add_left_cancel h1
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial] at h2
    exact Finsupp.single_injective 1 (MvPolynomial.monomial_left_injective one_ne_zero h2)
  exact Infinite.of_injective _ hinj
