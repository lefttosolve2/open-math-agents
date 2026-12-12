import OMAStatements.S_zariski_cancellation_affine_three_space

/-!
# Zariski cancellation via slice derivations

Transport the ordinary polynomial derivative along the cylinder isomorphism.
The transported derivation is locally nilpotent and the image of the polynomial
variable is a slice. Its kernel is exactly the image of the coefficient algebra.
The two remaining steps ask for three generators of a slice kernel and for
algebraic independence of any such generating triple.
-/

namespace OMA.R_zariski_cancellation_affine_three_space_R1

/-- A triple generating the kernel of a locally nilpotent derivation with a
slice in four variables is algebraically independent. -/
def H1 : Prop :=
  ∀ (D : Derivation ℂ (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ)),
    (∀ p : MvPolynomial (Fin 4) ℂ, ∃ n : ℕ,
      ((D : MvPolynomial (Fin 4) ℂ → MvPolynomial (Fin 4) ℂ)^[n]) p = 0) →
    (∃ s, D s = 1) → ∀ a : Fin 3 → MvPolynomial (Fin 4) ℂ,
    Set.range (MvPolynomial.aeval (R := ℂ) a) = {p | D p = 0} →
    Function.Injective (MvPolynomial.aeval (R := ℂ) a)

/-- The kernel of a locally nilpotent derivation with a slice in four variables
is generated as a complex algebra by three elements. -/
def H2 : Prop :=
  ∀ (D : Derivation ℂ (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ)),
    (∀ p : MvPolynomial (Fin 4) ℂ, ∃ n : ℕ,
      ((D : MvPolynomial (Fin 4) ℂ → MvPolynomial (Fin 4) ℂ)^[n]) p = 0) →
    (∃ s, D s = 1) → ∃ a : Fin 3 → MvPolynomial (Fin 4) ℂ,
      Set.range (MvPolynomial.aeval (R := ℂ) a) = {p | D p = 0}

theorem main : H1 → H2 → type_of% @OMA.S_zariski_cancellation_affine_three_space.main := by
  intro hinjective hgenerators A _ _ ⟨e⟩
  let f : A →ₐ[ℂ] MvPolynomial (Fin 4) ℂ := e.toAlgHom.comp Polynomial.CAlgHom
  have hf (a : A) : f a = e (Polynomial.C a) := rfl
  have hfi : Function.Injective f := e.injective.comp Polynomial.C_injective
  have : IsDomain A := hfi.isDomain f.toRingHom
  have : CharZero A := f.toRingHom.charZero
  let D : Derivation ℂ (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ) :=
    { toLinearMap := e.toLinearEquiv.toLinearMap.comp
        ((Polynomial.derivative.restrictScalars ℂ).comp e.symm.toLinearEquiv.toLinearMap)
      map_one_eq_zero' := by
        change e (Polynomial.derivative (e.symm 1)) = 0
        simp
      leibniz' := fun x y => by
        change e (Polynomial.derivative (e.symm (x * y))) =
          x * e (Polynomial.derivative (e.symm y)) + y * e (Polynomial.derivative (e.symm x))
        simp only [map_mul, Polynomial.derivative_mul, map_add, AlgEquiv.apply_symm_apply]
        ring }
  have hd (p : Polynomial A) : D (e p) = e p.derivative := by
    change e (Polynomial.derivative (e.symm (e p))) = _
    rw [e.symm_apply_apply]
  have hiter (n : ℕ) (p : Polynomial A) : (D^[n]) (e p) = e ((Polynomial.derivative^[n]) p) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hd, Function.iterate_succ_apply']
  have hnil (p : MvPolynomial (Fin 4) ℂ) : ∃ n : ℕ, (D^[n]) p = 0 := by
    obtain ⟨q, rfl⟩ := e.surjective p
    refine ⟨q.natDegree + 1, ?_⟩
    rw [hiter, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _), map_zero]
  have hslice : ∃ s, D s = 1 := ⟨e Polynomial.X, by rw [hd, Polynomial.derivative_X, map_one]⟩
  have hfr : Set.range f = {p | D p = 0} := by
    ext p
    constructor
    · rintro ⟨a, rfl⟩
      change D (f a) = 0
      rw [hf, hd, Polynomial.derivative_C, map_zero]
    · intro hp
      obtain ⟨q, rfl⟩ := e.surjective p
      change D (e q) = 0 at hp
      have hq : q.derivative = 0 := e.injective ((hd q).symm.trans (hp.trans (map_zero e).symm))
      exact ⟨q.coeff 0, (hf _).trans (congrArg e (Polynomial.eq_C_of_derivative_eq_zero hq).symm)⟩
  obtain ⟨a, ha⟩ := hgenerators D hnil hslice
  let g : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ := MvPolynomial.aeval a
  have hg : Function.Injective g := hinjective D hnil hslice a ha
  have hrange : f.range = g.range := by
    ext p
    change p ∈ Set.range f ↔ p ∈ Set.range g
    rw [hfr, ha]
  exact ⟨(AlgEquiv.ofInjective f hfi).trans
    ((Subalgebra.equivOfEq _ _ hrange).trans (AlgEquiv.ofInjective g hg).symm)⟩

end OMA.R_zariski_cancellation_affine_three_space_R1
