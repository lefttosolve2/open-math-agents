import Mathlib

namespace OMA.S_mo_468328

/-- Ordered product of creation operators `(A i).adjoint` over a finset `S : Finset (Fin N)`
in ascending order of indices. -/
noncomputable def creationProd {N : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (A : Fin N → (V →L[ℂ] V)) (S : Finset (Fin N)) : V →L[ℂ] V :=
  ((S.sort (· ≤ ·)).map fun i => (A i).adjoint).prod

/-- MathOverflow 468328 (CAR Fock-space decomposition):
Given `N` operators on a finite-dimensional complex inner product space `V` satisfying the
canonical anti-commutation relations, the dimension of `V` equals `2 ^ N` times the dimension
of the joint vacuum subspace `⨅ i, ker (A i)`, and applying the ordered creation-operator
products `creationProd A S` to any orthonormal basis of the joint vacuum subspace produces an
orthonormal family spanning `V`. -/
theorem main :
    ∀ (N : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (A : Fin N → (V →L[ℂ] V)),
      (∀ i j, A i * A j + A j * A i = 0) →
      (∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0) →
      (∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0) →
      Module.finrank ℂ V =
        2 ^ N * Module.finrank ℂ (⨅ i : Fin N, LinearMap.ker (A i).toLinearMap : Submodule ℂ V) ∧
      ∀ (m : ℕ)
        (b : OrthonormalBasis (Fin m) ℂ
          (⨅ i : Fin N, LinearMap.ker (A i).toLinearMap : Submodule ℂ V)),
        Orthonormal ℂ (fun p : Finset (Fin N) × Fin m => creationProd A p.1 (b p.2 : V)) ∧
        Submodule.span ℂ
          (Set.range (fun p : Finset (Fin N) × Fin m => creationProd A p.1 (b p.2 : V))) = ⊤ := by
  sorry

end OMA.S_mo_468328
