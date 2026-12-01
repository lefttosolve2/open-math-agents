import OMAStatements.S_mo_380669

/-!
Both maps are surjections `A → S` onto a polynomial ring `S` over `k`, which is formally smooth.

For any surjection `P → S` of `R`-algebras with kernel `I` and `S` formally smooth over `R`, the
square-zero thickening `P / I² → S` has an algebra section (lifting property), and by
`retractionKerCotangentToTensorEquivSection` a section is the same as a retraction of
`I / I² → S ⊗[P] Ω[P⁄R]`.  A map with a retraction is injective.
-/

open OMA.S_mo_380669

namespace MO380669

theorem injective_of_formallySmooth {R P S : Type*} [CommRing R] [CommRing P] [CommRing S]
    [Algebra R P] [Algebra P S] [Algebra R S] [IsScalarTower R P S] [Algebra.FormallySmooth R S]
    (hf : Function.Surjective (algebraMap P S)) :
    Function.Injective (KaehlerDifferential.kerCotangentToTensor R P S) := by
  have hfs : Function.Surjective (IsScalarTower.toAlgHom R P S).kerSquareLift := fun s => by
    obtain ⟨p, rfl⟩ := hf s
    exact ⟨Ideal.Quotient.mk _ p, AlgHom.kerSquareLift_mk _ p⟩
  have hnil : IsNilpotent
      (RingHom.ker (IsScalarTower.toAlgHom R P S).kerSquareLift.toRingHom) :=
    ⟨2, by rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square, Ideal.zero_eq_bot]⟩
  obtain ⟨l, hl⟩ := (retractionKerCotangentToTensorEquivSection (R := R) hf).symm
    ⟨Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R S) _ hfs hnil,
      Algebra.FormallySmooth.comp_liftOfSurjective _ _ hfs hnil⟩
  exact Function.LeftInverse.injective (g := l) fun x => congr($hl x)

theorem conormal_of_surjective {k : Type*} [Field k] {A S : Type*} [CommRing A] [CommRing S]
    [Algebra k A] [Algebra k S] [Algebra.FormallySmooth k S] (p : A →ₐ[k] S)
    (hp : Function.Surjective p) : conormalInjective k p := by
  unfold conormalInjective
  exact @injective_of_formallySmooth k A S _ _ _ _ p.toRingHom.toAlgebra _
    (IsScalarTower.of_algHom p) _ hp

theorem surjective_hypersurfaceMap (k : Type*) [Field k] {n : ℕ} (r : Coordinates k n)
    (hr : project k n r = 0) : Function.Surjective (hypersurfaceMap k r hr) := fun s =>
  ⟨Ideal.Quotient.mk _ (MvPolynomial.rename Sum.inl s), by
    change project k n (MvPolynomial.rename Sum.inl s) = s
    rw [project, MvPolynomial.aeval_rename, Sum.elim_comp_inl, MvPolynomial.aeval_X_left,
      AlgHom.id_apply]⟩

end MO380669

theorem OMA.solution : type_of% @OMA.S_mo_380669.main := fun k _ =>
  ⟨MO380669.conormal_of_surjective _ (MO380669.surjective_hypersurfaceMap k _ _),
    MO380669.conormal_of_surjective _ (MO380669.surjective_hypersurfaceMap k _ _)⟩
