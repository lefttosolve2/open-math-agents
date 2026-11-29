import OMAStatements.S_mo_380669

open OMA.S_mo_380669 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_380669.main := by
  intro k _
  have split {n : ℕ} (r : Coordinates k n) (hr : project k n r = 0) :
      conormalInjective k (hypersurfaceMap k r hr) := by
    let A := Coordinates k n ⧸ Ideal.span {r}
    let S := Base k n
    let p : A →ₐ[k] S := hypersurfaceMap k r hr
    let s : S →ₐ[k] A := (Ideal.Quotient.mkₐ k _).comp (rename Sum.inl)
    have hs : p.comp s = AlgHom.id k S := by
      apply MvPolynomial.algHom_ext
      intro i
      change project k n (rename Sum.inl (X i)) = X i
      simp [project]
    letI := p.toRingHom.toAlgebra
    letI : IsScalarTower k A S := IsScalarTower.of_algHom p
    have hp : Function.Surjective (algebraMap A S) :=
      fun y => ⟨s y, AlgHom.congr_fun hs y⟩
    let I := RingHom.ker (algebraMap A S)
    let t := (Ideal.Quotient.mkₐ k (I ^ 2)).comp s
    have ht : (IsScalarTower.toAlgHom k A S).kerSquareLift.comp t = AlgHom.id k S := by
      apply AlgHom.ext
      intro y
      exact AlgHom.congr_fun hs y
    obtain ⟨l, hl⟩ := (retractionKerCotangentToTensorEquivSection (R := k) hp).symm ⟨t, ht⟩
    exact Function.LeftInverse.injective (f := KaehlerDifferential.kerCotangentToTensor k A S)
      (g := l) (fun x => LinearMap.congr_fun hl x)
  exact ⟨split _ _, split _ _⟩
