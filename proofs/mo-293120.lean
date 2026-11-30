import OMAStatements.S_mo_293120

open TensorProduct Polynomial
open scoped Polynomial

private theorem embed_residue {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (p : PrimeSpectrum A) (q : PrimeSpectrum B)
    (h : p = PrimeSpectrum.comap (algebraMap A B) q) :
    ∃ f : B →+* AlgebraicClosure p.asIdeal.ResidueField,
      RingHom.ker f = q.asIdeal ∧
      f.comp (algebraMap A B) =
        (algebraMap p.asIdeal.ResidueField (AlgebraicClosure p.asIdeal.ResidueField)).comp
          (algebraMap A p.asIdeal.ResidueField) := by
  let P := p.asIdeal
  let Q := q.asIdeal
  have hPQ : P = Q.comap (algebraMap A B) := congrArg PrimeSpectrum.asIdeal h
  have hl : Q.LiesOver P := ⟨hPQ⟩
  let j := Ideal.ResidueField.map P Q (algebraMap A B) hPQ
  let : Algebra P.ResidueField Q.ResidueField := j.toAlgebra
  have hj (x : A) : algebraMap A Q.ResidueField x =
      algebraMap P.ResidueField Q.ResidueField (algebraMap A P.ResidueField x) := by
    change algebraMap A Q.ResidueField x = j (algebraMap A P.ResidueField x)
    rw [Ideal.ResidueField.map_algebraMap]
    exact IsScalarTower.algebraMap_apply A B Q.ResidueField x
  let : Algebra (A ⧸ P) Q.ResidueField :=
    ((algebraMap (B ⧸ Q) Q.ResidueField).comp (algebraMap (A ⧸ P) (B ⧸ Q))).toAlgebra
  have : IsScalarTower (A ⧸ P) (B ⧸ Q) Q.ResidueField :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (A ⧸ P) P.ResidueField Q.ResidueField := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change algebraMap (B ⧸ Q) Q.ResidueField (Ideal.Quotient.mk Q (algebraMap A B x)) =
      algebraMap P.ResidueField Q.ResidueField (algebraMap A P.ResidueField x)
    rw [Ideal.algebraMap_quotient_residueField_mk, ← IsScalarTower.algebraMap_apply A B Q.ResidueField]
    exact hj x
  have : Algebra.IsAlgebraic P.ResidueField Q.ResidueField :=
    isAlgebraic_of_isFractionRing (A ⧸ P) (B ⧸ Q) P.ResidueField Q.ResidueField
  obtain ⟨i : Q.ResidueField →ₐ[P.ResidueField] AlgebraicClosure P.ResidueField⟩ :=
    IntermediateField.nonempty_algHom_of_adjoin_splits (K := AlgebraicClosure P.ResidueField)
      (fun x _ => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩)
      (IntermediateField.adjoin_univ P.ResidueField Q.ResidueField)
  refine ⟨i.toRingHom.comp (algebraMap B Q.ResidueField), ?_, ?_⟩
  · rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot _).mp i.injective,
      ← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]
  · ext x
    change i (algebraMap B Q.ResidueField (algebraMap A B x)) =
      algebraMap P.ResidueField (AlgebraicClosure P.ResidueField) (algebraMap A P.ResidueField x)
    rw [← IsScalarTower.algebraMap_apply A B Q.ResidueField, hj, AlgHom.commutes]

private theorem normal_fiber {k K A : Type*} [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] [Normal k K] (p q : PrimeSpectrum (A ⊗[k] K))
    (h : PrimeSpectrum.comap (algebraMap A (A ⊗[k] K)) p =
      PrimeSpectrum.comap (algebraMap A (A ⊗[k] K)) q) :
    ∃ e : K ≃ₐ[k] K, PrimeSpectrum.comap
      (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) e).toRingHom p = q := by
  let B := A ⊗[k] K
  let P := PrimeSpectrum.comap (algebraMap A B) p
  let F := AlgebraicClosure P.asIdeal.ResidueField
  obtain ⟨f, hf, hfA⟩ := embed_residue P p rfl
  obtain ⟨g, hg, hgA⟩ := embed_residue P q h
  have hx : f.comp (algebraMap A B) = g.comp (algebraMap A B) := hfA.trans hgA.symm
  let φ : A →+* F := f.comp (algebraMap A B)
  let : Algebra k F := (φ.comp (algebraMap k A)).toAlgebra
  have asAlg (r : B →+* F) (hr : r.comp (algebraMap A B) = φ) :
      ∃ r' : B →ₐ[k] F, r'.toRingHom = r := by
    refine ⟨{ toRingHom := r, commutes' := fun x => ?_ }, rfl⟩
    change r (algebraMap k B x) = φ (algebraMap k A x)
    rw [IsScalarTower.algebraMap_apply k A B]
    exact DFunLike.congr_fun hr _
  obtain ⟨f', hf'⟩ := asAlg f rfl
  obtain ⟨g', hg'⟩ := asAlg g hx.symm
  let i : K →ₐ[k] F := f'.comp Algebra.TensorProduct.includeRight
  let j : K →ₐ[k] F := g'.comp Algebra.TensorProduct.includeRight
  let i' : K ≃ₐ[k] i.fieldRange := AlgEquiv.ofInjectiveField i
  let j' : K ≃ₐ[k] j.fieldRange := AlgEquiv.ofInjectiveField j
  have hnormal : Normal k i.fieldRange := Normal.of_algEquiv i'
  have hRange : j.fieldRange = i.fieldRange := by
    have heq : (j.comp i'.symm.toAlgHom).fieldRange = j.fieldRange := by
      ext z
      simp only [AlgHom.mem_fieldRange, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨i'.symm x, hx⟩
      · rintro ⟨x, hx⟩
        exact ⟨i' x, by simpa using hx⟩
    exact heq.symm.trans (j.comp i'.symm.toAlgHom).fieldRange_of_normal
  let e := (j'.trans (IntermediateField.equivOfEq hRange)).trans i'.symm
  have hE (b : K) : i (e b) = j b := by
    change (i' (e b) : F) = (j' b : F)
    simp [e]
  refine ⟨e, ?_⟩
  have hComp : f'.comp (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) e).toAlgHom = g' := by
    apply Algebra.TensorProduct.ext'
    intro a b
    have ha : f' (algebraMap A B a) = g' (algebraMap A B a) := by
      change f'.toRingHom _ = g'.toRingHom _
      exact hf' ▸ hg' ▸ DFunLike.congr_fun hx a
    change f' (a ⊗ₜ[k] e b) = g' (a ⊗ₜ[k] b)
    have ht (a : A) (b : K) :
        a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : K)) * ((1 : A) ⊗ₜ[k] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [ht a (e b), ht a b, map_mul, map_mul]
    exact congrArg₂ (· * ·) ha (hE b)
  apply PrimeSpectrum.ext
  change Ideal.comap _ p.asIdeal = q.asIdeal
  rw [← hf, ← hg, RingHom.comap_ker, ← hf', ← hg']
  congr 1
  exact congrArg AlgHom.toRingHom hComp

theorem OMA.solution : type_of% @OMA.S_mo_293120.main := by
  constructor
  · intro k K A _ _ _ _ _
    exact (PrimeSpectrum.isOpenMap_comap_algebraMap_tensorProduct_of_field
      (K := k) (A := A) (B := K)).isQuotientMap
      (PrimeSpectrum.continuous_comap _) PrimeSpectrum.comap_surjective_of_faithfullyFlat
  · refine ⟨normal_fiber, ?_⟩
    let K := RatFunc ℚ
    let f : ℚ[X] →+* K[X] := Polynomial.mapRingHom (algebraMap ℚ K)
    let ev : K[X] →+* K := evalRingHom RatFunc.X
    let p : PrimeSpectrum K[X] := ⟨⊥, inferInstance⟩
    let q : PrimeSpectrum K[X] := ⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩
    have hq : q.asIdeal ≠ ⊥ := by
      let g : K[X] := X - C RatFunc.X
      have hg : g ∈ q.asIdeal := by
        change g ∈ RingHom.ker ev
        simp [g, ev]
      intro h
      rw [h, Submodule.mem_bot] at hg
      have hg1 := congrArg (fun a : K[X] => a.coeff 1) hg
      simp [g] at hg1
    refine ⟨p, q, rfl, hq, ?_, ?_⟩
    · apply PrimeSpectrum.ext
      change Ideal.comap f ⊥ = Ideal.comap f (RingHom.ker ev)
      have hf : Function.Injective f := Polynomial.map_injective _ (algebraMap ℚ K).injective
      rw [Ideal.comap_bot_of_injective (f := f) hf,
        RingHom.comap_ker]
      symm
      apply (RingHom.injective_iff_ker_eq_bot _).mp
      have he : ev.comp f = algebraMap ℚ[X] K := by
        ext a
        · simp [f, ev]
        · change eval RatFunc.X (X.map (algebraMap ℚ K)) = algebraMap ℚ[X] K X
          rw [map_X, eval_X, RatFunc.algebraMap_X]
      rw [he]
      exact IsFractionRing.injective ℚ[X] K
    · intro e h
      have he := congrArg PrimeSpectrum.asIdeal h
      change Ideal.comap e.toRingHom ⊥ = q.asIdeal at he
      exact hq (he.symm.trans (Ideal.comap_bot_of_injective (f := e.toRingHom) e.injective))
