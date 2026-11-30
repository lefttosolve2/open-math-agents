import OMAStatements.S_mo_475892

open Matrix Polynomial Module OMA.S_mo_475892

private theorem map_matrix_aeval {ι R S : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix ι ι R) :
    f.mapMatrix (aeval A A.charpoly) = aeval (f.mapMatrix A) (f.mapMatrix A).charpoly := by
  rw [show (f.mapMatrix A).charpoly = A.charpoly.map f from charpoly_map A f]
  refine map_aeval_eq_aeval_map ?_ A.charpoly A
  ext x i j
  by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]

theorem OMA.solution : type_of% @OMA.S_mo_475892.main := by
  classical
  intro n
  let R := Entries n
  let K := GenericField n
  let B := mvPolynomialX (Fin n) (Fin n) ℤ
  let D : Matrix (Fin n) (Fin n) ℚ := diagonal fun i => (i.val : ℚ)
  let f : R →+* ℚ := MvPolynomial.eval₂Hom (Int.castRingHom ℚ) fun ij => D ij.1 ij.2
  let g : R →+* K := algebraMap R K
  have hD : B.map f = D := mvPolynomialX_map_eval₂ (Int.castRingHom ℚ) D
  have hB : B.map g = generic n := rfl
  have hdsep : D.charpoly.Separable := by
    rw [show D = diagonal (fun i : Fin n => (i.val : ℚ)) from rfl, charpoly_diagonal,
      separable_prod_X_sub_C_iff]
    exact fun i j h => Fin.ext (Nat.cast_injective h)
  let poly := B.charpoly
  let res := resultant poly poly.derivative n (n - 1)
  have hres (F : Type) [Field F] [CharZero F] (φ : R →+* F) :
      φ res = resultant (B.map φ).charpoly (B.map φ).charpoly.derivative := by
    have he : (B.map φ).charpoly = poly.map φ := charpoly_map B φ
    have hdeg : (B.map φ).charpoly.natDegree = n := by simp
    have hder : (B.map φ).charpoly.derivative.natDegree = n - 1 := by simp [hdeg]
    unfold res
    rw [← resultant_map_map, ← derivative_map, ← he, hdeg, hder]
  have hr : res ≠ 0 := by
    intro hzero
    have hz := hres ℚ f
    rw [hzero, map_zero, hD] at hz
    exact (resultant_ne_zero _ _ hdsep) hz.symm
  have hg : Function.Injective g := by
    exact (algebraMap (FractionRing R) K).injective.comp (IsFractionRing.injective R (FractionRing R))
  have hgen : (generic n).charpoly.Separable := by
    by_contra hn
    have hz : resultant (generic n).charpoly (generic n).charpoly.derivative = 0 :=
      resultant_eq_zero_iff.mpr ⟨Or.inl (charpoly_monic _).ne_zero, hn⟩
    have he := hres K g
    rw [hB, hz, ← map_zero g] at he
    exact hr (hg he)
  let T : Module.End K (Fin n → K) := (generic n).toLin'
  have hT : T.charpoly = (generic n).charpoly := charpoly_toLin' _
  let I := T.charpoly.rootSet K
  have hcard : Fintype.card I = n := by
    have hsep : T.charpoly.Separable := hT ▸ hgen
    have hs : (T.charpoly.map (algebraMap K K)).Splits := IsAlgClosed.splits _
    rw [show Fintype.card I = Fintype.card (T.charpoly.rootSet K) from rfl,
      card_rootSet_eq_natDegree hsep hs, hT]
    simp
  have hroot (i : I) : T.charpoly.IsRoot i.val :=
    (mem_rootSet_of_ne (LinearMap.charpoly_monic T).ne_zero).mp i.property
  have hev (i : I) : ∃ v, T.HasEigenvector i.val v := by
    have he := (T.hasEigenvalue_iff_isRoot_charpoly i.val).mpr (hroot i)
    exact (Submodule.ne_bot_iff _).mp he
  choose v hv using hev
  have hind : LinearIndependent K v :=
    T.eigenvectors_linearIndependent' Subtype.val Subtype.val_injective v hv
  let basis := basisOfLinearIndependentOfCardEqFinrank' v hind
    (show Fintype.card I = Module.finrank K (Fin n → K) by simpa using hcard)
  have hb (i : I) : basis i = v i := by simp [basis]
  let e : Fin n ≃ I := Fintype.equivOfCardEq (by simpa using hcard.symm)
  refine ⟨hgen, ⟨basis.reindex e.symm, fun i => (e i).val,
    Subtype.val_injective.comp e.injective, ?_⟩, ?_⟩
  · intro i
    simp only [Module.Basis.reindex_apply, Equiv.symm_symm]
    change T (basis (e i)) = (e i).val • basis (e i)
    rw [hb]
    exact Module.End.mem_eigenspace_iff.mp (hv (e i)).1
  have hCH : aeval T T.charpoly = 0 := by
    apply basis.ext
    intro i
    rw [hb, Module.End.aeval_apply_of_hasEigenvector (hv i)]
    simp [IsRoot.def.mp (hroot i)]
  have hM : aeval (generic n) (generic n).charpoly = 0 := by
    apply (Matrix.toLinAlgEquiv' (n := Fin n) (R := K)).injective
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    exact hT ▸ hCH
  have hU : aeval B B.charpoly = 0 := by
    have hm := map_matrix_aeval g B
    change g.mapMatrix (aeval B B.charpoly) = aeval (generic n) (generic n).charpoly at hm
    rw [hM, ← map_zero (g.mapMatrix)] at hm
    apply Matrix.ext
    intro i j
    apply hg
    exact congrFun (congrFun hm i) j
  intro S _ A
  let eval : R →+* S := MvPolynomial.eval₂Hom (Int.castRingHom S) fun ij => A ij.1 ij.2
  have hm := map_matrix_aeval eval B
  have he : eval.mapMatrix B = A := mvPolynomialX_map_eval₂ (Int.castRingHom S) A
  rw [hU, map_zero, he] at hm
  exact hm.symm
