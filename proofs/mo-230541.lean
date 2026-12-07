import OMAStatements.S_mo_230541

open Polynomial OMA.S_mo_230541

namespace OMA.MO230541

lemma no_rational_root (r : ℚ) : (quadratic ℚ).eval r ≠ 0 := by
  simp only [quadratic, eval_add, eval_pow, eval_X, eval_one]
  nlinarith [sq_nonneg r]

noncomputable def toRat : Base →+* ℚ :=
  IsLocalization.lift (M := primeOverFive.primeCompl) (g := Int.castRingHom ℚ) (by
    intro x
    apply isUnit_iff_ne_zero.mpr
    change ((x : ℤ) : ℚ) ≠ 0
    exact_mod_cast (show (x : ℤ) ≠ 0 from fun hx => x.property (hx ▸ primeOverFive.zero_mem)))

lemma degree_quadratic (R : Type*) [CommRing R] [Nontrivial R] :
    (quadratic R).natDegree = 2 := by
  unfold quadratic
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simp

lemma monic_quadratic (R : Type*) [CommRing R] :
    (quadratic R).Monic := by
  simpa [quadratic, sub_neg_eq_add] using (monic_X_pow_sub_C (R := R) (-1) (by decide : 2 ≠ 0))

lemma base_irreducible : Irreducible (quadratic Base) := by
  rw [(monic_quadratic Base).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [degree_quadratic]) (by rw [degree_quadratic]; decide)]
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro r hr
  have hroot := (mem_roots (monic_quadratic Base).ne_zero).mp hr
  have hq := congrArg toRat hroot
  apply no_rational_root (toRat r)
  simpa [IsRoot, quadratic] using hq

lemma split_mod_five :
    quadratic (ZMod 5) = (X - C 2) * (X - C 3) := by
  have h : (2 : ZMod 5) + 3 = 0 := by decide
  have h' : (2 : ZMod 5) * 3 = 1 := by decide
  calc
    quadratic (ZMod 5) = X^2 - C ((2 : ZMod 5) + 3) * X + C ((2 : ZMod 5) * 3) := by
      simp [h, h', quadratic]
    _ = _ := by simp only [map_add, map_mul]; ring

lemma two_isUnit : IsUnit (2 : Base) := by
  suffices h : IsUnit (algebraMap ℤ Base 2) by simpa using h
  apply IsLocalization.map_units Base (⟨2, ?_⟩ : primeOverFive.primeCompl)
  change (2 : ℤ) ∉ primeOverFive
  norm_num [primeOverFive, Ideal.mem_span_singleton]

noncomputable def presentation : StandardEtalePair Base where
  f := quadratic Base
  monic_f := monic_quadratic Base
  g := 1
  cond := by
    obtain ⟨u, hu⟩ := two_isUnit
    have he : (2 : Base) * (↑u⁻¹ : Base) = 1 := by simp [← hu]
    refine ⟨-C (↑u⁻¹ : Base) * X, 1, 0, ?_⟩
    have hc : (2 : Base[X]) * C (↑u⁻¹ : Base) = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using congrArg C he
    simp [quadratic]
    calc
      _ = 1 + X ^ 2 - X ^ 2 * (2 * C (↑u⁻¹ : Base)) := by ring
      _ = 1 := by rw [hc]; ring

lemma cover_etale : Algebra.Etale Base Cover := by
  let P := presentation
  have e := P.equivAwayAdjoinRoot
  exact Algebra.Etale.of_equiv
    (e.trans ((IsLocalization.atUnit (AdjoinRoot P.f)
      (Localization.Away (AdjoinRoot.mk P.f P.g)) (AdjoinRoot.mk P.f P.g)
      (by change IsUnit (AdjoinRoot.mk (quadratic Base) 1); simp)).symm.restrictScalars Base))

lemma cover_finite : Module.Finite Base Cover := (monic_quadratic Base).finite_adjoinRoot

lemma cover_integral : IsDomain Cover :=
  AdjoinRoot.isDomain_of_prime base_irreducible.prime

noncomputable def splitAdjoinRoot :
    AdjoinRoot (quadratic (ZMod 5)) ≃+* ZMod 5 × ZMod 5 := by
  let a : (ZMod 5)[X] := X - C 2
  let b : (ZMod 5)[X] := X - C 3
  let I : Ideal (ZMod 5)[X] := Ideal.span {a}
  let J : Ideal (ZMod 5)[X] := Ideal.span {b}
  have hab : a - b = 1 := by
    dsimp [a, b]
    have h : (3 : ZMod 5) - 2 = 1 := by decide
    calc
      (X - C (2 : ZMod 5)) - (X - C 3) = C 3 - C 2 := by ring
      _ = 1 := by rw [← map_sub, h, map_one]
  have hIJ : IsCoprime I J := by
    rw [Ideal.isCoprime_iff_sup_eq]
    apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
    exact Submodule.mem_sup.mpr ⟨a, Ideal.subset_span (by simp), -b,
      J.neg_mem (Ideal.subset_span (by simp)), by simpa [sub_eq_add_neg] using hab⟩
  have hspan : Ideal.span {quadratic (ZMod 5)} = I ⊓ J := by
    rw [split_mod_five, ← Ideal.mul_eq_inf_of_isCoprime hIJ]
    exact (Ideal.span_singleton_mul_span_singleton a b).symm
  exact (Ideal.quotEquivOfEq hspan).trans <|
    (Ideal.quotientInfEquivQuotientProd I J hIJ).trans <|
      (quotientSpanXSubCAlgEquiv (2 : ZMod 5)).toRingEquiv.prodCongr
        (quotientSpanXSubCAlgEquiv (3 : ZMod 5)).toRingEquiv

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance : primeOverFive.IsMaximal := Int.ideal_span_isMaximal_of_prime 5

noncomputable def residueEquiv : IsLocalRing.ResidueField Base ≃+* ZMod 5 :=
  (RingEquiv.ofBijective _ primeOverFive.bijective_algebraMap_quotient_residueField).symm.trans
    (Int.quotientSpanNatEquivZMod 5)

private noncomputable def quotientAdjoinRoot {R : Type*} [CommRing R]
    (f : R[X]) (m : Ideal R) :
    (AdjoinRoot f ⧸ m.map (algebraMap R (AdjoinRoot f))) ≃+*
      AdjoinRoot (f.map (Ideal.Quotient.mk m)) :=
  (AdjoinRoot.quotEquivQuotMap f m).toRingEquiv

noncomputable def closedFiberSplit :
    (Cover ⧸ (IsLocalRing.maximalIdeal Base).map (algebraMap Base Cover)) ≃+*
      ZMod 5 × ZMod 5 := by
  let m := IsLocalRing.maximalIdeal Base
  let eR : (Base ⧸ m) ≃+* ZMod 5 := residueEquiv
  let p : (Base ⧸ m)[X] := (quadratic Base).map (Ideal.Quotient.mk m)
  let e₁ : (Cover ⧸ m.map (algebraMap Base Cover)) ≃+* AdjoinRoot p :=
    quotientAdjoinRoot (quadratic Base) m
  let e₂ : AdjoinRoot p ≃+* AdjoinRoot (quadratic (ZMod 5)) := by
    apply AdjoinRoot.mapRingEquiv eR
    rw [show p.map eR = quadratic (ZMod 5) by simp [p, quadratic]]
  exact e₁.trans (e₂.trans splitAdjoinRoot)

lemma cover_not_surjective : ¬ Function.Surjective (algebraMap Base Cover) := by
  intro h
  obtain ⟨x, hx⟩ := h (AdjoinRoot.root (quadratic Base))
  have hroot := AdjoinRoot.eval₂_root (quadratic Base)
  rw [← hx] at hroot
  have hh : AdjoinRoot.of (quadratic Base) (x ^ 2 + 1) = 0 := by
    change (X ^ 2 + 1 : Base[X]).eval₂ (AdjoinRoot.of (quadratic Base))
      (AdjoinRoot.of (quadratic Base) x) = 0 at hroot
    rw [eval₂_add, eval₂_X_pow, eval₂_one] at hroot
    simpa only [map_add, map_pow, map_one] using hroot
  have hinj := AdjoinRoot.of.injective_of_degree_ne_zero (f := quadratic Base) (by
    rw [degree_eq_natDegree (monic_quadratic Base).ne_zero, degree_quadratic]
    decide)
  have hx0 : x ^ 2 + 1 = 0 := hinj (hh.trans (map_zero _).symm)
  exact no_rational_root (toRat x) (by simpa [quadratic] using congrArg toRat hx0)

lemma base_dvr : IsDiscreteValuationRing Base := by
  apply IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (A := ℤ) (P := primeOverFive)
  intro h
  have hm : (5 : ℤ) ∈ primeOverFive := Ideal.subset_span (by simp)
  rw [h] at hm
  simp at hm

end OMA.MO230541

open OMA.MO230541

theorem OMA.solution : type_of% @OMA.S_mo_230541.main :=
  ⟨base_dvr, cover_integral, cover_finite, cover_etale, cover_not_surjective,
    ⟨closedFiberSplit.trans (residueEquiv.symm.prodCongr residueEquiv.symm)⟩⟩

