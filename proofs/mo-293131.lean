import OMAStatements.S_mo_293131

-- Crux: for every type R with a commutative ring structure, every polynomial
-- p over R, and all integers a, e, t with t = 1 or t = -1, the coefficient
-- at e of T a * aeval (T t) p is p.coeff (t * (e - a)).toNat when
-- 0 ≤ t * (e - a), and is zero otherwise.

open scoped DirectSum
open OMA.S_mo_293131 LaurentPolynomial

private theorem shiftedChartCoeff (R : Type) [CommRing R] (p : Polynomial R)
    (a e t : ℤ) (ht : t = 1 ∨ t = -1) :
    (T a * Polynomial.aeval (T t) p).coeff e =
      if 0 ≤ t * (e - a) then p.coeff (t * (e - a)).toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
        Polynomial.coeff_add]
      split <;> simp_all
  | monomial n r =>
      rw [Polynomial.aeval_monomial]
      change (T a * (C r * T t ^ n)).coeff e = _
      rw [T_pow, ← single_eq_C_mul_T]
      change (AddMonoidAlgebra.single a (1 : R) * AddMonoidAlgebra.single _ r).coeff e = _
      rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, Polynomial.coeff_monomial]
      rcases ht with rfl | rfl <;> simp only [one_mul, neg_one_mul] <;>
        split_ifs <;> first | rfl | omega

private noncomputable def sectionMonomial (atlas : LineBundleAtlas) (k : ℤ) :
    GlobalSection atlas k →+ RegularFunctionOnZ atlas where
  toFun s := ⟨fun i => AddMonoidAlgebra.single (-k) (s.1 i), by
    intro i j d
    change _ * atlas.resL i j ((AddMonoidAlgebra.single (-k) (s.1 i)).coeff d) =
      atlas.resR i j ((AddMonoidAlgebra.single (-k) (s.1 j)).coeff d)
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split
    · rename_i h
      subst d
      rw [s.property i j, ← mul_assoc, ← Units.val_mul, ← zpow_add]
      simp
    · simp⟩
  map_zero' := by
    apply Subtype.ext
    funext i
    exact (AddMonoidAlgebra.singleAddHom (-k)).map_zero
  map_add' s t := by
    apply Subtype.ext
    funext i
    exact (AddMonoidAlgebra.singleAddHom (-k)).map_add (s.1 i) (t.1 i)

private noncomputable def assemble (atlas : LineBundleAtlas) :
    SectionRing atlas →+* RegularFunctionOnZ atlas :=
  DirectSum.toSemiring (sectionMonomial atlas) (by
    apply Subtype.ext
    funext i
    change AddMonoidAlgebra.single (-0 : ℤ) (1 : atlas.A i) = 1
    rw [neg_zero, AddMonoidAlgebra.one_def]) (by
    intro k l s t
    apply Subtype.ext
    funext i
    change AddMonoidAlgebra.single (-(k + l)) (s.1 i * t.1 i) =
      AddMonoidAlgebra.single (-k) (s.1 i) * AddMonoidAlgebra.single (-l) (t.1 i)
    rw [AddMonoidAlgebra.single_mul_single, neg_add])

private theorem assembleCoeff (atlas : LineBundleAtlas) (x : SectionRing atlas)
    (k : ℤ) (i : atlas.ι) : ((assemble atlas x).1 i).coeff (-k) = (x k).1 i := by
  induction x using DirectSum.induction_on with
  | zero =>
      rw [map_zero]
      change (0 : LaurentPolynomial (atlas.A i)).coeff (-k) = 0
      simp
  | of j s =>
      rw [assemble, DirectSum.toSemiring_of]
      change (AddMonoidAlgebra.single (-j) (s.1 i)).coeff (-k) =
        ((DirectSum.of (fun l => GlobalSection atlas l) j s) k).1 i
      by_cases h : k = j
      · subst j
        simp only [DirectSum.of_eq_same, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          if_true]
      · rw [DirectSum.of_eq_of_ne _ _ _ h]
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (by omega : -j ≠ -k)]
        rfl
  | add x y hx hy =>
      rw [map_add]
      change (((assemble atlas x).1 i) + ((assemble atlas y).1 i)).coeff (-k) =
        (x k).1 i + (y k).1 i
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]

private def extractSection (atlas : LineBundleAtlas) (f : RegularFunctionOnZ atlas)
    (k : ℤ) : GlobalSection atlas k :=
  ⟨fun i => (f.1 i).coeff (-k), fun i j => by
    have h := f.property i j (-k)
    change _ * atlas.resL i j ((f.1 i).coeff (-k)) =
      atlas.resR i j ((f.1 j).coeff (-k)) at h
    change atlas.resL i j ((f.1 i).coeff (-k)) =
      _ * atlas.resR i j ((f.1 j).coeff (-k))
    rw [← h, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    simp⟩

private theorem assembleBijective (atlas : LineBundleAtlas) :
    Function.Bijective (assemble atlas) := by
  constructor
  · intro x y h
    apply DFinsupp.ext
    intro k
    apply Subtype.ext
    funext i
    rw [← assembleCoeff atlas x, ← assembleCoeff atlas y, h]
  · classical
    intro f
    let S : Finset ℤ := Finset.univ.biUnion fun i : atlas.ι =>
      ((f.1 i).coeff.support).image (fun d => -d)
    refine ⟨DFinsupp.mk S (fun k => extractSection atlas f k.1), ?_⟩
    apply Subtype.ext
    funext i
    apply AddMonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro d
    have h := assembleCoeff atlas (DFinsupp.mk S (fun k => extractSection atlas f k.1)) (-d) i
    rw [neg_neg, DFinsupp.mk_apply] at h
    rw [h]
    split
    · simp [extractSection]
    · rename_i hn
      change 0 = (f.1 i).coeff d
      apply Eq.symm
      apply Finsupp.notMem_support_iff.mp
      intro hd
      exact hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩)

private noncomputable def atlasEquiv (atlas : LineBundleAtlas) :
    RegularFunctionOnZ atlas ≃+* SectionRing atlas :=
  (RingEquiv.ofBijective (assemble atlas) (assembleBijective atlas)).symm

private theorem atlasEquivCoeff (atlas : LineBundleAtlas) (f : RegularFunctionOnZ atlas)
    (d : ℤ) (i : atlas.ι) : ((atlasEquiv atlas f) (-d)).1 i = (f.1 i).coeff d := by
  rw [← assembleCoeff, neg_neg]
  have h : assemble atlas (atlasEquiv atlas f) = f :=
    (RingEquiv.ofBijective (assemble atlas) (assembleBijective atlas)).apply_symm_apply f
  rw [h]

private theorem atlasEquivHomogeneous (atlas : LineBundleAtlas) (d : ℤ)
    (f : RegularFunctionOnZ atlas) : IsHomogeneousOnZ atlas d f ↔
      ∃ s : GlobalSection atlas (-d), atlasEquiv atlas f =
        DirectSum.of (fun k : ℤ => GlobalSection atlas k) (-d) s := by
  constructor
  · intro h
    refine ⟨atlasEquiv atlas f (-d), ?_⟩
    apply DFinsupp.ext
    intro k
    by_cases hk : k = -d
    · subst k
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hk]
      apply Subtype.ext
      funext i
      have he := atlasEquivCoeff atlas f (-k) i
      rw [neg_neg] at he
      rw [he]
      exact h i (-k) (by omega)
  · rintro ⟨s, hs⟩ i m hm
    rw [← atlasEquivCoeff, hs, DirectSum.of_eq_of_ne _ _ _ (by omega : -m ≠ -d)]
    rfl

private noncomputable def chartUnits (R : Type) [CommRing R] :
    Multiplicative ℤ →* (LaurentPolynomial R)ˣ where
  toFun a := ⟨T a.toAdd, T (-a.toAdd), by rw [← T_add]; simp, by rw [← T_add]; simp⟩
  map_one' := Units.ext (by change T 0 = 1; exact T_zero)
  map_mul' a b := Units.ext (by
    change T (a.toAdd + b.toAdd) = T a.toAdd * T b.toAdd
    exact T_add _ _)

private theorem chartUnitsPow (R : Type) [CommRing R] (a d : ℤ) :
    (↑(chartUnits R (Multiplicative.ofAdd a) ^ d) : LaurentPolynomial R) = T (d * a) := by
  rw [← map_zpow]
  change T (d • a) = T (d * a)
  simp only [zsmul_eq_mul, Int.cast_id]

private theorem chartCoeff (R : Type) [CommRing R] (p : Polynomial R) (e t : ℤ)
    (ht : t = 1 ∨ t = -1) :
    (Polynomial.aeval (T t) p).coeff e =
      if 0 ≤ t * e then p.coeff (t * e).toNat else 0 := by
  simpa only [T_zero, one_mul, sub_zero] using shiftedChartCoeff R p 0 e t ht

private theorem p1Glue (R : Type) [CommRing R] (f : Bool → LaurentPolynomial (Polynomial R)) :
    f ∈ RegularFunctionOnZ (p1TautologicalAtlas R) ↔
      ∀ d e : ℤ,
        (if 0 ≤ e then ((f false).coeff d).coeff e.toNat else 0) =
        (if 0 ≤ d - e then ((f true).coeff d).coeff (d - e).toNat else 0) := by
  constructor
  · intro h d e
    have hft := h false true d
    change (↑(chartUnits R (Multiplicative.ofAdd (-1)) ^ d) : LaurentPolynomial R) *
      Polynomial.aeval (T 1) ((f false).coeff d) =
        Polynomial.aeval (T (-1)) ((f true).coeff d) at hft
    rw [chartUnitsPow, mul_neg, mul_one] at hft
    have hft' : T (-d) * Polynomial.aeval (T 1) ((f false).coeff d) =
        Polynomial.aeval (T (-1)) ((f true).coeff d) := hft
    have hc := congrArg (fun p : LaurentPolynomial R => p.coeff (e - d)) hft'
    rw [shiftedChartCoeff R _ _ _ _ (Or.inl rfl), chartCoeff R _ _ _ (Or.inr rfl)] at hc
    simpa only [one_mul, neg_one_mul, show e - d - -d = e by omega,
      show -(e - d) = d - e by omega] using hc
  · intro h
    have hft (d : ℤ) : T (-d) * Polynomial.aeval (T (R := R) 1) ((f false).coeff d) =
        Polynomial.aeval (T (R := R) (-1)) ((f true).coeff d) := by
      apply AddMonoidAlgebra.coeff_injective
      apply Finsupp.ext
      intro e
      rw [shiftedChartCoeff R _ _ _ _ (Or.inl rfl), chartCoeff R _ _ _ (Or.inr rfl)]
      simpa only [one_mul, neg_one_mul, show d - (e - -d) = -e by omega] using h d (e - -d)
    have htf (d : ℤ) : T d * Polynomial.aeval (T (R := R) (-1)) ((f true).coeff d) =
        Polynomial.aeval (T (R := R) 1) ((f false).coeff d) := by
      apply AddMonoidAlgebra.coeff_injective
      apply Finsupp.ext
      intro e
      rw [shiftedChartCoeff R _ _ _ _ (Or.inr rfl), chartCoeff R _ _ _ (Or.inl rfl)]
      simpa only [one_mul, neg_one_mul, show -(e - d) = d - e by omega] using (h d e).symm
    intro i j d
    cases i <;> cases j
    · change (↑((1 : (Polynomial R)ˣ) ^ d) : Polynomial R) * (f false).coeff d =
        (f false).coeff d
      simp
    · change (↑(chartUnits R (Multiplicative.ofAdd (-1)) ^ d) : LaurentPolynomial R) *
        Polynomial.aeval (T 1) ((f false).coeff d) =
          Polynomial.aeval (T (-1)) ((f true).coeff d)
      rw [chartUnitsPow, mul_neg, mul_one]
      exact hft d
    · change (↑(chartUnits R (Multiplicative.ofAdd 1) ^ d) : LaurentPolynomial R) *
        Polynomial.aeval (T (-1)) ((f true).coeff d) =
          Polynomial.aeval (T 1) ((f false).coeff d)
      rw [chartUnitsPow, mul_one]
      exact htf d
    · change (↑((1 : (Polynomial R)ˣ) ^ d) : Polynomial R) * (f true).coeff d =
        (f true).coeff d
      simp

private def p1Chart (R : Type) [CommRing R] (f : RegularFunctionOnZ (p1TautologicalAtlas R)) :
    Bool → LaurentPolynomial (Polynomial R) := f.1

private theorem p1OffTriangle (R : Type) [CommRing R]
    (f : RegularFunctionOnZ (p1TautologicalAtlas R)) (b : Bool) (d : ℤ) (n : ℕ)
    (h : d < (n : ℤ)) : ((p1Chart R f b).coeff d).coeff n = 0 := by
  have hf := (p1Glue R (p1Chart R f)).mp f.property
  cases b
  · simpa only [if_pos (Int.natCast_nonneg n), Int.toNat_natCast,
      if_neg (by omega : ¬ 0 ≤ d - (n : ℤ))] using hf d n
  · simpa only [if_neg (by omega : ¬ 0 ≤ d - (n : ℤ)),
      show d - (d - (n : ℤ)) = n by omega, if_pos (Int.natCast_nonneg n),
      Int.toNat_natCast] using (hf d (d - n)).symm

private theorem p1Vanishing (R : Type) [CommRing R] (m : ℤ) (hm : 0 < m)
    (s : GlobalSection (p1TautologicalAtlas R) m) : s = 0 := by
  apply Subtype.ext
  funext b
  let p : Polynomial R := s.1 b
  change p = 0
  apply Polynomial.ext
  intro n
  have h := p1OffTriangle R (sectionMonomial (p1TautologicalAtlas R) m s) b (-m) n (by omega)
  change ((AddMonoidAlgebra.single (-m) p).coeff (-m)).coeff n = 0 at h
  simpa only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_true,
    Polynomial.coeff_zero] using h

private noncomputable def exponents (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => if k = 0 then i else j

private theorem exponents_zero (i j : ℕ) : exponents i j 0 = i := by simp [exponents]

private theorem exponents_one (i j : ℕ) : exponents i j 1 = j := by simp [exponents]

private theorem exponents_eta (a : Fin 2 →₀ ℕ) : exponents (a 0) (a 1) = a := by
  apply Finsupp.ext
  rw [Fin.forall_fin_two]
  exact ⟨exponents_zero _ _, exponents_one _ _⟩

private noncomputable def chartMonomial {R : Type} [CommRing R] (d : ℤ) (n : ℕ) (r : R) :
    LaurentPolynomial (Polynomial R) :=
  AddMonoidAlgebra.single d (Polynomial.monomial n r)

private theorem chartMonomial_mul {R : Type} [CommRing R] (d e : ℤ) (n m : ℕ) (r s : R) :
    chartMonomial d n r * chartMonomial e m s = chartMonomial (d + e) (n + m) (r * s) := by
  rw [chartMonomial, chartMonomial, chartMonomial, AddMonoidAlgebra.single_mul_single,
    Polynomial.monomial_mul_monomial]

private noncomputable def chartPowers (R : Type) [CommRing R] (b : Bool) :
    Multiplicative (Fin 2 →₀ ℕ) →* LaurentPolynomial (Polynomial R) where
  toFun a := chartMonomial ((a.toAdd 0 : ℤ) + a.toAdd 1) (a.toAdd (if b then 1 else 0)) 1
  map_one' := by
    change chartMonomial ((0 : ℤ) + 0) 0 1 = _
    rw [add_zero, chartMonomial, Polynomial.monomial_zero_left, map_one, AddMonoidAlgebra.one_def]
  map_mul' a c := by
    change chartMonomial (((a.toAdd + c.toAdd) 0 : ℤ) + (a.toAdd + c.toAdd) 1)
      ((a.toAdd + c.toAdd) (if b then 1 else 0)) 1 = _
    simp only [Finsupp.add_apply, Nat.cast_add, chartMonomial_mul, mul_one]
    congr 1
    omega

private noncomputable def evalChart (R : Type) [CommRing R] (b : Bool) :
    MvPolynomial (Fin 2) R →+* LaurentPolynomial (Polynomial R) :=
  AddMonoidAlgebra.liftNCRingHom (C.comp Polynomial.C) (chartPowers R b)
    (fun x y => Commute.all ((C.comp Polynomial.C) x) (chartPowers R b y))

private theorem evalChartMonomial (R : Type) [CommRing R] (b : Bool)
    (a : Fin 2 →₀ ℕ) (r : R) :
    evalChart R b (MvPolynomial.monomial a r) =
      chartMonomial ((a 0 : ℤ) + a 1) (a (if b then 1 else 0)) r := by
  unfold evalChart
  refine (AddMonoidAlgebra.liftNCRingHom_single (C.comp Polynomial.C) (chartPowers R b) _ a r).trans ?_
  change chartMonomial 0 0 r * chartMonomial ((a 0 : ℤ) + a 1) (a (if b then 1 else 0)) 1 = _
  rw [chartMonomial_mul, zero_add, zero_add, mul_one]

private theorem evalChartCoeff (R : Type) [CommRing R] (b : Bool) (p : MvPolynomial (Fin 2) R)
    (d : ℤ) (n : ℕ) : ((evalChart R b p).coeff d).coeff n =
      if (n : ℤ) ≤ d then
        p.coeff (if b then exponents (d - n).toNat n else exponents n (d - n).toNat)
      else 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add,
        MvPolynomial.coeff_add, hp, hq]
      split <;> simp_all
  | monomial a r =>
      rw [evalChartMonomial, chartMonomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        MvPolynomial.coeff_monomial]
      by_cases hd : (n : ℤ) ≤ d
      · rw [if_pos hd]
        have h (a : Fin 2 →₀ ℕ) :
            a = (if b then exponents (d - n).toNat n else exponents n (d - n).toNat) ↔
              (a 0 : ℤ) + a 1 = d ∧ a (if b then 1 else 0) = n := by
          constructor
          · intro h
            rw [h]
            cases b <;> simp [exponents_zero, exponents_one] <;> omega
          · rintro ⟨ha, hn⟩
            apply Finsupp.ext
            rw [Fin.forall_fin_two]
            cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, exponents_zero, exponents_one,
              if_true] at hn ⊢ <;> omega
        simp only [h]
        by_cases ha : (a 0 : ℤ) + a 1 = d
        · simp only [ha, if_true, Polynomial.coeff_monomial, true_and]
        · simp only [ha, if_false, Polynomial.coeff_zero, false_and]
      · rw [if_neg hd]
        split
        · rename_i ha
          rw [Polynomial.coeff_monomial, if_neg]
          intro hn
          cases b <;> simp at hn <;> omega
        · exact Polynomial.coeff_zero _

private theorem evalChartGlue (R : Type) [CommRing R] (p : MvPolynomial (Fin 2) R) :
    (fun b => evalChart R b p) ∈ RegularFunctionOnZ (p1TautologicalAtlas R) := by
  apply (p1Glue R _).mpr
  intro d e
  by_cases he : 0 ≤ e
  · rw [if_pos he, evalChartCoeff, Int.toNat_of_nonneg he]
    by_cases hd : 0 ≤ d - e
    · rw [if_pos hd, evalChartCoeff, Int.toNat_of_nonneg hd,
        if_pos (by omega : e ≤ d), if_pos (by omega : d - e ≤ d)]
      simp [show d - (d - e) = e by omega]
    · rw [if_neg hd, if_neg (by omega : ¬ e ≤ d)]
  · rw [if_neg he]
    by_cases hd : 0 ≤ d - e
    · rw [if_pos hd, evalChartCoeff, Int.toNat_of_nonneg hd, if_neg (by omega : ¬ d - e ≤ d)]
    · rw [if_neg hd]

private noncomputable def evalP1 (R : Type) [CommRing R] :
    MvPolynomial (Fin 2) R →+* RegularFunctionOnZ (p1TautologicalAtlas R) where
  toFun p := ⟨fun b => evalChart R b p, evalChartGlue R p⟩
  map_zero' := Subtype.ext (funext fun b => (evalChart R b).map_zero)
  map_one' := Subtype.ext (funext fun b => (evalChart R b).map_one)
  map_add' p q := Subtype.ext (funext fun b => (evalChart R b).map_add p q)
  map_mul' p q := Subtype.ext (funext fun b => (evalChart R b).map_mul p q)

private theorem p1LeftInjective (R : Type) [CommRing R] :
    Function.Injective (fun f => p1Chart R f false) := by
  intro f g h
  change p1Chart R f false = p1Chart R g false at h
  apply Subtype.ext
  funext b
  change p1Chart R f b = p1Chart R g b
  cases b
  · exact h
  · apply AddMonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro d
    apply Polynomial.ext
    intro n
    have hf := (p1Glue R (p1Chart R f)).mp f.property d (d - n)
    have hg := (p1Glue R (p1Chart R g)).mp g.property d (d - n)
    simp only [show d - (d - (n : ℤ)) = n by omega, if_pos (Int.natCast_nonneg n),
      Int.toNat_natCast] at hf hg
    rw [← hf, ← hg, h]

private theorem evalP1Bijective (R : Type) [CommRing R] : Function.Bijective (evalP1 R) := by
  constructor
  · intro p q h
    apply MvPolynomial.ext
    intro a
    let d : ℤ := (a 0 : ℤ) + a 1
    have he := congrArg (fun f => ((p1Chart R f false).coeff d).coeff (a 0)) h
    change ((evalChart R false p).coeff d).coeff (a 0) =
      ((evalChart R false q).coeff d).coeff (a 0) at he
    have hd : (a 0 : ℤ) ≤ d := by dsimp [d]; omega
    have hdiff : (d - (a 0 : ℤ)).toNat = a 1 := by dsimp [d]; omega
    simpa only [evalChartCoeff, if_pos hd, Bool.false_eq_true, if_false, hdiff, exponents_eta] using he
  · intro f
    classical
    let q := p1Chart R f false
    let S : Finset (Fin 2 →₀ ℕ) := q.coeff.support.biUnion fun d =>
      ((q.coeff d).support).image fun n => exponents n (d - n).toNat
    let c (a : Fin 2 →₀ ℕ) : R := (q.coeff ((a 0 : ℤ) + a 1)).coeff (a 0)
    have hc (a : Fin 2 →₀ ℕ) (ha : c a ≠ 0) : a ∈ S := by
      let d : ℤ := (a 0 : ℤ) + a 1
      have hpoly : a 0 ∈ (q.coeff d).support := Polynomial.mem_support_iff.mpr ha
      have hd : d ∈ q.coeff.support := Finsupp.mem_support_iff.mpr (fun hz => ha (by
        change (q.coeff d).coeff (a 0) = 0
        rw [hz, Polynomial.coeff_zero]))
      refine Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_image.mpr ⟨a 0, hpoly, ?_⟩⟩
      have hdiff : (d - (a 0 : ℤ)).toNat = a 1 := by dsimp [d]; omega
      rw [hdiff, exponents_eta]
    let p : MvPolynomial (Fin 2) R := AddMonoidAlgebra.ofCoeff (Finsupp.onFinset S c hc)
    have hp (a : Fin 2 →₀ ℕ) : p.coeff a = c a := Finsupp.onFinset_apply (hf := hc)
    refine ⟨p, p1LeftInjective R ?_⟩
    change evalChart R false p = q
    apply AddMonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro d
    apply Polynomial.ext
    intro n
    rw [evalChartCoeff]
    by_cases hn : (n : ℤ) ≤ d
    · simp only [if_pos hn, Bool.false_eq_true, if_false, hp, c, exponents_zero, exponents_one]
      rw [show (n : ℤ) + ((d - (n : ℤ)).toNat : ℤ) = d by omega]
    · rw [if_neg hn]
      exact (p1OffTriangle R f false d n (by omega)).symm

theorem OMA.solution : type_of% @OMA.S_mo_293131.main := by
  constructor
  · intro atlas
    exact ⟨atlasEquiv atlas, atlasEquivCoeff atlas, atlasEquivHomogeneous atlas⟩
  · intro R _
    constructor
    · exact p1Vanishing R
    · exact ⟨(RingEquiv.ofBijective (evalP1 R) (evalP1Bijective R)).symm⟩
