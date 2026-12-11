import OMAStatements.S_mo_410679
import Mathlib

-- Problem: mo-410679
-- Upstream: https://mathoverflow.net/questions/410679
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_410679

open OMA.S_mo_410679 Polynomial Filter Topology
open scoped BigOperators

universe u
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev K := ULift.{u} ℚ_[3]
noncomputable abbrev A := integers 3 K
abbrev L := AlgebraicClosure (K.{u})

noncomputable def intEquiv : ℤ_[3] ≃+* A.{u} := by
  apply RingEquiv.ofBijective (algebraMap ℤ_[3] A.{u})
  constructor
  · intro x y h
    exact Subtype.ext (congrArg (fun z : A.{u} => (z : K.{u}).down) h)
  · intro x
    have hx : IsIntegral ℤ_[3] (x : K.{u}) := x.2
    have hy : IsIntegral ℤ_[3] (x : K.{u}).down := by
      exact hx.map (ULift.algEquiv (R := ℤ_[3]) (A := ℚ_[3])).toAlgHom
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy
    refine ⟨y, Subtype.ext (ULift.down_injective ?_)⟩
    exact hy

theorem pi_ne : (3 : A.{u}) ≠ 0 := by
  intro h
  have hh : intEquiv (3 : ℤ_[3]) = intEquiv (0 : ℤ_[3]) := by simpa only [map_ofNat, map_zero] using h
  exact (by norm_num : (3 : ℤ_[3]) ≠ 0) (intEquiv.injective hh)

theorem pi_max : (Ideal.span ({3} : Set A.{u})).IsMaximal := by
  have h : (Ideal.span ({(3 : ℤ_[3])} : Set ℤ_[3])).IsMaximal := by
    change (Ideal.span {((3 : ℕ) : ℤ_[3])}).IsMaximal
    rw [← PadicInt.maximalIdeal_eq_span_p (p := 3)]
    infer_instance
  have hh := (Ideal.isMaximal_map_iff_of_bijective intEquiv intEquiv.bijective).2 h
  simpa [Ideal.map_span, map_ofNat] using hh

noncomputable def quotientEquiv (n : ℕ) :
    A.{u} ⧸ Ideal.span ({(3 : A.{u}) ^ n} : Set A.{u}) ≃+* ZMod (3 ^ n) := by
  refine (Ideal.quotientEquiv (Ideal.span ({(3 : A.{u}) ^ n} : Set A.{u})) (Ideal.span ({(3 : ℤ_[3]) ^ n} : Set ℤ_[3])) intEquiv.symm ?_).trans ?_
  · simp [Ideal.map_span, map_ofNat]
  · change ℤ_[3] ⧸ Ideal.span {((3 : ℕ) : ℤ_[3]) ^ n} ≃+* ZMod (3 ^ n)
    rw [← PadicInt.ker_toZModPow (p := 3)]
    exact RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (PadicInt.toZModPow n))

theorem eisenstein_padic (q : ℤ[X]) (hm : q.Monic) (hd : 0 < q.natDegree)
    (he : q.IsEisensteinAt (Ideal.span ({3} : Set ℤ))) :
    Irreducible (q.map (Int.castRingHom ℚ_[3])) := by
  have hmap := hm.map (Int.castRingHom ℤ_[3])
  have hp : (Ideal.span ({(3 : ℤ_[3])} : Set ℤ_[3])).IsPrime := by
    change (Ideal.span {((3 : ℕ) : ℤ_[3])}).IsPrime
    rw [← PadicInt.maximalIdeal_eq_span_p (p := 3)]
    infer_instance
  have h : (q.map (Int.castRingHom ℤ_[3])).IsEisensteinAt (Ideal.span ({3} : Set ℤ_[3])) := by
    refine hmap.isEisensteinAt_of_mem_of_notMem hp.ne_top ?_ ?_
    · intro i hi
      rw [hm.natDegree_map] at hi
      have hh := he.mem hi
      rw [Ideal.mem_span_singleton] at hh
      rw [coeff_map, Ideal.mem_span_singleton]
      simpa using (PadicInt.pow_p_dvd_int_iff (p := 3) 1 (q.coeff i)).2 (by simpa using hh)
    · rw [coeff_map, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      intro hh
      apply he.notMem
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact (PadicInt.pow_p_dvd_int_iff (p := 3) 2 (q.coeff 0)).1 hh
  have hi := h.irreducible hp hmap.isPrimitive (by simpa [hm.natDegree_map] using hd)
  have hi' := (hmap.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[3])).1 hi
  rw [Polynomial.map_map, show (algebraMap ℤ_[3] ℚ_[3]).comp (Int.castRingHom ℤ_[3]) = Int.castRingHom ℚ_[3] from Subsingleton.elim _ _] at hi'
  exact hi'

theorem cyclo_irred (n : ℕ) : Irreducible (cyclotomic (3 ^ n) (K.{u})) := by
  cases n with
  | zero =>
    simpa [cyclotomic_one] using (irreducible_X_sub_C (1 : K.{u}))
  | succ n =>
    let q := (cyclotomic (3 ^ (n + 1)) ℤ).comp (X + 1)
    have hq : q.Monic := by
      simpa using (cyclotomic.monic (3 ^ (n + 1)) ℤ).comp_X_add_C (1 : ℤ)
    have hd : 0 < q.natDegree := by
      simp [q, show (X + 1 : ℤ[X]) = X + C 1 by simp, natDegree_comp, natDegree_cyclotomic]
    have hi := eisenstein_padic q hq hd (cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt 3 n)
    have he : Irreducible ((cyclotomic (3 ^ (n + 1)) ℚ_[3]).comp (X + 1)) := by
      simpa [q, Polynomial.map_comp, map_cyclotomic] using hi
    let e := algEquivOfCompEqX (X + C (1 : ℚ_[3])) (X - C 1) (by simp [add_comp]) (by simp [sub_comp])
    have hh : Irreducible (cyclotomic (3 ^ (n + 1)) ℚ_[3]) := by
      apply (MulEquiv.irreducible_iff (f := e.toRingEquiv.toMulEquiv)).1
      simpa [e, algEquivOfCompEqX, ← comp_eq_aeval] using he
    let e' : ℚ_[3] ≃+* K.{u} := ULift.ringEquiv.symm
    have h' := (MulEquiv.irreducible_iff (f := (Polynomial.mapEquiv e').toMulEquiv)).2 hh
    simpa using h'

noncomputable local instance : Algebra ℚ_[3] L.{u} :=
  Algebra.compHom L.{u} (algebraMap ℚ_[3] K.{u})

local instance : IsScalarTower ℚ_[3] K.{u} L.{u} :=
  IsScalarTower.of_algebraMap_eq' rfl

local instance : Algebra.IsAlgebraic ℚ_[3] L.{u} := by
  have h1 : Algebra.IsAlgebraic ℚ_[3] K.{u} := inferInstance
  have h2 : Algebra.IsAlgebraic K.{u} L.{u} := inferInstance
  have ht : IsScalarTower ℚ_[3] K.{u} L.{u} := inferInstance
  exact @Algebra.IsAlgebraic.trans ℚ_[3] K.{u} L.{u} _ _ _ _ _ _ ht _ h1 h2

local instance : CharZero K.{u} :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[3] K.{u}).injective

local instance : CharZero L.{u} :=
  charZero_of_injective_algebraMap (algebraMap K.{u} L.{u}).injective

noncomputable abbrev N := spectralMulAlgNorm ℚ_[3] L.{u}

theorem n_add (x y : L.{u}) : N (x + y) ≤ max (N x) (N y) :=
  isNonarchimedean_spectralNorm x y

theorem n_three : N (3 : L.{u}) = 1 / 3 := by
  change spectralNorm ℚ_[3] L.{u} 3 = _
  rw [← map_ofNat (algebraMap ℚ_[3] L.{u}) 3, spectralNorm_extends]
  change ‖((3 : ℕ) : ℚ_[3])‖ = _
  rw [Padic.norm_p]
  norm_num

theorem roots_small (q : ℕ) (x : L.{u}) (hx : (x + 1) ^ (3 ^ q) = 1) : N x < 1 := by
  induction q generalizing x with
  | zero =>
    have h : x = 0 := by simpa using hx
    simp [h]
  | succ q ih =>
    have h1 : N (x + 1) ^ (3 ^ (q + 1)) = 1 := by
      rw [← map_pow, hx, map_one]
    have hx1 : N (x + 1) ≤ 1 := by
      by_contra! h
      have := one_lt_pow₀ h (by positivity : 3 ^ (q + 1) ≠ 0)
      linarith
    have hxle : N x ≤ 1 := by
      have h := n_add (x + 1) (-1)
      simpa using h.trans (max_le hx1 (by simp))
    have hy : N ((x + 1) ^ 3 - 1) < 1 := by
      apply ih
      rw [sub_add_cancel, ← pow_mul, ← pow_succ']
      exact hx
    have hprod : N (3 * x ^ 2 + 3 * x) < 1 := by
      apply (n_add _ _).trans_lt
      rw [max_lt_iff, map_mul, map_mul, map_pow, n_three]
      have hN : 0 ≤ N x := apply_nonneg N x
      have hsq : N x ^ 2 ≤ 1 := by nlinarith
      constructor <;> nlinarith
    have hz := (n_add ((x + 1) ^ 3 - 1) (-(3 * x ^ 2 + 3 * x))).trans_lt
      (max_lt_iff.mpr ⟨hy, by simpa only [map_neg_eq_map] using hprod⟩)
    rw [show (x + 1) ^ 3 - 1 + -(3 * x ^ 2 + 3 * x) = x ^ 3 by ring, map_pow] at hz
    by_contra! h
    have := one_le_pow₀ h (n := 3)
    linarith

noncomputable def poly (q : ℕ) : A.{u}[X] := (X + 1) ^ (3 ^ q) - 1

noncomputable def f : PowerSeries A.{u} := ↑(poly 1)

theorem poly_const (q : ℕ) : (poly.{u} q).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero]
  simp [poly]

theorem f_zero : PowerSeries.constantCoeff (f : PowerSeries A.{u}) = 0 := by
  rw [f, Polynomial.constantCoeff_coe, poly_const]

theorem f_expand : poly.{u} 1 = X ^ 3 + C 3 * X ^ 2 + C 3 * X := by
  simp only [poly, pow_one, C_ofNat]
  ring

theorem f_nonunit : ¬ IsUnit (PowerSeries.coeff 1 (f : PowerSeries A.{u})) := by
  rw [f, coeff_coe, f_expand]
  simp [coeff_X_pow, coeff_C_mul]
  intro h
  have hh : IsUnit (3 : ℤ_[3]) := by simpa only [map_ofNat] using h.map intEquiv.symm
  exact PadicInt.p_nonunit (p := 3) hh

theorem f_unit : ∃ i : ℕ, IsUnit (PowerSeries.coeff i (f : PowerSeries A.{u})) := by
  use 3
  rw [f, coeff_coe, f_expand]
  simp [coeff_X_pow, coeff_C_mul]

theorem iter_poly (q : ℕ) : iterateSeries (f : PowerSeries A.{u}) q = ↑(poly q) := by
  induction q with
  | zero =>
    simp [iterateSeries, poly]
  | succ q ih =>
    rw [iterateSeries, ih, f, PowerSeries.subst_coe]
    · simp only [poly, pow_one, map_sub, map_pow, map_add, aeval_X, map_one,
        Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X,
        Polynomial.coe_one, sub_add_cancel, ← pow_mul, ← pow_succ]
    · apply PowerSeries.HasSubst.of_constantCoeff_zero
      change PowerSeries.constantCoeff (↑(poly q) : PowerSeries A.{u}) = 0
      rw [Polynomial.constantCoeff_coe, poly_const]

theorem roots_eq (q : ℕ) :
    iterateRoots 3 K.{u} f q = {x : L.{u} | (x + 1) ^ (3 ^ q) = 1} := by
  ext x
  let P : A.{u}[X] := poly q
  let m : A.{u} →+* L.{u} := (algebraMap K.{u} L.{u}).comp (algebraMap A.{u} K.{u})
  have he : (fun M : ℕ => N (∑ i ∈ Finset.range M, m (P.coeff i) * x ^ i)) =ᶠ[atTop]
      (fun _ => N ((x + 1) ^ (3 ^ q) - 1)) := by
    filter_upwards [eventually_gt_atTop P.natDegree] with M hM
    rw [← Polynomial.eval₂_eq_sum_range' m hM]
    simp [P, poly, Polynomial.eval₂_pow]
  change (N x < 1 ∧ Tendsto _ atTop (𝓝 0)) ↔ _
  rw [iter_poly]
  simp only [coeff_coe, Set.mem_ofPred_eq]
  have ht : Tendsto (fun M : ℕ => N (∑ i ∈ Finset.range M, m (P.coeff i) * x ^ i)) atTop (𝓝 0) ↔
      N ((x + 1) ^ (3 ^ q) - 1) = 0 := by
    constructor
    · intro h
      exact tendsto_nhds_unique (h.congr' he) tendsto_const_nhds
        |>.symm
    · intro h
      exact (tendsto_const_nhds (x := N ((x + 1) ^ (3 ^ q) - 1)) |>.congr' he.symm) |> (h ▸ ·)
  change (N x < 1 ∧ Tendsto (fun M : ℕ => N (∑ i ∈ Finset.range M, m (P.coeff i) * x ^ i)) atTop (𝓝 0)) ↔ _
  rw [ht]
  constructor
  · rintro ⟨_, hh⟩
    exact sub_eq_zero.mp (eq_zero_of_map_eq_zero N hh)
  · intro hh
    exact ⟨roots_small q x hh, by rw [hh, sub_self, map_zero]⟩

theorem adjoin_shift (S : Set ℕ) :
    IntermediateField.adjoin K.{u} {x : L.{u} | ∃ n ∈ S, n ≠ 0 ∧ (x + 1) ^ n = 1} =
    IntermediateField.adjoin K.{u} {x : L.{u} | ∃ n ∈ S, n ≠ 0 ∧ x ^ n = 1} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro x ⟨n, hn, hn0, hx⟩
    have h := IntermediateField.subset_adjoin K.{u}
      {x : L.{u} | ∃ n ∈ S, n ≠ 0 ∧ x ^ n = 1} (show x + 1 ∈ _ from ⟨n, hn, hn0, hx⟩)
    simpa using sub_mem h (one_mem _)
  · rw [IntermediateField.adjoin_le_iff]
    rintro x ⟨n, hn, hn0, hx⟩
    have h := IntermediateField.subset_adjoin K.{u}
      {x : L.{u} | ∃ n ∈ S, n ≠ 0 ∧ (x + 1) ^ n = 1}
      (show x - 1 ∈ _ from ⟨n, hn, hn0, by simpa using hx⟩)
    simpa using add_mem h (one_mem _)

noncomputable abbrev E (q : ℕ) :=
  IntermediateField.adjoin K.{u} (iterateRoots 3 K.{u} f q)

noncomputable abbrev F :=
  IntermediateField.adjoin K.{u} (⋃ q : ℕ, iterateRoots 3 K.{u} f q)

theorem E_eq (q : ℕ) : E.{u} q =
    IntermediateField.adjoin K.{u} {x : L.{u} | ∃ n ∈ ({3 ^ q} : Set ℕ), n ≠ 0 ∧ x ^ n = 1} := by
  rw [E, roots_eq, ← adjoin_shift]
  congr 1
  ext x
  simp

theorem F_eq : F.{u} =
    IntermediateField.adjoin K.{u}
      {x : L.{u} | ∃ n ∈ Set.range (fun q : ℕ => 3 ^ q), n ≠ 0 ∧ x ^ n = 1} := by
  rw [F, ← adjoin_shift]
  congr 1
  ext x
  simp [roots_eq]

theorem cyclo_adjoin (S : Set ℕ) :
    IsCyclotomicExtension S K.{u}
      (IntermediateField.adjoin K.{u} {x : L.{u} | ∃ n ∈ S, n ≠ 0 ∧ x ^ n = 1}) := by
  apply IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
  intro n _ hn
  let : NeZero (n : L.{u}) := ⟨Nat.cast_ne_zero.mpr hn⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot L.{u} n

theorem E_cyclo (q : ℕ) : IsCyclotomicExtension {3 ^ q} K.{u} (E.{u} q) := by
  rw [E_eq]
  exact cyclo_adjoin _

theorem E_galois (q : ℕ) : IsGalois K.{u} (E.{u} q) := by
  let := E_cyclo.{u} q
  exact IsCyclotomicExtension.isGalois {3 ^ q} K.{u} (E.{u} q)

theorem E_level (q : ℕ) :
    Nonempty (Gal((E.{u} q)/K.{u}) ≃* (A.{u} ⧸ Ideal.span ({(3 : A.{u}) ^ q} : Set A.{u}))ˣ) := by
  let := E_cyclo.{u} q
  let : NeZero (3 ^ q : ℕ) := ⟨by positivity⟩
  exact ⟨(IsCyclotomicExtension.autEquivPow (E.{u} q) (cyclo_irred q)).trans
    (Units.mapEquiv (quotientEquiv q).symm.toMulEquiv)⟩

theorem F_comm : IsMulCommutative (Gal(F.{u}/K.{u})) := by
  let : IsCyclotomicExtension (Set.range (fun q : ℕ => 3 ^ q)) K.{u} F.{u} := by
    rw [F_eq]
    exact cyclo_adjoin _
  exact IsCyclotomicExtension.isMulCommutative (Set.range (fun q : ℕ => 3 ^ q)) K.{u} F.{u}

theorem cubic_irred : Irreducible (X ^ 3 - C (3 : K.{u})) := by
  let q : ℤ[X] := X ^ 3 - C 3
  have hm : q.Monic := monic_X_pow_sub_C _ (by decide)
  have hd : q.natDegree = 3 := natDegree_X_pow_sub_C
  have hE : q.IsEisensteinAt (Ideal.span ({3} : Set ℤ)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
      norm_num
    · intro i hi
      rw [hd] at hi
      interval_cases i <;> norm_num [q, coeff_X_pow, coeff_C, Ideal.mem_span_singleton]
    · norm_num [q, coeff_X_pow, coeff_C, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have h := eisenstein_padic q hm (hd.symm ▸ (by decide : 0 < 3)) hE
  let e : ℚ_[3] ≃+* K.{u} := ULift.ringEquiv.symm
  have h' := (MulEquiv.irreducible_iff (f := (Polynomial.mapEquiv e).toMulEquiv)).2 h
  simpa [q, C_ofNat] using h'

theorem abs_not_comm : ¬ IsMulCommutative (Field.absoluteGaloisGroup K.{u}) := by
  intro hc
  let : IsMulCommutative (Gal(L.{u}/K.{u})) := hc
  let P : K.{u}[X] := X ^ 3 - C 3
  have hp : P.Monic := monic_X_pow_sub_C _ (by decide)
  have hi : Irreducible P := cubic_irred
  have hd : P.natDegree = 3 := natDegree_X_pow_sub_C
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero L.{u} P (by
    rw [degree_eq_natDegree hp.ne_zero, hd]
    decide)
  have ha3 : a ^ 3 = 3 := by simpa [P, sub_eq_zero, map_ofNat] using ha
  have hma : P = minpoly K.{u} a := minpoly.eq_of_irreducible_of_monic hi ha hp
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha3
  let B := IntermediateField.adjoin K.{u} {a}
  let : IsGalois K.{u} L.{u} := IsAlgClosure.isGalois K.{u} L.{u}
  let : IsGalois K.{u} B := (InfiniteGalois.normal_iff_isGalois B).1 inferInstance
  let aB : B := IntermediateField.AdjoinSimple.gen K.{u} a
  have hmb : P = minpoly K.{u} aB := by
    rw [← minpoly.algHom_eq B.val B.val.injective]
    exact hma
  have hsplit : (P.map (algebraMap K.{u} B)).Splits := by
    rw [hmb]
    exact Normal.splits inferInstance aB
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L.{u} 3
  have hz : ζ * a ∈ P.rootSet L.{u} := by
    rw [mem_rootSet_of_ne hp.ne_zero]
    simp [P, mul_pow, hζ.pow_eq_one, ha3, map_ofNat]
  have hza : ζ * a ∈ B := (IntermediateField.splits_iff_mem (IsAlgClosed.splits _)).1 hsplit _ hz
  have hamem : a ∈ B := IntermediateField.subset_adjoin K.{u} {a} (by simp)
  have hzmem : ζ ∈ B := by
    have hh := B.div_mem hza hamem
    simpa [ha0] using hh
  have hle : IntermediateField.adjoin K.{u} {ζ} ≤ B :=
    IntermediateField.adjoin_simple_le_iff.mpr hzmem
  have hdiv := IntermediateField.finrank_dvd_of_le_right hle
  have hζmin : cyclotomic 3 K.{u} = minpoly K.{u} ζ :=
    hζ.minpoly_eq_cyclotomic_of_irreducible (by simpa using cyclo_irred.{u} 1)
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ζ),
    show B = IntermediateField.adjoin K.{u} {a} from rfl,
    IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a), ← hζmin, ← hma,
    natDegree_cyclotomic, hd] at hdiv
  norm_num [Nat.totient_prime (by decide : Nat.Prime 3)] at hdiv

end OMA.Aux_mo_410679

open OMA.Aux_mo_410679 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410679.main) := by
  intro h
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨e⟩ := h 3 K 3 pi_ne pi_max f f_zero f_nonunit f_unit E_galois E_level
  have hc := F_comm
  apply abs_not_comm
  apply IsMulCommutative.of_comm
  intro x y
  apply e.injective
  simpa only [map_mul] using hc.is_comm.comm (e x) (e y)
