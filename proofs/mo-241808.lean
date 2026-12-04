import OMAStatements.S_mo_241808

namespace OMA.X_mo_241808
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped nonZeroDivisors
noncomputable section

def curve (F : Type) [Field F] : Affine F := ⟨0, 0, 1, 0, 0⟩

abbrev A (F : Type) [Field F] := (curve F).CoordinateRing

variable {F : Type} [Field F] [CharP F 2]

lemma two : (2 : F) = 0 := CharP.cast_eq_zero F 2

lemma neg_eq (a : F) : -a = a := by
  apply neg_eq_of_add_eq_zero_left
  rw [← two_mul, two, zero_mul]

local instance decEq : DecidableEq F := Classical.decEq F

lemma no_self_negY (x y : F) : y ≠ (curve F).negY x y := by
  simp only [negY, curve, zero_mul, sub_zero, neg_eq]
  intro h
  exact one_ne_zero (by linear_combination h)

lemma eqn (x y : F) : (curve F).Equation x y ↔ y ^ 2 + y = x ^ 3 := by
  rw [equation_iff]
  simp [curve]

lemma ns (x y : F) : (curve F).Nonsingular x y ↔ y ^ 2 + y = x ^ 3 := by
  rw [nonsingular_iff, eqn]
  exact ⟨And.left, fun h => ⟨h, Or.inr (by
    simpa [negY, curve] using no_self_negY x y)⟩⟩

lemma exists_point [IsAlgClosed F] (x : F) : ∃ y, (curve F).Nonsingular x y := by
  have hf : (X ^ 2 + X - C (x ^ 3) : F[X]).degree ≠ 0 := by
    rw [degree_sub_eq_left_of_degree_lt, degree_add_eq_left_of_degree_lt]
    · simp
    · simp
    · rw [degree_add_eq_left_of_degree_lt]
      · exact lt_of_le_of_lt degree_C_le (by simp)
      · simp
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hf
  exact ⟨y, (ns x y).2 (sub_eq_zero.mp (by simpa [IsRoot] using hy))⟩

def xx : (curve F).Point → F
  | .zero => 0
  | .some x _ _ => x

-- Doubling raises the x-coordinate to the fourth power in characteristic two.
lemma xx_double (P : (curve F).Point) : xx (P + P) = xx P ^ 4 := by
  classical
  cases P with
  | zero => change xx ((0 : (curve F).Point) + 0) = (0 : F)^4; simp [xx]
  | some x y h =>
    have hn := no_self_negY x y
    rw [Point.add_self_of_Y_ne hn]
    change (curve F).addX x x ((curve F).slope x x y y) = x ^ 4
    rw [slope_of_Y_ne rfl hn]
    have hthree : (3 : F) = 1 := by
      rw [show (3 : F) = 2 + 1 by ring, two, zero_add]
    have hden : y - (curve F).negY x y = 1 := by
      simp [negY, curve, neg_eq]
    rw [hden]
    simp [addX, curve, hthree, ← pow_mul]
    rw [sub_sub, ← two_mul, two, zero_mul, sub_zero]

abbrev base := FractionRing (MvPolynomial ℝ (ZMod 2))
abbrev big := AlgebraicClosure base

instance : CharP big 2 := by
  let f : ZMod 2 →+* big := (algebraMap base big).comp
    ((algebraMap (MvPolynomial ℝ (ZMod 2)) base).comp MvPolynomial.C)
  exact charP_of_injective_ringHom (f := f) ((algebraMap base big).injective.comp
    ((IsFractionRing.injective (MvPolynomial ℝ (ZMod 2)) base).comp (MvPolynomial.C_injective ℝ (ZMod 2)))) 2

lemma big_uncountable : Uncountable big := by
  apply Function.Injective.uncountable (f := fun x : ℝ =>
    algebraMap base big (algebraMap (MvPolynomial ℝ (ZMod 2)) base (MvPolynomial.X x)))
  exact (algebraMap base big).injective.comp
    ((IsFractionRing.injective _ _).comp MvPolynomial.X_injective)

lemma points_uncountable : Uncountable (curve big).Point := by
  letI := big_uncountable
  exact Function.Surjective.uncountable (f := xx) fun x => by
    obtain ⟨y, hy⟩ := exists_point x
    exact ⟨.some x y hy, rfl⟩


lemma xx_pow (n : ℕ) (P : (curve F).Point) : xx ((2 ^ n : ℕ) • P) = xx P ^ (4 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ (2 : ℕ), mul_comm, mul_smul, two_nsmul, xx_double, ih,
      ← pow_mul, pow_succ]

lemma xx_fiber_finite (a : F) : {P : (curve F).Point | xx P = a}.Finite := by
  classical
  by_cases h : ∃ (x y : F) (hp : (curve F).Nonsingular x y), xx (Point.some x y hp) = a
  · obtain ⟨x, y, hp, hx⟩ := h
    refine (((Set.finite_singleton (-(Point.some x y hp))).insert
      (Point.some x y hp)).insert 0).subset ?_
    intro P hP
    cases P with
    | zero => simp [show ((Point.zero : (curve F).Point)) = 0 from rfl]
    | some w z hq =>
      have hw : w = x := hP.trans hx.symm
      have hh := (Point.X_eq_iff (h₁ := hq) (h₂ := hp)).mp hw
      simpa using hh
  · refine (Set.finite_singleton (0 : (curve F).Point)).subset ?_
    intro P hP
    cases P with
    | zero => rfl
    | some x y hp => exact (h ⟨x, y, hp, hP⟩).elim

lemma countable_periodic_x : {a : F | ∃ n m : ℕ, n < m ∧ a ^ (4^n) = a ^ (4^m)}.Countable := by
  classical
  have hfinite (n m : ℕ) (hnm : n < m) :
      {a : F | a ^ (4^n) = a ^ (4^m)}.Finite := by
    let p : F[X] := X ^ (4^m) - X ^ (4^n)
    have hl : 4 ^ n < (4 : ℕ) ^ m := pow_lt_pow_right₀ (by norm_num) hnm
    have hp : p ≠ 0 := sub_ne_zero.mpr (fun h => by
      have := congrArg Polynomial.natDegree h
      simp only [natDegree_X_pow] at this
      omega)
    apply (finite_setOfPred_isRoot hp).subset
    intro a ha
    have h : a ^ (4^n) = a ^ (4^m) := ha
    simp [p, IsRoot, h]
  have hc : (⋃ n : ℕ, ⋃ m : ℕ, {a : F | n < m ∧ a ^ (4^n) = a ^ (4^m)}).Countable := by
    refine Set.countable_iUnion fun n => Set.countable_iUnion fun m => ?_
    by_cases hnm : n < m
    · exact (hfinite n m hnm).countable.mono fun a ha => ha.2
    · simpa [hnm] using (Set.countable_empty : (∅ : Set F).Countable)
  refine hc.mono ?_
  intro a ha
  obtain ⟨n, m, hnm, he⟩ := ha
  exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨m, hnm, he⟩⟩


-- A torsion point has a finite doubling orbit, so its x-coordinate is a root
-- of one of countably many nonzero polynomials.
lemma torsion_countable : {P : (curve F).Point | IsOfFinAddOrder P}.Countable := by
  classical
  let C : Set F := {a : F | ∃ n m : ℕ, n < m ∧ a ^ (4^n) = a ^ (4^m)}
  have hC : C.Countable := countable_periodic_x
  haveI : Countable C := hC.to_subtype
  refine (Set.countable_iUnion fun a : C => (xx_fiber_finite a.1).countable).mono ?_
  intro P hP
  obtain ⟨d, hd, hPd⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hP
  have hg : ¬ Function.Injective (fun n : ℕ => (⟨2^n % d, Nat.mod_lt _ hd⟩ : Fin d)) :=
    fun h => (Finite.of_injective _ h : Finite ℕ).false
  obtain ⟨n, m, hnm, hne⟩ := Function.not_injective_iff.mp hg
  have he : (2^n : ℕ) • P = (2^m : ℕ) • P := by
    have helper (k : ℕ) : k • P = (k % d) • P := by
      calc
        k • P = (k % d + d * (k / d)) • P := by rw [Nat.mod_add_div]
        _ = (k % d) • P := by rw [add_nsmul, mul_comm d, mul_smul, hPd, nsmul_zero, add_zero]
    exact (helper (2^n)).trans ((congrArg (fun k : ℕ => k • P) (congrArg Fin.val hnm)).trans
      (helper (2^m)).symm)
  have he' : xx P ^ (4^n) = xx P ^ (4^m) := by simpa only [xx_pow] using congrArg xx he
  have hmem : xx P ∈ C := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨n, m, hlt, he'⟩
    · exact ⟨m, n, hgt, he'.symm⟩
  exact Set.mem_iUnion.mpr ⟨⟨xx P, hmem⟩, rfl⟩


open Cardinal in
lemma indep_points : ∃ p : ℕ → (curve big).Point, LinearIndependent ℤ p := by
  classical
  let G := (curve big).Point
  obtain ⟨s, hs, hli⟩ := exists_set_linearIndependent_of_isDomain ℤ G
  have hi : Infinite s := by
    by_contra! hfin
    letI : Finite s := hfin
    let U : Submodule ℤ G := Submodule.span ℤ s
    have hU : Module.rank ℤ U = Module.rank ℤ G := by
      have hv : Set.range (fun x : s => id x.1) = s := by simp
      have hv' := rank_span hli
      rw [hv, hs] at hv'
      exact hv'
    have hr := rank_quotient_add_rank_of_isDomain U
    rw [hU] at hr
    have hlt : Module.rank ℤ G < ℵ₀ := by
      rw [← hs]
      exact mk_lt_aleph0_iff.mpr hfin
    have hz : Module.rank ℤ (G ⧸ U) = 0 := by
      by_contra h
      exact hr.symm.not_lt (by simpa only [zero_add] using
        (add_lt_add_iff_of_right_lt_aleph0 hlt).2 (pos_iff_ne_zero.mpr h))
    have ht := Module.rank_eq_zero_iff_isTorsion.mp hz
    haveI : Countable U := by
      change Countable (Submodule.span ℤ s)
      rw [← Subtype.range_val (s := s)]
      infer_instance
    have target (x : G) : ∃ (m : ℤ) (u : U), m ≠ 0 ∧ m • x = (u : G) := by
      obtain ⟨m, hm⟩ := (ht (x := U.mkQ x))
      change (m : ℤ) • U.mkQ x = 0 at hm
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hm
      exact ⟨m, ⟨_, hm⟩, nonZeroDivisors.ne_zero m.2, rfl⟩
    have hc (m : ℤ) (u : U) : {x : G | m ≠ 0 ∧ m • x = (u : G)}.Countable := by
      let S : Set G := {x | m ≠ 0 ∧ m • x = (u : G)}
      by_cases hS : S.Nonempty
      · obtain ⟨y, hy⟩ := hS
        refine ((torsion_countable (F := big)).preimage
          (f := fun x : G => x - y) (sub_left_injective)).mono ?_
        intro x hx
        rw [Set.mem_setOf_eq] at hx
        apply isOfFinAddOrder_iff_zsmul_eq_zero.mpr
        exact ⟨m, hx.1, by rw [smul_sub, hx.2, hy.2, sub_self]⟩
      · simpa [S, Set.not_nonempty_iff_eq_empty.mp hS] using (Set.countable_empty : (∅ : Set G).Countable)
    have hG : (Set.univ : Set G).Countable := by
      refine (Set.countable_iUnion fun m : ℤ => Set.countable_iUnion (hc m)).mono ?_
      intro x _
      obtain ⟨m,u,hm,he⟩ := target x
      exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨u, hm, he⟩⟩
    exact (Set.not_countable_univ_iff.mpr points_uncountable) hG
  letI := hi
  exact ⟨fun n => (Infinite.natEmbedding s n : G), hli.comp _ (Infinite.natEmbedding s).injective⟩


open CoordinateRing in
lemma xy_max {x y : F} (h : (curve F).Nonsingular x y) :
    (XYIdeal (curve F) x (C y)).IsMaximal := by
  refine Ideal.Quotient.maximal_of_isField _ ?_
  have he : ((curve F).polynomial.eval (C y)).eval x = 0 := by
    rw [← evalEval]
    exact h.1
  exact (quotientXYIdealEquiv he).toRingEquiv.toMulEquiv.isField (Field.toIsField F)

open CoordinateRing in
lemma xy_ne {x y : F} (h : (curve F).Nonsingular x y) :
    XYIdeal (curve F) x (C ((curve F).negY x y)) ≠ XYIdeal (curve F) x (C y) := by
  intro he
  have hy : YClass (curve F) (C y) ∈ XYIdeal (curve F) x (C y) := Ideal.subset_span (by simp)
  have hn : YClass (curve F) (C ((curve F).negY x y)) ∈ XYIdeal (curve F) x (C y) := by
    rw [← he]
    exact Ideal.subset_span (by simp)
  have hd : YClass (curve F) (C ((curve F).negY x y)) - YClass (curve F) (C y) = 1 := by
    rw [YClass, YClass, ← map_sub, ← map_one (CoordinateRing.mk (curve F))]
    congr 1
    simp [negY, curve, neg_eq, map_sub]
  exact (xy_max h).ne_top ((Ideal.eq_top_iff_one _).mpr (hd ▸ Ideal.sub_mem _ hn hy))

open CoordinateRing in
lemma xy_of_prime_x {P : Ideal (A F)} [hP : P.IsPrime] {x : F}
    (hx : XClass (curve F) x ∈ P) {y : F} (hy : (curve F).Nonsingular x y) :
    P = XYIdeal (curve F) x (C y) ∨ P = XYIdeal (curve F) x (C ((curve F).negY x y)) := by
  have hprod : XYIdeal (curve F) x (C ((curve F).negY x y)) * XYIdeal (curve F) x (C y) ≤ P := by
    rw [XYIdeal_neg_mul hy, XIdeal, Ideal.span_singleton_le_iff_mem]
    exact hx
  rcases hP.mul_le.mp hprod with hl | hr
  · exact Or.inr ((xy_max ((nonsingular_neg ..).mpr hy)).eq_of_le hP.ne_top hl).symm
  · exact Or.inl ((xy_max hy).eq_of_le hP.ne_top hr).symm

open CoordinateRing in
lemma every_prime_point [IsAlgClosed F] {P : Ideal (A F)} [hP : P.IsPrime] (hbot : P ≠ ⊥) :
    ∃ x y, (curve F).Nonsingular x y ∧ P = XYIdeal (curve F) x (C y) := by
  letI : Module.Finite F[X] (A F) := Module.Finite.of_basis (CoordinateRing.basis (curve F))
  let Q := P.comap (algebraMap F[X] (A F))
  have hQ : Q ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot F[X] hbot
  have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨f, hf, he⟩ := (Ideal.isPrime_iff_of_isPrincipalIdealRing hQ).mp hQp
  have hdeg : f.degree ≠ 0 := by rw [IsAlgClosed.degree_eq_one_of_irreducible F hf.irreducible]; decide
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f hdeg
  have hxdvd : X - C x ∣ f := by simpa only [IsRoot.def.mp hx, C_0, sub_zero] using
    (X_sub_C_dvd_sub_C_eval (p := f) (a := x))
  have ha : Associated (X - C x) f :=
    (irreducible_X_sub_C x).associated_of_dvd hf.irreducible hxdvd
  have hxP : XClass (curve F) x ∈ P := by
    change X - C x ∈ Q
    rw [he, Ideal.mem_span_singleton]
    exact ha.dvd'
  obtain ⟨y, hy⟩ := exists_point x
  rcases xy_of_prime_x hxP hy with h | h
  · exact ⟨x, y, hy, h⟩
  · exact ⟨x, _, (nonsingular_neg ..).mpr hy, h⟩

open CoordinateRing in
-- A nonzero prime has an affine point and its negative above the same x-coordinate.
-- The negative point disappears in the local ring, leaving a principal maximal ideal.
lemma dedekind_A [IsAlgClosed F] : IsDedekindDomain (A F) := by
  letI : Module.Finite F[X] (A F) := Module.Finite.of_basis (CoordinateRing.basis (curve F))
  letI : IsNoetherianRing (A F) := IsNoetherianRing.of_finite F[X] (A F)
  letI : IsDedekindDomainDvr (A F) := by
    constructor
    intro P hbot hP
    let T := Localization.AtPrime P
    have hnf : ¬ IsField T := IsLocalization.AtPrime.not_isField (A F) hbot T
    apply ((IsDiscreteValuationRing.TFAE T hnf).out 4 0).mp
    obtain ⟨x, y, hy, hxy⟩ := every_prime_point hbot
    refine ⟨XClass (curve F) x |> algebraMap (A F) T, ?_⟩
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P T]
    have hnot : ¬ XYIdeal (curve F) x (C ((curve F).negY x y)) ≤ P := by
      intro h
      exact xy_ne hy ((xy_max ((nonsingular_neg ..).mpr hy)).eq_of_le hP.ne_top h |>.trans hxy)
    have htop := IsLocalization.AtPrime.map_eq_top_of_not_le (S := T) hnot
    have hproduct := congrArg (Ideal.map (algebraMap (A F) T)) (XYIdeal_neg_mul hy)
    rw [Ideal.map_mul, htop, Ideal.top_mul, XIdeal, Ideal.map_span, Set.image_singleton] at hproduct
    simpa only [← hxy] using hproduct
  infer_instance


-- A class killed by localization is generated by the classes of primes that meet
-- the denominator submonoid. Surviving primes preserve their ideal valuations.
section LocalizationKernel
open FractionalIdeal IsDedekindDomain
variable {B D : Type} [CommRing B] [IsDomain B] [IsDedekindDomain B]
  [CommRing D] [IsDomain D] [IsDedekindDomain D] [Algebra B D]
  {M : Submonoid B} [IsLocalization M D]

abbrev valHom (v : HeightOneSpectrum B) :
    (FractionalIdeal B⁰ (FractionRing B))ˣ →* Multiplicative ℤ where
  toFun I := Multiplicative.ofAdd (FractionalIdeal.count (FractionRing B) v I.val)
  map_one' := FractionalIdeal.count_one _ _
  map_mul' I J := FractionalIdeal.count_mul _ _ I.ne_zero J.ne_zero

abbrev primeUnit (v : HeightOneSpectrum B) : (FractionalIdeal B⁰ (FractionRing B))ˣ :=
  Units.mk0 _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)

def locPrime (hM : M ≤ B⁰) (v : HeightOneSpectrum B)
    (hv : Disjoint (M : Set B) (v.asIdeal : Set B)) : HeightOneSpectrum D :=
  ⟨v.asIdeal.map (algebraMap B D), IsLocalization.isPrime_of_isPrime_disjoint M D _ v.isPrime hv,
    (Ideal.map_eq_bot_iff_of_injective (IsLocalization.injective D hM)).not.mpr v.ne_bot⟩

variable (D) in
lemma loc_prime_count (hM : M ≤ B⁰) [Module.IsTorsionFree B D] (v w : HeightOneSpectrum B)
    (hv : Disjoint (M : Set B) (v.asIdeal : Set B)) :
    FractionalIdeal.count (FractionRing D) (locPrime hM v hv)
      (FractionalIdeal.extendedHom (FractionRing D) D (w.asIdeal : FractionalIdeal B⁰ (FractionRing B))) =
    if w = v then 1 else 0 := by
  classical
  rw [FractionalIdeal.extendedHom_coeIdeal_eq_map]
  by_cases hwv : w = v
  · subst w
    exact (FractionalIdeal.count_self _ _).trans (if_pos rfl).symm
  rw [if_neg hwv]
  by_cases hw : Disjoint (M : Set B) (w.asIdeal : Set B)
  · change FractionalIdeal.count (FractionRing D) (locPrime hM v hv)
        ((locPrime (D := D) hM w hw).asIdeal : FractionalIdeal D⁰ (FractionRing D)) = 0
    apply FractionalIdeal.count_maximal_coprime
    intro he
    apply hwv
    apply HeightOneSpectrum.ext
    have hh := congrArg (fun q : HeightOneSpectrum D => q.asIdeal.under B) he
    change (w.asIdeal.map (algebraMap B D)).under B =
      (v.asIdeal.map (algebraMap B D)).under B at hh
    rwa [IsLocalization.under_map_of_isPrime_disjoint M D w.isPrime hw,
      IsLocalization.under_map_of_isPrime_disjoint M D v.isPrime hv] at hh
  · obtain ⟨a, ham, haw⟩ := Set.not_disjoint_iff.mp hw
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ haw) (IsLocalization.map_units D ⟨a,ham⟩),
      FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]

lemma isUnitFactors (I : (FractionalIdeal B⁰ (FractionRing B))ˣ) :
    ∃ s : Finset (HeightOneSpectrum B), I = ∏ v ∈ s,
      primeUnit v ^ FractionalIdeal.count (FractionRing B) v I.val := by
  classical
  have hsF := FractionalIdeal.finite_factors I.val
  let s : Finset (HeightOneSpectrum B) := hsF.toFinset
  refine ⟨s, Units.ext ?_⟩
  have he : I.val = ∏ v ∈ s,
      (v.asIdeal : FractionalIdeal B⁰ (FractionRing B)) ^
        FractionalIdeal.count (FractionRing B) v I.val := by
    calc
      I.val = ∏ᶠ v : HeightOneSpectrum B, (v.asIdeal : FractionalIdeal B⁰ (FractionRing B)) ^
          FractionalIdeal.count (FractionRing B) v I.val :=
        (FractionalIdeal.finprod_heightOneSpectrum_factorization' (FractionRing B) I.ne_zero).symm
      _ = _ := by
        apply finprod_eq_prod_of_mulSupport_subset
        intro v hv
        apply hsF.mem_toFinset.mpr
        contrapose! hv
        have hz : FractionalIdeal.count (FractionRing B) v I.val = 0 := by simpa using hv
        simp [hz]
  change I.val = (Units.coeHom (FractionalIdeal B⁰ (FractionRing B))) (∏ v ∈ s,
    primeUnit v ^ FractionalIdeal.count (FractionRing B) v I.val)
  rw [map_prod]
  simpa only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0] using he

variable (D) in
lemma extUnit_eq_one_mem (hM : M ≤ B⁰) [Module.IsTorsionFree B D]
    (I : (FractionalIdeal B⁰ (FractionRing B))ˣ)
    (hI : Units.map (FractionalIdeal.extendedHom (FractionRing D) D).toMonoidHom I = 1)
    (H : Subgroup (ClassGroup B))
    (hH : ∀ v : HeightOneSpectrum B, ¬ Disjoint (M : Set B) (v.asIdeal : Set B) →
      ClassGroup.mk (FractionRing B) (primeUnit v) ∈ H) :
    ClassGroup.mk (FractionRing B) I ∈ H := by
  classical
  obtain ⟨s, hs⟩ := isUnitFactors I
  have hcount (v : HeightOneSpectrum B) (hv : v ∈ s)
      (hdis : Disjoint (M : Set B) (v.asIdeal : Set B)) :
      FractionalIdeal.count (FractionRing B) v I.val = 0 := by
    let f : (FractionalIdeal B⁰ (FractionRing B))ˣ →* (FractionalIdeal D⁰ (FractionRing D))ˣ :=
      Units.map (FractionalIdeal.extendedHom (FractionRing D) D).toMonoidHom
    let g := (valHom (locPrime (D := D) hM v hdis)).comp f
    have hh : (∏ w ∈ s, g (primeUnit w) ^ FractionalIdeal.count (FractionRing B) w I.val) = 1 := by
      rw [← map_one g]
      calc
        _ = g (∏ w ∈ s, primeUnit w ^ FractionalIdeal.count (FractionRing B) w I.val) := by
          simp only [map_prod, map_zpow]
        _ = g I := congrArg g hs.symm
        _ = g 1 := by
          change valHom (locPrime (D := D) hM v hdis) (f I) = _
          rw [show f I = 1 from hI]
          simp [g]
    have hsum := congrArg Multiplicative.toAdd hh
    simp only [toAdd_prod, toAdd_zpow, toAdd_one, zsmul_eq_mul] at hsum
    change (∑ w ∈ s, FractionalIdeal.count (FractionRing B) w I.val *
      FractionalIdeal.count (FractionRing D) (locPrime hM v hdis)
        (FractionalIdeal.extendedHom (FractionRing D) D
          ((w.asIdeal : FractionalIdeal B⁰ (FractionRing B))))) = 0 at hsum
    simp_rw [loc_prime_count D hM _ _ hdis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', if_pos hv] at hsum
    exact hsum
  have hprod := congrArg (ClassGroup.mk (FractionRing B)) hs
  rw [map_prod] at hprod
  rw [hprod]
  apply H.prod_mem
  intro v hv
  rw [map_zpow]
  by_cases hdis : Disjoint (M : Set B) (v.asIdeal : Set B)
  · rw [hcount v hv hdis, zpow_zero]
    exact H.one_mem
  · exact H.zpow_mem (hH v hdis) _

variable (D) in
lemma loc_ker_mem (hM : M ≤ B⁰) [Module.IsTorsionFree B D]
    (c : ClassGroup B) (hc : ClassGroup.extendedHom B D c = 1)
    (H : Subgroup (ClassGroup B))
    (hH : ∀ v : HeightOneSpectrum B, ¬ Disjoint (M : Set B) (v.asIdeal : Set B) →
      ClassGroup.mk (FractionRing B) (primeUnit v) ∈ H) : c ∈ H := by
  classical
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [ClassGroup.extendedHom_mk0, ClassGroup.mk0_eq_one_iff] at hc
  obtain ⟨d, hd⟩ := hc.principal
  change Ideal.map (algebraMap B D) I.val = Ideal.span {d} at hd
  symm at hd
  obtain ⟨a, b, hab⟩ := IsLocalization.exists_mk'_eq M d
  have eq_a : d * algebraMap B D b = algebraMap B D a := by
    rw [← hab, IsLocalization.mk'_spec]
  have hunit := IsLocalization.map_units D b
  have hd0 : d ≠ 0 := by
    intro hz
    exact (nonZeroDivisors.ne_zero (ClassGroup.extendedIdeal B D I).2) (by
      change Ideal.map (algebraMap B D) I.val = _
      rw [← hd, hz, Ideal.span_singleton_zero, Ideal.zero_eq_bot])
  have ha : a ≠ 0 := by
    intro he
    rw [he, map_zero] at eq_a
    exact (mul_ne_zero hd0 hunit.ne_zero) eq_a
  let J : (Ideal B)⁰ := ⟨Ideal.span {a}, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa using ha)⟩
  have hj : Ideal.map (algebraMap B D) I.val = Ideal.map (algebraMap B D) J.val := by
    rw [← hd]
    change Ideal.span {d} = Ideal.map (algebraMap B D) (Ideal.span {a})
    rw [Ideal.map_span, Set.image_singleton, ← eq_a, ← Ideal.span_singleton_mul_span_singleton,
      (Ideal.span_singleton_eq_top.mpr hunit), Ideal.mul_top]
  let U := FractionalIdeal.mk0 (FractionRing B) I
  let V := FractionalIdeal.mk0 (FractionRing B) J
  have hV : ClassGroup.mk (FractionRing B) V = 1 :=
    (ClassGroup.mk_mk0 ..).trans ((ClassGroup.mk0_eq_one_iff J.2).mpr ⟨a,rfl⟩)
  have hExt :
      Units.map (FractionalIdeal.extendedHom (FractionRing D) D).toMonoidHom (U * V⁻¹) = 1 := by
    rw [map_mul, map_inv, mul_inv_eq_one]
    apply Units.ext
    simpa [U, V, FractionalIdeal.extendedHom_coeIdeal_eq_map] using
      congrArg (fun j : Ideal D => (j : FractionalIdeal D⁰ (FractionRing D))) hj
  have h := extUnit_eq_one_mem D hM _ hExt H hH
  rwa [map_mul, map_inv, hV, inv_one, mul_one, ClassGroup.mk_mk0] at h

end LocalizationKernel


section Frobenius
variable {D : Type} [CommRing D] [IsDomain D] [IsDedekindDomain D] [CharP D 2]

lemma frob_ideal_le (I : Ideal D) : I.map (frobenius D 2) ≤ I ^ 2 := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  change x ^ 2 ∈ I ^ 2
  rw [sq, sq]
  exact Ideal.mul_mem_mul hx hx

set_option maxHeartbeats 1000000 in
-- The map of an ideal along Frobenius is its square. Pair the ideal with an
-- integral representative of the inverse class and cancel its square.
lemma frob_ideal_eq (I : (Ideal D)⁰) :
    I.val.map (frobenius D 2) = I.val ^ 2 := by
  obtain ⟨J,hJ⟩ := ClassGroup.mk0_surjective (ClassGroup.mk0 I)⁻¹
  have hIJ : ClassGroup.mk0 (I * J) = 1 := by rw [map_mul, hJ, mul_inv_cancel]
  obtain ⟨a, ha⟩ := ((ClassGroup.mk0_eq_one_iff (I * J).2).mp hIJ).principal
  change I.val * J.val = Ideal.span {a} at ha
  have h1 : I.val.map (frobenius D 2) * J.val.map (frobenius D 2) = I.val ^ 2 * J.val ^ 2 := by
    rw [← Ideal.map_mul, ← mul_pow, ha, Ideal.map_span, Set.image_singleton]
    change Ideal.span {a ^ 2} = Ideal.span {a} ^ 2
    simp only [pow_two, Ideal.span_singleton_mul_span_singleton]
  have h2 : I.val ^ 2 * J.val ^ 2 ≤ I.val.map (frobenius D 2) * J.val ^ 2 := by
    rw [← h1]
    exact Ideal.mul_mono_right (frob_ideal_le J.val)
  have h3 : (↑(I.val ^ 2) : FractionalIdeal D⁰ (FractionRing D)) *
      ↑(J.val ^ 2) ≤ ↑(I.val.map (frobenius D 2)) * ↑(J.val ^ 2) := by
    rw [← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul]
    exact (FractionalIdeal.coeIdeal_le_coeIdeal (FractionRing D)).mpr h2
  have hJ0 : (↑(J.val ^ 2) : FractionalIdeal D⁰ (FractionRing D)) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (pow_ne_zero _ (nonZeroDivisors.ne_zero J.2))
  have hp : 0 < (↑(J.val ^ 2) : FractionalIdeal D⁰ (FractionRing D)) := by
    rw [← FractionalIdeal.bot_eq_zero]; exact bot_lt_iff_ne_bot.mpr (by simpa [FractionalIdeal.bot_eq_zero] using hJ0)
  have h4 := (mul_le_mul_iff_left₀ hp).mp h3
  exact le_antisymm (frob_ideal_le I.val) ((FractionalIdeal.coeIdeal_le_coeIdeal (FractionRing D)).mp h4)


lemma map_principal_class {E : Type} [CommRing E] [IsDomain E] [Algebra D E]
    [Module.IsTorsionFree D E] (I : (Ideal D)⁰)
    (hI : (I.val.map (algebraMap D E)).IsPrincipal) :
    ClassGroup.extendedHom D E (ClassGroup.mk0 I) = 1 := by
  rw [ClassGroup.extendedHom_mk0', ClassGroup.mk_eq_one_iff]
  change ((FractionalIdeal.extendedHom (FractionRing E) E
    ((I.val : Ideal D) : FractionalIdeal D⁰ (FractionRing D))) :
    Submodule E (FractionRing E)).IsPrincipal
  rwa [FractionalIdeal.extendedHom_coeIdeal_eq_map, FractionalIdeal.coe_coeIdeal,
    IsFractionRing.coeSubmodule_isPrincipal]


lemma killed_by_frobenius_factor {E : Type} [CommRing E] [IsDomain E] [Algebra D E]
    [Module.IsTorsionFree D E] (r : D →+* E)
    (hcomp : r.comp (frobenius D 2) = algebraMap D E)
    (c : ClassGroup D) (hc : c ^ 2 = 1) : ClassGroup.extendedHom D E c = 1 := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  apply map_principal_class I
  let J : (Ideal D)⁰ := I ^ 2
  have hJ : ClassGroup.mk0 J = 1 := (map_pow ClassGroup.mk0 I 2).trans hc
  have hprin : J.val.IsPrincipal := (ClassGroup.mk0_eq_one_iff J.2).mp hJ
  rw [← hcomp, ← Ideal.map_map, frob_ideal_eq I]
  exact hprin.map_ringHom r

def FrobeniusCodomain (K : Type) := K

noncomputable instance {K : Type} [Field K] : Field (FrobeniusCodomain K) := inferInstanceAs (Field K)

def upFrob (K : Type) [Field K] : K ≃+* FrobeniusCodomain K := RingEquiv.refl K

set_option maxHeartbeats 1600000 in
open Module in
lemma frob_contradiction (F : Type) [Field F] [CharP F 2] [PerfectRing F 2]
    [Algebra F (FractionRing D)] [Algebra.EssFiniteType F (FractionRing D)]
    (H : ∀ (L : Type) [Field L] [Algebra (FractionRing D) L] [Algebra D L]
      [IsScalarTower D (FractionRing D) L] [Module.Finite (FractionRing D) L]
      [Module.IsTorsionFree D (integralClosure D L)],
      Finite (MonoidHom.ker (ClassGroup.extendedHom D (integralClosure D L))))
    (c : ℕ → ClassGroup D) (hc : Function.Injective c) (hc₂ : ∀ i, c i ^ 2 = 1) :
    False := by
  classical
  let K := FractionRing D
  let L := FrobeniusCodomain K
  letI : CharP K 2 := IsFractionRing.charP_of_isFractionRing D 2
  let up : K ≃+* L := upFrob K
  let f := up.toRingHom.comp (frobenius K 2)
  letI : Algebra K L := f.toAlgebra
  letI : Algebra D L := (f.comp (algebraMap D K)).toAlgebra
  letI : IsScalarTower D K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hf (x : L) : (algebraMap K L) (up.symm x) = x ^ 2 := by
    change up ((up.symm x) ^ 2) = x ^ 2
    rw [map_pow, up.apply_symm_apply]
  haveI : Algebra.IsIntegral K L := ⟨fun x => .of_pow (by decide : 0 < 2) (hf x ▸ isIntegral_algebraMap)⟩
  haveI : Algebra.IsAlgebraic K L := Algebra.isAlgebraic_iff_isIntegral.mpr inferInstance
  let j : F →+* K := (algebraMap F K).comp (frobeniusEquiv F 2).symm.toRingHom
  have hj : f.comp j = up.toRingHom.comp (algebraMap F K) := by
    ext x
    change up ((algebraMap F K ((frobeniusEquiv F 2).symm x)) ^ 2) = up (algebraMap F K x)
    rw [← map_pow, frobeniusEquiv_symm_pow_p]
  have hfType : f.EssFiniteType := by
    apply RingHom.EssFiniteType.of_comp j
    rw [hj]
    apply RingHom.EssFiniteType.comp (RingHom.essFiniteType_algebraMap.mpr inferInstance)
    exact (RingHom.FiniteType.of_surjective _ up.surjective).essFiniteType
  haveI : Algebra.EssFiniteType K L := hfType
  haveI : Module.Finite K L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let E := integralClosure D L
  haveI : Module.IsTorsionFree D E := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (fun a b h => IsFractionRing.injective D K ((algebraMap K L).injective (congrArg Subtype.val h)))
  let g := up.toRingHom.comp (algebraMap D K)
  have hi (d : D) : IsIntegral D (g d) := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [← hf]
    exact isIntegral_algebraMap
  let r : D →+* E :=
    { toFun := fun d => ⟨g d, hi d⟩
      map_zero' := Subtype.ext (map_zero g)
      map_one' := Subtype.ext (map_one g)
      map_add' := fun a b => Subtype.ext (map_add g a b)
      map_mul' := fun a b => Subtype.ext (map_mul g a b) }
  have hcomp : r.comp (frobenius D 2) = algebraMap D E := by
    apply RingHom.ext
    intro d
    apply Subtype.ext
    change up (algebraMap D K (d ^ 2)) = up (algebraMap D K d ^ 2)
    rw [map_pow]
  have hext (i : ℕ) : ClassGroup.extendedHom D E (c i) = 1 :=
    killed_by_frobenius_factor r hcomp (c i) (hc₂ i)
  haveI : Finite (MonoidHom.ker (ClassGroup.extendedHom D E)) := H L
  exact (Finite.of_injective
    (fun i : ℕ => (⟨c i, hext i⟩ : MonoidHom.ker (ClassGroup.extendedHom D E)))
    (fun i j h => hc (congrArg Subtype.val h)) : Finite ℕ).false

end Frobenius


open CoordinateRing in
lemma xy_ne_bot {x y : F} : XYIdeal (curve F) x (C y) ≠ ⊥ := by
  intro hz
  have hx : XClass (curve F) x ∈ XYIdeal (curve F) x (C y) := Ideal.subset_span (by simp)
  exact XClass_ne_zero x (by simpa [hz] using hx)

open CoordinateRing in
lemma xy_mk0 [IsDedekindDomain (A F)] {x y : F} (h : (curve F).Nonsingular x y) :
    (Point.toClass (Point.some x y h)).toMul =
      ClassGroup.mk0 ⟨XYIdeal (curve F) x (C y), mem_nonZeroDivisors_iff_ne_zero.mpr xy_ne_bot⟩ := by
  rw [Point.toClass_some, ← ClassGroup.mk_mk0 (FractionRing (A F))]
  change ClassGroup.mk (FractionRing (A F)) (XYIdeal' h) = _
  exact congrArg (ClassGroup.mk (FractionRing (A F))) (Units.ext rfl)

open CoordinateRing IsDedekindDomain in
lemma xy_prime_class [IsDedekindDomain (A F)] {x y : F} (h : (curve F).Nonsingular x y)
    (v : HeightOneSpectrum (A F)) (hv : v.asIdeal = XYIdeal (curve F) x (C y)) :
    ClassGroup.mk (FractionRing (A F)) (primeUnit v) = (Point.toClass (Point.some x y h)).toMul := by
  rw [Point.toClass_some]
  change ClassGroup.mk (FractionRing (A F)) (primeUnit v) =
    ClassGroup.mk (FractionRing (A F)) (XYIdeal' h)
  apply congrArg (ClassGroup.mk (FractionRing (A F)))
  apply Units.ext
  simpa only [primeUnit, Units.val_mk0, XYIdeal'_eq, hv]

lemma affine_of_ne_zero {P : (curve F).Point} (h : P ≠ 0) :
    ∃ (x y : F) (hn : (curve F).Nonsingular x y), P = Point.some x y hn := by
  cases P with
  | zero => exact (h rfl).elim
  | some x y hn => exact ⟨x,y,hn,rfl⟩

set_option maxHeartbeats 1800000 in
open CoordinateRing IsDedekindDomain in
lemma infinite_cap :
    ¬ ∀ (D : Type) [CommRing D] [IsDomain D] [IsDedekindDomain D]
        (K : Type) [Field K] [Algebra D K] [IsFractionRing D K]
        (L : Type) [Field L] [Algebra K L] [Algebra D L]
        [IsScalarTower D K L] [Module.Finite K L]
        [Module.IsTorsionFree D (integralClosure D L)],
        Finite (MonoidHom.ker (ClassGroup.extendedHom D (integralClosure D L))) := by
  classical
  intro Hfin
  let B := A big
  letI : IsDedekindDomain B := dedekind_A
  obtain ⟨p, hp⟩ := indep_points
  have hpn (i : ℕ) : (2 : ℕ) • p i ≠ 0 := by
    intro h
    have q : (2 : ℤ) • p i = (0 : ℤ) • p i := by
      simpa only [two_nsmul, two_zsmul, zero_zsmul] using h
    exact (by decide : (2 : ℤ) ≠ 0) (hp.smul_left_injective i q)
  choose x y hxy heq using fun i => affine_of_ne_zero (hpn i)
  -- Invert precisely the x-coordinate factors of the doubled points.
  let M : Submonoid B := Submonoid.closure (Set.range fun i => XClass (curve big) (x i))
  have hM : M ≤ B⁰ :=
    Submonoid.closure_le.mpr (by rintro a ⟨i,rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (XClass_ne_zero _))
  let D := Localization M
  letI : IsDomain D := IsLocalization.isDomain_of_le_nonZeroDivisors D hM
  letI : IsDedekindDomain D := IsLocalization.isDedekindDomain B hM D
  letI : Module.IsTorsionFree B D :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (IsLocalization.injective D hM)
  letI : CharP B 2 := charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective big B) 2
  letI : CharP D 2 := charP_of_injective_algebraMap (IsLocalization.injective D hM) 2
  let t : (curve big).Point →+ Additive (ClassGroup B) := Point.toClass
  let e := ClassGroup.extendedHom B D
  let f := Finsupp.linearCombination ℤ p
  let g : (ℕ →₀ ℤ) →+ Additive (ClassGroup B) :=
    t.comp (((2 : ℤ) • f).toAddMonoidHom)
  let J : Subgroup (ClassGroup B) := AddSubgroup.toSubgroup' g.range
  have hj (i : ℕ) : (t ((2 : ℕ) • p i)).toMul ∈ J := by
    change ∃ a : ℕ →₀ ℤ, g a = t ((2 : ℕ) • p i)
    refine ⟨Finsupp.single i 1, ?_⟩
    simp [g, f, two_smul]
  have hJ (v : HeightOneSpectrum B) (hv : ¬Disjoint (M : Set B) (v.asIdeal : Set B)) :
      ClassGroup.mk (FractionRing B) (primeUnit v) ∈ J := by
    obtain ⟨a, ha, hav⟩ := Set.not_disjoint_iff.mp hv
    have hgen : ∃ i, XClass (curve big) (x i) ∈ v.asIdeal := by
      by_contra! hn
      have hle : M ≤ v.asIdeal.primeCompl := Submonoid.closure_le.mpr (by rintro z ⟨i,rfl⟩; exact hn i)
      exact (hle ha) hav
    obtain ⟨i, hi⟩ := hgen
    rcases xy_of_prime_x hi (hxy i) with hvxy | hvneg
    · rw [xy_prime_class (hxy i) v hvxy, ← heq]
      exact hj i
    · rw [xy_prime_class ((nonsingular_neg ..).mpr (hxy i)) v hvneg,
        ← Point.neg_some (hxy i), ← heq, map_neg, toMul_neg]
      exact J.inv_mem (hj i)
  have hsq (i : ℕ) : (e (t (p i)).toMul) ^ 2 = 1 := by
    rw [← map_pow, ← toMul_nsmul, ← map_nsmul t, heq]
    change e (Point.toClass (Point.some (x i) (y i) (hxy i))).toMul = 1
    rw [xy_mk0, ClassGroup.extendedHom_mk0, ClassGroup.mk0_eq_one_iff]
    have hm : XClass (curve big) (x i) ∈ M := Submonoid.subset_closure (Set.mem_range_self i)
    have hi : XClass (curve big) (x i) ∈ XYIdeal (curve big) (x i) (C (y i)) := Ideal.subset_span (by simp)
    have htop := Ideal.eq_top_of_isUnit_mem _
      (Ideal.mem_map_of_mem (algebraMap B D) hi) (IsLocalization.map_units D ⟨_, hm⟩)
    change ((XYIdeal (curve big) (x i) (C (y i))).map (algebraMap B D)).IsPrincipal
    rw [htop]
    infer_instance
  -- An equality would express the difference of two independent generators
  -- as a combination with all coefficients even.
  have hinj : Function.Injective (fun i : ℕ => e (t (p i)).toMul) := by
    intro i j he
    change e (t (p i)).toMul = e (t (p j)).toMul at he
    by_contra hn
    have h1 : e ((t (p i - p j)).toMul) = 1 := by rw [map_sub, toMul_sub, _root_.map_div, he, div_self']
    have h2 := loc_ker_mem D hM _ h1 J hJ
    change ∃ a : ℕ →₀ ℤ, g a = t (p i - p j) at h2
    obtain ⟨a, ha⟩ := h2
    have h3 : (2 : ℤ) • f a = p i - p j := Point.toClass_injective ha
    have h4 : (2 : ℤ) • a = Finsupp.single i 1 - Finsupp.single j 1 :=
      hp (by simpa [f, Finsupp.linearCombination_single] using h3)
    have h5 := congrArg (fun w : ℕ →₀ ℤ => w i) h4
    simp [Finsupp.smul_apply, Finsupp.single_apply, Ne.symm hn] at h5
    omega
  letI : Module.Finite big[X] B := Module.Finite.of_basis (CoordinateRing.basis (curve big))
  letI : Algebra.FiniteType big B := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType big big[X]) (inferInstance : Algebra.FiniteType big[X] B)
  letI : Algebra.EssFiniteType big D := inferInstance
  letI : Algebra.EssFiniteType D (FractionRing D) :=
    Algebra.EssFiniteType.of_isLocalization (FractionRing D) D⁰
  letI : Algebra.EssFiniteType big (FractionRing D) := Algebra.EssFiniteType.comp big D (FractionRing D)
  exact frob_contradiction big (Hfin D (FractionRing D)) _ hinj hsq

end
end OMA.X_mo_241808

theorem OMA.solution : type_of% @OMA.S_mo_241808.main := by
  exact OMA.X_mo_241808.infinite_cap
