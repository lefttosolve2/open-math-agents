import OMAStatements.S_mo_314346

namespace OMA.S_mo_314346

open scoped TensorProduct

universe u

namespace FieldWorld

theorem access_refl (F : FieldWorld.{u}) : access F F :=
  ⟨RingHom.id F.carrier⟩

theorem access_trans {F G H : FieldWorld.{u}}
    (hFG : access F G) (hGH : access G H) : access F H := by
  obtain ⟨f⟩ := hFG
  obtain ⟨g⟩ := hGH
  exact ⟨g.comp f⟩

/-- An accessible field contains a subfield isomorphic to the source. -/
theorem access_iff_subfield (F G : FieldWorld.{u}) :
    access F G ↔ ∃ S : Subfield G.carrier, Nonempty (F.carrier ≃+* S) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.fieldRange, ⟨f.rangeRestrictFieldEquiv⟩⟩
  · rintro ⟨S, ⟨f⟩⟩
    exact ⟨S.subtype.comp f.toRingHom⟩

/-- Two fields accessible from a common base are accessible to a common field. -/
theorem access_directed {F G H : FieldWorld.{u}}
    (hFG : access F G) (hFH : access F H) :
    ∃ J : FieldWorld.{u}, access G J ∧ access H J := by
  obtain ⟨f⟩ := hFG
  obtain ⟨g⟩ := hFH
  letI : Algebra F.carrier G.carrier := f.toAlgebra
  letI : Algebra F.carrier H.carrier := g.toAlgebra
  let T := G.carrier ⊗[F.carrier] H.carrier
  letI : Nontrivial T :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain
      F.carrier G.carrier H.carrier f.injective g.injective
  obtain ⟨I, hI, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal T) bot_ne_top
  letI : I.IsMaximal := hI
  letI : Field (T ⧸ I) := Ideal.Quotient.field I
  let left : G.carrier →+* T := Algebra.TensorProduct.includeLeftRingHom (R := F.carrier)
  let right : H.carrier →ₐ[F.carrier] T := Algebra.TensorProduct.includeRight
  exact ⟨of (T ⧸ I), ⟨(Ideal.Quotient.mk I).comp left⟩,
    ⟨(Ideal.Quotient.mk I).comp right.toRingHom⟩⟩

end FieldWorld

end OMA.S_mo_314346

namespace Mo314346

open Polynomial

universe u v

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- A root of a monic prime binomial is integral over the base field. -/
theorem primeRoot_isIntegral {p : ℕ} (hp : p.Prime) {a : K} {x : L}
    (hx : x ^ p = algebraMap K L a) : IsIntegral K x := by
  refine ⟨(X : K[X]) ^ p - C a, monic_X_pow_sub_C a hp.ne_zero, ?_⟩
  simp [hx]

/-- The minimal polynomial of a newly adjoined prime root is its binomial. -/
theorem minpoly_primeRoot {p : ℕ} (hp : p.Prime) {a : K} {x : L}
    (ha : ∀ y : K, y ^ p ≠ a) (hx : x ^ p = algebraMap K L a) :
    minpoly K x = (X : K[X]) ^ p - C a := by
  symm
  apply minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp ha)
  · simp [hx]
  · exact monic_X_pow_sub_C a hp.ne_zero

/-- Adjoining a prime root absent from the base field has degree that prime. -/
theorem finrank_adjoin_primeRoot {p : ℕ} (hp : p.Prime) {a : K} {x : L}
    (ha : ∀ y : K, y ^ p ≠ a) (hx : x ^ p = algebraMap K L a) :
    Module.finrank K ↥(IntermediateField.adjoin K ({x} : Set L)) = p := by
  rw [IntermediateField.adjoin.finrank (primeRoot_isIntegral hp hx),
    minpoly_primeRoot hp ha hx, natDegree_X_pow_sub_C]

/-- An extension that introduces a previously absent prime root has degree divisible by
that prime. -/
theorem primeRoot_dvd_finrank {p : ℕ} (hp : p.Prime) {a : K} {x : L}
    (ha : ∀ y : K, y ^ p ≠ a) (hx : x ^ p = algebraMap K L a) :
    p ∣ Module.finrank K L := by
  have h := minpoly.degree_dvd (primeRoot_isIntegral hp hx)
  rwa [minpoly_primeRoot hp ha hx, natDegree_X_pow_sub_C] at h

/-- A prime adjunction does not introduce a previously absent root of another prime
degree. -/
theorem primeRoot_absent_after_adjoin_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {a b : K} {x : L} (ha : ∀ y : K, y ^ p ≠ a)
    (hb : ∀ y : K, y ^ q ≠ b) (hx : x ^ p = algebraMap K L a) :
    ∀ y : ↥(IntermediateField.adjoin K ({x} : Set L)),
      y ^ q ≠ algebraMap K ↥(IntermediateField.adjoin K ({x} : Set L)) b := by
  intro y hy
  have h := primeRoot_dvd_finrank hq hb hy
  rw [finrank_adjoin_primeRoot hp ha hx] at h
  exact hpq ((hp.dvd_iff_eq hq.ne_one).mp h)

end Mo314346

namespace MO314346

variable {K : Type*} [Field K]

theorem rationalVariableTranscendental : Transcendental K (RatFunc.X : RatFunc K) :=
  RatFunc.transcendental_X

private theorem rationalFunctionDegreePow {x : RatFunc K} (hx : x ≠ 0) (q : ℕ) :
    RatFunc.intDegree (x ^ q) = (q : ℤ) * RatFunc.intDegree x := by
  induction q with
  | zero => simp [RatFunc.intDegree_one]
  | succ q ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hx) hx, ih,
      Nat.cast_succ, add_mul, one_mul]

theorem rationalVariableNotPower {q : ℕ} (hq : q ≠ 1) :
    ¬ ∃ x : RatFunc K, x ^ q = RatFunc.X := by
  rintro ⟨x, hx⟩
  have hx0 : x ≠ 0 := by
    intro h
    by_cases hq0 : q = 0
    · have hdegree := congrArg RatFunc.intDegree hx
      simpa [hq0, RatFunc.intDegree_one, RatFunc.intDegree_X] using hdegree
    · exact RatFunc.X_ne_zero (by simpa [h, zero_pow hq0] using hx.symm)
  have hdegree := congrArg RatFunc.intDegree hx
  rw [rationalFunctionDegreePow hx0, RatFunc.intDegree_X] at hdegree
  have habs : q * (RatFunc.intDegree x).natAbs = 1 := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hdegree
  exact hq (Nat.eq_one_of_dvd_one ⟨_, habs.symm⟩)

theorem rationalVariableNotPrimePower {q : ℕ} (hq : q.Prime) :
    ¬ ∃ x : RatFunc K, x ^ q = RatFunc.X :=
  rationalVariableNotPower (ne_of_gt hq.one_lt)

theorem constantPowerRootDescends (a : K) (q : ℕ)
    (h : ∃ x : RatFunc K, x ^ q = algebraMap K (RatFunc K) a) :
    ∃ x : K, x ^ q = a := by
  obtain ⟨x, hx⟩ := h
  let polynomialMap := algebraMap (Polynomial K) (RatFunc K)
  have hdenom : (polynomialMap x.denom) ^ q ≠ 0 :=
    pow_ne_zero _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x))
  have hfrac : ((polynomialMap x.num) ^ q) / ((polynomialMap x.denom) ^ q) =
      algebraMap K (RatFunc K) a := by
    simpa only [← div_pow, polynomialMap, RatFunc.num_div_denom] using hx
  have hcross : x.num ^ q = Polynomial.C a * x.denom ^ q := by
    apply RatFunc.algebraMap_injective K
    change polynomialMap (x.num ^ q) = polynomialMap (Polynomial.C a * x.denom ^ q)
    simpa only [map_pow, map_mul, polynomialMap, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C] using (div_eq_iff hdenom).mp hfrac
  refine ⟨x.num.leadingCoeff, ?_⟩
  simpa [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow,
    (RatFunc.monic_denom x).leadingCoeff] using congrArg Polynomial.leadingCoeff hcross

theorem constantPowerRootIff (a : K) (q : ℕ) :
    (∃ x : RatFunc K, x ^ q = algebraMap K (RatFunc K) a) ↔ ∃ x : K, x ^ q = a := by
  refine ⟨constantPowerRootDescends a q, ?_⟩
  rintro ⟨x, hx⟩
  exact ⟨algebraMap K (RatFunc K) x, by rw [← map_pow, hx]⟩

end MO314346

namespace OMA.Mo314346

theorem exists_maximal_avoiding
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (initial : IntermediateField K L) (forbidden : Set L)
    (hInitial : Disjoint (initial : Set L) forbidden) :
    ∃ M : IntermediateField K L, initial ≤ M ∧
      Maximal (fun E : IntermediateField K L => Disjoint (E : Set L) forbidden) M := by
  classical
  let allowed : Set (IntermediateField K L) :=
    {E | Disjoint (E : Set L) forbidden}
  refine zorn_le_nonempty₀ allowed ?_ initial hInitial
  intro chain hAllowed hChain seed hSeed
  refine ⟨sSup chain, ?_, fun E hE => le_sSup hE⟩
  change Disjoint ((sSup chain : IntermediateField K L) : Set L) forbidden
  rw [Set.disjoint_left]
  intro x hx hForbidden
  have hCompact : IsCompactElement (IntermediateField.adjoin K {x} :
      IntermediateField K L) := IntermediateField.adjoin_simple_isCompactElement x
  have hBelow : IntermediateField.adjoin K ({x} : Set L) ≤ sSup chain :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
  obtain ⟨E, hE, hxE⟩ :=
    (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le
      (α := IntermediateField K L) (IntermediateField.adjoin K ({x} : Set L))).mp hCompact chain
      ⟨seed, hSeed⟩ hChain.directedOn hBelow
  have hDisjoint : Disjoint (E : Set L) forbidden := hAllowed hE
  exact Set.disjoint_left.mp hDisjoint
    (hxE (IntermediateField.subset_adjoin K {x} (Set.mem_singleton x))) hForbidden

end OMA.Mo314346

namespace OMA.Mo314346

theorem radical_closure_avoiding {K : Type*} [Field K]
    (requested : Set ℕ) (absent : Set (ℕ × K))
    (hRequested : ∀ p ∈ requested, Nat.Prime p)
    (hAbsent : ∀ e ∈ absent, Nat.Prime e.1 ∧ e.1 ∉ requested ∧
      ∀ x : K, x ^ e.1 ≠ e.2) :
    ∃ M : IntermediateField K (AlgebraicClosure K),
      (∀ p ∈ requested, Function.Surjective fun x : M => x ^ p) ∧
      (∀ e ∈ absent, ∀ x : M, x ^ e.1 ≠ algebraMap K M e.2) := by
  classical
  let L := AlgebraicClosure K
  let forbidden : Set L := {z | ∃ e ∈ absent, z ^ e.1 = algebraMap K L e.2}
  have hBase : Disjoint ((⊥ : IntermediateField K L) : Set L) forbidden := by
    rw [Set.disjoint_left]
    intro x hx hbad
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hx
    obtain ⟨e, he, heq⟩ := hbad
    exact (hAbsent e he).2.2 a ((algebraMap K L).injective (by simpa only [map_pow] using heq))
  obtain ⟨M, _, hM⟩ := exists_maximal_avoiding (⊥ : IntermediateField K L) forbidden hBase
  refine ⟨M, ?_, ?_⟩
  · intro p hp a
    by_contra! hNoRoot
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M L a) (hRequested p hp).pos
    let P := IntermediateField.adjoin M ({x} : Set L)
    let N := P.restrictScalars K
    have hMN : M ≤ N := by
      intro z hz
      exact P.algebraMap_mem ⟨z, hz⟩
    have hN : Disjoint (N : Set L) forbidden := by
      rw [Set.disjoint_left]
      intro y hy hbad
      obtain ⟨e, he, hey⟩ := hbad
      have hNoForbidden : ∀ u : M, u ^ e.1 ≠ algebraMap K M e.2 := by
        intro u hu
        apply Set.disjoint_left.mp hM.1 u.property
        refine ⟨e, he, ?_⟩
        simpa using congrArg (algebraMap M L) hu
      have hDifferent : p ≠ e.1 := fun h => (hAbsent e he).2.1 (h ▸ hp)
      have hy' : y ∈ P := hy
      exact _root_.Mo314346.primeRoot_absent_after_adjoin_of_ne (hRequested p hp)
        (hAbsent e he).1 hDifferent hNoRoot hNoForbidden hx ⟨y, hy'⟩
        (by
          apply Subtype.ext
          simpa only [IntermediateField.coe_pow, IntermediateField.coe_algebraMap_apply,
            IsScalarTower.algebraMap_apply K M L] using hey)
    have hNM : N ≤ M := hM.2 hN hMN
    have hxM : x ∈ M :=
      hNM (show x ∈ P from IntermediateField.subset_adjoin M {x} (Set.mem_singleton x))
    exact hNoRoot ⟨x, hxM⟩ (Subtype.ext (by simpa using hx))
  · intro e he x hx
    apply Set.disjoint_left.mp hM.1 x.property
    refine ⟨e, he, ?_⟩
    simpa using congrArg (algebraMap M L) hx

end OMA.Mo314346

namespace OMA.S_mo_314346

open OMA.Mo314346

universe u

theorem two_not_prime_power {p : ℕ} (hp : p.Prime) :
    ∀ x : ℚ, x ^ p ≠ 2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro x hx
  have h := congrArg (padicValRat 2) hx
  rw [padicValRat.pow, show padicValRat 2 (2 : ℚ) = 1 from padicValRat.self (by decide)] at h
  have hd : (p : ℤ) ∣ ((1 : ℕ) : ℤ) := ⟨padicValRat 2 x, h.symm⟩
  exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd))

theorem field_control_step
    {B S : Type*} (F : FieldWorld.{u}) (prime : B ⊕ S → ℕ)
    (hp : ∀ i, (prime i).Prime) (hInject : Function.Injective prime)
    (selected : Set (B ⊕ S))
    (hKeep : ∀ i : B, Sum.inl i ∉ selected →
      ∀ x : F.carrier, x ^ prime (.inl i) ≠ 2) :
    ∃ E : FieldWorld.{u}, F.access E ∧
      (∀ i : B, Sum.inl i ∈ selected ↔ ∃ x : E.carrier, x ^ prime (.inl i) = 2) ∧
      (∀ j : S, Sum.inr j ∈ selected ↔
        Function.Surjective fun x : E.carrier => x ^ prime (.inr j)) := by
  classical
  let K := RatFunc F.carrier
  let value : B ⊕ S → K := Sum.elim (fun _ => 2) (fun _ => RatFunc.X)
  let requested : Set ℕ := prime '' selected
  let avoid : Set (ℕ × K) := (fun i => (prime i, value i)) '' selectedᶜ
  have hRequested : ∀ p ∈ requested, p.Prime := by
    rintro _ ⟨i, -, rfl⟩
    exact hp i
  have hAvoid : ∀ e ∈ avoid, e.1.Prime ∧ e.1 ∉ requested ∧ ∀ x : K, x ^ e.1 ≠ e.2 := by
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨hp i, ?_, ?_⟩
    · rintro ⟨j, hj, hjEqual⟩
      exact hi (hInject hjEqual ▸ hj)
    · cases i with
      | inl i =>
        intro x hx
        change x ^ prime (.inl i) = (2 : K) at hx
        have hx' : x ^ prime (.inl i) = algebraMap F.carrier K 2 := by
          simpa only [map_ofNat] using hx
        obtain ⟨y, hy⟩ := (MO314346.constantPowerRootIff (K := F.carrier) 2
          (prime (.inl i))).mp ⟨x, hx'⟩
        exact hKeep i hi y hy
      | inr j =>
        intro x hx
        exact MO314346.rationalVariableNotPrimePower (K := F.carrier) (hp (.inr j)) ⟨x, hx⟩
  obtain ⟨M, hSurj, hNo⟩ := radical_closure_avoiding requested avoid hRequested hAvoid
  refine ⟨FieldWorld.of M, ⟨(algebraMap K M).comp (algebraMap F.carrier K)⟩, ?_, ?_⟩
  · intro i
    constructor
    · intro hi
      exact hSurj (prime (.inl i)) ⟨.inl i, hi, rfl⟩ 2
    · rintro ⟨x, hx⟩
      by_contra hi
      change x ^ prime (.inl i) = (2 : M) at hx
      exact hNo (prime (.inl i), value (.inl i)) ⟨.inl i, hi, rfl⟩ x
        (by simpa only [value, Sum.elim_inl, map_ofNat] using hx)
  · intro j
    constructor
    · intro hj
      exact hSurj (prime (.inr j)) ⟨.inr j, hj, rfl⟩
    · intro hs
      by_contra hj
      obtain ⟨x, hx⟩ := hs (algebraMap K M (value (.inr j)))
      exact hNo (prime (.inr j), value (.inr j)) ⟨.inr j, hj, rfl⟩ x hx

end OMA.S_mo_314346

namespace MO314346

open FirstOrder

local instance fieldLanguageForProof (K : Type*) [Ring K] : FirstOrder.Ring.CompatibleRing K :=
  FirstOrder.Ring.compatibleRingOfRing K

private def termPower {α : Type*} (t : Language.ring.Term α) :
    ℕ → Language.ring.Term α
  | 0 => 1
  | n + 1 => termPower t n * t

private def boundVariable {n : ℕ} (i : Fin n) :
    Language.ring.Term (Empty ⊕ Fin n) :=
  .var (.inr i)

/-- The ring sentence asserting that the element 1 + 1 has a q-th root. -/
def powerTwoSentence (q : ℕ) : Language.ring.Sentence :=
  ((termPower (boundVariable (Fin.last 0)) q).bdEqual (1 + 1)).ex

/-- The ring sentence asserting that the q-th power map is surjective. -/
def powerSurjectiveSentence (q : ℕ) : Language.ring.Sentence :=
  (((termPower (boundVariable (Fin.last 1)) q).bdEqual
    (boundVariable (Fin.last 0).castSucc)).ex).all

private theorem realizeTermPower (K : Type*) [Field K] {α : Type*}
    (t : Language.ring.Term α) (v : α → K) (q : ℕ) :
    (termPower t q).realize v = (t.realize v) ^ q := by
  induction q with
  | zero => simp [termPower]
  | succ q ih => simp [termPower, pow_succ, ih]

theorem realizePowerTwoSentence (K : Type*) [Field K] (q : ℕ) :
    fieldRealizes K (powerTwoSentence q) ↔ ∃ y : K, y ^ q = 2 := by
  simp only [fieldRealizes, Language.Sentence.Realize, Language.Formula.Realize,
    powerTwoSentence, Language.BoundedFormula.realize_ex,
    Language.BoundedFormula.realize_bdEqual, realizeTermPower, boundVariable,
    Language.Term.realize_var, Sum.elim_inr, Fin.snoc_last,
    FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_one, one_add_one_eq_two]

theorem realizePowerSurjectiveSentence (K : Type*) [Field K] (q : ℕ) :
    fieldRealizes K (powerSurjectiveSentence q) ↔ ∀ x : K, ∃ y : K, y ^ q = x := by
  simp only [fieldRealizes, Language.Sentence.Realize, Language.Formula.Realize,
    powerSurjectiveSentence, Language.BoundedFormula.realize_all,
    Language.BoundedFormula.realize_ex, Language.BoundedFormula.realize_bdEqual,
    realizeTermPower, boundVariable, Language.Term.realize_var, Sum.elim_inr,
    Fin.snoc_castSucc, Fin.snoc_last]

@[simp] theorem fieldRealizesNot (K : Type*) [Field K] (φ : Language.ring.Sentence) :
    fieldRealizes K φ.not ↔ ¬fieldRealizes K φ :=
  Language.Sentence.realize_not K

@[simp] theorem fieldRealizesAnd (K : Type*) [Field K] (φ ψ : Language.ring.Sentence) :
    fieldRealizes K (φ ⊓ ψ) ↔ fieldRealizes K φ ∧ fieldRealizes K ψ :=
  Language.Sentence.realize_inf K

@[simp] theorem fieldRealizesOr (K : Type*) [Field K] (φ ψ : Language.ring.Sentence) :
    fieldRealizes K (φ ⊔ ψ) ↔ fieldRealizes K φ ∨ fieldRealizes K ψ :=
  Language.Sentence.realize_sup K

/-- Express a Boolean function of finitely many ring sentences by a ring sentence. -/
def finiteBooleanSentence :
    ∀ n : ℕ, (Fin n → Language.ring.Sentence) →
      ((Fin n → Bool) → Bool) → Language.ring.Sentence
  | 0, _, f => if f Fin.elim0 then ⊤ else ⊥
  | n + 1, atoms, f =>
    let tail := fun i : Fin n => atoms i.succ
    ((atoms 0).not ⊓ finiteBooleanSentence n tail (fun v => f (Fin.cons false v))) ⊔
      (atoms 0 ⊓ finiteBooleanSentence n tail (fun v => f (Fin.cons true v)))

theorem realizeFiniteBooleanSentence (K : Type*) [Field K] {n : ℕ}
    (atoms : Fin n → Language.ring.Sentence) (f : (Fin n → Bool) → Bool)
    (values : Fin n → Bool)
    (hvalues : ∀ i, values i = true ↔ fieldRealizes K (atoms i)) :
    fieldRealizes K (finiteBooleanSentence n atoms f) ↔ f values = true := by
  induction n with
  | zero =>
    have h : values = (Fin.elim0 : Fin 0 → Bool) := funext fun i => Fin.elim0 i
    subst values
    cases hf : f Fin.elim0 <;> simp [finiteBooleanSentence, hf, fieldRealizes]
  | succ n ih =>
    let tail := fun i : Fin n => atoms i.succ
    have htail (i : Fin n) : Fin.tail values i = true ↔ fieldRealizes K (tail i) :=
      hvalues i.succ
    have hoff := ih tail (fun v => f (Fin.cons false v)) (Fin.tail values) htail
    have hon := ih tail (fun v => f (Fin.cons true v)) (Fin.tail values) htail
    change (fieldRealizes K
      (((atoms 0).not ⊓ finiteBooleanSentence n tail (fun v => f (Fin.cons false v))) ⊔
        (atoms 0 ⊓ finiteBooleanSentence n tail (fun v => f (Fin.cons true v))))) ↔ _
    simp only [fieldRealizesOr, fieldRealizesAnd, fieldRealizesNot, hoff, hon]
    cases hbit : values 0 with
    | false =>
      have hatom : ¬fieldRealizes K (atoms 0) := by
        intro h
        have htrue := (hvalues 0).mpr h
        simp [hbit] at htrue
      have hvector : Fin.cons false (Fin.tail values) = values := by
        simpa only [hbit] using Fin.cons_self_tail values
      simp [hatom, hvector]
    | true =>
      have hatom : fieldRealizes K (atoms 0) := (hvalues 0).mp hbit
      have hvector : Fin.cons true (Fin.tail values) = values := by
        simpa only [hbit] using Fin.cons_self_tail values
      simp [hatom, hvector]

end MO314346

namespace OMA.S_mo_314346

namespace ModalFormula

/-- Pullback of a valuation along a bounded map preserves and reflects modal truth. -/
theorem holds_iff_of_bounded {W U : Type*} {r : W → W → Prop} {s : U → U → Prop}
    (f : W → U)
    (forth : ∀ ⦃x y⦄, r x y → s (f x) (f y))
    (back : ∀ x z, s (f x) z → ∃ y, r x y ∧ f y = z)
    (v : ℕ → U → Prop) (φ : ModalFormula) (w : W) :
    Holds r (fun i x => v i (f x)) w φ ↔ Holds s v (f w) φ := by
  induction φ generalizing w with
  | atom i => rfl
  | falsum => rfl
  | impl φ ψ hφ hψ =>
      change (_ → _) ↔ (_ → _)
      exact imp_congr (hφ w) (hψ w)
  | box φ ih =>
      constructor
      · intro hw z hz
        obtain ⟨y, hwy, rfl⟩ := back w z hz
        exact (ih y).mp (hw y hwy)
      · intro hw y hy
        exact (ih y).mpr (hw (f y) (forth hy))

end ModalFormula

/-- Number of independent persistent and reversible conditions in a finite frame. -/
abbrev BooleanWorld (n m : ℕ) := Finset (Fin n) × Finset (Fin m)

/-- Only the persistent conditions constrain accessibility. -/
def booleanAccess {n m : ℕ} (a b : BooleanWorld n m) : Prop := a.1 ⊆ b.1

theorem booleanAccess_refl {n m : ℕ} (a : BooleanWorld n m) : booleanAccess a a :=
  Finset.Subset.refl _

theorem booleanAccess_trans {n m : ℕ} {a b c : BooleanWorld n m}
    (hab : booleanAccess a b) (hbc : booleanAccess b c) : booleanAccess a c :=
  fun _ hx => hbc (hab hx)

theorem booleanAccess_directed {n m : ℕ} (a b : BooleanWorld n m) :
    ∃ c, booleanAccess a c ∧ booleanAccess b c := by
  exact ⟨(a.1 ∪ b.1, ∅), Finset.subset_union_left, Finset.subset_union_right⟩

private theorem finite_chain_greatest {W : Type*} (r : W → W → Prop)
    (hr : Reflexive r) (ht : Transitive r) (A : Finset W) :
    (∀ x ∈ A, ∀ y ∈ A, r x y ∨ r y x) → A.Nonempty →
      ∃ z ∈ A, ∀ x ∈ A, r x z := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A _ ih =>
      intro hc _
      by_cases hA : A.Nonempty
      · obtain ⟨z, hz, hgreat⟩ := ih
          (fun x hx y hy => hc x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)) hA
        rcases hc a (Finset.mem_insert_self _ _) z (Finset.mem_insert_of_mem hz) with haz | hza
        · refine ⟨z, Finset.mem_insert_of_mem hz, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact haz
          · exact hgreat x hx
        · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hr _
          · exact ht (hgreat x hx) hza
      · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
        subst A
        exact ⟨a, by simp, by simpa using (hr a)⟩

/-- Every finite rooted directed preorder is a bounded image of a Boolean product frame.
Finite chains map to their greatest element, and nonchains map to a common upper bound.
The second coordinate chooses any representative of the resulting equivalence class. -/
theorem finite_frame_bounded_image {W : Type*} [Fintype W] (r : W → W → Prop)
    (hr : Reflexive r) (ht : Transitive r)
    (hd : ∀ x y, ∃ z, r x z ∧ r y z)
    (root : W) (hroot : ∀ w, r root w) :
    ∃ f : Finset W × W → W,
      f (∅, root) = root ∧
      (∀ ⦃x y⦄, x.1 ⊆ y.1 → r (f x) (f y)) ∧
      (∀ x z, r (f x) z → ∃ y, x.1 ⊆ y.1 ∧ f y = z) := by
  classical
  have common_upper (A : Finset W) : ∃ z, ∀ x ∈ A, r x z := by
    induction A using Finset.induction_on with
    | empty => exact ⟨root, by simp⟩
    | @insert a A _ ih =>
        obtain ⟨z, hz⟩ := ih
        obtain ⟨w, haw, hzw⟩ := hd a z
        refine ⟨w, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact haw
        · exact ht (hz x hx) hzw
  obtain ⟨top, htop⟩ := common_upper Finset.univ
  have topAbove (x : W) : r x top := htop x (Finset.mem_univ x)
  let Chain (A : Finset W) := ∀ x ∈ A, ∀ y ∈ A, r x y ∨ r y x
  let greatest (A : Finset W) (hc : Chain A) (hn : A.Nonempty) :=
    Classical.choose (finite_chain_greatest r hr ht A hc hn)
  let label (A : Finset W) :=
    if hc : Chain A then
      if hn : A.Nonempty then greatest A hc hn else root
    else top
  have label_mem {A : Finset W} (hc : Chain A) (hn : A.Nonempty) :
      label A ∈ A := by
    simp only [label, dif_pos hc, dif_pos hn, greatest]
    exact (Classical.choose_spec (finite_chain_greatest r hr ht A hc hn)).1
  have label_above {A : Finset W} (hc : Chain A) {w : W} (hw : w ∈ A) :
      r w (label A) := by
    have hn : A.Nonempty := ⟨w, hw⟩
    simp only [label, dif_pos hc, dif_pos hn, greatest]
    exact (Classical.choose_spec (finite_chain_greatest r hr ht A hc hn)).2 w hw
  have empty_label : label ∅ = root := by simp [label, Chain]
  have label_mono {A B : Finset W} (hab : A ⊆ B) : r (label A) (label B) := by
    by_cases hB : Chain B
    · have hA : Chain A := fun x hx y hy => hB x (hab hx) y (hab hy)
      by_cases hn : A.Nonempty
      · exact label_above hB (hab (label_mem hA hn))
      · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        rw [he, empty_label]
        exact hroot _
    · simpa [label, hB] using topAbove (label A)
  let f (x : Finset W × W) :=
    if r (label x.1) x.2 ∧ r x.2 (label x.1) then x.2 else label x.1
  have f_equiv (x : Finset W × W) : r (label x.1) (f x) ∧ r (f x) (label x.1) := by
    by_cases hx : r (label x.1) x.2 ∧ r x.2 (label x.1)
    · simpa [f, hx] using hx
    · simp [f, hx, hr (label x.1)]
  refine ⟨f, ?_, ?_, ?_⟩
  · simp [f, empty_label, hr root]
  · intro x y hxy
    exact ht (ht (f_equiv x).2 (label_mono hxy)) (f_equiv y).1
  · intro x z hxz
    have hlz : r (label x.1) z := ht (f_equiv x).1 hxz
    by_cases hc : Chain x.1
    · let B := insert z x.1
      have hB : Chain B := by
        intro a ha b hb
        have ha' : a = z ∨ a ∈ x.1 := Finset.mem_insert.mp ha
        have hb' : b = z ∨ b ∈ x.1 := Finset.mem_insert.mp hb
        rcases ha' with he | ha
        · rw [he]
          rcases hb' with he' | hb
          · rw [he']
            exact Or.inl (hr _)
          · exact Or.inr (ht (label_above hc hb) hlz)
        · rcases hb' with he' | hb
          · rw [he']
            exact Or.inl (ht (label_above hc ha) hlz)
          · exact hc a ha b hb
      have hzB : z ∈ B := Finset.mem_insert_self _ _
      have hzL : r z (label B) := label_above hB hzB
      have hlz' : r (label B) z := by
        rcases Finset.mem_insert.mp (label_mem hB ⟨z, hzB⟩) with he | hm
        · rw [he]
          exact hr _
        · exact ht (label_above hc hm) hlz
      exact ⟨(B, z), fun _ hx => Finset.mem_insert_of_mem hx, by simp [f, hlz', hzL]⟩
    · have htopLabel : label x.1 = top := by simp [label, hc]
      refine ⟨(x.1, z), fun _ hx => hx, ?_⟩
      have hzL : r z (label x.1) := by rw [htopLabel]; exact topAbove _
      simp [f, hlz, hzL]

end OMA.S_mo_314346

-- Append after ModalCore.lean when compiling the private bundle.
namespace OMA.S_mo_314346.ModalFormula

noncomputable def subformulas (φ : ModalFormula) : Finset ModalFormula := by
  classical
  induction φ with
  | atom i => exact {atom i}
  | falsum => exact {falsum}
  | impl φ ψ A B => exact insert (impl φ ψ) (A ∪ B)
  | box φ A => exact insert (box φ) A

private theorem self_mem_subformulas (φ : ModalFormula) : φ ∈ φ.subformulas := by
  classical
  cases φ <;> simp [subformulas]

private theorem impl_left_subformulas (φ ψ : ModalFormula) :
    φ.subformulas ⊆ (impl φ ψ).subformulas := by
  classical
  intro a ha
  simp only [subformulas] at ha
  simp [subformulas, ha]

private theorem impl_right_subformulas (φ ψ : ModalFormula) :
    ψ.subformulas ⊆ (impl φ ψ).subformulas := by
  classical
  intro a ha
  simp only [subformulas] at ha
  simp [subformulas, ha]

private theorem box_subformulas (φ : ModalFormula) :
    φ.subformulas ⊆ (box φ).subformulas := by
  classical
  intro a ha
  simp only [subformulas] at ha
  simp [subformulas, ha]

/-- Truth of a formula at a world of a directed preorder has a finite directed
model with the same truth value at that world. The finite worlds record truth
of subformulas, and arrows preserve the relevant boxed formulas. -/
theorem finite_filtration {W : Type*} (r : W → W → Prop) (v : ℕ → W → Prop)
    (hr : Reflexive r) (ht : Transitive r)
    (hd : ∀ x y, ∃ z, r x z ∧ r y z) (φ : ModalFormula) (w : W) :
    ∃ (U : Type) (_ : Fintype U) (s : U → U → Prop) (V : ℕ → U → Prop) (u : U),
      Reflexive s ∧ Transitive s ∧ (∀ x y, ∃ z, s x z ∧ s y z) ∧
      (Holds r v w φ ↔ Holds s V u φ) := by
  classical
  let S := { ψ : ModalFormula // ψ ∈ φ.subformulas }
  let sig (a : W) : S → Bool := fun ψ => decide (Holds r v a ψ.1)
  let U := ↥(Set.range sig)
  letI : Fintype U := Fintype.ofFinite U
  let lift (a : W) : U := ⟨sig a, a, rfl⟩
  let rep (u : U) : W := Classical.choose u.property
  have rep_spec (u : U) : sig (rep u) = u.val := Classical.choose_spec u.property
  have lift_rep (u : U) : lift (rep u) = u := Subtype.ext (rep_spec u)
  have agree (a : W) {ψ : ModalFormula} (hψ : ψ ∈ φ.subformulas) :
      Holds r v (rep (lift a)) ψ ↔ Holds r v a ψ := by
    have eq := congrFun (rep_spec (lift a)) (⟨ψ, hψ⟩ : S)
    change decide (Holds r v (rep (lift a)) ψ) = decide (Holds r v a ψ) at eq
    exact ⟨fun h => of_decide_eq_true (eq.symm.trans (decide_eq_true h)),
      fun h => of_decide_eq_true (eq.trans (decide_eq_true h))⟩
  let s (a b : U) :=
    ∀ ψ, box ψ ∈ φ.subformulas → Holds r v (rep a) (box ψ) → Holds r v (rep b) (box ψ)
  let V (i : ℕ) (a : U) := v i (rep a)
  have forward {a b : W} (hab : r a b) : s (lift a) (lift b) := by
    intro ψ hψ h
    apply (agree b hψ).mpr
    have h' := (agree a hψ).mp h
    exact fun c hbc => h' c (ht hab hbc)
  have hsRefl : Reflexive s := fun _ _ _ h => h
  have hsTrans : Transitive s := by
    intro a b c hab hbc ψ hψ h
    exact hbc ψ hψ (hab ψ hψ h)
  have hsDir (a b : U) : ∃ c, s a c ∧ s b c := by
    obtain ⟨c, hac, hbc⟩ := hd (rep a) (rep b)
    exact ⟨lift c, by simpa only [lift_rep] using forward hac,
      by simpa only [lift_rep] using forward hbc⟩
  have truth (ψ : ModalFormula) :
      ψ.subformulas ⊆ φ.subformulas →
      ∀ a : U, Holds r v (rep a) ψ ↔ Holds s V a ψ := by
    induction ψ with
    | atom i => intro _ _; exact Iff.rfl
    | falsum => intro _ _; exact Iff.rfl
    | impl ψ χ ihψ ihχ =>
        intro h a
        exact imp_congr (ihψ ((impl_left_subformulas ψ χ).trans h) a)
          (ihχ ((impl_right_subformulas ψ χ).trans h) a)
    | box ψ ih =>
        intro h a
        have hb : box ψ ∈ φ.subformulas := h (self_mem_subformulas _)
        have hψ : ψ.subformulas ⊆ φ.subformulas := (box_subformulas ψ).trans h
        constructor
        · intro hBox b hab
          have hAtB : Holds r v (rep b) (box ψ) := hab ψ hb hBox
          exact (ih hψ b).mp (hAtB (rep b) (hr _))
        · intro hBox b hab
          have hEdge : s a (lift b) := by
            simpa only [lift_rep] using forward hab
          apply (agree b (hψ (self_mem_subformulas _))).mp
          exact (ih hψ (lift b)).mpr (hBox (lift b) hEdge)
  refine ⟨U, inferInstance, s, V, lift w, hsRefl, hsTrans, hsDir, ?_⟩
  exact (agree w (self_mem_subformulas φ)).symm.trans (truth φ (Finset.Subset.refl _) (lift w))

end OMA.S_mo_314346.ModalFormula

namespace OMA.S_mo_314346

open ModalFormula MO314346

universe u

private theorem holds_cone {W : Type*} {r : W → W → Prop} (ht : Transitive r)
    (base : W) (v : ℕ → W → Prop) (φ : ModalFormula) (x : {a // r base a}) :
    Holds (fun a b : {a // r base a} => r a.1 b.1) (fun i a => v i a.1) x φ ↔
    Holds r v x.1 φ := by
  exact holds_iff_of_bounded Subtype.val (fun _ _ h => h)
    (fun y z h => ⟨⟨z, ht y.2 h⟩, h, rfl⟩) v φ x

theorem field_soundness {φ : ModalFormula} (h : validS42 φ) : validInFields.{u} φ := by
  intro substitute F
  let Cone := {G : FieldWorld.{u} // F.access G}
  let r (G H : Cone) := G.1.access H.1
  let v (i : ℕ) (G : Cone) := fieldRealizes G.1.carrier (substitute i)
  let root : Cone := ⟨F, F.access_refl⟩
  have hr : Reflexive r := fun G => G.1.access_refl
  have ht : Transitive r := by
    intro G H I hGH hHI
    exact FieldWorld.access_trans hGH hHI
  have hd (G H : Cone) : ∃ J, r G J ∧ r H J := by
    obtain ⟨J, hGJ, hHJ⟩ := FieldWorld.access_directed G.2 H.2
    exact ⟨⟨J, FieldWorld.access_trans G.2 hGJ⟩, hGJ, hHJ⟩
  obtain ⟨W, hW, s, V, w, hsR, hsT, hsD, heq⟩ :=
    finite_filtration r v hr ht hd φ root
  letI : Fintype W := hW
  exact (holds_cone (r := FieldWorld.access) (fun {_ _ _} => FieldWorld.access_trans)
    F (fun i E => fieldRealizes E.carrier (substitute i)) φ root).mp
      (heq.mpr (h W s hsR hsT hsD V w))

private noncomputable def label {W : Type} [Fintype W]
    (p : W ⊕ W → ℕ) (F : FieldWorld.{u}) : Finset W × Finset W := by
  classical
  exact (Finset.univ.filter (fun i => ∃ x : F.carrier, x ^ p (.inl i) = 2),
    Finset.univ.filter (fun i => Function.Surjective fun x : F.carrier => x ^ p (.inr i)))

private theorem label_button {W : Type} [Fintype W] (p : W ⊕ W → ℕ)
    (F : FieldWorld.{u}) (i : W) :
    i ∈ (label p F).1 ↔ ∃ x : F.carrier, x ^ p (.inl i) = 2 := by
  classical
  simp [label]

private theorem label_switch {W : Type} [Fintype W] (p : W ⊕ W → ℕ)
    (F : FieldWorld.{u}) (i : W) :
    i ∈ (label p F).2 ↔ Function.Surjective fun x : F.carrier => x ^ p (.inr i) := by
  classical
  simp [label]

private theorem label_forth {W : Type} [Fintype W] (p : W ⊕ W → ℕ)
    {F G : FieldWorld.{u}} (h : F.access G) : (label p F).1 ⊆ (label p G).1 := by
  obtain ⟨f⟩ := h
  intro i hi
  obtain ⟨x, hx⟩ := (label_button p F i).mp hi
  exact (label_button p G i).mpr ⟨f x, by simpa only [map_pow, map_ofNat] using congrArg f hx⟩

private theorem label_back {W : Type} [Fintype W] (p : W ⊕ W → ℕ)
    (hp : ∀ i, (p i).Prime) (hInj : Function.Injective p) (F : FieldWorld.{u})
    (state : Finset W × Finset W) (le : (label p F).1 ⊆ state.1) :
    ∃ G : FieldWorld.{u}, F.access G ∧ label p G = state := by
  let selected : Set (W ⊕ W) :=
    {i | Sum.elim (fun b => b ∈ state.1) (fun s => s ∈ state.2) i}
  obtain ⟨G, hFG, hb, hs⟩ := field_control_step F p hp hInj selected (by
    intro i hi x hx
    exact hi (le ((label_button p F i).mpr ⟨x, hx⟩)))
  refine ⟨G, hFG, Prod.ext (Finset.ext fun i => ?_) (Finset.ext fun i => ?_)⟩
  · exact (label_button p G i).trans (hb i).symm
  · exact (label_switch p G i).trans (hs i).symm

private noncomputable def substituteState {W : Type} [Fintype W] (p : W ⊕ W → ℕ)
    (truth : Finset W × Finset W → Prop) : RingSentence := by
  classical
  let e := Fintype.equivFin (W ⊕ W)
  exact finiteBooleanSentence _ (fun i => Sum.elim (fun b => powerTwoSentence (p (.inl b)))
    (fun s => powerSurjectiveSentence (p (.inr s))) (e.symm i)) (fun bits =>
      decide (truth (Finset.univ.filter (fun i => bits (e (.inl i)) = true),
        Finset.univ.filter (fun i => bits (e (.inr i)) = true))))

private theorem realize_substituteState {W : Type} [Fintype W] (p : W ⊕ W → ℕ)
    (truth : Finset W × Finset W → Prop) (F : FieldWorld.{u}) :
    fieldRealizes F.carrier (substituteState p truth) ↔ truth (label p F) := by
  classical
  let e := Fintype.equivFin (W ⊕ W)
  let bits := fun i => decide (Sum.elim (fun b => b ∈ (label p F).1)
    (fun s => s ∈ (label p F).2) (e.symm i))
  unfold substituteState
  rw [realizeFiniteBooleanSentence F.carrier _ _ bits]
  · simp [bits, e]
  · intro i
    dsimp [bits]
    cases h : e.symm i with
    | inl j =>
      simp only [e, h, Sum.elim_inl, realizePowerTwoSentence]
      exact (@decide_eq_true_iff _ (Classical.propDecidable _)).trans (label_button p F j)
    | inr j =>
      simp only [e, h, Sum.elim_inr, realizePowerSurjectiveSentence]
      exact (@decide_eq_true_iff _ (Classical.propDecidable _)).trans (label_switch p F j)

theorem field_completeness {φ : ModalFormula} (valid : validInFields.{u} φ) : validS42 φ := by
  intro W _ r hr ht hd v w
  classical
  let U := {x : W // r w x}
  letI : Fintype U := Fintype.ofFinite U
  let s (x y : U) := r x.1 y.1
  let root : U := ⟨w, hr w⟩
  have hsR : Reflexive s := fun x => hr x.1
  have hsT : Transitive s := by
    intro a b c hab hbc
    exact ht hab hbc
  have hsD (a b : U) : ∃ c, s a c ∧ s b c := by
    obtain ⟨z, haz, hbz⟩ := hd a.1 b.1
    exact ⟨⟨z, ht a.2 haz⟩, haz, hbz⟩
  obtain ⟨f, hfRoot, hfForward, hfBack⟩ :=
    finite_frame_bounded_image s hsR hsT hsD root (fun x => x.2)
  let pick (A : Finset U) : U := if h : A.Nonempty then h.choose else root
  have pick_single (a : U) : pick {a} = a := by
    unfold pick
    split
    · rename_i h
      simpa using h.choose_spec
    · rename_i h
      exact False.elim (h (Finset.singleton_nonempty a))
  let p (i : U ⊕ U) := Nat.nth Nat.Prime (Fintype.equivFin (U ⊕ U) i)
  have hp (i) : (p i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have pInject : Function.Injective p := fun a b h =>
    (Fintype.equivFin (U ⊕ U)).injective (Fin.ext
      (Nat.nth_injective Nat.infinite_setOfPred_prime h))
  let target (a : Finset U × Finset U) : U := f (a.1, pick a.2)
  let toTarget (F : FieldWorld.{u}) := target (label p F)
  have forth {F G} (h : FieldWorld.access F G) : s (toTarget F) (toTarget G) :=
    hfForward (label_forth p h)
  have back (F) (z : U) (h : s (toTarget F) z) :
      ∃ G, FieldWorld.access F G ∧ toTarget G = z := by
    obtain ⟨a, ha, hz⟩ := hfBack ((label p F).1, pick (label p F).2) z h
    obtain ⟨G, hFG, hLabel⟩ := label_back p hp pInject F (a.1, {a.2}) ha
    refine ⟨G, hFG, ?_⟩
    simpa only [toTarget, target, hLabel, pick_single] using hz
  let Q : FieldWorld.{u} := FieldWorld.of (ULift.{u} ℚ)
  have hEmpty : (label p Q).1 ⊆ (∅ : Finset U) := by
    intro i hi
    obtain ⟨x, hx⟩ := (label_button p Q i).mp hi
    have hDown := congrArg (ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ) hx
    rw [map_pow, map_ofNat] at hDown
    change x.down ^ p (.inl i) = 2 at hDown
    exact False.elim (two_not_prime_power (hp (.inl i)) x.down hDown)
  obtain ⟨F, _, hLabel⟩ := label_back p hp pInject Q (∅, {root}) hEmpty
  have hRoot : toTarget F = root := by
    simpa only [toTarget, target, hLabel, pick_single] using hfRoot
  let substitute (i : ℕ) := substituteState p (fun a => v i (target a).1)
  have hF := valid substitute F
  have hValuations :
      (fun i (E : FieldWorld.{u}) => fieldRealizes E.carrier (substitute i)) =
      (fun i E => v i (toTarget E).1) :=
    funext fun i => funext fun E => propext (realize_substituteState p _ E)
  rw [hValuations] at hF
  have hModal := (holds_iff_of_bounded (r := FieldWorld.access) (s := s) toTarget
    (by intro a b h; exact forth h) back (fun i (a : U) => v i a.1) φ F).mp hF
  rw [hRoot] at hModal
  exact (holds_cone ht w v φ root).mp hModal

end OMA.S_mo_314346

theorem OMA.solution : type_of% @OMA.S_mo_314346.main := by
  intro φ
  exact ⟨OMA.S_mo_314346.field_completeness, OMA.S_mo_314346.field_soundness⟩
