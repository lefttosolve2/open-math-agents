import OMAStatements.S_mo_47619

/-!
# Proof of MathOverflow 47619 (`Question1 ∧ ¬ Question2`)

* `PartA47619.proof_Question1` proves Question 1 affirmatively: for a finite Galois extension
  `L / F` of fraction fields of Noetherian normal domains `S / R` and a prime `P` of `S` lying
  over `p` of `R` whose completions `R̂_p` and `Ŝ_Q` (`Q | p`) are integral domains, the CRT
  completion isomorphism `R̂_p ⊗_{R_p} B ≃ Π_{Q | p} Ŝ_Q` localizes to an `F̂`-linear isomorphism
  `F̂ ⊗_F L ≃ Π_{Q | p} L̂_Q`, yielding `[L̂_P : F̂] = |D(P/p)|`, Galoisness of `L̂_P / F̂`, and
  `D(P/p) ≃* Gal(L̂_P / F̂)`.
* `PartB47619.proof_not_Question2` refutes Question 2 over the complete regular local ring
  `R0 = ℂ[[x]][[y]]` (`dim = 2`, excellent normal domain) and its triquadratic Galois extension
  `L0 = F0(√x, √y, √(x+y))` (`Gal(L0/F0) ≅ C₂³`): `P0 = m_{S0}` has full decomposition group
  `⊤`, whereas every height-1 prime `v` of `R0` is principal `(π)` with `A0 = ℂ[[x]]` or `R0/v`
  a complete DVR over `ℂ`, so at least one of `x, y, x+y, x*y, ...` is a square in
  `Frac(R0_v^∧)` (by Hensel lifting over algebraically closed residue field `ℂ`) and cannot be
  negated by `D(V/v)`.
-/

namespace PartA47619

open OMA.S_mo_47619

/-! ### Section 1: Basic Ideal & Adic Completion Lifting Helpers -/

private lemma ideal_pow_mono {A : Type*} [CommRing A] {I J : Ideal A} (h : I ≤ J) (n : ℕ) :
    I ^ n ≤ J ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih h

private lemma isCoprime_of_isMaximal_ne {A : Type*} [CommRing A] {I J : Ideal A}
    (hI : I.IsMaximal) (hJ : J.IsMaximal) (hne : I ≠ J) : IsCoprime I J := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra htop
  exact hne ((hI.eq_of_le htop le_sup_left).trans (hJ.eq_of_le htop le_sup_right).symm)

private lemma finset_inf_eq_prod_of_coprime {ι A : Type*} [DecidableEq ι] [CommRing A]
    (s : Finset ι) (f : ι → Ideal A)
    (h : Set.Pairwise (s : Set ι) fun i j => IsCoprime (f i) (f j)) :
    s.inf f = ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert a s ha ih =>
    rw [Finset.inf_insert, Finset.prod_insert ha,
      ih (h.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))]
    have hcop : IsCoprime (f a) (∏ i ∈ s, f i) :=
      IsCoprime.prod_right fun i hi =>
        h (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun heq => ha (heq ▸ hi))
    exact (Ideal.mul_eq_inf_of_isCoprime hcop).symm

private lemma iInf_eq_finset_inf {ι A : Type*} [Fintype ι] [CommRing A] (f : ι → Ideal A) :
    (⨅ i : ι, f i) = Finset.univ.inf f := by
  apply le_antisymm
  · exact Finset.le_inf fun i _ => iInf_le f i
  · exact le_iInf fun i => Finset.inf_le (Finset.mem_univ i)

private lemma map_pow_le_pow {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} (f : A →+* B) (hf : I.map f ≤ J) (n : ℕ) :
    (I ^ n).map f ≤ J ^ n := by
  rw [Ideal.map_pow]
  exact ideal_pow_mono hf n

private noncomputable def quotLiftPow {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} (f : A →+* B) (hf : I.map f ≤ J) (n : ℕ) :
    A ⧸ I ^ n →+* B ⧸ J ^ n :=
  Ideal.Quotient.lift (I ^ n) ((Ideal.Quotient.mk (J ^ n)).comp f) fun a ha => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact map_pow_le_pow f hf n (Ideal.mem_map_of_mem f ha)

private lemma quotLiftPow_mk {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} (f : A →+* B) (hf : I.map f ≤ J) (n : ℕ) (a : A) :
    quotLiftPow f hf n (Ideal.Quotient.mk (I ^ n) a) = Ideal.Quotient.mk (J ^ n) (f a) := rfl

private lemma factorPow_evalₐ {A : Type*} [CommRing A] (I : Ideal A)
    {m n : ℕ} (hle : m ≤ n) (x : AdicCompletion I A) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  have h1 := AdicCompletion.transitionMap_comp_eval_apply I A hle x
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I A n x)
  have hevn : AdicCompletion.evalₐ I n x = Ideal.Quotient.mk (I ^ n) a := by
    rw [← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top _)), ← ha]
    rfl
  have hevm : AdicCompletion.evalₐ I m x = Ideal.Quotient.mk (I ^ m) a := by
    rw [← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top _)),
      AdicCompletion.eval_apply, ← h1, ← AdicCompletion.eval_apply, ← ha]
    rfl
  rw [hevn, hevm]
  rfl

private lemma liftCompletionHom_compat {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} (f : A →+* B) (hf : I.map f ≤ J)
    {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow J hle).comp
      ((quotLiftPow f hf n).comp (AdicCompletion.evalₐ I n).toRingHom) =
      (quotLiftPow f hf m).comp (AdicCompletion.evalₐ I m).toRingHom := by
  refine RingHom.ext fun x => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  have hm : AdicCompletion.evalₐ I m x = Ideal.Quotient.mk (I ^ m) a := by
    rw [← factorPow_evalₐ I hle x, ← ha]; rfl
  change Ideal.Quotient.factorPow J hle (quotLiftPow f hf n (AdicCompletion.evalₐ I n x)) =
    quotLiftPow f hf m (AdicCompletion.evalₐ I m x)
  rw [← ha, hm, quotLiftPow_mk, quotLiftPow_mk]; rfl

private noncomputable def liftCompletionHom {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} (f : A →+* B) (hf : I.map f ≤ J) :
    AdicCompletion I A →+* AdicCompletion J B :=
  AdicCompletion.liftRingHom J
    (fun n => (quotLiftPow f hf n).comp (AdicCompletion.evalₐ I n).toRingHom)
    (fun hle => liftCompletionHom_compat f hf hle)

private lemma evalₐ_liftCompletionHom {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} (f : A →+* B) (hf : I.map f ≤ J)
    (n : ℕ) (x : AdicCompletion I A) :
    AdicCompletion.evalₐ J n (liftCompletionHom f hf x) =
      quotLiftPow f hf n (AdicCompletion.evalₐ I n x) :=
  AdicCompletion.evalₐ_liftRingHom J _ (fun hle => liftCompletionHom_compat f hf hle) n x

private lemma liftCompletionHom_of {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} (f : A →+* B) (hf : I.map f ≤ J) (a : A) :
    liftCompletionHom f hf (AdicCompletion.of I A a) = AdicCompletion.of J B (f a) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [evalₐ_liftCompletionHom, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, quotLiftPow_mk]

private lemma eval_liftCompletionHom_eq_zero {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} (f : A →+* B) (hf : I.map f ≤ J)
    (n : ℕ) (x : AdicCompletion I A) (hx : AdicCompletion.eval I A n x = 0) :
    AdicCompletion.eval J B n (liftCompletionHom f hf x) = 0 := by
  have h1 : AdicCompletion.evalₐ I n x = 0 := by
    rw [← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top _)), hx, map_zero]
  have h2 : AdicCompletion.evalₐ J n (liftCompletionHom f hf x) = 0 := by
    rw [evalₐ_liftCompletionHom, h1, map_zero]
  rw [← AdicCompletion.factor_evalₐ_eq_eval J (liftCompletionHom f hf x)
    (le_of_eq (Ideal.mul_top _).symm), h2, map_zero]

private lemma liftCompletionHom_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {I : Ideal A} {J : Ideal B} {K : Ideal C}
    (f : A →+* B) (hf : I.map f ≤ J) (g : B →+* C) (hg : J.map g ≤ K) :
    (liftCompletionHom g hg).comp (liftCompletionHom f hf) =
      liftCompletionHom (g.comp f)
        (by rw [← Ideal.map_map]; exact (Ideal.map_mono hf).trans hg) := by
  refine RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_
  simp only [RingHom.comp_apply, evalₐ_liftCompletionHom]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [← ha, quotLiftPow_mk, quotLiftPow_mk, quotLiftPow_mk, RingHom.comp_apply]

private lemma liftCompletionHom_id {A : Type*} [CommRing A] {I : Ideal A} :
    liftCompletionHom (RingHom.id A) (by rw [Ideal.map_id]) =
      RingHom.id (AdicCompletion I A) := by
  refine RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_
  rw [evalₐ_liftCompletionHom, RingHom.id_apply]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [← ha, quotLiftPow_mk, RingHom.id_apply]

private lemma isLocalHom_map_maximalIdeal_le {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (f : A →+* B) [IsLocalHom f] :
    (IsLocalRing.maximalIdeal A).map f ≤ IsLocalRing.maximalIdeal B := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hunit
  exact (IsLocalRing.mem_maximalIdeal a).mp ha (IsLocalHom.map_nonunit a hunit)

private lemma smul_top_eq_ideal_map {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal A) :
    (I • (⊤ : Submodule A B)) = (I.map (algebraMap A B)).restrictScalars A := by
  apply le_antisymm
  · rw [Submodule.smul_le]
    intro r hr b _
    change r • b ∈ I.map (algebraMap A B)
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right b _ (Ideal.mem_map_of_mem _ hr)
  · intro b hb
    change b ∈ I.map (algebraMap A B) at hb
    rw [Ideal.map, Ideal.span] at hb
    refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ => add_mem) ?_ hb
    · rintro _ ⟨r, hr, rfl⟩
      have : algebraMap A B r = r • (1 : B) := by rw [Algebra.smul_def, mul_one]
      rw [this]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro c x _ hx
      change c * x ∈ I • (⊤ : Submodule A B)
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro r hr y _
        have : c * (r • y) = r • (c * y) := by rw [Algebra.smul_def, Algebra.smul_def]; ring
        rw [this]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      · intro y z hy hz
        rw [mul_add]
        exact add_mem hy hz

private lemma isNoetherianRing_of_module_finite {A B : Type*} [CommRing A] [IsNoetherianRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B] : IsNoetherianRing B := by
  have _ : Algebra.FiniteType A B := inferInstance
  exact Algebra.FiniteType.isNoetherianRing A B

/-! ### Section 2: Integral Closure, Decomposition Group, and Galois Action -/

private lemma isIntegralClosure_of_finite_integrallyClosed
    (R S L : Type*) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L] :
    IsIntegralClosure S R L where
  algebraMap_injective := IsFractionRing.injective S L
  isIntegral_iff {x} := by
    constructor
    · intro hx
      have hxS : IsIntegral S x := hx.tower_top
      exact (IsIntegrallyClosed.isIntegral_iff (R := S) (K := L)).mp hxS
    · rintro ⟨s, rfl⟩
      have hs : IsIntegral R s := Algebra.IsIntegral.isIntegral s
      simpa [IsScalarTower.algebraMap_apply R S L] using hs.map (IsScalarTower.toAlgHom R S L)

private lemma algebraMap_RS_injective
    (R S F L : Type*) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] :
    Function.Injective (algebraMap R S) := by
  have hRL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective R F)
  rw [IsScalarTower.algebraMap_eq R S L] at hRL
  exact Function.Injective.of_comp hRL

private lemma mem_decompGroup_iff_smul_eq
    (R S F L : Type*) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime] [P.LiesOver p]
    [IsIntegralClosure S R L] (σ : L ≃ₐ[F] L) :
    σ ∈ decompGroup R S F L P ↔
      σ • (Ideal.primesOver.mk p P) = Ideal.primesOver.mk p P := by
  have hinj : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  have hgal : ∀ s : S, algebraMap S L (galRestrict R F L S σ s) = σ (algebraMap S L s) :=
    fun s => algebraMap_galRestrict_apply R σ s
  rw [Subtype.ext_iff, Ideal.coe_smul_primesOver_mk_eq_map_galRestrict (A := R) (K := F) (L := L)]
  change σ ∈ decompGroup R S F L P ↔ P.map (galRestrict R F L S σ) = P
  constructor
  · intro hσ
    ext s
    rw [Ideal.mem_map_iff_of_surjective _ (galRestrict R F L S σ).surjective]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h1 : algebraMap S L t ∈ algebraMap S L '' (P : Set S) := ⟨t, ht, rfl⟩
      have h2 := (hσ (algebraMap S L t)).mp h1
      rw [← hgal t] at h2
      rcases h2 with ⟨u, hu, hu_eq⟩
      exact hinj hu_eq ▸ hu
    · intro hs
      refine ⟨(galRestrict R F L S σ).symm s, ?_, (galRestrict R F L S σ).apply_symm_apply s⟩
      have h1 : σ (algebraMap S L ((galRestrict R F L S σ).symm s)) ∈
          algebraMap S L '' (P : Set S) := by
        rw [← hgal, (galRestrict R F L S σ).apply_symm_apply]
        exact ⟨s, hs, rfl⟩
      rcases (hσ _).mpr h1 with ⟨u, hu, hu_eq⟩
      exact hinj hu_eq ▸ hu
  · intro hmap x
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [← hgal s]
      refine ⟨galRestrict R F L S σ s, ?_, rfl⟩
      change galRestrict R F L S σ s ∈ P
      rw [← hmap]
      exact Ideal.mem_map_of_mem _ hs
    · rintro ⟨s, hs, hxs⟩
      change s ∈ P at hs
      rw [← hmap, Ideal.mem_map_iff_of_surjective _ (galRestrict R F L S σ).surjective] at hs
      rcases hs with ⟨t, ht, rfl⟩
      rw [hgal t] at hxs
      have hx : x = algebraMap S L t := σ.injective hxs.symm
      exact ⟨t, ht, hx.symm⟩

private lemma decompGroup_eq_stabilizer
    (R S F L : Type*) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime] [P.LiesOver p]
    [IsIntegralClosure S R L] :
    decompGroup R S F L P =
      MulAction.stabilizer (L ≃ₐ[F] L) (Ideal.primesOver.mk p P) := by
  ext σ
  exact mem_decompGroup_iff_smul_eq R S F L p P σ

/-! ### Section 3: Semi-Local Localization and CRT Completion Equivalence -/

private noncomputable def quotAtPrimeEquiv {S B : Type*} [CommRing S] [CommRing B]
    [Algebra S B] {M : Submonoid S} [IsLocalization M B]
    (Q : Ideal S) [Q.IsPrime] (hdisj : M ≤ Q.primeCompl)
    (Q' : Ideal B) (hQ' : Q' = Q.map (algebraMap S B)) (hQ'_max : Q'.IsMaximal) (n : ℕ) :
    (B ⧸ Q' ^ n) ≃+*
      (Localization.AtPrime Q ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) ^ n) := by
  have hQ'_comap : Q'.comap (algebraMap S B) = Q := by
    rw [hQ']
    exact IsLocalization.under_map_of_isPrime_disjoint M B ‹Q.IsPrime›
      (Set.disjoint_left.mpr fun s hsM hsQ => hdisj hsM hsQ)
  let fBQ : B →+* Localization.AtPrime Q :=
    IsLocalization.lift (M := M) (g := algebraMap S (Localization.AtPrime Q))
      (fun y => IsLocalization.map_units (Localization.AtPrime Q) ⟨y.1, hdisj y.2⟩)
  have hf_map_le : Q'.map fBQ ≤ IsLocalRing.maximalIdeal (Localization.AtPrime Q) := by
    rw [hQ', Ideal.map_map]
    have hcomp : fBQ.comp (algebraMap S B) = algebraMap S (Localization.AtPrime Q) := by
      ext s; exact IsLocalization.lift_eq _ s
    rw [hcomp, Localization.AtPrime.map_eq_maximalIdeal]
  let toFun : B ⧸ Q' ^ n →+*
      Localization.AtPrime Q ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) ^ n :=
    quotLiftPow fBQ hf_map_le n
  have hunit : ∀ y : Q.primeCompl,
      IsUnit (((Ideal.Quotient.mk (Q' ^ n)).comp (algebraMap S B)) y.1) := by
    intro y
    have hy : algebraMap S B y.1 ∉ Q' := by
      intro hmem
      have : y.1 ∈ Q'.comap (algebraMap S B) := hmem
      rw [hQ'_comap] at this
      exact y.2 this
    have hcop1 : IsCoprime (Ideal.span {algebraMap S B y.1}) Q' := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      have heq : Q' = Ideal.span {algebraMap S B y.1} ⊔ Q' :=
        hQ'_max.eq_of_le hne le_sup_right
      exact hy (heq ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    have hcopn : IsCoprime (Ideal.span {algebraMap S B y.1}) (Q' ^ n) := hcop1.pow_right
    rw [Ideal.isCoprime_iff_exists] at hcopn
    rcases hcopn with ⟨a, ha, b, hb, hab⟩
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨c, rfl⟩
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Q' ^ n) c, ?_⟩
    rw [RingHom.comp_apply, ← map_mul]
    have hsub : algebraMap S B y.1 * c - 1 = -b := by
      calc algebraMap S B y.1 * c - 1 = algebraMap S B y.1 * c - (algebraMap S B y.1 * c + b) := by
            rw [hab]
        _ = -b := by ring
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Q' ^ n)), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, hsub]
    exact neg_mem hb
  let fQB : Localization.AtPrime Q →+* B ⧸ Q' ^ n := IsLocalization.lift hunit
  have hker_fQB : ∀ x ∈ (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) ^ n, fQB x = 0 := by
    have hle : (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) ^ n ≤ RingHom.ker fQB := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := Q), ← Ideal.map_pow,
        Ideal.map_le_iff_le_comap]
      intro s hs
      change fQB (algebraMap S (Localization.AtPrime Q) s) = 0
      rw [IsLocalization.lift_eq, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      rw [hQ', ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hs
    exact fun x hx => hle hx
  let invFun : Localization.AtPrime Q ⧸ (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) ^ n →+*
      B ⧸ Q' ^ n :=
    Ideal.Quotient.lift _ fQB hker_fQB
  refine RingEquiv.ofRingHom toFun invFun ?_ ?_
  · apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext Q.primeCompl
    refine RingHom.ext fun s => ?_
    change toFun (invFun (Ideal.Quotient.mk _ (algebraMap S (Localization.AtPrime Q) s))) =
      Ideal.Quotient.mk _ (algebraMap S (Localization.AtPrime Q) s)
    dsimp only [toFun, invFun, fQB]
    rw [Ideal.Quotient.lift_mk, IsLocalization.lift_eq, RingHom.comp_apply, quotLiftPow_mk,
      IsLocalization.lift_eq]
  · apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext M
    refine RingHom.ext fun s => ?_
    change invFun (toFun (Ideal.Quotient.mk _ (algebraMap S B s))) =
      Ideal.Quotient.mk _ (algebraMap S B s)
    dsimp only [toFun, invFun, fBQ, fQB]
    rw [quotLiftPow_mk, IsLocalization.lift_eq, Ideal.Quotient.lift_mk, IsLocalization.lift_eq,
      RingHom.comp_apply]

private lemma quotAtPrimeEquiv_mk {S B : Type*} [CommRing S] [CommRing B]
    [Algebra S B] {M : Submonoid S} [IsLocalization M B]
    (Q : Ideal S) [Q.IsPrime] (hdisj : M ≤ Q.primeCompl)
    (Q' : Ideal B) (hQ' : Q' = Q.map (algebraMap S B)) (hQ'_max : Q'.IsMaximal) (n : ℕ) (b : B) :
    quotAtPrimeEquiv Q hdisj Q' hQ' hQ'_max n (Ideal.Quotient.mk (Q' ^ n) b) =
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal (Localization.AtPrime Q)) ^ n)
        (IsLocalization.lift (M := M) (g := algebraMap S (Localization.AtPrime Q))
          (fun y => IsLocalization.map_units (Localization.AtPrime Q) ⟨y.1, hdisj y.2⟩) b) := rfl

private lemma finite_algebra_of_localization {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Finite R S] (p : Ideal R) [p.IsPrime] :
    let A := Localization.AtPrime p
    let M := Submonoid.map (algebraMap R S) p.primeCompl
    let B := Localization M
    let fAB : A →+* B := IsLocalization.map B (algebraMap R S)
      (Submonoid.le_comap_map p.primeCompl)
    let _ : Algebra A B := fAB.toAlgebra
    Module.Finite A B := by
  intro A M B fAB _
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := S)
  rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
  refine ⟨s.card, fun i => algebraMap S B (s.equivFin.symm i).1, ?_⟩
  rw [eq_top_iff]
  intro b _
  obtain ⟨⟨x, ⟨u, huM⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M b
  have hx : x ∈ Submodule.span R (s : Set S) := hs.symm ▸ Submodule.mem_top
  rw [Finsupp.mem_span_iff_linearCombination] at hx
  rcases hx with ⟨c, rfl⟩
  rcases huM with ⟨t, ht, rfl⟩
  dsimp only
  have htM : algebraMap R S t ∈ M := Submonoid.mem_map_of_mem (algebraMap R S) ht
  have hmk : IsLocalization.mk' B (Finsupp.linearCombination R Subtype.val c)
      ⟨algebraMap R S t, htM⟩ =
      ∑ w ∈ c.support, (IsLocalization.mk' A (c w) ⟨t, ht⟩) • algebraMap S B (w : S) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hmul : algebraMap S B (algebraMap R S t) *
        IsLocalization.mk' B (∑ w ∈ c.support, c w • (w : S)) ⟨algebraMap R S t, htM⟩ =
        algebraMap S B (algebraMap R S t) *
          ∑ w ∈ c.support, (IsLocalization.mk' A (c w) ⟨t, ht⟩) • algebraMap S B (w : S) := by
      rw [IsLocalization.mk'_spec' B _ ⟨algebraMap R S t, htM⟩, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def]
      change algebraMap S B (algebraMap R S (c w) * (w : S)) =
        algebraMap S B (algebraMap R S t) *
          (fAB (IsLocalization.mk' A (c w) ⟨t, ht⟩) * algebraMap S B (w : S))
      have h1 : algebraMap S B (algebraMap R S t) * fAB (IsLocalization.mk' A (c w) ⟨t, ht⟩) =
          algebraMap S B (algebraMap R S (c w)) := by
        have htA : algebraMap S B (algebraMap R S t) = fAB (algebraMap R A t) :=
          (IsLocalization.map_eq (Submonoid.le_comap_map p.primeCompl) t).symm
        rw [htA, ← map_mul, IsLocalization.mk'_spec' A _ ⟨t, ht⟩]
        exact IsLocalization.map_eq (Submonoid.le_comap_map p.primeCompl) _
      rw [map_mul, ← mul_assoc, h1]
    exact (IsLocalization.map_units B ⟨algebraMap R S t, htM⟩).mul_left_cancel hmul
  rw [hmk]
  refine Submodule.sum_mem _ fun w _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s.equivFin w, by simp⟩)


/-! ### Section 3b: Modular CRT Completion Isomorphism `R̂_p ⊗_{R_p} B ≃ Π_{Q | p} Ŝ_Q` -/

private abbrev locMult (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] : Submonoid S :=
  Submonoid.map (algebraMap R S) p.primeCompl

private abbrev LocB (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] : Type :=
  Localization (locMult R S p)

private noncomputable def fABHom (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] : Localization.AtPrime p →+* LocB R S p :=
  IsLocalization.map (LocB R S p) (algebraMap R S) (Submonoid.le_comap_map p.primeCompl)

private lemma locMult_le_primeCompl {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (Q : Ideal.primesOver p S) :
    locMult R S p ≤ Q.1.primeCompl := by
  rintro _ ⟨r, hr, rfl⟩ hmem
  exact hr ((Ideal.LiesOver.over (p := p) (P := Q.1)) ▸ (hmem : r ∈ Q.1.under R))

private noncomputable def fBQHom {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (Q : Ideal.primesOver p S) :
    LocB R S p →+* Localization.AtPrime Q.1 :=
  IsLocalization.lift (M := locMult R S p) (g := algebraMap S (Localization.AtPrime Q.1))
    (fun y => IsLocalization.map_units (Localization.AtPrime Q.1)
      ⟨y.1, locMult_le_primeCompl p Q y.2⟩)

private lemma fBQHom_comp_fABHom {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (Q : Ideal.primesOver p S) :
    (fBQHom p Q).comp (fABHom R S p) =
      Localization.localRingHom p Q.1 (algebraMap R S)
        (Ideal.LiesOver.over (p := p) (P := Q.1)) := by
  apply IsLocalization.ringHom_ext p.primeCompl
  refine RingHom.ext fun r => ?_
  dsimp only [RingHom.comp_apply, fBQHom, fABHom]
  rw [IsLocalization.map_eq (Submonoid.le_comap_map p.primeCompl) r,
    IsLocalization.lift_eq, Localization.localRingHom_to_map]

private noncomputable def jQHom {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (Q : Ideal.primesOver p S) :
    LocalCompletion R p →+* LocalCompletion S Q.1 :=
  let locQ := Localization.localRingHom p Q.1 (algebraMap R S)
    (Ideal.LiesOver.over (p := p) (P := Q.1))
  liftCompletionHom locQ (isLocalHom_map_maximalIdeal_le locQ)

private noncomputable def piMulBil
    (A B Rhat ι : Type) (Shat : ι → Type)
    [CommRing A] [CommRing B] [Algebra A B] [CommRing Rhat] [Algebra A Rhat]
    [∀ i, CommRing (Shat i)]
    (j : ∀ i : ι, Rhat →+* Shat i) (g : ∀ i : ι, B →+* Shat i)
    (hcompat : ∀ i : ι, (g i).comp (algebraMap A B) = (j i).comp (algebraMap A Rhat)) :
    letI : Module A (∀ i : ι, Shat i) :=
      Module.compHom (∀ i : ι, Shat i) ((RingHom.pi j).comp (algebraMap A Rhat))
    Rhat →ₗ[A] B →ₗ[A] (∀ i : ι, Shat i) := by
  let _ : Module A (∀ i : ι, Shat i) :=
    Module.compHom (∀ i : ι, Shat i) ((RingHom.pi j).comp (algebraMap A Rhat))
  refine
    { toFun := fun r =>
        ({ toFun := fun b i => j i r * g i b
           map_add' := fun b1 b2 => funext fun i => by
             dsimp only [Pi.add_apply]; rw [map_add, mul_add]
           map_smul' := fun a b => funext fun i => by
             dsimp only [RingHom.id_apply]
             change j i r * g i (a • b) = j i (algebraMap A Rhat a) * (j i r * g i b)
             rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply (g i) (algebraMap A B) a,
               hcompat i, RingHom.comp_apply, mul_left_comm] } : B →ₗ[A] (∀ i : ι, Shat i))
      map_add' := fun r1 r2 => by
        apply LinearMap.ext; intro b; funext i
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply]
        rw [map_add, add_mul]
      map_smul' := fun a r => by
        apply LinearMap.ext; intro b; funext i
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        change j i (a • r) * g i b = j i (algebraMap A Rhat a) * (j i r * g i b)
        rw [Algebra.smul_def, map_mul, mul_assoc] }

private noncomputable def piMulMap
    (A B Rhat ι : Type) (Shat : ι → Type)
    [CommRing A] [CommRing B] [Algebra A B] [CommRing Rhat] [Algebra A Rhat]
    [∀ i, CommRing (Shat i)]
    (j : ∀ i : ι, Rhat →+* Shat i) (g : ∀ i : ι, B →+* Shat i)
    (hcompat : ∀ i : ι, (g i).comp (algebraMap A B) = (j i).comp (algebraMap A Rhat)) :
    TensorProduct A Rhat B →+ (∀ i : ι, Shat i) :=
  letI : Module A (∀ i : ι, Shat i) :=
    Module.compHom (∀ i : ι, Shat i) ((RingHom.pi j).comp (algebraMap A Rhat))
  (TensorProduct.lift (piMulBil A B Rhat ι Shat j g hcompat)).toAddMonoidHom

private lemma piMulMap_tmul
    (A B Rhat ι : Type) (Shat : ι → Type)
    [CommRing A] [CommRing B] [Algebra A B] [CommRing Rhat] [Algebra A Rhat]
    [∀ i, CommRing (Shat i)]
    (j : ∀ i : ι, Rhat →+* Shat i) (g : ∀ i : ι, B →+* Shat i)
    (hcompat : ∀ i : ι, (g i).comp (algebraMap A B) = (j i).comp (algebraMap A Rhat))
    (r : Rhat) (b : B) (i : ι) :
    piMulMap A B Rhat ι Shat j g hcompat (r ⊗ₜ[A] b) i = j i r * g i b := by
  let _ : Module A (∀ i : ι, Shat i) :=
    Module.compHom (∀ i : ι, Shat i) ((RingHom.pi j).comp (algebraMap A Rhat))
  exact congrFun (TensorProduct.lift.tmul (f' := piMulBil A B Rhat ι Shat j g hcompat) r b) i

private lemma piMulMap_smul
    (A B Rhat ι : Type) (Shat : ι → Type)
    [CommRing A] [CommRing B] [Algebra A B] [CommRing Rhat] [Algebra A Rhat]
    [∀ i, CommRing (Shat i)]
    (j : ∀ i : ι, Rhat →+* Shat i) (g : ∀ i : ι, B →+* Shat i)
    (hcompat : ∀ i : ι, (g i).comp (algebraMap A B) = (j i).comp (algebraMap A Rhat))
    (c : Rhat) (t : TensorProduct A Rhat B) (i : ι) :
    piMulMap A B Rhat ι Shat j g hcompat (c • t) i =
      j i c * piMulMap A B Rhat ι Shat j g hcompat t i := by
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · simp
  · intro r b
    change piMulMap A B Rhat ι Shat j g hcompat ((c * r) ⊗ₜ[A] b) i = _
    rw [piMulMap_tmul, piMulMap_tmul, map_mul, mul_assoc]
  · intro u v hu hv
    rw [smul_add, map_add, Pi.add_apply, hu, hv, map_add, Pi.add_apply, mul_add]

private lemma crt_hcompat {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (Q : Ideal.primesOver p S) :
    letI : Algebra (Localization.AtPrime p) (LocB R S p) := (fABHom R S p).toAlgebra
    ((algebraMap (Localization.AtPrime Q.1) (LocalCompletion S Q.1)).comp (fBQHom p Q)).comp
      (algebraMap (Localization.AtPrime p) (LocB R S p)) =
      (jQHom p Q).comp (algebraMap (Localization.AtPrime p) (LocalCompletion R p)) := by
  refine RingHom.ext fun a => ?_
  change AdicCompletion.of _ _ (fBQHom p Q (fABHom R S p a)) =
    jQHom p Q (AdicCompletion.of _ _ a)
  rw [← RingHom.comp_apply (fBQHom p Q) (fABHom R S p) a, fBQHom_comp_fABHom]
  dsimp only [jQHom]
  exact (liftCompletionHom_of _ _ a).symm

private noncomputable def crtMap {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] :
    letI : Algebra (Localization.AtPrime p) (LocB R S p) := (fABHom R S p).toAlgebra
    TensorProduct (Localization.AtPrime p) (LocalCompletion R p) (LocB R S p) →+
      (∀ Q : Ideal.primesOver p S, LocalCompletion S Q.1) :=
  letI : Algebra (Localization.AtPrime p) (LocB R S p) := (fABHom R S p).toAlgebra
  piMulMap (Localization.AtPrime p) (LocB R S p) (LocalCompletion R p)
    (Ideal.primesOver p S) (fun Q => LocalCompletion S Q.1)
    (jQHom p)
    (fun Q => (algebraMap (Localization.AtPrime Q.1) (LocalCompletion S Q.1)).comp (fBQHom p Q))
    (crt_hcompat p)

private lemma crtMap_tmul {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (r : LocalCompletion R p) (b : LocB R S p)
    (Q : Ideal.primesOver p S) :
    letI : Algebra (Localization.AtPrime p) (LocB R S p) := (fABHom R S p).toAlgebra
    crtMap p (r ⊗ₜ[Localization.AtPrime p] b) Q =
      jQHom p Q r * AdicCompletion.of _ _ (fBQHom p Q b) := by
  let _ : Algebra (Localization.AtPrime p) (LocB R S p) := (fABHom R S p).toAlgebra
  exact piMulMap_tmul (Localization.AtPrime p) (LocB R S p) (LocalCompletion R p)
    (Ideal.primesOver p S) (fun Q => LocalCompletion S Q.1)
    (jQHom p)
    (fun Q => (algebraMap (Localization.AtPrime Q.1) (LocalCompletion S Q.1)).comp (fBQHom p Q))
    (crt_hcompat p) r b Q

private noncomputable abbrev crtQB {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (Q : Ideal.primesOver p S) : Ideal (LocB R S p) :=
  Q.1.map (algebraMap S (LocB R S p))

private lemma crtQB_comap_S {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (Q : Ideal.primesOver p S) :
    (crtQB p Q).comap (algebraMap S (LocB R S p)) = Q.1 :=
  IsLocalization.under_map_of_isPrime_disjoint (locMult R S p) (LocB R S p) inferInstance
    (Set.disjoint_left.mpr fun _ hsM hsQ => locMult_le_primeCompl p Q hsM hsQ)

private lemma crtQB_comap_A {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (Q : Ideal.primesOver p S) :
    (crtQB p Q).comap (fABHom R S p) = IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
  let _ : Algebra (Localization.AtPrime p) (LocB R S p) := (fABHom R S p).toAlgebra
  have _ : IsScalarTower R (Localization.AtPrime p) (LocB R S p) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      change algebraMap S (LocB R S p) (algebraMap R S r) =
        fABHom R S p (algebraMap R (Localization.AtPrime p) r)
      exact (IsLocalization.map_eq (Submonoid.le_comap_map p.primeCompl) r).symm
  rw [← Localization.AtPrime.eq_maximalIdeal_iff_under_eq (I := p)]
  change ((crtQB p Q).comap (algebraMap (Localization.AtPrime p) (LocB R S p))).comap
    (algebraMap R (Localization.AtPrime p)) = p
  rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq R (Localization.AtPrime p) (LocB R S p),
    IsScalarTower.algebraMap_eq R S (LocB R S p), ← Ideal.comap_comap, crtQB_comap_S]
  exact (Ideal.LiesOver.over (p := p) (P := Q.1)).symm

private lemma crtQB_isMaximal {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] (p : Ideal R) [p.IsPrime] (Q : Ideal.primesOver p S) :
    (crtQB p Q).IsMaximal := by
  let _ : Algebra (Localization.AtPrime p) (LocB R S p) := (fABHom R S p).toAlgebra
  have _ : Module.Finite (Localization.AtPrime p) (LocB R S p) :=
    finite_algebra_of_localization (S := S) p
  have _ : (crtQB p Q).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (locMult R S p) (LocB R S p) Q.1 inferInstance
      (Set.disjoint_left.mpr fun _ hsM hsQ => locMult_le_primeCompl p Q hsM hsQ)
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap
    (R := Localization.AtPrime p) (S := LocB R S p) (crtQB p Q)
    ((crtQB_comap_A p Q).symm ▸ IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime p))

private lemma crtQB_coprime_pow {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] (p : Ideal R) [p.IsPrime] (n : ℕ) :
    Pairwise (fun Q1 Q2 : Ideal.primesOver p S =>
      IsCoprime ((crtQB p Q1) ^ n) ((crtQB p Q2) ^ n)) := by
  intro Q1 Q2 hne
  have hcop : IsCoprime (crtQB p Q1) (crtQB p Q2) :=
    isCoprime_of_isMaximal_ne (crtQB_isMaximal p Q1) (crtQB_isMaximal p Q2) fun h =>
      hne (Subtype.ext (by rw [← crtQB_comap_S p Q1, ← crtQB_comap_S p Q2, h]))
  exact (hcop.pow_left).pow_right

private lemma crt_exists_pow_le {R S : Type} [CommRing R] [IsNoetherianRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S]
    (p : Ideal R) [p.IsPrime] [Fintype (Ideal.primesOver p S)] :
    let J := (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map (fABHom R S p)
    ∃ d : ℕ, 1 ≤ d ∧
      (∀ (Q : Ideal.primesOver p S) (n : ℕ), J ^ n ≤ (crtQB p Q) ^ n) ∧
      (∀ n : ℕ, (⨅ Q : Ideal.primesOver p S, (crtQB p Q) ^ (d * n)) ≤ J ^ n) := by
  intro J
  let A := Localization.AtPrime p
  let mA := IsLocalRing.maximalIdeal A
  let B := LocB R S p
  let _ : Algebra A B := (fABHom R S p).toAlgebra
  have _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap S B (algebraMap R S r) = fABHom R S p (algebraMap R A r)
    exact (IsLocalization.map_eq (Submonoid.le_comap_map p.primeCompl) r).symm
  have _ : Module.Finite A B := finite_algebra_of_localization (S := S) p
  have _ : IsNoetherianRing A := IsLocalization.isNoetherianRing p.primeCompl A inferInstance
  have _ : IsNoetherianRing B := isNoetherianRing_of_module_finite (A := A)
  let _ : DecidableEq (Ideal.primesOver p S) := Classical.decEq _
  have hJ_le_QB : ∀ Q : Ideal.primesOver p S, J ≤ crtQB p Q := fun Q =>
    Ideal.map_le_iff_le_comap.mpr (le_of_eq (crtQB_comap_A p Q).symm)
  have hrad_J : J.radical = ⨅ Q : Ideal.primesOver p S, crtQB p Q := by
    rw [Ideal.radical_eq_sInf]
    apply le_antisymm
    · exact le_iInf fun Q => sInf_le ⟨hJ_le_QB Q, (crtQB_isMaximal p Q).isPrime⟩
    · refine le_sInf fun I ⟨hle, hIp⟩ => ?_
      have _ : I.IsPrime := hIp
      have hIA : I.comap (algebraMap A B) = mA :=
        ((IsLocalRing.maximalIdeal.isMaximal A).eq_of_le
          ((Ideal.comap_isPrime (algebraMap A B) I).ne_top)
          (Ideal.map_le_iff_le_comap.mp hle)).symm
      let Q₀ : Ideal S := I.comap (algebraMap S B)
      have _ : Q₀.IsPrime := Ideal.comap_isPrime (algebraMap S B) I
      have _ : Q₀.LiesOver p := by
        constructor
        change p = (I.comap (algebraMap S B)).comap (algebraMap R S)
        rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq R S B,
          IsScalarTower.algebraMap_eq R A B, ← Ideal.comap_comap, hIA]
        exact (Localization.AtPrime.under_maximalIdeal (I := p)).symm
      have hQeq : crtQB p (Ideal.primesOver.mk p Q₀) = I :=
        IsLocalization.map_under (locMult R S p) B I
      exact hQeq ▸ iInf_le (crtQB p) (Ideal.primesOver.mk p Q₀)
  have hfg_inf : (⨅ Q : Ideal.primesOver p S, crtQB p Q).FG := IsNoetherian.noetherian _
  obtain ⟨d₀, hd₀⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (le_of_eq hrad_J.symm) hfg_inf
  refine ⟨max d₀ 1, le_max_right d₀ 1, fun Q n => ideal_pow_mono (hJ_le_QB Q) n, fun n => ?_⟩
  have hinf_pow : (⨅ Q : Ideal.primesOver p S, (crtQB p Q) ^ (max d₀ 1 * n)) =
      (⨅ Q : Ideal.primesOver p S, crtQB p Q) ^ (max d₀ 1 * n) := by
    rw [iInf_eq_finset_inf,
      finset_inf_eq_prod_of_coprime Finset.univ (fun Q => (crtQB p Q) ^ (max d₀ 1 * n))
        (fun Q1 _ Q2 _ hne => crtQB_coprime_pow p (max d₀ 1 * n) hne),
      Finset.prod_pow,
      ← finset_inf_eq_prod_of_coprime Finset.univ (crtQB p)
        (fun Q1 _ Q2 _ hne => by simpa using crtQB_coprime_pow p 1 hne),
      ← iInf_eq_finset_inf]
  rw [hinf_pow, pow_mul]
  exact ideal_pow_mono ((Ideal.pow_le_pow_right (le_max_left d₀ 1)).trans hd₀) n

private lemma crt_eval_formula {R S : Type} [CommRing R] [IsNoetherianRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S] (p : Ideal R) [p.IsPrime]
    (Q : Ideal.primesOver p S) (n : ℕ) :
    letI : Algebra (Localization.AtPrime p) (LocB R S p) := (fABHom R S p).toAlgebra
    haveI : IsNoetherianRing (Localization.AtPrime p) :=
      IsLocalization.isNoetherianRing p.primeCompl (Localization.AtPrime p) inferInstance
    haveI : Module.Finite (Localization.AtPrime p) (LocB R S p) :=
      finite_algebra_of_localization (S := S) p
    ∀ (hle : IsLocalRing.maximalIdeal (Localization.AtPrime p) ^ n •
          (⊤ : Submodule (Localization.AtPrime p) (LocB R S p)) ≤
        ((crtQB p Q) ^ n).restrictScalars (Localization.AtPrime p))
      (x : AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime p)) (LocB R S p)),
      AdicCompletion.evalₐ (IsLocalRing.maximalIdeal (Localization.AtPrime Q.1)) n
          (crtMap p ((AdicCompletion.ofTensorProductEquivOfFiniteNoetherian
            (IsLocalRing.maximalIdeal (Localization.AtPrime p)) (LocB R S p)).symm x) Q) =
        quotAtPrimeEquiv Q.1 (locMult_le_primeCompl p Q) (crtQB p Q) rfl
          (crtQB_isMaximal p Q) n
          (Submodule.factor hle (AdicCompletion.eval
            (IsLocalRing.maximalIdeal (Localization.AtPrime p)) (LocB R S p) n x)) := by
  intro hle x
  let A := Localization.AtPrime p
  let mA := IsLocalRing.maximalIdeal A
  let B := LocB R S p
  let _ : Algebra A B := (fABHom R S p).toAlgebra
  have _ : IsNoetherianRing A := IsLocalization.isNoetherianRing p.primeCompl A inferInstance
  have _ : Module.Finite A B := finite_algebra_of_localization (S := S) p
  let eqTP := AdicCompletion.ofTensorProductEquivOfFiniteNoetherian mA B
  let eQn := quotAtPrimeEquiv Q.1 (locMult_le_primeCompl p Q) (crtQB p Q) rfl
    (crtQB_isMaximal p Q) n
  obtain ⟨t, rfl⟩ := eqTP.surjective x
  rw [LinearEquiv.symm_apply_apply]
  have hproj0 : eQn (Submodule.factor hle 0) = 0 := by
    rw [map_zero]; exact map_zero eQn
  have hproj_add : ∀ y1 y2, eQn (Submodule.factor hle (y1 + y2)) =
      eQn (Submodule.factor hle y1) + eQn (Submodule.factor hle y2) := fun y1 y2 => by
    rw [map_add]; exact map_add eQn _ _
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · rw [map_zero, map_zero, Pi.zero_apply, map_zero, map_zero]
    exact hproj0.symm
  · intro r b
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ mA n r)
    have hr_eval : AdicCompletion.evalₐ mA n r =
        AdicCompletion.evalₐ mA n (AdicCompletion.of mA A a) := by
      rw [AdicCompletion.evalₐ_of, ha]
    have hLHS : AdicCompletion.evalₐ (IsLocalRing.maximalIdeal (Localization.AtPrime Q.1)) n
        (crtMap p (r ⊗ₜ[A] b) Q) =
        Ideal.Quotient.mk ((IsLocalRing.maximalIdeal (Localization.AtPrime Q.1)) ^ n)
          (Localization.localRingHom p Q.1 (algebraMap R S)
            (Ideal.LiesOver.over (p := p) (P := Q.1)) a * fBQHom p Q b) := by
      rw [crtMap_tmul, map_mul, AdicCompletion.evalₐ_of]
      dsimp only [jQHom]
      rw [evalₐ_liftCompletionHom, hr_eval, AdicCompletion.evalₐ_of, quotLiftPow_mk, ← map_mul]
    have hRHS : eQn (Submodule.factor hle (AdicCompletion.eval mA B n (eqTP (r ⊗ₜ[A] b)))) =
        Ideal.Quotient.mk ((IsLocalRing.maximalIdeal (Localization.AtPrime Q.1)) ^ n)
          (Localization.localRingHom p Q.1 (algebraMap R S)
            (Ideal.LiesOver.over (p := p) (P := Q.1)) a * fBQHom p Q b) := by
      have htp : eqTP (r ⊗ₜ[A] b) = r • AdicCompletion.of mA B b := by
        simp [eqTP, AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_apply,
          AdicCompletion.ofTensorProduct_tmul]
      rw [htp, AdicCompletion.eval_apply, AdicCompletion.smul_eval,
        AdicCompletion.val_smul_eq_evalₐ_smul, hr_eval, AdicCompletion.evalₐ_of,
        ← AdicCompletion.eval_apply, AdicCompletion.eval_of]
      change eQn (Ideal.Quotient.mk ((crtQB p Q) ^ n) (a • b)) = _
      rw [quotAtPrimeEquiv_mk, Algebra.smul_def, map_mul]
      change Ideal.Quotient.mk _ (fBQHom p Q (fABHom R S p a) * fBQHom p Q b) = _
      rw [← RingHom.comp_apply (fBQHom p Q) (fABHom R S p) a, fBQHom_comp_fABHom]
    rw [hLHS, hRHS]
  · intro u v hu hv
    rw [map_add, Pi.add_apply, map_add, map_add, map_add, hproj_add, hu, hv]

private lemma crtMap_injective {R S : Type} [CommRing R] [IsNoetherianRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S]
    (p : Ideal R) [p.IsPrime] [Fintype (Ideal.primesOver p S)] :
    Function.Injective (crtMap (R := R) (S := S) p) := by
  let A := Localization.AtPrime p
  let mA := IsLocalRing.maximalIdeal A
  let B := LocB R S p
  let _ : Algebra A B := (fABHom R S p).toAlgebra
  have _ : IsNoetherianRing A := IsLocalization.isNoetherianRing p.primeCompl A inferInstance
  have _ : Module.Finite A B := finite_algebra_of_localization (S := S) p
  obtain ⟨d, hd_pos, hJn_le_QB, hinf_dn_le_Jn⟩ := crt_exists_pow_le (R := R) (S := S) p
  let eqTP := AdicCompletion.ofTensorProductEquivOfFiniteNoetherian mA B
  have hsmul_eq : ∀ n : ℕ,
      (mA ^ n • (⊤ : Submodule A B)) = ((mA.map (fABHom R S p)) ^ n).restrictScalars A :=
    fun n => by
    rw [smul_top_eq_ideal_map, Ideal.map_pow]; rfl
  intro t1 t2 h12
  suffices h0 : t1 - t2 = 0 from sub_eq_zero.mp h0
  have ht : crtMap p (t1 - t2) = 0 := by rw [map_sub, h12, sub_self]
  let t := t1 - t2
  change t = 0
  apply eqTP.injective
  rw [map_zero]
  apply AdicCompletion.ext
  intro n
  have hdn : AdicCompletion.eval mA B n (eqTP t) =
      AdicCompletion.transitionMap mA B (Nat.le_mul_of_pos_left n hd_pos)
        (AdicCompletion.eval mA B (d * n) (eqTP t)) :=
    (AdicCompletion.transitionMap_comp_eval_apply mA B _ _).symm
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval mA B (d * n) (eqTP t))
  have hb_mem : ∀ Q : Ideal.primesOver p S, b ∈ (crtQB p Q) ^ (d * n) := by
    intro Q
    let eQn := quotAtPrimeEquiv Q.1 (locMult_le_primeCompl p Q) (crtQB p Q) rfl
      (crtQB_isMaximal p Q) (d * n)
    have hle : mA ^ (d * n) • (⊤ : Submodule A B) ≤ ((crtQB p Q) ^ (d * n)).restrictScalars A := by
      rw [hsmul_eq (d * n)]; exact hJn_le_QB Q (d * n)
    have hQ0 := crt_eval_formula p Q (d * n) hle (eqTP t)
    rw [LinearEquiv.symm_apply_apply, ht, Pi.zero_apply, map_zero, ← hb] at hQ0
    have hmk0 : Ideal.Quotient.mk ((crtQB p Q) ^ (d * n)) b = 0 :=
      eQn.injective (hQ0.symm.trans (map_zero eQn).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
  have hb_Jn : b ∈ mA ^ n • (⊤ : Submodule A B) := by
    rw [hsmul_eq n]
    exact hinf_dn_le_Jn n (Ideal.mem_iInf.mpr hb_mem)
  rw [← AdicCompletion.eval_apply, hdn, ← hb]
  change Submodule.Quotient.mk (p := mA ^ n • (⊤ : Submodule A B)) b = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr hb_Jn

private lemma crt_lift_exists {R S : Type} [CommRing R] [IsNoetherianRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S]
    (p : Ideal R) [p.IsPrime] [Fintype (Ideal.primesOver p S)]
    (k : ℕ) (y : ∀ Q : Ideal.primesOver p S, LocalCompletion S Q.1) :
    ∃ b : LocB R S p, ∀ Q : Ideal.primesOver p S,
      quotAtPrimeEquiv Q.1 (locMult_le_primeCompl p Q) (crtQB p Q) rfl (crtQB_isMaximal p Q) k
        (Ideal.Quotient.mk ((crtQB p Q) ^ k) b) =
        AdicCompletion.evalₐ _ k (y Q) := by
  let eQn (Q : Ideal.primesOver p S) :=
    quotAtPrimeEquiv Q.1 (locMult_le_primeCompl p Q) (crtQB p Q) rfl (crtQB_isMaximal p Q) k
  let crt := Ideal.quotientInfRingEquivPiQuotient
    (fun Q : Ideal.primesOver p S => (crtQB p Q) ^ k) (crtQB_coprime_pow p k)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
    (crt.symm fun Q => (eQn Q).symm (AdicCompletion.evalₐ _ k (y Q)))
  refine ⟨b, fun Q => ?_⟩
  have h1 : crt (Ideal.Quotient.mk _ b) Q = (eQn Q).symm (AdicCompletion.evalₐ _ k (y Q)) := by
    rw [hb]; simp
  change Ideal.Quotient.mk ((crtQB p Q) ^ k) b = _ at h1
  rw [h1, RingEquiv.apply_symm_apply]

private lemma crt_diff_mem {R S : Type} [CommRing R] [IsNoetherianRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S]
    (p : Ideal R) [p.IsPrime] [Fintype (Ideal.primesOver p S)]
    {d m n : ℕ} (hmn : m ≤ n)
    (hinf : (⨅ Q : Ideal.primesOver p S, (crtQB p Q) ^ (d * m)) ≤
      ((IsLocalRing.maximalIdeal (Localization.AtPrime p)).map (fABHom R S p)) ^ m)
    (y : ∀ Q : Ideal.primesOver p S, LocalCompletion S Q.1) (bn bm : LocB R S p)
    (hbn : ∀ Q : Ideal.primesOver p S,
      quotAtPrimeEquiv Q.1 (locMult_le_primeCompl p Q) (crtQB p Q) rfl (crtQB_isMaximal p Q) (d * n)
        (Ideal.Quotient.mk ((crtQB p Q) ^ (d * n)) bn) =
        AdicCompletion.evalₐ _ (d * n) (y Q))
    (hbm : ∀ Q : Ideal.primesOver p S,
      quotAtPrimeEquiv Q.1 (locMult_le_primeCompl p Q) (crtQB p Q) rfl (crtQB_isMaximal p Q) (d * m)
        (Ideal.Quotient.mk ((crtQB p Q) ^ (d * m)) bm) =
        AdicCompletion.evalₐ _ (d * m) (y Q)) :
    letI : Algebra (Localization.AtPrime p) (LocB R S p) := (fABHom R S p).toAlgebra
    bn - bm ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) ^ m •
      (⊤ : Submodule (Localization.AtPrime p) (LocB R S p)) := by
  let _ : Algebra (Localization.AtPrime p) (LocB R S p) := (fABHom R S p).toAlgebra
  have hdiff_Q : ∀ Q : Ideal.primesOver p S, bn - bm ∈ (crtQB p Q) ^ (d * m) := by
    intro Q
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    apply (quotAtPrimeEquiv Q.1 (locMult_le_primeCompl p Q) (crtQB p Q) rfl
      (crtQB_isMaximal p Q) (d * m)).injective
    rw [hbm Q, ← factorPow_evalₐ _ (Nat.mul_le_mul_left d hmn) (y Q), ← hbn Q,
      quotAtPrimeEquiv_mk, quotAtPrimeEquiv_mk]
    rfl
  rw [smul_top_eq_ideal_map, Ideal.map_pow]
  exact hinf (Ideal.mem_iInf.mpr hdiff_Q)

private lemma crtMap_surjective {R S : Type} [CommRing R] [IsNoetherianRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S]
    (p : Ideal R) [p.IsPrime] [Fintype (Ideal.primesOver p S)] :
    Function.Surjective (crtMap (R := R) (S := S) p) := by
  let A := Localization.AtPrime p
  let mA := IsLocalRing.maximalIdeal A
  let B := LocB R S p
  let _ : Algebra A B := (fABHom R S p).toAlgebra
  have _ : IsNoetherianRing A := IsLocalization.isNoetherianRing p.primeCompl A inferInstance
  have _ : Module.Finite A B := finite_algebra_of_localization (S := S) p
  obtain ⟨d, hd_pos, hJn_le_QB, hinf_dn_le_Jn⟩ := crt_exists_pow_le (R := R) (S := S) p
  let eqTP := AdicCompletion.ofTensorProductEquivOfFiniteNoetherian mA B
  intro y
  choose b hb using fun n => crt_lift_exists (R := R) (S := S) p (d * n) y
  let x : AdicCompletion mA B :=
    ⟨fun n => Submodule.Quotient.mk (p := mA ^ n • (⊤ : Submodule A B)) (b n),
     fun {m n} hmn => by
       change Submodule.Quotient.mk (p := mA ^ m • (⊤ : Submodule A B)) (b n) =
         Submodule.Quotient.mk (p := mA ^ m • (⊤ : Submodule A B)) (b m)
       rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
       exact crt_diff_mem p hmn (hinf_dn_le_Jn m) y (b n) (b m) (hb n) (hb m)⟩
  refine ⟨eqTP.symm x, funext fun Q => AdicCompletion.ext_evalₐ fun n => ?_⟩
  have hle : mA ^ n • (⊤ : Submodule A B) ≤ ((crtQB p Q) ^ n).restrictScalars A := by
    rw [smul_top_eq_ideal_map, Ideal.map_pow]; exact hJn_le_QB Q n
  rw [crt_eval_formula p Q n hle x]
  change quotAtPrimeEquiv Q.1 (locMult_le_primeCompl p Q) (crtQB p Q) rfl (crtQB_isMaximal p Q) n
      (Ideal.Quotient.mk ((crtQB p Q) ^ n) (b n)) = _
  rw [← factorPow_evalₐ _ (Nat.le_mul_of_pos_left n hd_pos) (y Q), ← hb n Q,
    quotAtPrimeEquiv_mk, quotAtPrimeEquiv_mk]
  rfl

/-! ### Section 4: Finite-Domain Fraction Field Generation and Field Automorphism Bound -/

private lemma exists_inv_mem_span_of_isIntegral {A B K L : Type*}
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A L] [IsScalarTower A B L]
    [Algebra K L] [IsScalarTower A K L]
    (hB : ∀ b : B, IsIntegral A b) (b : B) (hb : b ≠ 0) :
    ∃ (a : A) (c : B), a ≠ 0 ∧ (algebraMap B L b)⁻¹ =
      (algebraMap A L a)⁻¹ * algebraMap B L c := by
  have hint : IsIntegral A b := hB b
  rcases hint with ⟨P, hP_monic, hPb⟩
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  obtain ⟨Q, hPQ, hQ0⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP_ne 0
  have hQb : Polynomial.aeval b Q = 0 := by
    have h0 : Polynomial.aeval b
        ((Polynomial.X - Polynomial.C 0) ^ P.rootMultiplicity 0 * Q) = 0 := by
      rw [← hPQ]; exact hPb
    rw [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_zero, sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hb)
  have hQ_coeff0 : Q.coeff 0 ≠ 0 := by
    intro hc0
    apply hQ0
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, hc0]
  let R : Polynomial A := Q.divX
  have hQR : Polynomial.C (Q.coeff 0) + Polynomial.X * R = Q := by
    rw [add_comm]; exact Polynomial.X_mul_divX_add Q
  have hrel : algebraMap A B (Q.coeff 0) + b * Polynomial.aeval b R = 0 := by
    have := congrArg (Polynomial.aeval b) hQR
    rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hQb] at this
    exact this
  refine ⟨-(Q.coeff 0), Polynomial.aeval b R, neg_ne_zero.mpr hQ_coeff0, ?_⟩
  have hbL : algebraMap B L b ≠ 0 :=
    (map_ne_zero_iff (algebraMap B L) (IsFractionRing.injective B L)).mpr hb
  have haL : algebraMap A L (-(Q.coeff 0)) ≠ 0 := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr
      ((map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr
        (neg_ne_zero.mpr hQ_coeff0))
  have hrelL : algebraMap B L b * algebraMap B L (Polynomial.aeval b R) =
      algebraMap A L (-(Q.coeff 0)) := by
    rw [← map_mul, map_neg, IsScalarTower.algebraMap_apply A B L]
    have h1 := congrArg (algebraMap B L) hrel
    rw [map_add, map_zero] at h1
    exact eq_neg_of_add_eq_zero_right h1
  rw [eq_comm, inv_mul_eq_iff_eq_mul₀ haL]
  apply mul_left_cancel₀ hbL
  rw [mul_left_comm, mul_inv_cancel₀ hbL, mul_one, hrelL]

private lemma eq_inv_mul_algebraMap_of_isIntegral {A B K L : Type*}
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A L] [IsScalarTower A B L]
    [Algebra K L] [IsScalarTower A K L]
    (hB : ∀ b : B, IsIntegral A b) (x : L) :
    ∃ (a : A) (c : B), a ≠ 0 ∧ x = (algebraMap K L (algebraMap A K a))⁻¹ * algebraMap B L c := by
  obtain ⟨⟨num, den, hden⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors B) x
  have hden0 : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden
  obtain ⟨a, c, ha0, hinv⟩ := exists_inv_mem_span_of_isIntegral (K := K) (L := L) hB den hden0
  refine ⟨a, num * c, ha0, ?_⟩
  dsimp only
  rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv, hinv, map_mul,
    IsScalarTower.algebraMap_apply A K L]
  ring

private lemma card_aut_le_finrank_field (K E : Type*) [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] :
    Nat.card (E ≃ₐ[K] E) ≤ Module.finrank K E := by
  have hfix : Module.finrank (IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E))) E =
      Nat.card (E ≃ₐ[K] E) := by
    rw [IntermediateField.finrank_fixedField_eq_card]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  rw [← hfix]
  have hmul := Module.finrank_mul_finrank K
    (IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E))) E
  have hpos : 0 < Module.finrank K (IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E))) :=
    Module.finrank_pos
  calc Module.finrank (IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E))) E
      = 1 * Module.finrank (IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E))) E :=
        (one_mul _).symm
    _ ≤ Module.finrank K (IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E))) *
        Module.finrank (IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E))) E :=
        Nat.mul_le_mul_right _ hpos
    _ = Module.finrank K E := hmul

private lemma adicCompletion_of_injective_of_isLocalRing {A : Type*} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] :
    Function.Injective (AdicCompletion.of (IsLocalRing.maximalIdeal A) A) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [IsHausdorff.eq_iff_smodEq (I := IsLocalRing.maximalIdeal A)]
  intro n
  rw [SModEq.zero]
  have := congrArg (AdicCompletion.eval (IsLocalRing.maximalIdeal A) A n) ha
  rw [AdicCompletion.eval_of, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  exact this

/-! ### Section 5: Modular Galois Completion Lifts & Base-Change Equivalence -/

private lemma comap_galRestrict_of_smul
    {R S F L : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L]
    [IsIntegralClosure S R L]
    {p : Ideal R} [p.IsPrime] {σ : L ≃ₐ[F] L} {Q1 Q2 : Ideal.primesOver p S} (h : σ • Q1 = Q2) :
    Q1.1 = Q2.1.comap (galRestrict R F L S σ).toRingHom := by
  have hmap : Q2.1 = Q1.1.map (galRestrict R F L S σ).toRingHom := by
    rw [← h, Ideal.coe_smul_primesOver_eq_map_galRestrict (A := R) (K := F) (L := L)]; rfl
  rw [hmap]
  exact (Ideal.comap_map_of_bijective _ (galRestrict R F L S σ).bijective).symm

private noncomputable abbrev σLocHom
    {R S F L : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L]
    [IsIntegralClosure S R L]
    {p : Ideal R} [p.IsPrime] {σ : L ≃ₐ[F] L} {Q1 Q2 : Ideal.primesOver p S} (h : σ • Q1 = Q2) :
    Localization.AtPrime Q1.1 →+* Localization.AtPrime Q2.1 :=
  Localization.localRingHom Q1.1 Q2.1 (galRestrict R F L S σ).toRingHom
    (comap_galRestrict_of_smul h)

private noncomputable def σHatHom
    {R S F L : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L]
    [IsIntegralClosure S R L]
    {p : Ideal R} [p.IsPrime] {σ : L ≃ₐ[F] L} {Q1 Q2 : Ideal.primesOver p S} (h : σ • Q1 = Q2) :
    LocalCompletion S Q1.1 →+* LocalCompletion S Q2.1 :=
  liftCompletionHom (σLocHom (R := R) (F := F) (L := L) h)
    (isLocalHom_map_maximalIdeal_le (σLocHom (R := R) (F := F) (L := L) h))

private lemma σHatHom_comp_jQHom
    {R S F L : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L]
    [IsIntegralClosure S R L]
    {p : Ideal R} [p.IsPrime] {σ : L ≃ₐ[F] L} {Q1 Q2 : Ideal.primesOver p S} (h : σ • Q1 = Q2) :
    (σHatHom (R := R) (F := F) (L := L) h).comp (jQHom p Q1) = jQHom p Q2 := by
  dsimp only [σHatHom, jQHom]
  rw [liftCompletionHom_comp]
  congr 1
  apply IsLocalization.ringHom_ext p.primeCompl
  refine RingHom.ext fun r => ?_
  dsimp only [RingHom.comp_apply, σLocHom]
  rw [Localization.localRingHom_to_map, Localization.localRingHom_to_map,
    Localization.localRingHom_to_map]
  congr 1
  exact (galRestrict R F L S σ).commutes r

private noncomputable def σHatEquiv
    {R S F L : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L]
    [IsIntegralClosure S R L]
    {p : Ideal R} [p.IsPrime] {σ : L ≃ₐ[F] L} {Q1 Q2 : Ideal.primesOver p S} (h : σ • Q1 = Q2) :
    LocalCompletion S Q1.1 ≃+* LocalCompletion S Q2.1 := by
  have hinv : σ⁻¹ • Q2 = Q1 := by rw [← h, inv_smul_smul]
  refine RingEquiv.ofRingHom (σHatHom (R := R) (F := F) (L := L) h)
    (σHatHom (R := R) (F := F) (L := L) hinv) ?_ ?_
  · dsimp only [σHatHom]
    rw [liftCompletionHom_comp]
    have hloc_id : (σLocHom (R := R) (F := F) (L := L) h).comp
        (σLocHom (R := R) (F := F) (L := L) hinv) = RingHom.id _ := by
      apply IsLocalization.ringHom_ext Q2.1.primeCompl
      refine RingHom.ext fun s => ?_
      dsimp only [RingHom.comp_apply, RingHom.id_apply, σLocHom]
      rw [Localization.localRingHom_to_map, Localization.localRingHom_to_map]
      congr 1
      change galRestrict R F L S σ (galRestrict R F L S σ⁻¹ s) = s
      rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    rw [show liftCompletionHom ((σLocHom (R := R) (F := F) (L := L) h).comp
          (σLocHom (R := R) (F := F) (L := L) hinv)) _ =
        liftCompletionHom (RingHom.id _) (by rw [Ideal.map_id]) by congr 1,
      liftCompletionHom_id]
  · dsimp only [σHatHom]
    rw [liftCompletionHom_comp]
    have hloc_id : (σLocHom (R := R) (F := F) (L := L) hinv).comp
        (σLocHom (R := R) (F := F) (L := L) h) = RingHom.id _ := by
      apply IsLocalization.ringHom_ext Q1.1.primeCompl
      refine RingHom.ext fun s => ?_
      dsimp only [RingHom.comp_apply, RingHom.id_apply, σLocHom]
      rw [Localization.localRingHom_to_map, Localization.localRingHom_to_map]
      congr 1
      change galRestrict R F L S σ⁻¹ (galRestrict R F L S σ s) = s
      rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [show liftCompletionHom ((σLocHom (R := R) (F := F) (L := L) hinv).comp
          (σLocHom (R := R) (F := F) (L := L) h)) _ =
        liftCompletionHom (RingHom.id _) (by rw [Ideal.map_id]) by congr 1,
      liftCompletionHom_id]

private lemma fABHom_injective (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (hRS_inj : Function.Injective (algebraMap R S)) (p : Ideal R) [p.IsPrime] :
    Function.Injective (fABHom R S p) := by
  let A := Localization.AtPrime p
  let B := LocB R S p
  intro x y hxy
  obtain ⟨⟨r1, s1, hs1⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
  obtain ⟨⟨r2, s2, hs2⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl y
  dsimp only at hxy ⊢
  have h1 : IsLocalization.mk' B (algebraMap R S r1)
        ⟨algebraMap R S s1, Submonoid.mem_map_of_mem (algebraMap R S) hs1⟩ =
      IsLocalization.mk' B (algebraMap R S r2)
        ⟨algebraMap R S s2, Submonoid.mem_map_of_mem (algebraMap R S) hs2⟩ := by
    have hm1 : fABHom R S p (IsLocalization.mk' A r1 ⟨s1, hs1⟩) =
        IsLocalization.mk' B (algebraMap R S r1)
          ⟨algebraMap R S s1, Submonoid.mem_map_of_mem (algebraMap R S) hs1⟩ :=
      IsLocalization.map_mk' (Submonoid.le_comap_map p.primeCompl) r1 ⟨s1, hs1⟩
    have hm2 : fABHom R S p (IsLocalization.mk' A r2 ⟨s2, hs2⟩) =
        IsLocalization.mk' B (algebraMap R S r2)
          ⟨algebraMap R S s2, Submonoid.mem_map_of_mem (algebraMap R S) hs2⟩ :=
      IsLocalization.map_mk' (Submonoid.le_comap_map p.primeCompl) r2 ⟨s2, hs2⟩
    rw [← hm1, ← hm2, hxy]
  rw [IsLocalization.mk'_eq_iff_eq] at h1 ⊢
  rcases (IsLocalization.eq_iff_exists (locMult R S p) B).mp h1 with ⟨⟨_, t, ht, rfl⟩, heq⟩
  simp only [← map_mul] at heq
  exact (IsLocalization.eq_iff_exists p.primeCompl A).mpr ⟨⟨t, ht⟩, hRS_inj heq⟩

private lemma diagJ_injective {R S : Type} [CommRing R] [IsNoetherianRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S]
    (hRS_inj : Function.Injective (algebraMap R S))
    (p : Ideal R) [p.IsPrime] [Fintype (Ideal.primesOver p S)] :
    Function.Injective (RingHom.pi (jQHom (S := S) p)) := by
  let A := Localization.AtPrime p
  let mA := IsLocalRing.maximalIdeal A
  let B := LocB R S p
  let Rhat := LocalCompletion R p
  let _ : Algebra A B := (fABHom R S p).toAlgebra
  have _ : IsNoetherianRing A := IsLocalization.isNoetherianRing p.primeCompl A inferInstance
  have _ : Module.Finite A B := finite_algebra_of_localization (S := S) p
  have hAB_inj : Function.Injective (algebraMap A B) := fABHom_injective R S hRS_inj p
  have hflat : Function.Injective (LinearMap.lTensor Rhat (Algebra.linearMap A B)) :=
    AdicCompletion.tensor_map_id_left_injective_of_injective mA hAB_inj
  intro r1 r2 h
  have hΦ1 : ∀ r : Rhat, crtMap (R := R) (S := S) p (r ⊗ₜ[A] (1 : B)) =
      RingHom.pi (jQHom (S := S) p) r := fun r => funext fun Q => by
    rw [crtMap_tmul, map_one]
    change jQHom p Q r * algebraMap (Localization.AtPrime Q.1) (LocalCompletion S Q.1) 1 = _
    rw [map_one, mul_one]; rfl
  have htp : r1 ⊗ₜ[A] (1 : B) = r2 ⊗ₜ[A] (1 : B) :=
    crtMap_injective p (by rw [hΦ1, hΦ1, h])
  have h2 : (LinearMap.lTensor Rhat (Algebra.linearMap A B)) (r1 ⊗ₜ[A] (1 : A)) =
      (LinearMap.lTensor Rhat (Algebra.linearMap A B)) (r2 ⊗ₜ[A] (1 : A)) := by
    simpa [LinearMap.lTensor_tmul] using htp
  simpa using congrArg (TensorProduct.rid A Rhat) (hflat h2)

private lemma primesOver_isPretransitive
    (R S F L : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L] [IsGalois F L]
    [IsIntegralClosure S R L] (p : Ideal R) [p.IsPrime] :
    MulAction.IsPretransitive (L ≃ₐ[F] L) (Ideal.primesOver p S) := by
  refine ⟨fun Q1 Q2 => ?_⟩
  have hmap : ∃ σ : L ≃ₐ[F] L, Ideal.map (galRestrict R F L S σ) Q1.1 = Q2.1 := by
    have _ : Finite (L ≃ₐ[F] L) := inferInstance
    let _ : MulSemiringAction (L ≃ₐ[F] L) S := IsIntegralClosure.MulSemiringAction R F L S
    have _ : SMulCommClass (L ≃ₐ[F] L) R S := ⟨fun σ r s => by
      change galRestrict R F L S σ (r • s) = r • galRestrict R F L S σ s
      rw [map_smul]⟩
    have _ : Algebra.IsInvariant R S (L ≃ₐ[F] L) := Algebra.isInvariant_of_isGalois R F L S
    obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq R S (L ≃ₐ[F] L) Q1.1 Q2.1
      ((Q1.1.over_def p).symm.trans (Q2.1.over_def p))
    refine ⟨σ, ?_⟩
    rw [hσ]
    ext x
    rw [Ideal.mem_map_iff_of_surjective _ (galRestrict R F L S σ).surjective]
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ Ideal.smul_mem_pointwise_smul_iff.mpr hy,
      fun hx => ⟨σ⁻¹ • x, Ideal.mem_pointwise_smul_iff_inv_smul_mem.mp hx, smul_inv_smul σ x⟩⟩
  obtain ⟨σ, hσ⟩ := hmap
  exact ⟨σ, Subtype.ext (by
    rw [Ideal.coe_smul_primesOver_eq_map_galRestrict (A := R) (K := F) (L := L)]
    exact hσ)⟩

private lemma jQHom_injective
    (R S F L : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L] [IsGalois F L]
    [IsIntegralClosure S R L]
    (p : Ideal R) [p.IsPrime] [Fintype (Ideal.primesOver p S)] :
    ∀ Q : Ideal.primesOver p S, Function.Injective (jQHom (S := S) p Q) := by
  have hdiagJ_inj : Function.Injective (RingHom.pi (jQHom (S := S) p)) :=
    diagJ_injective (algebraMap_RS_injective R S F L) p
  have _ : MulAction.IsPretransitive (L ≃ₐ[F] L) (Ideal.primesOver p S) :=
    primesOver_isPretransitive R S F L p
  intro Q
  rw [injective_iff_map_eq_zero]
  intro r hr
  apply hdiagJ_inj
  rw [map_zero]
  funext Q'
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (L ≃ₐ[F] L) Q Q'
  have h1 := congrFun (congrArg DFunLike.coe (σHatHom_comp_jQHom (R := R) (F := F) (L := L) hσ)) r
  change jQHom p Q' r = 0
  rw [← h1, RingHom.comp_apply, hr, map_zero]

private lemma localCompletion_isIntegral {R S : Type} [CommRing R] [IsNoetherianRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S]
    (p : Ideal R) [p.IsPrime] [Fintype (Ideal.primesOver p S)]
    (Q : Ideal.primesOver p S) (x : LocalCompletion S Q.1) :
    letI : Algebra (LocalCompletion R p) (LocalCompletion S Q.1) := (jQHom p Q).toAlgebra
    IsIntegral (LocalCompletion R p) x := by
  let A := Localization.AtPrime p
  let B := LocB R S p
  let Rhat := LocalCompletion R p
  let _ : Algebra A B := (fABHom R S p).toAlgebra
  let _ : Algebra Rhat (LocalCompletion S Q.1) := (jQHom p Q).toAlgebra
  have _ : Module.Finite A B := finite_algebra_of_localization (S := S) p
  let evQ : TensorProduct A Rhat B →ₗ[Rhat] LocalCompletion S Q.1 :=
    { toFun := fun t => crtMap p t Q
      map_add' := fun u v => by simp [map_add]
      map_smul' := fun r t => by
        dsimp only [RingHom.id_apply]
        refine TensorProduct.induction_on t ?_ ?_ ?_
        · simp
        · intro r' b
          change crtMap p ((r * r') ⊗ₜ[A] b) Q = jQHom p Q r * crtMap p (r' ⊗ₜ[A] b) Q
          rw [crtMap_tmul, crtMap_tmul, map_mul, mul_assoc]
        · intro u v hu hv
          rw [smul_add, map_add, Pi.add_apply, hu, hv, map_add, Pi.add_apply, smul_add] }
  have hevQ_surj : Function.Surjective evQ := fun z => by
    let _ : DecidableEq (Ideal.primesOver p S) := Classical.decEq _
    obtain ⟨t, ht⟩ := crtMap_surjective (R := R) (S := S) p (Pi.single Q z)
    exact ⟨t, by simpa [evQ] using congrFun ht Q⟩
  have _ : Module.Finite Rhat (LocalCompletion S Q.1) := Module.Finite.of_surjective evQ hevQ_surj
  exact Algebra.IsIntegral.isIntegral x

private noncomputable def ιFHom (R F : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (p : Ideal R) [p.IsPrime] [IsDomain (LocalCompletion R p)] :
    F →+* FractionRing (LocalCompletion R p) :=
  let A := Localization.AtPrime p
  let Rhat := LocalCompletion R p
  haveI : IsNoetherianRing A := IsLocalization.isNoetherianRing p.primeCompl A inferInstance
  IsFractionRing.lift
    (g := (algebraMap Rhat (FractionRing Rhat)).comp ((algebraMap A Rhat).comp (algebraMap R A)))
    ((IsFractionRing.injective Rhat (FractionRing Rhat)).comp
      (adicCompletion_of_injective_of_isLocalRing.comp
        (IsLocalization.injective A (Ideal.primeCompl_le_nonZeroDivisors p))))

private noncomputable def jFQHom
    (R S F L : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L] [IsGalois F L]
    [IsIntegralClosure S R L]
    (p : Ideal R) [p.IsPrime] [Fintype (Ideal.primesOver p S)]
    [IsDomain (LocalCompletion R p)]
    (Q : Ideal.primesOver p S) [IsDomain (LocalCompletion S Q.1)] :
    FractionRing (LocalCompletion R p) →+* FractionRing (LocalCompletion S Q.1) :=
  IsFractionRing.lift
    (g := (algebraMap (LocalCompletion S Q.1) (FractionRing (LocalCompletion S Q.1))).comp
      (jQHom p Q))
    ((IsFractionRing.injective (LocalCompletion S Q.1) (FractionRing (LocalCompletion S Q.1))).comp
      (jQHom_injective R S F L p Q))

private lemma jFQHom_algebraMap
    (R S F L : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L] [IsGalois F L]
    [IsIntegralClosure S R L]
    (p : Ideal R) [p.IsPrime] [Fintype (Ideal.primesOver p S)]
    [IsDomain (LocalCompletion R p)]
    (Q : Ideal.primesOver p S) [IsDomain (LocalCompletion S Q.1)]
    (r : LocalCompletion R p) :
    jFQHom R S F L p Q (algebraMap (LocalCompletion R p) (FractionRing (LocalCompletion R p)) r) =
      algebraMap (LocalCompletion S Q.1) (FractionRing (LocalCompletion S Q.1)) (jQHom p Q r) :=
  IsFractionRing.lift_algebraMap
    (g := (algebraMap (LocalCompletion S Q.1) (FractionRing (LocalCompletion S Q.1))).comp
      (jQHom p Q))
    ((IsFractionRing.injective (LocalCompletion S Q.1) (FractionRing (LocalCompletion S Q.1))).comp
      (jQHom_injective R S F L p Q)) r

private noncomputable def ιLQHom
    (R S L : Type) [CommRing R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    [Field L] [Algebra S L] [IsFractionRing S L]
    (p : Ideal R) [p.IsPrime]
    (Q : Ideal.primesOver p S) [IsDomain (LocalCompletion S Q.1)] :
    L →+* FractionRing (LocalCompletion S Q.1) :=
  haveI : IsNoetherianRing S := isNoetherianRing_of_module_finite (A := R)
  haveI : IsNoetherianRing (Localization.AtPrime Q.1) :=
    IsLocalization.isNoetherianRing Q.1.primeCompl _ inferInstance
  IsFractionRing.lift
    (g := (algebraMap (LocalCompletion S Q.1) (FractionRing (LocalCompletion S Q.1))).comp
      ((algebraMap (Localization.AtPrime Q.1) (LocalCompletion S Q.1)).comp
        (algebraMap S (Localization.AtPrime Q.1))))
    ((IsFractionRing.injective (LocalCompletion S Q.1) (FractionRing (LocalCompletion S Q.1))).comp
      (adicCompletion_of_injective_of_isLocalRing.comp
        (IsLocalization.injective (Localization.AtPrime Q.1)
          (Ideal.primeCompl_le_nonZeroDivisors Q.1))))

private lemma ιLQHom_comp_algebraMap
    (R S F L : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L] [IsGalois F L]
    [IsIntegralClosure S R L]
    (p : Ideal R) [p.IsPrime] [Fintype (Ideal.primesOver p S)]
    [IsDomain (LocalCompletion R p)]
    (Q : Ideal.primesOver p S) [IsDomain (LocalCompletion S Q.1)] :
    (ιLQHom R S L p Q).comp (algebraMap F L) =
      (jFQHom R S F L p Q).comp (ιFHom R F p) := by
  apply IsFractionRing.ringHom_ext (A := R)
  intro r
  simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply R F L,
    IsScalarTower.algebraMap_apply R S L, ιLQHom, ιFHom, jFQHom, IsFractionRing.lift_algebraMap]
  congr 1
  change AdicCompletion.of _ _ (algebraMap S (Localization.AtPrime Q.1) (algebraMap R S r)) =
    jQHom p Q (AdicCompletion.of _ _ (algebraMap R (Localization.AtPrime p) r))
  dsimp only [jQHom]
  rw [liftCompletionHom_of, Localization.localRingHom_to_map]

private noncomputable def ιAHom (R F : Type) [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] (p : Ideal R) [p.IsPrime] :
    Localization.AtPrime p →+* F :=
  IsLocalization.lift (M := p.primeCompl) (g := algebraMap R F) fun ⟨r, hr⟩ =>
    ((map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr
      fun (h : r = 0) => hr (h ▸ p.zero_mem)).isUnit

private noncomputable def ιBHom (R S F L : Type) [CommRing R] [IsDomain R]
    [CommRing S] [Algebra R S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L]
    (p : Ideal R) [p.IsPrime] : LocB R S p →+* L :=
  IsLocalization.lift (M := locMult R S p) (g := algebraMap S L) fun ⟨_, r, hr, rfl⟩ => by
    rw [← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R F L]
    exact ((map_ne_zero_iff (algebraMap F L) (algebraMap F L).injective).mpr
      ((map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr
        fun (h : r = 0) => hr (h ▸ p.zero_mem))).isUnit

private noncomputable def fracBridgeBilPoly
    (A B Rhat F Fhat L : Type)
    [CommRing A] [CommRing B] [Algebra A B] [CommRing Rhat] [Algebra A Rhat]
    [Field F] [Field Fhat] [Algebra F Fhat] [Field L] [Algebra F L]
    (ιA : A →+* F) (ιB : B →+* L) (jR : Rhat →+* Fhat)
    (hιB_AB : ιB.comp (algebraMap A B) = (algebraMap F L).comp ιA)
    (hιF_A : (algebraMap F Fhat).comp ιA = jR.comp (algebraMap A Rhat)) :
    letI : Module A (TensorProduct F Fhat L) :=
      Module.compHom (TensorProduct F Fhat L) ιA
    Rhat →ₗ[A] B →ₗ[A] TensorProduct F Fhat L := by
  let _ : Module A (TensorProduct F Fhat L) :=
    Module.compHom (TensorProduct F Fhat L) ιA
  refine
    { toFun := fun r =>
        ({ toFun := fun b => (jR r) ⊗ₜ[F] (ιB b)
           map_add' := fun b1 b2 => by rw [map_add, TensorProduct.tmul_add]
           map_smul' := fun a b => by
             dsimp only [RingHom.id_apply]
             rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply ιB (algebraMap A B) a, hιB_AB,
               RingHom.comp_apply, ← Algebra.smul_def, TensorProduct.tmul_smul]; rfl } :
          B →ₗ[A] TensorProduct F Fhat L)
      map_add' := fun r1 r2 => by
        apply LinearMap.ext; intro b; simp [TensorProduct.add_tmul]
      map_smul' := fun a r => by
        apply LinearMap.ext; intro b
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply jR (algebraMap A Rhat) a,
          ← hιF_A, RingHom.comp_apply, ← Algebra.smul_def (R := F) (A := Fhat),
          ← TensorProduct.smul_tmul']; rfl }

private noncomputable def fracBridgePoly
    (A B Rhat F Fhat L : Type)
    [CommRing A] [CommRing B] [Algebra A B] [CommRing Rhat] [Algebra A Rhat]
    [Field F] [Field Fhat] [Algebra F Fhat] [Field L] [Algebra F L]
    (ιA : A →+* F) (ιB : B →+* L) (jR : Rhat →+* Fhat)
    (hιB_AB : ιB.comp (algebraMap A B) = (algebraMap F L).comp ιA)
    (hιF_A : (algebraMap F Fhat).comp ιA = jR.comp (algebraMap A Rhat)) :
    TensorProduct A Rhat B →+ TensorProduct F Fhat L :=
  letI : Module A (TensorProduct F Fhat L) :=
    Module.compHom (TensorProduct F Fhat L) ιA
  (TensorProduct.lift (fracBridgeBilPoly A B Rhat F Fhat L ιA ιB jR hιB_AB hιF_A)).toAddMonoidHom

private lemma fracBridgePoly_tmul
    (A B Rhat F Fhat L : Type)
    [CommRing A] [CommRing B] [Algebra A B] [CommRing Rhat] [Algebra A Rhat]
    [Field F] [Field Fhat] [Algebra F Fhat] [Field L] [Algebra F L]
    (ιA : A →+* F) (ιB : B →+* L) (jR : Rhat →+* Fhat)
    (hιB_AB : ιB.comp (algebraMap A B) = (algebraMap F L).comp ιA)
    (hιF_A : (algebraMap F Fhat).comp ιA = jR.comp (algebraMap A Rhat))
    (r : Rhat) (b : B) :
    fracBridgePoly A B Rhat F Fhat L ιA ιB jR hιB_AB hιF_A (r ⊗ₜ[A] b) =
      (jR r) ⊗ₜ[F] (ιB b) := by
  let _ : Module A (TensorProduct F Fhat L) :=
    Module.compHom (TensorProduct F Fhat L) ιA
  exact TensorProduct.lift.tmul
    (f' := fracBridgeBilPoly A B Rhat F Fhat L ιA ιB jR hιB_AB hιF_A) r b

private lemma fracBridge_hιB_AB
    (R S F L : Type) [CommRing R] [IsDomain R]
    [CommRing S] [Algebra R S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L]
    (p : Ideal R) [p.IsPrime] :
    letI : Algebra (Localization.AtPrime p) (LocB R S p) := (fABHom R S p).toAlgebra
    (ιBHom R S F L p).comp (algebraMap (Localization.AtPrime p) (LocB R S p)) =
      (algebraMap F L).comp (ιAHom R F p) := by
  apply IsLocalization.ringHom_ext p.primeCompl
  refine RingHom.ext fun r => ?_
  change ιBHom R S F L p (fABHom R S p (algebraMap R (Localization.AtPrime p) r)) =
    algebraMap F L (ιAHom R F p (algebraMap R (Localization.AtPrime p) r))
  dsimp only [ιBHom, fABHom, ιAHom]
  rw [IsLocalization.map_eq (Submonoid.le_comap_map p.primeCompl) r,
    IsLocalization.lift_eq, IsLocalization.lift_eq,
    ← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R F L]

private lemma fracBridge_hιF_A
    (R F : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (p : Ideal R) [p.IsPrime] [IsDomain (LocalCompletion R p)] :
    letI : Algebra F (FractionRing (LocalCompletion R p)) := (ιFHom R F p).toAlgebra
    (algebraMap F (FractionRing (LocalCompletion R p))).comp (ιAHom R F p) =
      (algebraMap (LocalCompletion R p) (FractionRing (LocalCompletion R p))).comp
        (algebraMap (Localization.AtPrime p) (LocalCompletion R p)) := by
  apply IsLocalization.ringHom_ext p.primeCompl
  refine RingHom.ext fun r => ?_
  change ιFHom R F p (ιAHom R F p (algebraMap R (Localization.AtPrime p) r)) =
    algebraMap (LocalCompletion R p) (FractionRing (LocalCompletion R p))
      (algebraMap (Localization.AtPrime p) (LocalCompletion R p)
        (algebraMap R (Localization.AtPrime p) r))
  dsimp only [ιAHom, ιFHom]
  rw [IsLocalization.lift_eq, IsFractionRing.lift_algebraMap]; rfl

private lemma ιLQHom_comp_ιBHom
    (R S F L : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L]
    (p : Ideal R) [p.IsPrime]
    (Q : Ideal.primesOver p S) [IsDomain (LocalCompletion S Q.1)] :
    (ιLQHom R S L p Q).comp (ιBHom R S F L p) =
      (algebraMap (LocalCompletion S Q.1) (FractionRing (LocalCompletion S Q.1))).comp
        ((algebraMap (Localization.AtPrime Q.1) (LocalCompletion S Q.1)).comp (fBQHom p Q)) := by
  apply IsLocalization.ringHom_ext (locMult R S p)
  refine RingHom.ext fun s => ?_
  simp only [RingHom.comp_apply, ιBHom, fBQHom, ιLQHom, IsLocalization.lift_eq,
    IsFractionRing.lift_algebraMap, AdicCompletion.algebraMap_apply]

private lemma ringHom_inv_mul_cancel {K E : Type*} [Field K] [Field E] (f : K →+* E)
    {a b : K} {z : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    f (a * b)⁻¹ * (f b * (f a * z)) = z := by
  rw [map_inv₀, map_mul, mul_inv, mul_assoc (f a)⁻¹, ← mul_assoc (f b)⁻¹,
    inv_mul_cancel₀ ((map_ne_zero_iff f f.injective).mpr hb), one_mul,
    ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero_iff f f.injective).mpr ha), one_mul]

private lemma fracMap_bijective_poly
    (R S F L A B Rhat Fhat ι : Type) (Shat Lhat : ι → Type)
    [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L]
    [CommRing A] [CommRing B] [Algebra A B] [Algebra S B]
    [CommRing Rhat] [IsDomain Rhat] [Algebra A Rhat]
    [Field Fhat] [Algebra Rhat Fhat] [IsFractionRing Rhat Fhat] [Algebra F Fhat]
    [Fintype ι] [∀ i, CommRing (Shat i)]
    [∀ i, Field (Lhat i)] [∀ i, Algebra (Shat i) (Lhat i)] [∀ i, IsFractionRing (Shat i) (Lhat i)]
    [∀ i, Algebra Fhat (Lhat i)]
    (hShat : ∀ i : ι, IsDomain (Shat i))
    (jQ : ∀ i : ι, Rhat →+* Shat i)
    (gB : ∀ i : ι, B →+* Shat i)
    (Φ : TensorProduct A Rhat B →+ (∀ i : ι, Shat i))
    (hΦ_tmul : ∀ (r : Rhat) (b : B) (i : ι), Φ (r ⊗ₜ[A] b) i = jQ i r * gB i b)
    (hcrt_bij : Function.Bijective Φ)
    (ιA : A →+* F) (ιB : B →+* L)
    (hιB_AB : ιB.comp (algebraMap A B) = (algebraMap F L).comp ιA)
    (hιF_A : (algebraMap F Fhat).comp ιA = (algebraMap Rhat Fhat).comp (algebraMap A Rhat))
    (hιB_S : ∀ s : S, ιB (algebraMap S B s) = algebraMap S L s)
    (ιLQ : ∀ i : ι, L →+* Lhat i)
    (hιLQ_F : ∀ i : ι, (ιLQ i).comp (algebraMap F L) =
      (algebraMap Fhat (Lhat i)).comp (algebraMap F Fhat))
    (hιLQ_B : ∀ i : ι, (ιLQ i).comp ιB = (algebraMap (Shat i) (Lhat i)).comp (gB i))
    (hjFQ : ∀ (i : ι) (r : Rhat),
      algebraMap Fhat (Lhat i) (algebraMap Rhat Fhat r) = algebraMap (Shat i) (Lhat i) (jQ i r))
    (hInt : ∀ (i : ι) (x : Shat i),
      letI : Algebra Rhat (Shat i) := (jQ i).toAlgebra; IsIntegral Rhat x) :
    Function.Bijective
      (piMulMap F L Fhat ι Lhat (fun i => algebraMap Fhat (Lhat i)) ιLQ hιLQ_F) := by
  let _ : DecidableEq ι := Classical.decEq _
  let Ψ := piMulMap F L Fhat ι Lhat (fun i => algebraMap Fhat (Lhat i)) ιLQ hιLQ_F
  let β := fracBridgePoly A B Rhat F Fhat L ιA ιB (algebraMap Rhat Fhat) hιB_AB hιF_A
  have hΨ_β : ∀ (t : TensorProduct A Rhat B) (i : ι),
      Ψ (β t) i = algebraMap (Shat i) (Lhat i) (Φ t i) := fun t i => by
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · simp
    · intro r b
      rw [fracBridgePoly_tmul, piMulMap_tmul, hΦ_tmul, map_mul, hjFQ i r,
        ← RingHom.comp_apply (ιLQ i) ιB b, hιLQ_B i, RingHom.comp_apply]
    · intro u v hu hv
      rw [map_add, map_add, Pi.add_apply, hu, hv, map_add, Pi.add_apply, map_add]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro u hu
    have hrep_u : ∃ (κ : Type) (_ : Fintype κ) (g : κ → Fhat) (s : κ → S),
        u = ∑ k : κ, g k ⊗ₜ[F] algebraMap S L (s k) := by
      refine TensorProduct.induction_on u ?_ ?_ ?_
      · exact ⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.elim, by simp⟩
      · intro f x
        obtain ⟨a, c, _, hx⟩ := eq_inv_mul_algebraMap_of_isIntegral (A := R) (B := S)
          (K := F) (L := L) (fun s => Algebra.IsIntegral.isIntegral s) x
        refine ⟨Unit, inferInstance, fun _ => f * algebraMap F Fhat (algebraMap R F a)⁻¹,
          fun _ => c, ?_⟩
        rw [Fintype.sum_unique, hx]
        have h1 : (algebraMap F L (algebraMap R F a))⁻¹ * algebraMap S L c =
            (algebraMap R F a)⁻¹ • algebraMap S L c := by rw [Algebra.smul_def, map_inv₀]
        rw [h1, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        dsimp only
        rw [Algebra.smul_def, mul_comm]
      · rintro u1 u2 ⟨κ1, _, g1, s1, rfl⟩ ⟨κ2, _, g2, s2, rfl⟩
        exact ⟨κ1 ⊕ κ2, inferInstance, Sum.elim g1 g2, Sum.elim s1 s2, by
          rw [Fintype.sum_sum_type]; simp⟩
    rcases hrep_u with ⟨κ, _, g, s, rfl⟩
    let _ : DecidableEq κ := Classical.decEq _
    have hclear : ∀ k : κ, ∃ (num den : Rhat), den ≠ 0 ∧
        algebraMap Rhat Fhat den * g k = algebraMap Rhat Fhat num := by
      intro k
      obtain ⟨⟨num, den, hden⟩, hgk⟩ :=
        IsLocalization.mk'_surjective (nonZeroDivisors Rhat) (g k)
      refine ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, ?_⟩
      dsimp only at hgk
      rw [← hgk, IsFractionRing.mk'_eq_div, mul_div_cancel₀]
      exact (map_ne_zero_iff _ (IsFractionRing.injective Rhat Fhat)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hden)
    choose num den hden hgk using hclear
    let rCommon : Rhat := ∏ k : κ, den k
    have hrCommon_ne : rCommon ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hden k
    let num' : κ → Rhat := fun k => (∏ j ∈ Finset.univ.erase k, den j) * num k
    have hgk' : ∀ k : κ, algebraMap Rhat Fhat rCommon * g k = algebraMap Rhat Fhat (num' k) := by
      intro k
      have hsplit : rCommon = (∏ j ∈ Finset.univ.erase k, den j) * den k := by
        rw [mul_comm]; exact (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ k)).symm
      rw [hsplit, map_mul, mul_assoc, hgk k, ← map_mul]
    let t : TensorProduct A Rhat B := ∑ k : κ, (num' k) ⊗ₜ[A] (algebraMap S B (s k))
    have hbridge_t : β t =
        (algebraMap Rhat Fhat rCommon) • (∑ k : κ, g k ⊗ₜ[F] algebraMap S L (s k)) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [fracBridgePoly_tmul]
      change (algebraMap Rhat Fhat (num' k)) ⊗ₜ[F] (ιB (algebraMap S B (s k))) =
        (algebraMap Rhat Fhat rCommon * g k) ⊗ₜ[F] algebraMap S L (s k)
      rw [hgk' k, hιB_S (s k)]
    have hΦt : Φ t = 0 := funext fun i => by
      apply IsFractionRing.injective (Shat i) (Lhat i)
      rw [Pi.zero_apply, map_zero, ← hΨ_β t i, hbridge_t, piMulMap_smul, hu, Pi.zero_apply,
        mul_zero]
    have ht0 : t = 0 := hcrt_bij.1 (hΦt.trans (map_zero Φ).symm)
    have hsmul0 : (algebraMap Rhat Fhat rCommon) •
        (∑ k : κ, g k ⊗ₜ[F] algebraMap S L (s k)) = 0 := by rw [← hbridge_t, ht0, map_zero]
    exact (smul_eq_zero.mp hsmul0).resolve_left
      ((map_ne_zero_iff _ (IsFractionRing.injective Rhat Fhat)).mpr hrCommon_ne)
  · intro y
    have hrep : ∀ i : ι, ∃ (r : Rhat) (d : Shat i), r ≠ 0 ∧
        algebraMap (Shat i) (Lhat i) (jQ i r) * y i = algebraMap (Shat i) (Lhat i) d := by
      intro i
      have _ : IsDomain (Shat i) := hShat i
      let _ : Algebra Rhat (Shat i) := (jQ i).toAlgebra
      let _ : Algebra Rhat (Lhat i) := ((algebraMap (Shat i) (Lhat i)).comp (jQ i)).toAlgebra
      have _ : IsScalarTower Rhat (Shat i) (Lhat i) := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have _ : IsScalarTower Rhat Fhat (Lhat i) := ⟨fun r a x => by
        rw [Algebra.smul_def (r • a) x, Algebra.smul_def r a, Algebra.smul_def r (a • x),
          Algebra.smul_def a x, map_mul, mul_assoc]
        congr 1
        exact hjFQ i r⟩
      obtain ⟨r, d, hr0, hy⟩ := eq_inv_mul_algebraMap_of_isIntegral (A := Rhat) (B := Shat i)
        (K := Fhat) (L := Lhat i) (hInt i) (y i)
      refine ⟨r, d, hr0, ?_⟩
      have hne : algebraMap Fhat (Lhat i) (algebraMap Rhat Fhat r) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap Fhat (Lhat i)).injective).mpr
          ((map_ne_zero_iff _ (IsFractionRing.injective Rhat Fhat)).mpr hr0)
      rw [← hjFQ i r, hy, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    choose rQ dQ hrQ hyQ using hrep
    let rCommon : Rhat := ∏ i : ι, rQ i
    let d' : ∀ i : ι, Shat i := fun i => jQ i (∏ j ∈ Finset.univ.erase i, rQ j) * dQ i
    obtain ⟨t, ht⟩ := hcrt_bij.2 d'
    refine ⟨(algebraMap Rhat Fhat rCommon)⁻¹ • β t, funext fun i => ?_⟩
    rw [piMulMap_smul, hΨ_β t i, congrFun ht i]
    simp only [d', map_mul, ← hyQ i, ← hjFQ i]
    have hsplit : rCommon = rQ i * ∏ j ∈ Finset.univ.erase i, rQ j :=
      (Finset.mul_prod_erase Finset.univ rQ (Finset.mem_univ i)).symm
    have hprod_ne : algebraMap Rhat Fhat (∏ j ∈ Finset.univ.erase i, rQ j) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Rhat Fhat)).mpr
        (Finset.prod_ne_zero_iff.mpr fun j _ => hrQ j)
    have hrQ_ne : algebraMap Rhat Fhat (rQ i) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Rhat Fhat)).mpr (hrQ i)
    rw [hsplit, map_mul]
    exact ringHom_inv_mul_cancel (algebraMap Fhat (Lhat i)) hrQ_ne hprod_ne

/-! ### Section 6: Main Proof of Question 1 -/

private noncomputable def fracRingHomOfEquiv
    {A B FA FB : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Field FA] [Algebra A FA] [IsFractionRing A FA]
    [Field FB] [Algebra B FB] [IsFractionRing B FB]
    (e : A ≃+* B) : FA →+* FB :=
  IsFractionRing.lift
    (g := (algebraMap B FB).comp e.toRingHom)
    ((IsFractionRing.injective B FB).comp e.injective)

private noncomputable def fracAlgEquivOfRingEquiv
    {R0 A B FR FA FB : Type*}
    [CommRing R0] [IsDomain R0] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Field FR] [Algebra R0 FR] [IsFractionRing R0 FR]
    [Field FA] [Algebra A FA] [IsFractionRing A FA]
    [Field FB] [Algebra B FB] [IsFractionRing B FB]
    (jA : R0 →+* A) (jB : R0 →+* B)
    (jFA : FR →+* FA) (jFB : FR →+* FB)
    (hjFA : ∀ r : R0, jFA (algebraMap R0 FR r) = algebraMap A FA (jA r))
    (hjFB : ∀ r : R0, jFB (algebraMap R0 FR r) = algebraMap B FB (jB r))
    (e : A ≃+* B) (he : e.toRingHom.comp jA = jB) :
    letI : Algebra FR FA := jFA.toAlgebra
    letI : Algebra FR FB := jFB.toAlgebra
    FA ≃ₐ[FR] FB := by
  let _ : Algebra FR FA := jFA.toAlgebra
  let _ : Algebra FR FB := jFB.toAlgebra
  let toF : FA →+* FB := fracRingHomOfEquiv e
  let invF : FB →+* FA := fracRingHomOfEquiv e.symm
  let eF : FA ≃+* FB := RingEquiv.ofRingHom toF invF
    (by
      apply IsFractionRing.ringHom_ext (A := B)
      intro x
      dsimp only [RingHom.comp_apply, RingHom.id_apply, toF, invF, fracRingHomOfEquiv]
      rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply,
        IsFractionRing.lift_algebraMap, RingHom.comp_apply]
      change algebraMap B FB (e (e.symm x)) = algebraMap B FB x
      rw [e.apply_symm_apply])
    (by
      apply IsFractionRing.ringHom_ext (A := A)
      intro x
      dsimp only [RingHom.comp_apply, RingHom.id_apply, toF, invF, fracRingHomOfEquiv]
      rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply,
        IsFractionRing.lift_algebraMap, RingHom.comp_apply]
      change algebraMap A FA (e.symm (e x)) = algebraMap A FA x
      rw [e.symm_apply_apply])
  refine AlgEquiv.ofRingEquiv (f := eF) fun f => ?_
  change toF (jFA f) = jFB f
  have hcomp : toF.comp jFA = jFB := by
    apply IsFractionRing.ringHom_ext (A := R0)
    intro r
    dsimp only [RingHom.comp_apply, toF, fracRingHomOfEquiv]
    rw [hjFA r, hjFB r, IsFractionRing.lift_algebraMap, RingHom.comp_apply]
    change algebraMap B FB (e (jA r)) = algebraMap B FB (jB r)
    congr 1
    exact congrFun (congrArg DFunLike.coe he) r
  exact congrFun (congrArg DFunLike.coe hcomp) f

private noncomputable def σLhatEquiv
    (R S F L : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L] [IsGalois F L]
    [IsIntegralClosure S R L]
    (p : Ideal R) [p.IsPrime] [Fintype (Ideal.primesOver p S)]
    [IsDomain (LocalCompletion R p)]
    {σ : L ≃ₐ[F] L} {Q1 Q2 : Ideal.primesOver p S}
    [IsDomain (LocalCompletion S Q1.1)] [IsDomain (LocalCompletion S Q2.1)]
    (h : σ • Q1 = Q2) :
    letI : Algebra (FractionRing (LocalCompletion R p)) (FractionRing (LocalCompletion S Q1.1)) :=
      (jFQHom R S F L p Q1).toAlgebra
    letI : Algebra (FractionRing (LocalCompletion R p)) (FractionRing (LocalCompletion S Q2.1)) :=
      (jFQHom R S F L p Q2).toAlgebra
    FractionRing (LocalCompletion S Q1.1) ≃ₐ[FractionRing (LocalCompletion R p)]
      FractionRing (LocalCompletion S Q2.1) :=
  fracAlgEquivOfRingEquiv (jQHom p Q1) (jQHom p Q2)
    (jFQHom R S F L p Q1) (jFQHom R S F L p Q2)
    (jFQHom_algebraMap R S F L p Q1) (jFQHom_algebraMap R S F L p Q2)
    (σHatEquiv (R := R) (F := F) (L := L) h)
    (σHatHom_comp_jQHom (R := R) (F := F) (L := L) h)

private lemma σLhatEquiv_ιLQ
    (R S F L : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L] [IsGalois F L]
    [IsIntegralClosure S R L]
    (p : Ideal R) [p.IsPrime] [Fintype (Ideal.primesOver p S)]
    [IsDomain (LocalCompletion R p)]
    {σ : L ≃ₐ[F] L} {Q1 Q2 : Ideal.primesOver p S}
    [IsDomain (LocalCompletion S Q1.1)] [IsDomain (LocalCompletion S Q2.1)]
    (h : σ • Q1 = Q2) (x : L) :
    σLhatEquiv R S F L p h (ιLQHom R S L p Q1 x) = ιLQHom R S L p Q2 (σ x) := by
  have hcomp : (σLhatEquiv R S F L p h).toRingHom.comp (ιLQHom R S L p Q1) =
      (ιLQHom R S L p Q2).comp σ.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := S)
    intro s
    change fracRingHomOfEquiv (σHatEquiv (R := R) (F := F) (L := L) h)
        (ιLQHom R S L p Q1 (algebraMap S L s)) =
      ιLQHom R S L p Q2 (σ (algebraMap S L s))
    rw [← algebraMap_galRestrict_apply R σ s]
    dsimp only [ιLQHom, fracRingHomOfEquiv]
    simp only [RingHom.comp_apply, IsFractionRing.lift_algebraMap]
    change algebraMap _ _ (σHatHom (R := R) (F := F) (L := L) h
      (AdicCompletion.of _ _ (algebraMap S (Localization.AtPrime Q1.1) s))) =
      algebraMap _ _ (AdicCompletion.of _ _ (algebraMap S (Localization.AtPrime Q2.1)
        (galRestrict R F L S σ s)))
    congr 1
    dsimp only [σHatHom]
    rw [liftCompletionHom_of]
    congr 1
    exact Localization.localRingHom_to_map _ _ _ _ s
  exact congrFun (congrArg DFunLike.coe hcomp) x

private lemma orbit_stabilizer_primesOver
    (R S F L : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L] [IsGalois F L]
    [IsIntegralClosure S R L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime] [P.LiesOver p]
    [Fintype (Ideal.primesOver p S)] :
    Fintype.card (Ideal.primesOver p S) * Nat.card (decompGroup R S F L P) =
      Nat.card (L ≃ₐ[F] L) := by
  have _ : Finite (L ≃ₐ[F] L) := inferInstance
  have _ : MulAction.IsPretransitive (L ≃ₐ[F] L) (Ideal.primesOver p S) :=
    primesOver_isPretransitive R S F L p
  let P₀ : Ideal.primesOver p S := Ideal.primesOver.mk p P
  rw [decompGroup_eq_stabilizer R S F L p P]
  have horb : MulAction.orbit (L ≃ₐ[F] L) P₀ = Set.univ :=
    Set.eq_univ_of_forall fun Q => MulAction.exists_smul_eq _ P₀ Q
  have hcard_orb : Nat.card (MulAction.orbit (L ≃ₐ[F] L) P₀) =
      Fintype.card (Ideal.primesOver p S) := by
    rw [horb, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [← hcard_orb, mul_comm]
  have h1 := Subgroup.card_mul_index (MulAction.stabilizer (L ≃ₐ[F] L) P₀)
  have h2 : (MulAction.stabilizer (L ≃ₐ[F] L) P₀).index =
      Nat.card (MulAction.orbit (L ≃ₐ[F] L) P₀) := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (L ≃ₐ[F] L) P₀).symm
  rw [h2] at h1
  exact h1

private lemma galois_decomp_abstract
    (F Fhat L ι : Type) (Lhat : ι → Type)
    [Field F] [Field Fhat] [Algebra F Fhat] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] [Fintype ι]
    [∀ i, Field (Lhat i)] [∀ i, Algebra Fhat (Lhat i)]
    (ιL : ∀ i : ι, L →+* Lhat i)
    (Ψ : TensorProduct F Fhat L →+ (∀ i : ι, Lhat i))
    (hΨ_tmul : ∀ (a : Fhat) (x : L) (i : ι),
      Ψ (a ⊗ₜ[F] x) i = algebraMap Fhat (Lhat i) a * ιL i x)
    (hΨ_smul : ∀ (c : Fhat) (t : TensorProduct F Fhat L) (i : ι),
      Ψ (c • t) i = algebraMap Fhat (Lhat i) c * Ψ t i)
    (hbij : Function.Bijective Ψ)
    (i₀ : ι) (G : Subgroup (L ≃ₐ[F] L))
    (hcard_orb : Fintype.card ι * Nat.card G = Nat.card (L ≃ₐ[F] L))
    (hiso : ∀ i : ι, Lhat i₀ ≃ₐ[Fhat] Lhat i)
    (φFun : G → (Lhat i₀ ≃ₐ[Fhat] Lhat i₀))
    (hφFun_ιL : ∀ (σ : G) (x : L), φFun σ (ιL i₀ x) = ιL i₀ (σ.1 x)) :
    FiniteDimensional Fhat (Lhat i₀) ∧ IsGalois Fhat (Lhat i₀) ∧
      ∃ Φ : G ≃* (Lhat i₀ ≃ₐ[Fhat] Lhat i₀),
        ∀ (σ : G) (x : L), Φ σ (ιL i₀ x) = ιL i₀ (σ.1 x) := by
  let _ : DecidableEq ι := Classical.decEq _
  let ΨLin : TensorProduct F Fhat L →ₗ[Fhat] (∀ i : ι, Lhat i) :=
    { toFun := Ψ
      map_add' := map_add Ψ
      map_smul' := fun c t => funext fun i => by
        dsimp only [RingHom.id_apply, Pi.smul_apply]
        rw [hΨ_smul, ← Algebra.smul_def] }
  let ΨEquiv : TensorProduct F Fhat L ≃ₗ[Fhat] (∀ i : ι, Lhat i) :=
    LinearEquiv.ofBijective ΨLin hbij
  let bTP := (Module.finBasis F L).baseChange Fhat
  have _ : FiniteDimensional Fhat (TensorProduct F Fhat L) := Module.Finite.of_basis bTP
  have _ : FiniteDimensional Fhat (∀ i : ι, Lhat i) := Module.Finite.equiv ΨEquiv
  have hfinrank_Pi : Module.finrank Fhat (∀ i : ι, Lhat i) = Module.finrank F L := by
    rw [← ΨEquiv.finrank_eq, Module.finrank_eq_card_basis bTP, Fintype.card_fin]
  have hFD_i : ∀ i : ι, FiniteDimensional Fhat (Lhat i) := fun i => by
    let ev : (∀ j : ι, Lhat j) →ₗ[Fhat] Lhat i :=
      { toFun := fun f => f i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_surjective ev fun z => ⟨Pi.single i z, by simp [ev]⟩
  have _ : ∀ i : ι, Module.Finite Fhat (Lhat i) := hFD_i
  have hfinrank_eq : ∀ i : ι, Module.finrank Fhat (Lhat i) = Module.finrank Fhat (Lhat i₀) :=
    fun i => (hiso i).toLinearEquiv.finrank_eq.symm
  have hfinrank_i₀ : Module.finrank Fhat (Lhat i₀) = Nat.card G := by
    have hsum : Module.finrank Fhat (∀ i : ι, Lhat i) =
        Fintype.card ι * Module.finrank Fhat (Lhat i₀) := by
      rw [Module.finrank_pi_fintype]; simp [hfinrank_eq]
    have heq : Fintype.card ι * Module.finrank Fhat (Lhat i₀) = Fintype.card ι * Nat.card G := by
      rw [← hsum, hfinrank_Pi, ← IsGalois.card_aut_eq_finrank F L, hcard_orb]
    exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr ⟨i₀⟩) heq
  have haut_ext : ∀ (f g : Lhat i₀ ≃ₐ[Fhat] Lhat i₀),
      (∀ x : L, f (ιL i₀ x) = g (ιL i₀ x)) → f = g := by
    intro f g hfg
    ext z
    obtain ⟨t, ht⟩ := ΨEquiv.surjective (Pi.single i₀ z)
    rw [show z = Ψ t i₀ by simpa [ΨEquiv, ΨLin] using (congrFun ht i₀).symm]
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · simp
    · intro a x
      rw [hΨ_tmul, map_mul, map_mul, hfg x, f.commutes, g.commutes]
    · intro u v hu hv; simp only [map_add, Pi.add_apply, hu, hv]
  let φ : G →* (Lhat i₀ ≃ₐ[Fhat] Lhat i₀) :=
    { toFun := φFun
      map_one' := haut_ext _ _ fun x => by
        rw [hφFun_ιL, OneMemClass.coe_one, AlgEquiv.one_apply, AlgEquiv.one_apply]
      map_mul' := fun σ τ => haut_ext _ _ fun x => by
        rw [hφFun_ιL, AlgEquiv.mul_apply, hφFun_ιL, hφFun_ιL, Subgroup.coe_mul,
          AlgEquiv.mul_apply] }
  have hφ_inj : Function.Injective φ := by
    intro σ τ hστ
    apply Subtype.ext; ext x
    have h1 := congrArg (fun e : Lhat i₀ ≃ₐ[Fhat] Lhat i₀ => e (ιL i₀ x)) hστ
    simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, hφFun_ιL] at h1
    exact (ιL i₀).injective h1
  have _ : FiniteDimensional Fhat (Lhat i₀) := hFD_i i₀
  have _ : Finite (Lhat i₀ ≃ₐ[Fhat] Lhat i₀) := inferInstance
  have _ : Finite (L ≃ₐ[F] L) := inferInstance
  have hcard_eq_finrank :
      Nat.card (Lhat i₀ ≃ₐ[Fhat] Lhat i₀) = Module.finrank Fhat (Lhat i₀) :=
    le_antisymm (card_aut_le_finrank_field Fhat (Lhat i₀))
      (hfinrank_i₀ ▸ Nat.card_le_card_of_injective φ hφ_inj)
  have hgal : IsGalois Fhat (Lhat i₀) :=
    IsGalois.of_card_aut_eq_finrank Fhat (Lhat i₀) hcard_eq_finrank
  have hφ_bij : Function.Bijective φ := by
    let _ : Fintype G := Fintype.ofFinite _
    let _ : Fintype (Lhat i₀ ≃ₐ[Fhat] Lhat i₀) := Fintype.ofFinite _
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hφ_inj, by
      simpa only [Nat.card_eq_fintype_card] using (hcard_eq_finrank.trans hfinrank_i₀).symm⟩
  exact ⟨hFD_i i₀, hgal, MulEquiv.ofBijective φ hφ_bij, hφFun_ιL⟩

private lemma jQHom_of {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime] [P.LiesOver p]
    (x : Localization.AtPrime p) :
    jQHom p (Ideal.primesOver.mk p P) (AdicCompletion.of _ _ x) =
      AdicCompletion.of _ _ (Localization.localRingHom p P (algebraMap R S) (P.over_def p) x) :=
  liftCompletionHom_of _ _ x

private lemma eval_jQHom_eq_zero {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime] [P.LiesOver p]
    (n : ℕ) (x : LocalCompletion R p) (hx : AdicCompletion.eval _ _ n x = 0) :
    AdicCompletion.eval _ _ n (jQHom p (Ideal.primesOver.mk p P) x) = 0 :=
  eval_liftCompletionHom_eq_zero _ _ n x hx

private lemma ιLQHom_algebraMap_S
    (R S L : Type) [CommRing R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    [Field L] [Algebra S L] [IsFractionRing S L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime] [P.LiesOver p]
    [IsDomain (LocalCompletion S P)] (s : S) :
    ιLQHom R S L p (Ideal.primesOver.mk p P) (algebraMap S L s) =
      algebraMap (LocalCompletion S P) (FractionRing (LocalCompletion S P))
        (AdicCompletion.of _ _ (algebraMap S (Localization.AtPrime P) s)) := by
  dsimp only [ιLQHom]
  exact IsFractionRing.lift_algebraMap
    (g := (algebraMap (LocalCompletion S P) (FractionRing (LocalCompletion S P))).comp
      ((algebraMap (Localization.AtPrime P) (LocalCompletion S P)).comp
        (algebraMap S (Localization.AtPrime P)))) _ s

private lemma question1_gal_poly
    (R S F L A B Rhat Fhat ι : Type) (Shat Lhat : ι → Type)
    [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L] [IsGalois F L]
    [CommRing A] [CommRing B] [Algebra A B] [Algebra S B]
    [CommRing Rhat] [IsDomain Rhat] [Algebra A Rhat]
    [Field Fhat] [Algebra Rhat Fhat] [IsFractionRing Rhat Fhat] [Algebra F Fhat]
    [Fintype ι] [∀ i, CommRing (Shat i)]
    [∀ i, Field (Lhat i)] [∀ i, Algebra (Shat i) (Lhat i)] [∀ i, IsFractionRing (Shat i) (Lhat i)]
    [∀ i, Algebra Fhat (Lhat i)]
    (hShat : ∀ i : ι, IsDomain (Shat i))
    (jQ : ∀ i : ι, Rhat →+* Shat i)
    (gB : ∀ i : ι, B →+* Shat i)
    (Φ : TensorProduct A Rhat B →+ (∀ i : ι, Shat i))
    (hΦ_tmul : ∀ (r : Rhat) (b : B) (i : ι), Φ (r ⊗ₜ[A] b) i = jQ i r * gB i b)
    (hcrt_bij : Function.Bijective Φ)
    (ιA : A →+* F) (ιB : B →+* L)
    (hιB_AB : ιB.comp (algebraMap A B) = (algebraMap F L).comp ιA)
    (hιF_A : (algebraMap F Fhat).comp ιA = (algebraMap Rhat Fhat).comp (algebraMap A Rhat))
    (hιB_S : ∀ s : S, ιB (algebraMap S B s) = algebraMap S L s)
    (ιLQ : ∀ i : ι, L →+* Lhat i)
    (hιLQ_F : ∀ i : ι, (ιLQ i).comp (algebraMap F L) =
      (algebraMap Fhat (Lhat i)).comp (algebraMap F Fhat))
    (hιLQ_B : ∀ i : ι, (ιLQ i).comp ιB = (algebraMap (Shat i) (Lhat i)).comp (gB i))
    (hjFQ : ∀ (i : ι) (r : Rhat),
      algebraMap Fhat (Lhat i) (algebraMap Rhat Fhat r) = algebraMap (Shat i) (Lhat i) (jQ i r))
    (hInt : ∀ (i : ι) (x : Shat i),
      letI : Algebra Rhat (Shat i) := (jQ i).toAlgebra; IsIntegral Rhat x)
    (i₀ : ι) (G : Subgroup (L ≃ₐ[F] L))
    (hcard_orb : Fintype.card ι * Nat.card G = Nat.card (L ≃ₐ[F] L))
    (hiso : ∀ i : ι, Lhat i₀ ≃ₐ[Fhat] Lhat i)
    (φFun : G → (Lhat i₀ ≃ₐ[Fhat] Lhat i₀))
    (hφFun_ιL : ∀ (σ : G) (x : L), φFun σ (ιLQ i₀ x) = ιLQ i₀ (σ.1 x)) :
    FiniteDimensional Fhat (Lhat i₀) ∧ IsGalois Fhat (Lhat i₀) ∧
      ∃ ΦG : G ≃* (Lhat i₀ ≃ₐ[Fhat] Lhat i₀),
        ∀ (σ : G) (x : L), ΦG σ (ιLQ i₀ x) = ιLQ i₀ (σ.1 x) :=
  galois_decomp_abstract F Fhat L ι Lhat ιLQ
    (piMulMap F L Fhat ι Lhat (fun i => algebraMap Fhat (Lhat i)) ιLQ hιLQ_F)
    (piMulMap_tmul F L Fhat ι Lhat (fun i => algebraMap Fhat (Lhat i)) ιLQ hιLQ_F)
    (piMulMap_smul F L Fhat ι Lhat (fun i => algebraMap Fhat (Lhat i)) ιLQ hιLQ_F)
    (fracMap_bijective_poly R S F L A B Rhat Fhat ι Shat Lhat hShat jQ gB Φ hΦ_tmul hcrt_bij
      ιA ιB hιB_AB hιF_A hιB_S ιLQ hιLQ_F hιLQ_B hjFQ hInt)
    i₀ G hcard_orb hiso φFun hφFun_ιL

private lemma proof_Question1_gal
    (R S F L : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L] [IsGalois F L]
    [IsIntegralClosure S R L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime] [P.LiesOver p]
    [Fintype (Ideal.primesOver p S)]
    [IsDomain (LocalCompletion R p)]
    (hQ : ∀ Q : Ideal.primesOver p S, IsDomain (LocalCompletion S Q.1)) :
    let P₀ : Ideal.primesOver p S := Ideal.primesOver.mk p P
    letI : IsDomain (LocalCompletion S P) := hQ P₀
    let Fhat := FractionRing (LocalCompletion R p)
    let Lhat := FractionRing (LocalCompletion S P)
    letI : Algebra Fhat Lhat := (jFQHom R S F L p P₀).toAlgebra
    FiniteDimensional Fhat Lhat ∧ IsGalois Fhat Lhat ∧
      ∃ Φ : decompGroup R S F L P ≃* (Lhat ≃ₐ[Fhat] Lhat),
        ∀ (σ : decompGroup R S F L P) (x : L),
          Φ σ (ιLQHom R S L p P₀ x) = ιLQHom R S L p P₀ (σ.1 x) := by
  have _ : MulAction.IsPretransitive (L ≃ₐ[F] L) (Ideal.primesOver p S) :=
    primesOver_isPretransitive R S F L p
  let P₀ : Ideal.primesOver p S := Ideal.primesOver.mk p P
  let Fhat := FractionRing (LocalCompletion R p)
  let _ : Algebra (Localization.AtPrime p) (LocB R S p) := (fABHom R S p).toAlgebra
  let _ : Algebra F Fhat := (ιFHom R F p).toAlgebra
  let _ : ∀ Q : Ideal.primesOver p S, Field (FractionRing (LocalCompletion S Q.1)) :=
    fun Q => @FractionRing.field _ _ (hQ Q)
  let _ : ∀ Q : Ideal.primesOver p S, Algebra Fhat (FractionRing (LocalCompletion S Q.1)) :=
    fun Q => have _ : IsDomain (LocalCompletion S Q.1) := hQ Q; (jFQHom R S F L p Q).toAlgebra
  exact question1_gal_poly R S F L (Localization.AtPrime p) (LocB R S p) (LocalCompletion R p) Fhat
    (Ideal.primesOver p S) (fun Q => LocalCompletion S Q.1)
    (fun Q => FractionRing (LocalCompletion S Q.1))
    hQ (jQHom p)
    (fun Q => (algebraMap (Localization.AtPrime Q.1) (LocalCompletion S Q.1)).comp (fBQHom p Q))
    (crtMap p) (crtMap_tmul p) ⟨crtMap_injective p, crtMap_surjective p⟩
    (ιAHom R F p) (ιBHom R S F L p) (fracBridge_hιB_AB R S F L p) (fracBridge_hιF_A R F p)
    (fun s => IsLocalization.lift_eq _ s)
    (fun Q => have _ : IsDomain (LocalCompletion S Q.1) := hQ Q; ιLQHom R S L p Q)
    (fun Q => have _ : IsDomain (LocalCompletion S Q.1) := hQ Q; ιLQHom_comp_algebraMap R S F L p Q)
    (fun Q => have _ : IsDomain (LocalCompletion S Q.1) := hQ Q; ιLQHom_comp_ιBHom R S F L p Q)
    (fun Q r =>
      have _ : IsDomain (LocalCompletion S Q.1) := hQ Q
      jFQHom_algebraMap R S F L p Q r)
    (fun Q x => localCompletion_isIntegral p Q x)
    P₀ (decompGroup R S F L P)
    (orbit_stabilizer_primesOver R S F L p P)
    (fun Q => by
      have _ : IsDomain (LocalCompletion S P₀.1) := hQ P₀
      have _ : IsDomain (LocalCompletion S Q.1) := hQ Q
      let σ := Classical.choose (MulAction.exists_smul_eq (L ≃ₐ[F] L) P₀ Q)
      have hσ : σ • P₀ = Q := Classical.choose_spec (MulAction.exists_smul_eq (L ≃ₐ[F] L) P₀ Q)
      exact σLhatEquiv R S F L p hσ)
    (fun σ =>
      have _ : IsDomain (LocalCompletion S P₀.1) := hQ P₀
      σLhatEquiv R S F L p ((mem_decompGroup_iff_smul_eq R S F L p P σ.1).mp σ.2))
    (fun σ x => by
      have _ : IsDomain (LocalCompletion S P₀.1) := hQ P₀
      exact σLhatEquiv_ιLQ R S F L p ((mem_decompGroup_iff_smul_eq R S F L p P σ.1).mp σ.2) x)

private lemma proof_Question1_aux
    (R S F L : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L] [IsGalois F L]
    [IsIntegralClosure S R L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime] [P.LiesOver p]
    [Fintype (Ideal.primesOver p S)]
    [IsDomain (LocalCompletion R p)]
    (hQ : ∀ Q : Ideal.primesOver p S, IsDomain (LocalCompletion S Q.1)) :
    letI : IsDomain (LocalCompletion S P) := hQ (Ideal.primesOver.mk p P)
    let Rhat := LocalCompletion R p
    let Shat := LocalCompletion S P
    let Fhat := FractionRing Rhat
    let Lhat := FractionRing Shat
    ∃ (j : Rhat →+* Shat) (jF : Fhat →+* Lhat) (ιL : L →+* Lhat),
      (∀ x : Localization.AtPrime p,
        j (AdicCompletion.of _ _ x) =
          AdicCompletion.of _ _ (Localization.localRingHom p P (algebraMap R S) (P.over_def p) x)) ∧
      (∀ (n : ℕ) (x : Rhat),
        AdicCompletion.eval _ _ n x = 0 → AdicCompletion.eval _ _ n (j x) = 0) ∧
      (∀ r : Rhat, jF (algebraMap Rhat Fhat r) = algebraMap Shat Lhat (j r)) ∧
      (∀ s : S,
        ιL (algebraMap S L s) =
          algebraMap Shat Lhat (AdicCompletion.of _ _ (algebraMap S (Localization.AtPrime P) s))) ∧
      letI : Algebra Fhat Lhat := jF.toAlgebra
      FiniteDimensional Fhat Lhat ∧ IsGalois Fhat Lhat ∧
      ∃ Φ : decompGroup R S F L P ≃* (Lhat ≃ₐ[Fhat] Lhat),
        ∀ (σ : decompGroup R S F L P) (x : L), Φ σ (ιL x) = ιL (σ.1 x) :=
  let P₀ : Ideal.primesOver p S := Ideal.primesOver.mk p P
  haveI : IsDomain (LocalCompletion S P) := hQ P₀
  ⟨jQHom p P₀, jFQHom R S F L p P₀, ιLQHom R S L p P₀,
    jQHom_of p P, eval_jQHom_eq_zero p P, jFQHom_algebraMap R S F L p P₀,
    ιLQHom_algebraMap_S R S L p P, proof_Question1_gal R S F L p P hQ⟩

theorem proof_Question1 : Question1 := by
  intro R S F L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ P _ _ _ hQ
  have _ : IsIntegralClosure S R L := isIntegralClosure_of_finite_integrallyClosed R S L
  have _ : Finite (L ≃ₐ[F] L) := inferInstance
  have _ : MulAction.IsPretransitive (L ≃ₐ[F] L) (Ideal.primesOver p S) :=
    primesOver_isPretransitive R S F L p
  have _ : Finite (Ideal.primesOver p S) :=
    Finite.of_surjective (fun σ : L ≃ₐ[F] L => σ • Ideal.primesOver.mk p P)
      (MulAction.exists_smul_eq (L ≃ₐ[F] L) (Ideal.primesOver.mk p P))
  let _ : Fintype (Ideal.primesOver p S) := Fintype.ofFinite _
  exact proof_Question1_aux R S F L p P (fun Q => hQ Q.1)

end PartA47619

namespace PartB47619

open OMA.S_mo_47619

/-! ### Section 1: Finite Domains over Complete Noetherian Local Rings are Local & Complete -/

private lemma smul_top_eq_ideal_map_B {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal A) :
    (I • (⊤ : Submodule A B)) = (I.map (algebraMap A B)).restrictScalars A := by
  apply le_antisymm
  · rw [Submodule.smul_le]
    intro r hr b _
    change r • b ∈ I.map (algebraMap A B)
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right b _ (Ideal.mem_map_of_mem _ hr)
  · intro b hb
    change b ∈ I.map (algebraMap A B) at hb
    rw [Ideal.map, Ideal.span] at hb
    refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ => add_mem) ?_ hb
    · rintro _ ⟨r, hr, rfl⟩
      have : algebraMap A B r = r • (1 : B) := by rw [Algebra.smul_def, mul_one]
      rw [this]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro c x _ hx
      change c * x ∈ I • (⊤ : Submodule A B)
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro r hr y _
        have : c * (r • y) = r • (c * y) := by rw [Algebra.smul_def, Algebra.smul_def]; ring
        rw [this]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      · intro y z hy hz
        rw [mul_add]
        exact add_mem hy hz

private lemma isCoprime_of_isMaximal_ne_B {A : Type*} [CommRing A] {I J : Ideal A}
    (hI : I.IsMaximal) (hJ : J.IsMaximal) (hne : I ≠ J) : IsCoprime I J := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra htop
  exact hne ((hI.eq_of_le htop le_sup_left).trans (hJ.eq_of_le htop le_sup_right).symm)

private lemma bot_height_eq_zero {A : Type*} [CommRing A] [IsDomain A] :
    (⊥ : Ideal A).height = 0 := by
  rw [Ideal.height_eq_zero_iff]
  exact ⟨⟨Ideal.isPrime_bot, bot_le⟩, fun _ _ _ => bot_le⟩

private lemma isAdicComplete_of_finite_of_isAdicComplete
    {A B : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [IsAdicComplete I A]
    [CommRing B] [Algebra A B] [Module.Finite A B] :
    IsAdicComplete I B := by
  have hofA_inj : Function.Injective (AdicCompletion.of I A) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    rw [IsHausdorff.eq_iff_smodEq (I := I)]
    intro n
    rw [SModEq.zero]
    have := congrArg (AdicCompletion.eval I A n) ha
    rw [AdicCompletion.eval_of, map_zero, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at this
    exact this
  have hofA_surj : Function.Surjective (AdicCompletion.of I A) := by
    intro x
    have hrep : ∀ n : ℕ, ∃ a : A, AdicCompletion.eval I A n x =
        Submodule.Quotient.mk (p := I ^ n • (⊤ : Submodule A A)) a := fun n =>
      (Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I A n x)).imp fun _ ha => ha.symm
    choose f hf using hrep
    have hcauchy : ∀ {m n : ℕ}, m ≤ n → f m ≡ f n [SMOD (I ^ m • (⊤ : Submodule A A))] := by
      intro m n hmn
      rw [SModEq.def]
      have h1 := AdicCompletion.transitionMap_comp_eval_apply I A hmn x
      rw [← AdicCompletion.eval_apply, ← AdicCompletion.eval_apply, hf n, hf m] at h1
      exact h1.symm
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I A) hcauchy
    refine ⟨L, AdicCompletion.ext fun n => ?_⟩
    rw [← AdicCompletion.eval_apply, ← AdicCompletion.eval_apply, AdicCompletion.eval_of,
      Submodule.mkQ_apply, hf n]
    exact (SModEq.def.mp (hL n)).symm
  let eA : A ≃ₗ[A] AdicCompletion I A := LinearEquiv.ofBijective (AdicCompletion.of I A)
    ⟨hofA_inj, hofA_surj⟩
  let eqTP := (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I B).restrictScalars A
  let eB : B ≃ₗ[A] AdicCompletion I B :=
    (TensorProduct.lid A B).symm.trans ((LinearEquiv.rTensor B eA).trans eqTP)
  have heB_eq : ∀ b : B, eB b = AdicCompletion.of I B b := by
    intro b
    change eqTP (AdicCompletion.of I A 1 ⊗ₜ[A] b) = AdicCompletion.of I B b
    have h1 : AdicCompletion.of I A 1 = (1 : AdicCompletion I A) := rfl
    rw [h1]
    simp [eqTP, AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_apply,
      AdicCompletion.ofTensorProduct_tmul]
  have hofB_inj : Function.Injective (AdicCompletion.of I B) := by
    intro b1 b2 h
    exact eB.injective (by rw [heB_eq, heB_eq, h])
  have hofB_surj : Function.Surjective (AdicCompletion.of I B) := by
    intro x
    obtain ⟨b, hb⟩ := eB.surjective x
    exact ⟨b, (heB_eq b).symm.trans hb⟩
  refine { haus' := ?_, prec' := ?_ }
  · intro b hb
    apply hofB_inj
    rw [map_zero]
    apply AdicCompletion.ext
    intro n
    rw [← AdicCompletion.eval_apply, AdicCompletion.eval_of, Submodule.mkQ_apply,
      AdicCompletion.val_zero_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (SModEq.zero.mp (hb n))
  · intro f hf
    let x : AdicCompletion I B :=
      ⟨fun n => Submodule.Quotient.mk (p := I ^ n • (⊤ : Submodule A B)) (f n),
        fun {m n} hmn => (SModEq.def.mp (hf hmn)).symm⟩
    obtain ⟨L, hL⟩ := hofB_surj x
    refine ⟨L, fun n => ?_⟩
    rw [SModEq.def]
    have := congrArg (AdicCompletion.eval I B n) hL
    rw [AdicCompletion.eval_of, Submodule.mkQ_apply] at this
    exact this.symm

private lemma lift_idempotent_adic
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal A) [IsAdicComplete I B]
    (b0 : B) (hb0 : b0 ^ 2 - b0 ∈ I.map (algebraMap A B)) :
    ∃ e : B, e ^ 2 = e ∧ e - b0 ∈ I.map (algebraMap A B) := by
  let J : Ideal B := I.map (algebraMap A B)
  have hsmul_pow : ∀ n : ℕ, (I ^ n • (⊤ : Submodule A B)) = (J ^ n).restrictScalars A := fun n => by
    rw [smul_top_eq_ideal_map_B, Ideal.map_pow]
  let seq : ℕ → B := fun t => Nat.rec b0 (fun _ b => 3 * b ^ 2 - 2 * b ^ 3) t
  have hseq_step : ∀ t : ℕ, seq (t + 1) = 3 * (seq t) ^ 2 - 2 * (seq t) ^ 3 := fun _ => rfl
  have hseq_idem : ∀ t : ℕ, (seq t) ^ 2 - seq t ∈ J ^ (2 ^ t) := by
    intro t
    induction t with
    | zero => simpa [seq] using hb0
    | succ t ih =>
      rw [hseq_step t, pow_succ, pow_mul, sq]
      have hid : (3 * seq t ^ 2 - 2 * seq t ^ 3) ^ 2 - (3 * seq t ^ 2 - 2 * seq t ^ 3) =
          (seq t ^ 2 - seq t) * (seq t ^ 2 - seq t) * (4 * seq t ^ 2 - 4 * seq t - 3) := by ring
      rw [hid]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul ih ih)
  have hseq_diff : ∀ t : ℕ, seq (t + 1) - seq t ∈ J ^ (2 ^ t) := by
    intro t
    rw [hseq_step t]
    have hid : 3 * seq t ^ 2 - 2 * seq t ^ 3 - seq t =
        (seq t ^ 2 - seq t) * (1 - 2 * seq t) := by ring
    rw [hid]
    exact Ideal.mul_mem_right _ _ (hseq_idem t)
  have hseq_cauchy : ∀ {t1 t2 : ℕ}, t1 ≤ t2 →
      seq t1 ≡ seq t2 [SMOD (I ^ t1 • (⊤ : Submodule A B))] := by
    intro t1 t2 hle
    rw [SModEq.sub_mem, hsmul_pow t1]
    have hmem : ∀ d : ℕ, seq (t1 + d) - seq t1 ∈ J ^ t1 := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep : seq (t1 + d + 1) - seq (t1 + d) ∈ J ^ t1 :=
          Ideal.pow_le_pow_right (le_trans (Nat.le_add_right t1 d)
            (Nat.le_of_lt Nat.lt_two_pow_self)) (hseq_diff (t1 + d))
        have hsum : seq (t1 + (d + 1)) - seq t1 =
            (seq (t1 + d + 1) - seq (t1 + d)) + (seq (t1 + d) - seq t1) := by ring
        rw [hsum]
        exact add_mem hstep ih
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    change seq t1 - seq (t1 + d) ∈ J ^ t1
    have := neg_mem (hmem d)
    simpa only [neg_sub] using this
  obtain ⟨e, he⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I B) hseq_cauchy
  have he_mem : ∀ t : ℕ, seq t - e ∈ J ^ t := fun t => by
    have := SModEq.sub_mem.mp (he t)
    rwa [hsmul_pow t] at this
  refine ⟨e, ?_, ?_⟩
  · rw [← sub_eq_zero, IsHausdorff.eq_iff_smodEq (I := I)]
    intro t
    rw [SModEq.zero, hsmul_pow t]
    change e ^ 2 - e ∈ J ^ t
    have h1 : seq t ^ 2 - seq t ∈ J ^ t :=
      Ideal.pow_le_pow_right (Nat.le_of_lt Nat.lt_two_pow_self) (hseq_idem t)
    have hid : e ^ 2 - e = (seq t ^ 2 - seq t) - (seq t - e) * (seq t + e - 1) := by ring
    rw [hid]
    exact sub_mem h1 (Ideal.mul_mem_right _ _ (he_mem t))
  · have h1 : e - seq 1 ∈ J := by
      have := neg_mem (he_mem 1)
      simpa only [pow_one, neg_sub] using this
    have h2 : seq 1 - b0 ∈ J := by
      change seq (0 + 1) - seq 0 ∈ J
      simpa only [pow_zero, pow_one] using hseq_diff 0
    have hsum : e - b0 = (e - seq 1) + (seq 1 - b0) := by ring
    rw [hsum]
    exact add_mem h1 h2

private lemma exists_idempotent_of_finite_dim_alg {k C : Type*} [Field k] [CommRing C]
    [Algebra k C] [Module.Finite k C] (c : C) :
    ∃ (n : ℕ) (a : C), 1 ≤ n ∧ c ^ n = c ^ (n + 1) * a ∧ (c ^ n * a ^ n) ^ 2 = c ^ n * a ^ n := by
  let S : ℕ → Submodule k C := fun t => (Ideal.span {c ^ t}).restrictScalars k
  have hS_anti : ∀ t : ℕ, S (t + 1) ≤ S t := by
    intro t z hz
    change z ∈ Ideal.span {c ^ t}
    change z ∈ Ideal.span {c ^ (t + 1)} at hz
    rw [Ideal.mem_span_singleton] at hz ⊢
    rcases hz with ⟨r, rfl⟩
    exact ⟨c * r, by rw [pow_succ]; ring⟩
  have hmin : ∃ n : ℕ, 1 ≤ n ∧ Module.finrank k (S n) ≤ Module.finrank k (S (n + 1)) := by
    by_contra hall
    push Not at hall
    have hdec : ∀ t : ℕ, Module.finrank k (S (t + 1)) + t ≤ Module.finrank k (S 1) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hlt := hall (t + 1) (Nat.succ_pos t)
        omega
    have := hdec (Module.finrank k (S 1) + 1)
    omega
  rcases hmin with ⟨n, hn1, hle_fr⟩
  have hSn_eq : S (n + 1) = S n :=
    Submodule.eq_of_le_of_finrank_eq (hS_anti n)
      (le_antisymm (Submodule.finrank_mono (hS_anti n)) hle_fr)
  have hcn_mem : c ^ n ∈ Ideal.span {c ^ (n + 1)} := by
    change c ^ n ∈ S (n + 1)
    rw [hSn_eq]
    exact Ideal.mem_span_singleton_self (c ^ n)
  rcases Ideal.mem_span_singleton.mp hcn_mem with ⟨a, ha⟩
  have hiter : ∀ t : ℕ, c ^ n = c ^ (n + t) * a ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc c ^ n = c ^ (n + t) * a ^ t := ih
        _ = c ^ n * c ^ t * a ^ t := by rw [pow_add]
        _ = (c ^ (n + 1) * a) * c ^ t * a ^ t := by rw [ha]
        _ = c ^ (n + (t + 1)) * a ^ (t + 1) := by rw [pow_add, pow_add, pow_succ, pow_succ]; ring
  refine ⟨n, a, hn1, ha, ?_⟩
  have hnn := hiter n
  calc (c ^ n * a ^ n) ^ 2 = (c ^ (n + n) * a ^ n) * a ^ n := by rw [pow_add]; ring
    _ = c ^ n * a ^ n := by rw [← hnn]

private lemma isLocalRing_of_finite_of_isAdicComplete
    {A B : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B] :
    IsLocalRing B := by
  let mA := IsLocalRing.maximalIdeal A
  have _ : IsAdicComplete mA B := isAdicComplete_of_finite_of_isAdicComplete mA
  let J : Ideal B := mA.map (algebraMap A B)
  have hJ_le_max : ∀ M : Ideal B, M.IsMaximal → J ≤ M := by
    intro M hM
    have _ := hM
    have hcomap_eq : M.comap (algebraMap A B) = mA :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) (S := B) M)
    exact Ideal.map_le_iff_le_comap.mpr (le_of_eq hcomap_eq.symm)
  obtain ⟨M₀, hM₀⟩ := Ideal.exists_maximal B
  refine IsLocalRing.of_unique_max_ideal ⟨M₀, hM₀, fun M hM => ?_⟩
  by_contra hne
  have hcop : M ⊔ M₀ = ⊤ := Ideal.isCoprime_iff_sup_eq.mp (isCoprime_of_isMaximal_ne_B hM hM₀ hne)
  have h1mem : (1 : B) ∈ M ⊔ M₀ := hcop ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp h1mem with ⟨x, hxM, y, hyM₀, hxy⟩
  let k := A ⧸ mA
  let _ : Field k := Ideal.Quotient.field mA
  let C := B ⧸ J
  let fkC : k →+* C := Ideal.Quotient.lift mA ((Ideal.Quotient.mk J).comp (algebraMap A B))
    fun a ha => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ ha
  let _ : Algebra k C := fkC.toAlgebra
  have _ : Module.Finite k C := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
    rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
    refine ⟨s.card, fun i => Ideal.Quotient.mk J (s.equivFin.symm i).1, ?_⟩
    rw [eq_top_iff]
    intro z _
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hb : b ∈ Submodule.span A (s : Set B) := hs.symm ▸ Submodule.mem_top
    rw [Finsupp.mem_span_iff_linearCombination] at hb
    rcases hb with ⟨coeff, rfl⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun w _ => ?_
    have hsm : Ideal.Quotient.mk J (coeff w • (w : B)) =
        (Ideal.Quotient.mk mA (coeff w)) • Ideal.Quotient.mk J (w : B) := by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]; rfl
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s.equivFin w, by simp⟩)
  let c : C := Ideal.Quotient.mk J x
  obtain ⟨n, a, hn1, ha, he0C_idem⟩ := exists_idempotent_of_finite_dim_alg (k := k) c
  obtain ⟨b0, hb0⟩ := Ideal.Quotient.mk_surjective (c ^ n * a ^ n)
  have hb0_idem : b0 ^ 2 - b0 ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hb0, he0C_idem, sub_self]
  obtain ⟨e, he_idem, he_sub_b0⟩ := lift_idempotent_adic mA b0 hb0_idem
  have hM_proj : Ideal.Quotient.mk M e = 0 := by
    let fJM : C →+* B ⧸ M := Ideal.Quotient.factor (hJ_le_max M hM)
    have he_eq : Ideal.Quotient.mk M e = Ideal.Quotient.mk M b0 := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hJ_le_max M hM he_sub_b0
    rw [he_eq]
    change fJM (Ideal.Quotient.mk J b0) = 0
    rw [hb0, map_mul, map_pow]
    have hfc : fJM c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hxM
    rw [hfc, zero_pow (by omega), zero_mul]
  have hM0_proj : Ideal.Quotient.mk M₀ e = 1 := by
    let fJM0 : C →+* B ⧸ M₀ := Ideal.Quotient.factor (hJ_le_max M₀ hM₀)
    have he_eq : Ideal.Quotient.mk M₀ e = Ideal.Quotient.mk M₀ b0 := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hJ_le_max M₀ hM₀ he_sub_b0
    rw [he_eq]
    change fJM0 (Ideal.Quotient.mk J b0) = 1
    rw [hb0]
    have hfc : fJM0 c = 1 := by
      change Ideal.Quotient.mk M₀ x = 1
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk M₀), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      have : x - 1 = -y := by calc x - 1 = x - (x + y) := by rw [hxy]
        _ = -y := by ring
      rw [this]
      exact neg_mem hyM₀
    have hfa : fJM0 a = 1 := by
      have := congrArg fJM0 ha
      rw [map_mul, map_pow, map_pow, hfc, one_pow, one_pow, one_mul] at this
      exact this.symm
    rw [map_mul, map_pow, map_pow, hfc, hfa, one_pow, one_mul]
  have he_ne_zero : e ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hM0_proj; have _ := hM₀; exact zero_ne_one hM0_proj
  have he_ne_one : e ≠ 1 := fun h1 => by
    rw [h1, map_one] at hM_proj; have _ := hM; exact one_ne_zero hM_proj
  have hprod0 : e * (e - 1) = 0 := by rw [mul_sub, mul_one, ← sq, he_idem, sub_self]
  rcases mul_eq_zero.mp hprod0 with h0 | h1
  · exact he_ne_zero h0
  · exact he_ne_one (sub_eq_zero.mp h1)

/-! ### Section 2: Quadratic Field Extension Building Block `QuadExt K d` -/

private structure QuadExt (K : Type*) (d : K) where
  re : K
  im : K

namespace QuadExt

variable {K : Type*} {d : K}

private lemma ext {x y : QuadExt K d} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; congr

private instance [Zero K] : Zero (QuadExt K d) := ⟨⟨0, 0⟩⟩
private instance [Zero K] [One K] : One (QuadExt K d) := ⟨⟨1, 0⟩⟩
private instance [Add K] : Add (QuadExt K d) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance [Neg K] : Neg (QuadExt K d) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance [Sub K] : Sub (QuadExt K d) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance [Add K] [Mul K] : Mul (QuadExt K d) :=
  ⟨fun x y => ⟨x.re * y.re + d * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
private instance [Zero K] [Mul K] : SMul K (QuadExt K d) :=
  ⟨fun c x => ⟨c * x.re, c * x.im⟩⟩

@[simp] private lemma zero_re [Zero K] : (0 : QuadExt K d).re = 0 := rfl
@[simp] private lemma zero_im [Zero K] : (0 : QuadExt K d).im = 0 := rfl
@[simp] private lemma one_re [Zero K] [One K] : (1 : QuadExt K d).re = 1 := rfl
@[simp] private lemma one_im [Zero K] [One K] : (1 : QuadExt K d).im = 0 := rfl
@[simp] private lemma neg_re [Neg K] (x : QuadExt K d) : (-x).re = -x.re := rfl
@[simp] private lemma neg_im [Neg K] (x : QuadExt K d) : (-x).im = -x.im := rfl
@[simp] private lemma add_re [Add K] (x y : QuadExt K d) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma add_im [Add K] (x y : QuadExt K d) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma gen_re [Zero K] [One K] : (⟨0, 1⟩ : QuadExt K d).re = 0 := rfl
@[simp] private lemma gen_im [Zero K] [One K] : (⟨0, 1⟩ : QuadExt K d).im = 1 := rfl

private instance [CommRing K] : CommRing (QuadExt K d) where
  add_assoc x y z := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := ext (zero_add _) (zero_add _)
  add_zero x := ext (add_zero _) (add_zero _)
  add_comm x y := ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel x := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := ext
    (by
      change (x.re * y.re + d * x.im * y.im) * z.re + d * (x.re * y.im + x.im * y.re) * z.im =
        x.re * (y.re * z.re + d * y.im * z.im) + d * x.im * (y.re * z.im + y.im * z.re)
      ring)
    (by
      change (x.re * y.re + d * x.im * y.im) * z.im + (x.re * y.im + x.im * y.re) * z.re =
        x.re * (y.re * z.im + y.im * z.re) + x.im * (y.re * z.re + d * y.im * z.im)
      ring)
  one_mul x := ext (by change 1 * x.re + d * 0 * x.im = x.re; ring)
    (by change 1 * x.im + 0 * x.re = x.im; ring)
  mul_one x := ext (by change x.re * 1 + d * x.im * 0 = x.re; ring)
    (by change x.re * 0 + x.im * 1 = x.im; ring)
  mul_comm x y := ext
    (by change x.re * y.re + d * x.im * y.im = y.re * x.re + d * y.im * x.im; ring)
    (by change x.re * y.im + x.im * y.re = y.re * x.im + y.im * x.re; ring)
  left_distrib x y z := ext
    (by
      change x.re * (y.re + z.re) + d * x.im * (y.im + z.im) =
        (x.re * y.re + d * x.im * y.im) + (x.re * z.re + d * x.im * z.im)
      ring)
    (by
      change x.re * (y.im + z.im) + x.im * (y.re + z.re) =
        (x.re * y.im + x.im * y.re) + (x.re * z.im + x.im * z.re)
      ring)
  right_distrib x y z := ext
    (by
      change (x.re + y.re) * z.re + d * (x.im + y.im) * z.im =
        (x.re * z.re + d * x.im * z.im) + (y.re * z.re + d * y.im * z.im)
      ring)
    (by
      change (x.re + y.re) * z.im + (x.im + y.im) * z.re =
        (x.re * z.im + x.im * z.re) + (y.re * z.im + y.im * z.re)
      ring)
  zero_mul x := ext (by change 0 * x.re + d * 0 * x.im = 0; ring)
    (by change 0 * x.im + 0 * x.re = 0; ring)
  mul_zero x := ext (by change x.re * 0 + d * x.im * 0 = 0; ring)
    (by change x.re * 0 + x.im * 0 = 0; ring)

private def algMap [CommRing K] : K →+* QuadExt K d where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_mul' a b := ext (by change a * b = a * b + d * 0 * 0; ring)
    (by change 0 = a * 0 + 0 * b; ring)
  map_zero' := rfl
  map_add' a b := ext rfl (by change 0 = 0 + 0; ring)

private instance [CommRing K] : Algebra K (QuadExt K d) where
  algebraMap := algMap
  smul_def' c x := ext (by change c * x.re = c * x.re + d * 0 * x.im; ring)
    (by change c * x.im = c * x.im + 0 * x.re; ring)
  commutes' c x := mul_comm _ _

private def gen [Zero K] [One K] : QuadExt K d := ⟨0, 1⟩

private lemma gen_sq [CommRing K] : (gen (K := K) (d := d)) ^ 2 = algebraMap K (QuadExt K d) d := by
  rw [sq]
  exact ext (by change 0 * 0 + d * 1 * 1 = d; ring) (by change 0 * 1 + 1 * 0 = 0; ring)

private noncomputable instance instField [Field K] [hd : Fact (∀ t : K, t ^ 2 ≠ d)] :
    Field (QuadExt K d) := by
  let _ : DecidableEq (QuadExt K d) := Classical.decEq _
  let norm (x : QuadExt K d) : K := x.re ^ 2 - d * x.im ^ 2
  have hnorm_ne : ∀ x : QuadExt K d, x ≠ 0 → norm x ≠ 0 := by
    intro x hx h0
    by_cases him : x.im = 0
    · have hre : x.re = 0 := by
        have : x.re ^ 2 = 0 := by simpa [norm, him] using h0
        exact eq_zero_of_pow_eq_zero this
      exact hx (ext hre him)
    · apply hd.out (x.re / x.im)
      have hsq : x.re ^ 2 = d * x.im ^ 2 := sub_eq_zero.mp h0
      rw [div_pow, hsq, mul_div_cancel_right₀ _ (pow_ne_zero 2 him)]
  let invFun (x : QuadExt K d) : QuadExt K d :=
    if x = 0 then 0 else ⟨x.re / norm x, -x.im / norm x⟩
  refine
    { (inferInstance : CommRing (QuadExt K d)) with
      inv := invFun
      exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg QuadExt.re h)⟩
      inv_zero := if_pos rfl
      mul_inv_cancel := fun x hx => by
        dsimp only [invFun]
        rw [if_neg hx]
        have hn : norm x ≠ 0 := hnorm_ne x hx
        refine ext ?_ ?_
        · change x.re * (x.re / norm x) + d * x.im * (-x.im / norm x) = 1
          dsimp only [norm] at hn ⊢
          field_simp [hn]
          ring
        · change x.re * (-x.im / norm x) + x.im * (x.re / norm x) = 0
          field_simp [hn]
          ring
      nnqsmul := _
      qsmul := _ }

private noncomputable def basisFin2 [Field K] : Module.Basis (Fin 2) K (QuadExt K d) :=
  Module.Basis.ofEquivFun
    { toFun := fun x i => if i = 0 then x.re else x.im
      invFun := fun f => ⟨f 0, f 1⟩
      left_inv := fun x => ext rfl rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl
      map_add' := fun x y => by ext i; fin_cases i <;> rfl
      map_smul' := fun c x => by ext i; fin_cases i <;> rfl }

private lemma finiteDimensional [Field K] : FiniteDimensional K (QuadExt K d) :=
  Module.Finite.of_basis (basisFin2 (K := K) (d := d))

private lemma finrank_eq_two [Field K] : Module.finrank K (QuadExt K d) = 2 := by
  rw [Module.finrank_eq_card_basis (basisFin2 (K := K) (d := d)), Fintype.card_fin]

private lemma not_sq_in_quadExt [Field K] (h2 : (2 : K) ≠ 0)
    {c : K} (hc : ∀ t : K, t ^ 2 ≠ c) (hcd : ∀ t : K, t ^ 2 ≠ c * d) :
    ∀ z : QuadExt K d, z ^ 2 ≠ algebraMap K (QuadExt K d) c := by
  intro z hz
  rw [sq] at hz
  have hre : z.re * z.re + d * z.im * z.im = c := congrArg QuadExt.re hz
  have him : z.re * z.im + z.im * z.re = 0 := congrArg QuadExt.im hz
  have h2ri : (2 : K) * z.re * z.im = 0 := by
    calc (2 : K) * z.re * z.im = z.re * z.im + z.im * z.re := by ring
      _ = 0 := him
  rcases mul_eq_zero.mp h2ri with h2r | him0
  · have hre0 : z.re = 0 := (mul_eq_zero.mp h2r).resolve_left h2
    rw [hre0, zero_mul, zero_add] at hre
    apply hcd (d * z.im)
    calc (d * z.im) ^ 2 = (d * z.im * z.im) * d := by ring
      _ = c * d := by rw [hre]
  · simp [him0] at hre
    exact hc z.re (by rw [sq, hre])

private def liftAut {F : Type*} [Field F] [CommRing K] [Algebra F K]
    [Algebra F (QuadExt K d)] [IsScalarTower F K (QuadExt K d)]
    (σ : K ≃ₐ[F] K) (hσd : σ d = d) (neg : Bool) : QuadExt K d ≃ₐ[F] QuadExt K d where
  toFun := fun x => ⟨σ x.re, if neg then -(σ x.im) else σ x.im⟩
  invFun := fun x => ⟨σ.symm x.re, if neg then -(σ.symm x.im) else σ.symm x.im⟩
  left_inv := fun x => by cases neg <;> exact ext (σ.symm_apply_apply _) (by simp)
  right_inv := fun x => by cases neg <;> exact ext (σ.apply_symm_apply _) (by simp)
  map_add' := fun x y => by cases neg <;> exact ext (map_add σ _ _) (by simp [map_add, add_comm])
  map_mul' := fun x y => by
    cases neg
    · refine ext ?_ ?_
      · change σ (x.re * y.re + d * x.im * y.im) = σ x.re * σ y.re + d * σ x.im * σ y.im
        simp [map_add, map_mul, hσd]
      · change σ (x.re * y.im + x.im * y.re) = σ x.re * σ y.im + σ x.im * σ y.re
        simp [map_add, map_mul]
    · refine ext ?_ ?_
      · change σ (x.re * y.re + d * x.im * y.im) =
          σ x.re * σ y.re + d * (-σ x.im) * (-σ y.im)
        simp [map_add, map_mul, hσd]
      · change -(σ (x.re * y.im + x.im * y.re)) =
          σ x.re * (-σ y.im) + (-σ x.im) * σ y.re
        simp [map_add, map_mul]; ring
  commutes' := fun r => by
    rw [IsScalarTower.algebraMap_apply F K (QuadExt K d)]
    cases neg <;> exact ext (σ.commutes r) (by simp [algebraMap, algMap])

private lemma liftAut_algMap {F : Type*} [Field F] [CommRing K] [Algebra F K]
    [Algebra F (QuadExt K d)] [IsScalarTower F K (QuadExt K d)]
    (σ : K ≃ₐ[F] K) (hσd : σ d = d) (neg : Bool) (x : K) :
    liftAut σ hσd neg (algebraMap K (QuadExt K d) x) = algebraMap K (QuadExt K d) (σ x) := by
  cases neg <;> exact ext rfl (by simp [liftAut, algebraMap, algMap])

private lemma liftAut_gen {F : Type*} [Field F] [CommRing K] [Algebra F K]
    [Algebra F (QuadExt K d)] [IsScalarTower F K (QuadExt K d)]
    (σ : K ≃ₐ[F] K) (hσd : σ d = d) (neg : Bool) :
    liftAut σ hσd neg (gen : QuadExt K d) = if neg then -gen else gen := by
  cases neg <;> exact ext (by simp [liftAut, gen]) (by simp [liftAut, gen])

end QuadExt

/-! ### Section 3: The Complete Regular Local Ring `R0 = ℂ⟦x⟧⟦y⟧` -/

private abbrev A0 : Type := PowerSeries ℂ
private abbrev R0 : Type := PowerSeries A0

private noncomputable def xR : R0 := PowerSeries.C PowerSeries.X
private noncomputable def yR : R0 := PowerSeries.X
private noncomputable def zR : R0 := xR + yR

private instance instIsLocalRingR0 : IsLocalRing R0 := by
  refine IsLocalRing.of_nonunits_add fun {a b} ha hb => ?_
  rw [mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff, map_add]
  have ha' : PowerSeries.constantCoeff a ∈ nonunits A0 := by
    rwa [mem_nonunits_iff, ← PowerSeries.isUnit_iff_constantCoeff]
  have hb' : PowerSeries.constantCoeff b ∈ nonunits A0 := by
    rwa [mem_nonunits_iff, ← PowerSeries.isUnit_iff_constantCoeff]
  exact IsLocalRing.nonunits_add ha' hb'

private lemma not_isUnit_X_A0 : ¬ IsUnit (PowerSeries.X : A0) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X]
  exact not_isUnit_zero

private lemma maximalIdeal_R0_eq :
    IsLocalRing.maximalIdeal R0 = Ideal.span {yR, xR} := by
  apply le_antisymm
  · intro f hf
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff] at hf
    have hA0 : PowerSeries.constantCoeff f ∈ Ideal.span ({PowerSeries.X} : Set A0) := by
      rw [← PowerSeries.maximalIdeal_eq_span_X, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hf
    rcases Ideal.mem_span_singleton.mp hA0 with ⟨g, hg⟩
    have hfy : f - PowerSeries.C (PowerSeries.constantCoeff f) ∈ Ideal.span ({yR} : Set R0) := by
      rw [Ideal.mem_span_singleton, yR]
      exact PowerSeries.X_dvd_iff.mpr (by simp)
    have hfx : PowerSeries.C (PowerSeries.constantCoeff f) ∈ Ideal.span ({xR} : Set R0) := by
      rw [Ideal.mem_span_singleton, hg, map_mul]
      exact ⟨PowerSeries.C g, rfl⟩
    have hadd : f = (f - PowerSeries.C (PowerSeries.constantCoeff f)) +
        PowerSeries.C (PowerSeries.constantCoeff f) := by ring
    rw [hadd]
    exact add_mem
      (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert yR {xR})) hfy)
      (Ideal.span_mono
        (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem yR (Set.mem_singleton xR))) hfx)
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        PowerSeries.isUnit_iff_constantCoeff, yR, PowerSeries.constantCoeff_X]
      exact not_isUnit_zero
    · rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        PowerSeries.isUnit_iff_constantCoeff, xR, PowerSeries.constantCoeff_C]
      exact not_isUnit_X_A0

private noncomputable def psMapEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    PowerSeries R ≃+* PowerSeries S :=
  RingEquiv.ofRingHom (PowerSeries.map e.toRingHom) (PowerSeries.map e.symm.toRingHom)
    (by
      refine RingHom.ext fun f => PowerSeries.ext fun n => ?_
      simp [PowerSeries.coeff_map])
    (by
      refine RingHom.ext fun f => PowerSeries.ext fun n => ?_
      simp [PowerSeries.coeff_map])

private lemma psMapEquiv_apply {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (f : PowerSeries R) : psMapEquiv e f = PowerSeries.map e.toRingHom f := rfl

private noncomputable def mvFin2EquivR0 : MvPowerSeries (Fin 2) ℂ ≃+* R0 :=
  let e1 : MvPowerSeries (Fin 2) ℂ ≃+* PowerSeries (MvPowerSeries (Fin 1) ℂ) :=
    (MvPowerSeries.finSuccEquiv ℂ 1).toRingEquiv
  let e0 : MvPowerSeries (Fin 1) ℂ ≃+* A0 :=
    ((MvPowerSeries.finSuccEquiv ℂ 0).toRingEquiv).trans
      (psMapEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) ℂ).toRingEquiv)
  e1.trans (psMapEquiv e0)

private lemma mvFin2EquivR0_X0 : mvFin2EquivR0 (MvPowerSeries.X 0) = yR := by
  dsimp only [mvFin2EquivR0, RingEquiv.trans_apply]
  rw [psMapEquiv_apply, AlgEquiv.coe_ringEquiv, MvPowerSeries.finSuccEquiv_X_zero,
    PowerSeries.map_X]
  rfl

private lemma mvFin2EquivR0_X1 : mvFin2EquivR0 (MvPowerSeries.X 1) = xR := by
  dsimp only [mvFin2EquivR0, RingEquiv.trans_apply]
  rw [psMapEquiv_apply, AlgEquiv.coe_ringEquiv,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
    MvPowerSeries.finSuccEquiv_X_succ, PowerSeries.map_C]
  congr 1
  change psMapEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) ℂ).toRingEquiv
    (MvPowerSeries.finSuccEquiv ℂ 0 (MvPowerSeries.X 0)) = PowerSeries.X
  rw [psMapEquiv_apply, MvPowerSeries.finSuccEquiv_X_zero, PowerSeries.map_X]

private instance instIsAdicCompleteR0 : IsAdicComplete (IsLocalRing.maximalIdeal R0) R0 := by
  have hmap : Ideal.map mvFin2EquivR0
      (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) ℂ))) =
      IsLocalRing.maximalIdeal R0 := by
    rw [Ideal.map_span, maximalIdeal_R0_eq]
    congr 1
    ext f
    simp only [Set.mem_image, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i
      · exact Or.inl mvFin2EquivR0_X0
      · exact Or.inr mvFin2EquivR0_X1
    · rintro (rfl | rfl)
      · exact ⟨MvPowerSeries.X 0, ⟨0, rfl⟩, mvFin2EquivR0_X0⟩
      · exact ⟨MvPowerSeries.X 1, ⟨1, rfl⟩, mvFin2EquivR0_X1⟩
  rw [← hmap]
  exact (IsAdicComplete.congr_ringEquiv
    (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) ℂ)))
    mvFin2EquivR0).mpr inferInstance

private lemma prime_yR : Prime yR := by
  have hker : RingHom.ker (PowerSeries.constantCoeff : R0 →+* A0) = Ideal.span {yR} := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, yR, PowerSeries.X_dvd_iff]
  have hprime : (Ideal.span {yR} : Ideal R0).IsPrime := by
    rw [← hker]
    exact RingHom.ker_isPrime _
  exact (Ideal.span_singleton_prime PowerSeries.X_ne_zero).mp hprime

private lemma prime_xR : Prime xR := by
  let φ : R0 →+* PowerSeries ℂ := PowerSeries.map (PowerSeries.constantCoeff : A0 →+* ℂ)
  have hker : RingHom.ker φ = Ideal.span {xR} := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hf
      have hcoeff : ∀ n : ℕ, PowerSeries.X ∣ PowerSeries.coeff n f := fun n => by
        rw [PowerSeries.X_dvd_iff]
        have := congrArg (PowerSeries.coeff n) hf
        simpa [φ] using this
      choose g hg using hcoeff
      refine ⟨PowerSeries.mk g, ?_⟩
      ext n
      rw [xR, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hg n]
    · rintro ⟨g, rfl⟩
      ext n
      simp [φ, xR]
  have hx_ne : xR ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp [xR] at this
  have hprime : (Ideal.span {xR} : Ideal R0).IsPrime := by
    rw [← hker]
    exact RingHom.ker_isPrime _
  exact (Ideal.span_singleton_prime hx_ne).mp hprime

private lemma order_map_distinguished {P : Polynomial A0}
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal A0)) :
    ((P : R0).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A0))).order.toNat =
      P.natDegree := by
  let mkM := Ideal.Quotient.mk (IsLocalRing.maximalIdeal A0)
  have _ : Nontrivial (A0 ⧸ IsLocalRing.maximalIdeal A0) :=
    Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal A0).ne_top
  have hmap : (P : R0).map mkM = PowerSeries.X ^ P.natDegree := by
    ext n
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, PowerSeries.coeff_X_pow]
    split_ifs with h
    · subst h; rw [hP.2.coeff_natDegree, map_one]
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · exact Ideal.Quotient.eq_zero_iff_mem.mpr (hP.1.1 hlt)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
  have hord : ((PowerSeries.X : PowerSeries (A0 ⧸ IsLocalRing.maximalIdeal A0)) ^
      P.natDegree).order =
      (P.natDegree : ENat) := by
    rw [PowerSeries.order_eq_nat]
    exact ⟨by simp [PowerSeries.coeff_X_pow],
      fun i hi => by simp [PowerSeries.coeff_X_pow, ne_of_lt hi]⟩
  rw [hmap, hord, ENat.toNat_natCast]

private lemma prime_zR : Prime zR := by
  let Pdist : Polynomial A0 := Polynomial.X + Polynomial.C PowerSeries.X
  have hPdist : Pdist.IsDistinguishedAt (IsLocalRing.maximalIdeal A0) := by
    refine ⟨⟨fun {i} hi => ?_⟩, Polynomial.monic_X_add_C _⟩
    have hdeg : Pdist.natDegree = 1 := Polynomial.natDegree_X_add_C _
    rw [hdeg] at hi
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    rw [PowerSeries.maximalIdeal_eq_span_X]
    simp [Pdist]
  have hPcoe : (Pdist : R0) = zR := by simp [Pdist, zR, xR, yR, add_comm]
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal A0) A0 := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  have hdiv : PowerSeries.IsWeierstrassDivisorAt (Pdist : R0) (IsLocalRing.maximalIdeal A0) :=
    hPdist.isWeierstrassDivisorAt'
  have hord : ((Pdist : R0).map
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A0))).order.toNat = 1 := by
    rw [order_map_distinguished hPdist, Polynomial.natDegree_X_add_C]
  have hdecomp : ∀ f : R0, ∃ (q : R0) (c : A0), f = zR * q + PowerSeries.C c := by
    intro f
    have hd := hdiv.isWeierstrassDivisionAt_div_mod f
    have hdeg : (hdiv.mod f).degree < (1 : WithBot ℕ) := by
      have h1 := hd.1; rw [hord] at h1; simpa using h1
    have hmod_eq : hdiv.mod f = Polynomial.C ((hdiv.mod f).coeff 0) := by
      apply Polynomial.ext
      intro k
      cases k with
      | zero => simp
      | succ m =>
        rw [Polynomial.coeff_C_succ]
        exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hdeg (Nat.cast_le.mpr (Nat.succ_pos m)))
    refine ⟨hdiv.div f, (hdiv.mod f).coeff 0, ?_⟩
    rw [← hPcoe, ← Polynomial.coe_C, ← hmod_eq]
    exact hd.2
  have hC_dvd_zero : ∀ c : A0, zR ∣ PowerSeries.C c → c = 0 := by
    rintro c ⟨q, hq⟩
    have hq0 : c = PowerSeries.X * PowerSeries.coeff 0 q := by
      have h := congrArg (PowerSeries.coeff 0) hq
      simpa [zR, xR, yR, add_mul, PowerSeries.coeff_C_mul] using h
    have hq_succ : ∀ n : ℕ,
        PowerSeries.coeff n q = -PowerSeries.X * PowerSeries.coeff (n + 1) q := by
      intro n
      have h := congrArg (PowerSeries.coeff (n + 1)) hq
      simp only [PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, zR, xR, yR, add_mul,
        map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul] at h
      exact (eq_neg_of_add_eq_zero_right h.symm).trans (by ring)
    have hchain : ∀ m : ℕ,
        PowerSeries.coeff 0 q = (-PowerSeries.X) ^ m * PowerSeries.coeff m q := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [ih, hq_succ m, pow_succ]; ring
    have hcoeff_pow : ∀ (m k : ℕ) (t : A0), k < m →
        PowerSeries.coeff k (PowerSeries.X ^ m * t) = 0 := by
      intro m
      induction m with
      | zero => intro k _ hk; omega
      | succ m ih =>
        intro k t hk
        rw [pow_succ', mul_assoc]
        cases k with
        | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
        | succ k => rw [PowerSeries.coeff_succ_X_mul]; exact ih k t (Nat.succ_lt_succ_iff.mp hk)
    ext k
    have hck : c = PowerSeries.X ^ (k + 1) * ((-1) ^ k * PowerSeries.coeff k q) := by
      rw [hq0, hchain k, neg_eq_neg_one_mul, mul_pow, pow_succ']; ring
    rw [hck, map_zero]
    exact hcoeff_pow (k + 1) k _ (Nat.lt_succ_self k)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg (PowerSeries.coeff 1) h
    simp [zR, xR, yR] at this
  · rw [PowerSeries.isUnit_iff_constantCoeff, zR, xR, yR, map_add,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
    exact not_isUnit_X_A0
  · intro f g hfg
    obtain ⟨q1, c1, rfl⟩ := hdecomp f
    obtain ⟨q2, c2, rfl⟩ := hdecomp g
    have hmul : zR ∣ PowerSeries.C (c1 * c2) := by
      have hid : (zR * q1 + PowerSeries.C c1) * (zR * q2 + PowerSeries.C c2) =
          zR * (zR * q1 * q2 + q1 * PowerSeries.C c2 + PowerSeries.C c1 * q2) +
            PowerSeries.C (c1 * c2) := by rw [map_mul]; ring
      rw [hid] at hfg
      have hsub := dvd_sub hfg (dvd_mul_right zR
        (zR * q1 * q2 + q1 * PowerSeries.C c2 + PowerSeries.C c1 * q2))
      simpa using hsub
    rcases mul_eq_zero.mp (hC_dvd_zero (c1 * c2) hmul) with rfl | rfl
    · exact Or.inl ⟨q1, by simp⟩
    · exact Or.inr ⟨q2, by simp⟩

private lemma not_dvd_yR_xR : ¬ (yR ∣ xR) := by
  rw [yR, PowerSeries.X_dvd_iff]
  simp [xR]

private lemma not_dvd_yR_zR : ¬ (yR ∣ zR) := by
  rw [yR, PowerSeries.X_dvd_iff]
  simp [zR, xR, yR]

private lemma not_dvd_xR_yR : ¬ (xR ∣ yR) := by
  rintro ⟨g, hg⟩
  have := congrArg (fun f : R0 => PowerSeries.constantCoeff (PowerSeries.coeff 1 f)) hg
  simp [xR, yR, PowerSeries.coeff_C_mul] at this

private lemma not_dvd_xR_zR : ¬ (xR ∣ zR) := by
  rintro ⟨g, hg⟩
  have := congrArg (fun f : R0 => PowerSeries.constantCoeff (PowerSeries.coeff 1 f)) hg
  simp [zR, xR, yR, PowerSeries.coeff_C_mul] at this

private lemma not_dvd_zR_xR : ¬ (zR ∣ xR) := by
  rintro ⟨g, hg⟩
  have hc0 := congrArg PowerSeries.constantCoeff hg
  have hc1 := congrArg (PowerSeries.coeff 1) hg
  simp only [zR, xR, yR, map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
    add_zero] at hc0
  have hg0 : PowerSeries.constantCoeff g = 1 :=
    mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℂ)) (by simpa [mul_one] using hc0.symm)
  have h1 : PowerSeries.X * PowerSeries.coeff 1 g + PowerSeries.constantCoeff g = 0 := by
    have hcoeff : PowerSeries.coeff 1 ((PowerSeries.C PowerSeries.X + PowerSeries.X) * g) =
        PowerSeries.X * PowerSeries.coeff 1 g + PowerSeries.constantCoeff g := by
      rw [add_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_eq_constantCoeff]
    change PowerSeries.coeff 1 (PowerSeries.C PowerSeries.X) =
      PowerSeries.coeff 1 ((PowerSeries.C PowerSeries.X + PowerSeries.X) * g) at hc1
    rw [hcoeff] at hc1
    simpa [PowerSeries.coeff_C] using hc1.symm
  rw [hg0] at h1
  have hcc := congrArg PowerSeries.constantCoeff h1
  simp at hcc

private lemma not_dvd_zR_yR : ¬ (zR ∣ yR) := by
  intro h
  apply not_dvd_zR_xR
  have : xR = zR - yR := by simp [zR]
  rw [this]
  exact dvd_sub dvd_rfl h

private lemma not_sq_mul_of_prime_dvd {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R]
    {p u v P : R}
    (hp : Prime p) (hv0 : v ≠ 0) (hdvd : p ∣ P) (hndvd2 : ¬ (p ^ 2 ∣ P))
    (hrel : u ^ 2 = v ^ 2 * P) : False := by
  have hP0 : P ≠ 0 := fun h0 => hndvd2 (h0 ▸ dvd_zero _)
  have hu0 : u ≠ 0 := fun hu => by
    rw [hu, zero_pow (by norm_num)] at hrel
    exact (mul_ne_zero (pow_ne_zero 2 hv0) hP0) hrel.symm
  have hfm_u : FiniteMultiplicity p u := FiniteMultiplicity.of_prime_left hp hu0
  have hfm_v : FiniteMultiplicity p v := FiniteMultiplicity.of_prime_left hp hv0
  have hfm_rhs : FiniteMultiplicity p (v ^ 2 * P) :=
    FiniteMultiplicity.of_prime_left hp (mul_ne_zero (pow_ne_zero 2 hv0) hP0)
  obtain ⟨v', hv_eq, hv'_ndvd⟩ := hfm_v.exists_eq_pow_mul_and_not_dvd
  obtain ⟨P', hP_eq⟩ := hdvd
  have hP'_ndvd : ¬ p ∣ P' := fun ⟨k, hk⟩ => hndvd2 ⟨k, by rw [hP_eq, hk, sq]; ring⟩
  let n : ℕ := multiplicity p v
  have hrhs_eq : v ^ 2 * P = p ^ (2 * n + 1) * (v' ^ 2 * P') := by
    have hv_eq' : v = p ^ n * v' := hv_eq
    rw [hv_eq', hP_eq, mul_pow, ← pow_mul, pow_succ, mul_comm n 2]; ring
  have hndvd_tail : ¬ p ∣ v' ^ 2 * P' := fun hd =>
    (hp.dvd_mul.mp hd).elim
      (fun hv2 => (hp.dvd_mul.mp (by simpa [sq] using hv2)).elim hv'_ndvd hv'_ndvd)
      hP'_ndvd
  have hge : 2 * n + 1 ≤ multiplicity p (v ^ 2 * P) :=
    hfm_rhs.pow_dvd_iff_le_multiplicity.mp ⟨v' ^ 2 * P', hrhs_eq⟩
  have hlt : ¬ (2 * n + 2 ≤ multiplicity p (v ^ 2 * P)) := fun h2 => by
    rcases hfm_rhs.pow_dvd_iff_le_multiplicity.mpr h2 with ⟨k, hk⟩
    have hpow : p ^ (2 * n + 2) = p ^ (2 * n + 1) * p := pow_succ p (2 * n + 1)
    rw [hrhs_eq, hpow, mul_assoc] at hk
    exact hndvd_tail ⟨k, mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) hk⟩
  have hm_rel := congrArg (multiplicity p) hrel
  rw [hfm_u.multiplicity_pow hp] at hm_rel
  omega

private lemma not_sq_prod_F0 (a b c : Bool) (h : (a, b, c) ≠ (false, false, false)) :
    ∀ t : FractionRing R0,
      t ^ 2 ≠ algebraMap R0 (FractionRing R0)
        ((if a then xR else 1) * (if b then yR else 1) * (if c then zR else 1)) := by
  let P : R0 := (if a then xR else 1) * (if b then yR else 1) * (if c then zR else 1)
  intro t ht
  obtain ⟨⟨u, v, hv⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R0) t
  have hv0 : v ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hv
  have hrel : u ^ 2 = v ^ 2 * P := by
    apply IsFractionRing.injective R0 (FractionRing R0)
    rw [map_pow, map_mul, map_pow]
    have hvF : algebraMap R0 (FractionRing R0) v ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R0 (FractionRing R0))).mpr hv0
    dsimp only at ht
    rw [IsFractionRing.mk'_eq_div, div_pow, div_eq_iff (pow_ne_zero 2 hvF)] at ht
    exact ht.trans (mul_comm _ _)
  have hodd : ∀ (p : R0), Prime p → p ∣ P → ¬ (p ^ 2 ∣ P) → False :=
    fun _ hp hdvd hndvd2 => not_sq_mul_of_prime_dvd hp hv0 hdvd hndvd2 hrel
  cases a
  · cases b
    · cases c
      · exact h rfl
      · refine hodd zR prime_zR (by simp [P]) ?_
        simp only [P, Bool.false_eq_true, ↓reduceIte, one_mul, sq]
        rintro ⟨k, hk⟩
        exact prime_zR.not_isUnit (isUnit_of_dvd_one ⟨k,
          mul_left_cancel₀ prime_zR.ne_zero (by calc zR * 1 = zR := mul_one _
            _ = zR * zR * k := hk
            _ = zR * (zR * k) := mul_assoc _ _ _)⟩)
    · refine hodd yR prime_yR (by dsimp only [P]; cases c <;> simp) ?_
      dsimp only [P]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, sq]
      intro h2
      have h2' : yR ∣ (if c then zR else 1) := by
        rcases h2 with ⟨k, hk⟩
        exact ⟨k, mul_left_cancel₀ prime_yR.ne_zero (by rw [← mul_assoc]; exact hk)⟩
      cases c
      · exact prime_yR.not_isUnit (isUnit_of_dvd_one h2')
      · exact not_dvd_yR_zR h2'
  · refine hodd xR prime_xR (by dsimp only [P]; rw [mul_assoc]; exact dvd_mul_right _ _) ?_
    dsimp only [P]
    simp only [↓reduceIte, sq]
    intro h2
    have h2' : xR ∣ (if b then yR else 1) * (if c then zR else 1) := by
      rcases h2 with ⟨k, hk⟩
      exact ⟨k, mul_left_cancel₀ prime_xR.ne_zero (by
        calc xR * ((if b then yR else 1) * (if c then zR else 1))
            = xR * (if b then yR else 1) * (if c then zR else 1) := by ring
          _ = xR * xR * k := hk
          _ = xR * (xR * k) := by ring)⟩
    rcases prime_xR.dvd_or_dvd h2' with hb | hc
    · cases b
      · exact prime_xR.not_isUnit (isUnit_of_dvd_one hb)
      · exact not_dvd_xR_yR hb
    · cases c
      · exact prime_xR.not_isUnit (isUnit_of_dvd_one hc)
      · exact not_dvd_xR_zR hc

private lemma one_lt_height_maximalIdeal_R0 :
    1 < (IsLocalRing.maximalIdeal R0).height := by
  have hpy : (Ideal.span {yR} : Ideal R0).IsPrime :=
    (Ideal.span_singleton_prime prime_yR.ne_zero).mpr prime_yR
  have hlt1 : (⊥ : Ideal R0) < Ideal.span {yR} := by
    rw [lt_iff_le_and_ne]
    refine ⟨bot_le, fun h => prime_yR.ne_zero ?_⟩
    exact Ideal.mem_bot.mp (h ▸ Ideal.mem_span_singleton_self yR)
  have hlt2 : Ideal.span {yR} < IsLocalRing.maximalIdeal R0 := by
    rw [lt_iff_le_and_ne]
    refine ⟨IsLocalRing.le_maximalIdeal hpy.ne_top, fun h => not_dvd_yR_xR ?_⟩
    have hx : xR ∈ Ideal.span {yR} := by
      rw [h, maximalIdeal_R0_eq]
      exact Ideal.subset_span (Set.mem_insert_of_mem yR (Set.mem_singleton xR))
    exact Ideal.mem_span_singleton.mp hx
  have h1 : (⊥ : Ideal R0).height + 1 ≤ (Ideal.span {yR} : Ideal R0).height :=
    Ideal.height_add_one_le_of_lt_of_isPrime hlt1
  have h2 : (Ideal.span {yR} : Ideal R0).height + 1 ≤ (IsLocalRing.maximalIdeal R0).height :=
    Ideal.height_add_one_le_of_lt_of_isPrime hlt2
  rw [bot_height_eq_zero, zero_add] at h1
  calc (1 : ℕ∞) < 1 + 1 := by decide
    _ ≤ (Ideal.span {yR} : Ideal R0).height + 1 := by simpa [add_comm] using add_le_add_right h1 1
    _ ≤ (IsLocalRing.maximalIdeal R0).height := h2

/-! ### Section 4: The 8-Dimensional Galois Extension `L0 = F0(√x, √y, √(x+y))` -/

private abbrev F0 : Type := FractionRing R0
private noncomputable def xF : F0 := algebraMap R0 F0 xR
private noncomputable def yF : F0 := algebraMap R0 F0 yR
private noncomputable def zF : F0 := algebraMap R0 F0 zR

private instance instFactNotSqX : Fact (∀ t : F0, t ^ 2 ≠ xF) :=
  ⟨by simpa [xF] using not_sq_prod_F0 true false false (by decide)⟩

private abbrev L1 : Type := QuadExt F0 xF
private noncomputable def yL1 : L1 := algebraMap F0 L1 yF
private noncomputable def zL1 : L1 := algebraMap F0 L1 zF

private lemma two_ne_zero_F0 : (2 : F0) ≠ 0 := by
  have hR : (2 : R0) ≠ 0 := by
    intro h
    have := congrArg (fun f : R0 => PowerSeries.constantCoeff (PowerSeries.constantCoeff f)) h
    simp only [map_ofNat, map_zero] at this
    exact (by norm_num : (2 : ℂ) ≠ 0) this
  rw [← map_ofNat (algebraMap R0 F0) 2]
  exact (map_ne_zero_iff (algebraMap R0 F0) (IsFractionRing.injective R0 F0)).mpr hR

private instance instFactNotSqY : Fact (∀ t : L1, t ^ 2 ≠ yL1) :=
  ⟨QuadExt.not_sq_in_quadExt two_ne_zero_F0
    (by simpa [yF] using not_sq_prod_F0 false true false (by decide))
    (by
      intro t ht
      apply not_sq_prod_F0 true true false (by decide) t
      simpa [xF, yF, mul_comm] using ht)⟩

private abbrev L2 : Type := QuadExt L1 yL1
private noncomputable def zL2 : L2 := algebraMap L1 L2 zL1

private lemma two_ne_zero_L1 : (2 : L1) ≠ 0 := by
  rw [← map_ofNat (algebraMap F0 L1) 2]
  exact (map_ne_zero_iff (algebraMap F0 L1) (algebraMap F0 L1).injective).mpr two_ne_zero_F0

private instance instFactNotSqZ : Fact (∀ t : L2, t ^ 2 ≠ zL2) :=
  ⟨QuadExt.not_sq_in_quadExt two_ne_zero_L1
    (QuadExt.not_sq_in_quadExt two_ne_zero_F0
      (by simpa [zF] using not_sq_prod_F0 false false true (by decide))
      (by
        intro t ht
        apply not_sq_prod_F0 true false true (by decide) t
        simpa [xF, zF, mul_comm] using ht))
    (by
      have hzy : zL1 * yL1 = algebraMap F0 L1 (zF * yF) := (map_mul _ _ _).symm
      rw [hzy]
      exact QuadExt.not_sq_in_quadExt two_ne_zero_F0
        (by
          intro t ht
          apply not_sq_prod_F0 false true true (by decide) t
          simpa [yF, zF, mul_comm] using ht)
        (by
          intro t ht
          apply not_sq_prod_F0 true true true (by decide) t
          have : zF * yF * xF = algebraMap R0 F0 (xR * yR * zR) := by
            simp [xF, yF, zF]; ring
          simpa [this] using ht))⟩

private abbrev L0 : Type := QuadExt L2 zL2

private noncomputable instance instAlgebraF0L2 : Algebra F0 L2 :=
  ((algebraMap L1 L2).comp (algebraMap F0 L1)).toAlgebra
private noncomputable instance instTowerF0L1L2 : IsScalarTower F0 L1 L2 :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
private noncomputable instance instAlgebraF0L0 : Algebra F0 L0 :=
  ((algebraMap L2 L0).comp (algebraMap F0 L2)).toAlgebra
private noncomputable instance instTowerF0L2L0 : IsScalarTower F0 L2 L0 :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
private noncomputable instance instAlgebraR0L0 : Algebra R0 L0 :=
  ((algebraMap F0 L0).comp (algebraMap R0 F0)).toAlgebra
private noncomputable instance instTowerR0F0L0 : IsScalarTower R0 F0 L0 :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
private instance instFaithfulSMulR0L0 : FaithfulSMul R0 L0 :=
  (faithfulSMul_iff_algebraMap_injective R0 L0).mpr
    ((algebraMap F0 L0).injective.comp (IsFractionRing.injective R0 F0))

private lemma finiteDimensional_F0_L0 : FiniteDimensional F0 L0 := by
  have _ : FiniteDimensional F0 L1 := QuadExt.finiteDimensional
  have _ : FiniteDimensional L1 L2 := QuadExt.finiteDimensional
  have _ : FiniteDimensional L2 L0 := QuadExt.finiteDimensional
  have _ : FiniteDimensional F0 L2 := Module.Finite.trans L1 L2
  exact Module.Finite.trans L2 L0

private lemma finrank_F0_L0 : Module.finrank F0 L0 = 8 := by
  have _ : FiniteDimensional F0 L1 := QuadExt.finiteDimensional
  have _ : FiniteDimensional L1 L2 := QuadExt.finiteDimensional
  have _ : FiniteDimensional L2 L0 := QuadExt.finiteDimensional
  have _ : FiniteDimensional F0 L2 := Module.Finite.trans L1 L2
  rw [← Module.finrank_mul_finrank F0 L2 L0, ← Module.finrank_mul_finrank F0 L1 L2,
    QuadExt.finrank_eq_two, QuadExt.finrank_eq_two, QuadExt.finrank_eq_two]

private noncomputable def sxL : L0 := algebraMap L2 L0 (algebraMap L1 L2 QuadExt.gen)
private noncomputable def syL : L0 := algebraMap L2 L0 QuadExt.gen
private noncomputable def szL : L0 := QuadExt.gen

private lemma sxL_sq : sxL ^ 2 = algebraMap R0 L0 xR := by
  rw [sxL, ← map_pow, ← map_pow, QuadExt.gen_sq]
  rfl

private lemma syL_sq : syL ^ 2 = algebraMap R0 L0 yR := by
  rw [syL, ← map_pow, QuadExt.gen_sq]
  rfl

private lemma szL_sq : szL ^ 2 = algebraMap R0 L0 zR := by
  rw [szL, QuadExt.gen_sq]
  rfl

private lemma refl_xF : (AlgEquiv.refl : F0 ≃ₐ[F0] F0) xF = xF := rfl

private noncomputable def autSign1 (e1 : Bool) : L1 ≃ₐ[F0] L1 :=
  QuadExt.liftAut (AlgEquiv.refl : F0 ≃ₐ[F0] F0) refl_xF e1

private lemma autSign1_yL1 (e1 : Bool) : autSign1 e1 yL1 = yL1 :=
  (autSign1 e1).commutes yF

private noncomputable def autSign2 (e1 e2 : Bool) : L2 ≃ₐ[F0] L2 :=
  QuadExt.liftAut (autSign1 e1) (autSign1_yL1 e1) e2

private lemma autSign2_zL2 (e1 e2 : Bool) : autSign2 e1 e2 zL2 = zL2 :=
  (autSign2 e1 e2).commutes zF

private noncomputable def autSign (e1 e2 e3 : Bool) : L0 ≃ₐ[F0] L0 :=
  QuadExt.liftAut (autSign2 e1 e2) (autSign2_zL2 e1 e2) e3

private lemma autSign_sxL (e1 e2 e3 : Bool) :
    autSign e1 e2 e3 sxL = if e1 then -sxL else sxL := by
  change QuadExt.liftAut (autSign2 e1 e2) (autSign2_zL2 e1 e2) e3
      (algebraMap L2 L0 (algebraMap L1 L2 QuadExt.gen)) = _
  rw [QuadExt.liftAut_algMap]
  change algebraMap L2 L0 (QuadExt.liftAut (autSign1 e1) (autSign1_yL1 e1) e2
      (algebraMap L1 L2 QuadExt.gen)) = _
  rw [QuadExt.liftAut_algMap]
  change algebraMap L2 L0 (algebraMap L1 L2
      (QuadExt.liftAut (AlgEquiv.refl : F0 ≃ₐ[F0] F0) refl_xF e1 QuadExt.gen)) = _
  rw [QuadExt.liftAut_gen]
  cases e1 <;> simp [sxL]

private lemma autSign_syL (e1 e2 e3 : Bool) :
    autSign e1 e2 e3 syL = if e2 then -syL else syL := by
  change QuadExt.liftAut (autSign2 e1 e2) (autSign2_zL2 e1 e2) e3
      (algebraMap L2 L0 QuadExt.gen) = _
  rw [QuadExt.liftAut_algMap]
  change algebraMap L2 L0
      (QuadExt.liftAut (autSign1 e1) (autSign1_yL1 e1) e2 QuadExt.gen) = _
  rw [QuadExt.liftAut_gen]
  cases e2 <;> simp [syL]

private lemma autSign_szL (e1 e2 e3 : Bool) :
    autSign e1 e2 e3 szL = if e3 then -szL else szL :=
  QuadExt.liftAut_gen (autSign2 e1 e2) (autSign2_zL2 e1 e2) e3

private lemma card_aut_le_finrank_B (K E : Type*) [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] :
    Nat.card (E ≃ₐ[K] E) ≤ Module.finrank K E := by
  have hfix : Module.finrank (IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E))) E =
      Nat.card (E ≃ₐ[K] E) := by
    rw [IntermediateField.finrank_fixedField_eq_card]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  rw [← hfix]
  have hmul := Module.finrank_mul_finrank K
    (IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E))) E
  have hpos : 0 < Module.finrank K (IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E))) :=
    Module.finrank_pos
  calc Module.finrank (IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E))) E
      = 1 * _ := (one_mul _).symm
    _ ≤ _ * _ := Nat.mul_le_mul_right _ hpos
    _ = Module.finrank K E := hmul

private lemma isGalois_F0_L0 : IsGalois F0 L0 := by
  have _ : FiniteDimensional F0 L0 := finiteDimensional_F0_L0
  have h2L : (2 : L0) ≠ 0 := by
    rw [← map_ofNat (algebraMap F0 L0) 2]
    exact (map_ne_zero_iff _ (algebraMap F0 L0).injective).mpr two_ne_zero_F0
  have hRL_inj : Function.Injective (algebraMap R0 L0) := by
    rw [IsScalarTower.algebraMap_eq R0 F0 L0]
    exact (algebraMap F0 L0).injective.comp (IsFractionRing.injective R0 F0)
  have hsx_ne : sxL ≠ 0 := fun h => by
    have hsq := sxL_sq
    rw [h, zero_pow (by norm_num)] at hsq
    exact prime_xR.ne_zero (hRL_inj (hsq.symm.trans (map_zero (algebraMap R0 L0)).symm))
  have hsy_ne : syL ≠ 0 := fun h => by
    have hsq := syL_sq
    rw [h, zero_pow (by norm_num)] at hsq
    exact prime_yR.ne_zero (hRL_inj (hsq.symm.trans (map_zero (algebraMap R0 L0)).symm))
  have hsz_ne : szL ≠ 0 := fun h => by
    have hsq := szL_sq
    rw [h, zero_pow (by norm_num)] at hsq
    exact prime_zR.ne_zero (hRL_inj (hsq.symm.trans (map_zero (algebraMap R0 L0)).symm))
  have hne_neg : ∀ u : L0, u ≠ 0 → u ≠ -u := fun u hu h =>
    h2L (mul_right_cancel₀ hu (by calc 2 * u = u + u := by ring
      _ = u + -u := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel u
      _ = 0 * u := (zero_mul u).symm))
  have hinj : Function.Injective (fun t : Bool × Bool × Bool => autSign t.1 t.2.1 t.2.2) := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ heq
    have h1 := congrArg (fun e : L0 ≃ₐ[F0] L0 => e sxL) heq
    have h2 := congrArg (fun e : L0 ≃ₐ[F0] L0 => e syL) heq
    have h3 := congrArg (fun e : L0 ≃ₐ[F0] L0 => e szL) heq
    rw [autSign_sxL, autSign_sxL] at h1
    rw [autSign_syL, autSign_syL] at h2
    rw [autSign_szL, autSign_szL] at h3
    have ha : a1 = a2 := by
      cases a1 <;> cases a2 <;> simp at h1 ⊢
      · exact (hne_neg sxL hsx_ne h1).elim
      · exact (hne_neg sxL hsx_ne h1.symm).elim
    have hb : b1 = b2 := by
      cases b1 <;> cases b2 <;> simp at h2 ⊢
      · exact (hne_neg syL hsy_ne h2).elim
      · exact (hne_neg syL hsy_ne h2.symm).elim
    have hc : c1 = c2 := by
      cases c1 <;> cases c2 <;> simp at h3 ⊢
      · exact (hne_neg szL hsz_ne h3).elim
      · exact (hne_neg szL hsz_ne h3.symm).elim
    rw [ha, hb, hc]
  have hge8 : 8 ≤ Nat.card (L0 ≃ₐ[F0] L0) := by
    have _ : Finite (L0 ≃ₐ[F0] L0) := inferInstance
    calc 8 = Nat.card (Bool × Bool × Bool) := by simp
      _ ≤ Nat.card (L0 ≃ₐ[F0] L0) := Nat.card_le_card_of_injective _ hinj
  have hle8 : Nat.card (L0 ≃ₐ[F0] L0) ≤ 8 := by
    rw [← finrank_F0_L0]
    exact card_aut_le_finrank_B F0 L0
  exact IsGalois.of_card_aut_eq_finrank F0 L0 (by rw [finrank_F0_L0]; exact le_antisymm hle8 hge8)

/-! ### Section 5: Hensel Square-Root Lemma for Complete DVRs over `ℂ⟦x⟧` -/

private lemma exists_sq_eq_unit_of_complete_dvr
    {B : Type} [CommRing B] [IsDomain B] [Algebra A0 B] [Module.Finite A0 B]
    [IsDiscreteValuationRing B]
    (hX_ne : algebraMap A0 B PowerSeries.X ≠ 0) :
    ∀ u : B, IsUnit u → ∃ w : B, w ^ 2 = u := by
  have _ : IsAdicComplete (Ideal.span {PowerSeries.X} : Ideal A0) B :=
    isAdicComplete_of_finite_of_isAdicComplete (Ideal.span {PowerSeries.X})
  let mB := IsLocalRing.maximalIdeal B
  let _ : Algebra ℂ B := ((algebraMap A0 B).comp (PowerSeries.C : ℂ →+* A0)).toAlgebra
  have hX_mem : algebraMap A0 B PowerSeries.X ∈ mB := by
    have hcomap : mB.comap (algebraMap A0 B) = IsLocalRing.maximalIdeal A0 :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A0) (S := B) mB)
    change PowerSeries.X ∈ mB.comap (algebraMap A0 B)
    rw [hcomap, PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _
  have hres_surj : Function.Surjective ((Ideal.Quotient.mk mB).comp (algebraMap ℂ B)) := by
    let kB := B ⧸ mB
    let _ : Field kB := Ideal.Quotient.field mB
    have _ : Module.Finite ℂ kB := by
      obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A0) (M := B)
      rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
      refine ⟨s.card, fun i => Ideal.Quotient.mk mB (s.equivFin.symm i).1, ?_⟩
      rw [eq_top_iff]
      intro z _
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hb : b ∈ Submodule.span A0 (s : Set B) := hs.symm ▸ Submodule.mem_top
      rw [Finsupp.mem_span_iff_linearCombination] at hb
      rcases hb with ⟨coeff, rfl⟩
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun w _ => ?_
      have hcoeff_mod : Ideal.Quotient.mk mB (algebraMap A0 B (coeff w)) =
          algebraMap ℂ kB (PowerSeries.constantCoeff (coeff w)) := by
        rw [← sub_eq_zero]
        change Ideal.Quotient.mk mB (algebraMap A0 B (coeff w)) -
          Ideal.Quotient.mk mB
            (algebraMap A0 B (PowerSeries.C (PowerSeries.constantCoeff (coeff w)))) = 0
        rw [← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        rcases PowerSeries.X_dvd_iff.mpr (by simp : PowerSeries.constantCoeff
          (coeff w - PowerSeries.C (PowerSeries.constantCoeff (coeff w))) = 0) with ⟨q, hq⟩
        rw [hq, map_mul]
        exact Ideal.mul_mem_right _ _ hX_mem
      have hsm : Ideal.Quotient.mk mB (coeff w • (w : B)) =
          (PowerSeries.constantCoeff (coeff w)) • Ideal.Quotient.mk mB (w : B) := by
        rw [Algebra.smul_def, map_mul, hcoeff_mod, Algebra.smul_def]
      rw [hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s.equivFin w, by simp⟩)
    intro (z : kB)
    have _ : Algebra.IsIntegral ℂ kB := Algebra.IsIntegral.of_finite ℂ kB
    have hint : IsIntegral ℂ z := Algebra.IsIntegral.isIntegral z
    have hirr : Irreducible (minpoly ℂ z) := minpoly.irreducible hint
    have hdeg_pos : 0 < (minpoly ℂ z).degree := minpoly.degree_pos hint
    obtain ⟨c, hc_root⟩ := IsAlgClosed.exists_root (minpoly ℂ z) (ne_of_gt hdeg_pos)
    have hdvd : Polynomial.X - Polynomial.C c ∣ minpoly ℂ z := Polynomial.dvd_iff_isRoot.mpr hc_root
    have hmon_lin : (Polynomial.X - Polynomial.C c).Monic := Polynomial.monic_X_sub_C c
    have hirr_lin : Irreducible (Polynomial.X - Polynomial.C c) := Polynomial.irreducible_X_sub_C c
    have hassoc : Associated (Polynomial.X - Polynomial.C c) (minpoly ℂ z) :=
      hirr_lin.associated_of_dvd hirr hdvd
    have heq_mp : minpoly ℂ z = Polynomial.X - Polynomial.C c :=
      (Polynomial.eq_of_monic_of_associated hmon_lin (minpoly.monic hint) hassoc).symm
    have haev : Polynomial.aeval z (Polynomial.X - Polynomial.C c) = 0 := by
      rw [← heq_mp]; exact minpoly.aeval ℂ z
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at haev
    exact ⟨c, haev.symm⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨e, uX, hX_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hX_ne hϖ
  have hmB_pow_e : mB ^ e = (Ideal.span {PowerSeries.X} : Ideal A0).map (algebraMap A0 B) := by
    dsimp only [mB]
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, hX_eq]
    ext b
    rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    exact ⟨fun ⟨r, hr⟩ => ⟨(uX⁻¹ : Bˣ) * r, by
        rw [hr]
        calc ϖ ^ e * r = (uX * (uX⁻¹ : Bˣ)) * (ϖ ^ e * r) := by simp
          _ = uX * ϖ ^ e * ((uX⁻¹ : Bˣ) * r) := by ring⟩,
      fun ⟨r, hr⟩ => ⟨uX * r, by rw [hr]; ring⟩⟩
  have hsmul_ek : ∀ k : ℕ,
      ((Ideal.span {PowerSeries.X} : Ideal A0) ^ k • (⊤ : Submodule A0 B)) =
        (mB ^ (e * k)).restrictScalars A0 := fun k => by
    rw [smul_top_eq_ideal_map_B, Ideal.map_pow, ← hmB_pow_e, pow_mul]
  intro u hu
  obtain ⟨c, hc⟩ := hres_surj (Ideal.Quotient.mk mB u)
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, map_zero] at hc
    exact (IsLocalRing.mem_maximalIdeal _).mp (Ideal.Quotient.eq_zero_iff_mem.mp hc.symm) hu
  obtain ⟨w0, hw0_sq⟩ : ∃ z : ℂ, z ^ 2 = c := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self c
    exact ⟨z, by rw [sq, ← hz]⟩
  have hw0_ne : w0 ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by norm_num)] at hw0_sq; exact hc_ne hw0_sq.symm
  let w0B : B := algebraMap ℂ B w0
  have hw0B_unit : IsUnit w0B := (Ne.isUnit hw0_ne).map (algebraMap ℂ B)
  have h2_unit : IsUnit (2 : B) := by
    rw [← map_ofNat (algebraMap ℂ B) 2]
    exact (Ne.isUnit (by norm_num : (2 : ℂ) ≠ 0)).map (algebraMap ℂ B)
  have hunit_of_mod : ∀ w : B, w - w0B ∈ mB → IsUnit (2 * w) := by
    intro w hw
    apply h2_unit.mul
    by_contra hnu
    have hw0_mem : w0B ∈ mB := by
      have : w0B = w - (w - w0B) := by ring
      rw [this]
      exact sub_mem ((IsLocalRing.mem_maximalIdeal _).mpr hnu) hw
    exact (IsLocalRing.mem_maximalIdeal _).mp hw0_mem hw0B_unit
  let step : { w : B // w - w0B ∈ mB } → { w : B // w - w0B ∈ mB } := fun ⟨w, hw⟩ =>
    let inv2w : B := ↑((hunit_of_mod w hw).unit⁻¹)
    ⟨w + inv2w * (u - w ^ 2), by
      have hdiff : w + inv2w * (u - w ^ 2) - w0B = (w - w0B) + inv2w * (u - w ^ 2) := by ring
      rw [hdiff]
      refine add_mem hw (Ideal.mul_mem_left _ _ ?_)
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow]
      have hw_mk : Ideal.Quotient.mk mB w = Ideal.Quotient.mk mB w0B :=
        Ideal.Quotient.eq.mpr hw
      rw [hw_mk, ← map_pow]
      have hw0_mk : Ideal.Quotient.mk mB (w0B ^ 2) = Ideal.Quotient.mk mB u := by
        rw [← map_pow, hw0_sq]; exact hc
      rw [hw0_mk, sub_self]⟩
  let seq : ℕ → { w : B // w - w0B ∈ mB } := fun t => Nat.rec ⟨w0B, by simp⟩ (fun _ s => step s) t
  have hseq_err : ∀ t : ℕ, u - (seq t).1 ^ 2 ∈ mB ^ (2 ^ t) := by
    intro t
    induction t with
    | zero =>
      simp only [pow_zero, pow_one]
      change u - w0B ^ 2 ∈ mB
      dsimp only [RingHom.comp_apply] at hc
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, show w0B ^ 2 = algebraMap ℂ B (w0 ^ 2) from
        (map_pow (algebraMap ℂ B) w0 2).symm, hw0_sq, hc, sub_self]
    | succ t ih =>
      dsimp only [seq, step]
      let inv2w : B := ↑((hunit_of_mod (seq t).1 (seq t).2).unit⁻¹)
      have hmul1 : 2 * (seq t).1 * inv2w = 1 :=
        (hunit_of_mod (seq t).1 (seq t).2).mul_val_inv
      have hid : u - ((seq t).1 + inv2w * (u - (seq t).1 ^ 2)) ^ 2 =
          -(inv2w ^ 2) * ((u - (seq t).1 ^ 2) * (u - (seq t).1 ^ 2)) := by
        have h1 : ((seq t).1 + inv2w * (u - (seq t).1 ^ 2)) ^ 2 =
            (seq t).1 ^ 2 + (2 * (seq t).1 * inv2w) * (u - (seq t).1 ^ 2) +
              inv2w ^ 2 * ((u - (seq t).1 ^ 2) * (u - (seq t).1 ^ 2)) := by ring
        rw [h1, hmul1, one_mul]; ring
      rw [hid, pow_succ, pow_mul, sq]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ih ih)
  have hseq_diff : ∀ t : ℕ, (seq (t + 1)).1 - (seq t).1 ∈ mB ^ (2 ^ t) := by
    intro t
    dsimp only [seq, step]
    have : (seq t).1 + ↑((hunit_of_mod (seq t).1 (seq t).2).unit⁻¹) * (u - (seq t).1 ^ 2) -
        (seq t).1 = ↑((hunit_of_mod (seq t).1 (seq t).2).unit⁻¹) * (u - (seq t).1 ^ 2) := by ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (hseq_err t)
  let g : ℕ → B := fun k => (seq (e * k)).1
  have hg_cauchy : ∀ {k1 k2 : ℕ}, k1 ≤ k2 →
      g k1 ≡ g k2 [SMOD ((Ideal.span {PowerSeries.X} : Ideal A0) ^ k1 • (⊤ : Submodule A0 B))] := by
    intro k1 k2 hle
    rw [SModEq.sub_mem, hsmul_ek k1]
    have hmem : ∀ d : ℕ, (seq (e * k1 + d)).1 - (seq (e * k1)).1 ∈ mB ^ (e * k1) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep : (seq (e * k1 + d + 1)).1 - (seq (e * k1 + d)).1 ∈ mB ^ (e * k1) :=
          Ideal.pow_le_pow_right (le_trans (Nat.le_add_right (e * k1) d)
            (Nat.le_of_lt Nat.lt_two_pow_self)) (hseq_diff (e * k1 + d))
        have hsum : (seq (e * k1 + (d + 1))).1 - (seq (e * k1)).1 =
            ((seq (e * k1 + d + 1)).1 - (seq (e * k1 + d)).1) +
              ((seq (e * k1 + d)).1 - (seq (e * k1)).1) := by ring
        rw [hsum]
        exact add_mem hstep ih
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_left e hle)
    change g k1 - g k2 ∈ mB ^ (e * k1)
    have h1 : g k2 - g k1 ∈ mB ^ (e * k1) := by dsimp only [g]; rw [hd]; exact hmem d
    have := neg_mem h1
    simpa only [neg_sub] using this
  obtain ⟨w, hw⟩ := IsPrecomplete.prec
    (inferInstance : IsPrecomplete (Ideal.span {PowerSeries.X} : Ideal A0) B) hg_cauchy
  refine ⟨w, ?_⟩
  rw [← sub_eq_zero, IsHausdorff.eq_iff_smodEq (I := (Ideal.span {PowerSeries.X} : Ideal A0))]
  intro k
  rw [SModEq.zero, hsmul_ek k]
  change w ^ 2 - u ∈ mB ^ (e * k)
  have hwk : g k - w ∈ mB ^ (e * k) := by
    have := SModEq.sub_mem.mp (hw k)
    rwa [hsmul_ek k] at this
  have herr : u - (g k) ^ 2 ∈ mB ^ (e * k) :=
    Ideal.pow_le_pow_right (Nat.le_of_lt Nat.lt_two_pow_self) (hseq_err (e * k))
  have hid : w ^ 2 - u = -(u - (g k) ^ 2) - (g k - w) * (g k + w) := by ring
  rw [hid]
  exact sub_mem (neg_mem herr) (Ideal.mul_mem_right _ _ hwk)

/-! ### Section 6: Case 4 Helper and Main Proof of `¬ Question2` -/

private def DWrap (v : Ideal R0) : Type := R0 ⧸ v

private noncomputable instance instCommRingDWrap (v : Ideal R0) : CommRing (DWrap v) :=
  inferInstanceAs (CommRing (R0 ⧸ v))

private instance instIsDomainDWrap (v : Ideal R0) [hv : v.IsPrime] : IsDomain (DWrap v) :=
  (Ideal.Quotient.isDomain_iff_prime v).mpr hv

private noncomputable def mkDWrap (v : Ideal R0) : R0 →+* DWrap v :=
  Ideal.Quotient.mk v

private noncomputable instance instAlgebraA0DWrap (v : Ideal R0) : Algebra A0 (DWrap v) :=
  ((mkDWrap v).comp (PowerSeries.C : A0 →+* R0)).toAlgebra

private lemma finite_and_inj_quot_of_height_one
    (v : Ideal R0) [hv_prime : v.IsPrime] (hv_ht : v.height = 1) (hxv : xR ∉ v) :
    Module.Finite A0 (DWrap v) ∧ Function.Injective (algebraMap A0 (DWrap v)) := by
  let D := DWrap v
  have hv_ne_bot : v ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hv_ht
  obtain ⟨f0, hf0_mem, hf0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv_ne_bot
  have hfin_mult : FiniteMultiplicity xR f0 := FiniteMultiplicity.of_prime_left prime_xR hf0_ne
  obtain ⟨g, hfg, hg_ndvd⟩ := hfin_mult.exists_eq_pow_mul_and_not_dvd
  have hg_mem : g ∈ v := by
    have hpow_not : xR ^ multiplicity xR f0 ∉ v := fun h => hxv (hv_prime.mem_of_pow_mem _ h)
    rw [hfg] at hf0_mem
    exact (hv_prime.mem_or_mem hf0_mem).resolve_left hpow_not
  have hg_map_ne : g.map (IsLocalRing.residue A0) ≠ 0 := by
    intro h0
    apply hg_ndvd
    have hcoeff : ∀ n : ℕ, PowerSeries.X ∣ PowerSeries.coeff n g := fun n => by
      have h1 := congrArg (PowerSeries.coeff n) h0
      rw [PowerSeries.coeff_map, map_zero] at h1
      have h2 : PowerSeries.coeff n g ∈ IsLocalRing.maximalIdeal A0 :=
        (IsLocalRing.residue_eq_zero_iff _).mp h1
      rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton] at h2
      exact h2
    choose q hq using hcoeff
    refine ⟨PowerSeries.mk q, ?_⟩
    ext n
    rw [xR, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hq n]
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal A0) A0 := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  let Pdist : Polynomial A0 := PowerSeries.weierstrassDistinguished g hg_map_ne
  have hPdist : Pdist.IsDistinguishedAt (IsLocalRing.maximalIdeal A0) :=
    PowerSeries.isDistinguishedAt_weierstrassDistinguished hg_map_ne
  have hPdist_mem : (Pdist : R0) ∈ v := by
    have hfac := PowerSeries.eq_weierstrassDistinguished_mul_weierstrassUnit hg_map_ne
    rcases PowerSeries.isUnit_weierstrassUnit hg_map_ne with ⟨uW, huW⟩
    have : (Pdist : R0) = g * (uW⁻¹ : R0ˣ) := by
      calc (Pdist : R0) = (Pdist : R0) * (uW * (uW⁻¹ : R0ˣ)) := by simp
        _ = ((Pdist : R0) * uW) * (uW⁻¹ : R0ˣ) := by ring
        _ = g * (uW⁻¹ : R0ˣ) := by rw [huW, ← hfac]
    rw [this]
    exact Ideal.mul_mem_right _ _ hg_mem
  refine ⟨?_, ?_⟩
  · have hdiv : PowerSeries.IsWeierstrassDivisorAt (Pdist : R0) (IsLocalRing.maximalIdeal A0) :=
      hPdist.isWeierstrassDivisorAt'
    have hord : ((Pdist : R0).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A0))).order.toNat =
        Pdist.natDegree :=
      order_map_distinguished hPdist
    rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
    refine ⟨Pdist.natDegree, fun i => mkDWrap v (yR ^ (i : ℕ)), ?_⟩
    rw [eq_top_iff]
    intro z _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := v) z
    change mkDWrap v f ∈ _
    have hd := hdiv.isWeierstrassDivisionAt_div_mod f
    have hmk_eq : mkDWrap v f = mkDWrap v (hdiv.mod f : R0) := by
      calc mkDWrap v f
          = mkDWrap v ((Pdist : R0) * hdiv.div f + (hdiv.mod f : R0)) := by rw [← hd.2]
        _ = mkDWrap v (hdiv.mod f : R0) := by
          rw [map_add, map_mul, show mkDWrap v (Pdist : R0) = 0 from
            Ideal.Quotient.eq_zero_iff_mem.mpr hPdist_mem, zero_mul, zero_add]
    rw [hmk_eq]
    have hdeg_lt : (hdiv.mod f).degree < (Pdist.natDegree : WithBot ℕ) := by
      have h1 := hd.1; rw [hord] at h1; exact h1
    have hsum_poly : hdiv.mod f =
        ∑ i : Fin Pdist.natDegree, Polynomial.C ((hdiv.mod f).coeff (i : ℕ)) *
          Polynomial.X ^ (i : ℕ) := by
      apply Polynomial.ext
      intro k
      rw [Polynomial.finsetSum_coeff]
      by_cases hk : k < Pdist.natDegree
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp [Polynomial.coeff_C_mul]
        · intro j _ hjk
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            show k ≠ (j : ℕ) from fun h => hjk (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · exact Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le hdeg_lt (Nat.cast_le.mpr (le_of_not_gt hk)))
        · intro j _
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            show k ≠ (j : ℕ) from fun h => hk (h ▸ j.2)]
    have hcoe : ((hdiv.mod f : Polynomial A0) : R0) =
        ∑ i : Fin Pdist.natDegree, PowerSeries.C ((hdiv.mod f).coeff (i : ℕ)) * (yR ^ (i : ℕ)) := by
      have h1 : ((hdiv.mod f : Polynomial A0) : R0) =
          Polynomial.coeToPowerSeries.ringHom
            (∑ i : Fin Pdist.natDegree, Polynomial.C ((hdiv.mod f).coeff (i : ℕ)) *
              Polynomial.X ^ (i : ℕ)) := by
        rw [← hsum_poly]; rfl
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow]
      change ((Polynomial.C ((hdiv.mod f).coeff (i : ℕ)) : Polynomial A0) : R0) *
          ((Polynomial.X : Polynomial A0) : R0) ^ (i : ℕ) = _
      rw [Polynomial.coe_C, Polynomial.coe_X]; rfl
    rw [hcoe, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hsm : mkDWrap v (PowerSeries.C ((hdiv.mod f).coeff (i : ℕ)) * (yR ^ (i : ℕ))) =
        ((hdiv.mod f).coeff (i : ℕ)) • mkDWrap v (yR ^ (i : ℕ)) := by
      rw [map_mul, Algebra.smul_def]; rfl
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    have ha_mem : PowerSeries.C a ∈ v := Ideal.Quotient.eq_zero_iff_mem.mp ha
    have hirrX : Irreducible (PowerSeries.X : A0) :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr PowerSeries.maximalIdeal_eq_span_X
    obtain ⟨n, uA, ha_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hirrX
    have hXpow : xR ^ n ∈ v := by
      have h1 : PowerSeries.C (uA : A0) * xR ^ n ∈ v := by
        simpa [ha_eq, xR, map_mul, map_pow] using ha_mem
      rcases uA.isUnit.map (PowerSeries.C : A0 →+* R0) with ⟨uC, huC⟩
      have : xR ^ n = (uC⁻¹ : R0ˣ) * (PowerSeries.C (uA : A0) * xR ^ n) := by
        calc xR ^ n = ((uC⁻¹ : R0ˣ) * uC) * xR ^ n := by simp
          _ = (uC⁻¹ : R0ˣ) * (PowerSeries.C (uA : A0) * xR ^ n) := by rw [huC]; ring
      rw [this]
      exact Ideal.mul_mem_left _ _ h1
    cases n with
    | zero =>
      rw [pow_zero] at hXpow
      exact hv_prime.ne_top (Ideal.eq_top_of_isUnit_mem v hXpow isUnit_one)
    | succ m =>
      exact hxv (hv_prime.mem_of_pow_mem (m + 1) hXpow)

private lemma finiteDimensional_fractionRing_of_finite
    (A D K0 K : Type) [CommRing A] [IsDomain A] [CommRing D] [IsDomain D] [Algebra A D]
    [Module.Finite A D]
    [Field K0] [Algebra A K0] [IsFractionRing A K0]
    [Field K] [Algebra D K] [IsFractionRing D K]
    [Algebra K0 K] [Algebra A K] [IsScalarTower A K0 K] [IsScalarTower A D K] :
    FiniteDimensional K0 K := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := D)
  change Module.Finite K0 K
  rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
  refine ⟨s.card, fun i => algebraMap D K (s.equivFin.symm i).1, ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨⟨num, den, hden⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors D) x
  have hden0 : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden
  rcases (Algebra.IsIntegral.isIntegral (R := A) den) with ⟨P, hP_mon, hPden⟩
  obtain ⟨Q, hPQ, hQ0⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP_mon.ne_zero 0
  have hQden : Polynomial.aeval den Q = 0 := by
    have h0 : Polynomial.aeval den
        ((Polynomial.X - Polynomial.C 0) ^ P.rootMultiplicity 0 * Q) = 0 := by
      rw [← hPQ]; exact hPden
    rw [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_zero, sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hden0)
  have hQ_c0 : Q.coeff 0 ≠ 0 := fun hc0 =>
    hQ0 (by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def,
      ← Polynomial.coeff_zero_eq_eval_zero, hc0])
  let Rq : Polynomial A := Q.divX
  have hQR : Polynomial.C (Q.coeff 0) + Polynomial.X * Rq = Q := by
    rw [add_comm]; exact Polynomial.X_mul_divX_add Q
  have hrelD : algebraMap A D (Q.coeff 0) + den * Polynomial.aeval den Rq = 0 := by
    have := congrArg (Polynomial.aeval den) hQR
    rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hQden] at this
    exact this
  have hinv : (algebraMap D K den)⁻¹ =
      (algebraMap K0 K (algebraMap A K0 (-(Q.coeff 0))))⁻¹ *
        algebraMap D K (Polynomial.aeval den Rq) := by
    have hdenK : algebraMap D K den ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr hden0
    have haK : algebraMap K0 K (algebraMap A K0 (-(Q.coeff 0))) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K0 K).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective A K0)).mpr (neg_ne_zero.mpr hQ_c0))
    have hrelK : algebraMap D K den * algebraMap D K (Polynomial.aeval den Rq) =
        algebraMap K0 K (algebraMap A K0 (-(Q.coeff 0))) := by
      rw [map_neg, map_neg, ← map_mul, ← IsScalarTower.algebraMap_apply A K0 K,
        IsScalarTower.algebraMap_apply A D K]
      have h1 := congrArg (algebraMap D K) hrelD
      rw [map_add, map_zero] at h1
      exact eq_neg_of_add_eq_zero_right h1
    rw [eq_comm, inv_mul_eq_iff_eq_mul₀ haK]
    apply mul_left_cancel₀ hdenK
    rw [mul_left_comm, mul_inv_cancel₀ hdenK, mul_one, hrelK]
  let cD : D := num * Polynomial.aeval den Rq
  have hcD_mem : cD ∈ Submodule.span A (s : Set D) := hs.symm ▸ Submodule.mem_top
  rw [Finsupp.mem_span_iff_linearCombination] at hcD_mem
  rcases hcD_mem with ⟨coeff, hcoeff⟩
  dsimp only
  rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv, hinv, ← mul_assoc, mul_comm (algebraMap D K num),
    mul_assoc, ← map_mul, show num * Polynomial.aeval den Rq = cD from rfl, ← hcoeff,
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun w _ => ?_
  have hsm : (algebraMap K0 K (algebraMap A K0 (-(Q.coeff 0))))⁻¹ *
      algebraMap D K (coeff w • (w : D)) =
      ((algebraMap A K0 (-(Q.coeff 0)))⁻¹ * algebraMap A K0 (coeff w)) •
        algebraMap D K (w : D) := by
    rw [Algebra.smul_def (coeff w) (w : D), map_mul, Algebra.smul_def, map_mul, map_inv₀,
      ← IsScalarTower.algebraMap_apply A K0 K, ← IsScalarTower.algebraMap_apply A K0 K,
      IsScalarTower.algebraMap_apply A D K, IsScalarTower.algebraMap_apply A D K]
    ring
  rw [hsm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s.equivFin w, by simp⟩)

private lemma exists_sq_in_quot_frac_of_height_one_wrap
    (v : Ideal R0) [hv_prime : v.IsPrime] (hv_ht : v.height = 1)
    (hxv : xR ∉ v) (hyv : yR ∉ v) :
    let D := DWrap v
    let K := FractionRing D
    let tx : K := algebraMap D K (mkDWrap v xR)
    let ty : K := algebraMap D K (mkDWrap v yR)
    (∃ z : K, z ^ 2 = tx) ∨ (∃ z : K, z ^ 2 = ty) ∨ (∃ z : K, z ^ 2 = tx * ty) := by
  intro D K tx ty
  obtain ⟨hD_finite, hfAD_inj⟩ := finite_and_inj_quot_of_height_one v hv_ht hxv
  let K0 := FractionRing A0
  let fK0K : K0 →+* K :=
    IsFractionRing.lift (g := (algebraMap D K).comp (algebraMap A0 D))
      ((IsFractionRing.injective D K).comp hfAD_inj)
  let _ : Algebra K0 K := fK0K.toAlgebra
  have _ : IsScalarTower A0 K0 K := ⟨fun a k0 x => by
    rw [Algebra.smul_def (a • k0) x, Algebra.smul_def a k0, Algebra.smul_def a (k0 • x),
      Algebra.smul_def k0 x, map_mul, mul_assoc]
    congr 1
    change fK0K (algebraMap A0 K0 a) = algebraMap D K (algebraMap A0 D a)
    exact IsFractionRing.lift_algebraMap (g := (algebraMap D K).comp (algebraMap A0 D))
      ((IsFractionRing.injective D K).comp hfAD_inj) a⟩
  have _ : FiniteDimensional K0 K := finiteDimensional_fractionRing_of_finite A0 D K0 K
  let B0 : Type := integralClosure A0 K
  have _ : CharZero K0 := by
    refine charZero_of_inj_zero fun n hn => ?_
    have hA : (n : A0) = 0 := IsFractionRing.injective A0 K0 (by simpa using hn)
    have hC : (n : ℂ) = 0 := by simpa using congrArg PowerSeries.constantCoeff hA
    exact Nat.cast_eq_zero.mp hC
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal A0) A0 := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  have _ : Module.Finite A0 B0 := IsIntegralClosure.finite A0 K0 K B0
  have _ : IsFractionRing B0 K := IsIntegralClosure.isFractionRing_of_finite_extension A0 K0 K B0
  have _ : IsDedekindDomain B0 := IsIntegralClosure.isDedekindDomain A0 K0 K B0
  have _ : IsLocalRing B0 := isLocalRing_of_finite_of_isAdicComplete (A := A0) (B := B0)
  have hX_ne_B0 : algebraMap A0 B0 PowerSeries.X ≠ 0 := fun h0 => by
    have hK : algebraMap A0 K PowerSeries.X = 0 := by
      rw [IsScalarTower.algebraMap_apply A0 B0 K, h0, map_zero]
    have hD : algebraMap A0 D PowerSeries.X = 0 :=
      IsFractionRing.injective D K
        (by rw [map_zero, ← IsScalarTower.algebraMap_apply A0 D K]; exact hK)
    exact PowerSeries.X_ne_zero (hfAD_inj (hD.trans (map_zero _).symm))
  have hB0_not_field : ¬ IsField B0 := fun hF => by
    have hX_mem_mB0 : algebraMap A0 B0 PowerSeries.X ∈ IsLocalRing.maximalIdeal B0 := by
      have hcomap : (IsLocalRing.maximalIdeal B0).comap (algebraMap A0 B0) =
          IsLocalRing.maximalIdeal A0 :=
        IsLocalRing.eq_maximalIdeal
          (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A0) (S := B0) _)
      change PowerSeries.X ∈ (IsLocalRing.maximalIdeal B0).comap (algebraMap A0 B0)
      rw [hcomap, PowerSeries.maximalIdeal_eq_span_X]
      exact Ideal.mem_span_singleton_self _
    rcases hF.mul_inv_cancel hX_ne_B0 with ⟨invX, hinvX⟩
    exact (IsLocalRing.mem_maximalIdeal _).mp hX_mem_mB0 (isUnit_iff_exists_inv.mpr ⟨invX, hinvX⟩)
  have _ : IsDiscreteValuationRing B0 :=
    ((IsDiscreteValuationRing.TFAE B0 hB0_not_field).out 2 0).mp
      (inferInstance : IsDedekindDomain B0)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B0
  have hϖK : algebraMap B0 K ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B0 K)).mpr hϖ.ne_zero
  have hval_form : ∀ t : K, t ≠ 0 →
      ∃ (k : ℤ) (s : K), t = s ^ 2 * (algebraMap B0 K ϖ) ^ k := by
    intro t ht
    obtain ⟨⟨num, den, hden⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors B0) t
    have hden0 : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden
    have hnum0 : num ≠ 0 := fun h0 => ht (by
      dsimp only; rw [IsFractionRing.mk'_eq_div, h0, map_zero, zero_div])
    obtain ⟨n1, u1, h1⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hnum0 hϖ
    obtain ⟨n2, u2, h2⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hden0 hϖ
    obtain ⟨w1, hw1⟩ := exists_sq_eq_unit_of_complete_dvr hX_ne_B0 (u1 : B0) u1.isUnit
    obtain ⟨w2, hw2⟩ := exists_sq_eq_unit_of_complete_dvr hX_ne_B0 (u2 : B0) u2.isUnit
    have hw2K : algebraMap B0 K w2 ≠ 0 := fun h0 => by
      have : w2 = 0 := IsFractionRing.injective B0 K (by simpa using h0)
      rw [this, zero_pow (by norm_num)] at hw2; exact u2.ne_zero hw2.symm
    refine ⟨(n1 : ℤ) - (n2 : ℤ), algebraMap B0 K w1 / algebraMap B0 K w2, ?_⟩
    dsimp only
    rw [IsFractionRing.mk'_eq_div]
    change algebraMap B0 K num / algebraMap B0 K den = _
    rw [h1, h2, map_mul, map_mul, map_pow, map_pow,
      ← hw1, ← hw2, map_pow, map_pow, div_pow, zpow_sub₀ hϖK, zpow_natCast, zpow_natCast,
      div_mul_div_comm]
  have htx_ne : tx ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr
    (fun h => hxv (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have hty_ne : ty ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr
    (fun h => hyv (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨kx, sx, htx_eq⟩ := hval_form tx htx_ne
  obtain ⟨ky, sy, hty_eq⟩ := hval_form ty hty_ne
  have hsq_of_even : ∀ (t : K), (∃ (k : ℤ) (s : K), Even k ∧ t = s ^ 2 * (algebraMap B0 K ϖ) ^ k) →
      ∃ z : K, z ^ 2 = t := by
    rintro t ⟨k, s, ⟨m, rfl⟩, rfl⟩
    refine ⟨s * (algebraMap B0 K ϖ) ^ m, ?_⟩
    rw [mul_pow, sq ((algebraMap B0 K ϖ) ^ m), ← zpow_add₀ hϖK]
  by_cases hkx : Even kx
  · exact Or.inl (hsq_of_even tx ⟨kx, sx, hkx, htx_eq⟩)
  · by_cases hky : Even ky
    · exact Or.inr (Or.inl (hsq_of_even ty ⟨ky, sy, hky, hty_eq⟩))
    · refine Or.inr (Or.inr (hsq_of_even (tx * ty) ⟨kx + ky, sx * sy, ?_, ?_⟩))
      · exact (Int.not_even_iff_odd.mp hkx).add_odd (Int.not_even_iff_odd.mp hky)
      · rw [htx_eq, hty_eq, mul_pow, zpow_add₀ hϖK]; ring

private lemma exists_sq_in_quot_frac_of_height_one
    (v : Ideal R0) [hv_prime : v.IsPrime] (hv_ht : v.height = 1)
    (hxv : xR ∉ v) (hyv : yR ∉ v) :
    let D := R0 ⧸ v
    let K := FractionRing D
    let tx : K := algebraMap D K (Ideal.Quotient.mk v xR)
    let ty : K := algebraMap D K (Ideal.Quotient.mk v yR)
    (∃ z : K, z ^ 2 = tx) ∨ (∃ z : K, z ^ 2 = ty) ∨ (∃ z : K, z ^ 2 = tx * ty) :=
  exists_sq_in_quot_frac_of_height_one_wrap v hv_ht hxv hyv

private lemma decompGroup_maximalIdeal_eq_top
    (R S F L : Type) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] [IsLocalRing S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L]
    [IsIntegralClosure S R L] :
    decompGroup R S F L (IsLocalRing.maximalIdeal S) = ⊤ := by
  let P := IsLocalRing.maximalIdeal S
  rw [eq_top_iff]
  intro σ _
  have hP_map : P.map (galRestrict R F L S σ).toRingHom = P :=
    IsLocalRing.eq_maximalIdeal
      (Ideal.map_isMaximal_of_equiv (galRestrict R F L S σ).toRingEquiv)
  intro x
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [← algebraMap_galRestrict_apply R σ s]
    refine ⟨galRestrict R F L S σ s, ?_, rfl⟩
    change galRestrict R F L S σ s ∈ P
    rw [← hP_map]
    exact Ideal.mem_map_of_mem _ hs
  · rintro ⟨s, hs, hxs⟩
    change s ∈ P at hs
    rw [← hP_map, Ideal.mem_map_iff_of_surjective ((galRestrict R F L S σ).toRingHom)
      (galRestrict R F L S σ).surjective] at hs
    rcases hs with ⟨t, ht, rfl⟩
    change algebraMap S L (galRestrict R F L S σ t) = σ x at hxs
    rw [algebraMap_galRestrict_apply R σ t] at hxs
    exact ⟨t, ht, (σ.injective hxs.symm).symm⟩

private lemma one_lt_height_maximalIdeal_of_integral
    (R S F L : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [IsLocalRing S] [FaithfulSMul R S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L]
    {y x : R} (hy : Prime y) (hndvd : ¬ y ∣ x) (hx : x ∈ IsLocalRing.maximalIdeal R)
    (hP_over : (IsLocalRing.maximalIdeal S).LiesOver (IsLocalRing.maximalIdeal R)) :
    1 < (IsLocalRing.maximalIdeal S).height := by
  have hRL_inj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective R F)
  have hpy : (Ideal.span {y} : Ideal R).IsPrime :=
    (Ideal.span_singleton_prime hy.ne_zero).mpr hy
  obtain ⟨Q, _, hQ_prime, hQ_comap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := R) (S := S)
      (Ideal.span {y}) ⊥ (by simp)
  have hlt1 : (⊥ : Ideal S) < Q := by
    rw [lt_iff_le_and_ne]
    refine ⟨bot_le, fun h => ?_⟩
    have hyQ : algebraMap R S y ∈ Q := by
      change y ∈ Q.comap (algebraMap R S)
      rw [hQ_comap]; exact Ideal.mem_span_singleton_self y
    rw [← h, Ideal.mem_bot] at hyQ
    have hRL : algebraMap R L y = 0 := by
      rw [IsScalarTower.algebraMap_apply R S L, hyQ, map_zero]
    exact hy.ne_zero (hRL_inj (hRL.trans (map_zero (algebraMap R L)).symm))
  have hlt2 : Q < IsLocalRing.maximalIdeal S := by
    rw [lt_iff_le_and_ne]
    refine ⟨IsLocalRing.le_maximalIdeal hQ_prime.ne_top, fun h => hndvd ?_⟩
    have hxP0 : algebraMap R S x ∈ IsLocalRing.maximalIdeal S := by
      change x ∈ (IsLocalRing.maximalIdeal S).under R
      rw [← hP_over.over]
      exact hx
    rw [← h] at hxP0
    have hxQ : x ∈ Q.comap (algebraMap R S) := hxP0
    rw [hQ_comap] at hxQ
    exact Ideal.mem_span_singleton.mp hxQ
  have h1 : (⊥ : Ideal S).height + 1 ≤ Q.height :=
    Ideal.height_add_one_le_of_lt_of_isPrime hlt1
  have h2 : Q.height + 1 ≤ (IsLocalRing.maximalIdeal S).height :=
    Ideal.height_add_one_le_of_lt_of_isPrime hlt2
  rw [bot_height_eq_zero, zero_add] at h1
  calc (1 : ℕ∞) < 1 + 1 := by decide
    _ ≤ Q.height + 1 := by simpa [add_comm] using add_le_add_right h1 1
    _ ≤ (IsLocalRing.maximalIdeal S).height := h2

private lemma not_in_decompGroup_of_neg_rel
    {R S F L : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Field F] [Field L] [Algebra F L] [Algebra S L] [IsFractionRing S L]
    {V : Ideal S} (hV_prime : V.IsPrime) (hD_eq : decompGroup R S F L V = ⊤)
    (h2_unit : IsUnit (2 : S))
    (σ : L ≃ₐ[F] L) (w q r : S)
    (hσw : σ (algebraMap S L w) = -(algebraMap S L w))
    (hσq : σ (algebraMap S L q) = algebraMap S L q)
    (hσr : σ (algebraMap S L r) = algebraMap S L r)
    (hrel : q * w - r ∈ V ∨ q * w + r ∈ V) (hqV : q ∉ V) (hwV : w ∉ V) : False := by
  have hσ_mem : σ ∈ decompGroup R S F L V := hD_eq ▸ Subgroup.mem_top σ
  have hpres : ∀ s : S, s ∈ V → ∃ t ∈ V, algebraMap S L t = σ (algebraMap S L s) := by
    intro s hs
    exact (hσ_mem (algebraMap S L s)).mp ⟨s, hs, rfl⟩
  have h2qw : 2 * (q * w) ∈ V := by
    rcases hrel with hsub | hadd
    · obtain ⟨t, htV, hteq⟩ := hpres (q * w - r) hsub
      have ht_val : t = -(q * w) - r := IsFractionRing.injective S L (by
        rw [hteq, map_sub, map_mul, map_sub, map_mul, hσq, hσw, hσr, map_sub, map_neg, map_mul]
        ring)
      rw [ht_val] at htV
      have hcalc : 2 * (q * w) = (q * w - r) - (-(q * w) - r) := by ring
      rw [hcalc]; exact sub_mem hsub htV
    · obtain ⟨t, htV, hteq⟩ := hpres (q * w + r) hadd
      have ht_val : t = -(q * w) + r := IsFractionRing.injective S L (by
        rw [hteq, map_add, map_mul, map_add, map_mul, hσq, hσw, hσr, map_add, map_neg, map_mul]
        ring)
      rw [ht_val] at htV
      have hcalc : 2 * (q * w) = (q * w + r) - (-(q * w) + r) := by ring
      rw [hcalc]; exact sub_mem hadd htV
  have hqw : q * w ∈ V := by
    rcases h2_unit with ⟨u2, hu2⟩
    have : q * w = (u2⁻¹ : Sˣ) * (2 * (q * w)) := by rw [← hu2]; simp
    rw [this]; exact Ideal.mul_mem_left _ _ h2qw
  exact (hV_prime.mem_or_mem hqw).elim hqV hwV

private lemma not_exists_height_one_full_decomp
    (S : Type) [CommRing S] [IsDomain S] [Algebra R0 S] [Algebra S L0] [IsFractionRing S L0]
    [IsScalarTower R0 S L0]
    (v : Ideal R0) [hv_prime : v.IsPrime] (hv_ht : v.height = 1)
    (V : Ideal S) [hV_prime : V.IsPrime] [hV_over : V.LiesOver v]
    (hD_eq : decompGroup R0 S F0 L0 V = ⊤)
    (sxS syS szS : S)
    (hsxL : algebraMap S L0 sxS = sxL)
    (hsyL : algebraMap S L0 syS = syL)
    (hszL : algebraMap S L0 szS = szL)
    (hsxS_sq : sxS ^ 2 = algebraMap R0 S xR)
    (hsyS_sq : syS ^ 2 = algebraMap R0 S yR)
    (hszS_sq : szS ^ 2 = algebraMap R0 S zR) : False := by
  let iR : R0 := PowerSeries.C (PowerSeries.C Complex.I)
  let iS : S := algebraMap R0 S iR
  have hiS_sq : iS ^ 2 = -1 := by
    have hiR2 : iR ^ 2 = -1 := by simp only [iR, ← map_pow, Complex.I_sq, map_neg, map_one]
    dsimp only [iS]; rw [← map_pow, hiR2, map_neg, map_one]
  have h2_unit_S : IsUnit (2 : S) := by
    have h2R : IsUnit (2 : R0) := by
      have : (2 : R0) = PowerSeries.C (PowerSeries.C 2) := by rw [map_ofNat, map_ofNat]
      rw [this]
      exact ((Ne.isUnit (by norm_num : (2 : ℂ) ≠ 0)).map PowerSeries.C).map PowerSeries.C
    simpa only [map_ofNat] using h2R.map (algebraMap R0 S)
  have hnot_in_D := not_in_decompGroup_of_neg_rel (R := R0) (S := S) (F := F0) (L := L0)
    hV_prime hD_eq h2_unit_S
  have hmem_v_iff : ∀ r : R0, r ∈ v ↔ algebraMap R0 S r ∈ V := fun r => by
    have : r ∈ V.under R0 ↔ algebraMap R0 S r ∈ V := Iff.rfl
    rwa [← hV_over.over] at this
  have hfix_R : ∀ (σ : L0 ≃ₐ[F0] L0) (r : R0),
      σ (algebraMap S L0 (algebraMap R0 S r)) = algebraMap S L0 (algebraMap R0 S r) := by
    intro σ r
    rw [← IsScalarTower.algebraMap_apply R0 S L0, IsScalarTower.algebraMap_apply R0 F0 L0]
    exact σ.commutes _
  have heq_of_prime_mem : ∀ p : R0, Prime p → p ∈ v → v = Ideal.span {p} := by
    intro p hp hpv
    have _ : (Ideal.span {p} : Ideal R0).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
    have hle : Ideal.span {p} ≤ v := (Ideal.span_singleton_le_iff_mem v).mpr hpv
    have hlt0 : (⊥ : Ideal R0) < Ideal.span {p} := lt_iff_le_and_ne.mpr
      ⟨bot_le, fun h => hp.ne_zero (Ideal.mem_bot.mp (h ▸ Ideal.mem_span_singleton_self p))⟩
    have h1le : 1 ≤ (Ideal.span {p} : Ideal R0).height := by
      have := Ideal.height_add_one_le_of_lt_of_isPrime hlt0
      rwa [bot_height_eq_zero, zero_add] at this
    by_contra hne
    have h2le : (Ideal.span {p} : Ideal R0).height + 1 ≤ v.height :=
      Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle (Ne.symm hne))
    rw [hv_ht] at h2le
    have h2 : (1 : ℕ∞) + 1 ≤ 1 :=
      le_trans (by simpa [add_comm] using add_le_add_right h1le 1) h2le
    exact absurd h2 (by decide)
  by_cases hxv : xR ∈ v
  · have hv_eq : v = Ideal.span {xR} := heq_of_prime_mem xR prime_xR hxv
    have hzv : zR ∉ v := by rw [hv_eq, Ideal.mem_span_singleton]; exact not_dvd_xR_zR
    have hszV : szS ∉ V := fun h =>
      hzv ((hmem_v_iff zR).mpr (hszS_sq ▸ Ideal.pow_mem_of_mem V h 2 (by norm_num)))
    have hrel : (szS - syS) * (szS + syS) ∈ V := by
      have hid : (szS - syS) * (szS + syS) = algebraMap R0 S xR := by
        have h1 : (szS - syS) * (szS + syS) = szS ^ 2 - syS ^ 2 := by ring
        rw [h1, hszS_sq, hsyS_sq, ← map_sub, show zR - yR = xR by simp [zR]]
      rw [hid]; exact (hmem_v_iff xR).mp hxv
    exact hnot_in_D (autSign false false true) szS 1 syS
      (by rw [hszL]; exact autSign_szL false false true) (by simp)
      (by rw [hsyL]; exact autSign_syL false false true)
      (by simpa only [one_mul] using hV_prime.mem_or_mem hrel)
      (fun h1 => hV_prime.ne_top (Ideal.eq_top_of_isUnit_mem V h1 isUnit_one)) hszV
  by_cases hyv : yR ∈ v
  · have hv_eq : v = Ideal.span {yR} := heq_of_prime_mem yR prime_yR hyv
    have hzv : zR ∉ v := by rw [hv_eq, Ideal.mem_span_singleton]; exact not_dvd_yR_zR
    have hszV : szS ∉ V := fun h =>
      hzv ((hmem_v_iff zR).mpr (hszS_sq ▸ Ideal.pow_mem_of_mem V h 2 (by norm_num)))
    have hrel : (szS - sxS) * (szS + sxS) ∈ V := by
      have hid : (szS - sxS) * (szS + sxS) = algebraMap R0 S yR := by
        have h1 : (szS - sxS) * (szS + sxS) = szS ^ 2 - sxS ^ 2 := by ring
        rw [h1, hszS_sq, hsxS_sq, ← map_sub, show zR - xR = yR by simp [zR]]
      rw [hid]; exact (hmem_v_iff yR).mp hyv
    exact hnot_in_D (autSign false false true) szS 1 sxS
      (by rw [hszL]; exact autSign_szL false false true) (by simp)
      (by rw [hsxL]; exact autSign_sxL false false true)
      (by simpa only [one_mul] using hV_prime.mem_or_mem hrel)
      (fun h1 => hV_prime.ne_top (Ideal.eq_top_of_isUnit_mem V h1 isUnit_one)) hszV
  by_cases hzv : zR ∈ v
  · have hv_eq : v = Ideal.span {zR} := heq_of_prime_mem zR prime_zR hzv
    have hyv' : yR ∉ v := by rw [hv_eq, Ideal.mem_span_singleton]; exact not_dvd_zR_yR
    have hsyV : syS ∉ V := fun h =>
      hyv' ((hmem_v_iff yR).mpr (hsyS_sq ▸ Ideal.pow_mem_of_mem V h 2 (by norm_num)))
    have hiV : iS ∉ V := fun hi => by
      have hneg1 : (-1 : S) ∈ V := hiS_sq ▸ Ideal.pow_mem_of_mem V hi 2 (by norm_num)
      have h1V : (1 : S) ∈ V := by simpa using neg_mem hneg1
      exact hV_prime.ne_top (Ideal.eq_top_of_isUnit_mem V h1V isUnit_one)
    have hrel : (iS * syS - sxS) * (iS * syS + sxS) ∈ V := by
      have hid : (iS * syS - sxS) * (iS * syS + sxS) = -algebraMap R0 S zR := by
        have h1 : (iS * syS - sxS) * (iS * syS + sxS) = iS ^ 2 * syS ^ 2 - sxS ^ 2 := by ring
        rw [h1, hiS_sq, hsyS_sq, hsxS_sq, neg_one_mul, zR, map_add]; ring
      rw [hid]; exact neg_mem ((hmem_v_iff zR).mp hzv)
    exact hnot_in_D (autSign false true false) syS iS sxS
      (by rw [hsyL]; exact autSign_syL false true false) (hfix_R _ iR)
      (by rw [hsxL]; exact autSign_sxL false true false)
      (hV_prime.mem_or_mem hrel) hiV hsyV
  -- Case 4
  let D := R0 ⧸ v
  let K := FractionRing D
  have hsq_to_rel : ∀ (rR : R0) (wS : S) (σ : L0 ≃ₐ[F0] L0),
      wS ^ 2 = algebraMap R0 S rR → rR ∉ v →
      σ (algebraMap S L0 wS) = -(algebraMap S L0 wS) →
      (∃ z : K, z ^ 2 = algebraMap D K (Ideal.Quotient.mk v rR)) → False := by
    rintro rR wS σ hwS_sq hr_nv hσw ⟨z, hz⟩
    obtain ⟨⟨pD, qD, hqD⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors D) z
    have hqD0 : qD ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hqD
    obtain ⟨pR, rfl⟩ := Ideal.Quotient.mk_surjective pD
    obtain ⟨qR, rfl⟩ := Ideal.Quotient.mk_surjective qD
    have hq_nv : qR ∉ v := fun h => hqD0 (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    have hrel_D : Ideal.Quotient.mk v (qR ^ 2 * rR - pR ^ 2) = 0 := by
      apply IsFractionRing.injective D K
      rw [map_zero, map_sub, map_mul, map_pow, map_pow, map_sub, map_mul, map_pow, map_pow]
      dsimp only at hz
      have hqK : algebraMap D K (Ideal.Quotient.mk v qR) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr hqD0
      rw [IsFractionRing.mk'_eq_div, div_pow, div_eq_iff (pow_ne_zero 2 hqK)] at hz
      rw [hz]; ring
    have hrel_V : (algebraMap R0 S qR * wS - algebraMap R0 S pR) *
        (algebraMap R0 S qR * wS + algebraMap R0 S pR) ∈ V := by
      have hid : (algebraMap R0 S qR * wS - algebraMap R0 S pR) *
          (algebraMap R0 S qR * wS + algebraMap R0 S pR) =
          algebraMap R0 S (qR ^ 2 * rR - pR ^ 2) := by
        have h1 : (algebraMap R0 S qR * wS - algebraMap R0 S pR) *
            (algebraMap R0 S qR * wS + algebraMap R0 S pR) =
            (algebraMap R0 S qR) ^ 2 * wS ^ 2 - (algebraMap R0 S pR) ^ 2 := by ring
        rw [h1, hwS_sq, map_sub, map_mul, map_pow, map_pow]
      rw [hid]; exact (hmem_v_iff _).mp (Ideal.Quotient.eq_zero_iff_mem.mp hrel_D)
    have hqV : algebraMap R0 S qR ∉ V := fun h => hq_nv ((hmem_v_iff qR).mpr h)
    have hwV : wS ∉ V := fun h =>
      hr_nv ((hmem_v_iff rR).mpr (hwS_sq ▸ Ideal.pow_mem_of_mem V h 2 (by norm_num)))
    exact hnot_in_D σ wS (algebraMap R0 S qR) (algebraMap R0 S pR)
      hσw (hfix_R σ qR) (hfix_R σ pR) (hV_prime.mem_or_mem hrel_V) hqV hwV
  rcases exists_sq_in_quot_frac_of_height_one v hv_ht hxv hyv with hsq_x | hsq_y | hsq_xy
  · exact hsq_to_rel xR sxS (autSign true false false) hsxS_sq hxv
      (by rw [hsxL]; exact autSign_sxL true false false) hsq_x
  · exact hsq_to_rel yR syS (autSign false true false) hsyS_sq hyv
      (by rw [hsyL]; exact autSign_syL false true false) hsq_y
  · refine hsq_to_rel (xR * yR) (sxS * syS) (autSign true false false) ?_ ?_ ?_ ?_
    · rw [mul_pow, hsxS_sq, hsyS_sq, map_mul]
    · exact fun h => (hv_prime.mem_or_mem h).elim hxv hyv
    · rw [map_mul, map_mul, hsxL, hsyL, autSign_sxL, autSign_syL]; simp
    · rcases hsq_xy with ⟨z, hz⟩
      exact ⟨z, by rw [hz, map_mul, map_mul]⟩

private abbrev S0 : Type := integralClosure R0 L0

private instance instFiniteDimensionalF0L0 : FiniteDimensional F0 L0 := finiteDimensional_F0_L0
private instance instIsGaloisF0L0 : IsGalois F0 L0 := isGalois_F0_L0

private instance instModuleFiniteR0S0 : Module.Finite R0 S0 :=
  IsIntegralClosure.finite R0 F0 L0 S0

private instance instIsFractionRingS0L0 : IsFractionRing S0 L0 :=
  IsIntegralClosure.isFractionRing_of_finite_extension R0 F0 L0 S0

private instance instIsIntegrallyClosedS0 : IsIntegrallyClosed S0 := by
  rw [isIntegrallyClosed_iff L0]
  intro x hx
  have hxR : IsIntegral R0 x := isIntegral_trans (R := R0) (A := S0) (B := L0) x hx
  exact ⟨⟨x, hxR⟩, rfl⟩

private instance instFaithfulSMulR0S0 : FaithfulSMul R0 S0 := by
  refine (faithfulSMul_iff_algebraMap_injective R0 S0).mpr ?_
  have hRL_inj : Function.Injective (algebraMap R0 L0) := by
    rw [IsScalarTower.algebraMap_eq R0 F0 L0]
    exact (algebraMap F0 L0).injective.comp (IsFractionRing.injective R0 F0)
  exact Function.Injective.of_comp (f := algebraMap S0 L0) (by
    change Function.Injective ((algebraMap S0 L0).comp (algebraMap R0 S0))
    rw [← IsScalarTower.algebraMap_eq R0 S0 L0]
    exact hRL_inj)

private instance instIsLocalRingS0 : IsLocalRing S0 :=
  isLocalRing_of_finite_of_isAdicComplete (A := R0) (B := S0)

private instance instLiesOverP0 :
    (IsLocalRing.maximalIdeal S0).LiesOver (IsLocalRing.maximalIdeal R0) :=
  ⟨(IsLocalRing.eq_maximalIdeal
    (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R0) (S := S0)
      (IsLocalRing.maximalIdeal S0))).symm⟩

private lemma one_lt_height_P0 : 1 < (IsLocalRing.maximalIdeal S0).height := by
  have hxp0 : xR ∈ IsLocalRing.maximalIdeal R0 := by
    rw [maximalIdeal_R0_eq]
    exact Ideal.subset_span (Set.mem_insert_of_mem yR (Set.mem_singleton xR))
  exact one_lt_height_maximalIdeal_of_integral R0 S0 F0 L0 prime_yR not_dvd_yR_xR hxp0 inferInstance

private lemma decompGroup_P0_top :
    decompGroup R0 S0 F0 L0 (IsLocalRing.maximalIdeal S0) = ⊤ :=
  decompGroup_maximalIdeal_eq_top R0 S0 F0 L0

private noncomputable def sxS0 : S0 :=
  ⟨sxL, ⟨Polynomial.X ^ 2 - Polynomial.C xR,
    Polynomial.monic_X_pow_sub_C xR (by norm_num), by simp [sxL_sq]⟩⟩

private noncomputable def syS0 : S0 :=
  ⟨syL, ⟨Polynomial.X ^ 2 - Polynomial.C yR,
    Polynomial.monic_X_pow_sub_C yR (by norm_num), by simp [syL_sq]⟩⟩

private noncomputable def szS0 : S0 :=
  ⟨szL, ⟨Polynomial.X ^ 2 - Polynomial.C zR,
    Polynomial.monic_X_pow_sub_C zR (by norm_num), by simp [szL_sq]⟩⟩

theorem proof_not_Question2 : ¬ Question2 := by
  intro hQ2
  obtain ⟨v, hv_prime, V, hV_prime, hV_over, hv_ht, _, hD_eq⟩ :=
    hQ2 R0 S0 F0 L0 (IsLocalRing.maximalIdeal R0) (IsLocalRing.maximalIdeal S0)
      one_lt_height_maximalIdeal_R0 one_lt_height_P0
  rw [decompGroup_P0_top] at hD_eq
  exact not_exists_height_one_full_decomp S0 v hv_ht V hD_eq sxS0 syS0 szS0
    rfl rfl rfl (Subtype.ext sxL_sq) (Subtype.ext syL_sq) (Subtype.ext szL_sq)

end PartB47619

theorem OMA.solution : type_of% @OMA.S_mo_47619.main :=
  ⟨PartA47619.proof_Question1, PartB47619.proof_not_Question2⟩
