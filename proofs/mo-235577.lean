import OMAStatements.S_mo_235577
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Ring

open OMA.S_mo_235577

namespace OMA.S_mo_235577_Proof

abbrev R := PowerSeries ℚ
abbrev K := FractionRing R
noncomputable abbrev RsubK : Submodule R K := LinearMap.range (Algebra.linearMap R K)
abbrev Q := K ⧸ RsubK

/-! ### Basic DVR properties of `R = ℚ⟦X⟧` -/

private lemma X_mem_max : (PowerSeries.X : R) ∈ IsLocalRing.maximalIdeal R := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  exact Ideal.subset_span rfl

private lemma X_not_isUnit : ¬ IsUnit (PowerSeries.X : R) := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  exact not_not.mpr X_mem_max

private lemma prime_eq_bot_or_max {I : Ideal R} (hI : I.IsPrime) :
    I = ⊥ ∨ I = IsLocalRing.maximalIdeal R := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hle : I ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hI.ne_top
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hbot PowerSeries.X_irreducible
    cases n with
    | zero =>
      exfalso
      apply hI.ne_top
      simpa using hn
    | succ m =>
      have hXpow : (PowerSeries.X : R) ^ (m + 1) ∈ I := by
        rw [hn]
        exact Ideal.subset_span rfl
      have hXmem : (PowerSeries.X : R) ∈ I := hI.mem_of_pow_mem (m + 1) hXpow
      apply le_antisymm hle
      rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_le]
      simpa using hXmem

private lemma primeSpectrum_eq_bot_or_max (p : PrimeSpectrum R) :
    p = ⟨⊥, Ideal.bot_prime⟩ ∨
    p = ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩ := by
  rcases prime_eq_bot_or_max p.isPrime with h | h
  · left; exact PrimeSpectrum.ext h
  · right; exact PrimeSpectrum.ext h

/-! ### Evaluation map from `Hom_R(R/m, M)` -/

private noncomputable def evalOne {M : Type} [AddCommGroup M] [Module R M] :
    (IsLocalRing.ResidueField R →ₗ[R] M) →ₗ[R] M where
  toFun f := f 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma evalOne_injective {M : Type} [AddCommGroup M] [Module R M] :
    Function.Injective (evalOne (M := M)) := by
  intro f g hfg
  ext y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hy : (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r : IsLocalRing.ResidueField R) =
      r • (1 : IsLocalRing.ResidueField R) := by
    rw [Algebra.smul_def, mul_one]
    rfl
  rw [hy, map_smul, map_smul]
  exact congrArg (r • ·) hfg

/-! ### Structure of `Q = K / R` -/

private noncomputable def q0 : Q :=
  Submodule.Quotient.mk ((algebraMap R K PowerSeries.X)⁻¹)

private lemma algebraMap_X_ne_zero : algebraMap R K (PowerSeries.X : R) ≠ 0 := by
  intro h
  exact PowerSeries.X_ne_zero ((FaithfulSMul.algebraMap_injective R K) (by simpa using h))

private lemma q0_ne_zero : q0 ≠ 0 := by
  intro h
  rw [q0, Submodule.Quotient.mk_eq_zero] at h
  rcases h with ⟨a, ha⟩
  have hmul : algebraMap R K (PowerSeries.X * a) = 1 := by
    rw [map_mul]
    have ha' : algebraMap R K a = (algebraMap R K PowerSeries.X)⁻¹ := by
      simpa [Algebra.linearMap_apply] using ha
    rw [ha', mul_inv_cancel₀ algebraMap_X_ne_zero]
  have hXa : (PowerSeries.X : R) * a = 1 :=
    FaithfulSMul.algebraMap_injective R K (by simpa using hmul)
  exact X_not_isUnit (isUnit_iff_exists_inv.mpr ⟨a, hXa⟩)

private lemma X_smul_q0 : (PowerSeries.X : R) • q0 = 0 := by
  rw [q0, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine ⟨1, ?_⟩
  rw [Algebra.linearMap_apply, map_one, Algebra.smul_def, mul_inv_cancel₀ algebraMap_X_ne_zero]

private lemma X_torsion_Q_le_span :
    ∀ q : Q, (PowerSeries.X : R) • q = 0 → q ∈ Submodule.span R ({q0} : Set Q) := by
  intro q hq
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective RsubK q
  change (PowerSeries.X : R) • (Submodule.Quotient.mk y : Q) = 0 at hq
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
  rcases hq with ⟨a, ha⟩
  have hy : y = a • ((algebraMap R K PowerSeries.X)⁻¹) := by
    rw [Algebra.smul_def]
    have hX := algebraMap_X_ne_zero
    calc
      y = (algebraMap R K PowerSeries.X)⁻¹ * (algebraMap R K PowerSeries.X * y) := by
        rw [← mul_assoc, inv_mul_cancel₀ hX, one_mul]
      _ = (algebraMap R K PowerSeries.X)⁻¹ * algebraMap R K a := by
        have ha' : algebraMap R K a = (PowerSeries.X : R) • y := by
          simpa [Algebra.linearMap_apply] using ha
        rw [← Algebra.smul_def, ← ha']
      _ = algebraMap R K a * (algebraMap R K PowerSeries.X)⁻¹ := mul_comm _ _
  have hmk : (Submodule.mkQ RsubK y : Q) = a • q0 := by
    change (Submodule.Quotient.mk y : Q) = a • q0
    rw [hy, Submodule.Quotient.mk_smul]
    rfl
  rw [hmk]
  exact Submodule.smul_mem _ a (Submodule.subset_span rfl)

private lemma hom_Q_finite : Module.Finite R (IsLocalRing.ResidueField R →ₗ[R] Q) := by
  let N : Submodule R Q := Submodule.span R ({q0} : Set Q)
  have hN_fg : N.FG := Submodule.fg_span (Set.finite_singleton q0)
  haveI : Module.Finite R N := Module.Finite.iff_fg.mpr hN_fg
  haveI : IsNoetherian R N := isNoetherian_of_isNoetherianRing_of_finite R N
  let φ : (IsLocalRing.ResidueField R →ₗ[R] Q) →ₗ[R] N :=
    LinearMap.codRestrict N evalOne (fun f => by
      apply X_torsion_Q_le_span (f 1)
      rw [← map_smul]
      have hX1 : (PowerSeries.X : R) • (1 : IsLocalRing.ResidueField R) = 0 := by
        rw [Algebra.smul_def, mul_one]
        change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) PowerSeries.X = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact X_mem_max
      rw [hX1, map_zero])
  have hφ_inj : Function.Injective φ := fun f g hfg =>
    evalOne_injective (congrArg Subtype.val hfg)
  haveI : IsNoetherian R (IsLocalRing.ResidueField R →ₗ[R] Q) :=
    isNoetherian_of_injective φ hφ_inj
  exact ⟨IsNoetherian.noetherian ⊤⟩

private lemma no_regular_on_Q (r : R) (hr : r ∈ IsLocalRing.maximalIdeal R) :
    ¬ (∀ q : Q, r • q = 0 → q = 0) := by
  intro hreg
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton] at hr
  rcases hr with ⟨c, rfl⟩
  have h0 : (PowerSeries.X * c) • q0 = 0 := by
    rw [mul_comm, mul_smul, X_smul_q0, smul_zero]
  exact q0_ne_zero (hreg q0 h0)

private lemma mTorsion_Q_eq_top : mTorsion R Q = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective RsubK q
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hby⟩ := IsLocalization.surj (nonZeroDivisors R) y
  have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  obtain ⟨n, u, hu⟩ :=
    IsDiscreteValuationRing.associated_pow_irreducible hb_ne PowerSeries.X_irreducible
  refine ⟨n, fun c hc => ?_⟩
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hc
  rcases hc with ⟨d, rfl⟩
  change (PowerSeries.X ^ n * d) • (Submodule.Quotient.mk y : Q) = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine ⟨d * a * (u : R), ?_⟩
  have hbK : algebraMap R K b ≠ 0 := by
    intro h0
    exact hb_ne (FaithfulSMul.algebraMap_injective R K (by simpa using h0))
  apply mul_right_cancel₀ hbK
  calc
    (Algebra.linearMap R K) (d * a * (u : R)) * algebraMap R K b
        = algebraMap R K (d * a * (b * (u : R))) := by
            rw [Algebra.linearMap_apply, ← map_mul]; congr 1; ring
    _ = algebraMap R K (PowerSeries.X ^ n * d) * algebraMap R K a := by
            rw [hu, ← map_mul]; congr 1; ring
    _ = algebraMap R K (PowerSeries.X ^ n * d) * (y * algebraMap R K b) := by
            rw [hby]
    _ = ((PowerSeries.X ^ n * d) • y) * algebraMap R K b := by
            rw [Algebra.smul_def, mul_assoc]

/-! ### Krull dimension calculation for finitely generated `R`-modules -/

private lemma bot_mem_support_of_regular {M : Type} [AddCommGroup M] [Module R M]
    [Nontrivial M] [Module.Finite R M]
    {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R) (hreg : ∀ x : M, r • x = 0 → x = 0) :
    (⟨⊥, Ideal.bot_prime⟩ : PrimeSpectrum R) ∈ Module.support R M := by
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton] at hr
  rcases hr with ⟨c, rfl⟩
  have hXreg : ∀ x : M, (PowerSeries.X : R) • x = 0 → x = 0 := by
    intro x hx
    apply hreg x
    rw [mul_comm, mul_smul, hx, smul_zero]
  have hXpow_reg : ∀ k : ℕ, ∀ x : M, (PowerSeries.X : R) ^ k • x = 0 → x = 0 := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      rw [pow_succ', mul_smul] at hx
      exact ih x (hXreg _ hx)
  rw [Module.mem_support_iff_exists_annihilator]
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  refine ⟨x, fun a ha => ?_⟩
  rw [Submodule.mem_annihilator_span_singleton] at ha
  rw [Submodule.mem_bot]
  by_contra ha_ne
  obtain ⟨n, u, hu⟩ :=
    IsDiscreteValuationRing.associated_pow_irreducible ha_ne PowerSeries.X_irreducible
  have h1 : (PowerSeries.X : R) ^ n • x = 0 := by
    rw [← hu, mul_comm, mul_smul, ha, smul_zero]
  exact hx (hXpow_reg n x h1)

private lemma krullDim_eq_one_of_bot_mem {M : Type} [AddCommGroup M] [Module R M]
    (hbot : (⟨⊥, Ideal.bot_prime⟩ : PrimeSpectrum R) ∈ Module.support R M) :
    krullDimMod R M = 1 := by
  unfold krullDimMod
  let p0 : PrimeSpectrum R := ⟨⊥, Ideal.bot_prime⟩
  let p1 : PrimeSpectrum R := ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩
  have hp01 : p0 < p1 := by
    refine lt_of_le_of_ne bot_le ?_
    intro heq
    exact IsDiscreteValuationRing.not_a_field R (congrArg PrimeSpectrum.asIdeal heq).symm
  have hp1_mem : p1 ∈ Module.support R M := Module.mem_support_mono hp01.le hbot
  apply le_antisymm
  · rw [Order.krullDim_le_one_iff]
    intro ⟨p, _⟩
    rcases primeSpectrum_eq_bot_or_max p with rfl | rfl
    · left
      intro ⟨q, _⟩ _
      exact (bot_le : (⊥ : Ideal R) ≤ q.asIdeal)
    · right
      intro ⟨q, _⟩ _
      exact (IsLocalRing.le_maximalIdeal q.isPrime.ne_top : q.asIdeal ≤ IsLocalRing.maximalIdeal R)
  · rw [Order.one_le_krullDim_iff]
    exact ⟨⟨p0, hbot⟩, ⟨p1, hp1_mem⟩, hp01⟩

private lemma krullDim_quot_eq_zero {M : Type} [AddCommGroup M] [Module R M]
    {r : R} (hr_ne : r ≠ 0)
    (hnt : Nontrivial (M ⧸ LinearMap.range (LinearMap.lsmul R M r))) :
    krullDimMod R (M ⧸ LinearMap.range (LinearMap.lsmul R M r)) = 0 := by
  unfold krullDimMod
  let rM := LinearMap.range (LinearMap.lsmul R M r)
  let N := M ⧸ rM
  haveI : Nontrivial N := hnt
  have hne : Nonempty (Module.support R N) :=
    (Module.nonempty_support_of_nontrivial (R := R) (M := N)).to_subtype
  have hsub : Subsingleton (Module.support R N) := by
    refine ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ => ?_⟩
    have hnotbot : ∀ s ∈ Module.support R N, s ≠ (⟨⊥, Ideal.bot_prime⟩ : PrimeSpectrum R) := by
      intro s hs hbot
      have hann : Module.annihilator R N ≤ s.asIdeal := Module.annihilator_le_of_mem_support hs
      have hr_ann : r ∈ Module.annihilator R N := by
        rw [Module.mem_annihilator]
        intro y
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective rM y
        change r • (Submodule.Quotient.mk x : N) = 0
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact ⟨x, rfl⟩
      have hr_bot : r ∈ (⊥ : Ideal R) := by
        have := hann hr_ann
        rwa [hbot] at this
      exact hr_ne ((Submodule.mem_bot R).mp hr_bot)
    have hp1 : p = ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩ :=
      (primeSpectrum_eq_bot_or_max p).resolve_left (hnotbot p hp)
    have hq1 : q = ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩ :=
      (primeSpectrum_eq_bot_or_max q).resolve_left (hnotbot q hq)
    exact Subtype.ext (hp1.trans hq1.symm)
  exact Order.krullDim_eq_zero

/-! ### Witness class `T ⊆ WeaklyFinite R` containing `R` and `Q = K / R` -/

private def WitnessClass : Set (RMod R) :=
  {M | Module.Finite R M.carrier ∨ Nonempty (M.carrier ≃ₗ[R] Q)}

private lemma witnessClass_is_weaklyFiniteClass : WeaklyFiniteClass R WitnessClass := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Hom_R(R/m, M) is finitely generated
    rintro M (hfin | hne)
    · haveI : Module.Finite R M.carrier := hfin
      haveI : IsNoetherian R M.carrier := isNoetherian_of_isNoetherianRing_of_finite R M.carrier
      haveI : IsNoetherian R (IsLocalRing.ResidueField R →ₗ[R] M.carrier) :=
        isNoetherian_of_injective (evalOne (M := M.carrier)) evalOne_injective
      exact ⟨IsNoetherian.noetherian ⊤⟩
    · rcases hne with ⟨e⟩
      haveI : Module.Finite R (IsLocalRing.ResidueField R →ₗ[R] Q) := hom_Q_finite
      let eHom : (IsLocalRing.ResidueField R →ₗ[R] Q) ≃ₗ[R]
          (IsLocalRing.ResidueField R →ₗ[R] M.carrier) :=
        { toFun := fun f => e.symm.toLinearMap.comp f
          invFun := fun g => e.toLinearMap.comp g
          left_inv := fun f => by ext x; simp
          right_inv := fun g => by ext x; simp
          map_add' := fun _ _ => by ext x; simp
          map_smul' := fun _ _ => by ext x; simp }
      exact Module.Finite.equiv eHom
  · -- (2) Regular quotient M / rM stays in WitnessClass, is non-zero, and drops Krull dim by 1
    rintro M (hfin | hne) hnt r hr hreg
    · haveI : Module.Finite R M.carrier := hfin
      haveI : Nontrivial M.carrier := hnt
      have hr_ne : r ≠ 0 := by
        intro h0
        obtain ⟨x, hx⟩ := exists_ne (0 : M.carrier)
        exact hx (hreg x (by simp [h0]))
      have hrM_eq : LinearMap.range (LinearMap.lsmul R M.carrier r) =
          Ideal.span {r} • (⊤ : Submodule R M.carrier) := by
        apply le_antisymm
        · rintro _ ⟨x, rfl⟩
          exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
        · refine Submodule.smul_le.mpr fun a ha x _ => ?_
          rw [Ideal.mem_span_singleton] at ha
          rcases ha with ⟨c, rfl⟩
          exact ⟨c • x, by rw [LinearMap.lsmul_apply, ← mul_smul]⟩
      have hnt_q : Nontrivial (M.carrier ⧸ LinearMap.range (LinearMap.lsmul R M.carrier r)) := by
        rw [Submodule.Quotient.nontrivial_iff, hrM_eq]
        have hmem_jac : Ideal.span {r} ≤ (Module.annihilator R M.carrier).jacobson := by
          have hann_ne : Module.annihilator R M.carrier ≠ ⊤ := by
            intro htop
            obtain ⟨x, hx⟩ := exists_ne (0 : M.carrier)
            have h1 : (1 : R) ∈ Module.annihilator R M.carrier := by rw [htop]; trivial
            exact hx (by simpa using Module.mem_annihilator.mp h1 x)
          rw [IsLocalRing.jacobson_eq_maximalIdeal _ hann_ne, Ideal.span_le]
          simpa using hr
        exact (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator hmem_jac).symm
      refine ⟨Or.inl inferInstance, hnt_q, ?_⟩
      have hdimM : krullDimMod R M.carrier = 1 :=
        krullDim_eq_one_of_bot_mem (bot_mem_support_of_regular hr hreg)
      have hdimQ : krullDimMod R (M.carrier ⧸ LinearMap.range (LinearMap.lsmul R M.carrier r)) = 0 :=
        krullDim_quot_eq_zero hr_ne hnt_q
      rw [hdimQ, hdimM, zero_add]
    · rcases hne with ⟨e⟩
      exfalso
      apply no_regular_on_Q r hr
      intro q hq
      have h1 : r • e.symm q = 0 := by
        rw [← map_smul, hq, map_zero]
      have h2 : e.symm q = 0 := hreg (e.symm q) h1
      simpa using congrArg e h2
  · -- (3) Ass(M) is finite (every prime of a DVR is ⊥ or maximalIdeal)
    intro M _
    have hsub : associatedPrimes R M.carrier ⊆ {⊥, IsLocalRing.maximalIdeal R} := by
      intro I hI
      rcases prime_eq_bot_or_max hI.isPrime with rfl | rfl <;> simp
    exact ((Set.finite_singleton _).insert _).subset hsub
  · -- (4) M / Γ_m(M) ∈ WitnessClass
    rintro M (hfin | hne)
    · haveI : Module.Finite R M.carrier := hfin
      exact Or.inl inferInstance
    · rcases hne with ⟨e⟩
      left
      have htop : mTorsion R M.carrier = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hmem : e x ∈ mTorsion R Q := by rw [mTorsion_Q_eq_top]; trivial
        rcases hmem with ⟨n, hn⟩
        refine ⟨n, fun a ha => ?_⟩
        apply e.injective
        rw [map_smul, map_zero]
        exact hn a ha
      haveI : Subsingleton (M.carrier ⧸ mTorsion R M.carrier) := by
        rw [Submodule.Quotient.subsingleton_iff]
        exact htop
      dsimp only
      exact ⟨⟨∅, by
        rw [eq_top_iff]
        intro y _
        rw [Subsingleton.elim y 0]
        exact Submodule.zero_mem _⟩⟩

/-! ### `K = Frac(R)` is NOT weakly finite, breaking extension closure -/

private lemma K_not_weaklyFinite : RMod.mk K ∉ WeaklyFinite R := by
  rintro ⟨S, hS, hK⟩
  have hXreg : ∀ x : K, (PowerSeries.X : R) • x = 0 → x = 0 := by
    intro x hx
    rw [Algebra.smul_def] at hx
    exact (mul_eq_zero.mp hx).resolve_left algebraMap_X_ne_zero
  have hnt := (hS.2.1 (RMod.mk K) hK inferInstance PowerSeries.X X_mem_max hXreg).2.1
  rw [Submodule.Quotient.nontrivial_iff] at hnt
  apply hnt
  rw [eq_top_iff]
  intro y _
  refine ⟨(algebraMap R K PowerSeries.X)⁻¹ * y, ?_⟩
  simp [LinearMap.lsmul_apply, Algebra.smul_def, ← mul_assoc,
    mul_inv_cancel₀ algebraMap_X_ne_zero]

private lemma not_isSerreSubcategory_R : ¬ IsSerreSubcategory R (WeaklyFinite R) := by
  intro hSerre
  have hR_wf : RMod.mk R ∈ WeaklyFinite R :=
    ⟨WitnessClass, witnessClass_is_weaklyFiniteClass, Or.inl inferInstance⟩
  have hQ_wf : RMod.mk Q ∈ WeaklyFinite R :=
    ⟨WitnessClass, witnessClass_is_weaklyFiniteClass, Or.inr ⟨LinearEquiv.refl R Q⟩⟩
  have hK_wf : RMod.mk K ∈ WeaklyFinite R := by
    exact (hSerre (RMod.mk R) (RMod.mk K) (RMod.mk Q)
      (Algebra.linearMap R K) (Submodule.mkQ RsubK)
      (FaithfulSMul.algebraMap_injective R K)
      (Submodule.mkQ_surjective RsubK)
      (Submodule.ker_mkQ RsubK)).mpr ⟨hR_wf, hQ_wf⟩
  exact K_not_weaklyFinite hK_wf

private lemma main_proof :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsNoetherianRing R) (_ : IsLocalRing R),
      ¬ IsSerreSubcategory R (WeaklyFinite R) :=
  ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, not_isSerreSubcategory_R⟩

end OMA.S_mo_235577_Proof

theorem OMA.solution : type_of% @OMA.S_mo_235577.main :=
  OMA.S_mo_235577_Proof.main_proof
