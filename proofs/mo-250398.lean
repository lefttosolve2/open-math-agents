import OMAStatements.S_mo_250398
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Set.Countable

namespace Mo250398

open scoped Polynomial PowerSeries

private abbrev S := MvPolynomial (Fin 2) ℚ

private noncomputable def M : Ideal S :=
  Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set S)

private lemma M_eq_ker_eval0 :
    M = RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ)) := by
  apply le_antisymm
  · rw [M, Ideal.span_le]
    intro p hp
    rcases hp with rfl | rfl <;> simp
  · intro p hp
    rw [RingHom.mem_ker] at hp
    have hsum : p = ∑ d ∈ p.support, MvPolynomial.monomial d (MvPolynomial.coeff d p) :=
      p.as_sum
    rw [hsum]
    apply Ideal.sum_mem
    intro d hd
    have hd0 : d ≠ 0 := by
      intro h0
      subst h0
      have hcoeff : MvPolynomial.coeff 0 p = 0 := by
        simpa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using hp
      exact (MvPolynomial.mem_support_iff.mp hd) hcoeff
    have hex : ∃ i : Fin 2, 0 < d i := by
      by_contra hall
      push Not at hall
      apply hd0
      ext i
      exact Nat.eq_zero_of_le_zero (hall i)
    rcases hex with ⟨i, hi⟩
    have hd_eq : d = (d - Finsupp.single i 1) + Finsupp.single i 1 := by
      ext j
      by_cases hji : j = i
      · subst hji; simp; omega
      · simp [hji]
    have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
        MvPolynomial.monomial (d - Finsupp.single i 1) (MvPolynomial.coeff d p) *
          MvPolynomial.X i := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, ← hd_eq]
    rw [hmon]
    apply Ideal.mul_mem_left
    fin_cases i
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)

private lemma M_isMaximal : M.IsMaximal := by
  rw [M_eq_ker_eval0]
  have hsurj : Function.Surjective (MvPolynomial.eval (0 : Fin 2 → ℚ)) :=
    fun q => ⟨MvPolynomial.C q, by simp⟩
  exact RingHom.ker_isMaximal_of_surjective _ hsurj

private lemma M_isPrime : M.IsPrime := M_isMaximal.isPrime

private noncomputable def P1 : Ideal S :=
  RingHom.ker (MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → ℚ[X])).toRingHom

private lemma P1_isPrime : P1.IsPrime :=
  RingHom.ker_isPrime _

private lemma P1_le_M : P1 ≤ M := by
  intro p hp
  rw [M_eq_ker_eval0, RingHom.mem_ker]
  rw [P1, RingHom.mem_ker] at hp
  have hcomp :
      (Polynomial.evalRingHom 0).comp
          (MvPolynomial.aeval (R := ℚ) (![0, Polynomial.X] : Fin 2 → ℚ[X])).toRingHom =
        MvPolynomial.eval (0 : Fin 2 → ℚ) := by
    apply MvPolynomial.ringHom_ext
    · intro q; simp
    · intro i; fin_cases i <;> simp
  have h1 := congrArg (Polynomial.evalRingHom 0) hp
  rw [map_zero] at h1
  have h2 := RingHom.congr_fun hcomp p
  simpa using h2.symm.trans h1

private lemma coeff_ofPowerSeries_neg (f : PowerSeries ℚ) (z : ℤ) (hz : z < 0) :
    (HahnSeries.ofPowerSeries ℤ ℚ f).coeff z = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
  rintro ⟨k, -, hk⟩
  change (k : ℤ) = z at hk
  omega

private lemma exists_transcendental_series :
    ∃ s : PowerSeries ℚ, PowerSeries.constantCoeff s = 0 ∧
      Function.Injective (MvPolynomial.aeval (R := ℚ) (![PowerSeries.X, s] : Fin 2 → PowerSeries ℚ)) := by
  let L := LaurentSeries ℚ
  let toL : PowerSeries ℚ →+* L := HahnSeries.ofPowerSeries ℤ ℚ
  have htoL_inj : Function.Injective toL := HahnSeries.ofPowerSeries_injective
  have _ : Countable S :=
    Function.Injective.countable
      (f := fun p : S => Finsupp.mk p.support (fun d => MvPolynomial.coeff d p)
        (fun d => MvPolynomial.mem_support_iff)) fun a b h => by
      ext d
      exact DFunLike.congr_fun h d
  have hratL : ∀ a : ℚ, algebraMap ℚ L a = toL (PowerSeries.C a) := fun a =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ L) (toL.comp PowerSeries.C)) a
  have hbad_cnt : (⋃ p : { p : S // p ≠ 0 },
      { s : PowerSeries ℚ |
        MvPolynomial.aeval (R := ℚ) (![PowerSeries.X, s] : Fin 2 → PowerSeries ℚ) p.1 = 0 }).Countable := by
    apply Set.countable_iUnion
    rintro ⟨p, hp⟩
    let q : L[X] :=
      MvPolynomial.aeval (R := ℚ) (![Polynomial.C (toL PowerSeries.X), Polynomial.X] : Fin 2 → L[X]) p
    have hq_ne : q ≠ 0 := by
      have hsupp : p.support.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hp
        ext d
        have hd0 : d ∉ p.support := by rw [h]; exact Finset.notMem_empty d
        rw [MvPolynomial.mem_support_iff, not_not] at hd0
        simpa using hd0
      rcases hsupp with ⟨d, hd⟩
      have hcoeff_ne : MvPolynomial.coeff d p ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      intro hq0
      have h1 : (q.coeff (d 1)).coeff (d 0 : ℤ) = 0 := by simp [hq0]
      have h2 : (q.coeff (d 1)).coeff (d 0 : ℤ) = MvPolynomial.coeff d p := by
        have hq_eq : q = ∑ e ∈ p.support,
            Polynomial.C (toL (PowerSeries.C (MvPolynomial.coeff e p) *
              PowerSeries.X ^ (e 0))) * Polynomial.X ^ (e 1) := by
          dsimp only [q]
          conv_lhs => rw [p.as_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
          have hC : algebraMap ℚ L[X] (MvPolynomial.coeff e p) =
              Polynomial.C (toL (PowerSeries.C (MvPolynomial.coeff e p))) := by
            change Polynomial.C (algebraMap ℚ L (MvPolynomial.coeff e p)) = _
            rw [hratL]
          rw [hC, ← mul_assoc]
        rw [hq_eq, Polynomial.finsetSum_coeff, HahnSeries.coeff_sum]
        rw [Finset.sum_eq_single d]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
          rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C_mul_X_pow]
          simp
        · intro e _ hed
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          by_cases he1 : e 1 = d 1
          · rw [if_pos he1.symm, mul_one]
            have he0 : e 0 ≠ d 0 := by
              intro h0
              apply hed
              ext i
              fin_cases i <;> assumption
            rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C_mul_X_pow,
              if_neg (Ne.symm he0)]
          · rw [if_neg (Ne.symm he1), mul_zero, HahnSeries.coeff_zero]
        · intro hnd; exact absurd hd hnd
      exact hcoeff_ne (h2.symm.trans h1)
    have hsub : { s : PowerSeries ℚ |
        MvPolynomial.aeval (R := ℚ) (![PowerSeries.X, s] : Fin 2 → PowerSeries ℚ) p = 0 } ⊆
        toL ⁻¹' { x : L | q.IsRoot x } := by
      intro s hs
      show q.eval (toL s) = 0
      have hev : q.eval (toL s) =
          toL (MvPolynomial.aeval (R := ℚ) (![PowerSeries.X, s] : Fin 2 → PowerSeries ℚ) p) := by
        have hcomp :
            (Polynomial.evalRingHom (toL s)).comp
                (MvPolynomial.aeval (R := ℚ)
                  (![Polynomial.C (toL PowerSeries.X), Polynomial.X] : Fin 2 → L[X])).toRingHom =
              toL.comp
                (MvPolynomial.aeval (R := ℚ)
                  (![PowerSeries.X, s] : Fin 2 → PowerSeries ℚ)).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro a
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              MvPolynomial.aeval_C, Polynomial.coe_evalRingHom, PowerSeries.algebraMap_apply]
            change Polynomial.eval (toL s) (Polynomial.C (algebraMap ℚ L a)) =
              toL (PowerSeries.C a)
            rw [Polynomial.eval_C, hratL]
          · intro i
            fin_cases i <;> simp
        exact RingHom.congr_fun hcomp p
      rw [hev, hs, map_zero]
    have hfin : ({ x : L | q.IsRoot x }).Finite := by
      classical
      have : { x : L | q.IsRoot x } = (q.roots.toFinset : Set L) := by
        ext x
        simp [Polynomial.mem_roots hq_ne]
      rw [this]
      exact Finset.finite_toSet _
    exact (hfin.preimage (Set.injOn_of_injective htoL_inj)).subset hsub |>.countable
  have hnot_sub : ¬ ({ s : PowerSeries ℚ | PowerSeries.constantCoeff s = 0 } ⊆
      ⋃ p : { p : S // p ≠ 0 },
        { s : PowerSeries ℚ |
          MvPolynomial.aeval (R := ℚ) (![PowerSeries.X, s] : Fin 2 → PowerSeries ℚ) p.1 = 0 }) := by
    intro hsub
    have hcnt : ({ s : PowerSeries ℚ | PowerSeries.constantCoeff s = 0 }).Countable :=
      hbad_cnt.mono hsub
    rw [Set.countable_iff_exists_surjective (by
      exact ⟨0, by simp⟩)] at hcnt
    rcases hcnt with ⟨f, hf⟩
    let diag : PowerSeries ℚ := PowerSeries.mk fun n =>
      match n with
      | 0 => 0
      | k + 1 => if PowerSeries.coeff (k + 1) (f k).1 = 0 then 1 else 0
    have hdiag0 : PowerSeries.constantCoeff diag = 0 := by
      simp [diag]
    rcases hf ⟨diag, hdiag0⟩ with ⟨k, hk⟩
    have hval := congrArg (fun x : { s : PowerSeries ℚ // PowerSeries.constantCoeff s = 0 } =>
      PowerSeries.coeff (k + 1) x.1) hk
    simp only [diag, PowerSeries.coeff_mk] at hval
    by_cases h0 : PowerSeries.coeff (k + 1) (f k).1 = 0
    · rw [if_pos h0] at hval
      exact zero_ne_one (h0.symm.trans hval)
    · rw [if_neg h0] at hval
      exact h0 hval
  rw [Set.not_subset] at hnot_sub
  rcases hnot_sub with ⟨s, hs0, hs_good⟩
  refine ⟨s, hs0, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hne
  apply hs_good
  exact Set.mem_iUnion.mpr ⟨⟨p, hne⟩, hp⟩

set_option maxHeartbeats 600000 in
private lemma counterexample : ¬ (type_of% @OMA.S_mo_250398.main) := by
  intro hmain
  have _ : M.IsPrime := M_isPrime
  have _ : M.IsMaximal := M_isMaximal
  have _ : P1.IsPrime := P1_isPrime
  let R := Localization.AtPrime M
  -- Prove ringKrullDim R = 2 and IsRegularLocalRing R
  have hmaxR : IsLocalRing.maximalIdeal R =
      Ideal.span ({algebraMap S R (MvPolynomial.X 0),
        algebraMap S R (MvPolynomial.X 1)} : Set R) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := M)]
    change Ideal.map (algebraMap S R) (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set S)) = _
    rw [Ideal.map_span]
    simp [Set.image_pair]
  have hspan_le : (IsLocalRing.maximalIdeal R).spanFinrank ≤ 2 := by
    rw [hmaxR]
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite
      (R := R) (M := R) (s := ({algebraMap S R (MvPolynomial.X 0),
        algebraMap S R (MvPolynomial.X 1)} : Set R)) (by simp)
    have h2 : ({algebraMap S R (MvPolynomial.X 0),
        algebraMap S R (MvPolynomial.X 1)} : Set R).ncard ≤ 2 := by
      calc ({algebraMap S R (MvPolynomial.X 0),
              algebraMap S R (MvPolynomial.X 1)} : Set R).ncard
          ≤ ({algebraMap S R (MvPolynomial.X 0)} : Set R).ncard +
              ({algebraMap S R (MvPolynomial.X 1)} : Set R).ncard :=
            Set.ncard_union_le _ _
        _ = 2 := by simp
    exact le_trans h1 h2
  have hP1R_prime : (P1.map (algebraMap S R)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl R P1 P1_isPrime
      (Set.disjoint_left.mpr fun x hxM hxP => hxM (P1_le_M hxP))
  have hbot_lt_P1R : (⊥ : Ideal R) < P1.map (algebraMap S R) := by
    refine lt_of_le_of_ne bot_le ?_
    intro h
    have hx0 : algebraMap S R (MvPolynomial.X 0) ∈ P1.map (algebraMap S R) :=
      Ideal.mem_map_of_mem _ (by simp [P1])
    rw [← h, Ideal.mem_bot] at hx0
    have hinj : Function.Injective (algebraMap S R) :=
      IsLocalization.injective (M := M.primeCompl) R
        (fun x hx => mem_nonZeroDivisors_of_ne_zero (fun h0 => hx (h0 ▸ M.zero_mem)))
    have : (MvPolynomial.X 0 : S) = 0 := hinj (by simp [hx0])
    exact MvPolynomial.X_ne_zero 0 this
  have hP1R_lt_maxR : P1.map (algebraMap S R) < IsLocalRing.maximalIdeal R := by
    have hle : P1.map (algebraMap S R) ≤ IsLocalRing.maximalIdeal R := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := M)]
      exact Ideal.map_mono P1_le_M
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hx1 : algebraMap S R (MvPolynomial.X 1) ∈ P1.map (algebraMap S R) := by
      rw [heq, hmaxR]
      exact Ideal.subset_span (by simp)
    have hcomap : (P1.map (algebraMap S R)).comap (algebraMap S R) = P1 :=
      IsLocalization.under_map_of_isPrime_disjoint M.primeCompl R P1_isPrime
        (Set.disjoint_left.mpr fun x hxM hxP => hxM (P1_le_M hxP))
    have hx1P1 : (MvPolynomial.X 1 : S) ∈ P1 := by
      rw [← hcomap]
      exact hx1
    simp [P1] at hx1P1
  have hdim_ge : (2 : WithBot ℕ∞) ≤ ringKrullDim R := by
    have _ : (⊥ : Ideal R).IsPrime := Ideal.isPrime_bot
    have _ : (P1.map (algebraMap S R)).IsPrime := hP1R_prime
    have h1 : (1 : ℕ∞) ≤ (P1.map (algebraMap S R)).height := by
      exact le_trans (by simp) (Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt_P1R)
    have h2 : (2 : ℕ∞) ≤ (IsLocalRing.maximalIdeal R).height := by
      have h := Ideal.height_add_one_le_of_lt_of_isPrime hP1R_lt_maxR
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ (P1.map (algebraMap S R)).height + 1 := add_le_add h1 le_rfl
        _ ≤ (IsLocalRing.maximalIdeal R).height := h
    have h3 : ((IsLocalRing.maximalIdeal R).height : WithBot ℕ∞) ≤ ringKrullDim R :=
      Ideal.height_le_ringKrullDim_of_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    exact le_trans (WithBot.coe_le_coe.mpr h2) h3
  have hdim_le : ringKrullDim R ≤ 2 := by
    calc ringKrullDim R ≤ ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) :=
          ringKrullDim_le_spanFinrank_maximalIdeal R
      _ ≤ 2 := by exact_mod_cast hspan_le
  have hdimR : ringKrullDim R = 2 := le_antisymm hdim_le hdim_ge
  have _ : IsRegularLocalRing R :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R (by rw [hdimR]; exact_mod_cast hspan_le)
  -- Pick transcendental power series s with constantCoeff s = 0
  rcases exists_transcendental_series with ⟨s, hs0, hs_inj⟩
  let ψS : S →+* PowerSeries ℚ :=
    (MvPolynomial.aeval (R := ℚ) (![PowerSeries.X, s] : Fin 2 → PowerSeries ℚ)).toRingHom
  have hψS_const : ∀ p : S, PowerSeries.constantCoeff (ψS p) = MvPolynomial.eval 0 p := by
    intro p
    have hcomp :
        (PowerSeries.constantCoeff : PowerSeries ℚ →+* ℚ).comp ψS =
          MvPolynomial.eval (0 : Fin 2 → ℚ) := by
      apply MvPolynomial.ringHom_ext
      · intro q; simp [ψS]
      · intro i; fin_cases i <;> simp [ψS, hs0]
    exact RingHom.congr_fun hcomp p
  have hψS_units : ∀ y : M.primeCompl, IsUnit (ψS y.1) := by
    rintro ⟨q, hq⟩
    rw [PowerSeries.isUnit_iff_constantCoeff, hψS_const]
    have hne : MvPolynomial.eval (0 : Fin 2 → ℚ) q ≠ 0 := by
      intro h0
      exact hq (M_eq_ker_eval0.symm ▸ h0)
    exact isUnit_iff_ne_zero.mpr hne
  let ψR : R →+* PowerSeries ℚ := IsLocalization.lift (M := M.primeCompl) hψS_units
  have hψR_inj : Function.Injective ψR := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl r
    have hmul : ψS p = 0 := by
      have h1 := congrArg ψR (IsLocalization.mk'_spec' R p q)
      rw [map_mul, hr, mul_zero, IsLocalization.lift_eq] at h1
      exact h1.symm
    have hp0 : p = 0 := hs_inj (by simpa [ψS] using hmul)
    simp [hp0]
  -- Embed F = FractionRing R into LaurentSeries ℚ
  let F := FractionRing R
  let toL : PowerSeries ℚ →+* LaurentSeries ℚ := HahnSeries.ofPowerSeries ℤ ℚ
  have htoL_inj : Function.Injective toL := HahnSeries.ofPowerSeries_injective
  have hψRF_units : ∀ y : nonZeroDivisors R, IsUnit (toL (ψR y.1)) := by
    rintro ⟨r, hr⟩
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    have hr0 : r = 0 := hψR_inj (htoL_inj (by simpa using h0))
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hr) hr0
  let ψF : F →+* LaurentSeries ℚ :=
    IsLocalization.lift (M := nonZeroDivisors R) (g := toL.comp ψR) hψRF_units
  have hψF_inj : Function.Injective ψF := ψF.injective
  -- Pull back the Z-valued valuation on LaurentSeries ℚ to F
  let vL : Valuation (LaurentSeries ℚ) (Multiplicative (WithTop ℤ)ᵒᵈ) :=
    (HahnSeries.addVal ℤ ℚ).toValuation
  let v : Valuation F (Multiplicative (WithTop ℤ)ᵒᵈ) := vL.comap ψF
  let A := v.integer
  have hmemA : ∀ z : F, z ∈ v.integer ↔ (0 : WithTop ℤ) ≤ (ψF z).orderTop := by
    intro z
    change vL (ψF z) ≤ 1 ↔ (0 : WithTop ℤ) ≤ (ψF z).orderTop
    change Multiplicative.ofAdd (OrderDual.toDual (HahnSeries.addVal ℤ ℚ (ψF z))) ≤
      Multiplicative.ofAdd (OrderDual.toDual (0 : WithTop ℤ)) ↔ _
    rw [HahnSeries.addVal_apply]
    exact Iff.rfl
  -- Algebra R A with IsScalarTower R A F
  have hR_memA : ∀ r : R, algebraMap R F r ∈ v.integer := by
    intro r
    rw [hmemA]
    have heq : ψF (algebraMap R F r) = toL (ψR r) := IsLocalization.lift_eq hψRF_units r
    rw [heq, HahnSeries.le_orderTop_iff_forall]
    intro i hi
    exact coeff_ofPowerSeries_neg (ψR r) i (WithTop.coe_lt_coe.mp hi)
  let rToA : R →+* A :=
    { toFun := fun r => ⟨algebraMap R F r, hR_memA r⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  let _ : Algebra R A := rToA.toAlgebra
  have _ : IsScalarTower R A F :=
    IsScalarTower.of_algebraMap_eq fun r => rfl
  have _ : IsFractionRing A F := (Valuation.integer.integers v).isFractionRing
  -- Uniformizer xA = image of X 0 in A
  let xR : R := algebraMap S R (MvPolynomial.X 0)
  let xA : A := algebraMap R A xR
  have hψF_xA : ψF (xA : F) = HahnSeries.single (1 : ℤ) (1 : ℚ) := by
    change ψF (algebraMap R F xR) = _
    rw [IsLocalization.lift_eq hψRF_units xR]
    change toL (ψR (algebraMap S R (MvPolynomial.X 0))) = _
    rw [IsLocalization.lift_eq hψS_units (MvPolynomial.X 0)]
    simp [ψS, toL, HahnSeries.ofPowerSeries_X]
  have hxA_order : (ψF (xA : F)).orderTop = (1 : WithTop ℤ) := by
    rw [hψF_xA]
    exact HahnSeries.orderTop_single one_ne_zero
  -- Prove IsDiscreteValuationRing A
  have hA_unit_iff : ∀ a : A, IsUnit a ↔ (ψF (a : F)).orderTop = 0 := by
    intro a
    constructor
    · intro hu
      rcases isUnit_iff_exists_inv.mp hu with ⟨b, hab⟩
      have h1 : (ψF (a : F)).orderTop + (ψF (b : F)).orderTop = 0 := by
        have := congrArg (fun z : F => (ψF z).orderTop) (congrArg Subtype.val hab)
        simpa [map_mul, HahnSeries.orderTop_mul, HahnSeries.orderTop_one] using this
      have ha0 : (0 : WithTop ℤ) ≤ (ψF (a : F)).orderTop := (hmemA a.1).mp a.2
      have hb0 : (0 : WithTop ℤ) ≤ (ψF (b : F)).orderTop := (hmemA b.1).mp b.2
      apply le_antisymm _ ha0
      calc (ψF (a : F)).orderTop = (ψF (a : F)).orderTop + 0 := by rw [add_zero]
        _ ≤ (ψF (a : F)).orderTop + (ψF (b : F)).orderTop := add_le_add le_rfl hb0
        _ = 0 := h1
    · intro h0
      have ha_ne : (a : F) ≠ 0 := by
        intro hz
        rw [hz, map_zero, HahnSeries.orderTop_zero] at h0
        exact WithTop.top_ne_zero h0
      have hinv_mem : (a : F)⁻¹ ∈ v.integer := by
        rw [hmemA]
        have hmul : (ψF (a : F)).orderTop + (ψF (a : F)⁻¹).orderTop = 0 := by
          rw [← HahnSeries.orderTop_mul, ← map_mul, mul_inv_cancel₀ ha_ne, map_one,
            HahnSeries.orderTop_one]
        rw [h0, zero_add] at hmul
        rw [hmul]
      exact isUnit_iff_exists_inv.mpr ⟨⟨(a : F)⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ ha_ne)⟩
  have _ : IsLocalRing A := by
    refine IsLocalRing.of_nonunits_add ?_
    intro a b ha hb hab
    rw [mem_nonunits_iff, hA_unit_iff] at ha hb
    rw [hA_unit_iff] at hab
    have ha_pos : (0 : WithTop ℤ) < (ψF (a : F)).orderTop :=
      lt_of_le_of_ne ((hmemA a.1).mp a.2) (Ne.symm ha)
    have hb_pos : (0 : WithTop ℤ) < (ψF (b : F)).orderTop :=
      lt_of_le_of_ne ((hmemA b.1).mp b.2) (Ne.symm hb)
    have hmin : (0 : WithTop ℤ) < (ψF ((a + b : A) : F)).orderTop :=
      lt_of_lt_of_le (lt_min ha_pos hb_pos) (by
        simpa [map_add] using HahnSeries.min_orderTop_le_orderTop_add (x := ψF a.1) (y := ψF b.1))
    exact (ne_of_gt hmin) hab
  have hA_pid : IsPrincipalIdealRing A := by
    classical
    refine ⟨fun I => ?_⟩
    by_cases hI : I = ⊥
    · subst hI; exact ⟨0, by simp⟩
    · have hex : ∃ n : ℕ, ∃ a ∈ I, a ≠ 0 ∧ (ψF (a : F)).orderTop = ((n : ℤ) : WithTop ℤ) := by
        obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
        have hfa0 : ψF (a : F) ≠ 0 := fun h => ha0 (Subtype.ext (hψF_inj (by simpa using h)))
        have hge : (0 : WithTop ℤ) ≤ (ψF (a : F)).orderTop := (hmemA a.1).mp a.2
        have hne_top : (ψF (a : F)).orderTop ≠ ⊤ := HahnSeries.orderTop_ne_top.mpr hfa0
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne_top
        have hk0 : (0 : ℤ) ≤ k := WithTop.coe_le_coe.mp (hk ▸ hge)
        refine ⟨k.toNat, a, haI, ha0, ?_⟩
        rw [← hk, Int.toNat_of_nonneg hk0]
      let n := Nat.find hex
      obtain ⟨a, haI, ha0, haord⟩ := Nat.find_spec hex
      refine ⟨a, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haI))⟩
      intro b hbI
      rw [Ideal.mem_span_singleton]
      by_cases hb0 : b = 0
      · exact ⟨0, by simp [hb0]⟩
      · have hfb0 : ψF (b : F) ≠ 0 := fun h => hb0 (Subtype.ext (hψF_inj (by simpa using h)))
        have hge : (0 : WithTop ℤ) ≤ (ψF (b : F)).orderTop := (hmemA b.1).mp b.2
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hfb0)
        have hm0 : (0 : ℤ) ≤ m := WithTop.coe_le_coe.mp (hm ▸ hge)
        have hnm : n ≤ m.toNat := Nat.find_min' hex ⟨b, hbI, hb0, by rw [← hm, Int.toNat_of_nonneg hm0]⟩
        have haF0 : (a : F) ≠ 0 := fun h => ha0 (Subtype.ext h)
        have hq_mem : (b : F) * (a : F)⁻¹ ∈ v.integer := by
          rw [hmemA, map_mul, HahnSeries.orderTop_mul]
          have hinv : (ψF (a : F)⁻¹).orderTop = ((-(n : ℤ) : ℤ) : WithTop ℤ) := by
            have h1 : (ψF (a : F)).orderTop + (ψF (a : F)⁻¹).orderTop = 0 := by
              rw [← HahnSeries.orderTop_mul, ← map_mul, mul_inv_cancel₀ haF0, map_one,
                HahnSeries.orderTop_one]
            rw [haord] at h1
            have hfaF0 : ψF (a : F) ≠ 0 := fun h => haF0 (hψF_inj (h.trans (map_zero ψF).symm))
            have hne' : (ψF (a : F)⁻¹).orderTop ≠ ⊤ :=
              HahnSeries.orderTop_ne_top.mpr (by rw [map_inv₀]; exact inv_ne_zero hfaF0)
            obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp hne'
            rw [← hz, ← WithTop.coe_add] at h1
            have hz' : (n : ℤ) + z = 0 := WithTop.coe_eq_coe.mp h1
            rw [← hz]
            congr 1
            omega
          rw [← hm, hinv, ← WithTop.coe_add]
          exact WithTop.coe_le_coe.mpr (by omega)
        refine ⟨⟨(b : F) * (a : F)⁻¹, hq_mem⟩, Subtype.ext ?_⟩
        change (b : F) = (a : F) * ((b : F) * (a : F)⁻¹)
        rw [mul_left_comm, mul_inv_cancel₀ haF0, mul_one]
  have _ : IsDiscreteValuationRing A :=
    { toIsPrincipalIdealRing := hA_pid
      toIsLocalRing := inferInstance
      not_a_field' := by
        intro hbot
        have hx_mem : xA ∈ IsLocalRing.maximalIdeal A := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hA_unit_iff, hxA_order]
          exact one_ne_zero
        rw [hbot, Ideal.mem_bot] at hx_mem
        have : (ψF (xA : F)).orderTop = ⊤ := by
          rw [congrArg Subtype.val hx_mem]; simp
        rw [hxA_order] at this
        exact WithTop.coe_ne_top this }
  have _ : IsLocalHom (algebraMap R A) := by
    refine ⟨fun r hr => ?_⟩
    rw [hA_unit_iff] at hr
    have heq : ψF ((algebraMap R A r : A) : F) = toL (ψR r) :=
      IsLocalization.lift_eq hψRF_units r
    rw [heq] at hr
    obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl r
    have hconst : PowerSeries.constantCoeff (ψR (IsLocalization.mk' R p q)) ≠ 0 := by
      intro h0
      have hge1 : ((1 : ℤ) : WithTop ℤ) ≤ (toL (ψR (IsLocalization.mk' R p q))).orderTop := by
        rw [HahnSeries.le_orderTop_iff_forall]
        intro i hi
        have hi1 : i < 1 := WithTop.coe_lt_coe.mp hi
        by_cases hneg : i < 0
        · exact coeff_ofPowerSeries_neg _ i hneg
        · have hi0 : i = 0 := by omega
          subst hi0
          have hc : (toL (ψR (IsLocalization.mk' R p q))).coeff ((0 : ℕ) : ℤ) =
              PowerSeries.coeff 0 (ψR (IsLocalization.mk' R p q)) :=
            HahnSeries.ofPowerSeries_apply_coeff _ 0
          simpa [PowerSeries.coeff_zero_eq_constantCoeff, h0] using hc
      rw [hr] at hge1
      have : (1 : ℤ) ≤ 0 := WithTop.coe_le_coe.mp hge1
      omega
    have hp_notM : p ∉ M := by
      intro hpM
      have hp0 : MvPolynomial.eval (0 : Fin 2 → ℚ) p = 0 := by
        rwa [M_eq_ker_eval0, RingHom.mem_ker] at hpM
      have hspec : ψS q.1 * ψR (IsLocalization.mk' R p q) = ψS p := by
        have h1 := congrArg ψR (IsLocalization.mk'_spec' R p q)
        rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at h1
        exact h1
      have hc := congrArg PowerSeries.constantCoeff hspec
      rw [map_mul, hψS_const, hψS_const, hp0] at hc
      have hmemM : ∀ x : S, MvPolynomial.eval (0 : Fin 2 → ℚ) x = 0 → x ∈ M := fun x hx => by
        rw [M_eq_ker_eval0, RingHom.mem_ker]; exact hx
      have hq0 : MvPolynomial.eval (0 : Fin 2 → ℚ) q.1 ≠ 0 := fun h => q.2 (hmemM q.1 h)
      exact hconst ((mul_eq_zero.mp hc).resolve_left hq0)
    have hpu : IsUnit (algebraMap S R p) :=
      IsLocalization.map_units R (⟨p, hp_notM⟩ : M.primeCompl)
    have hmk : algebraMap S R q.1 * IsLocalization.mk' R p q = algebraMap S R p :=
      IsLocalization.mk'_spec' R p q
    exact isUnit_of_mul_isUnit_right (hmk.symm ▸ hpu)
  -- Build the induced completion map φ : AdicCompletion m_R R →+* AdicCompletion m_A A
  have hm_le : ∀ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n ≤
      ((IsLocalRing.maximalIdeal A) ^ n).comap (algebraMap R A) := by
    intro n
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    have h1 : (IsLocalRing.maximalIdeal R).map (algebraMap R A) ≤ IsLocalRing.maximalIdeal A := by
      rw [Ideal.map_le_iff_le_comap, IsLocalRing.maximalIdeal_comap (algebraMap R A)]
    exact Ideal.pow_right_mono h1 n
  let φn : (n : ℕ) → AdicCompletion (IsLocalRing.maximalIdeal R) R →+*
      A ⧸ (IsLocalRing.maximalIdeal A) ^ n := fun n =>
    (Ideal.quotientMap ((IsLocalRing.maximalIdeal A) ^ n) (algebraMap R A) (hm_le n)).comp
      (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) n).toRingHom
  have hφn_compat : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal A) hle).comp (φn n) = φn m := by
    intro m n hle
    ext x
    obtain ⟨r, hr0⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) n x)
    have hr : AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) n x =
        Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ n) r := hr0.symm
    have hrm : AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) m x =
        Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ m) r := by
      have h1 : AdicCompletion.eval (IsLocalRing.maximalIdeal R) R n x =
          Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ n • ⊤ : Ideal R) r := by
        rw [← AdicCompletion.factor_evalₐ_eq_eval _ x (le_of_eq (Ideal.mul_top _).symm), hr]
        rfl
      have h2 : AdicCompletion.eval (IsLocalRing.maximalIdeal R) R m x =
          Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ m • ⊤ : Ideal R) r := by
        have htr := x.property hle
        change AdicCompletion.transitionMap (IsLocalRing.maximalIdeal R) R hle
            (AdicCompletion.eval (IsLocalRing.maximalIdeal R) R n x) =
            AdicCompletion.eval (IsLocalRing.maximalIdeal R) R m x at htr
        rw [← htr, h1]
        rfl
      rw [← AdicCompletion.factor_eval_eq_evalₐ _ x (le_of_eq (Ideal.mul_top _)), h2]
      rfl
    change Ideal.Quotient.factorPow _ hle
      (Ideal.quotientMap _ (algebraMap R A) (hm_le n) (AdicCompletion.evalₐ _ n x)) =
      Ideal.quotientMap _ (algebraMap R A) (hm_le m) (AdicCompletion.evalₐ _ m x)
    rw [hr, hrm]
    rfl
  let φ : AdicCompletion (IsLocalRing.maximalIdeal R) R →+*
      AdicCompletion (IsLocalRing.maximalIdeal A) A :=
    AdicCompletion.liftRingHom (IsLocalRing.maximalIdeal A) φn hφn_compat
  have hφ_compat : ∀ (n : ℕ) (x : AdicCompletion (IsLocalRing.maximalIdeal R) R) (r : R),
      AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) n x = Ideal.Quotient.mk _ r →
      AdicCompletion.evalₐ (IsLocalRing.maximalIdeal A) n (φ x) =
        Ideal.Quotient.mk _ (algebraMap R A r) := by
    intro n x r hr
    rw [AdicCompletion.evalₐ_liftRingHom]
    change Ideal.quotientMap _ (algebraMap R A) (hm_le n) (AdicCompletion.evalₐ _ n x) = _
    rw [hr]
    rfl
  have hφ_inj : Function.Injective φ := hmain R A F hdimR φ hφ_compat
  -- Build Cauchy sequence a_n = Y - sum_{k < n} (coeff k s) * X^k in R
  let aPoly : ℕ → S := fun n =>
    MvPolynomial.X 1 - ∑ k ∈ Finset.range n,
      MvPolynomial.C (PowerSeries.coeff k s) * (MvPolynomial.X 0) ^ k
  let aSeq : ℕ → R := fun n => algebraMap S R (aPoly n)
  have hxR_mem : xR ∈ IsLocalRing.maximalIdeal R := by
    rw [hmaxR]
    exact Ideal.subset_span (by simp [xR])
  have ha_cauchy : ∀ {m n : ℕ}, m ≤ n →
      aSeq m ≡ aSeq n [SMOD ((IsLocalRing.maximalIdeal R) ^ m • ⊤ : Submodule R R)] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have hdiff : aPoly m - aPoly n =
        ∑ k ∈ Finset.Ico m n,
          MvPolynomial.C (PowerSeries.coeff k s) * (MvPolynomial.X 0) ^ k := by
      dsimp only [aPoly]
      let g : ℕ → S := fun k => MvPolynomial.C (PowerSeries.coeff k s) * (MvPolynomial.X 0) ^ k
      change MvPolynomial.X 1 - (∑ k ∈ Finset.range m, g k) -
          (MvPolynomial.X 1 - (∑ k ∈ Finset.range n, g k)) = ∑ k ∈ Finset.Ico m n, g k
      have hsplit : ∑ k ∈ Finset.range n, g k =
          (∑ k ∈ Finset.range m, g k) + ∑ k ∈ Finset.Ico m n, g k :=
        (Finset.sum_range_add_sum_Ico g hmn).symm
      rw [hsplit]
      ring
    change algebraMap S R (aPoly m) - algebraMap S R (aPoly n) ∈ _
    rw [← map_sub, hdiff, map_sum]
    apply Ideal.sum_mem
    intro k hk
    have hmk : m ≤ k := (Finset.mem_Ico.mp hk).1
    rw [map_mul, map_pow]
    apply Ideal.mul_mem_left
    have hpow : xR ^ k = xR ^ m * xR ^ (k - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hmk]
    change xR ^ k ∈ (IsLocalRing.maximalIdeal R) ^ m
    rw [hpow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hxR_mem m)
  let aCauchy : AdicCompletion.AdicCauchySequence (IsLocalRing.maximalIdeal R) R :=
    ⟨aSeq, fun {m n} hmn => ha_cauchy hmn⟩
  let α : AdicCompletion (IsLocalRing.maximalIdeal R) R :=
    AdicCompletion.mk (IsLocalRing.maximalIdeal R) R aCauchy
  -- Show φ α = 0
  have hφα : φ α = 0 := by
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [map_zero, hφ_compat n α (aSeq n) (AdicCompletion.evalₐ_mk _ _ aCauchy)]
    rw [Ideal.Quotient.eq_zero_iff_mem]
    -- Show algebraMap R A (aSeq n) is divisible by xA ^ n in A
    have hord_ge : ((n : ℤ) : WithTop ℤ) ≤ (ψF ((algebraMap R A (aSeq n) : A) : F)).orderTop := by
      have heq : ψF ((algebraMap R A (aSeq n) : A) : F) = toL (ψS (aPoly n)) := by
        have h1 : ψF ((algebraMap R A (aSeq n) : A) : F) = toL (ψR (aSeq n)) :=
          IsLocalization.lift_eq hψRF_units (aSeq n)
        rw [h1]
        congr 1
        exact IsLocalization.lift_eq hψS_units (aPoly n)
      rw [heq, HahnSeries.le_orderTop_iff_forall]
      intro i hi
      have hin : i < (n : ℤ) := WithTop.coe_lt_coe.mp hi
      by_cases hneg : i < 0
      · exact coeff_ofPowerSeries_neg _ i hneg
      · have hnonneg : 0 ≤ i := by omega
        lift i to ℕ using hnonneg
        have hkn : i < n := by omega
        rw [HahnSeries.ofPowerSeries_apply_coeff]
        simp only [aPoly, ψS, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_sum,
          map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
          Matrix.cons_val_one, PowerSeries.algebraMap_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Ne.symm hji]
        · intro hni; exact absurd (Finset.mem_range.mpr hkn) hni
    have hxA_mem : xA ∈ IsLocalRing.maximalIdeal A := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hA_unit_iff, hxA_order]
      exact one_ne_zero
    have hψF_xA_ne : ψF (xA : F) ≠ 0 := by
      rw [hψF_xA]
      exact HahnSeries.single_ne_zero one_ne_zero
    have hxA_pow_ne : ((xA : F) ^ n) ≠ 0 :=
      pow_ne_zero n fun h0 => hψF_xA_ne (by rw [h0, map_zero])
    have hpow : ∀ m : ℕ, (ψF ((xA : F) ^ m)).orderTop = ((m : ℤ) : WithTop ℤ) := by
      intro m
      induction m with
      | zero => simp [HahnSeries.orderTop_one]
      | succ k ih =>
        rw [pow_succ, map_mul, HahnSeries.orderTop_mul, ih, hxA_order]
        change ((k : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ) = (((k + 1 : ℕ) : ℤ) : WithTop ℤ)
        rw [← WithTop.coe_add]
        norm_cast
    have hq_mem : ((algebraMap R A (aSeq n) : A) : F) * ((xA : F) ^ n)⁻¹ ∈ v.integer := by
      rw [hmemA, map_mul, HahnSeries.orderTop_mul]
      have hinv : (ψF ((xA : F) ^ n)⁻¹).orderTop = ((-(n : ℤ) : ℤ) : WithTop ℤ) := by
        have h1 : (ψF ((xA : F) ^ n)).orderTop + (ψF ((xA : F) ^ n)⁻¹).orderTop = 0 := by
          rw [← HahnSeries.orderTop_mul, ← map_mul, mul_inv_cancel₀ hxA_pow_ne, map_one,
            HahnSeries.orderTop_one]
        rw [hpow n] at h1
        have hfa_ne : ψF ((xA : F) ^ n) ≠ 0 := by
          rw [map_pow]; exact pow_ne_zero n hψF_xA_ne
        have hne' : (ψF ((xA : F) ^ n)⁻¹).orderTop ≠ ⊤ :=
          HahnSeries.orderTop_ne_top.mpr (by rw [map_inv₀]; exact inv_ne_zero hfa_ne)
        obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp hne'
        rw [← hz, ← WithTop.coe_add] at h1
        have hz' : (n : ℤ) + z = 0 := WithTop.coe_eq_coe.mp h1
        rw [← hz]
        congr 1
        omega
      rw [hinv]
      by_cases hz : ψF ((algebraMap R A (aSeq n) : A) : F) = 0
      · rw [hz, HahnSeries.orderTop_zero, WithTop.top_add]; exact le_top
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hz)
        rw [← hk] at hord_ge ⊢
        rw [← WithTop.coe_add]
        have hnk : (n : ℤ) ≤ k := WithTop.coe_le_coe.mp hord_ge
        exact WithTop.coe_le_coe.mpr (by omega)
    have hdvd : algebraMap R A (aSeq n) =
        xA ^ n * ⟨((algebraMap R A (aSeq n) : A) : F) * ((xA : F) ^ n)⁻¹, hq_mem⟩ := by
      apply Subtype.ext
      change ((algebraMap R A (aSeq n) : A) : F) =
        (xA : F) ^ n * (((algebraMap R A (aSeq n) : A) : F) * ((xA : F) ^ n)⁻¹)
      rw [mul_left_comm, mul_inv_cancel₀ hxA_pow_ne, mul_one]
    rw [hdvd]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hxA_mem n)
  -- Show α ≠ 0 by checking evalₐ 2 α ≠ 0
  have hα_ne : α ≠ 0 := by
    intro hα0
    have h2 : AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) 2 α = 0 := by
      rw [hα0, map_zero]
    rw [AdicCompletion.evalₐ_mk _ 2 aCauchy, Ideal.Quotient.eq_zero_iff_mem] at h2
    have hM2 : (IsLocalRing.maximalIdeal R) ^ 2 = (M ^ 2).map (algebraMap S R) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := M), Ideal.map_pow]
    rw [hM2] at h2
    -- Extract q ∉ M such that q * aPoly 2 ∈ M ^ 2
    obtain ⟨⟨⟨z, hz⟩, ⟨q, hqM⟩⟩, hqz⟩ :=
      (IsLocalization.mem_map_algebraMap_iff M.primeCompl R).mp h2
    have hinj : Function.Injective (algebraMap S R) :=
      IsLocalization.injective (M := M.primeCompl) R
        (fun x hx => mem_nonZeroDivisors_of_ne_zero (fun h0 => hx (h0 ▸ M.zero_mem)))
    have hprod_mem : q * aPoly 2 ∈ M ^ 2 := by
      have heq : q * aPoly 2 = z := by
        apply hinj
        change algebraMap S R (aPoly 2) * algebraMap S R q = algebraMap S R z at hqz
        rw [map_mul, mul_comm]
        exact hqz
      rw [heq]
      exact hz
    -- Every element of M ^ 2 has coeff (Finsupp.single 1 1) = 0
    have hM2_coeff : ∀ f ∈ M ^ 2, MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 1) f = 0 := by
      intro f hf
      rw [sq] at hf
      refine Submodule.mul_induction_on hf (fun u hu v hv => ?_) (fun u v hu hv => by simp [hu, hv])
      rw [MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨d1, d2⟩ hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
      have hu0 : MvPolynomial.coeff 0 u = 0 := by
        have := M_eq_ker_eval0 ▸ hu
        simpa [RingHom.mem_ker, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using this
      have hv0 : MvPolynomial.coeff 0 v = 0 := by
        have := M_eq_ker_eval0 ▸ hv
        simpa [RingHom.mem_ker, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using this
      by_cases hd1 : d1 = 0
      · simp [hd1, hu0]
      · by_cases hd2 : d2 = 0
        · simp [hd2, hv0]
        · exfalso
          have hsum1 : d1 1 + d2 1 = 1 := by
            have := DFunLike.congr_fun hmem 1
            simpa using this
          have hsum0 : d1 0 + d2 0 = 0 := by
            have := DFunLike.congr_fun hmem 0
            simpa using this
          have h10 : d1 0 = 0 := by omega
          have h20 : d2 0 = 0 := by omega
          have h11_or : d1 1 = 0 ∨ d2 1 = 0 := by omega
          rcases h11_or with h11 | h21
          · apply hd1; ext i; fin_cases i <;> assumption
          · apply hd2; ext i; fin_cases i <;> assumption
    have hzero := hM2_coeff (q * aPoly 2) hprod_mem
    -- Compute coeff (single 1 1) (q * aPoly 2) = eval 0 q ≠ 0
    have ha2 : aPoly 2 = MvPolynomial.X 1 - MvPolynomial.C (PowerSeries.coeff 1 s) * MvPolynomial.X 0 := by
      dsimp only [aPoly]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hc0 : PowerSeries.coeff 0 s = 0 := by simpa using hs0
      simp [hc0]
    rw [ha2, mul_sub, MvPolynomial.coeff_sub] at hzero
    have hterm1 : MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 1) (q * MvPolynomial.X 1) =
        MvPolynomial.coeff 0 q := by
      rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, Finsupp.single (1 : Fin 2) 1)]
      · simp [MvPolynomial.coeff_X]
      · rintro ⟨d1, d2⟩ hmem hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
        rw [MvPolynomial.coeff_X]
        split_ifs with hd2
        · exfalso
          apply hne
          subst hd2
          have hd1 : d1 = 0 := add_right_cancel (hmem.trans (zero_add _).symm)
          simp [hd1]
        · simp
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal, zero_add]
    have hterm2 : MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 1)
        (q * (MvPolynomial.C (PowerSeries.coeff 1 s) * MvPolynomial.X 0)) = 0 := by
      rw [← mul_assoc, MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨d1, d2⟩ hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
      rw [MvPolynomial.coeff_X]
      split_ifs with hd2
      · exfalso
        have h0 := DFunLike.congr_fun hmem 0
        rw [← hd2] at h0
        simp at h0
      · simp
    rw [hterm1, hterm2, sub_zero] at hzero
    have hq_eval : MvPolynomial.eval (0 : Fin 2 → ℚ) q = 0 := by
      simpa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using hzero
    have hq_in_M : q ∈ M := by
      rw [M_eq_ker_eval0, RingHom.mem_ker]
      exact hq_eval
    exact hqM hq_in_M
  exact hα_ne (hφ_inj (hφα.trans (map_zero φ).symm))

end Mo250398

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250398.main) := Mo250398.counterexample
