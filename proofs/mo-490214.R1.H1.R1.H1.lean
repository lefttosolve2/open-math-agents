import OMAReductions.R_mo_490214_R1_H1_R1
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
/- Localized common roots for the proposed odd Faulhaber reduction. -/
/- Source module: Duplication. -/
section
noncomputable section
open Polynomial Finset
namespace H2Bernoulli
private def halfDiff (n : ℕ) : ℚ[X] :=
  C ((2 : ℚ)^n) *
    ((Polynomial.bernoulli n).comp (C (1/2) * X) +
      (Polynomial.bernoulli n).comp (C (1/2) * (1+X))) -
    C 2 * Polynomial.bernoulli n
private lemma halfDiff_eval_shift (n : ℕ) (x : ℚ) :
    (halfDiff n).eval (1+x) = (halfDiff n).eval x := by
  cases n with
  | zero => simp [halfDiff]
  | succ n =>
    simp only [halfDiff, eval_sub, eval_mul, eval_C, eval_add, eval_comp, eval_X, eval_one]
    rw [show (1/2:ℚ)*(1+(1+x)) = 1+(1/2)*x by ring,
      bernoulli_eval_one_add (n+1) ((1/2)*x), bernoulli_eval_one_add (n+1) x,
      Nat.add_sub_cancel]
    have hpow : (2:ℚ)^(n+1) * ((1/2:ℚ)*x)^n = 2*x^n := by
      rw [pow_succ, mul_pow, show (1/2:ℚ) = (2:ℚ)⁻¹ by norm_num, inv_pow]
      field_simp
    linear_combination ((n+1:ℕ):ℚ) * hpow
private lemma halfDiff_constant (n : ℕ) : halfDiff n = C ((halfDiff n).eval 0) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  intro x hx
  obtain ⟨k, rfl⟩ := hx
  simp only [Set.mem_ofPred_eq, eval_C]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_comm (k:ℚ) 1, halfDiff_eval_shift, ih]
private lemma halfDiff_derivative (n : ℕ) :
    (halfDiff (n+1)).derivative = (n+1:ℚ[X]) * halfDiff n := by
  simp only [halfDiff, derivative_sub, derivative_C_mul, derivative_add, derivative_comp,
    derivative_bernoulli_add_one, derivative_X, derivative_one, zero_add,
    mul_comp, one_comp, natCast_comp, add_comp, mul_one, pow_succ]
  have hc : C ((2:ℚ)^n * 2) * C (1/2) = C ((2:ℚ)^n) := by
    rw [← map_mul]
    congr 1
    ring
  linear_combination ((n+1:ℚ[X]) *
    ((Polynomial.bernoulli n).comp (C (1/2) * X) +
      (Polynomial.bernoulli n).comp (C (1/2) * (1+X)))) * hc
theorem bernoulli_duplication (n : ℕ) :
    C (2 : ℚ) * Polynomial.bernoulli n =
    C ((2 : ℚ)^n) *
      ((Polynomial.bernoulli n).comp (C (1/2) * X) +
        (Polynomial.bernoulli n).comp (C (1/2) * (1+X))) := by
  have h := halfDiff_derivative n
  rw [halfDiff_constant (n+1), derivative_C] at h
  have hn : (n+1 : ℚ[X]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rcases mul_eq_zero.mp h.symm with hn' | hz
  · exact False.elim (hn hn')
  · exact (sub_eq_zero.mp hz).symm
end H2Bernoulli
end
end

/- Source module: Expansion. -/
section
noncomputable section
open Polynomial Finset
namespace H2Bernoulli
theorem bernoulli_scaled_half (n : ℕ) (p : ℚ[X]) :
    C ((2 : ℚ)^n) * (Polynomial.bernoulli n).comp (C (1/2) * p) =
      ∑ k ∈ range (n+1),
        C ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * p^(n-k) := by
  rw [Polynomial.bernoulli, Polynomial.sum_comp, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow]
  simp only [← mul_assoc, ← map_mul]
  suffices h : (2:ℚ)^n * _root_.bernoulli k * (n.choose k : ℚ) * (1/2)^(n-k) =
      (2:ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ) by rw [h]
  have kn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hpow : (2:ℚ)^n * (1/2)^(n-k) = 2^k := by
    nth_rw 1 [← Nat.sub_add_cancel kn]
    rw [pow_add, show (1/2:ℚ) = (2:ℚ)⁻¹ by norm_num, inv_pow]
    field_simp
  linear_combination (_root_.bernoulli k * (n.choose k : ℚ)) * hpow
theorem bernoulli_duplication_sum (n : ℕ) :
    C (2 : ℚ) * Polynomial.bernoulli n =
      (∑ k ∈ range (n+1),
        C ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * X^(n-k)) +
      ∑ k ∈ range (n+1),
        C ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * (1+X)^(n-k) := by
  rw [bernoulli_duplication, mul_add, bernoulli_scaled_half, bernoulli_scaled_half]
theorem bernoulli_duplication_aeval (n : ℕ) {A : Type*} [CommRing A] [Algebra ℚ A] (y : A) :
    algebraMap ℚ A 2 * aeval y (Polynomial.bernoulli n) =
      (∑ k ∈ range (n+1),
        algebraMap ℚ A ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * y^(n-k)) +
      ∑ k ∈ range (n+1),
        algebraMap ℚ A ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * (1+y)^(n-k) := by
  simpa only [map_mul, map_add, map_pow, map_sum, aeval_C, aeval_X, map_one]
    using congrArg (fun p : ℚ[X] => aeval y p) (bernoulli_duplication_sum n)
end H2Bernoulli
end
end

/- Source module: Recurrence. -/
section
noncomputable section
open Polynomial Finset
namespace H2Bernoulli
theorem scaledBernoulli_recurrence (n : ℕ) :
    (1-(2:ℚ)^n) * (2*_root_.bernoulli n) =
      ∑ k ∈ range n, (2:ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ) := by
  have h := congrArg (Polynomial.eval 0) (bernoulli_duplication_sum n)
  simp only [eval_mul, eval_C, bernoulli_eval_zero, eval_add, eval_finsetSum, eval_pow, eval_X,
    eval_one, add_zero, one_pow, mul_one] at h
  rw [sum_range_succ _ n, sum_range_succ _ n] at h
  have hz : (∑ k ∈ range n,
      (2:ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ) * 0^(n-k)) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.mp hk)), mul_zero]
  rw [hz] at h
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, zero_add] at h
  linear_combination h
end H2Bernoulli
end
end

/- Source module: TwoLocal. -/
section
noncomputable section
open Finset
namespace H2Bernoulli
def twoPrime : Ideal ℤ := Ideal.span ({(2:ℤ)} : Set ℤ)
instance : twoPrime.IsPrime := by
  unfold twoPrime
  exact (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp Nat.prime_two)
abbrev TwoLocal := Localization.AtPrime twoPrime
theorem twoPrime_compl (z : ℤ) : z ∈ twoPrime.primeCompl ↔ ¬ (2 : ℤ) ∣ z := by
  rw [Ideal.mem_primeCompl_iff, twoPrime, Ideal.mem_span_singleton]
private theorem rat_units (s : twoPrime.primeCompl) :
    IsUnit (Int.castRingHom ℚ s) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  apply (twoPrime_compl s).mp s.property
  change ((s : ℤ) : ℚ) = 0 at h
  have hz : (s : ℤ) = 0 := by exact_mod_cast h
  rw [hz]
  exact dvd_zero _
private theorem res_units (s : twoPrime.primeCompl) :
    IsUnit (Int.castRingHom (ZMod 2) s) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  exact (twoPrime_compl s).mp s.property ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
def twoToRat : TwoLocal →+* ℚ := IsLocalization.lift (M := twoPrime.primeCompl) rat_units
def twoResidue : TwoLocal →+* ZMod 2 := IsLocalization.lift (M := twoPrime.primeCompl) res_units
instance : Algebra TwoLocal ℚ := twoToRat.toAlgebra
instance twoScalarTower :
    @IsScalarTower ℤ TwoLocal ℚ
      (Algebra.toSMul (R := ℤ) (A := TwoLocal))
      (Algebra.toSMul (R := TwoLocal) (A := ℚ))
      (Algebra.toSMul (R := ℤ) (A := ℚ)) :=
  IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq rat_units x).symm
instance : IsFractionRing TwoLocal ℚ :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization twoPrime.primeCompl TwoLocal ℚ
theorem twoToRat_injective : Function.Injective twoToRat :=
  IsFractionRing.injective TwoLocal ℚ
instance : IsDiscreteValuationRing TwoLocal :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (P := twoPrime)
    (by exact Ideal.span_singleton_eq_bot.not.mpr (by norm_num : (2:ℤ) ≠ 0)) TwoLocal
@[simp] theorem twoToRat_intCast (z : ℤ) : twoToRat (z : TwoLocal) = (z : ℚ) :=
  map_intCast _ _
@[simp] theorem twoResidue_intCast (z : ℤ) : twoResidue (z : TwoLocal) = (z : ZMod 2) :=
  map_intCast _ _
@[simp] theorem twoToRat_two : twoToRat (2 : TwoLocal) = 2 := by
  rw [map_ofNat]
@[simp] theorem twoResidue_two : twoResidue (2 : TwoLocal) = 0 := by
  rw [map_ofNat]
  decide +kernel
theorem twoResidue_ker : RingHom.ker twoResidue = Ideal.span ({(2:TwoLocal)} : Set TwoLocal) := by
  ext z
  obtain ⟨⟨a,b⟩, rfl⟩ := IsLocalization.mk'_surjective twoPrime.primeCompl (S := TwoLocal) z
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hz
    have hn : (a : ZMod 2) = 0 := by
      simpa using (IsLocalization.lift_mk'_spec res_units a 0 b).mp hz
    obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
    refine ⟨IsLocalization.mk' TwoLocal c b, ?_⟩
    rw [hc]
    simpa using (IsLocalization.mul_mk'_eq_mk'_of_mul (S:=TwoLocal) 2 c b).symm
  · rintro ⟨c,hc⟩
    rw [hc, map_mul, twoResidue_two, zero_mul]
theorem twoResidue_surjective : Function.Surjective twoResidue :=
  ZMod.ringHom_surjective twoResidue
theorem twoLocal_unit_of_red_ne_zero {z : TwoLocal} (h : twoResidue z ≠ 0) : IsUnit z := by
  obtain ⟨⟨a,b⟩, rfl⟩ := IsLocalization.mk'_surjective twoPrime.primeCompl (S := TwoLocal) z
  apply (IsLocalization.AtPrime.isUnit_mk'_iff TwoLocal twoPrime a b).mpr
  apply (twoPrime_compl a).mpr
  intro ha
  apply h
  exact (IsLocalization.lift_mk'_spec res_units a 0 b).mpr (by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha)
end H2Bernoulli
end
end

/- Source module: BernoulliLocal. -/
section
noncomputable section
open Finset
namespace H2Bernoulli
theorem bernoulli_scaled_integral (n : ℕ) :
    ∃ b : TwoLocal, twoToRat b = 2 * _root_.bernoulli n := by
  induction n using Nat.strong_induction_on with
  | h n hi =>
    by_cases hn : n = 0
    · subst n
      exact ⟨2, by simp⟩
    have hterm : ∀ k ∈ range n, (2:ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ) ∈
        twoToRat.range := by
      intro k hk
      cases k with
      | zero => exact ⟨1, by simp⟩
      | succ k =>
        obtain ⟨b,hb⟩ := hi (k+1) (mem_range.mp hk)
        refine ⟨(2:TwoLocal)^k * b * ((n.choose (k+1) : ℕ) : TwoLocal), ?_⟩
        rw [map_mul, map_mul, map_pow, map_ofNat, map_natCast, hb, pow_succ]
        ring
    obtain ⟨t,ht⟩ := twoToRat.range.sum_mem hterm
    have hu : IsUnit (1 - (2 : TwoLocal)^n) := by
      apply twoLocal_unit_of_red_ne_zero
      simp [twoResidue_two, zero_pow hn]
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
    have hvr : (1-(2:ℚ)^n) * twoToRat v = 1 := by
      simpa only [map_mul, map_sub, map_one, map_pow, map_ofNat] using congrArg twoToRat hv
    refine ⟨v*t, ?_⟩
    rw [map_mul,ht,← scaledBernoulli_recurrence n, ← mul_assoc,
      mul_comm (twoToRat v) (1-(2:ℚ)^n), hvr, one_mul]
def bernoulliScaledLocal (n : ℕ) : TwoLocal := (bernoulli_scaled_integral n).choose
@[simp] theorem twoToRat_bernoulliScaledLocal (n : ℕ) :
    twoToRat (bernoulliScaledLocal n) = 2 * _root_.bernoulli n :=
  (bernoulli_scaled_integral n).choose_spec
@[simp] theorem bernoulliScaledLocal_zero : bernoulliScaledLocal 0 = 2 := by
  apply twoToRat_injective
  simp
@[simp] theorem bernoulliScaledLocal_one : bernoulliScaledLocal 1 = -1 := by
  apply twoToRat_injective
  norm_num [_root_.bernoulli_one]
def bernoulliWeightedLocal : ℕ → TwoLocal
  | 0 => 1
  | k+1 => 2^k * bernoulliScaledLocal (k+1)
@[simp] theorem twoToRat_bernoulliWeightedLocal (k : ℕ) :
    twoToRat (bernoulliWeightedLocal k) = (2:ℚ)^k * _root_.bernoulli k := by
  cases k with
  | zero => simp [bernoulliWeightedLocal]
  | succ k =>
    simp only [bernoulliWeightedLocal, map_mul, map_pow, map_ofNat, twoToRat_bernoulliScaledLocal,
      pow_succ]
    ring
@[simp] theorem twoResidue_bernoulliWeightedLocal_zero :
    twoResidue (bernoulliWeightedLocal 0) = 1 := by simp [bernoulliWeightedLocal]
@[simp] theorem twoResidue_bernoulliWeightedLocal_one :
    twoResidue (bernoulliWeightedLocal 1) = 1 := by
  simp [bernoulliWeightedLocal]
theorem twoResidue_bernoulliWeightedLocal_ge_two {k : ℕ} (hk : 2 ≤ k) :
    twoResidue (bernoulliWeightedLocal k) = 0 := by
  obtain ⟨l,rfl⟩ : ∃ l, k = l+2 := ⟨k-2, by omega⟩
  change twoResidue ((2:TwoLocal)^(l+1)*bernoulliScaledLocal (l+2)) = 0
  rw [map_mul,map_pow,twoResidue_two,zero_pow (by omega),zero_mul]
theorem bernoulliScaledLocal_recurrence (n : ℕ) :
    (1 - (2 : TwoLocal)^n) * bernoulliScaledLocal n =
      ∑ k ∈ range n, bernoulliWeightedLocal k * (n.choose k : TwoLocal) := by
  apply twoToRat_injective
  simp only [map_mul,map_sub,map_one,map_pow,map_ofNat,twoToRat_bernoulliScaledLocal,map_sum,
    twoToRat_bernoulliWeightedLocal,map_natCast]
  exact scaledBernoulli_recurrence n
theorem twoResidue_bernoulliScaledLocal (n : ℕ) (hn : 2 ≤ n) :
    twoResidue (bernoulliScaledLocal n) = 1 - (n : ZMod 2) := by
  have h := congrArg twoResidue (bernoulliScaledLocal_recurrence n)
  simp only [map_mul,map_sub,map_one,map_pow,twoResidue_two,map_sum,map_natCast,
    zero_pow (by omega : n ≠ 0),sub_zero,one_mul] at h
  rw [h, show range n = range (2+(n-2)) by congr 1; omega, sum_range_add]
  have hz : (∑ k ∈ range (n-2),
      twoResidue (bernoulliWeightedLocal (2+k)) * (n.choose (2+k) : ZMod 2)) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    rw [twoResidue_bernoulliWeightedLocal_ge_two (by omega), zero_mul]
  rw [hz,add_zero]
  simp [sum_range_succ, ZModModule.sub_eq_add, add_comm]
end H2Bernoulli
end
end

/- Source module: H1NegBernoulliVal. -/
section
namespace H1.NegFinite
open H2Bernoulli
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private theorem local_nat_le (z : TwoLocal) : 0 ≤ padicValRat 2 (twoToRat z) := by
  obtain ⟨⟨a,b⟩, rfl⟩ := IsLocalization.mk'_surjective twoPrime.primeCompl (S := TwoLocal) z
  have hb : ¬ (2:ℤ) ∣ (b : ℤ) := (twoPrime_compl b).mp b.property
  have hbn : (b : ℤ) ≠ 0 := by
    intro h
    apply hb
    rw [h]
    exact dvd_zero _
  have hbq : ((b:ℤ):ℚ) ≠ 0 := by exact_mod_cast hbn
  have hm : twoToRat (IsLocalization.mk' TwoLocal a b) =
      (a : ℚ) / ((b : ℤ) : ℚ) := by
    unfold twoToRat
    apply (IsLocalization.lift_mk'_spec _ a _ b).2
    change (a : ℚ) = ((b : ℤ) : ℚ) * ((a : ℚ) / ((b : ℤ) : ℚ))
    field_simp
  rw [hm]
  by_cases ha : a=0
  · simp [ha]
  · have haq : (a:ℚ)≠0 := by exact_mod_cast ha
    rw [padicValRat.div haq hbq, padicValRat.of_int, padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd hb]
    simp
private theorem local_unit_v (z : TwoLocal) (hz : IsUnit z) :
    padicValRat 2 (twoToRat z) = 0 := by
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hz
  have he : twoToRat z * twoToRat w = 1 := by
    simpa only [map_mul,map_one] using congrArg twoToRat hw
  have hne : twoToRat z * twoToRat w ≠ 0 := he.symm ▸ one_ne_zero
  obtain ⟨hzq, hwq⟩ := mul_ne_zero_iff.mp hne
  have hv := padicValRat.mul (p:=2) hzq hwq
  rw [he, padicValRat.one] at hv
  have hz0 := local_nat_le z
  have hw0 := local_nat_le w
  omega
private theorem two_val : padicValRat 2 (2:ℚ) = 1 := by
  simpa using (padicValRat.self (p:=2) (by decide))
theorem bernoulli_ratVal_lower (n : ℕ) : -1 ≤ padicValRat 2 (_root_.bernoulli n) := by
  by_cases h : _root_.bernoulli n=0
  · simp [h]
  · have hv := local_nat_le (bernoulliScaledLocal n)
    rw [twoToRat_bernoulliScaledLocal, padicValRat.mul (by norm_num : (2:ℚ) ≠ 0) h,
      two_val] at hv
    omega
theorem bernoulli_even_ratVal (n : ℕ) (hn : 2≤n) (he : Even n) :
    padicValRat 2 (_root_.bernoulli n) = -1 := by
  let z := bernoulliScaledLocal n
  have hn2 : 2 ∣ n := by
    rcases he with ⟨k,hk⟩
    exact ⟨k, by omega⟩
  have hcast : (n:ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).2 hn2
  have hr : twoResidue z ≠ 0 := by
    change twoResidue (bernoulliScaledLocal n) ≠ 0
    rw [twoResidue_bernoulliScaledLocal n hn,hcast,sub_zero]
    exact one_ne_zero
  have hu := twoLocal_unit_of_red_ne_zero hr
  have hq := (hu.map twoToRat).ne_zero
  have hv := local_unit_v z hu
  change padicValRat 2 (twoToRat (bernoulliScaledLocal n)) = 0 at hv
  change twoToRat (bernoulliScaledLocal n) ≠ 0 at hq
  rw [twoToRat_bernoulliScaledLocal] at hq hv
  rw [padicValRat.mul (by norm_num : (2:ℚ)≠0) (mul_ne_zero_iff.mp hq).2, two_val] at hv
  omega
theorem bernoulli_even_ne_via_local (n : ℕ) (hn : 2≤n) (he : Even n) :
    _root_.bernoulli n ≠ 0 := by
  intro hz
  have h := bernoulli_even_ratVal n hn he
  rw [hz, padicValRat.zero] at h
  omega
theorem choose_val_lower (K j : ℕ) (hj : 0<j) (hjK : j≤K) :
    padicValNat 2 K ≤ padicValNat 2 (K.choose j) + padicValNat 2 j := by
  have hK : K≠0 := by omega
  have hJ : j≠0 := hj.ne'
  have h1 : (K-1).choose (j-1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h2 : K.choose j ≠ 0 := (Nat.choose_pos hjK).ne'
  have he : K * (K-1).choose (j-1) = K.choose j * j := by
    have h := Nat.add_one_mul_choose_eq (K-1) (j-1)
    rwa [show K-1+1=K by omega, show j-1+1=j by omega] at h
  have hv := congrArg (padicValNat 2) he
  rw [padicValNat.mul hK h1, padicValNat.mul h2 hJ] at hv
  omega
theorem val2_lt_exponent_of_lt_twoPow (j t : ℕ) (hj : 0<j) (hjH : j<2^t) :
    padicValNat 2 j < t := by
  have h := Nat.le_of_dvd hj (pow_padicValNat_dvd (p:=2) (n:=j))
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (h.trans_lt hjH)
theorem val2_sub_eq_of_lt_twoPow {K j t : ℕ}
    (hj : 0<j) (hjH : j<2^t) (hHK : 2^t≤K) (hd : 2^t∣K) :
    padicValNat 2 (K-j) = padicValNat 2 j := by
  have hjK : j<K := hjH.trans_le hHK
  have hdiff : K-j ≠ 0 := by omega
  let s := padicValNat 2 j
  have hst : s<t := val2_lt_exponent_of_lt_twoPow j t hj hjH
  have hk1 : 2^(s+1)∣K := (pow_dvd_pow 2 (by omega : s+1≤t)).trans hd
  have hks : 2^s∣K := (pow_dvd_pow 2 (by omega : s≤t)).trans hd
  have hjv : 2^s∣j := pow_padicValNat_dvd
  have hLower : s≤padicValNat 2 (K-j) :=
    (padicValNat_dvd_iff_le hdiff).mp (Nat.dvd_sub hks hjv)
  have hUpper : ¬ (s+1≤padicValNat 2 (K-j)) := by
    intro ht'
    have hs := Nat.dvd_sub hk1 ((padicValNat_dvd_iff_le hdiff).mpr ht')
    rw [Nat.sub_sub_self hjK.le] at hs
    exact pow_succ_padicValNat_not_dvd (p:=2) hj.ne' hs
  change padicValNat 2 (K-j) = s
  omega
theorem choose_prefix_v2_zero (K t : ℕ) (hHK : 2^t≤K) (hd : 2^t∣K) :
    ∀ j<2^t, padicValNat 2 ((K-1).choose j) = 0 := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have ha := ih (by omega)
    have hv := val2_sub_eq_of_lt_twoPow (j:=j+1) (by omega) hj hHK hd
    have hK : j+1<K := hj.trans_le hHK
    have h₁ : (K-1).choose j ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have h₂ : (K-1).choose (j+1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have he := Nat.choose_succ_right_eq (K-1) j
    rw [show K-1-j = K-(j+1) by omega] at he
    have hvals := congrArg (padicValNat 2) he
    rw [padicValNat.mul h₂ (by omega : j+1≠0),
      padicValNat.mul h₁ (by omega : K-(j+1)≠0), ha, hv] at hvals
    omega
private theorem two_not_dvd_odd {d : ℕ} (hd : Odd d) : ¬2∣d := by
  rcases hd with ⟨k,hk⟩
  intro hv
  obtain ⟨j,hj⟩ := hv
  omega
theorem v2_twoPow_mul_odd (t d : ℕ) (hd : Odd d) :
    padicValNat 2 (2^t*d) = t := by
  have hdn : d≠0 := by rcases hd with ⟨k,hk⟩; omega
  rw [padicValNat.mul (pow_ne_zero _ (by decide)) hdn,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (two_not_dvd_odd hd), add_zero]
theorem choose_at_twoPow_v2_zero (t d : ℕ) (hd : Odd d) :
    padicValNat 2 ((2^t*d).choose (2^t)) = 0 := by
  let H := 2^t
  let K := H*d
  have hp : 0<H := Nat.pow_pos (by decide)
  have hpK : H≤K := by
    have hdn : 1≤d := by rcases hd with ⟨k,hk⟩; omega
    exact (Nat.mul_one H).symm.le.trans (Nat.mul_le_mul_left H hdn)
  have hpre := choose_prefix_v2_zero K t hpK (show H∣K from ⟨d,rfl⟩)
      (H-1) (by omega)
  have he : K * (K-1).choose (H-1) = K.choose H * H := by
    have h := Nat.add_one_mul_choose_eq (K-1) (H-1)
    rwa [show K-1+1=K by omega, show H-1+1=H by omega] at h
  have hv := congrArg (padicValNat 2) he
  have hcpre : (K-1).choose (H-1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hch : K.choose H ≠ 0 := (Nat.choose_pos hpK).ne'
  rw [padicValNat.mul (by omega : K≠0) hcpre,
    padicValNat.mul hch hp.ne', hpre,
    show padicValNat 2 K=t from v2_twoPow_mul_odd t d hd,
    show padicValNat 2 H=t from padicValNat.prime_pow t] at hv
  change padicValNat 2 (K.choose H)=0
  omega
end H1.NegFinite
end

/- Source module: H1NegCore. -/
section
namespace H1.NegFinite
open Polynomial
abbrev F := ZMod 1009
noncomputable def poly : List F → Polynomial F
  | [] => 0
  | a :: as => C a + X * poly as
def addVec : List F → List F → List F
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a+b) :: addVec as bs
def scaleVec (a : F) (bs : List F) : List F := bs.map (a * ·)
def mulVec : List F → List F → List F
  | [], _ => []
  | a :: as, bs => addVec (scaleVec a bs) (0 :: mulVec as bs)
theorem poly_addVec (as bs : List F) :
    poly (addVec as bs) = poly as + poly bs := by
  induction as generalizing bs with
  | nil => simp [poly, addVec]
  | cons a as ih =>
    cases bs with
    | nil => simp [poly, addVec]
    | cons b bs =>
      simp only [poly, addVec, ih, map_add, mul_add]
      ring
theorem poly_scaleVec (a : F) (bs : List F) :
    poly (scaleVec a bs) = C a * poly bs := by
  induction bs with
  | nil => simp [poly, scaleVec]
  | cons b bs ih =>
    change C (a*b) + X * poly (scaleVec a bs) = C a * (C b + X * poly bs)
    rw [ih, map_mul]
    ring
theorem poly_mulVec (as bs : List F) :
    poly (mulVec as bs) = poly as * poly bs := by
  induction as with
  | nil => simp [poly, mulVec]
  | cons a as ih =>
    simp only [poly, mulVec, poly_addVec, poly_scaleVec, ih, map_zero, zero_add]
    ring
theorem poly_zeroVec (k : ℕ) : poly (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [poly, List.replicate_succ, ih]
theorem bezout (as bs us vs : List F) (k : ℕ)
    (h : addVec (mulVec us as) (mulVec vs bs) = 1 :: List.replicate k 0) :
    IsCoprime (poly as) (poly bs) := by
  refine ⟨poly us, poly vs, ?_⟩
  have hv := congrArg poly h
  simpa [poly_addVec, poly_mulVec, poly, poly_zeroVec] using hv
def base : List F := [0,0,1,-2,1]
theorem poly_base : poly base = (X : Polynomial F)^2 * (X-1)^2 := by
  simp [base, poly, map_ofNat]
  ring
def tableAt (tab : Array ℕ) (k : ℕ) : F := (tab[k]?.getD 0 : F)
def polyVec (tab : Array ℕ) (k : ℕ) : List F :=
  (List.range (k+1)).map (fun i =>
    if i=0 then 0 else (Nat.fast_choose k i : F) * tableAt tab (k-i))
noncomputable def model (tab : Array ℕ) (k : ℕ) : Polynomial F := poly (polyVec tab k)
def sumSmall (n : ℕ) (f : ℕ → F) : F :=
  match n with
  | 0 => 0
  | m+1 => sumSmall m f + f m
def recur (tab : Array ℕ) (n : ℕ) : Prop :=
  sumSmall (n+1) (fun i => (Nat.fast_choose (n+1) i : F) * tableAt tab i) = 0
instance (tab : Array ℕ) (n : ℕ) : Decidable (recur tab n) := by
  unfold recur
  infer_instance
end H1.NegFinite
end

/- Source module: H1NegSemantic. -/
section
namespace H1.NegFinite
open Polynomial
private instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
theorem sumSmall_congr (n : ℕ) {a b : ℕ → F}
    (h : ∀ i < n, a i = b i) :
    sumSmall n a = sumSmall n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumSmall n a + a n = sumSmall n b + b n
    rw [ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]
def bernRecur (a : ℕ → F) (n : ℕ) : Prop :=
  sumSmall (n+1) (fun i => (Nat.fast_choose (n+1) i : F) * a i) = 0
theorem table_recur_iff (tab : Array ℕ) (n : ℕ) :
    recur tab n ↔ bernRecur (tableAt tab) n := Iff.rfl
theorem bern_recur_unique {a b : ℕ → F}
    (a0 : a 0 = 1) (b0 : b 0 = 1)
    (ha : ∀ n, 0<n → n≤420 → bernRecur a n)
    (hb : ∀ n, 0<n → n≤420 → bernRecur b n) :
    ∀ n, n≤420 → a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hz : n=0
    · subst n
      exact a0.trans b0.symm
    have hp : 0<n := Nat.pos_of_ne_zero hz
    have hA := ha n hp hn
    have hB := hb n hp hn
    change sumSmall n (fun i => (Nat.fast_choose (n+1) i : F) * a i) +
        (Nat.fast_choose (n+1) n : F) * a n = 0 at hA
    change sumSmall n (fun i => (Nat.fast_choose (n+1) i : F) * b i) +
        (Nat.fast_choose (n+1) n : F) * b n = 0 at hB
    have eqsum :
        sumSmall n (fun i => (Nat.fast_choose (n+1) i : F) * a i) =
        sumSmall n (fun i => (Nat.fast_choose (n+1) i : F) * b i) := by
      apply sumSmall_congr n
      intro i hi
      rw [ih i hi (by omega)]
    rw [eqsum] at hA
    have hx := add_left_cancel (hA.trans hB.symm)
    rw [← Nat.choose_eq_fast_choose, Nat.choose_succ_self_right] at hx
    apply mul_left_cancel₀ _ hx
    intro he
    have hd : 1009 ∣ n+1 := (ZMod.natCast_eq_zero_iff (n+1) 1009).mp he
    have hlarge := Nat.le_of_dvd (show 0<n+1 by omega) hd
    omega
noncomputable def fromBernResidues (a : ℕ → F) (k : ℕ) : Polynomial F :=
  poly ((List.range (k+1)).map (fun i =>
    if i=0 then 0 else (k.choose i : F) * a (k-i)))
theorem fromBernResidues_eq_model {tab : Array ℕ} {a : ℕ → F}
    (h0 : tableAt tab 0 = 1) (a0 : a 0 = 1)
    (ht : ∀ n, 0<n → n≤420 → recur tab n)
    (ha : ∀ n, 0<n → n≤420 → bernRecur a n)
    (k : ℕ) (hk : k≤420) :
    fromBernResidues a k = model tab k := by
  have H := bern_recur_unique a0 h0 ha
    (fun n hn hn' => (table_recur_iff tab n).mp (ht n hn hn'))
  unfold fromBernResidues model polyVec
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [← Nat.choose_eq_fast_choose, H (k-i) (by omega)]
end H1.NegFinite
end

/- Source module: H1NegActual. -/
section
noncomputable section
open Finset
namespace H1.NegFinite
theorem prime1009 : Nat.Prime 1009 := by decide +kernel
private instance : Fact (Nat.Prime 1009) := ⟨prime1009⟩
def primeIdeal : Ideal ℤ := Ideal.span ({(1009:ℤ)} : Set ℤ)
instance : primeIdeal.IsPrime := by
  unfold primeIdeal
  exact (Ideal.span_singleton_prime (by norm_num : (1009 : ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp prime1009)
abbrev Local1009 := Localization.AtPrime primeIdeal
theorem primeCompl_iff (z : ℤ) : z ∈ primeIdeal.primeCompl ↔ ¬ (1009 : ℤ) ∣ z := by
  rw [Ideal.mem_primeCompl_iff, primeIdeal, Ideal.mem_span_singleton]
private theorem rat_units (s : primeIdeal.primeCompl) :
    IsUnit (Int.castRingHom ℚ s) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  apply (primeCompl_iff s).mp s.property
  change ((s : ℤ) : ℚ) = 0 at h
  have hz : (s : ℤ) = 0 := by exact_mod_cast h
  rw [hz]
  exact dvd_zero _
private theorem res_units (s : primeIdeal.primeCompl) :
    IsUnit (Int.castRingHom F s) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  exact (primeCompl_iff s).mp s.property ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
def toRat1009 : Local1009 →+* ℚ :=
  IsLocalization.lift (M := primeIdeal.primeCompl) rat_units
def residue1009 : Local1009 →+* F :=
  IsLocalization.lift (M := primeIdeal.primeCompl) res_units
instance : Algebra Local1009 ℚ := toRat1009.toAlgebra
instance localScalarTower :
    @IsScalarTower ℤ Local1009 ℚ
      (Algebra.toSMul (R := ℤ) (A := Local1009))
      (Algebra.toSMul (R := Local1009) (A := ℚ))
      (Algebra.toSMul (R := ℤ) (A := ℚ)) :=
  IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq rat_units x).symm
instance : IsFractionRing Local1009 ℚ :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization primeIdeal.primeCompl Local1009 ℚ
theorem toRat1009_injective : Function.Injective toRat1009 :=
  IsFractionRing.injective Local1009 ℚ
instance : IsDiscreteValuationRing Local1009 :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (P := primeIdeal)
    (by exact Ideal.span_singleton_eq_bot.not.mpr (by norm_num : (1009:ℤ) ≠ 0)) Local1009
theorem local_unit_of_res_ne_zero {z : Local1009} (h : residue1009 z ≠ 0) : IsUnit z := by
  obtain ⟨⟨a,b⟩, rfl⟩ := IsLocalization.mk'_surjective primeIdeal.primeCompl (S := Local1009) z
  apply (IsLocalization.AtPrime.isUnit_mk'_iff Local1009 primeIdeal a b).mpr
  apply (primeCompl_iff a).mpr
  intro ha
  apply h
  exact (IsLocalization.lift_mk'_spec res_units a 0 b).mpr (by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha)
theorem smallNat_unit {n : ℕ} (hn : 0<n) (hp : n<1009) : IsUnit (n : Local1009) := by
  apply local_unit_of_res_ne_zero
  rw [map_natCast]
  intro h
  have hd : 1009 ∣ n := (ZMod.natCast_eq_zero_iff n 1009).mp h
  have hs := Nat.le_of_dvd hn hd
  omega
theorem bernoulli_local1009 (n : ℕ) (hn : n≤420) :
    ∃ z : Local1009, toRat1009 z = _root_.bernoulli n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n=0
    · subst n
      exact ⟨1, by simp⟩
    have ht : ∀ i ∈ range n, ((n+1).choose i : ℚ) * _root_.bernoulli i ∈
        toRat1009.range := by
      intro i hi
      have hi' : i < n := mem_range.mp hi
      obtain ⟨z,hz'⟩ := ih i hi' (by omega)
      exact ⟨((n+1).choose i : Local1009) * z, by simp [hz']⟩
    obtain ⟨w,hw⟩ := toRat1009.range.sum_mem ht
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp
      (smallNat_unit (n:=n+1) (by omega) (by omega))
    have hvr : ((n+1 : ℕ) : ℚ) * toRat1009 v = 1 := by
      simpa only [map_mul, map_natCast, map_one] using congrArg toRat1009 hv
    have hr := _root_.sum_bernoulli (n+1)
    rw [if_neg (by omega : n+1≠1), sum_range_succ, Nat.choose_succ_self_right] at hr
    have hsum :
        (∑ i ∈ range n, ((n+1).choose i : ℚ) * _root_.bernoulli i) =
          -(((n+1 : ℕ) : ℚ) * _root_.bernoulli n) := by
      linear_combination hr
    refine ⟨-(v*w), ?_⟩
    rw [map_neg,map_mul,hw,hsum,mul_neg,neg_neg,← mul_assoc,
      mul_comm (toRat1009 v) ((n+1 : ℕ) : ℚ),hvr,one_mul]
def BLocal (n : ℕ) : Local1009 :=
  if h : n ≤ 420 then (bernoulli_local1009 n h).choose else 0
theorem BLocal_rat (n : ℕ) (hn : n≤420) :
    toRat1009 (BLocal n) = _root_.bernoulli n := by
  rw [BLocal, dif_pos hn]
  exact (bernoulli_local1009 n hn).choose_spec
def bernResidue1009 (n : ℕ) : F := residue1009 (BLocal n)
theorem bernResidue_zero : bernResidue1009 0 = 1 := by
  have h : BLocal 0 = 1 := by
    apply toRat1009_injective
    rw [BLocal_rat 0 (by decide),_root_.bernoulli_zero,map_one]
  simp [bernResidue1009,h]
theorem bernLocal_recur (n : ℕ) (h0 : 0<n) (hn : n≤420) :
    (∑ i ∈ range (n+1), ((n+1).choose i : Local1009) * BLocal i) = 0 := by
  apply toRat1009_injective
  rw [map_sum,map_zero]
  have h1 :
      (∑ i ∈ range (n+1), toRat1009 (((n+1).choose i : Local1009) * BLocal i)) =
        ∑ i ∈ range (n+1), ((n+1).choose i : ℚ) * _root_.bernoulli i := by
    apply sum_congr rfl
    intro i hi
    rw [map_mul,map_natCast,BLocal_rat i (by have := mem_range.mp hi; omega)]
  rw [h1,_root_.sum_bernoulli]
  exact if_neg (by omega)
private theorem sumSmall_eq_range (n : ℕ) (f : ℕ → F) :
    sumSmall n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumSmall]
  | succ n ih => rw [sumSmall, sum_range_succ, ih]
theorem bernResidue_recur (n : ℕ) (h0 : 0<n) (hn : n≤420) :
    bernRecur bernResidue1009 n := by
  unfold bernRecur
  rw [sumSmall_eq_range]
  simpa only [map_sum,map_mul,map_natCast,map_zero,bernResidue1009,
    ← Nat.choose_eq_fast_choose] using congrArg residue1009 (bernLocal_recur n h0 hn)
end H1.NegFinite
end
end

/- Source module: H1NegCases. -/
section
namespace H1.NegFinite
open Polynomial
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def bernTable : Array ℕ := #[1,504,841,0,639,0,985,0,639,0,474,0,162,0,842,0,810,0,562,0,752,0,
 628,0,356,0,641,0,729,0,915,0,388,0,502,0,719,0,616,0,292,0,160,0,
 45,0,437,0,628,0,985,0,158,0,620,0,522,0,468,0,844,0,277,0,102,0,
 83,0,627,0,984,0,301,0,652,0,259,0,167,0,914,0,222,0,100,0,400,0,
 113,0,853,0,775,0,758,0,178,0,715,0,141,0,584,0,167,0,984,0,887,0,
 335,0,210,0,892,0,694,0,49,0,2,0,766,0,963,0,727,0,775,0,185,0,
 796,0,960,0,590,0,406,0,571,0,375,0,805,0,558,0,419,0,658,0,889,0,
 641,0,296,0,100,0,581,0,221,0,286,0,209,0,804,0,310,0,991,0,767,0,
 200,0,903,0,407,0,286,0,112,0,515,0,304,0,671,0,439,0,573,0,399,0,
 464,0,106,0,903,0,426,0,556,0,99,0,176,0,783,0,82,0,618,0,158,0,
 487,0,319,0,785,0,914,0,447,0,296,0,77,0,37,0,488,0,15,0,15,0,
 319,0,893,0,109,0,606,0,669,0,115,0,514,0,725,0,975,0,559,0,319,0,
 26,0,757,0,395,0,593,0,875,0,646,0,583,0,163,0,301,0,608,0,742,0,
 890,0,790,0,764,0,380,0,590,0,192,0,263,0,803,0,990,0,433,0,892,0,
 235,0,879,0,278,0,801,0,976,0,465,0,920,0,937,0,905,0,305,0,180,0,
 753,0,327,0,619,0,282,0,791,0,808,0,491,0,965,0,45,0,884,0,933,0,
 619,0,137,0,883,0,483,0,293,0,110,0,782,0,891,0,393,0,82,0,1008,0,
 589,0,79,0,239,0,748,0,942,0,694,0,590,0,551,0,833,0,742,0,154,0,
 425,0,107,0,776,0,796,0,199,0,599,0,989,0,786,0,110,0,95,0,680,0,
 871,0,344]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q10 : List F := [503,1006,505,4,505,1006,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_10 : model bernTable 10 = poly base * poly q10 := by
  have h : polyVec bernTable 10 = mulVec base q10 := by decide +kernel
  change poly (polyVec bernTable 10) = poly base * poly q10
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q14 : List F := [616,223,74,934,584,234,460,686,845,1004,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_14 : model bernTable 14 = poly base * poly q14 := by
  have h : polyVec bernTable 14 = mulVec base q14 := by decide +kernel
  change poly (polyVec bernTable 14) = poly base * poly q14
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q18 : List F := [832,655,12,378,283,188,381,574,721,868,448,28,515,1002,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_18 : model bernTable 18 = poly base * poly q18 := by
  have h : polyVec bernTable 18 = mulVec base q18 := by decide +kernel
  change poly (polyVec bernTable 18) = poly base * poly q18
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q20 : List F := [835,661,936,202,292,382,587,792,195,607,856,96,403,710,351,1001,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_20 : model bernTable 20 = poly base * poly q20 := by
  have h : polyVec bernTable 20 = mulVec base q20 := by decide +kernel
  change poly (polyVec bernTable 20) = poly base * poly q20
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q28 : List F := [138,276,498,720,315,919,451,992,717,442,292,142,227,312,422,532,952,363,602,841,969,88,38,997,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_28 : model bernTable 28 = poly base * poly q28 := by
  have h : polyVec bernTable 28 = mulVec base q28 := by decide +kernel
  change poly (polyVec bernTable 28) = poly base * poly q28
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q34 : List F := [733,457,726,995,61,136,113,90,837,575,268,970,545,120,275,430,157,893,826,759,298,846,730,614,893,163,656,140,567,994,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_34 : model bernTable 34 = poly base * poly q34 := by
  have h : polyVec bernTable 34 = mulVec base q34 := by decide +kernel
  change poly (polyVec bernTable 34) = poly base * poly q34
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q36 : List F := [443,886,601,316,723,121,199,277,1001,716,718,720,100,489,763,28,969,901,1007,104,38,981,235,498,576,654,45,445,807,160,72,993,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_36 : model bernTable 36 = poly base * poly q36 := by
  have h : polyVec bernTable 36 = mulVec base q36 := by decide +kernel
  change poly (polyVec bernTable 36) = poly base * poly q36
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q44 : List F := [10,20,757,485,944,394,113,841,923,1005,887,769,705,641,881,112,615,109,225,341,207,73,
 584,86,146,206,828,441,107,782,895,1008,101,203,683,154,540,926,453,989,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_44 : model bernTable 44 = poly base * poly q44 := by
  have h : polyVec bernTable 44 = mulVec base q44 := by decide +kernel
  change poly (polyVec bernTable 44) = poly base * poly q44
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q46 : List F := [161,322,190,58,648,229,705,172,781,381,124,876,706,536,75,623,794,965,471,986,645,304,
 539,774,657,540,77,623,349,75,1004,924,255,595,989,374,83,801,36,280,634,988,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_46 : model bernTable 46 = poly base * poly q46 := by
  have h : polyVec bernTable 46 = mulVec base q46 := by decide +kernel
  change poly (polyVec bernTable 46) = poly base * poly q46
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q50 : List F := [442,884,730,576,595,614,258,911,956,1001,995,989,896,803,643,483,243,3,366,729,737,745,
 114,492,534,576,189,811,645,479,582,685,298,920,382,853,259,674,959,235,189,143,72,1,
 998,986,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_50 : model bernTable 50 = poly base * poly q50 := by
  have h : polyVec bernTable 50 = mulVec base q50 := by decide +kernel
  change poly (polyVec bernTable 50) = poly base * poly q50
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q60 : List F := [980,951,917,883,488,93,525,957,86,224,681,129,868,598,220,851,275,708,508,308,796,275,
 676,68,941,805,147,498,600,702,671,640,870,91,226,361,516,671,578,485,983,472,35,607,
 778,949,460,980,748,516,161,815,155,504,238,981,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_60 : model bernTable 60 = poly base * poly q60 := by
  have h : polyVec bernTable 60 = mulVec base q60 := by decide +kernel
  change poly (polyVec bernTable 60) = poly base * poly q60
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q66 : List F := [846,683,229,784,385,995,248,510,764,9,40,71,632,184,775,357,552,747,459,171,225,279,
 538,797,496,195,408,621,598,575,361,147,517,887,88,298,733,159,194,229,594,959,850,741,
 385,29,996,954,404,863,583,303,313,323,1,688,667,646,633,620,799,978,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_66 : model bernTable 66 = poly base * poly q66 := by
  have h : polyVec bernTable 66 = mulVec base q66 := by decide +kernel
  change poly (polyVec bernTable 66) = poly base * poly q66
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q76 : List F := [631,253,780,298,832,357,329,301,867,424,559,694,521,348,132,925,798,671,387,103,983,854,
 694,534,219,913,273,642,708,774,875,976,590,204,116,28,542,47,113,179,899,610,847,75,
 47,19,303,587,176,774,638,502,523,544,795,37,908,770,201,641,917,184,369,554,387,220,
 412,604,722,840,402,973,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_76 : model bernTable 76 = poly base * poly q76 := by
  have h : polyVec bernTable 76 = mulVec base q76 := by decide +kernel
  change poly (polyVec bernTable 76) = poly base * poly q76
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q82 : List F := [322,644,594,544,135,735,35,344,180,16,941,857,848,839,693,547,630,713,609,505,116,736,
 510,284,301,318,815,303,586,869,398,936,556,176,238,300,686,63,387,711,266,830,986,133,
 880,618,779,940,510,80,748,407,370,333,577,821,111,410,693,976,398,829,939,40,442,844,
 526,208,986,755,644,533,485,437,208,988,979,970,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_82 : model bernTable 82 = poly base * poly q82 := by
  have h : polyVec bernTable 82 = mulVec base q82 := by decide +kernel
  change poly (polyVec bernTable 82) = poly base * poly q82
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q92 : List F := [816,623,638,653,322,1000,819,638,423,208,352,496,292,88,375,662,123,593,618,643,535,427,
 598,769,116,472,723,974,540,106,518,930,585,240,974,699,750,801,742,683,291,908,767,626,
 920,205,88,980,56,141,623,96,635,165,553,941,47,162,379,596,408,220,617,5,299,593,
 104,624,5,395,699,1003,985,967,338,718,437,156,771,377,374,371,822,264,90,925,945,965,
 1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_92 : model bernTable 92 = poly base * poly q92 := by
  have h : polyVec bernTable 92 = mulVec base q92 := by decide +kernel
  change poly (polyVec bernTable 92) = poly base * poly q92
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q98 : List F := [492,984,542,100,906,703,777,851,1003,146,945,735,222,718,34,359,199,39,120,201,966,722,
 76,439,479,519,776,24,491,958,193,437,241,45,457,869,777,685,920,146,792,429,352,275,
 398,521,789,48,726,395,234,73,600,118,655,183,122,61,469,877,164,460,747,25,935,836,
 720,604,295,995,387,788,530,272,757,233,474,715,214,722,497,272,664,47,585,114,372,630,
 937,235,670,96,529,962,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_98 : model bernTable 98 = poly base * poly q98 := by
  have h : polyVec bernTable 98 = mulVec base q98 := by decide +kernel
  change poly (polyVec bernTable 98) = poly base * poly q98
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q108 : List F := [846,683,511,339,515,691,609,527,304,81,762,434,458,482,996,501,656,811,587,363,235,107,
 911,706,129,561,732,903,286,678,775,872,806,740,371,2,417,832,576,320,221,122,694,257,
 405,553,700,847,314,790,219,657,328,1008,826,644,471,298,86,883,268,662,254,855,932,0,
 685,361,536,711,360,9,37,65,999,924,205,495,653,811,713,615,929,234,618,1002,605,208,
 160,112,153,194,429,664,486,308,172,36,255,474,112,759,858,957,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_108 : model bernTable 108 = poly base * poly q108 := by
  have h : polyVec bernTable 108 = mulVec base q108 := by decide +kernel
  change poly (polyVec bernTable 108) = poly base * poly q108
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q110 : List F := [135,270,158,46,373,700,582,464,617,770,728,686,324,971,705,439,294,149,227,305,589,873,
 961,40,291,542,787,23,707,382,582,782,540,298,611,924,773,622,391,160,241,322,518,714,
 668,622,269,925,633,341,131,930,118,315,373,431,991,542,799,47,413,779,860,941,902,863,
 1005,138,609,71,883,686,270,863,237,620,960,291,67,852,881,910,97,293,476,659,76,502,
 60,627,41,464,537,610,303,1005,929,853,357,870,224,587,35,492,724,956,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_110 : model bernTable 110 = poly base * poly q110 := by
  have h : polyVec bernTable 110 = mulVec base q110 := by decide +kernel
  change poly (polyVec bernTable 110) = poly base * poly q110
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q114 : List F := [550,91,835,570,509,448,86,733,838,943,552,161,852,534,646,758,905,43,502,961,203,454,
 732,1,621,232,634,27,348,669,691,713,66,428,36,653,866,70,757,435,670,905,680,455,
 108,770,295,829,972,106,922,729,254,788,686,584,704,824,536,248,628,1008,471,943,872,801,
 859,917,794,671,177,692,336,989,163,346,636,926,747,568,530,492,66,649,981,304,308,312,
 332,352,706,51,632,204,374,544,806,59,485,911,688,465,631,797,746,695,833,971,458,954,
 1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_114 : model bernTable 114 = poly base * poly q114 := by
  have h : polyVec bernTable 114 = mulVec base q114 := by decide +kernel
  change poly (polyVec bernTable 114) = poly base * poly q114
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q124 : List F := [415,830,383,945,521,97,765,424,940,447,580,713,780,847,276,714,277,849,849,849,75,310,
 281,252,829,397,466,535,653,771,471,171,667,154,91,28,210,392,384,376,314,252,873,485,
 343,201,856,502,913,315,775,226,138,50,568,77,578,70,202,334,804,265,590,915,512,109,
 225,341,325,309,131,962,403,853,937,12,347,682,959,227,356,485,261,37,493,949,393,846,
 859,872,319,775,775,775,259,752,315,887,84,290,493,696,444,192,439,686,769,852,236,629,
 986,334,660,986,913,840,591,342,141,949,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_124 : model bernTable 124 = poly base * poly q124 := by
  have h : polyVec bernTable 124 = mulVec base q124 := by decide +kernel
  change poly (polyVec bernTable 124) = poly base * poly q124
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q140 : List F := [145,290,94,907,613,319,161,3,900,788,52,325,989,644,623,602,309,16,420,824,698,572,
 821,61,574,78,80,82,692,293,14,744,528,312,798,275,311,347,585,823,258,702,284,875,
 952,20,228,436,387,338,909,471,912,344,110,885,798,711,764,817,945,64,174,284,537,790,
 935,71,76,81,746,402,867,323,516,709,392,75,426,777,238,708,177,655,427,199,195,191,
 846,492,209,935,156,386,160,943,1003,54,976,889,742,595,244,902,860,818,47,285,0,724,
 784,844,596,348,493,638,415,192,710,219,137,55,585,106,957,799,64,338,179,20,462,904,
 289,683,812,941,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_140 : model bernTable 140 = poly base * poly q140 := by
  have h : polyVec bernTable 140 = mulVec base q140 := by decide +kernel
  change poly (polyVec bernTable 140) = poly base * poly q140
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q146 : List F := [929,849,41,242,823,395,985,566,275,993,946,899,195,500,909,309,352,395,433,471,368,265,
 174,83,463,843,911,979,354,738,415,92,766,431,993,546,240,943,135,336,23,719,783,847,
 610,373,697,12,537,53,326,599,1007,406,600,794,370,955,137,328,728,119,475,831,805,779,
 117,464,472,480,377,274,502,730,644,558,658,758,512,266,627,988,142,305,908,502,626,750,
 193,645,196,756,944,123,590,48,511,974,132,299,984,660,774,888,771,654,404,154,769,375,
 846,308,752,187,626,56,404,752,201,659,788,917,602,287,658,20,468,916,674,432,826,211,
 66,930,344,767,307,856,403,959,444,938,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_146 : model bernTable 146 = poly base * poly q146 := by
  have h : polyVec bernTable 146 = mulVec base q146 := by decide +kernel
  change poly (polyVec bernTable 146) = poly base * poly q146
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q156 : List F := [570,131,25,928,22,125,490,855,304,762,965,159,209,259,802,336,913,481,907,324,911,489,
 717,945,877,809,830,851,635,419,143,876,787,698,986,265,288,311,672,24,37,50,883,707,
 554,401,150,908,248,597,680,763,413,63,601,130,901,663,263,872,5,147,654,152,716,271,
 224,177,698,210,878,537,793,40,376,712,482,252,866,471,684,897,715,533,820,98,370,642,
 515,388,283,178,311,444,217,999,154,318,399,480,979,469,668,867,633,399,686,973,28,92,
 620,139,315,491,879,258,774,281,618,955,287,628,159,699,151,612,136,669,580,491,642,793,
 322,860,5,159,539,919,332,754,332,919,195,480,844,199,676,144,963,773,853,933,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_156 : model bernTable 156 = poly base * poly q156 := by
  have h : polyVec bernTable 156 = mulVec base q156 := by decide +kernel
  change poly (polyVec bernTable 156) = poly base * poly q156
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q164 : List F := [543,77,490,903,773,643,170,706,766,826,993,151,393,635,701,767,531,295,852,400,484,568,
 564,560,290,20,346,672,351,30,499,968,707,446,978,501,236,980,719,458,52,655,728,801,
 644,487,16,554,296,38,715,383,5,636,53,479,936,384,468,552,307,62,473,884,964,35,
 225,415,196,986,584,182,678,165,837,500,443,386,394,402,521,640,445,250,71,901,545,189,
 685,172,580,988,495,2,486,970,233,505,951,388,189,999,371,752,28,313,615,917,411,914,
 631,348,652,956,467,987,403,828,427,26,962,889,659,429,795,152,716,271,354,437,251,65,
 697,320,139,967,540,113,57,1,474,947,495,43,332,621,878,126,893,651,315,988,629,270,
 592,914,882,850,385,929,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_164 : model bernTable 164 = poly base * poly q164 := by
  have h : polyVec bernTable 164 = mulVec base q164 := by decide +kernel
  change poly (polyVec bernTable 164) = poly base * poly q164
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q172 : List F := [198,396,993,581,283,994,601,208,800,383,787,182,541,900,982,55,374,693,965,228,331,434,
 338,242,565,888,408,937,526,115,350,585,674,763,15,276,538,800,631,462,871,271,891,502,
 597,692,656,620,801,982,963,944,117,299,692,76,282,488,599,710,524,338,882,417,483,549,
 826,94,782,461,805,140,479,818,975,123,7,900,38,185,394,603,776,949,48,156,250,344,
 505,666,619,572,578,584,790,996,259,531,727,923,609,295,24,762,625,488,882,267,57,856,
 72,297,261,225,906,578,940,293,999,696,539,382,478,574,13,461,752,34,634,225,170,115,
 624,124,976,819,730,641,141,650,278,915,252,598,740,882,997,103,483,863,394,934,964,994,
 191,397,325,253,139,25,832,630,311,1001,302,612,264,925,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_172 : model bernTable 172 = poly base * poly q172 := by
  have h : polyVec bernTable 172 = mulVec base q172 := by decide +kernel
  change poly (polyVec bernTable 172) = poly base * poly q172
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q188 : List F := [931,853,291,738,979,211,291,371,134,906,598,290,317,344,266,188,810,423,264,105,714,314,
 434,554,193,841,33,234,274,314,239,164,898,623,620,617,441,265,494,723,434,145,245,345,
 152,968,198,437,210,992,82,181,136,91,831,562,169,785,734,683,721,759,599,439,948,448,
 672,896,349,811,644,477,359,241,214,187,63,948,418,897,490,83,14,954,997,31,128,225,
 398,571,434,297,871,436,828,211,458,705,845,985,248,520,505,490,755,11,423,835,27,228,
 104,989,109,238,116,1003,183,372,510,648,844,31,8,994,880,766,117,477,976,466,306,146,
 902,649,668,687,321,964,103,251,593,935,108,290,45,809,774,739,907,66,555,35,402,769,
 808,847,775,703,348,1002,617,232,586,940,5,79,50,21,903,776,329,891,154,426,25,633,
 374,115,461,807,1008,200,54,917,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_188 : model bernTable 188 = poly base * poly q188 := by
  have h : polyVec bernTable 188 = mulVec base q188 := by decide +kernel
  change poly (polyVec bernTable 188) = poly base * poly q188
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q204 : List F := [748,487,949,402,728,45,637,220,922,615,679,743,293,852,561,270,985,691,367,43,272,501,
 302,103,821,530,689,848,136,433,259,85,217,349,175,1,552,94,619,135,418,701,7,322,
 535,748,472,196,592,988,422,865,633,401,869,328,699,61,982,894,792,690,572,454,993,523,
 506,489,224,968,356,753,782,811,227,652,662,672,164,665,410,155,969,774,846,918,468,18,
 934,841,228,624,763,902,241,589,30,480,84,697,361,25,890,746,510,274,312,350,692,25,
 514,1003,959,915,597,279,102,934,730,526,340,154,653,143,784,416,153,899,888,877,480,83,
 239,395,846,288,1,723,108,502,326,150,864,569,95,630,768,906,684,462,464,466,117,777,
 195,622,462,302,695,79,137,195,43,900,442,993,299,614,64,523,372,221,724,218,91,973,
 222,480,676,872,229,595,183,780,784,788,824,860,45,239,147,55,297,539,198,866,706,546,
 223,909,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_204 : model bernTable 204 = poly base * poly q204 := by
  have h : polyVec bernTable 204 = mulVec base q204 := by decide +kernel
  change poly (polyVec bernTable 204) = poly base * poly q204
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q220 : List F := [272,544,252,969,603,237,346,455,570,685,724,763,648,533,269,5,233,461,843,216,3,799,
 949,90,580,61,527,993,935,877,438,1008,545,82,940,789,631,473,245,17,154,291,699,98,
 88,78,527,976,771,566,343,120,789,449,707,965,88,220,753,277,16,764,471,178,434,690,
 863,27,985,934,7,89,573,48,46,44,290,536,807,69,708,338,879,411,604,797,548,299,
 88,886,929,972,810,648,693,738,335,941,260,588,566,544,341,138,824,501,831,152,424,696,
 752,808,709,610,245,889,821,753,257,770,878,986,293,609,374,139,158,177,693,200,671,133,
 459,785,188,600,746,892,714,536,942,339,264,189,996,794,348,911,817,723,987,242,862,473,
 782,82,28,983,440,906,571,236,809,373,961,540,251,971,980,989,119,258,418,578,17,465,
 838,202,914,617,693,769,902,26,453,880,834,788,853,918,865,812,74,345,424,503,777,42,
 133,224,1000,767,137,516,836,147,893,630,773,916,658,400,16,641,771,901,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_220 : model bernTable 220 = poly base * poly q220 := by
  have h : polyVec bernTable 220 = mulVec base q220 := by decide +kernel
  change poly (polyVec bernTable 220) = poly base * poly q220
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q236 : List F := [866,723,69,424,740,47,830,604,20,445,462,479,47,624,997,361,428,495,513,531,599,667,
 193,728,776,824,198,581,654,727,105,492,201,919,739,559,955,342,777,203,25,856,86,325,
 84,852,538,224,659,85,464,843,538,233,552,871,995,110,215,320,410,500,835,161,443,725,
 10,304,564,824,179,543,1006,460,326,192,787,373,298,223,33,852,204,565,145,734,840,946,
 211,485,680,875,824,773,141,518,656,794,471,148,197,246,858,461,905,340,981,613,331,49,
 243,437,451,465,75,694,817,940,117,303,66,838,95,361,303,245,971,688,155,631,514,397,
 809,212,324,436,60,693,355,17,667,308,719,121,127,133,264,395,637,879,830,781,423,65,
 297,529,697,865,1,146,752,349,881,404,998,583,87,600,386,172,924,667,423,179,884,580,
 661,742,711,680,528,376,145,923,998,64,267,470,404,338,956,565,797,20,584,139,911,674,
 476,278,816,345,340,335,455,575,410,245,181,117,121,125,192,259,877,486,552,618,757,896,
 454,12,802,583,419,255,420,585,535,485,689,893,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_236 : model bernTable 236 = poly base * poly q236 := by
  have h : polyVec bernTable 236 = mulVec base q236 := by decide +kernel
  change poly (polyVec bernTable 236) = poly base * poly q236
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q252 : List F := [73,146,122,98,705,303,35,776,102,437,409,381,575,769,422,75,902,720,671,622,900,169,
 160,151,563,975,323,680,321,971,245,528,615,702,781,860,800,740,876,3,758,504,360,216,
 29,851,135,428,587,746,797,848,281,723,376,29,87,145,820,486,79,681,305,938,166,403,
 1006,600,219,847,7,176,358,540,373,206,911,607,765,923,343,772,374,985,434,892,644,396,
 275,154,464,774,788,802,47,301,955,600,29,467,556,645,795,945,611,277,387,497,480,463,
 882,292,485,678,990,293,150,7,395,783,486,189,110,31,335,639,822,1005,397,798,924,41,
 622,194,549,904,673,442,154,875,487,99,392,685,16,356,34,721,353,994,678,362,892,413,
 651,889,417,954,232,519,657,795,647,499,932,356,651,946,42,147,336,525,746,967,731,495,
 160,834,224,623,854,76,392,708,200,701,64,436,429,422,36,659,477,295,636,977,614,251,
 222,193,305,417,725,24,790,547,354,161,439,717,81,454,275,96,982,859,969,70,735,391,
 821,242,351,460,373,286,1002,709,578,447,239,31,693,346,48,759,411,63,436,809,487,165,
 340,515,801,78,986,885,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_252 : model bernTable 252 = poly base * poly q252 := by
  have h : polyVec bernTable 252 = mulVec base q252 := by decide +kernel
  change poly (polyVec bernTable 252) = poly base * poly q252
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q316 : List F := [180,360,228,96,752,399,294,189,250,311,627,943,503,63,740,408,163,927,8,98,666,225,
 702,170,658,137,145,153,792,422,124,835,943,42,890,729,418,107,155,203,174,145,500,855,
 227,608,294,989,14,48,961,865,960,46,895,735,584,433,699,965,892,819,584,349,281,213,
 675,128,767,397,423,449,619,789,465,141,891,632,479,326,771,207,596,985,267,558,899,231,
 823,406,286,166,892,609,514,419,971,514,595,676,896,107,945,774,675,576,388,200,242,284,
 684,75,499,923,45,176,328,480,698,916,847,778,450,122,170,218,171,124,121,118,4,899,
 675,451,305,159,398,637,435,233,40,856,733,610,37,473,900,318,460,602,494,386,808,221,
 331,441,731,12,84,156,496,836,159,491,843,186,266,346,625,904,631,358,242,126,663,191,
 72,962,371,789,993,188,504,820,662,504,293,82,125,168,6,853,52,260,878,487,818,140,
 228,316,183,50,1003,947,663,379,806,224,228,232,74,925,871,817,249,690,885,71,1006,932,
 341,759,217,684,671,658,459,260,174,88,21,963,448,942,915,888,912,936,435,943,148,362,
 801,231,759,278,715,143,744,336,495,654,275,905,111,326,61,805,634,463,135,816,707,598,
 378,158,685,203,9,824,742,660,31,411,976,532,233,943,873,803,265,736,989,233,959,676,
 346,16,415,814,448,82,967,843,938,24,819,605,319,33,590,138,844,541,471,401,971,532,
 254,985,919,853,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_316 : model bernTable 316 = poly base * poly q316 := by
  have h : polyVec bernTable 316 = mulVec base q316 := by decide +kernel
  change poly (polyVec bernTable 316) = poly base * poly q316
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
def q420 : List F := [695,381,99,826,472,118,815,503,930,348,781,205,276,347,300,253,754,246,152,58,240,422,
 866,301,354,407,612,817,851,885,112,348,658,968,201,443,822,192,688,175,850,516,263,10,
 518,17,658,290,900,501,435,369,196,23,682,332,995,649,478,307,582,857,981,96,621,137,
 363,589,322,55,269,483,787,82,816,541,888,226,307,388,991,585,161,746,600,454,578,702,
 23,353,937,512,324,136,285,434,529,624,328,32,585,129,393,657,857,48,152,256,497,738,
 451,164,119,74,836,589,973,348,292,236,111,995,832,669,389,109,457,805,563,321,990,650,
 299,957,451,954,230,515,208,910,889,868,44,229,461,693,798,903,236,578,546,514,591,668,
 994,311,526,741,658,575,744,913,17,130,949,759,425,91,881,662,27,401,638,875,195,524,
 746,968,273,587,574,561,73,594,195,805,468,131,118,105,656,198,259,320,53,795,511,227,
 485,743,503,263,71,888,845,802,418,34,89,144,585,17,730,434,896,349,366,383,317,251,
 252,253,586,919,437,964,677,390,33,685,979,264,406,548,184,829,486,143,211,279,430,581,
 469,357,327,297,639,981,773,565,175,794,801,808,374,949,895,841,91,350,318,286,217,148,
 62,985,655,325,731,128,20,921,107,302,283,264,383,502,631,760,843,926,146,375,184,1002,
 536,70,832,585,716,847,408,978,443,917,745,573,82,600,659,718,635,552,711,870,1008,137,
 116,95,617,130,101,72,894,707,395,83,39,1004,235,475,80,694,362,30,175,320,559,798,
 723,648,262,885,235,594,190,795,195,604,419,234,499,764,315,875,753,631,307,992,846,700,
 112,533,836,130,647,155,601,38,978,909,38,176,842,499,28,566,424,282,363,444,341,238,
 245,252,877,493,500,507,158,818,6,203,32,870,475,80,660,231,430,629,963,288,407,526,
 30,543,469,395,931,458,103,757,983,200,781,353,517,681,612,543,1002,452,122,801,1]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem factor_420 : model bernTable 420 = poly base * poly q420 := by
  have h : polyVec bernTable 420 = mulVec base q420 := by decide +kernel
  change poly (polyVec bernTable 420) = poly base * poly q420
  rw [h, poly_mulVec]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u10_18 : List F := [991,201,762,673,450,479,254,581,444,515,839,220,636]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v10_18 : List F := [536,423,959,263,373]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_10_18 : IsCoprime (poly q10) (poly q18) := by
  apply bezout q10 q18 u10_18 v10_18 18
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u10_34 : List F := [983,361,98,121,703,729,1003,687,984,16,15,485,134,550,6,110,857,230,759,114,851,431,32,60,831,479,540,372,550]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v10_34 : List F := [607,742,726,91,459]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_10_34 : IsCoprime (poly q10) (poly q34) := by
  apply bezout q10 q34 u10_34 v10_34 34
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u10_50 : List F := [205,278,646,531,623,987,869,917,584,294,638,814,684,762,753,989,716,655,626,773,127,421,
 813,753,25,840,55,759,246,105,672,784,46,131,461,653,622,992,34,978,488,520,680,971,
 919]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v10_50 : List F := [100,962,137,829,90]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_10_50 : IsCoprime (poly q10) (poly q50) := by
  apply bezout q10 q50 u10_50 v10_50 50
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u10_66 : List F := [916,446,327,399,184,548,485,329,357,575,449,705,275,548,509,249,55,179,502,62,834,152,
 404,882,48,80,585,175,589,1007,47,117,561,975,670,392,730,311,7,527,741,262,575,130,
 889,38,584,212,889,76,639,445,384,62,862,948,566,797,197,824,847]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v10_66 : List F := [852,64,98,685,162]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_10_66 : IsCoprime (poly q10) (poly q66) := by
  apply bezout q10 q66 u10_66 v10_66 66
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u10_82 : List F := [713,259,768,295,309,425,397,565,267,254,140,348,718,12,925,78,175,47,146,176,208,703,
 985,436,846,653,152,993,253,445,274,911,293,166,868,747,999,766,256,400,724,362,435,608,
 916,497,953,12,938,965,571,610,143,13,15,545,904,845,550,780,587,166,46,263,728,701,
 596,243,637,654,239,116,34,242,896,699,433]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v10_82 : List F := [641,501,75,866,576]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_10_82 : IsCoprime (poly q10) (poly q82) := by
  apply bezout q10 q82 u10_82 v10_82 82
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u10_98 : List F := [766,269,609,842,380,256,316,967,948,978,242,797,487,373,163,132,695,948,884,149,68,623,
 684,798,113,760,100,267,281,248,88,922,65,14,828,36,715,883,521,538,846,850,391,822,
 552,656,552,196,1007,828,624,432,330,768,812,897,297,678,287,968,821,964,103,988,181,983,
 993,761,516,135,273,851,3,171,437,442,905,131,329,135,936,849,71,965,363,855,434,649,
 752,785,122,730,28]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v10_98 : List F := [917,654,327,56,981]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_10_98 : IsCoprime (poly q10) (poly q98) := by
  apply bezout q10 q98 u10_98 v10_98 98
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u10_114 : List F := [21,562,498,877,59,226,678,697,60,561,483,482,595,349,553,92,825,532,180,447,670,880,
 995,958,698,717,8,530,308,137,413,540,654,322,762,812,767,653,586,494,415,1006,933,887,
 797,460,78,854,622,308,332,141,525,123,355,28,862,979,680,420,281,152,209,632,230,692,
 300,613,834,450,568,639,692,759,120,155,65,890,153,971,699,290,487,139,1005,422,960,634,
 629,731,287,52,512,484,105,5,672,372,550,249,978,112,867,335,421,644,100,130,745]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v10_114 : List F := [289,462,811,481,264]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_10_114 : IsCoprime (poly q10) (poly q114) := by
  apply bezout q10 q114 u10_114 v10_114 114
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u14_46 : List F := [49,881,980,331,166,110,559,257,784,76,370,691,702,558,127,887,447,614,216,326,305,85,
 331,674,151,776,766,314,335,758,16,85,171,408,570,31,956,341,72,603,323]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v14_46 : List F := [903,590,928,816,738,740,264,283,686]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_14_46 : IsCoprime (poly q14) (poly q46) := by
  apply bezout q14 q46 u14_46 v14_46 50
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u14_110 : List F := [873,132,768,245,161,100,446,724,595,340,581,331,988,497,438,403,432,508,448,230,23,219,
 204,271,700,253,295,909,192,444,823,758,144,53,956,358,709,402,355,106,425,680,855,4,
 328,492,758,1,709,874,791,510,96,702,948,89,44,612,939,37,515,309,376,691,82,932,
 850,334,198,460,91,981,52,228,197,911,753,617,7,977,296,224,5,614,292,898,956,512,
 171,540,963,10,312,416,397,948,352,914,711,833,388,174,92,694,724]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v14_110 : List F := [785,601,547,782,271,22,650,878,285]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_14_110 : IsCoprime (poly q14) (poly q110) := by
  apply bezout q14 q110 u14_110 v14_110 114
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u18_146 : List F := [623,442,411,880,620,137,636,214,265,8,744,964,116,573,687,784,541,402,628,861,291,983,
 554,74,688,956,563,701,811,848,796,118,763,992,189,317,946,232,93,444,953,82,536,278,
 655,651,132,332,141,518,350,408,545,345,684,324,664,812,54,309,160,574,769,145,956,912,
 91,7,604,422,953,168,11,659,992,206,84,247,695,854,744,674,989,701,173,388,461,253,
 237,507,64,104,191,654,220,244,701,855,675,895,632,180,860,988,698,513,490,744,444,180,
 763,1001,905,887,886,490,193,155,325,355,349,433,321,541,348,194,547,727,499,158,756,167,
 847,685,612,539,793,165,570,485,930]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v18_146 : List F := [236,132,705,987,227,860,441,1005,794,284,5,535,79]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_18_146 : IsCoprime (poly q18) (poly q146) := by
  apply bezout q18 q146 u18_146 v18_146 154
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u20_28 : List F := [601,995,815,439,435,803,1005,720,341,304,921,457,23,966,7,857,564,345,41,541,332,5,183]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v20_28 : List F := [575,655,243,215,63,217,697,83,252,301,607,435,179,272,826]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_20_28 : IsCoprime (poly q20) (poly q28) := by
  apply bezout q20 q28 u20_28 v20_28 38
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u20_44 : List F := [277,670,12,529,735,442,946,467,275,224,213,670,289,994,540,451,969,742,462,151,233,386,
 728,347,901,651,682,674,437,858,733,80,852,571,775,658,884,787,171]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v20_44 : List F := [683,357,171,288,118,153,575,344,296,423,593,321,380,188,838]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_20_44 : IsCoprime (poly q20) (poly q44) := by
  apply bezout q20 q44 u20_44 v20_44 54
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u20_60 : List F := [288,261,346,34,450,721,218,869,964,388,938,566,761,48,474,756,292,122,911,152,429,635,
 792,536,215,673,666,58,251,843,136,58,547,156,325,793,224,384,45,331,10,610,436,941,
 187,628,95,632,563,569,139,223,343,442,21]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v20_60 : List F := [116,800,345,11,882,197,150,497,607,243,535,761,900,147,988]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_20_60 : IsCoprime (poly q20) (poly q60) := by
  apply bezout q20 q60 u20_60 v20_60 70
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u20_76 : List F := [811,983,659,239,692,248,892,154,258,546,26,87,450,355,447,914,623,971,317,889,659,1005,
 448,780,595,992,757,227,39,986,809,737,773,529,45,232,1003,489,608,643,256,338,348,183,
 755,578,795,154,93,885,305,869,107,701,188,944,305,870,912,998,970,115,64,287,364,879,
 324,191,796,49,604]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v20_76 : List F := [286,375,624,167,974,357,49,311,821,403,740,657,988,192,405]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_20_76 : IsCoprime (poly q20) (poly q76) := by
  apply bezout q20 q76 u20_76 v20_76 86
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u20_92 : List F := [723,632,70,292,28,611,866,59,358,805,788,187,0,211,11,509,292,835,668,78,29,333,
 804,896,818,998,506,422,903,606,556,219,279,235,722,271,655,999,482,645,695,564,911,50,
 739,97,747,693,977,517,522,626,497,295,548,646,844,820,600,693,181,690,662,23,62,853,
 252,864,842,700,18,41,968,687,211,727,38,180,805,744,624,218,438,830,356,4,610]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v20_92 : List F := [101,434,954,969,506,364,198,128,651,305,882,39,1000,234,399]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_20_92 : IsCoprime (poly q20) (poly q92) := by
  apply bezout q20 q92 u20_92 v20_92 102
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u20_108 : List F := [467,757,883,760,41,706,680,617,271,873,737,544,159,163,908,133,300,314,238,763,871,63,
 817,260,931,952,19,248,184,438,14,174,451,407,507,872,767,638,36,158,613,510,24,586,
 713,396,582,138,28,836,561,437,994,767,54,734,792,745,977,779,548,270,621,896,688,384,
 773,267,21,443,245,970,647,282,77,822,148,291,155,437,181,197,183,496,714,296,184,91,
 208,444,566,984,447,164,111,882,549,555,393,43,731,888,220]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v20_108 : List F := [560,659,870,959,270,999,859,904,969,617,631,804,229,531,789]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_20_108 : IsCoprime (poly q20) (poly q108) := by
  apply bezout q20 q108 u20_108 v20_108 118
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u20_124 : List F := [40,73,329,137,203,822,908,714,761,27,389,954,300,423,478,271,836,725,189,356,930,344,
 735,345,776,766,172,965,4,280,668,713,299,718,234,285,47,480,394,256,164,433,149,882,
 378,946,322,792,368,826,303,198,260,112,182,177,43,837,118,197,27,924,285,765,967,937,
 47,884,63,342,469,189,619,252,273,520,12,990,818,46,11,1007,9,146,828,879,952,778,
 650,613,237,869,609,839,592,801,322,447,913,9,20,983,267,838,871,423,984,317,159,533,
 602,953,590,841,205,274,610,816,294]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v20_124 : List F := [469,760,461,745,450,470,103,776,917,840,572,159,55,40,715]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_20_124 : IsCoprime (poly q20) (poly q124) := by
  apply bezout q20 q124 u20_124 v20_124 134
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u20_140 : List F := [671,506,621,761,839,727,937,556,247,90,872,572,782,253,563,207,454,78,716,487,398,517,
 213,723,769,330,994,754,553,492,167,393,372,768,655,880,322,2,589,917,789,937,862,795,
 441,76,822,303,318,180,413,972,770,638,269,129,62,318,223,218,584,983,483,14,520,965,
 305,922,510,839,851,452,221,521,440,565,814,614,438,308,57,336,485,31,601,121,372,760,
 462,508,986,416,33,895,833,365,528,909,941,649,687,127,697,289,310,845,199,109,342,115,
 232,208,361,277,421,677,810,959,870,123,480,115,64,268,143,535,974,337,802,904,115,763,
 355,549,293]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v20_140 : List F := [840,134,789,246,39,436,245,650,306,213,119,16,94,33,716]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_20_140 : IsCoprime (poly q20) (poly q140) := by
  apply bezout q20 q140 u20_140 v20_140 150
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u20_156 : List F := [242,805,518,649,680,679,931,807,208,126,544,960,392,897,428,563,430,106,524,986,321,745,
 352,323,660,940,467,6,36,744,375,457,285,258,110,913,983,303,171,894,987,349,571,6,
 254,388,923,801,691,13,543,629,18,635,780,464,278,868,36,566,180,547,286,874,656,403,
 194,978,235,35,27,77,141,91,724,349,934,31,562,622,316,948,669,294,37,341,463,730,
 32,894,565,292,186,669,1006,727,402,804,697,688,700,25,68,74,163,232,223,3,304,793,
 577,139,303,971,932,263,239,327,530,926,627,912,394,310,889,465,383,931,434,560,397,321,
 954,730,611,554,610,176,810,707,498,986,604,296,150,944,63,449,435,250,333]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v20_156 : List F := [19,313,360,553,753,925,344,765,683,146,265,158,809,313,676]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_20_156 : IsCoprime (poly q20) (poly q156) := by
  apply bezout q20 q156 u20_156 v20_156 166
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u20_172 : List F := [899,868,406,387,256,905,572,484,776,894,527,111,532,315,1003,775,192,521,258,302,885,78,
 674,946,856,267,703,659,83,1005,546,30,104,682,453,60,963,983,987,872,397,104,417,151,
 55,100,680,368,102,967,252,862,666,171,968,249,159,70,812,130,151,607,586,992,965,868,
 133,903,855,66,473,354,495,384,400,63,524,36,582,655,428,181,310,65,231,252,693,712,
 581,690,210,236,134,551,536,610,729,599,230,112,988,863,633,25,876,808,355,978,124,287,
 263,831,340,296,443,868,75,952,721,833,23,655,118,489,265,94,937,227,999,956,156,463,
 915,376,792,925,303,797,76,164,101,279,273,190,913,667,252,770,948,324,873,958,644,265,
 799,36,742,4,427,499,860,684,29,187,166,359,409]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v20_172 : List F := [204,987,506,536,327,125,99,661,448,591,29,539,770,845,600]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_20_172 : IsCoprime (poly q20) (poly q172) := by
  apply bezout q20 q172 u20_172 v20_172 182
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u20_188 : List F := [801,887,10,272,121,24,958,505,481,650,955,510,221,926,362,723,201,708,42,335,76,898,
 3,254,767,891,797,409,997,110,256,316,845,212,677,989,52,682,747,747,397,733,83,914,
 789,3,514,947,707,737,539,64,111,966,342,686,455,911,88,327,48,665,26,436,517,561,
 614,60,307,840,5,355,19,557,591,923,194,261,174,112,948,292,555,456,91,222,650,202,
 639,661,440,80,158,314,323,416,615,83,26,738,437,503,787,212,261,639,374,816,351,703,
 990,617,991,853,779,119,966,166,409,469,39,157,276,617,992,197,34,960,163,429,978,376,
 29,463,459,559,186,645,347,618,896,202,837,22,578,857,555,613,801,509,128,326,807,823,
 8,1003,369,458,342,835,940,479,353,964,869,824,235,828,736,356,57,638,409,71,421,819,
 295,311,715,50,62,128,176]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v20_188 : List F := [865,712,256,508,237,391,532,38,588,238,768,245,485,223,833]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_20_188 : IsCoprime (poly q20) (poly q188) := by
  apply bezout q20 q188 u20_188 v20_188 198
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u20_204 : List F := [244,700,68,164,52,957,439,721,786,707,533,571,458,13,767,557,319,665,494,311,715,615,
 456,786,547,172,464,519,455,442,424,825,319,730,394,229,519,723,717,288,140,865,418,831,
 223,27,931,19,231,574,259,378,708,745,281,847,328,245,885,508,419,412,673,687,735,750,
 288,476,306,423,841,307,552,376,584,751,419,320,413,727,804,826,47,350,616,618,980,117,
 634,878,132,943,323,84,775,524,697,938,761,899,495,406,983,192,594,943,886,976,645,851,
 650,585,593,996,374,499,634,141,300,117,977,371,897,656,767,157,80,103,271,340,319,741,
 7,838,665,545,410,476,263,723,507,552,39,611,688,469,550,661,738,839,957,453,683,1005,
 632,884,993,283,516,101,914,106,783,740,264,780,800,860,833,792,407,34,578,487,785,916,
 658,288,197,544,129,620,923,827,210,957,899,823,573,348,97,653,589,116,85,798,819,97,
 529]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v20_204 : List F := [827,581,829,609,70,625,198,855,113,352,607,214,854,676,480]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_20_204 : IsCoprime (poly q20) (poly q204) := by
  apply bezout q20 q204 u20_204 v20_204 214
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u20_220 : List F := [1007,965,696,861,284,322,815,844,946,709,680,120,666,37,857,171,166,973,724,124,607,460,
 549,786,618,879,645,811,375,340,528,379,204,339,71,164,123,671,556,65,910,371,370,29,
 404,1003,849,180,846,576,486,813,671,325,84,320,407,372,246,268,313,829,81,589,849,174,
 78,450,538,130,219,629,841,747,774,175,638,705,565,540,832,367,220,764,366,922,542,79,
 237,836,663,818,591,555,152,797,827,120,278,887,324,398,968,325,675,374,491,533,528,604,
 941,322,436,756,195,294,746,345,906,517,464,678,267,1007,501,700,958,482,464,142,35,943,
 566,865,341,254,143,21,620,656,3,634,619,952,775,108,798,259,75,501,44,624,767,857,
 794,491,509,640,116,723,973,652,855,28,755,846,471,173,523,306,414,854,842,691,474,308,
 1008,192,529,119,982,388,350,114,767,384,176,870,395,874,325,636,892,664,648,720,535,391,
 503,549,892,914,329,218,436,214,384,472,369,235,765,931,818,66,320]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v20_220 : List F := [455,187,268,247,527,516,679,429,163,530,830,85,682,222,689]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_20_220 : IsCoprime (poly q20) (poly q220) := by
  apply bezout q20 q220 u20_220 v20_220 230
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u20_236 : List F := [540,601,856,653,304,972,912,760,195,768,689,776,875,247,32,804,818,420,922,723,781,674,
 437,694,838,108,272,59,946,812,398,175,446,171,757,324,513,871,474,458,211,977,553,250,
 390,69,583,674,177,232,913,790,313,17,845,113,527,197,823,253,107,879,610,144,967,78,
 822,5,89,696,323,282,635,465,399,365,184,181,597,887,958,234,778,535,595,505,712,722,
 396,569,312,279,441,568,113,822,49,547,657,309,285,495,114,790,184,393,370,277,961,934,
 592,495,947,783,307,697,181,913,831,268,544,7,393,826,327,934,945,1001,315,994,595,998,
 410,238,349,220,414,129,19,910,149,632,509,955,221,491,216,939,134,282,861,702,977,836,
 704,221,788,427,470,799,477,497,667,443,311,85,791,954,821,73,531,449,890,164,982,112,
 81,82,849,23,28,953,7,61,300,357,356,458,108,573,733,150,288,1001,707,601,283,304,
 372,657,486,121,288,767,195,177,569,159,527,597,855,890,790,437,325,436,788,789,104,758,
 961,123,419,194,679,183,660,1,830,289,94]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v20_236 : List F := [613,186,552,322,425,815,979,636,759,767,554,903,610,658,915]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_20_236 : IsCoprime (poly q20) (poly q236) := by
  apply bezout q20 q236 u20_236 v20_236 246
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u28_60 : List F := [985,51,335,66,125,605,409,694,320,88,166,868,642,613,637,505,686,233,454,744,361,834,
 739,208,149,19,217,989,706,625,96,559,144,892,358,240,824,548,549,796,321,754,739,904,
 483,418,574,349,181,203,339,335,775,397,359]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v28_60 : List F := [686,34,954,108,791,621,372,217,794,969,24,549,126,418,732,589,488,762,243,31,705,922,650]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_28_60 : IsCoprime (poly q28) (poly q60) := by
  apply bezout q28 q60 u28_60 v28_60 78
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u28_124 : List F := [56,956,767,232,275,869,185,172,86,610,269,125,941,266,122,945,551,368,817,236,721,366,
 724,124,494,392,347,482,196,380,749,655,31,509,147,651,353,905,677,378,599,456,103,57,
 680,180,642,594,946,536,837,645,512,176,644,507,295,115,6,654,969,381,323,394,256,621,
 429,481,850,444,798,165,34,247,37,89,259,551,736,152,212,39,383,799,985,905,64,131,
 709,317,859,346,181,970,829,349,541,380,75,52,457,907,368,851,636,533,89,621,621,791,
 528,393,508,908,317,976,268,30,85]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v28_124 : List F := [402,606,909,920,685,394,419,1006,569,243,820,560,678,843,879,406,69,611,381,898,371,935,924]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_28_124 : IsCoprime (poly q28) (poly q124) := by
  apply bezout q28 q124 u28_124 v28_124 142
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u28_188 : List F := [66,829,872,578,943,60,128,200,267,643,156,785,757,181,284,562,928,789,213,680,375,591,
 205,857,652,398,50,35,981,611,518,102,678,1000,926,971,154,774,480,783,849,964,679,352,
 681,255,162,837,450,89,852,771,206,857,518,209,502,368,374,257,437,187,628,103,305,662,
 978,88,523,219,575,902,593,459,213,984,489,185,344,672,555,441,868,179,956,829,960,997,
 696,71,99,634,659,678,216,668,937,1001,7,11,102,694,643,480,173,813,426,834,878,592,
 631,547,64,347,649,669,523,239,805,324,416,414,57,246,417,598,624,462,413,350,271,42,
 269,480,449,39,343,805,326,360,995,775,794,224,324,490,774,952,878,985,714,134,378,926,
 268,184,367,76,619,346,968,440,562,47,850,628,54,12,485,114,765,299,608,92,637,540,
 543,391,136,320,813,850,412]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v28_188 : List F := [673,199,219,189,674,115,616,775,322,891,895,812,845,437,887,74,316,683,813,182,62,496,597]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_28_188 : IsCoprime (poly q28) (poly q188) := by
  apply bezout q28 q188 u28_188 v28_188 206
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u28_252 : List F := [483,481,562,912,360,832,608,985,282,165,821,512,669,362,442,807,775,828,382,301,546,454,
 350,927,222,843,326,10,89,363,882,711,965,656,853,552,625,552,686,458,432,654,903,831,
 878,913,293,242,1002,652,12,178,369,304,898,211,697,199,11,510,789,421,194,744,364,67,
 217,46,376,816,313,661,793,200,481,276,741,131,920,748,562,427,755,834,612,878,344,653,
 635,723,39,983,111,850,44,543,437,336,783,1000,426,304,943,31,275,840,505,350,974,464,
 30,847,122,121,396,328,662,506,320,364,482,432,496,202,81,52,341,367,519,860,985,729,
 638,894,883,528,696,538,533,277,761,542,387,353,117,741,7,38,815,174,76,684,78,237,
 561,258,1001,576,966,860,449,226,263,601,75,718,305,532,497,932,122,96,511,998,241,267,
 139,65,581,565,234,952,522,293,526,988,983,516,529,676,241,911,986,26,130,949,790,513,
 924,100,904,368,518,167,262,49,526,73,976,696,283,982,405,268,733,769,127,111,278,541,
 349,487,116,988,877,514,581,180,744,439,590,197,576,390,764,936,828,396,145,166,912,4,
 811,164,22,969,189]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v28_252 : List F := [635,929,746,35,784,547,453,803,68,562,248,660,258,33,791,418,242,804,93,157,578,61,820]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_28_252 : IsCoprime (poly q28) (poly q252) := by
  apply bezout q28 q252 u28_252 v28_252 270
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u28_316 : List F := [552,258,499,247,739,233,541,529,695,137,480,528,108,298,875,218,941,742,46,879,460,68,
 665,340,948,748,264,391,814,388,159,308,214,508,60,645,706,651,456,626,983,361,356,800,
 628,406,376,961,509,876,479,764,673,956,732,832,950,513,21,195,477,893,243,455,358,658,
 394,628,769,775,778,328,371,213,377,438,846,525,626,849,115,636,406,896,925,474,457,992,
 923,660,244,442,185,1,255,49,280,930,197,496,132,392,316,644,378,240,148,720,257,181,
 105,285,623,88,633,860,28,181,757,465,694,199,753,747,10,131,511,280,178,886,235,45,
 913,714,684,3,499,313,348,528,434,77,360,968,679,421,363,976,195,241,684,844,259,61,
 622,74,405,742,564,43,480,210,1003,663,131,935,35,554,791,644,939,473,569,1003,652,376,
 900,732,26,981,983,838,255,357,882,281,154,454,170,213,948,44,202,942,30,368,354,419,
 801,634,499,307,967,575,504,846,891,842,779,257,5,382,873,447,251,689,541,659,442,762,
 972,105,815,422,475,999,274,594,230,708,614,738,850,728,227,62,492,586,389,68,517,643,
 739,1008,916,389,871,29,150,962,770,921,475,259,338,963,171,257,549,40,18,152,960,904,
 547,1000,964,604,231,741,349,865,392,758,601,946,877,73,662,872,724,808,5,585,968,772,
 930,153,960,233,289,380,59,894,615,671,639,13,467,19,115,336,494,596,357,439,947,7,
 140,797,763]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v28_316 : List F := [782,217,407,100,614,882,952,595,756,566,946,856,854,823,297,582,437,403,974,102,178,321,246]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_28_316 : IsCoprime (poly q28) (poly q316) := by
  apply bezout q28 q316 u28_316 v28_316 334
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u36_164 : List F := [322,443,486,663,791,755,865,141,925,900,159,284,516,675,400,178,857,165,719,989,285,286,
 87,573,903,523,105,194,998,211,384,421,193,852,959,773,341,639,736,41,93,139,607,450,
 884,660,41,382,959,350,560,6,821,974,435,859,637,491,506,747,620,463,856,882,661,523,
 473,535,982,1005,566,526,509,969,809,780,790,377,476,8,714,750,858,119,915,57,474,251,
 347,941,869,684,506,300,709,467,130,8,597,543,705,312,212,354,971,782,255,439,203,312,
 901,243,951,842,150,342,533,733,464,957,212,11,830,46,538,156,933,858,895,985,41,604,
 136,168,918,629,422,202,352,152,894,479,307,185,583,482,109,256,514,319,494,495,259,777,
 957,327,620,296,571]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v36_164 : List F := [213,380,482,891,924,612,248,933,874,565,668,698,677,499,89,708,792,230,259,456,563,296,293,674,236,830,577,460,299,493,438]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_36_164 : IsCoprime (poly q36) (poly q164) := by
  apply bezout q36 q164 u36_164 v36_164 190
  decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def u36_420 : List F := [3,225,270,563,925,129,428,424,888,644,342,136,412,664,975,1003,300,785,571,197,851,293,
 795,919,507,660,804,811,803,289,720,619,279,202,545,646,222,449,926,121,694,714,92,155,
 486,930,781,788,686,227,172,17,870,684,138,763,963,744,366,452,865,262,73,486,999,31,
 143,140,812,608,939,627,240,406,843,225,610,811,91,569,182,621,407,215,637,800,944,762,
 188,147,135,128,101,134,126,128,269,670,338,550,163,751,215,374,620,71,448,983,515,544,
 2,114,763,56,576,26,145,247,159,893,33,523,670,988,450,959,382,113,687,20,974,784,
 940,769,177,127,40,16,736,339,796,563,999,767,621,873,270,881,0,197,548,448,161,306,
 527,608,240,870,534,180,620,622,783,710,358,933,413,42,292,355,352,891,971,803,882,323,
 375,300,656,562,359,780,24,38,364,68,78,772,32,30,698,165,316,40,871,568,952,166,
 583,750,495,490,936,756,661,779,511,105,490,461,785,374,4,439,545,867,792,986,204,346,
 585,92,537,703,953,689,636,858,210,687,860,254,321,111,242,943,749,457,912,694,804,725,
 900,131,789,487,355,218,784,753,537,50,976,677,730,311,141,508,80,362,347,454,208,619,
 553,165,114,78,470,943,999,184,770,222,996,264,689,542,756,883,528,504,755,83,594,644,
 2,279,615,762,52,158,149,714,587,817,402,54,436,338,187,802,745,581,878,911,628,145,
 83,799,452,619,382,886,113,52,421,380,1007,541,847,422,713,829,42,90,665,333,939,839,
 517,603,971,650,49,1006,192,332,222,151,565,837,20,229,884,515,28,742,270,472,330,987,
 645,433,649,596,634,896,245,283,202,488,634,371,866,66,697,468,155,586,286,954,949,612,
 309,506,12,885,967,598,154,168,276,576,573,394,266,332,530,877,808,686,241,446,903,761,
 409,861,659,954,781,964,660,185,288,937,540,502,706,1005,469,682,563,684,567]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private def v36_420 : List F := [814,115,428,294,925,157,419,288,2,971,373,119,819,54,396,982,994,202,345,332,300,186,33,453,399,920,497,587,652,433,442]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem coprime_36_420 : IsCoprime (poly q36) (poly q420) := by
  apply bezout q36 q420 u36_420 v36_420 446
  decide +kernel
end H1.NegFinite
end

/- Source module: H1NegRecurrence. -/
section
namespace H1.NegFinite
open Polynomial
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem bernTable_zero : tableAt bernTable 0 = 1 := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_1_16 :
    ∀ k : Fin 16, recur bernTable (1 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_17_32 :
    ∀ k : Fin 16, recur bernTable (17 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_33_48 :
    ∀ k : Fin 16, recur bernTable (33 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_49_64 :
    ∀ k : Fin 16, recur bernTable (49 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_65_80 :
    ∀ k : Fin 16, recur bernTable (65 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_81_96 :
    ∀ k : Fin 16, recur bernTable (81 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_97_112 :
    ∀ k : Fin 16, recur bernTable (97 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_113_128 :
    ∀ k : Fin 16, recur bernTable (113 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_129_144 :
    ∀ k : Fin 16, recur bernTable (129 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_145_160 :
    ∀ k : Fin 16, recur bernTable (145 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_161_176 :
    ∀ k : Fin 16, recur bernTable (161 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_177_192 :
    ∀ k : Fin 16, recur bernTable (177 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_193_208 :
    ∀ k : Fin 16, recur bernTable (193 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_209_224 :
    ∀ k : Fin 16, recur bernTable (209 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_225_240 :
    ∀ k : Fin 16, recur bernTable (225 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_241_256 :
    ∀ k : Fin 16, recur bernTable (241 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_257_272 :
    ∀ k : Fin 16, recur bernTable (257 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_273_288 :
    ∀ k : Fin 16, recur bernTable (273 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_289_304 :
    ∀ k : Fin 16, recur bernTable (289 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_305_320 :
    ∀ k : Fin 16, recur bernTable (305 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_321_336 :
    ∀ k : Fin 16, recur bernTable (321 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_337_352 :
    ∀ k : Fin 16, recur bernTable (337 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_353_368 :
    ∀ k : Fin 16, recur bernTable (353 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_369_384 :
    ∀ k : Fin 16, recur bernTable (369 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_385_400 :
    ∀ k : Fin 16, recur bernTable (385 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_401_416 :
    ∀ k : Fin 16, recur bernTable (401 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem recurrence_417_420 :
    ∀ k : Fin 4, recur bernTable (417 + k.val) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem bernTable_recur_all (n : ℕ) (hn : 0<n) (hN : n≤420) :
    recur bernTable n := by
  by_cases h1 : n ≤ 16
  · let j : Fin 16 := ⟨n-1, by omega⟩
    have hj : 1+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_1_16 j
  by_cases h17 : n ≤ 32
  · let j : Fin 16 := ⟨n-17, by omega⟩
    have hj : 17+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_17_32 j
  by_cases h33 : n ≤ 48
  · let j : Fin 16 := ⟨n-33, by omega⟩
    have hj : 33+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_33_48 j
  by_cases h49 : n ≤ 64
  · let j : Fin 16 := ⟨n-49, by omega⟩
    have hj : 49+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_49_64 j
  by_cases h65 : n ≤ 80
  · let j : Fin 16 := ⟨n-65, by omega⟩
    have hj : 65+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_65_80 j
  by_cases h81 : n ≤ 96
  · let j : Fin 16 := ⟨n-81, by omega⟩
    have hj : 81+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_81_96 j
  by_cases h97 : n ≤ 112
  · let j : Fin 16 := ⟨n-97, by omega⟩
    have hj : 97+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_97_112 j
  by_cases h113 : n ≤ 128
  · let j : Fin 16 := ⟨n-113, by omega⟩
    have hj : 113+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_113_128 j
  by_cases h129 : n ≤ 144
  · let j : Fin 16 := ⟨n-129, by omega⟩
    have hj : 129+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_129_144 j
  by_cases h145 : n ≤ 160
  · let j : Fin 16 := ⟨n-145, by omega⟩
    have hj : 145+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_145_160 j
  by_cases h161 : n ≤ 176
  · let j : Fin 16 := ⟨n-161, by omega⟩
    have hj : 161+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_161_176 j
  by_cases h177 : n ≤ 192
  · let j : Fin 16 := ⟨n-177, by omega⟩
    have hj : 177+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_177_192 j
  by_cases h193 : n ≤ 208
  · let j : Fin 16 := ⟨n-193, by omega⟩
    have hj : 193+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_193_208 j
  by_cases h209 : n ≤ 224
  · let j : Fin 16 := ⟨n-209, by omega⟩
    have hj : 209+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_209_224 j
  by_cases h225 : n ≤ 240
  · let j : Fin 16 := ⟨n-225, by omega⟩
    have hj : 225+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_225_240 j
  by_cases h241 : n ≤ 256
  · let j : Fin 16 := ⟨n-241, by omega⟩
    have hj : 241+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_241_256 j
  by_cases h257 : n ≤ 272
  · let j : Fin 16 := ⟨n-257, by omega⟩
    have hj : 257+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_257_272 j
  by_cases h273 : n ≤ 288
  · let j : Fin 16 := ⟨n-273, by omega⟩
    have hj : 273+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_273_288 j
  by_cases h289 : n ≤ 304
  · let j : Fin 16 := ⟨n-289, by omega⟩
    have hj : 289+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_289_304 j
  by_cases h305 : n ≤ 320
  · let j : Fin 16 := ⟨n-305, by omega⟩
    have hj : 305+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_305_320 j
  by_cases h321 : n ≤ 336
  · let j : Fin 16 := ⟨n-321, by omega⟩
    have hj : 321+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_321_336 j
  by_cases h337 : n ≤ 352
  · let j : Fin 16 := ⟨n-337, by omega⟩
    have hj : 337+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_337_352 j
  by_cases h353 : n ≤ 368
  · let j : Fin 16 := ⟨n-353, by omega⟩
    have hj : 353+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_353_368 j
  by_cases h369 : n ≤ 384
  · let j : Fin 16 := ⟨n-369, by omega⟩
    have hj : 369+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_369_384 j
  by_cases h385 : n ≤ 400
  · let j : Fin 16 := ⟨n-385, by omega⟩
    have hj : 385+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_385_400 j
  by_cases h401 : n ≤ 416
  · let j : Fin 16 := ⟨n-401, by omega⟩
    have hj : 401+j.val=n := by dsimp [j]; omega
    simpa only [hj] using recurrence_401_416 j
  let j : Fin 4 := ⟨n-417, by omega⟩
  have hj : 417+j.val=n := by dsimp [j]; omega
  simpa only [hj] using recurrence_417_420 j
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
theorem verified_residue_model {a : ℕ → F} (a0 : a 0 = 1)
    (ha : ∀ n, 0<n → n≤420 → bernRecur a n)
    (k : ℕ) (hk : k≤420) :
    fromBernResidues a k = model bernTable k :=
  fromBernResidues_eq_model bernTable_zero a0 bernTable_recur_all ha k hk
end H1.NegFinite
end

/- Source module: H1NegAll. -/
section
namespace H1.NegFinite
open Polynomial
def pairs : List (ℕ × ℕ) := [(10,18),(10,34),(10,50),(10,66),(10,82),(10,98),(10,114),(14,46),(14,110),(18,146),(20,28),(20,44),(20,60),(20,76),(20,92),(20,108),(20,124),(20,140),(20,156),(20,172),(20,188),(20,204),(20,220),(20,236),(28,60),(28,124),(28,188),(28,252),(28,316),(36,164),(36,420)]
theorem all_forced_mod1009 (mn : ℕ×ℕ) (hmn : mn ∈ pairs) :
    mn.1 ≤ 420 ∧ mn.2 ≤ 420 ∧
    ∃ U V : Polynomial F,
      model bernTable mn.1 = poly base * U ∧
      model bernTable mn.2 = poly base * V ∧ IsCoprime U V := by
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hmn
  rcases hmn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, poly q10, poly q18, factor_10, factor_18, coprime_10_18⟩
  · exact ⟨by decide, by decide, poly q10, poly q34, factor_10, factor_34, coprime_10_34⟩
  · exact ⟨by decide, by decide, poly q10, poly q50, factor_10, factor_50, coprime_10_50⟩
  · exact ⟨by decide, by decide, poly q10, poly q66, factor_10, factor_66, coprime_10_66⟩
  · exact ⟨by decide, by decide, poly q10, poly q82, factor_10, factor_82, coprime_10_82⟩
  · exact ⟨by decide, by decide, poly q10, poly q98, factor_10, factor_98, coprime_10_98⟩
  · exact ⟨by decide, by decide, poly q10, poly q114, factor_10, factor_114, coprime_10_114⟩
  · exact ⟨by decide, by decide, poly q14, poly q46, factor_14, factor_46, coprime_14_46⟩
  · exact ⟨by decide, by decide, poly q14, poly q110, factor_14, factor_110, coprime_14_110⟩
  · exact ⟨by decide, by decide, poly q18, poly q146, factor_18, factor_146, coprime_18_146⟩
  · exact ⟨by decide, by decide, poly q20, poly q28, factor_20, factor_28, coprime_20_28⟩
  · exact ⟨by decide, by decide, poly q20, poly q44, factor_20, factor_44, coprime_20_44⟩
  · exact ⟨by decide, by decide, poly q20, poly q60, factor_20, factor_60, coprime_20_60⟩
  · exact ⟨by decide, by decide, poly q20, poly q76, factor_20, factor_76, coprime_20_76⟩
  · exact ⟨by decide, by decide, poly q20, poly q92, factor_20, factor_92, coprime_20_92⟩
  · exact ⟨by decide, by decide, poly q20, poly q108, factor_20, factor_108, coprime_20_108⟩
  · exact ⟨by decide, by decide, poly q20, poly q124, factor_20, factor_124, coprime_20_124⟩
  · exact ⟨by decide, by decide, poly q20, poly q140, factor_20, factor_140, coprime_20_140⟩
  · exact ⟨by decide, by decide, poly q20, poly q156, factor_20, factor_156, coprime_20_156⟩
  · exact ⟨by decide, by decide, poly q20, poly q172, factor_20, factor_172, coprime_20_172⟩
  · exact ⟨by decide, by decide, poly q20, poly q188, factor_20, factor_188, coprime_20_188⟩
  · exact ⟨by decide, by decide, poly q20, poly q204, factor_20, factor_204, coprime_20_204⟩
  · exact ⟨by decide, by decide, poly q20, poly q220, factor_20, factor_220, coprime_20_220⟩
  · exact ⟨by decide, by decide, poly q20, poly q236, factor_20, factor_236, coprime_20_236⟩
  · exact ⟨by decide, by decide, poly q28, poly q60, factor_28, factor_60, coprime_28_60⟩
  · exact ⟨by decide, by decide, poly q28, poly q124, factor_28, factor_124, coprime_28_124⟩
  · exact ⟨by decide, by decide, poly q28, poly q188, factor_28, factor_188, coprime_28_188⟩
  · exact ⟨by decide, by decide, poly q28, poly q252, factor_28, factor_252, coprime_28_252⟩
  · exact ⟨by decide, by decide, poly q28, poly q316, factor_28, factor_316, coprime_28_316⟩
  · exact ⟨by decide, by decide, poly q36, poly q164, factor_36, factor_164, coprime_36_164⟩
  · exact ⟨by decide, by decide, poly q36, poly q420, factor_36, factor_420, coprime_36_420⟩
theorem all_forced_from_residue_sequence {a : ℕ → F} (a0 : a 0 = 1)
    (ha : ∀ n, 0<n → n≤420 → bernRecur a n)
    (mn : ℕ×ℕ) (hmn : mn ∈ pairs) :
    ∃ U V : Polynomial F,
      fromBernResidues a mn.1 = ((X : Polynomial F)^2 * (X-1)^2) * U ∧
      fromBernResidues a mn.2 = ((X : Polynomial F)^2 * (X-1)^2) * V ∧ IsCoprime U V := by
  obtain ⟨hM,hN,U,V,hU,hV,h⟩ := all_forced_mod1009 mn hmn
  refine ⟨U,V,?_,?_,h⟩
  · simpa only [verified_residue_model a0 ha mn.1 hM, poly_base] using hU
  · simpa only [verified_residue_model a0 ha mn.2 hN, poly_base] using hV
end H1.NegFinite
end

/- Source module: H1NegTransfer. -/
section
noncomputable section
open Finset Polynomial
namespace H1.NegFinite
def standardFactor (R : Type*) [Ring R] : Polynomial R :=
  X^2 * (X-1)^2
theorem std_monic {R : Type*} [Ring R] : (standardFactor R).Monic := by
  unfold standardFactor
  have h : (X-1 : Polynomial R).Monic := by simpa using (monic_X_sub_C (1:R))
  exact (monic_X.pow 2).mul (h.pow 2)
theorem map_standard {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    (standardFactor R).map f = standardFactor S := by simp [standardFactor]
def rationalP (n : ℕ) : ℚ[X] :=
  Polynomial.bernoulli n - C (_root_.bernoulli n)
def localP (n : ℕ) : Local1009[X] :=
  ∑ i ∈ range (n+1), monomial i
    (if i=0 then 0 else (n.choose i : Local1009) * BLocal (n-i))
private theorem local_coeff (n i : ℕ) :
    (localP n).coeff i =
      if i≤n then (if i=0 then 0 else (n.choose i : Local1009) * BLocal (n-i)) else 0 := by
  classical
  unfold localP
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hi : i≤n
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [hji]
    · intro hni
      exact (hni (mem_range_succ_iff.mpr hi)).elim
  · rw [if_neg hi]
    apply sum_eq_zero
    intro j hj
    have hji : j≠i := by
      intro he
      apply hi
      rwa [← he,← mem_range_succ_iff]
    simp [hji]
private theorem poly_coeff (xs : List F) (i : ℕ) :
    (poly xs).coeff i = xs[i]?.getD 0 := by
  induction xs generalizing i with
  | nil => simp [poly]
  | cons a as ih =>
    cases i with
    | zero => simp [poly]
    | succ i => simp [poly, coeff_add, coeff_X_mul, ih]
private theorem from_coeff (a : ℕ → F) (n i : ℕ) :
    (fromBernResidues a n).coeff i =
      if i≤n then (if i=0 then 0 else (n.choose i : F) * a (n-i)) else 0 := by
  rw [fromBernResidues, poly_coeff, List.getElem?_map]
  by_cases hi : i≤n
  · rw [if_pos hi, List.getElem?_range (by omega : i<n+1)]
    rfl
  · rw [if_neg hi, List.getElem?_eq_none (by simp; omega)]
    rfl
theorem map_localP_rat (n : ℕ) (hn : n≤420) :
    (localP n).map toRat1009 = rationalP n := by
  ext i
  rw [coeff_map, local_coeff, rationalP, coeff_sub, Polynomial.coeff_bernoulli, coeff_C]
  by_cases hi : i≤n
  · rw [if_pos hi, if_pos hi]
    by_cases h0 : i=0
    · subst i
      simp
    · have hb := BLocal_rat (n-i) (by omega)
      simp only [h0, if_false, map_mul, map_natCast, hb, sub_zero, mul_comm]
  · have h0 : i≠0 := by omega
    simp [hi,h0]
theorem map_localP_res (n : ℕ) :
    (localP n).map residue1009 = fromBernResidues bernResidue1009 n := by
  ext i
  rw [coeff_map, local_coeff, from_coeff]
  split_ifs <;> simp [bernResidue1009, *]
private theorem BLocal_zero : BLocal 0 = 1 := by
  apply toRat1009_injective
  rw [BLocal_rat 0 (by decide), _root_.bernoulli_zero,map_one]
theorem local_monic (n : ℕ) (hn : 0<n) : (localP n).Monic := by
  apply monic_of_degree_le n
  · rw [degree_le_iff_coeff_zero]
    intro i hi
    have hni : ¬i≤n := by exact_mod_cast (not_le_of_gt hi)
    simp [local_coeff,hni]
  · simp [local_coeff, hn.ne', BLocal_zero]
def localRest (n : ℕ) : Local1009[X] :=
  localP n /ₘ standardFactor Local1009
def rationalRest (n : ℕ) : ℚ[X] :=
  rationalP n /ₘ standardFactor ℚ
theorem map_localRest_rat (n : ℕ) (hn : n≤420) :
    (localRest n).map toRat1009 = rationalRest n := by
  rw [localRest, map_divByMonic toRat1009 std_monic, map_localP_rat n hn,
    map_standard, rationalRest]
private theorem standard_degree : (standardFactor Local1009).degree = 4 := by
  unfold standardFactor
  rw [degree_mul, degree_pow, degree_pow, degree_X,
    show (X-1 : Local1009[X]).degree = 1 by simpa using
      (degree_X_sub_C (1 : Local1009))]
  norm_num
theorem localRest_monic (n : ℕ) (hn : 4≤n) : (localRest n).Monic := by
  have hl : (localP n).coeff n = 1 := by
    simp [local_coeff, (show n≠0 by omega), BLocal_zero]
  have hd : (standardFactor Local1009).degree ≤ (localP n).degree := by
    rw [standard_degree]
    have he := le_degree_of_ne_zero (show (localP n).coeff n ≠ 0 by simp [hl])
    exact (show (4 : WithBot ℕ) ≤ n by exact_mod_cast hn).trans he
  change (localP n /ₘ standardFactor Local1009).leadingCoeff = 1
  rw [leadingCoeff_divByMonic_of_monic std_monic hd]
  exact local_monic n (by omega)
private theorem local_dvd_of_monic_map_dvd {a b : Local1009[X]} (ha : a.Monic)
    (h : a.map toRat1009 ∣ b.map toRat1009) : a ∣ b := by
  have hr : (b.map toRat1009) %ₘ (a.map toRat1009) = 0 :=
    (modByMonic_eq_zero_iff_dvd (ha.map _)).mpr h
  rw [← map_modByMonic toRat1009 ha, ← Polynomial.map_zero toRat1009] at hr
  exact (modByMonic_eq_zero_iff_dvd ha).mp
    (Polynomial.map_injective toRat1009 toRat1009_injective hr)
private theorem isCoprime_rat_of_res {p q : Local1009[X]} (hp : p.Monic)
    (hc : IsCoprime (p.map residue1009) (q.map residue1009)) :
    IsCoprime (p.map toRat1009) (q.map toRat1009) := by
  classical
  by_contra hnc
  let g : ℚ[X] := EuclideanDomain.gcd (p.map toRat1009) (q.map toRat1009)
  have gp : g ∣ p.map toRat1009 := EuclideanDomain.gcd_dvd_left _ _
  have gq : g ∣ q.map toRat1009 := EuclideanDomain.gcd_dvd_right _ _
  have gn : ¬ IsUnit g := fun hu => hnc (EuclideanDomain.gcd_isUnit_iff.mp hu)
  have g0 : g ≠ 0 := ne_zero_of_dvd_ne_zero (hp.map toRat1009).ne_zero gp
  obtain ⟨h, hh⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd
      (R := Local1009) (K := ℚ) hp
      (show g ∣ p.map (algebraMap Local1009 ℚ) from gp)
  change h.map toRat1009 * C g.leadingCoeff = g at hh
  have gc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr g0
  have hm : h.Monic := by
    apply toRat1009_injective
    have hl := congrArg Polynomial.leadingCoeff hh
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_map_of_injective toRat1009_injective] at hl
    rw [map_one]
    exact mul_right_cancel₀ gc (hl.trans (one_mul _).symm)
  have ug : IsUnit (C g.leadingCoeff) := (gc.isUnit).map C
  have da : h.map toRat1009 ∣ g := ⟨_, hh.symm⟩
  have nhu : ¬IsUnit h := fun hu =>
    gn (hh ▸ (hu.map (mapRingHom toRat1009)).mul ug)
  have hdp := local_dvd_of_monic_map_dvd hm (da.trans gp)
  have hdq := local_dvd_of_monic_map_dvd hm (da.trans gq)
  have hr := hc.isUnit_of_dvd' (map_dvd residue1009 hdp) (map_dvd residue1009 hdq)
  have hz := natDegree_eq_zero_of_isUnit hr
  rw [hm.natDegree_map] at hz
  exact (hm.natDegree_pos_of_not_isUnit nhu).ne' hz
theorem actual_rational_coprime (mn : ℕ×ℕ) (hmn : mn ∈ pairs) :
    IsCoprime (rationalRest mn.1) (rationalRest mn.2) := by
  obtain ⟨hM,hN,_⟩ := all_forced_mod1009 mn hmn
  have hsmall : pairs.all (fun x => decide (4≤x.1 ∧ 4≤x.2)) = true := by decide +kernel
  have hguard : 4≤mn.1 ∧ 4≤mn.2 := of_decide_eq_true ((List.all_eq_true.mp hsmall) mn hmn)
  obtain ⟨U,V,hU,hV,hcop⟩ :=
    all_forced_from_residue_sequence bernResidue_zero bernResidue_recur mn hmn
  have eM : (localRest mn.1).map residue1009 = U := by
    rw [localRest, map_divByMonic residue1009 std_monic, map_localP_res, map_standard,hU]
    exact mul_divByMonic_cancel_left U std_monic
  have eN : (localRest mn.2).map residue1009 = V := by
    rw [localRest, map_divByMonic residue1009 std_monic, map_localP_res, map_standard,hV]
    exact mul_divByMonic_cancel_left V std_monic
  rw [← map_localRest_rat _ hM, ← map_localRest_rat _ hN]
  apply isCoprime_rat_of_res (localRest_monic _ hguard.1)
  rwa [eM,eN]
end H1.NegFinite
end
end

/- Source module: H1NegNewton. -/
section
namespace H1.NegFinite.Newton
open Finset
variable {F : Type*} [Field F]
theorem sum_ne_zero_of_unique_min (v : AddValuation F (WithTop ℚ)) {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (f : ι → F) {j : ι} (hj : j∈s)
    (hfin : v (f j) < ⊤)
    (hmin : ∀ i∈s, i≠j → v (f j) < v (f i)) :
    (∑ i ∈ s, f i) ≠ 0 := by
  have hr : v (f j) < v (∑ i ∈ s.erase j, f i) := by
    apply v.map_lt_sum' hfin
    intro i hi
    exact hmin i (mem_of_mem_erase hi) (ne_of_mem_erase hi)
  have hval := v.map_add_eq_of_lt_right hr
  rw [sum_erase_add _ _ hj] at hval
  intro hz
  rw [hz, v.map_zero] at hval
  exact hfin.ne hval.symm
variable (v : AddValuation F (WithTop ℚ)) (a : ℕ → F) (x : F)
    (δ : ℚ) (hx : v x = (δ : WithTop ℚ))
include hx
private theorem term (i : ℕ) :
    v (a i*x^i) = v (a i) + (((i:ℚ)*δ : ℚ) : WithTop ℚ) := by
  rw [v.map_mul, v.map_pow, hx, ← WithTop.coe_nsmul, nsmul_eq_mul]
private theorem term_ge (i : ℕ) (r : ℚ) (hr : (r : WithTop ℚ) ≤ v (a i)) :
    ((r + (i:ℚ)*δ : ℚ) : WithTop ℚ) ≤ v (a i*x^i) := by
  rw [term v a x δ hx, WithTop.coe_add]
  simpa [add_comm] using add_le_add_right hr (((i:ℚ)*δ : ℚ) : WithTop ℚ)
theorem negative_leading_tie {K H : ℕ} (hH : 0<H) (hHK : H≤K)
    (hδ : δ<0) (hroot : (∑ i∈range (K+1), a i*x^i)=0)
    (hlead : v (a K)=0) (hb : v (a (K-H)) = ((-1 : ℚ) : WithTop ℚ))
    (hmid : ∀ i, K-H < i → i<K → 0≤v (a i))
    (hlo : ∀ i, i<K-H → ((-1 : ℚ) : WithTop ℚ)≤v (a i)) :
    δ = -1/(H:ℚ) := by
  let b := K-H
  have hbK : b<K := by dsimp [b]; omega
  have hkval : v (a K*x^K) = (((K:ℚ)*δ : ℚ) : WithTop ℚ) := by
    rw [term v a x δ hx, hlead, zero_add]
  have hbval : v (a b*x^b) = ((-1 + (b:ℚ)*δ : ℚ) : WithTop ℚ) := by
    rw [term v a x δ hx, show v (a b) = ((-1 : ℚ) : WithTop ℚ) from hb,
      ← WithTop.coe_add]
  have mid (i : ℕ) (hbi : b < i) (hik : i<K) : v (a K*x^K) < v (a i*x^i) := by
    rw [hkval]
    apply lt_of_lt_of_le _ (term_ge v a x δ hx i 0 (by exact hmid i hbi hik))
    rw [WithTop.coe_lt_coe]
    have hq : (i:ℚ) < K := by exact_mod_cast hik
    simpa using mul_lt_mul_of_neg_right hq hδ
  have low (i : ℕ) (hib : i<b) : v (a b*x^b) < v (a i*x^i) := by
    rw [hbval]
    apply lt_of_lt_of_le _ (term_ge v a x δ hx i (-1) (hlo i hib))
    rw [WithTop.coe_lt_coe]
    have hq : (i:ℚ) < b := by exact_mod_cast hib
    simpa [add_comm] using add_lt_add_left (mul_lt_mul_of_neg_right hq hδ) (-1:ℚ)
  have tis : v (a K*x^K) = v (a b*x^b) := by
    rcases lt_trichotomy (v (a K*x^K)) (v (a b*x^b)) with hlt | he | hgt
    · exfalso
      apply sum_ne_zero_of_unique_min v (range (K+1)) (fun i => a i*x^i)
        (mem_range.mpr (Nat.lt_succ_self K)) (by rw [hkval]; exact WithTop.coe_lt_top _) _ hroot
      intro i hi hik
      have hik' : i<K := by have := mem_range.mp hi; omega
      rcases lt_trichotomy i b with h₁ | h₂ | h₃
      · exact hlt.trans (low i h₁)
      · rwa [h₂]
      · exact mid i h₃ hik'
    · exact he
    · exfalso
      apply sum_ne_zero_of_unique_min v (range (K+1)) (fun i => a i*x^i)
        (mem_range.mpr (by omega : b<K+1)) (by rw [hbval]; exact WithTop.coe_lt_top _) _ hroot
      intro i hi hib
      have hik' : i≤K := by have := mem_range.mp hi; omega
      rcases lt_or_eq_of_le hik' with hik | hik
      · rcases lt_or_gt_of_ne hib with h₁ | h₂
        · exact low i h₁
        · exact hgt.trans (mid i h₂ hik)
      · rwa [hik]
  rw [hkval,hbval, WithTop.coe_inj] at tis
  have hkq : (b:ℚ) = (K:ℚ) - (H:ℚ) := by
    dsimp [b]
    exact_mod_cast (Nat.cast_sub hHK : ((K-H : ℕ) : ℚ) = (K:ℚ) - (H:ℚ))
  rw [hkq] at tis
  rw [eq_div_iff (by exact_mod_cast hH.ne' : (H:ℚ)≠0)]
  nlinarith
theorem no_negative_root_of_integral_monic {K : ℕ}
    (hδ : δ<0) (hlead : v (a K)=0)
    (hothers : ∀ i<K, 0≤v (a i)) :
    (∑ i∈range (K+1), a i*x^i) ≠ 0 := by
  have hkval : v (a K*x^K) = (((K:ℚ)*δ : ℚ) : WithTop ℚ) := by
    rw [term v a x δ hx, hlead, zero_add]
  apply sum_ne_zero_of_unique_min v (range (K+1)) (fun i => a i*x^i)
    (mem_range.mpr (Nat.lt_succ_self K)) (by rw [hkval]; exact WithTop.coe_lt_top _)
  intro i hi hne
  have hi' : i<K := by have := mem_range.mp hi; omega
  rw [hkval]
  apply lt_of_lt_of_le _ (term_ge v a x δ hx i 0 (hothers i hi'))
  rw [WithTop.coe_lt_coe]
  have hiq : (i:ℚ)<K := by exact_mod_cast hi'
  simpa using mul_lt_mul_of_neg_right hiq hδ
omit a
theorem negative_leading_tie_polynomial (p : Polynomial F) {H : ℕ}
    (hH : 0<H) (hHK : H≤p.natDegree)
    (hδ : δ<0) (hroot : p.eval x=0)
    (hlead : v (p.coeff p.natDegree)=0)
    (hb : v (p.coeff (p.natDegree-H)) = ((-1 : ℚ) : WithTop ℚ))
    (hmid : ∀ i, p.natDegree-H < i → i<p.natDegree → 0≤v (p.coeff i))
    (hlo : ∀ i, i<p.natDegree-H → ((-1 : ℚ) : WithTop ℚ)≤v (p.coeff i)) :
    δ = -1/(H:ℚ) :=
  negative_leading_tie v p.coeff x δ hx hH hHK hδ
    ((Polynomial.eval_eq_sum_range x).symm.trans hroot) hlead hb hmid hlo
theorem no_negative_root_integral_polynomial (p : Polynomial F)
    (hδ : δ<0) (hlead : v (p.coeff p.natDegree)=0)
    (hothers : ∀ i<p.natDegree, 0≤v (p.coeff i)) :
    p.eval x ≠ 0 := by
  rw [Polynomial.eval_eq_sum_range]
  exact no_negative_root_of_integral_monic v p.coeff x δ hx hδ hlead hothers
end H1.NegFinite.Newton
end

/- Source module: H1NegCoeffVal. -/
section
namespace H1.NegFinite
open Polynomial
def ratV2 (r : ℚ) : WithTop ℚ :=
  if r=0 then ⊤ else (((padicValRat 2 r : ℤ) : ℚ) : WithTop ℚ)
private theorem ratV2_ge (r : ℚ) (n : ℤ) (h : n ≤ padicValRat 2 r) :
    (((n:ℤ):ℚ):WithTop ℚ) ≤ ratV2 r := by
  by_cases hz : r=0
  · simp [ratV2,hz]
  · rw [ratV2,if_neg hz,WithTop.coe_le_coe]
    exact_mod_cast h
theorem rationalP_coeff_zero (K : ℕ) : (rationalP K).coeff 0 = 0 := by
  simp [rationalP,Polynomial.coeff_bernoulli]
theorem rationalP_coeff_pos (K i : ℕ) (hi : 0 < i) (hiK : i ≤ K) :
    (rationalP K).coeff i = _root_.bernoulli (K-i) * (K.choose i : ℚ) := by
  simp [rationalP,Polynomial.coeff_bernoulli,Polynomial.coeff_C,hiK,hi.ne']
theorem rationalP_coeff_lead (K : ℕ) (hK : 0 < K) : (rationalP K).coeff K = 1 := by
  rw [rationalP_coeff_pos K K hK le_rfl]
  simp
theorem rationalP_degree_exact (K : ℕ) (hK : 0 < K) :
    (rationalP K).natDegree = K := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.2
    intro i hi
    have hi' : ¬ i ≤ K := by omega
    have hi0 : i ≠ 0 := by omega
    simp [rationalP,Polynomial.coeff_bernoulli,Polynomial.coeff_C,hi',hi0]
  · apply le_natDegree_of_ne_zero
    rw [rationalP_coeff_lead K hK]
    exact one_ne_zero
theorem centered_lead_ratV2 (K : ℕ) (hK : 0 < K) :
    ratV2 ((rationalP K).coeff K) = 0 := by
  rw [rationalP_coeff_lead K hK]
  simp [ratV2]
private theorem coeffVal_int (K i : ℕ) (hi : 0 < i) (hiK : i ≤ K)
    (hb : _root_.bernoulli (K-i) ≠ 0) :
    padicValRat 2 ((rationalP K).coeff i) =
      padicValRat 2 (_root_.bernoulli (K-i)) + padicValNat 2 (K.choose i) := by
  rw [rationalP_coeff_pos K i hi hiK,
    padicValRat.mul hb (by exact_mod_cast (Nat.choose_pos hiK).ne'), padicValRat.of_nat]
theorem centered_coeff_lower (K i : ℕ) (hiK : i < K) :
    ((-1 : ℚ) : WithTop ℚ) ≤ ratV2 ((rationalP K).coeff i) := by
  by_cases hi : i=0
  · subst i
    simp [rationalP_coeff_zero, ratV2]
  · have hip : 0 < i := by omega
    by_cases hb : _root_.bernoulli (K-i)=0
    · simp [rationalP_coeff_pos K i hip hiK.le,hb,ratV2]
    · have hval : -1 ≤ padicValRat 2 ((rationalP K).coeff i) := by
        rw [coeffVal_int K i hip hiK.le hb]
        have h := bernoulli_ratVal_lower (K-i)
        omega
      simpa only [Int.cast_neg,Int.cast_one] using ratV2_ge _ (-1) hval
theorem centered_middle_integral (t d i : ℕ) (hd : Odd d)
    (hlo : 2^t*d-2^t < i) (hhi : i < 2^t*d) :
    (0 : WithTop ℚ) ≤ ratV2 ((rationalP (2^t*d)).coeff i) := by
  let K := 2^t*d
  change K-2^t < i at hlo
  change i < K at hhi
  change (0 : WithTop ℚ) ≤ ratV2 ((rationalP K).coeff i)
  have hi : 0 < i := by omega
  by_cases hb : _root_.bernoulli (K-i)=0
  · simp [rationalP_coeff_pos K i hi hhi.le,hb,ratV2]
  · have hv := choose_val_lower K (K-i) (by omega) (by omega)
    rw [Nat.choose_symm hhi.le, show padicValNat 2 K=t from v2_twoPow_mul_odd t d hd] at hv
    have hvj := val2_lt_exponent_of_lt_twoPow (K-i) t (by omega) (by omega)
    have hvchoose : 1 ≤ padicValNat 2 (K.choose i) := by omega
    have hval : 0 ≤ padicValRat 2 ((rationalP K).coeff i) := by
      rw [coeffVal_int K i hi hhi.le hb]
      have h := bernoulli_ratVal_lower (K-i)
      omega
    simpa using ratV2_ge _ 0 hval
private theorem twoPow_even (t : ℕ) (ht : 0 < t) : Even (2^t : ℕ) := by
  obtain ⟨k,rfl⟩ : ∃ k, t=k+1 := ⟨t-1,by omega⟩
  exact ⟨2^k, by rw [pow_succ,mul_two]⟩
theorem centered_first_drop (t d : ℕ) (ht : 0 < t) (hd : Odd d) (hd1 : 1 < d) :
    ratV2 ((rationalP (2^t*d)).coeff (2^t*d-2^t)) = ((-1:ℚ):WithTop ℚ) := by
  let H := 2^t
  let K := H*d
  have hp : 0 < H := Nat.pow_pos (by decide)
  have hHK : H < K := by
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hd1 hp
  have hj : 0 < K-H := by omega
  have hJK : K-H ≤ K := by omega
  have h2 : 2 ≤ H := by
    change 2^1 ≤ 2^t
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hb : _root_.bernoulli (K-(K-H)) ≠ 0 := by
    rw [Nat.sub_sub_self hHK.le]
    exact bernoulli_even_ne_via_local H h2 (twoPow_even t ht)
  have hne : (rationalP K).coeff (K-H) ≠ 0 := by
    rw [rationalP_coeff_pos K (K-H) hj hJK]
    exact mul_ne_zero hb (by exact_mod_cast (Nat.choose_pos hJK).ne')
  change ratV2 ((rationalP K).coeff (K-H)) = _
  rw [ratV2,if_neg hne,coeffVal_int K (K-H) hj hJK hb,
    Nat.sub_sub_self hHK.le, Nat.choose_symm hHK.le,
    show padicValNat 2 (K.choose H)=0 from choose_at_twoPow_v2_zero t d hd,
    bernoulli_even_ratVal H h2 (twoPow_even t ht)]
  norm_num
theorem centered_pure_integral (t i : ℕ) (hi : i < 2^t) :
    (0 : WithTop ℚ) ≤ ratV2 ((rationalP (2^t)).coeff i) := by
  by_cases h0 : i=0
  · subst i
    simp [rationalP_coeff_zero,ratV2]
  · have hi' : 2^t*1-2^t < i := by simp; omega
    simpa only [Nat.mul_one] using
      centered_middle_integral t 1 i (by decide) hi' (by simpa using hi)
open Newton
theorem actual_centered_negative_root {F : Type*} [Field F]
    (f : ℚ →+* F) (v : AddValuation F (WithTop ℚ))
    (hv : ∀ r : ℚ, v (f r) = ratV2 r) (x : F) (δ : ℚ) (hx : v x=(δ:WithTop ℚ))
    (t d : ℕ) (ht : 0 < t) (hd : Odd d) (hd1 : 1 < d) (hδ : δ < 0)
    (hr : (rationalP (2^t*d)).eval₂ f x=0) :
    δ = -1/((2^t : ℕ) : ℚ) := by
  let H := 2^t
  let K := H*d
  have hp : 0 < H := Nat.pow_pos (by decide)
  have hHK : H ≤ K := by
    exact (Nat.mul_one H).symm.le.trans (Nat.mul_le_mul_left H (by omega : 1 ≤ d))
  have hK : 0 < K := hp.trans_le hHK
  change (rationalP K).eval₂ f x=0 at hr
  rw [Polynomial.eval₂_eq_sum_range, rationalP_degree_exact K hK] at hr
  apply negative_leading_tie v (fun i => f ((rationalP K).coeff i)) x δ hx hp hHK hδ hr
  · rw [hv,centered_lead_ratV2 K hK]
  · rw [hv]
    exact centered_first_drop t d ht hd hd1
  · intro i hi hj
    rw [hv]
    exact centered_middle_integral t d i hd hi hj
  · intro i hi
    rw [hv]
    exact centered_coeff_lower K i (hi.trans_le (Nat.sub_le _ _))
theorem actual_pure_no_negative_root {F : Type*} [Field F]
    (f : ℚ →+* F) (v : AddValuation F (WithTop ℚ))
    (hv : ∀ r : ℚ, v (f r) = ratV2 r) (x : F) (δ : ℚ) (hx : v x=(δ:WithTop ℚ))
    (t : ℕ) (hδ : δ < 0) : (rationalP (2^t)).eval₂ f x ≠ 0 := by
  have hp : 0 < (2^t:ℕ) := Nat.pow_pos (by decide)
  rw [Polynomial.eval₂_eq_sum_range, rationalP_degree_exact _ hp]
  apply no_negative_root_of_integral_monic v (fun i => f ((rationalP (2^t)).coeff i))
    x δ hx hδ
  · rw [hv,centered_lead_ratV2 _ hp]
  · intro i hi
    rw [hv]
    exact centered_pure_integral t i hi
end H1.NegFinite
end

/- Source module: H1NegPadic. -/
section
noncomputable section
namespace H1.NegFinite
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private def castTop : WithTop ℤ →+ WithTop ℚ := (Int.castAddHom ℚ).withTopMap
private theorem castTop_top : castTop ⊤ = ⊤ := rfl
private theorem castTop_coe (n : ℤ) : castTop (n : WithTop ℤ) = ((n : ℚ) : WithTop ℚ) := rfl
private theorem castTop_monotone : Monotone castTop := by
  intro a b hab
  induction a using WithTop.recTopCoe generalizing b with
  | top =>
    have e : b = ⊤ := top_le_iff.mp hab
    rw [e]
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top =>
      rw [castTop_top]
      exact le_top
    | coe b =>
      simp only [castTop_coe, WithTop.coe_le_coe] at hab ⊢
      exact_mod_cast hab
private def addValInt : AddValuation ℚ_[2] (WithTop ℤ) :=
  AddValuation.of (Padic.addValuationDef (p:=2))
    Padic.AddValuation.map_zero Padic.AddValuation.map_one
    Padic.AddValuation.map_add Padic.AddValuation.map_mul
def padicBaseVal : AddValuation ℚ_[2] (WithTop ℚ) :=
  addValInt.map castTop castTop_top castTop_monotone
theorem padicBaseVal_rat (r : ℚ) :
    padicBaseVal ((Rat.castHom ℚ_[2]) r) = ratV2 r := by
  change castTop (Padic.addValuationDef (r : ℚ_[2])) = ratV2 r
  by_cases hz : r=0
  · subst r
    simp [ratV2, castTop_top]
  · rw [Padic.addValuationDef, if_neg (Rat.cast_ne_zero.mpr hz), castTop_coe,
      Padic.valuation_ratCast,ratV2,if_neg hz]
theorem valuation_extension_rat {F : Type*} [Field F] (ι : ℚ_[2] →+* F)
    (v : AddValuation F (WithTop ℚ))
    (hv : ∀ q : ℚ_[2], v (ι q)=padicBaseVal q) (r : ℚ) :
    v ((ι.comp (Rat.castHom ℚ_[2])) r) = ratV2 r := by
  rw [RingHom.comp_apply,hv,padicBaseVal_rat]
theorem actual_centered_negative_root_padic_extension {F : Type*} [Field F]
    (ι : ℚ_[2] →+* F) (v : AddValuation F (WithTop ℚ))
    (hv : ∀ q : ℚ_[2], v (ι q)=padicBaseVal q)
    (x : F) (δ : ℚ) (hx : v x=(δ:WithTop ℚ))
    (t d : ℕ) (ht : 0 < t) (hd : Odd d) (hd1 : 1 < d) (hδ : δ < 0)
    (hr : (rationalP (2^t*d)).eval₂ (ι.comp (Rat.castHom ℚ_[2])) x=0) :
    δ = -1/((2^t : ℕ) : ℚ) :=
  actual_centered_negative_root _ v (valuation_extension_rat ι v hv) x δ hx t d ht hd hd1 hδ hr
theorem actual_pure_no_negative_root_padic_extension {F : Type*} [Field F]
    (ι : ℚ_[2] →+* F) (v : AddValuation F (WithTop ℚ))
    (hv : ∀ q : ℚ_[2], v (ι q)=padicBaseVal q)
    (x : F) (δ : ℚ) (hx : v x=(δ:WithTop ℚ))
    (t : ℕ) (hδ : δ < 0) :
    (rationalP (2^t)).eval₂ (ι.comp (Rat.castHom ℚ_[2])) x ≠ 0 :=
  actual_pure_no_negative_root _ v (valuation_extension_rat ι v hv) x δ hx t hδ
theorem common_negative_root_equal_scale_padic_extension {F : Type*} [Field F]
    (ι : ℚ_[2] →+* F) (v : AddValuation F (WithTop ℚ))
    (hv : ∀ q : ℚ_[2], v (ι q)=padicBaseVal q)
    (x : F) (δ : ℚ) (hx : v x=(δ:WithTop ℚ)) (hδ : δ < 0)
    (t u d e : ℕ) (ht : 0 < t) (hu : 0 < u) (hd : Odd d) (he : Odd e)
    (hr : (rationalP (2^t*d)).eval₂ (ι.comp (Rat.castHom ℚ_[2])) x=0)
    (hs : (rationalP (2^u*e)).eval₂ (ι.comp (Rat.castHom ℚ_[2])) x=0) :
    t=u := by
  have hd1 : 1<d := by
    by_contra hn
    have h1 : d=1 := by rcases hd with ⟨k,h⟩; omega
    apply actual_pure_no_negative_root_padic_extension ι v hv x δ hx t hδ
    simpa [h1] using hr
  have he1 : 1<e := by
    by_contra hn
    have h1 : e=1 := by rcases he with ⟨k,h⟩; omega
    apply actual_pure_no_negative_root_padic_extension ι v hv x δ hx u hδ
    simpa [h1] using hs
  have h₁ := actual_centered_negative_root_padic_extension ι v hv x δ hx t d ht hd hd1 hδ hr
  have h₂ := actual_centered_negative_root_padic_extension ι v hv x δ hx u e hu he he1 hδ hs
  have htN : (2^t : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have huN : (2^u : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have eqmul := (div_eq_div_iff
    (show ((2^t : ℕ) : ℚ)≠0 by exact_mod_cast htN)
    (show ((2^u : ℕ) : ℚ)≠0 by exact_mod_cast huN)).mp (h₁.symm.trans h₂)
  have hrpow : ((2^t : ℕ) : ℚ) = ((2^u : ℕ) : ℚ) := by linarith
  have hpow : (2^t : ℕ) = 2^u := by exact_mod_cast hrpow
  rcases lt_trichotomy t u with h | h | h
  · exact ((Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) h).ne hpow).elim
  · exact h
  · exact ((Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) h).ne hpow.symm).elim
end H1.NegFinite
end
end

/- Source module: H1NegNormLog. -/
section
noncomputable section
namespace H1.NegFinite
namespace NormLog
private theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
def realExponent (r : ℝ) : ℝ := -Real.log r / Real.log 2
theorem realExponent_one : realExponent 1 = 0 := by simp [realExponent]
theorem realExponent_mul {r s : ℝ} (hr : 0<r) (hs : 0<s) :
    realExponent (r*s) = realExponent r + realExponent s := by
  unfold realExponent
  rw [Real.log_mul hr.ne' hs.ne']
  ring
theorem realExponent_antitone {r s : ℝ} (hr : 0<r) (hrs : r≤s) :
    realExponent s ≤ realExponent r := by
  have H : Real.log r ≤ Real.log s := (Real.log_le_log_iff hr (hr.trans_le hrs)).mpr hrs
  exact div_le_div_of_nonneg_right (neg_le_neg H) log2_pos.le
theorem realExponent_two_zpow (k : ℤ) : realExponent ((2:ℝ)^k) = -(k:ℝ) := by
  unfold realExponent
  rw [Real.log_zpow, ← neg_mul, mul_div_assoc, div_self log2_pos.ne', mul_one]
theorem realExponent_rpow {r : ℝ} (hr : 0<r) (s : ℝ) :
    realExponent (r^s) = realExponent r * s := by
  unfold realExponent
  rw [Real.log_rpow hr]
  ring
variable {F : Type*} [Field F] (N : F → ℝ) (q : F → ℚ)
open scoped Classical in
def ofRationalExponent (x : F) : WithTop ℚ :=
  if x=0 then ⊤ else (q x : WithTop ℚ)
variable
  (hpos : ∀ {x}, x≠0 → 0<N x)
  (hone : N 1 = 1)
  (hmul : ∀ x y, N (x*y)=N x*N y)
  (hna : ∀ x y, N (x+y)≤max (N x) (N y))
  (hcert : ∀ {x}, x≠0 → (q x : ℝ)=realExponent (N x))
def valuation : AddValuation F (WithTop ℚ) :=
  AddValuation.of (ofRationalExponent q)
    (by simp [ofRationalExponent])
    (by
      rw [ofRationalExponent, if_neg one_ne_zero, ← WithTop.coe_zero, WithTop.coe_inj]
      have H := hcert (x:=1) one_ne_zero
      rw [hone, realExponent_one] at H
      exact_mod_cast H)
    (by
      intro x y
      by_cases hx : x=0
      · subst x
        rw [zero_add]
        simp [ofRationalExponent]
      by_cases hy : y=0
      · subst y
        rw [add_zero]
        simp [ofRationalExponent]
      by_cases hxy : x+y=0
      · simp [ofRationalExponent, hxy]
      rw [ofRationalExponent, if_neg hx, ofRationalExponent, if_neg hy, ofRationalExponent,
        if_neg hxy]
      rcases le_total (N x) (N y) with h | h
      · refine (min_le_right _ _).trans (WithTop.coe_le_coe.mpr ?_)
        have B := hna x y
        rw [max_eq_right h] at B
        have C := realExponent_antitone (hpos hxy) B
        rw [← hcert hy, ← hcert hxy] at C
        exact_mod_cast C
      · refine (min_le_left _ _).trans (WithTop.coe_le_coe.mpr ?_)
        have B := hna x y
        rw [max_eq_left h] at B
        have C := realExponent_antitone (hpos hxy) B
        rw [← hcert hx, ← hcert hxy] at C
        exact_mod_cast C)
    (by
      intro x y
      by_cases hx : x=0
      · simp [hx, ofRationalExponent]
      by_cases hy : y=0
      · simp [hy, ofRationalExponent]
      rw [ofRationalExponent, if_neg (mul_ne_zero hx hy), ofRationalExponent, if_neg hx,
        ofRationalExponent, if_neg hy, ← WithTop.coe_add, WithTop.coe_inj]
      have C := hcert (mul_ne_zero hx hy)
      rw [hmul, realExponent_mul (hpos hx) (hpos hy), ← hcert hx, ← hcert hy] at C
      exact_mod_cast C)
@[simp]
theorem valuation_apply (x : F) :
    valuation N q hpos hone hmul hna hcert x = ofRationalExponent q x := rfl
end NormLog
end H1.NegFinite
end
end

/- Source module: H1NegClosure. -/
section
noncomputable section
namespace H1.NegFinite
open Polynomial
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev TwoAdicClosure := AlgebraicClosure ℚ_[2]
local instance : Algebra.IsAlgebraic ℚ_[2] TwoAdicClosure := AlgebraicClosure.isAlgebraic _
private abbrev closureNorm : TwoAdicClosure → ℝ := spectralNorm ℚ_[2] TwoAdicClosure
def closureExponent (x : TwoAdicClosure) : ℚ :=
  (Padic.valuation ((minpoly ℚ_[2] x).coeff 0) : ℚ) / ((minpoly ℚ_[2] x).natDegree : ℚ)
private theorem closure_const_nonzero {x : TwoAdicClosure} (hx : x ≠ 0) :
    (minpoly ℚ_[2] x).coeff 0 ≠ 0 :=
  minpoly.coeff_zero_ne_zero (Algebra.IsAlgebraic.isAlgebraic x).isIntegral hx
private theorem closure_norm_pos {x : TwoAdicClosure} (hx : x≠0) : 0<closureNorm x := by
  rw [show closureNorm x =
    ‖(minpoly ℚ_[2] x).coeff 0‖ ^ (1 / ((minpoly ℚ_[2] x).natDegree : ℝ)) from
      spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow _ _ _]
  exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (closure_const_nonzero hx)) _
private theorem closure_norm_mul (x y : TwoAdicClosure) :
    closureNorm (x*y) = closureNorm x * closureNorm y := by
  simpa only [spectralMulAlgNorm_def] using map_mul (spectralMulAlgNorm ℚ_[2] TwoAdicClosure) x y
private theorem closure_exponent_cert {x : TwoAdicClosure} (hx : x ≠ 0) :
    (closureExponent x : ℝ) = NormLog.realExponent (closureNorm x) := by
  have h0 := closure_const_nonzero hx
  rw [show closureNorm x =
    ‖(minpoly ℚ_[2] x).coeff 0‖ ^ (1 / ((minpoly ℚ_[2] x).natDegree : ℝ)) from
      spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow _ _ _,
    NormLog.realExponent_rpow (norm_pos_iff.mpr h0),
    Padic.norm_eq_zpow_neg_valuation h0]
  norm_num only [Nat.cast_ofNat]
  rw [NormLog.realExponent_two_zpow, Int.cast_neg, neg_neg]
  push_cast [closureExponent]
  ring
def closureVal : AddValuation TwoAdicClosure (WithTop ℚ) :=
  NormLog.valuation closureNorm closureExponent closure_norm_pos spectralNorm_one closure_norm_mul
    isNonarchimedean_spectralNorm closure_exponent_cert
theorem closureVal_of_ne_zero {x : TwoAdicClosure} (hx : x≠0) :
    closureVal x = (closureExponent x : WithTop ℚ) := by
  change NormLog.ofRationalExponent closureExponent x = _
  exact if_neg hx
theorem closureVal_extends (r : ℚ_[2]) :
    closureVal (algebraMap ℚ_[2] TwoAdicClosure r) = padicBaseVal r := by
  by_cases hr : r=0
  · rw [hr, map_zero, closureVal.map_zero, padicBaseVal.map_zero]
  have hr' : algebraMap ℚ_[2] TwoAdicClosure r ≠ 0 := by
    simpa only [map_zero] using (algebraMap ℚ_[2] TwoAdicClosure).injective.ne hr
  have h := closure_exponent_cert hr'
  rw [show closureNorm (algebraMap ℚ_[2] TwoAdicClosure r) = ‖r‖ from spectralNorm_extends r,
    Padic.norm_eq_zpow_neg_valuation hr] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [NormLog.realExponent_two_zpow, Int.cast_neg, neg_neg] at h
  have hc : closureExponent (algebraMap ℚ_[2] TwoAdicClosure r) = (r.valuation : ℚ) := by
    exact_mod_cast h
  rw [closureVal_of_ne_zero hr', hc]
  change _ = (Int.castAddHom ℚ).withTopMap (Padic.addValuationDef r)
  rw [Padic.addValuationDef, if_neg hr]
  rfl
abbrev closureRat : ℚ →+* TwoAdicClosure :=
  (algebraMap ℚ_[2] TwoAdicClosure).comp (Rat.castHom ℚ_[2])
theorem closureVal_rat (r : ℚ) : closureVal (closureRat r) = ratV2 r :=
  valuation_extension_rat _ _ closureVal_extends r
theorem actual_centered_negative_root_closure (x : TwoAdicClosure)
    (t d : ℕ) (ht : 0<t) (hd : Odd d) (hd1 : 1<d)
    (hneg : closureVal x < 0)
    (hr : (rationalP (2^t*d)).eval₂ closureRat x=0) :
    closureVal x = ((-1/((2^t : ℕ):ℚ) : ℚ) : WithTop ℚ) := by
  have hx : x≠0 := by
    rintro rfl
    rw [closureVal.map_zero] at hneg
    exact (not_top_lt hneg)
  have hval := closureVal_of_ne_zero hx
  have hδ : closureExponent x < 0 := by
    rw [hval, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hneg
    exact hneg
  rw [hval, actual_centered_negative_root_padic_extension _ _ closureVal_extends
    x (closureExponent x) hval t d ht hd hd1 hδ hr]
theorem actual_pure_roots_integral_closure (x : TwoAdicClosure) (t : ℕ)
    (hr : (rationalP (2^t)).eval₂ closureRat x=0) :
    0 ≤ closureVal x := by
  by_contra! hneg
  have hx : x≠0 := by
    rintro rfl
    rw [closureVal.map_zero] at hneg
    exact (not_top_lt hneg)
  have hval := closureVal_of_ne_zero hx
  rw [hval, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hneg
  exact actual_pure_no_negative_root_padic_extension _ _ closureVal_extends
    x (closureExponent x) hval t hneg hr
theorem common_negative_root_equal_scale_closure (x : TwoAdicClosure)
    (t u d e : ℕ) (ht : 0<t) (hu : 0<u) (hd : Odd d) (he : Odd e)
    (hneg : closureVal x < 0)
    (hr : (rationalP (2^t*d)).eval₂ closureRat x=0)
    (hs : (rationalP (2^u*e)).eval₂ closureRat x=0) :
    t=u := by
  have hx : x≠0 := by
    rintro rfl
    rw [closureVal.map_zero] at hneg
    exact (not_top_lt hneg)
  have hval := closureVal_of_ne_zero hx
  rw [hval, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hneg
  exact common_negative_root_equal_scale_padic_extension _ _ closureVal_extends
    x (closureExponent x) hval hneg t u d e ht hu hd he hr hs
theorem common_factor_roots_integral_of_different_scale (D : ℚ[X]) (x : TwoAdicClosure)
    (t u d e : ℕ) (ht : 0<t) (hu : 0<u) (hd : Odd d) (he : Odd e) (htu : t≠u)
    (hr : D ∣ rationalP (2^t*d)) (hs : D ∣ rationalP (2^u*e))
    (hx : D.eval₂ closureRat x=0) :
    0≤closureVal x := by
  obtain ⟨R,hR⟩ := hr
  obtain ⟨S,hS⟩ := hs
  have hrootR : (rationalP (2^t*d)).eval₂ closureRat x=0 := by
    rw [hR, eval₂_mul, hx, zero_mul]
  have hrootS : (rationalP (2^u*e)).eval₂ closureRat x=0 := by
    rw [hS, eval₂_mul, hx, zero_mul]
  by_contra! hneg
  exact htu (common_negative_root_equal_scale_closure x t u d e ht hu hd he hneg hrootR hrootS)
theorem actual_integral_common_root_of_different_scale (D : ℚ[X]) (hD : D.degree≠0)
    (t u d e : ℕ) (ht : 0<t) (hu : 0<u) (hd : Odd d) (he : Odd e) (htu : t≠u)
    (hr : D ∣ rationalP (2^t*d)) (hs : D ∣ rationalP (2^u*e)) :
    ∃ x : TwoAdicClosure, D.eval₂ closureRat x=0 ∧ 0≤closureVal x ∧
      (rationalP (2^t*d)).eval₂ closureRat x=0 ∧
      (rationalP (2^u*e)).eval₂ closureRat x=0 := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_eval₂_eq_zero closureRat D hD
  refine ⟨x,hx,common_factor_roots_integral_of_different_scale D x t u d e ht hu hd he htu hr hs hx,?_,?_⟩
  · obtain ⟨R,hR⟩ := hr
    rw [hR, eval₂_mul, hx, zero_mul]
  · obtain ⟨S,hS⟩ := hs
    rw [hS, eval₂_mul, hx, zero_mul]
end H1.NegFinite
end
end

/- Source module: H1NegFiniteLog. -/
section
noncomputable section
namespace H1.NegFinite
open Finset
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
theorem v2_nat_le_pred (n : ℕ) (hn : 0<n) : padicValNat 2 n ≤ n-1 := by
  have h := Nat.le_of_dvd hn (pow_padicValNat_dvd (p:=2) (n:=n))
  have h' := (Nat.lt_two_pow_self (n:=padicValNat 2 n)).trans_le h
  omega
theorem closureVal_nat {n : ℕ} (hn : n≠0) :
    closureVal (closureRat (n:ℚ)) = (((padicValNat 2 n : ℕ):ℚ):WithTop ℚ) := by
  rw [closureVal_rat, ratV2, if_neg (by exact_mod_cast hn : (n:ℚ)≠0), padicValRat.of_nat]
  simp
def finiteLogTerm (z : TwoAdicClosure) (n : ℕ) : TwoAdicClosure :=
  (-1)^(n+1) * z^n / closureRat (n:ℚ)
def finitePrincipalLog (z : TwoAdicClosure) (k : ℕ) : TwoAdicClosure :=
  ∑ n∈Icc 1 k, finiteLogTerm z n
theorem finiteLogTerm_val {z : TwoAdicClosure} {q : ℚ} (hz : closureVal z=(q:WithTop ℚ))
    {n : ℕ} (hn : 0<n) :
    closureVal (finiteLogTerm z n) =
      ((((n:ℚ)*q - (padicValNat 2 n : ℚ) : ℚ)):WithTop ℚ) := by
  unfold finiteLogTerm
  rw [closureVal.map_div, closureVal.map_mul, closureVal.map_pow, closureVal.map_neg,
    closureVal.map_one, nsmul_zero, zero_add, closureVal.map_pow, hz,
    ← WithTop.coe_nsmul, nsmul_eq_mul, closureVal_nat (Nat.ne_of_gt hn), ← WithTop.LinearOrderedAddCommGroup.coe_sub]
theorem finitePrincipalLog_val {z : TwoAdicClosure} {q : ℚ} (hz : closureVal z=(q:WithTop ℚ))
    (hq : 1<q) {k : ℕ} (hk : 1≤k) :
    closureVal (finitePrincipalLog z k) = (q:WithTop ℚ) := by
  have hj : 1∈Icc 1 k := mem_Icc.mpr ⟨le_rfl,hk⟩
  have hterm1 : finiteLogTerm z 1 = z := by
    unfold finiteLogTerm
    simp
  have htail : (q:WithTop ℚ) < closureVal (∑ n∈(Icc 1 k).erase 1, finiteLogTerm z n) := by
    apply closureVal.map_lt_sum' (WithTop.coe_lt_top _)
    intro n hn
    have hnN : 1<n :=
      lt_of_le_of_ne (mem_Icc.mp (mem_of_mem_erase hn)).1 (ne_of_mem_erase hn).symm
    rw [finiteLogTerm_val hz (by omega : 0<n), WithTop.coe_lt_coe]
    have h1 : ((padicValNat 2 n : ℕ):ℚ) ≤ (n:ℚ)-1 := by
      have hh := v2_nat_le_pred n (by omega)
      have hh' : ((padicValNat 2 n : ℕ):ℚ) ≤ ((n-1 : ℕ):ℚ) := by exact_mod_cast hh
      rw [Nat.cast_sub (by omega : 1≤n)] at hh'
      simpa only [Nat.cast_one] using hh'
    have h2 : 1<(n:ℚ) := by exact_mod_cast hnN
    nlinarith [mul_pos (sub_pos.mpr h2) (sub_pos.mpr hq)]
  have heq := closureVal.map_add_eq_of_lt_right
    (show closureVal (finiteLogTerm z 1) <
      closureVal (∑ n∈(Icc 1 k).erase 1, finiteLogTerm z n) by rw [hterm1,hz]; exact htail)
  rw [sum_erase_add _ _ hj, hterm1, hz] at heq
  exact heq
private theorem closureVal_odd_nat {d : ℕ} (hd : Odd d) : closureVal (closureRat (d:ℚ)) = 0 := by
  have H : padicValNat 2 d=0 := by simpa using v2_twoPow_mul_odd 0 d hd
  rw [closureVal_nat (by rcases hd with ⟨r,hr⟩; omega),H]
  simp
theorem finiteCorrection_val {Q : TwoAdicClosure} {d k : ℕ}
    (hd : Odd d) (hd1 : 1<d) (hk : 1≤k) (hQ : closureVal Q=((d:ℚ):WithTop ℚ)) :
    closureVal (finitePrincipalLog (-Q) k / closureRat (d:ℚ)) = ((d:ℚ):WithTop ℚ) := by
  have hn : closureVal (-Q)=((d:ℚ):WithTop ℚ) := (closureVal.map_neg Q).trans hQ
  rw [closureVal.map_div, finitePrincipalLog_val hn (by exact_mod_cast hd1) hk,
    closureVal_odd_nat hd, sub_zero]
theorem finiteCorrection_diff_val {Q R : TwoAdicClosure} {d e k m : ℕ}
    (hd : Odd d) (he : Odd e) (hd1 : 1<d) (hde : d<e)
    (hk : 1≤k) (hm : 1≤m)
    (hQ : closureVal Q=((d:ℚ):WithTop ℚ)) (hR : closureVal R=((e:ℚ):WithTop ℚ)) :
    closureVal (finitePrincipalLog (-R) m / closureRat (e:ℚ) -
      finitePrincipalLog (-Q) k / closureRat (d:ℚ)) = ((d:ℚ):WithTop ℚ) := by
  have hvd := finiteCorrection_val hd hd1 hk hQ
  have hve := finiteCorrection_val he (hd1.trans hde) hm hR
  rw [sub_eq_add_neg, closureVal.map_add_eq_of_lt_right]
  · rw [closureVal.map_neg,hvd]
  · rw [closureVal.map_neg,hvd,hve,WithTop.coe_lt_coe]
    exact_mod_cast hde
end H1.NegFinite
end
end

/- Source module: H1NegLogShell. -/
section
noncomputable section
namespace H1.NegFinite
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
theorem closureVal_two : closureVal (closureRat 2) = 1 := by
  have h2 : padicValRat 2 (2:ℚ) = 1 := by
    simpa using (padicValRat.self (p:=2) (by decide))
  rw [closureVal_rat,ratV2,if_neg (by norm_num : (2:ℚ)≠0),h2]
  rfl
private theorem val_neg_one_six : closureVal (closureRat (-1/6)) = ((-1:ℚ):WithTop ℚ) := by
  have h6 : closureVal (closureRat 6) = 1 := by
    have he : (6:ℚ) = 2*3 := by norm_num
    have h3 : closureVal (closureRat 3) = 0 := by
      have h : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      rw [show (3:ℚ)=((3:ℕ):ℚ) by norm_num, closureVal_nat (by decide),h]
      simp
    rw [he,map_mul,closureVal.map_mul,closureVal_two,h3,add_zero]
  rw [map_div₀,map_neg,map_one,closureVal.map_div,closureVal.map_neg,closureVal.map_one,h6]
  rw [← WithTop.coe_zero,← WithTop.coe_one,← WithTop.LinearOrderedAddCommGroup.coe_sub]
  norm_num
theorem inv_square_gap_val {y : TwoAdicClosure} {q : ℚ}
    (hy : closureVal y=(q:WithTop ℚ)) (hq0 : 0<q) (hq1 : q<1) :
    closureVal (1 - ((1+y)^2)⁻¹) = ((2*q:ℚ):WithTop ℚ) := by
  have hA : closureVal (1+y) = 0 := by
    rw [closureVal.map_add_eq_of_lt_left (show closureVal 1 < closureVal y by
      rw [closureVal.map_one,hy,← WithTop.coe_zero,WithTop.coe_lt_coe]; exact hq0),
      closureVal.map_one]
  have hAn : 1+y ≠ 0 := by
    apply closureVal.ne_top_iff.mp
    rw [hA,← WithTop.coe_zero]; exact WithTop.coe_ne_top
  have hAy : closureVal (closureRat 2+y) = (q:WithTop ℚ) := by
    rw [closureVal.map_add_eq_of_lt_right (show closureVal y < closureVal (closureRat 2) by
      rw [hy,closureVal_two,← WithTop.coe_one,WithTop.coe_lt_coe]; exact hq1),hy]
  have hid : 1 - ((1+y)^2)⁻¹ = y*(closureRat 2+y)/(1+y)^2 := by
    have h2 : closureRat 2=(2:TwoAdicClosure) := map_ofNat _ _
    rw [h2]
    field_simp [hAn]; ring
  rw [hid,closureVal.map_div,closureVal.map_mul,closureVal.map_pow,hA,nsmul_zero,sub_zero,
    hAy,hy,← WithTop.coe_add]
  congr 1
  ring
theorem inv_power_gap_val_lower {y : TwoAdicClosure} {q : ℚ}
    (hy : closureVal y=(q:WithTop ℚ)) (hq : 0<q) (n : ℕ) :
    (q:WithTop ℚ) ≤ closureVal (1 - ((1+y)^n)⁻¹) := by
  let A := 1+y
  have hA : closureVal A=0 := by
    dsimp [A]
    apply (closureVal.map_add_eq_of_lt_left ?_).trans closureVal.map_one
    rw [closureVal.map_one,hy,← WithTop.coe_zero,WithTop.coe_lt_coe]
    exact hq
  have hAn : A≠0 := by
    apply closureVal.ne_top_iff.mp
    rw [hA,← WithTop.coe_zero]
    exact WithTop.coe_ne_top
  have hPow (k : ℕ) : closureVal (A^k)=0 := by rw [closureVal.map_pow,hA,nsmul_zero]
  have hind (k : ℕ) : (q:WithTop ℚ) ≤ closureVal (A^k-1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he : A^(k+1)-1=(A^k-1)+A^k*y := by
        rw [pow_succ,show A=1+y from rfl]; ring
      have hyv : closureVal (A^k*y)=(q:WithTop ℚ) := by
        rw [closureVal.map_mul,hPow,hy,zero_add]
      rw [he]
      exact (le_min ih hyv.ge).trans (closureVal.map_add _ _)
  change (q:WithTop ℚ) ≤ closureVal (1 - (A^n)⁻¹)
  have hE : 1-(A^n)⁻¹=(A^n-1)/(A^n) := by field_simp [hAn]
  rw [hE,closureVal.map_div,hPow,sub_zero]
  exact hind n
theorem quadratic_log_leader_val {y : TwoAdicClosure} {q : ℚ}
    (hy : closureVal y=(q:WithTop ℚ)) (hq0 : 0<q) (hq1 : q<1) :
    closureVal (closureRat (-1/6) * y^2 * (1-((1+y)^2)⁻¹)) =
      ((-1+4*q:ℚ):WithTop ℚ) := by
  rw [closureVal.map_mul,closureVal.map_mul, val_neg_one_six,closureVal.map_pow,hy,
      ← WithTop.coe_nsmul,nsmul_eq_mul,inv_square_gap_val hy hq0 hq1,
      ← WithTop.coe_add,← WithTop.coe_add]
  congr 1
  push_cast
  ring
theorem no_exact_log_shell_ge_three (d s t : ℕ) (ht : 3≤t) :
    (d:ℚ) ≠ (s:ℚ)+2*(t:ℚ)-1+4/((2^t:ℕ):ℚ) := by
  intro he
  have H : (8:ℕ)≤2^t := by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) ht
  have HQ : (8:ℚ)≤((2^t:ℕ):ℚ) := by exact_mod_cast H
  have H0 : (0:ℚ)<((2^t:ℕ):ℚ) := by linarith
  have h1 : 0 < 4/((2^t:ℕ):ℚ) := div_pos (by norm_num) H0
  have h2 : 4/((2^t:ℕ):ℚ) < 1 := (div_lt_iff₀ H0).mpr (by linarith)
  have h3 : ((s:ℤ)+2*(t:ℤ)-1 : ℤ) < d := by exact_mod_cast (show (s:ℚ)+2*(t:ℚ)-1 < d by linarith)
  have h4 : (d:ℤ) < (s:ℤ)+2*(t:ℤ) := by exact_mod_cast (show (d:ℚ) < (s:ℚ)+2*(t:ℚ) by linarith)
  omega
end H1.NegFinite
end
end

/- Source module: H1NegLogDuplication. -/
section
noncomputable section
namespace H1.NegFinite
open Polynomial Finset
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
def logSourceCoeff (n j : ℕ) : ℚ :=
  (2:ℚ)^j * _root_.bernoulli j * (n.choose j : ℚ)
def logSource (n : ℕ) (y : TwoAdicClosure) : TwoAdicClosure :=
  ∑ j ∈ range (n+1), closureRat (logSourceCoeff n j) * y^j
theorem logSourceCoeff_zero (n : ℕ) : logSourceCoeff n 0=1 := by
  simp [logSourceCoeff,_root_.bernoulli_zero]
theorem logSourceCoeff_val_lower (n j : ℕ) (hj : 0<j) :
    (((j:ℚ)-1:ℚ):WithTop ℚ) ≤ closureVal (closureRat (logSourceCoeff n j)) := by
  have hp : (2:ℚ)≠0 := by norm_num
  have htwo : padicValRat 2 (2:ℚ)=1 := by
    simpa using padicValRat.self (p:=2) (by decide)
  rw [closureVal_rat]
  by_cases hc : logSourceCoeff n j=0
  · simp [hc, ratV2]
  have hs : (2:ℚ)^j * _root_.bernoulli j ≠ 0 := by
    intro H
    apply hc
    unfold logSourceCoeff
    rw [H,zero_mul]
  have hb := (mul_ne_zero_iff.mp hs).2
  have hd : (n.choose j:ℚ) ≠ 0 := by
    intro H
    exact hc (by rw [logSourceCoeff,H,mul_zero])
  rw [ratV2,if_neg hc,WithTop.coe_le_coe,logSourceCoeff,padicValRat.mul hs hd,
    padicValRat.mul (pow_ne_zero _ hp) hb,padicValRat.pow,padicValRat.of_nat (n:=n.choose j),htwo,mul_one]
  have Hlow := bernoulli_ratVal_lower j
  have hi : (j:ℤ)-1 ≤ (j:ℤ) + padicValRat 2 (_root_.bernoulli j) +
      (padicValNat 2 (n.choose j):ℤ) := by omega
  exact_mod_cast hi
theorem logSourceScalar_integral (j : ℕ) (hj : 0<j) :
    0 ≤ closureVal (closureRat ((2:ℚ)^j * _root_.bernoulli j / (j.factorial:ℚ))) := by
  have hp : (2:ℚ)≠0 := by norm_num
  have htwo : padicValRat 2 (2:ℚ)=1 := by
    simpa using padicValRat.self (p:=2) (by decide)
  rw [closureVal_rat]
  by_cases hb : _root_.bernoulli j=0
  · simp [hb, ratV2]
  have hs := mul_ne_zero (pow_ne_zero j hp) hb
  have hn : (j.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [ratV2,if_neg (div_ne_zero hs hn), ← WithTop.coe_zero, WithTop.coe_le_coe,
    padicValRat.div hs hn,padicValRat.mul (pow_ne_zero _ hp) hb,padicValRat.pow,
    padicValRat.of_nat (n:=j.factorial),htwo,mul_one]
  have hfact := padicValNat_factorial_lt_of_ne_zero (p:=2) hj.ne'
  have Hlow := bernoulli_ratVal_lower j
  have hi : 0 ≤ (j:ℤ) + padicValRat 2 (_root_.bernoulli j) -
      (padicValNat 2 j.factorial:ℤ) := by omega
  exact_mod_cast hi
theorem logSource_principal (n : ℕ) {y : TwoAdicClosure} (hy : 0<closureVal y) :
    0<closureVal (logSource n y-1) := by
  by_cases hyz : y=0
  · subst y
    have hj : 0 ∈ range (n+1) := by simp
    unfold logSource
    rw [← sum_erase_add _ _ hj, logSourceCoeff_zero]
    simp only [map_one,pow_zero,mul_one,add_sub_cancel_right]
    rw [show (∑ j ∈ (range (n+1)).erase 0, closureRat (logSourceCoeff n j) * (0:TwoAdicClosure)^j)=0 from ?_,
      closureVal.map_zero]
    · rw [← WithTop.coe_zero]
      exact WithTop.coe_lt_top _
    · apply sum_eq_zero
      intro j hj
      rw [zero_pow (ne_of_mem_erase hj),mul_zero]
  have hval := closureVal_of_ne_zero hyz
  have hq : 0<closureExponent y := by
    rwa [hval,← WithTop.coe_zero,WithTop.coe_lt_coe] at hy
  have hj : 0 ∈ range (n+1) := by simp
  unfold logSource
  rw [← sum_erase_add _ _ hj,logSourceCoeff_zero]
  simp only [map_one,pow_zero,mul_one,add_sub_cancel_right]
  apply closureVal.map_lt_sum' (by rw [← WithTop.coe_zero]; exact WithTop.coe_lt_top _)
  intro j hj
  have hp : 0<j := Nat.pos_of_ne_zero (ne_of_mem_erase hj)
  rw [closureVal.map_mul,closureVal.map_pow,hval,← WithTop.coe_nsmul,nsmul_eq_mul]
  have hJ : (0:ℚ)<j := by exact_mod_cast hp
  have hJ1 : (0:ℚ)≤j-1 := sub_nonneg.mpr (by exact_mod_cast hp)
  have h1 : (0:WithTop ℚ) ≤ closureVal (closureRat (logSourceCoeff n j)) := by
    rw [← WithTop.coe_zero]
    exact (WithTop.coe_le_coe.mpr hJ1).trans (logSourceCoeff_val_lower n j hp)
  have h2 : (0:WithTop ℚ) < (((j:ℚ)*closureExponent y:ℚ):WithTop ℚ) := by
    rw [← WithTop.coe_zero,WithTop.coe_lt_coe]
    exact mul_pos hJ hq
  apply h2.trans_le
  simpa only [zero_add] using add_le_add_left h1 (((j:ℚ)*closureExponent y:ℚ):WithTop ℚ)
theorem logSource_unitVal (n : ℕ) {y : TwoAdicClosure} (hy : 0<closureVal y) :
    closureVal (logSource n y)=0 := by
  have hh := logSource_principal n hy
  nth_rw 1 [← sub_add_cancel (logSource n y) 1]
  rw [closureVal.map_add_eq_of_lt_right (by rwa [closureVal.map_one]),closureVal.map_one]
theorem logSource_ne_zero (n : ℕ) {y : TwoAdicClosure} (hy : 0<closureVal y) :
    logSource n y≠0 := by
  apply closureVal.ne_top_iff.mp
  rw [logSource_unitVal n hy,← WithTop.coe_zero]
  exact WithTop.coe_ne_top
private theorem inverse_scale {K : Type*} [Field K] (x : K) (hx : x≠0)
    (n j : ℕ) (hj : j≤n) : x^n * (x⁻¹)^j=x^(n-j) := by
  nth_rw 1 [← Nat.sub_add_cancel hj]
  rw [pow_add,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hx),mul_one]
private theorem logSource_scaled (n : ℕ) (x : TwoAdicClosure) (hx : x≠0) :
    ∑ j ∈ range (n+1), closureRat (logSourceCoeff n j)*x^(n-j) = x^n * logSource n x⁻¹ := by
  rw [logSource,mul_sum]
  apply sum_congr rfl
  intro j hj
  have h := inverse_scale x hx n j (Nat.lt_succ_iff.mp (mem_range.mp hj))
  rw [← h]
  ac_rfl
private theorem logSource_algebraMap_eq : (algebraMap ℚ TwoAdicClosure) = closureRat := by
  exact Subsingleton.elim _ _
theorem logSource_root_identity (n : ℕ) (x : TwoAdicClosure) (hx : x≠0)
    (h1x : 1+x≠0) (hr : (rationalP n).eval₂ closureRat x=0) :
    logSource n x⁻¹+(1+x⁻¹)^n*logSource n (x⁻¹/(1+x⁻¹)) =
      closureRat (2*_root_.bernoulli n)*(x⁻¹)^n := by
  have hdup := H2Bernoulli.bernoulli_duplication_aeval n x
  rw [aeval_def,logSource_algebraMap_eq] at hdup
  have l1 := logSource_scaled n x hx
  have l2 := logSource_scaled n (1+x) h1x
  change closureRat 2 * (Polynomial.bernoulli n).eval₂ closureRat x =
      (∑ j ∈ range (n+1), closureRat (logSourceCoeff n j)*x^(n-j))+
      ∑ j ∈ range (n+1), closureRat (logSourceCoeff n j)*(1+x)^(n-j) at hdup
  rw [l1,l2] at hdup
  have hroot : (Polynomial.bernoulli n).eval₂ closureRat x = closureRat (_root_.bernoulli n) := by
    simpa only [rationalP, eval₂_sub, eval₂_C,sub_eq_zero] using hr
  have hA : 1+x=x*(1+x⁻¹) := by rw [mul_add,mul_one,mul_inv_cancel₀ hx,add_comm]
  have hAy : (1+x)⁻¹=x⁻¹/(1+x⁻¹) := by rw [hA,mul_inv_rev,div_eq_mul_inv,mul_comm]
  rw [hroot,← map_mul,hAy] at hdup
  conv at hdup => rhs; arg 2; arg 1; rw [hA,mul_pow]
  rw [mul_assoc,← mul_add] at hdup
  have hfinal := congrArg (fun z : TwoAdicClosure => (x⁻¹)^n*z) hdup
  simp only [← mul_assoc,← mul_pow,inv_mul_cancel₀ hx,one_pow,one_mul] at hfinal
  exact hfinal.symm.trans (mul_comm _ _)
def logCorrection (n : ℕ) (y : TwoAdicClosure) : TwoAdicClosure :=
  closureRat (2*_root_.bernoulli n)*y^n / logSource n y
private theorem closureVal_doubleBern (n : ℕ) (hn : 2≤n) (hEven : Even n) :
    closureVal (closureRat (2*_root_.bernoulli n))=0 := by
  have hb := bernoulli_even_ne_via_local n hn hEven
  have h2 : padicValRat 2 (2:ℚ)=1 := by
    simpa using padicValRat.self (p:=2) (by decide)
  rw [closureVal_rat,ratV2,if_neg (mul_ne_zero (by norm_num) hb),
    padicValRat.mul (by norm_num) hb,h2,bernoulli_even_ratVal n hn hEven]
  norm_num
theorem logCorrection_exact (t d : ℕ) (ht : 0<t) (hd : 0<d)
    {y : TwoAdicClosure} (hy : closureVal y=((1/((2^t:ℕ):ℚ):ℚ):WithTop ℚ)) :
    closureVal (logCorrection (2^t*d) y) = ((d:ℚ):WithTop ℚ) := by
  have hH : 0 < (2^t:ℕ) := by positivity
  have hHq : 0 < ((2^t:ℕ):ℚ) := by exact_mod_cast hH
  have hH2 : 2 ≤ (2^t:ℕ) := by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) ht
  have hdK : 2^t ≤ 2^t*d := by
    simpa using Nat.mul_le_mul_left (2^t) (by omega : 1≤d)
  have hEven : Even (2^t*d) := by
    obtain ⟨s,rfl⟩ : ∃ s, t=s+1 := ⟨t-1,by omega⟩
    refine ⟨2^s*d,?_⟩
    ring
  have hyp : 0 < closureVal y := by
    rw [hy,←WithTop.coe_zero,WithTop.coe_lt_coe]
    positivity
  unfold logCorrection
  rw [closureVal.map_div,closureVal.map_mul,closureVal_doubleBern _ (hH2.trans hdK) hEven,
    zero_add,logSource_unitVal _ hyp,sub_zero,closureVal.map_pow,hy,←WithTop.coe_nsmul,nsmul_eq_mul,
    WithTop.coe_inj,Nat.cast_mul]
  field_simp
private theorem signed_ratio_solve {K : Type*} [Field K] (a b w c : K)
    (ha : a≠0) (hb : b≠0) (h : a+w*b=c) :
    -w=(a/b)*(1-c/a) := by
  field_simp [ha,hb]
  linear_combination -h
theorem logSource_signed_odd_identity (t d : ℕ) (hd : Odd d) (x : TwoAdicClosure)
    (hx : x≠0) (h1x : 1+x≠0)
    (hyi : 0<closureVal x⁻¹) (hzi : 0<closureVal (x⁻¹/(1+x⁻¹)))
    (hr : (rationalP (2^t*d)).eval₂ closureRat x=0) :
    (-(1+x⁻¹)^(2^t))^d =
      (logSource (2^t*d) x⁻¹ / logSource (2^t*d) (x⁻¹/(1+x⁻¹))) *
        (1 - logCorrection (2^t*d) x⁻¹) := by
  have hh := logSource_root_identity (2^t*d) x hx h1x hr
  have hL1 := logSource_ne_zero (2^t*d) hyi
  have hL2 := logSource_ne_zero (2^t*d) hzi
  rw [hd.neg_pow,← pow_mul]
  unfold logCorrection
  exact signed_ratio_solve _ _ _ _ hL1 hL2 hh
end H1.NegFinite
end
end

/- Source module: H1NegLogProduct. -/
section
noncomputable section
namespace H1.NegFinite
open Polynomial Finset
variable {F : Type*} [Field F] [CharZero F]
def truncLogPoly (F : Type*) [Field F] (n : ℕ) : F[X] :=
  ∑ i ∈ range n, C ((-1:F)^i/(i+1 : ℕ)) * X^(i+1)
@[simp] theorem truncLogPoly_coeff_zero (n : ℕ) : (truncLogPoly F n).coeff 0=0 := by
  unfold truncLogPoly
  simp only [finsetSum_coeff, C_mul_X_pow_eq_monomial]
  apply sum_eq_zero
  intro i hi
  rw [coeff_monomial, if_neg (by omega)]
theorem derivative_truncLogPoly (n : ℕ) :
    derivative (truncLogPoly F n)=∑ i∈range n, (-X:F[X])^i := by
  unfold truncLogPoly
  rw [derivative_sum]
  apply sum_congr rfl
  intro i hi
  rw [derivative_C_mul,derivative_X_pow,Nat.add_sub_cancel,←mul_assoc,←C_mul]
  have hs : ((-1:F)^i / ((i+1:ℕ):F))*((i+1:ℕ):F) = (-1:F)^i :=
    div_mul_cancel₀ _ (by exact_mod_cast (Nat.succ_ne_zero i))
  rw [hs, map_pow, map_neg, map_one]
  rw [← mul_pow, neg_one_mul]
theorem one_add_mul_derivative_truncLogPoly (n : ℕ) :
    (1+X)*derivative (truncLogPoly F n)=1-(-X)^n := by
  rw [derivative_truncLogPoly]
  have h := mul_geom_sum (-X:F[X]) n
  linear_combination -h
theorem one_add_mul_comp_derivative_truncLogPoly (n : ℕ) (U : F[X]) :
    (1+U)*(derivative (truncLogPoly F n)).comp U=1-(-U)^n := by
  simpa only [mul_comp,add_comp,one_comp,X_comp,sub_comp,pow_comp,neg_comp] using
    congrArg (fun p : F[X] => p.comp U) (one_add_mul_derivative_truncLogPoly (F:=F) n)
def truncLogError (n : ℕ) (U V : F[X]) : F[X] :=
  (truncLogPoly F n).comp (U+V+U*V)-(truncLogPoly F n).comp U-(truncLogPoly F n).comp V
private theorem log_error_derivative (n : ℕ) (U V : F[X]) :
    (1+U)*(1+V)*derivative (truncLogError n U V) =
      -(- (U+V+U*V))^n * derivative (U+V+U*V) +
      (1+V)*(-U)^n * derivative U +
      (1+U)*(-V)^n * derivative V := by
  let T := truncLogPoly F n
  let W := U+V+U*V
  have hUV : (1+U)*(1+V)=1+W := by dsimp [W]; ring
  have hW' : derivative W=(1+V)*derivative U+(1+U)*derivative V := by
    dsimp [W]
    rw [derivative_add,derivative_add,derivative_mul]
    ring
  have hl1 := one_add_mul_comp_derivative_truncLogPoly n U
  have hl2 := one_add_mul_comp_derivative_truncLogPoly n V
  have hl3 := one_add_mul_comp_derivative_truncLogPoly n W
  change (1+U)*(1+V)*derivative (T.comp W-T.comp U-T.comp V) =
      -(-W)^n * derivative W +
      (1+V)*(-U)^n * derivative U +
      (1+U)*(-V)^n * derivative V
  rw [derivative_sub,derivative_sub,derivative_comp,derivative_comp,derivative_comp]
  calc
    _ = ((1+W)*(derivative T).comp W)*derivative W -
        (1+V)*((1+U)*(derivative T).comp U)*derivative U -
        (1+U)*((1+V)*(derivative T).comp V)*derivative V := by rw [←hUV]; ring
    _ = _ := by
      unfold T
      rw [hl1,hl2,hl3]
      rw [hW']
      ring
private theorem X_pow_dvd_negpow (n : ℕ) {U : F[X]} (h : U.coeff 0=0) :
    (X:F[X])^n ∣ (-U)^n := by
  apply pow_dvd_pow_of_dvd _ n
  exact X_dvd_iff.mpr (by simp [h])
private theorem log_error_constant (n : ℕ) (U V : F[X]) (hU : U.coeff 0=0)
    (hV : V.coeff 0=0) : (truncLogError n U V).coeff 0=0 := by
  have hU' : U.eval 0=0 := (coeff_zero_eq_eval_zero U).symm.trans hU
  have hV' : V.eval 0=0 := (coeff_zero_eq_eval_zero V).symm.trans hV
  have hT : (truncLogPoly F n).eval 0=0 :=
    (coeff_zero_eq_eval_zero _).symm.trans (truncLogPoly_coeff_zero n)
  rw [coeff_zero_eq_eval_zero,truncLogError]
  simp only [eval_sub,eval_comp,eval_add,eval_mul,hU',hV',zero_add,mul_zero,hT,sub_self]
theorem truncLogError_dvd (n : ℕ) (U V : F[X]) (hU : U.coeff 0=0) (hV : V.coeff 0=0) :
    (X:F[X])^(n+1) ∣ truncLogError n U V := by
  let W := U+V+U*V
  let S := (1+U)*(1+V)
  have hW : W.coeff 0=0 := by simp [W,hU,hV]
  have hD : (X:F[X])^n ∣ S*derivative (truncLogError n U V) := by
    change (X:F[X])^n ∣ (1+U)*(1+V)*derivative (truncLogError n U V)
    rw [log_error_derivative]
    change (X:F[X])^n ∣ -(-W)^n*derivative W+
      (1+V)*(-U)^n*derivative U+(1+U)*(-V)^n*derivative V
    exact dvd_add (dvd_add
      (dvd_mul_of_dvd_left (dvd_neg.mpr (X_pow_dvd_negpow n hW)) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (X_pow_dvd_negpow n hU) _) _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (X_pow_dvd_negpow n hV) _) _)
  have hd : (X:F[X]) ∣ S-1 := X_dvd_iff.mpr (by simp [S,hU,hV])
  obtain ⟨B,hB⟩ := hd
  have hcop : IsCoprime (X:F[X]) S := by
    refine ⟨-B,1,?_⟩
    linear_combination hB
  have hDt := hcop.pow_left.dvd_of_dvd_mul_left hD
  apply X_pow_dvd_iff.mpr
  intro d hd
  by_cases h0 : d=0
  · simpa [h0] using log_error_constant n U V hU hV
  let k := d-1
  have hk : k < n := by dsimp [k]; omega
  have hDcoeff := X_pow_dvd_iff.mp hDt k hk
  rw [coeff_derivative] at hDcoeff
  have hne : ((k:F)+1)≠0 := by
    rw [←Nat.cast_add_one]
    exact_mod_cast (Nat.succ_ne_zero k)
  have hh := (mul_eq_zero.mp hDcoeff).resolve_right hne
  have he : k+1=d := by dsimp [k]; omega
  rwa [he] at hh
end H1.NegFinite
end
end

/- Source module: H1NegLogPrecision. -/
section
noncomputable section
namespace H1.NegFinite
open Polynomial Finset
local instance : CharZero TwoAdicClosure :=
  (RingHom.charZero_iff closureRat.injective).mp inferInstance
def Weighted (q c : ℚ) (P : TwoAdicClosure[X]) : Prop :=
  ∀ i : ℕ, (((i:ℚ)*q+c:ℚ):WithTop ℚ) ≤ closureVal (P.coeff i)
namespace Weighted
theorem add {q c : ℚ} {U V : TwoAdicClosure[X]}
    (hu : Weighted q c U) (hv : Weighted q c V) : Weighted q c (U+V) := by
  intro i
  rw [coeff_add]
  exact (le_min (hu i) (hv i)).trans (closureVal.map_add _ _)
theorem sub {q c : ℚ} {U V : TwoAdicClosure[X]}
    (hu : Weighted q c U) (hv : Weighted q c V) : Weighted q c (U-V) := by
  intro i
  rw [coeff_sub,sub_eq_add_neg]
  exact (le_min (hu i) ((closureVal.map_neg _).symm ▸ hv i)).trans (closureVal.map_add _ _)
theorem mul {q c d : ℚ} {U V : TwoAdicClosure[X]}
    (hu : Weighted q c U) (hv : Weighted q d V) : Weighted q (c+d) (U*V) := by
  intro i
  rw [coeff_mul]
  apply closureVal.map_le_sum
  intro ij hij
  have hN := mem_antidiagonal.mp hij
  have hQ : (ij.1:ℚ)+(ij.2:ℚ)=i := by exact_mod_cast hN
  rw [closureVal.map_mul]
  refine le_trans ?_ (add_le_add (hu ij.1) (hv ij.2))
  rw [← WithTop.coe_add]
  exact WithTop.coe_le_coe.mpr (by rw [← hQ]; ring_nf; exact le_rfl)
theorem constant {q c : ℚ} {a : TwoAdicClosure}
    (ha : (c:WithTop ℚ)≤closureVal a) : Weighted q c (C a) := by
  intro i
  by_cases hi : i=0
  · subst i
    simpa using ha
  · rw [coeff_C,if_neg hi,closureVal.map_zero]
    exact le_top
theorem linear {q : ℚ} {a : TwoAdicClosure}
    (ha : (q:WithTop ℚ) ≤ closureVal a) : Weighted q 0 (C a * X) := by
  intro i
  rw [coeff_C_mul,coeff_X]
  by_cases hi : 1=i
  · subst i
    simpa using ha
  · rw [if_neg hi,mul_zero,closureVal.map_zero]
    exact le_top
theorem one (q : ℚ) : Weighted q 0 1 := by
  rw [← C_1]
  exact constant (by simp)
theorem pow {q : ℚ} {U : TwoAdicClosure[X]} (hu : Weighted q 0 U) (n : ℕ) :
    Weighted q 0 (U^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one q
  | succ n ih =>
    rw [pow_succ]
    simpa only [zero_add] using mul ih hu
theorem sum {q c : ℚ} {ι : Type*} (s : Finset ι) (f : ι → TwoAdicClosure[X])
    (h : ∀ j∈s, Weighted q c (f j)) : Weighted q c (∑ j∈s, f j) := by
  intro i
  rw [finsetSum_coeff]
  apply closureVal.map_le_sum
  intro j hj
  exact h j hj i
theorem at_one_of_dvd {q c : ℚ} (hq : 0≤q) {P : TwoAdicClosure[X]}
    (hp : Weighted q c P) (n : ℕ) (hd : (X:TwoAdicClosure[X])^n ∣ P) :
    (((n:ℚ)*q+c:ℚ):WithTop ℚ) ≤ closureVal (P.eval 1) := by
  rw [Polynomial.eval_eq_sum_range]
  simp only [one_pow,mul_one]
  apply closureVal.map_le_sum
  intro i hi
  by_cases hn : i<n
  · rw [X_pow_dvd_iff.mp hd i hn,closureVal.map_zero]
    exact le_top
  · have hN : (n:ℚ) ≤ i := by exact_mod_cast (Nat.le_of_not_gt hn)
    refine le_trans (WithTop.coe_le_coe.mpr ?_) (hp i)
    have hmul := mul_le_mul_of_nonneg_right hN hq
    linarith
end Weighted
private theorem denominator_loss (n i : ℕ) (hi : i<n) :
    ((-(Nat.log 2 n:ℚ):ℚ):WithTop ℚ) ≤
      closureVal ((-1:TwoAdicClosure)^i / ((i+1:ℕ):TwoAdicClosure)) := by
  have hcast : ((i+1:ℕ):TwoAdicClosure) = closureRat ((i+1:ℕ):ℚ) := by simp
  rw [hcast,closureVal.map_div,closureVal.map_pow,closureVal.map_neg,closureVal.map_one,nsmul_zero,
    closureVal_nat (Nat.succ_ne_zero i),←WithTop.coe_zero,←WithTop.LinearOrderedAddCommGroup.coe_sub,
    WithTop.coe_le_coe]
  have h0 : 0 < i+1 := Nat.succ_pos i
  have hD := Nat.le_of_dvd h0 (pow_padicValNat_dvd (p:=2) (n:=i+1))
  have hL := (Nat.le_log_of_pow_le (by decide : 1<2) hD).trans
    (Nat.log_mono_right (Nat.succ_le_of_lt hi))
  have hQ : (padicValNat 2 (i+1):ℚ) ≤ Nat.log 2 n := by exact_mod_cast hL
  linarith
theorem truncated_log_weighted {q : ℚ} {U : TwoAdicClosure[X]} (hU : Weighted q 0 U) (n : ℕ) :
    Weighted q (-(Nat.log 2 n:ℚ)) ((truncLogPoly TwoAdicClosure n).comp U) := by
  rw [truncLogPoly,Polynomial.sum_comp]
  apply Weighted.sum
  intro i hi
  rw [mul_comp,C_comp,pow_comp,X_comp]
  simpa only [add_zero] using Weighted.mul
    (Weighted.constant (q:=q) (denominator_loss n i (mem_range.mp hi)))
    (Weighted.pow hU (i+1))
theorem finite_log_product_precision (n : ℕ) {u v : TwoAdicClosure} {q : ℚ}
    (hq : 0≤q) (hu : (q:WithTop ℚ)≤closureVal u) (hv : (q:WithTop ℚ)≤closureVal v) :
    ((((n+1:ℕ):ℚ)*q-(Nat.log 2 n:ℚ):ℚ):WithTop ℚ) ≤ closureVal
      ((truncLogPoly TwoAdicClosure n).eval (u+v+u*v)-
        (truncLogPoly TwoAdicClosure n).eval u-(truncLogPoly TwoAdicClosure n).eval v) := by
  let U : TwoAdicClosure[X] := C u * X
  let V : TwoAdicClosure[X] := C v * X
  have hU := Weighted.linear hu
  have hV := Weighted.linear hv
  have hUV := Weighted.add (Weighted.add hU hV)
    (by simpa only [zero_add] using Weighted.mul hU hV)
  have hW := Weighted.sub
    (Weighted.sub (truncated_log_weighted hUV n) (truncated_log_weighted hU n))
    (truncated_log_weighted hV n)
  have hU0 : U.coeff 0=0 := by simp [U]
  have hV0 : V.coeff 0=0 := by simp [V]
  have h := Weighted.at_one_of_dvd hq hW (n+1) (truncLogError_dvd n U V hU0 hV0)
  simpa [truncLogError,U,V,eval_comp,sub_eq_add_neg] using h
end H1.NegFinite
end
end

/- Source module: H1NegLogUnits. -/
section
noncomputable section
namespace H1.NegFinite
open Polynomial Finset
local instance : CharZero TwoAdicClosure :=
  (RingHom.charZero_iff closureRat.injective).mp inferInstance
def PrincipalAt (q : ℚ) (x : TwoAdicClosure) : Prop :=
  (q:WithTop ℚ) ≤ closureVal (x-1)
def LogNear (p : ℚ) (a b : TwoAdicClosure) : Prop :=
  (p:WithTop ℚ) ≤ closureVal (a-b)
namespace LogNear
theorem refl (p : ℚ) (a : TwoAdicClosure) : LogNear p a a := by
  unfold LogNear
  rw [sub_self,closureVal.map_zero]
  exact le_top
theorem symm {p : ℚ} {a b : TwoAdicClosure} (h : LogNear p a b) : LogNear p b a := by
  unfold LogNear at h ⊢
  rw [←neg_sub,closureVal.map_neg]
  exact h
theorem trans {p : ℚ} {a b c : TwoAdicClosure} (h : LogNear p a b)
    (h' : LogNear p b c) : LogNear p a c := by
  unfold LogNear at *
  rw [show a-c=(a-b)+(b-c) by ring]
  exact (le_min h h').trans (closureVal.map_add _ _)
theorem add {p : ℚ} {a b c d : TwoAdicClosure} (h : LogNear p a b)
    (h' : LogNear p c d) : LogNear p (a+c) (b+d) := by
  unfold LogNear at *
  rw [show a+c-(b+d)=(a-b)+(c-d) by ring]
  exact (le_min h h').trans (closureVal.map_add _ _)
theorem neg {p : ℚ} {a b : TwoAdicClosure} (h : LogNear p a b) : LogNear p (-a) (-b) := by
  unfold LogNear at *
  rw [show -a - -b = -(a-b) by ring,closureVal.map_neg]
  exact h
theorem sub {p : ℚ} {a b c d : TwoAdicClosure} (h : LogNear p a b)
    (h' : LogNear p c d) : LogNear p (a-c) (b-d) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem div_unit {p : ℚ} {a b d : TwoAdicClosure} (h : LogNear p a b)
    (hd : closureVal d=0) : LogNear p (a/d) (b/d) := by
  unfold LogNear at *
  rwa [←sub_div,closureVal.map_div,hd,sub_zero]
end LogNear
namespace PrincipalAt
theorem one (q : ℚ) : PrincipalAt q 1 := LogNear.refl q 1
theorem val_zero {q : ℚ} {x : TwoAdicClosure} (hq : 0<q) (hx : PrincipalAt q x) :
    closureVal x=0 := by
  unfold PrincipalAt at hx
  have h1 : closureVal 1 < closureVal (x-1) := by
    rw [closureVal.map_one,←WithTop.coe_zero]
    exact (WithTop.coe_lt_coe.mpr hq).trans_le hx
  nth_rw 1 [←sub_add_cancel x 1]
  rw [closureVal.map_add_eq_of_lt_right h1,closureVal.map_one]
theorem ne_zero {q : ℚ} {x : TwoAdicClosure} (hq : 0<q) (hx : PrincipalAt q x) :
    x≠0 := by
  apply closureVal.ne_top_iff.mp
  rw [val_zero hq hx,←WithTop.coe_zero]
  exact WithTop.coe_ne_top
theorem mul {q : ℚ} {x y : TwoAdicClosure} (hq : 0<q) (hx : PrincipalAt q x)
    (hy : PrincipalAt q y) : PrincipalAt q (x*y) := by
  have h0 := val_zero hq hy
  unfold PrincipalAt at *
  rw [show x*y-1=(x-1)*y+(y-1) by ring]
  have hh : (q:WithTop ℚ) ≤ closureVal ((x-1)*y) := by
    rwa [closureVal.map_mul,h0,add_zero]
  exact (le_min hh hy).trans (closureVal.map_add _ _)
theorem div {q : ℚ} {x y : TwoAdicClosure} (hq : 0<q) (hx : PrincipalAt q x)
    (hy : PrincipalAt q y) : PrincipalAt q (x/y) := by
  have hne := ne_zero hq hy
  unfold PrincipalAt at *
  rw [show x/y-1=((x-1)-(y-1))/y by field_simp [hne] <;> ring,
    closureVal.map_div,val_zero hq hy,sub_zero]
  rw [sub_eq_add_neg]
  have hh : (q:WithTop ℚ)≤closureVal (-(y-1)) := by rwa [closureVal.map_neg]
  exact (le_min hx hh).trans (closureVal.map_add _ _)
theorem pow {q : ℚ} {x : TwoAdicClosure} (hq : 0<q) (hx : PrincipalAt q x) (n : ℕ) :
    PrincipalAt q (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one q
  | succ n ih => rw [pow_succ]; exact ih.mul hq hx
end PrincipalAt
def unitLog (n : ℕ) (x : TwoAdicClosure) : TwoAdicClosure :=
  (truncLogPoly TwoAdicClosure n).eval (x-1)
def logPrecision (n : ℕ) (q : ℚ) : ℚ :=
  ((n+1:ℕ):ℚ)*q-Nat.log 2 n
@[simp] theorem unitLog_one (n : ℕ) : unitLog n 1 = 0 := by
  rw [unitLog,sub_self,←coeff_zero_eq_eval_zero,truncLogPoly_coeff_zero]
theorem unitLog_mul_near (n : ℕ) {q : ℚ} (hq : 0≤q) {a b : TwoAdicClosure}
    (ha : PrincipalAt q a) (hb : PrincipalAt q b) :
    LogNear (logPrecision n q) (unitLog n (a*b)) (unitLog n a + unitLog n b) := by
  have h := finite_log_product_precision n hq ha hb
  unfold LogNear logPrecision unitLog
  rw [show a*b-1=(a-1)+(b-1)+(a-1)*(b-1) by ring,←sub_sub]
  exact h
theorem unitLog_pow_near (n k : ℕ) {q : ℚ} (hq : 0<q) {a : TwoAdicClosure}
    (ha : PrincipalAt q a) :
    LogNear (logPrecision n q) (unitLog n (a^k)) ((k:TwoAdicClosure)*unitLog n a) := by
  induction k with
  | zero => simpa using LogNear.refl (logPrecision n q) 0
  | succ k ih =>
    rw [pow_succ]
    apply (unitLog_mul_near n hq.le (ha.pow hq k) ha).trans
    simpa only [Nat.cast_succ,add_mul,one_mul] using ih.add (LogNear.refl _ (unitLog n a))
theorem unitLog_div_near (n : ℕ) {q : ℚ} (hq : 0<q) {a b : TwoAdicClosure}
    (ha : PrincipalAt q a) (hb : PrincipalAt q b) :
    LogNear (logPrecision n q) (unitLog n (a/b)) (unitLog n a-unitLog n b) := by
  have h := unitLog_mul_near n hq.le (ha.div hq hb) hb
  rw [div_mul_cancel₀ _ (hb.ne_zero hq)] at h
  have h' := h.symm.sub (LogNear.refl _ (unitLog n b))
  simpa only [add_sub_cancel_right] using h'
theorem unitLog_signed_near (n d : ℕ) {q : ℚ} (hq : 0<q) {A U V C₀ : TwoAdicClosure}
    (hA : PrincipalAt q A) (hU : PrincipalAt q U) (hV : PrincipalAt q V)
    (hC : PrincipalAt q C₀) (hEq : A^d=(U/V)*C₀) :
    LogNear (logPrecision n q)
      ((d:TwoAdicClosure)*unitLog n A)
      (unitLog n U-unitLog n V+unitLog n C₀) := by
  have hpow := (unitLog_pow_near n d hq hA).symm
  rw [hEq] at hpow
  exact hpow.trans ((unitLog_mul_near n hq.le (hU.div hq hV) hC).trans
    ((unitLog_div_near n hq hU hV).add (LogNear.refl _ (unitLog n C₀))))
end H1.NegFinite
end
end

/- Source module: H1NegLogNearRoot. -/
section
noncomputable section
namespace H1.NegFinite
open Polynomial Finset
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : CharZero TwoAdicClosure :=
  (RingHom.charZero_iff closureRat.injective).mp inferInstance
theorem logSource_PrincipalAt (n : ℕ) {q : ℚ} (hq : 0≤q) {y : TwoAdicClosure}
    (hy : closureVal y=(q:WithTop ℚ)) : PrincipalAt q (logSource n y) := by
  have hj : 0 ∈ range (n+1) := by simp
  unfold logSource PrincipalAt
  rw [←sum_erase_add _ _ hj,logSourceCoeff_zero]
  simp only [map_one,pow_zero,mul_one,add_sub_cancel_right]
  apply closureVal.map_le_sum
  intro j hj
  have hp : 0<j := Nat.pos_of_ne_zero (ne_of_mem_erase hj)
  have hJ : (1:ℚ)≤j := by exact_mod_cast hp
  change (q:WithTop ℚ) ≤ closureVal (closureRat (logSourceCoeff n j) * y^j)
  rw [closureVal.map_mul,closureVal.map_pow,hy,←WithTop.coe_nsmul,nsmul_eq_mul]
  refine le_trans ?_ (add_le_add (logSourceCoeff_val_lower n j hp) (le_refl _))
  rw [←WithTop.coe_add,WithTop.coe_le_coe]
  have hmul := mul_le_mul_of_nonneg_right hJ hq
  linarith
theorem principalAt_neg_of_le_one {q : ℚ} (hq : q≤1) {a : TwoAdicClosure}
    (ha : PrincipalAt q a) : PrincipalAt q (-a) := by
  unfold PrincipalAt at *
  have h2 : closureVal (2:TwoAdicClosure)=1 := by
    rw [←show closureRat 2=(2:TwoAdicClosure) by exact map_ofNat _ _,closureVal_two]
  rw [show -a-1=-((a-1)+2) by ring,closureVal.map_neg]
  exact (le_min ha (by rw [h2,←WithTop.coe_one,WithTop.coe_le_coe]; exact hq)).trans
    (closureVal.map_add _ _)
private theorem closureVal_nat_odd {d : ℕ} (hd : Odd d) :
    closureVal (d:TwoAdicClosure)=0 := by
  have hd0 : d≠0 := by rcases hd with ⟨k,hk⟩; omega
  have hv : padicValNat 2 d=0 := by simpa using v2_twoPow_mul_odd 0 d hd
  rw [←show closureRat (d:ℚ)=(d:TwoAdicClosure) by simp,closureVal_nat hd0,hv]
  simp
def sourceDifference (n K : ℕ) (y : TwoAdicClosure) : TwoAdicClosure :=
  unitLog n (logSource K y) - unitLog n (logSource K (y/(1+y)))
def sourceDivided (n t d : ℕ) (y : TwoAdicClosure) : TwoAdicClosure :=
  sourceDifference n (2^t*d) y / (d:TwoAdicClosure)
def correctionDivided (n t d : ℕ) (y : TwoAdicClosure) : TwoAdicClosure :=
  unitLog n (1 - logCorrection (2^t*d) y) / (d:TwoAdicClosure)
theorem actual_root_log_near (n t d : ℕ) (ht : 0<t) (hd : Odd d) (hd1 : 1<d)
    (x : TwoAdicClosure) (hneg : closureVal x < 0)
    (hr : (rationalP (2^t*d)).eval₂ closureRat x=0) :
    LogNear (logPrecision n (1/((2^t:ℕ):ℚ)))
      (unitLog n (-(1+x⁻¹)^(2^t))) (sourceDivided n t d x⁻¹ + correctionDivided n t d x⁻¹) := by
  let H : ℕ := 2^t
  let q : ℚ := 1/(H:ℚ)
  let y : TwoAdicClosure := x⁻¹
  let A : TwoAdicClosure := 1+y
  let z : TwoAdicClosure := y/A
  have hH : 0 < (H:ℚ) := by positivity
  have hH1 : (1:ℚ) ≤ H := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (show H≠0 by positivity))
  have hq0 : 0 < q := by positivity
  have hq1 : q≤1 := (div_le_iff₀ hH).mpr (by simpa using hH1)
  have hx : x≠0 := by
    apply closureVal.ne_top_iff.mp
    exact (hneg.trans (by rw [←WithTop.coe_zero]; exact WithTop.coe_lt_top _)).ne
  have h1x : 1+x≠0 := by
    apply closureVal.ne_top_iff.mp
    rw [closureVal.map_add_eq_of_lt_right (by rwa [closureVal.map_one])]
    exact (hneg.trans (by rw [←WithTop.coe_zero]; exact WithTop.coe_lt_top _)).ne
  have hY : closureVal y=(q:WithTop ℚ) := by
    dsimp [y]
    rw [closureVal.map_inv,actual_centered_negative_root_closure x t d ht hd hd1 hneg hr,
      ←WithTop.LinearOrderedAddCommGroup.coe_neg]
    congr 1
    dsimp [H,q]
    ring
  have hA : PrincipalAt q A := by unfold PrincipalAt; dsimp [A]; rw [add_sub_cancel_left,hY]
  have hB : PrincipalAt q (-A^H) := principalAt_neg_of_le_one hq1 (hA.pow hq0 H)
  have hZ : closureVal z=(q:WithTop ℚ) := by
    dsimp [z]
    rw [closureVal.map_div,hY,hA.val_zero hq0,sub_zero]
  have hYpos : 0<closureVal y := by rw [hY,←WithTop.coe_zero,WithTop.coe_lt_coe]; exact hq0
  have hZpos : 0<closureVal z := by rw [hZ,←WithTop.coe_zero,WithTop.coe_lt_coe]; exact hq0
  have hU := logSource_PrincipalAt (H*d) hq0.le hY
  have hV := logSource_PrincipalAt (H*d) hq0.le hZ
  have hC : PrincipalAt q (1-logCorrection (H*d) y) := by
    unfold PrincipalAt
    rw [show 1-logCorrection (H*d) y-1= -logCorrection (H*d) y by ring,
      closureVal.map_neg, logCorrection_exact t d ht (by omega) hY,WithTop.coe_le_coe]
    exact hq1.trans (by exact_mod_cast hd1.le)
  have hE := logSource_signed_odd_identity t d hd x hx h1x hYpos hZpos hr
  have hh := (unitLog_signed_near n d hq0 hB hU hV hC hE).div_unit (closureVal_nat_odd hd)
  have hd0 : (d:TwoAdicClosure)≠0 := by
    exact_mod_cast (show d≠0 by omega)
  rw [add_div, mul_comm (d:TwoAdicClosure),mul_div_cancel_right₀ _ hd0] at hh
  exact hh
theorem actual_common_root_log_near (n t d e : ℕ) (ht : 0<t)
    (hd : Odd d) (he : Odd e) (hd1 : 1<d) (hde : d<e)
    (x : TwoAdicClosure) (hneg : closureVal x<0)
    (hr : (rationalP (2^t*d)).eval₂ closureRat x=0)
    (hs : (rationalP (2^t*e)).eval₂ closureRat x=0) :
    LogNear (logPrecision n (1/((2^t:ℕ):ℚ)))
      (sourceDivided n t e x⁻¹-sourceDivided n t d x⁻¹)
      (correctionDivided n t d x⁻¹-correctionDivided n t e x⁻¹) := by
  have hf := actual_root_log_near n t d ht hd hd1 x hneg hr
  have hg := actual_root_log_near n t e ht he (hd1.trans hde) x hneg hs
  have hh := hg.symm.trans hf
  unfold LogNear at hh ⊢
  rw [show sourceDivided n t e x⁻¹-sourceDivided n t d x⁻¹-
      (correctionDivided n t d x⁻¹-correctionDivided n t e x⁻¹)=
      (sourceDivided n t e x⁻¹+correctionDivided n t e x⁻¹)-
        (sourceDivided n t d x⁻¹+correctionDivided n t d x⁻¹) by ring]
  exact hh
end H1.NegFinite
end
end

/- Source module: H1NegLogCorrection. -/
section
noncomputable section
namespace H1.NegFinite
open Polynomial Finset
local instance : CharZero TwoAdicClosure :=
  (RingHom.charZero_iff closureRat.injective).mp inferInstance
theorem eval_truncLogPoly_eq_finitePrincipalLog (n : ℕ) (z : TwoAdicClosure) :
    (truncLogPoly TwoAdicClosure n).eval z = finitePrincipalLog z n := by
  induction n with
  | zero => simp [truncLogPoly,finitePrincipalLog]
  | succ n ih =>
    have hI : Icc 1 (n+1)=insert (n+1) (Icc 1 n) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    have hnot : n+1 ∉ Icc 1 n := by simp
    rw [finitePrincipalLog,hI,sum_insert hnot]
    change _ = finiteLogTerm z (n+1) + finitePrincipalLog z n
    rw [truncLogPoly,sum_range_succ,eval_add]
    change (truncLogPoly TwoAdicClosure n).eval z +
      (C ((-1:TwoAdicClosure)^n/((n+1:ℕ):TwoAdicClosure))*X^(n+1)).eval z = _
    rw [ih,eval_mul,eval_C,eval_pow,eval_X,add_comm]
    congr 1
    unfold finiteLogTerm
    rw [map_natCast,show (n+1)+1=n+2 by omega]
    have hs : (-1:TwoAdicClosure)^(n+2)=(-1:TwoAdicClosure)^n := by
      rw [pow_add,show (-1:TwoAdicClosure)^2=1 by norm_num,mul_one]
    rw [hs]
    ring
theorem correctionDivided_eq (n t d : ℕ) (y : TwoAdicClosure) :
    correctionDivided n t d y = finitePrincipalLog (-logCorrection (2^t*d) y) n / closureRat (d:ℚ) := by
  rw [correctionDivided,unitLog,eval_truncLogPoly_eq_finitePrincipalLog,map_natCast]
  congr 2
  ring
theorem correctionDivided_difference_exact {n t d e : ℕ} (hn : 1≤n)
    (ht : 0<t) (hd : Odd d) (he : Odd e) (hd1 : 1<d) (hde : d<e)
    {y : TwoAdicClosure} (hy : closureVal y=((1/((2^t:ℕ):ℚ):ℚ):WithTop ℚ)) :
    closureVal (correctionDivided n t d y - correctionDivided n t e y) =
      ((d:ℚ):WithTop ℚ) := by
  rw [correctionDivided_eq,correctionDivided_eq,←neg_sub,closureVal.map_neg]
  exact finiteCorrection_diff_val hd he hd1 hde hn hn
    (logCorrection_exact t d ht (by omega) hy) (logCorrection_exact t e ht (by omega) hy)
theorem exact_of_logNear {p q : ℚ} {a b : TwoAdicClosure} (hp : q<p)
    (hb : closureVal b=(q:WithTop ℚ)) (h : LogNear p a b) :
    closureVal a = (q:WithTop ℚ) := by
  have hv : closureVal b < closureVal (a-b) := by
    rw [hb]
    exact (WithTop.coe_lt_coe.mpr hp).trans_le h
  nth_rw 1 [←sub_add_cancel a b]
  rwa [closureVal.map_add_eq_of_lt_right hv]
theorem actual_common_root_finite_source_exact {n t d e : ℕ} (hn : 1≤n) (ht : 0<t)
    (hd : Odd d) (he : Odd e) (hd1 : 1<d) (hde : d<e)
    (hprec : (d:ℚ)<logPrecision n (1/((2^t:ℕ):ℚ)))
    (x : TwoAdicClosure) (hneg : closureVal x<0)
    (hr : (rationalP (2^t*d)).eval₂ closureRat x=0)
    (hs : (rationalP (2^t*e)).eval₂ closureRat x=0) :
    closureVal (sourceDivided n t e x⁻¹-sourceDivided n t d x⁻¹) =
      ((d:ℚ):WithTop ℚ) := by
  have hY : closureVal x⁻¹=((1/((2^t:ℕ):ℚ):ℚ):WithTop ℚ) := by
    rw [closureVal.map_inv,actual_centered_negative_root_closure x t d ht hd hd1 hneg hr,
      ←WithTop.LinearOrderedAddCommGroup.coe_neg]
    congr 1
    ring
  exact exact_of_logNear hprec (correctionDivided_difference_exact hn ht hd he hd1 hde hY)
    (actual_common_root_log_near n t d e ht hd he hd1 hde x hneg hr hs)
theorem exists_logPrecision_gt (t B : ℕ) :
    ∃ n : ℕ, 2≤n ∧ (B:ℚ)<logPrecision n (1/((2^t:ℕ):ℚ)) := by
  let m := 2*(t+B+2)
  let k := m-t-1
  have hsum : t+(k+1)=m := by dsimp [k,m]; omega
  have hlg : Nat.log 2 (2^m) = m := Nat.log_pow (by decide) m
  have hp : B+m<2^(k+1) := by
    have h := Nat.lt_two_pow_self (n:=k)
    rw [pow_succ]
    dsimp [k,m] at *
    omega
  refine ⟨2^m,?_,?_⟩
  · simpa using Nat.pow_le_pow_right (by decide : 0<2)
      (show 1≤m by dsimp [m]; omega)
  have hf : ((2^m:ℕ):ℚ)=((2^t:ℕ):ℚ)*((2^(k+1):ℕ):ℚ) := by
    exact_mod_cast (show (2^m:ℕ)=2^t*2^(k+1) by rw [←pow_add,hsum])
  have hH : (0:ℚ)<((2^t:ℕ):ℚ) := by positivity
  have hQ : (B:ℚ)+(m:ℚ) < ((2^(k+1):ℕ):ℚ) := by exact_mod_cast hp
  rw [logPrecision,hlg,Nat.cast_succ,hf]
  have hc : (((2^t:ℕ):ℚ)*((2^(k+1):ℕ):ℚ)+1)*(1/((2^t:ℕ):ℚ)) =
      ((2^(k+1):ℕ):ℚ)+1/((2^t:ℕ):ℚ) := by field_simp
  rw [hc]
  have h1 : (0:ℚ) < 1/((2^t:ℕ):ℚ) := by positivity
  linarith
end H1.NegFinite
end
end

/- Source module: H1NegLogTaylorTail. -/
section
noncomputable section
namespace H1.NegFinite
open Polynomial Finset
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : CharZero TwoAdicClosure :=
  (RingHom.charZero_iff closureRat.injective).mp inferInstance
private theorem denominator_loss_at_degree (j i : ℕ) (hi : i+1≤j) :
    ((-(Nat.log 2 j:ℚ):ℚ):WithTop ℚ) ≤
      closureVal ((-1:TwoAdicClosure)^i / ((i+1:ℕ):TwoAdicClosure)) := by
  have hcast : ((i+1:ℕ):TwoAdicClosure) = closureRat ((i+1:ℕ):ℚ) := by simp
  rw [hcast,closureVal.map_div,closureVal.map_pow,closureVal.map_neg,closureVal.map_one,nsmul_zero,
    closureVal_nat (Nat.succ_ne_zero i),←WithTop.coe_zero,←WithTop.LinearOrderedAddCommGroup.coe_sub,
    WithTop.coe_le_coe]
  have h0 : 0 < i+1 := Nat.succ_pos i
  have hD := Nat.le_of_dvd h0 (pow_padicValNat_dvd (p:=2) (n:=i+1))
  have hL := (Nat.le_log_of_pow_le (by decide : 1<2) hD).trans (Nat.log_mono_right hi)
  have hQ : (padicValNat 2 (i+1):ℚ) ≤ Nat.log 2 j := by exact_mod_cast hL
  linarith
theorem truncated_log_degree_bound {q : ℚ} {U : TwoAdicClosure[X]}
    (hU : Weighted q 0 U) (hU0 : U.coeff 0=0) (n j : ℕ) :
    (((j:ℚ)*q-(Nat.log 2 j:ℚ):ℚ):WithTop ℚ) ≤
      closureVal (((truncLogPoly TwoAdicClosure n).comp U).coeff j) := by
  rw [truncLogPoly,Polynomial.sum_comp,finsetSum_coeff]
  apply closureVal.map_le_sum
  intro i hi
  rw [mul_comp,C_comp,pow_comp,X_comp]
  by_cases h : i+1≤j
  · have hh := (Weighted.constant (q:=q) (denominator_loss_at_degree j i h)).mul
      (Weighted.pow hU (i+1))
    simpa only [add_zero,sub_eq_add_neg] using hh j
  · have hX : (X:TwoAdicClosure[X])∣U := X_dvd_iff.mpr hU0
    have hD := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hX (i+1))
      (C ((-1:TwoAdicClosure)^i/((i+1:ℕ):TwoAdicClosure)))
    rw [X_pow_dvd_iff.mp hD j (by omega),closureVal.map_zero]
    exact le_top
private theorem nat_log_two_le_sub_two (j : ℕ) (hj : 4≤j) : Nat.log 2 j ≤ j-2 := by
  have hp : ∀ n : ℕ, 4≤n → n≤2^(n-2) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [show (n+1)-2=(n-2)+1 by omega,pow_succ]
      omega
  have h := Nat.log_mono_right (b:=2) (hp j hj)
  rwa [Nat.log_pow (by decide)] at h
theorem higher_log_degree_strict (t j : ℕ) (ht : 0<t) (hj : 3≤j) :
    let q : ℚ := 1/((2^t:ℕ):ℚ)
    2*(t:ℚ)-1+4*q < (j:ℚ)*(t:ℚ)+(j:ℚ)*q-(Nat.log 2 j:ℚ) := by
  let q : ℚ := 1/((2^t:ℕ):ℚ)
  have hH : (2:ℕ)≤2^t := by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) ht
  have hHr : (2:ℚ)≤((2^t:ℕ):ℚ) := by exact_mod_cast hH
  have hH0 : (0:ℚ)<((2^t:ℕ):ℚ) := by linarith
  have hq : 0<q := div_pos (by norm_num) hH0
  have hq1 : q<1 := (div_lt_iff₀ hH0).mpr (by linarith)
  have htr : (1:ℚ)≤t := by exact_mod_cast ht
  change 2*(t:ℚ)-1+4*q < (j:ℚ)*(t:ℚ)+(j:ℚ)*q-(Nat.log 2 j:ℚ)
  by_cases h3 : j=3
  · subst j
    rw [show Nat.log 2 3=1 by decide]
    norm_num
    linarith
  · have hj4 : 4≤j := by omega
    have hj4q : (4:ℚ)≤j := by exact_mod_cast hj4
    have hlog : (Nat.log 2 j:ℚ) ≤ (j:ℚ)-2 := by
      have h := nat_log_two_le_sub_two j hj4
      have h' : (Nat.log 2 j:ℚ) ≤ ((j-2:ℕ):ℚ) := by exact_mod_cast h
      rw [Nat.cast_sub (by omega : 2≤j)] at h'
      exact h'
    have hm := mul_nonneg (show 0≤(j:ℚ)-2 by linarith) (show 0≤(t:ℚ)-1 by linarith)
    have hm' := mul_nonneg (show 0≤(j:ℚ)-4 by linarith) hq.le
    nlinarith
theorem divided_nats_integral (d e : ℕ) (hde : d<e) (k : ℕ) :
    0 ≤ closureVal (((e:TwoAdicClosure)^k-(d:TwoAdicClosure)^k)/
      ((e:TwoAdicClosure)-(d:TwoAdicClosure))) := by
  have hcast : (d:TwoAdicClosure) ≠ (e:TwoAdicClosure) := by exact_mod_cast hde.ne
  have hden := sub_ne_zero.mpr hcast.symm
  have h : ((e:TwoAdicClosure)^k-(d:TwoAdicClosure)^k)/
      ((e:TwoAdicClosure)-(d:TwoAdicClosure))=
      ∑ i ∈ range k, (e:TwoAdicClosure)^i*(d:TwoAdicClosure)^(k-1-i) := by
    exact ((eq_div_iff hden).mpr (geom_sum₂_mul (e:TwoAdicClosure) (d:TwoAdicClosure) k)).symm
  rw [h]
  apply closureVal.map_le_sum
  intro i hi
  have nat_integral (x : ℕ) : 0≤closureVal (x:TwoAdicClosure) := by
    by_cases hx : x=0
    · simp [hx,closureVal.map_zero]
    rw [←show closureRat (x:ℚ)=(x:TwoAdicClosure) by simp,closureVal_nat hx,←WithTop.coe_zero,
      WithTop.coe_le_coe]
    positivity
  rw [closureVal.map_mul,closureVal.map_pow,closureVal.map_pow]
  exact add_nonneg (nsmul_nonneg (nat_integral _) _) (nsmul_nonneg (nat_integral _) _)
end H1.NegFinite
end
end

/- Source module: H1NegLogTaylorDivide. -/
section
noncomputable section
namespace H1.NegFinite
open Polynomial Finset
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : CharZero TwoAdicClosure :=
  (RingHom.charZero_iff closureRat.injective).mp inferInstance
private def geomIntegral (d e j : ℕ) : TwoAdicClosure :=
  ∑ i∈range (j-1), (e:TwoAdicClosure)^i*(d:TwoAdicClosure)^((j-1)-1-i)
private theorem geomIntegral_one (d e : ℕ) : geomIntegral d e 1=0 := by simp [geomIntegral]
private theorem geomIntegral_two (d e : ℕ) : geomIntegral d e 2=1 := by norm_num [geomIntegral]
private theorem geomIntegral_integral (d e j : ℕ) (hde : d<e) :
    0≤closureVal (geomIntegral d e j) := by
  have he : (e:TwoAdicClosure) ≠ (d:TwoAdicClosure) := by exact_mod_cast hde.ne.symm
  have hh := (eq_div_iff (sub_ne_zero.mpr he)).mpr
    (geom_sum₂_mul (e:TwoAdicClosure) (d:TwoAdicClosure) (j-1))
  simpa only [geomIntegral,hh] using divided_nats_integral d e hde (j-1)
def dividedPolynomialTerm (P : TwoAdicClosure[X]) (H : TwoAdicClosure)
    (d e j : ℕ) : TwoAdicClosure :=
  P.coeff j * H^j * geomIntegral d e j
def dividedPolynomialValue (P : TwoAdicClosure[X]) (H : TwoAdicClosure)
    (d e : ℕ) : TwoAdicClosure :=
  P.eval (H*(e:TwoAdicClosure))/(e:TwoAdicClosure) -
    P.eval (H*(d:TwoAdicClosure))/(d:TwoAdicClosure)
theorem dividedPolynomialValue_eq (P : TwoAdicClosure[X]) (H : TwoAdicClosure)
    (d e : ℕ) (hd : 0<d) (he : 0<e) (hP : P.coeff 0=0) :
    dividedPolynomialValue P H d e =
      (∑ j∈range (P.natDegree+1), dividedPolynomialTerm P H d e j)*
        ((e:TwoAdicClosure)-(d:TwoAdicClosure)) := by
  have hd0 : (d:TwoAdicClosure)≠0 := by exact_mod_cast hd.ne'
  have he0 : (e:TwoAdicClosure)≠0 := by exact_mod_cast he.ne'
  unfold dividedPolynomialValue
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range,sum_div,sum_div,
    ←sum_sub_distrib,sum_mul]
  apply sum_congr rfl
  intro j hj
  cases j with
  | zero => simp [dividedPolynomialTerm,hP]
  | succ j =>
    have hterm (a : TwoAdicClosure) (ha : a≠0) :
        P.coeff (j+1)*(H*a)^(j+1)/a =
          P.coeff (j+1)*H^(j+1)*a^j := by
      calc
        _ = (P.coeff (j+1)*H^(j+1)*a^j)*a/a := by
          rw [mul_pow,pow_succ a]
          ring
        _ = _ := mul_div_cancel_right₀ _ ha
    rw [hterm _ he0, hterm _ hd0,←mul_sub,dividedPolynomialTerm]
    have hgeom := geom_sum₂_mul (e:TwoAdicClosure) (d:TwoAdicClosure) j
    rw [←hgeom,geomIntegral,Nat.add_sub_cancel]
    ring
theorem normalized_geom_dominant {P : TwoAdicClosure[X]} {t d e : ℕ} (ht : 0<t)
    (hde : d<e) (hP0 : P.coeff 0=0)
    (hP2 : closureVal (P.coeff 2) =
      ((-1+4*(1/((2^t:ℕ):ℚ)):ℚ):WithTop ℚ))
    (hTail : ∀ (j : ℕ), 3≤j → (((j:ℚ)*(1/((2^t:ℕ):ℚ))-(Nat.log 2 j:ℚ):ℚ):WithTop ℚ)≤
      closureVal (P.coeff j)) :
    closureVal (∑ j∈range (P.natDegree+1),
      dividedPolynomialTerm P ((2^t:ℕ):TwoAdicClosure) d e j) =
      ((2*(t:ℚ)-1+4*(1/((2^t:ℕ):ℚ)):ℚ):WithTop ℚ) := by
  let q : ℚ := 1/((2^t:ℕ):ℚ)
  let H : TwoAdicClosure := ((2^t:ℕ):TwoAdicClosure)
  let a := dividedPolynomialTerm P H d e
  have hH : closureVal H=(t:ℚ) := by
    rw [show H=(2:TwoAdicClosure)^t by dsimp [H]; simp,
      ←show closureRat 2=(2:TwoAdicClosure) by exact map_ofNat _ _,
      closureVal.map_pow,closureVal_two]
    change t • (1:WithTop ℚ) = ((t:ℚ):WithTop ℚ)
    rw [← WithTop.coe_one,← WithTop.coe_nsmul,nsmul_eq_mul,mul_one]
  have hP2n : P.coeff 2≠0 := by
    apply closureVal.ne_top_iff.mp
    rw [hP2]
    exact WithTop.coe_ne_top
  have hmem : 2∈range (P.natDegree+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hP2n))
  have hval2 : closureVal (a 2) = ((2*(t:ℚ)-1+4*q:ℚ):WithTop ℚ) := by
    unfold a dividedPolynomialTerm
    rw [geomIntegral_two,mul_one,closureVal.map_mul,hP2,closureVal.map_pow,hH,
      ←WithTop.coe_nsmul,nsmul_eq_mul,←WithTop.coe_add,WithTop.coe_inj]
    dsimp [q]
    push_cast
    ring
  have hValTail : closureVal (a 2)<closureVal (∑ j∈(range (P.natDegree+1)).erase 2,a j) := by
    rw [hval2]
    apply closureVal.map_lt_sum' (WithTop.coe_lt_top _)
    intro j hj
    have hne : j≠2 := ne_of_mem_erase hj
    by_cases hh : 3≤j
    · have hp1 := geomIntegral_integral d e j hde
      have hp2 := hTail j hh
      unfold a dividedPolynomialTerm
      rw [closureVal.map_mul,closureVal.map_mul,closureVal.map_pow,hH,←WithTop.coe_nsmul,nsmul_eq_mul]
      refine lt_of_lt_of_le ?_ (add_le_add (add_le_add hp2 (le_refl _)) hp1)
      rw [←WithTop.coe_add,add_zero,WithTop.coe_lt_coe]
      have hi := higher_log_degree_strict t j ht hh
      dsimp [q] at *
      linarith
    · have hr : j=0 ∨ j=1 := by omega
      rcases hr with rfl|rfl
      · rw [show a 0=0 by simp [a,dividedPolynomialTerm,hP0],closureVal.map_zero]
        exact WithTop.coe_lt_top _
      · rw [show a 1=0 by simp [a,dividedPolynomialTerm,geomIntegral_one],closureVal.map_zero]
        exact WithTop.coe_lt_top _
  have hEq := closureVal.map_add_eq_of_lt_right hValTail
  rw [sum_erase_add _ _ hmem,hval2] at hEq
  exact hEq
theorem dividedPolynomialValue_exact {P : TwoAdicClosure[X]} {t d e : ℕ} (ht : 0<t)
    (hd : 0<d) (hde : d<e) (hP0 : P.coeff 0=0)
    (hP2 : closureVal (P.coeff 2) =
      ((-1+4*(1/((2^t:ℕ):ℚ)):ℚ):WithTop ℚ))
    (hTail : ∀ (j : ℕ), 3≤j → (((j:ℚ)*(1/((2^t:ℕ):ℚ))-(Nat.log 2 j:ℚ):ℚ):WithTop ℚ)≤
      closureVal (P.coeff j)) :
    closureVal (dividedPolynomialValue P ((2^t:ℕ):TwoAdicClosure) d e) =
      (((padicValNat 2 (e-d):ℚ)+2*(t:ℚ)-1+4*(1/((2^t:ℕ):ℚ)):ℚ):WithTop ℚ) := by
  rw [dividedPolynomialValue_eq _ _ _ _ hd (hd.trans hde) hP0, closureVal.map_mul,
    normalized_geom_dominant ht hde hP0 hP2 hTail,←Nat.cast_sub hde.le,
    ←show closureRat ((e-d:ℕ):ℚ)=((e-d:ℕ):TwoAdicClosure) by simp,
    closureVal_nat (Nat.ne_of_gt (Nat.sub_pos_of_lt hde)),←WithTop.coe_add,WithTop.coe_inj]
  ring
end H1.NegFinite
end
end

/- Source module: H1NegLogTaylorSource. -/
section
noncomputable section
namespace H1.NegFinite
open Polynomial Finset
local instance : CharZero TwoAdicClosure :=
  (RingHom.charZero_iff closureRat.injective).mp inferInstance
theorem closureVal_integer_nonneg (a : ℤ) : 0≤closureVal (a:TwoAdicClosure) := by
  have hh (n : ℕ) : 0≤closureVal (n:TwoAdicClosure) := by
    by_cases h : n=0
    · simp [h,closureVal.map_zero]
    rw [←show closureRat (n:ℚ)=(n:TwoAdicClosure) by simp,closureVal_nat h,
      ←WithTop.coe_zero,WithTop.coe_le_coe]
    positivity
  cases a with
  | ofNat n =>
    change 0≤closureVal (((n:ℕ):ℤ):TwoAdicClosure)
    rw [Int.cast_natCast]
    exact hh n
  | negSucc n => simpa only [Int.cast_negSucc,closureVal.map_neg] using hh (n+1)
private theorem descCoeff_integral (j i : ℕ) :
    0≤closureVal ((descPochhammer TwoAdicClosure j).coeff i) := by
  rw [←descPochhammer_map (Int.castRingHom TwoAdicClosure) j,coeff_map]
  exact closureVal_integer_nonneg _
private theorem descEval_nat (n j : ℕ) :
    (descPochhammer TwoAdicClosure j).eval (n:TwoAdicClosure) = (n.descFactorial j:TwoAdicClosure) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_eval,Nat.descFactorial_succ,ih,Nat.cast_mul,mul_comm]
    by_cases h : j≤n
    · rw [Nat.cast_sub h]
    · have h0 := Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)
      simp [h0]
def logSourceIncrement (M : ℕ) (y : TwoAdicClosure) : TwoAdicClosure[X] :=
  ∑ j∈range M,
    C (closureRat ((2:ℚ)^(j+1)*_root_.bernoulli (j+1)/(((j+1:ℕ).factorial):ℚ))*y^(j+1)) *
      descPochhammer TwoAdicClosure (j+1)
theorem logSourceIncrement_const (M : ℕ) (y : TwoAdicClosure) :
    (logSourceIncrement M y).coeff 0=0 := by
  rw [coeff_zero_eq_eval_zero,logSourceIncrement,eval_finsetSum]
  apply sum_eq_zero
  intro j hj
  rw [eval_mul,descPochhammer_ne_zero_eval_zero _ (Nat.succ_ne_zero j),mul_zero]
theorem logSourceIncrement_weighted (M : ℕ) {y : TwoAdicClosure} {q : ℚ}
    (hq : 0≤q) (hy : closureVal y=(q:WithTop ℚ)) :
    Weighted q 0 (logSourceIncrement M y) := by
  unfold logSourceIncrement
  apply Weighted.sum
  intro j hj i
  rw [coeff_C_mul]
  by_cases hi : i≤j+1
  · rw [closureVal.map_mul,closureVal.map_mul,closureVal.map_pow,hy,←WithTop.coe_nsmul,nsmul_eq_mul]
    have hsc := logSourceScalar_integral (j+1) (Nat.succ_pos j)
    have hc := descCoeff_integral (j+1) i
    refine le_trans ?_ (add_le_add (add_le_add hsc (le_refl _)) hc)
    simp only [zero_add,add_zero,WithTop.coe_le_coe]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hq
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; omega),
      mul_zero,closureVal.map_zero]
    exact le_top
theorem logSourceIncrement_eval (M K : ℕ) (hKM : K≤M) (y : TwoAdicClosure) :
    (logSourceIncrement M y).eval (K:TwoAdicClosure)=logSource K y-1 := by
  have hJ (j : ℕ) :
      (closureRat ((2:ℚ)^(j+1)*_root_.bernoulli (j+1)/(((j+1:ℕ).factorial):ℚ))*y^(j+1)) *
        (K.descFactorial (j+1):TwoAdicClosure) =
      closureRat (logSourceCoeff K (j+1))*y^(j+1) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    have hn : (((j+1:ℕ).factorial):ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (j+1)
    rw [show (((j+1:ℕ).factorial):TwoAdicClosure)=closureRat (((j+1:ℕ).factorial):ℚ) by simp,
      show (K.choose (j+1):TwoAdicClosure)=closureRat (K.choose (j+1):ℚ) by simp]
    unfold logSourceCoeff
    rw [map_mul,map_mul]
    have hh := congrArg closureRat (div_mul_cancel₀ ((2:ℚ)^(j+1)*_root_.bernoulli (j+1)) hn)
    rw [map_mul] at hh
    rw [show closureRat ((2:ℚ)^(j+1)*_root_.bernoulli (j+1)/(((j+1:ℕ).factorial):ℚ))*
        y^(j+1) * (closureRat (((j+1:ℕ).factorial):ℚ) * closureRat (K.choose (j+1):ℚ)) =
      (closureRat ((2:ℚ)^(j+1)*_root_.bernoulli (j+1)/(((j+1:ℕ).factorial):ℚ))*
          closureRat (((j+1:ℕ).factorial):ℚ)) *
        closureRat (K.choose (j+1):ℚ) * y^(j+1) by ring,hh,map_mul]
  have hSum : (∑ j∈range K, closureRat (logSourceCoeff K (j+1))*y^(j+1)) =
      ∑ j∈range M, closureRat (logSourceCoeff K (j+1))*y^(j+1) := by
    apply sum_subset (range_mono hKM)
    intro j hj hnot
    have h : K<j+1 := by simp only [mem_range,not_lt] at hnot; omega
    rw [logSourceCoeff,Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero,map_zero,zero_mul]
  rw [logSourceIncrement,eval_finsetSum]
  simp only [eval_mul,eval_C,descEval_nat,hJ]
  rw [←hSum,logSource,sum_range_succ',logSourceCoeff_zero,map_one,pow_zero,mul_one,add_sub_cancel_right]
def logSourceTaylor (n M : ℕ) (y : TwoAdicClosure) : TwoAdicClosure[X] :=
  (truncLogPoly TwoAdicClosure n).comp (logSourceIncrement M y)
def logSourceTaylorDifference (n M : ℕ) (y : TwoAdicClosure) : TwoAdicClosure[X] :=
  logSourceTaylor n M y-logSourceTaylor n M (y/(1+y))
theorem logSourceTaylor_const (n M : ℕ) (y : TwoAdicClosure) :
    (logSourceTaylor n M y).coeff 0=0 := by
  rw [logSourceTaylor,coeff_zero_eq_eval_zero,eval_comp,←coeff_zero_eq_eval_zero (logSourceIncrement M y),
    logSourceIncrement_const,←coeff_zero_eq_eval_zero,truncLogPoly_coeff_zero]
theorem logSourceTaylor_eval (n M K : ℕ) (hKM : K≤M) (y : TwoAdicClosure) :
    (logSourceTaylor n M y).eval (K:TwoAdicClosure) = unitLog n (logSource K y) := by
  rw [logSourceTaylor,eval_comp,logSourceIncrement_eval M K hKM,unitLog]
theorem logSourceTaylorDifference_eval (n M K : ℕ) (hKM : K≤M) (y : TwoAdicClosure) :
    (logSourceTaylorDifference n M y).eval (K:TwoAdicClosure) = sourceDifference n K y := by
  rw [logSourceTaylorDifference,eval_sub,logSourceTaylor_eval n M K hKM,
    logSourceTaylor_eval n M K hKM, sourceDifference]
theorem logSourceTaylorDifference_tail (n M : ℕ) {q : ℚ} {y : TwoAdicClosure}
    (hq : 0<q) (hy : closureVal y=(q:WithTop ℚ)) (j : ℕ) :
    (((j:ℚ)*q-(Nat.log 2 j:ℚ):ℚ):WithTop ℚ)≤closureVal ((logSourceTaylorDifference n M y).coeff j) := by
  have ha : PrincipalAt q (1+y) := by unfold PrincipalAt; rw [add_sub_cancel_left,hy]
  have hz : closureVal (y/(1+y))=(q:WithTop ℚ) := by
    rw [closureVal.map_div,hy,ha.val_zero hq,sub_zero]
  have hh : (((j:ℚ)*q-(Nat.log 2 j:ℚ):ℚ):WithTop ℚ)≤
      closureVal ((logSourceTaylor n M y).coeff j) :=
    truncated_log_degree_bound (logSourceIncrement_weighted M hq.le hy)
      (logSourceIncrement_const M y) n j
  have hh' : (((j:ℚ)*q-(Nat.log 2 j:ℚ):ℚ):WithTop ℚ)≤
      closureVal ((logSourceTaylor n M (y/(1+y))).coeff j) :=
    truncated_log_degree_bound (logSourceIncrement_weighted M hq.le hz)
      (logSourceIncrement_const M _) n j
  rw [logSourceTaylorDifference,coeff_sub]
  have hneg : (((j:ℚ)*q-(Nat.log 2 j:ℚ):ℚ):WithTop ℚ)≤
      closureVal (- (logSourceTaylor n M (y/(1+y))).coeff j) := by
    rw [closureVal.map_neg]
    exact hh'
  have hsum := closureVal.map_add ((logSourceTaylor n M y).coeff j)
    (-(logSourceTaylor n M (y/(1+y))).coeff j)
  exact (le_min hh hneg).trans (by simpa only [sub_eq_add_neg] using hsum)
end H1.NegFinite
end
end

/- Source module: H1NegLogTaylorQuadratic. -/
section
noncomputable section
namespace H1.NegFinite
open Polynomial Finset
local instance : CharZero TwoAdicClosure :=
  (RingHom.charZero_iff closureRat.injective).mp inferInstance
private theorem coeff_sq_low (U : TwoAdicClosure[X]) (h0 : U.coeff 0=0) :
    (U^2).coeff 0=0 ∧ (U^2).coeff 1=0 ∧
    (U^2).coeff 2=U.coeff 1^2 ∧ (U^2).coeff 3=2*U.coeff 1*U.coeff 2 := by
  constructor
  · simp [pow_two,h0]
  constructor
  · rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => U.coeff i*U.coeff j) 1]
    simp [Finset.sum_range_succ,h0]
  constructor
  · rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => U.coeff i*U.coeff j) 2]
    norm_num [Finset.sum_range_succ,h0,pow_two]
  · rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => U.coeff i*U.coeff j) 3]
    norm_num [Finset.sum_range_succ,h0]
    ring
theorem truncLogPoly_coeff_two (n : ℕ) (hn : 2≤n) (U : TwoAdicClosure[X])
    (h0 : U.coeff 0=0) :
    (((truncLogPoly TwoAdicClosure n).comp U).coeff 2) =
      U.coeff 2 - U.coeff 1^2/2 := by
  rw [truncLogPoly,Polynomial.sum_comp,finsetSum_coeff]
  simp only [mul_comp,C_comp,pow_comp,X_comp,coeff_C_mul]
  have hX : (X:TwoAdicClosure[X])∣U := X_dvd_iff.mpr h0
  have hSum : (∑ i∈range (2:ℕ), ((-1:TwoAdicClosure)^i / ((i+1:ℕ):TwoAdicClosure))*(U^(i+1)).coeff 2) =
      ∑ i∈range n, ((-1:TwoAdicClosure)^i / ((i+1:ℕ):TwoAdicClosure))*(U^(i+1)).coeff 2 := by
    apply sum_subset (range_mono hn)
    intro i hi hnot
    have hi2 : 2 < i+1 := by simp only [mem_range,not_lt] at hnot; omega
    rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX (i+1)) 2 hi2,mul_zero]
  rw [←hSum]
  norm_num [Finset.sum_range_succ,(coeff_sq_low U h0).2.2.1]
  ring
def sourceBi (M i : ℕ) : TwoAdicClosure[X] :=
  ∑ j∈range M, C (closureRat ((2:ℚ)^(j+1)*_root_.bernoulli (j+1)/(((j+1:ℕ).factorial):ℚ)) *
      (descPochhammer TwoAdicClosure (j+1)).coeff i)*X^(j+1)
theorem sourceBi_eval (M i : ℕ) (y : TwoAdicClosure) :
    (sourceBi M i).eval y = (logSourceIncrement M y).coeff i := by
  rw [sourceBi,logSourceIncrement,eval_finsetSum,finsetSum_coeff]
  apply sum_congr rfl
  intro j hj
  rw [eval_mul,eval_C,eval_pow,eval_X,coeff_C_mul]
  ring
theorem sourceBi_coeff (M i j : ℕ) :
    (sourceBi M i).coeff (j+1) =
      if j<M then closureRat ((2:ℚ)^(j+1)*_root_.bernoulli (j+1)/(((j+1:ℕ).factorial):ℚ)) *
        (descPochhammer TwoAdicClosure (j+1)).coeff i else 0 := by
  classical
  rw [sourceBi,finsetSum_coeff]
  simp only [C_mul_X_pow_eq_monomial,coeff_monomial, Nat.succ_inj]
  rw [Finset.sum_ite_eq']
  simp only [mem_range]
theorem sourceBi_const (M i : ℕ) : (sourceBi M i).coeff 0=0 := by
  rw [sourceBi,coeff_zero_eq_eval_zero,eval_finsetSum]
  apply sum_eq_zero
  intro j hj
  simp
theorem sourceBi_integral (M i : ℕ) : Weighted 0 0 (sourceBi M i) := by
  intro j
  simp only [mul_zero,add_zero,WithTop.coe_zero]
  cases j with
  | zero => rw [sourceBi_const,closureVal.map_zero]; exact le_top
  | succ j =>
    rw [sourceBi_coeff]
    by_cases h : j<M
    · rw [if_pos h,closureVal.map_mul]
      apply add_nonneg (logSourceScalar_integral (j+1) (Nat.succ_pos j))
      rw [←descPochhammer_map (Int.castRingHom TwoAdicClosure) (j+1),coeff_map]
      exact closureVal_integer_nonneg _
    · rw [if_neg h,closureVal.map_zero]; exact le_top
theorem sourceB1_linear (M : ℕ) (hM : 2≤M) : (sourceBi M 1).coeff 1 = -1 := by
  rw [sourceBi_coeff,if_pos (by omega),descPochhammer_one,coeff_X]
  norm_num [_root_.bernoulli_one]
theorem sourceB2_linear (M : ℕ) (hM : 2≤M) : (sourceBi M 2).coeff 1 = 0 := by
  rw [sourceBi_coeff,if_pos (by omega),descPochhammer_one,coeff_X]
  simp
theorem sourceB2_quadratic (M : ℕ) (hM : 2≤M) :
    (sourceBi M 2).coeff 2 = closureRat (1/3) := by
  rw [sourceBi_coeff,if_pos (by omega)]
  have hP : (descPochhammer TwoAdicClosure 2).coeff 2=1 := by
    simpa only [descPochhammer_natDegree] using
      (monic_descPochhammer TwoAdicClosure 2).coeff_natDegree
  rw [hP,mul_one]
  congr 1
  norm_num [_root_.bernoulli_two]
def sourceG2 (M : ℕ) : TwoAdicClosure[X] :=
  sourceBi M 2-C (closureRat (1/2))*(sourceBi M 1)^2
theorem sourceG2_eval (n M : ℕ) (hn : 2≤n) (y : TwoAdicClosure) :
    (sourceG2 M).eval y=(logSourceTaylor n M y).coeff 2 := by
  rw [sourceG2,eval_sub,eval_mul,eval_C,eval_pow,sourceBi_eval,sourceBi_eval,
    logSourceTaylor,truncLogPoly_coeff_two n hn _ (logSourceIncrement_const M y)]
  rw [map_div₀,map_one,map_ofNat]
  ring
theorem sourceG2_coeff_zero_one (M : ℕ) (hM : 2≤M) :
    (sourceG2 M).coeff 0=0 ∧ (sourceG2 M).coeff 1=0 := by
  have hq := coeff_sq_low (sourceBi M 1) (sourceBi_const M 1)
  simp [sourceG2,sourceBi_const,sourceB2_linear M hM,hq.1,hq.2.1]
theorem sourceG2_coeff_two (M : ℕ) (hM : 2≤M) :
    (sourceG2 M).coeff 2 = closureRat (-1/6) := by
  have hq := coeff_sq_low (sourceBi M 1) (sourceBi_const M 1)
  rw [sourceG2,coeff_sub,coeff_C_mul,hq.2.2.1,sourceB1_linear M hM,sourceB2_quadratic M hM]
  norm_num
theorem sourceG2_coeff_three_integral (M : ℕ) :
    0≤closureVal ((sourceG2 M).coeff 3) := by
  have hq := coeff_sq_low (sourceBi M 1) (sourceBi_const M 1)
  have h1 := sourceBi_integral M 1 1
  have h2 := sourceBi_integral M 1 2
  have h3 := sourceBi_integral M 2 3
  simp only [mul_zero,add_zero,WithTop.coe_zero] at h1 h2 h3
  rw [sourceG2,coeff_sub,coeff_C_mul,hq.2.2.2]
  have he (a b : TwoAdicClosure) : closureRat (1/2)*(2*a*b)=a*b := by
    rw [map_div₀,map_one,map_ofNat]
    ring
  rw [he,sub_eq_add_neg]
  have h' : 0≤closureVal (-((sourceBi M 1).coeff 1 * (sourceBi M 1).coeff 2)) := by
    rw [closureVal.map_neg,closureVal.map_mul]
    exact add_nonneg h1 h2
  exact (le_min h3 h').trans (closureVal.map_add _ _)
theorem sourceG2_coeff_all_lower (M j : ℕ) :
    ((-1:ℚ):WithTop ℚ) ≤ closureVal ((sourceG2 M).coeff j) := by
  have hhalf : closureVal (closureRat (1/2)) = ((-1:ℚ):WithTop ℚ) := by
    rw [map_div₀,map_one,closureVal.map_div,closureVal.map_one,closureVal_two,
      ←WithTop.coe_zero,←WithTop.coe_one,←WithTop.LinearOrderedAddCommGroup.coe_sub]
    norm_num
  have hL : Weighted 0 (-1) (C (closureRat (1/2))*(sourceBi M 1)^2) := by
    simpa only [add_zero] using
      (Weighted.constant (q:=0) hhalf.ge).mul ((sourceBi_integral M 1).pow 2)
  have hR : Weighted 0 (-1) (sourceBi M 2) := by
    intro i
    have hh := sourceBi_integral M 2 i
    simp only [mul_zero,zero_add,WithTop.coe_zero] at hh ⊢
    have hn : ((-1:ℚ):WithTop ℚ) ≤ 0 := by rw [←WithTop.coe_zero,WithTop.coe_le_coe]; norm_num
    exact hn.trans hh
  have h := (hR.sub hL) j
  simpa only [sourceG2,mul_zero,zero_add] using h
end H1.NegFinite
end
end

/- Source module: H1NegLogExactShell. -/
section
noncomputable section
namespace H1.NegFinite
open Polynomial Finset
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : CharZero TwoAdicClosure :=
  (RingHom.charZero_iff closureRat.injective).mp inferInstance
private def g2Contrib (M : ℕ) (y : TwoAdicClosure) (i : ℕ) : TwoAdicClosure :=
  (sourceG2 M).coeff i*y^i*(1-((1+y)^i)⁻¹)
private theorem g2_difference_sum (M : ℕ) (y : TwoAdicClosure) :
    (sourceG2 M).eval y - (sourceG2 M).eval (y/(1+y)) =
      ∑ i∈range ((sourceG2 M).natDegree+1), g2Contrib M y i := by
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range,←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  unfold g2Contrib
  rw [div_pow,div_eq_mul_inv]
  ring
theorem logSourceTaylorDifference_quadratic_exact (n M : ℕ) (hn : 2≤n) (hM : 2≤M)
    {q : ℚ} {y : TwoAdicClosure} (hq0 : 0<q) (hq1 : q<1) (hy : closureVal y=(q:WithTop ℚ)) :
    closureVal ((logSourceTaylorDifference n M y).coeff 2) =
      ((-1+4*q:ℚ):WithTop ℚ) := by
  rw [logSourceTaylorDifference,coeff_sub,←sourceG2_eval n M hn,
    ←sourceG2_eval n M hn,g2_difference_sum]
  have hC2 : (sourceG2 M).coeff 2≠0 := by
    rw [sourceG2_coeff_two M hM]
    exact closureRat.injective.ne (by norm_num : (-1/6:ℚ)≠0) |> fun h => by simpa only [map_zero] using h
  have hJ : 2∈range ((sourceG2 M).natDegree+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hC2))
  have hval : closureVal (g2Contrib M y 2) = ((-1+4*q:ℚ):WithTop ℚ) := by
    rw [g2Contrib,sourceG2_coeff_two M hM]
    exact quadratic_log_leader_val hy hq0 hq1
  have hB (i : ℕ) (b : ℚ) (hb : (b:WithTop ℚ) ≤ closureVal ((sourceG2 M).coeff i)) :
      ((b+(i:ℚ)*q+q:ℚ):WithTop ℚ) ≤ closureVal (g2Contrib M y i) := by
    have hi := inv_power_gap_val_lower hy hq0 i
    rw [g2Contrib,closureVal.map_mul,closureVal.map_mul,closureVal.map_pow,hy,
      ←WithTop.coe_nsmul,nsmul_eq_mul,WithTop.coe_add,WithTop.coe_add]
    exact add_le_add (add_le_add hb (le_refl _)) hi
  have htail : closureVal (g2Contrib M y 2) <
      closureVal (∑ i∈(range ((sourceG2 M).natDegree+1)).erase 2, g2Contrib M y i) := by
    rw [hval]
    apply closureVal.map_lt_sum' (WithTop.coe_lt_top _)
    intro i hi
    have hne : i≠2 := ne_of_mem_erase hi
    by_cases hip : i≤3
    · have hi' : i=0 ∨ i=1 ∨ i=3 := by omega
      rcases hi' with rfl|rfl|rfl
      · rw [show g2Contrib M y 0=0 by simp [g2Contrib,(sourceG2_coeff_zero_one M hM).1],
          closureVal.map_zero]
        exact WithTop.coe_lt_top _
      · rw [show g2Contrib M y 1=0 by simp [g2Contrib,(sourceG2_coeff_zero_one M hM).2],
          closureVal.map_zero]
        exact WithTop.coe_lt_top _
      · have h0 : (0:WithTop ℚ)≤closureVal ((sourceG2 M).coeff 3) :=
          sourceG2_coeff_three_integral M
        refine lt_of_lt_of_le ?_ (hB 3 0 (by simpa only [WithTop.coe_zero] using h0))
        rw [WithTop.coe_lt_coe]
        norm_num
        linarith
    · refine lt_of_lt_of_le ?_ (hB i (-1) (sourceG2_coeff_all_lower M i))
      rw [WithTop.coe_lt_coe]
      have h4 : (4:ℚ) ≤ i := by exact_mod_cast (show 4 ≤ i by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr h4) hq0.le]
  have hEq := closureVal.map_add_eq_of_lt_right htail
  rwa [sum_erase_add _ _ hJ,hval] at hEq
theorem actual_uniform_negative_shell {t d e : ℕ} (ht : 0<t)
    (hd : Odd d) (he : Odd e) (hd1 : 1<d) (hde : d<e)
    (x : TwoAdicClosure) (hneg : closureVal x<0)
    (hr : (rationalP (2^t*d)).eval₂ closureRat x=0)
    (hs : (rationalP (2^t*e)).eval₂ closureRat x=0) :
    (d:ℚ) = (padicValNat 2 (e-d):ℚ)+2*(t:ℚ)-1+4/((2^t:ℕ):ℚ) := by
  obtain ⟨n,hn,hprec⟩ := exists_logPrecision_gt t d
  let H : ℕ := 2^t
  let M : ℕ := H*e
  let y : TwoAdicClosure := x⁻¹
  let q : ℚ := 1/(H:ℚ)
  let P := logSourceTaylorDifference n M y
  have hH : (2:ℕ)≤H := by
    simpa [H] using Nat.pow_le_pow_right (by decide : 0<2) ht
  have hM : 2≤M := by
    have hm : H≤M := by
      dsimp [M]
      simpa using Nat.mul_le_mul_left H (show 1≤e by omega)
    exact hH.trans hm
  have hHq : (2:ℚ)≤H := by exact_mod_cast hH
  have hH0 : (0:ℚ)<H := by linarith
  have hq0 : 0<q := div_pos (by norm_num) hH0
  have hq1 : q<1 := (div_lt_iff₀ hH0).mpr (by linarith)
  have hy : closureVal y=(q:WithTop ℚ) := by
    dsimp [y]
    rw [closureVal.map_inv,actual_centered_negative_root_closure x t d ht hd hd1 hneg hr,
      ←WithTop.LinearOrderedAddCommGroup.coe_neg]
    congr 1
    dsimp [H,q]
    ring
  have hP0 : P.coeff 0=0 := by simp [P,logSourceTaylorDifference,logSourceTaylor_const]
  have hP2 := logSourceTaylorDifference_quadratic_exact n M hn hM hq0 hq1 hy
  have hTail (j : ℕ) (_ : 3≤j) := logSourceTaylorDifference_tail n M hq0 hy j
  have hVal := dividedPolynomialValue_exact (P:=P) (t:=t) ht (show 0<d by omega) hde hP0 hP2 hTail
  have hmD : H*d≤M := Nat.mul_le_mul_left H hde.le
  have hmE : H*e≤M := le_rfl
  have hEval : dividedPolynomialValue P (H:TwoAdicClosure) d e =
      sourceDivided n t e y-sourceDivided n t d y := by
    unfold dividedPolynomialValue P sourceDivided
    rw [←Nat.cast_mul,←Nat.cast_mul,
      logSourceTaylorDifference_eval n M (H*e) hmE,
      logSourceTaylorDifference_eval n M (H*d) hmD]
  change closureVal (dividedPolynomialValue P (H:TwoAdicClosure) d e)=_ at hVal
  rw [hEval] at hVal
  have hAct := actual_common_root_finite_source_exact (show 1≤n by omega) ht hd he hd1 hde hprec x hneg hr hs
  have heq := WithTop.coe_inj.mp (hAct.symm.trans hVal)
  convert heq using 1; ring
theorem actual_no_common_negative_ge_three {t d e : ℕ} (ht : 3≤t)
    (hd : Odd d) (he : Odd e) (hde : d<e)
    (x : TwoAdicClosure) (hneg : closureVal x<0)
    (hr : (rationalP (2^t*d)).eval₂ closureRat x=0)
    (hs : (rationalP (2^t*e)).eval₂ closureRat x=0) : False := by
  by_cases hd1 : 1<d
  · exact no_exact_log_shell_ge_three d (padicValNat 2 (e-d)) t ht
      (actual_uniform_negative_shell (by omega) hd he hd1 hde x hneg hr hs)
  · have h : d=1 := by rcases hd with ⟨k,hk⟩; omega
    have hr' : (rationalP (2^t)).eval₂ closureRat x=0 := by simpa [h] using hr
    exact (not_lt_of_ge (actual_pure_roots_integral_closure x t hr')) hneg
end H1.NegFinite
end
end

/- Source module: H1NegEndpoints. -/
section
noncomputable section
open Polynomial
namespace H1.NegFinite
private theorem coeff0_rationalP (n : ℕ) : (rationalP n).coeff 0 = 0 := by
  simp [rationalP, Polynomial.coeff_bernoulli]
private theorem coeff1_rationalP_even (n : ℕ) (hn : 4≤n) (he : Even n) :
    (rationalP n).coeff 1 = 0 := by
  rcases he with ⟨k,hk⟩
  have hodd : Odd (n-1) := ⟨k-1, by omega⟩
  have hb := _root_.bernoulli_eq_zero_of_odd hodd (by omega : 1<n-1)
  simp [rationalP, Polynomial.coeff_bernoulli, show 1≤n by omega, hb]
private theorem coeff2_rationalP_even_ne (n : ℕ) (hn : 4≤n) (he : Even n) :
    (rationalP n).coeff 2 ≠ 0 := by
  rcases he with ⟨k,hk⟩
  have hForm : n-2 = 2*(k-1) := by omega
  have hb : _root_.bernoulli (n-2) ≠ 0 := by
    rw [hForm]
    exact OMA.R_mo_490214_R1.bernoulli_two_mul_ne_zero (by omega)
  have hc : (n.choose 2 : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : 2≤n)).ne'
  simpa [rationalP, Polynomial.coeff_bernoulli, show 2≤n by omega] using mul_ne_zero hb hc
theorem rationalP_even_ne_zero (n : ℕ) (hn : 4≤n) (he : Even n) : rationalP n ≠ 0 := by
  intro h
  exact coeff2_rationalP_even_ne n hn he (by simp [h])
theorem rootMultiplicity_rationalP_zero (n : ℕ) (hn : 4≤n) (he : Even n) :
    (rationalP n).rootMultiplicity 0 = 2 := by
  have hp := rationalP_even_ne_zero n hn he
  have hd2 : X^2 ∣ rationalP n := by
    rw [X_pow_dvd_iff]
    intro i hi
    interval_cases i
    · exact coeff0_rationalP n
    · exact coeff1_rationalP_even n hn he
  have lower : 2 ≤ (rationalP n).rootMultiplicity 0 :=
    (le_rootMultiplicity_iff hp).2 (by simpa using hd2)
  have upper : ¬ 3 ≤ (rationalP n).rootMultiplicity 0 := by
    intro h
    have hd3 : X^3 ∣ rationalP n := by
      simpa using (le_rootMultiplicity_iff hp).1 h
    exact coeff2_rationalP_even_ne n hn he ((X_pow_dvd_iff.mp hd3) 2 (by decide))
  omega
theorem rationalP_even_reflect (n : ℕ) (he : Even n) :
    (rationalP n).comp (1-X) = rationalP n := by
  have hsgn : (-1 : ℚ[X])^n = 1 := he.neg_one_pow
  simp [rationalP, sub_comp, Polynomial.bernoulli_comp_one_sub_X, hsgn]
theorem rootMultiplicity_rationalP_one (n : ℕ) (hn : 4≤n) (he : Even n) :
    (rationalP n).rootMultiplicity 1 = 2 := by
  have hArg : C (-1 : ℚ) * (X : ℚ[X]) + C 1 = 1-X := by
    norm_num
    ring
  have h := rootMultiplicity_comp_C_mul_X_add_C (rationalP n)
    (-1 : ℚ) 1 0 (by exact isUnit_one.neg)
  rw [hArg, rationalP_even_reflect n he] at h
  simpa using h.symm.trans (rootMultiplicity_rationalP_zero n hn he)
theorem standardFactor_dvd_rationalP (n : ℕ) (hn : 4≤n) (he : Even n) :
    standardFactor ℚ ∣ rationalP n := by
  have hp := rationalP_even_ne_zero n hn he
  have h0 := (le_rootMultiplicity_iff hp).1 (by rw [rootMultiplicity_rationalP_zero n hn he])
  have h1 := (le_rootMultiplicity_iff hp).1 (by rw [rootMultiplicity_rationalP_one n hn he])
  have hc : IsCoprime (X : ℚ[X]) (X-1) := ⟨1,-1, by ring⟩
  exact (hc.pow (m:=2) (n:=2)).mul_dvd (by simpa using h0) (by simpa using h1)
theorem factor_rationalP_even (n : ℕ) (hn : 4≤n) (he : Even n) :
    rationalP n = standardFactor ℚ * rationalRest n := by
  unfold rationalRest
  have h0 : rationalP n %ₘ standardFactor ℚ = 0 :=
    (modByMonic_eq_zero_iff_dvd std_monic).2 (standardFactor_dvd_rationalP n hn he)
  simpa [h0] using (modByMonic_add_div (rationalP n) (standardFactor ℚ)).symm
theorem actual_rational_factor_and_coprime (mn : ℕ×ℕ) (hmn : mn ∈ pairs) :
    ∃ U V : ℚ[X], rationalP mn.1 = standardFactor ℚ * U ∧
      rationalP mn.2 = standardFactor ℚ * V ∧ IsCoprime U V := by
  have hsmall : pairs.all (fun x => decide (4≤x.1 ∧ 4≤x.2 ∧ Even x.1 ∧ Even x.2)) = true := by
    decide +kernel
  have hguard : 4≤mn.1 ∧ 4≤mn.2 ∧ Even mn.1 ∧ Even mn.2 :=
    of_decide_eq_true ((List.all_eq_true.mp hsmall) mn hmn)
  exact ⟨rationalRest mn.1, rationalRest mn.2,
    factor_rationalP_even _ hguard.1 hguard.2.2.1,
    factor_rationalP_even _ hguard.2.1 hguard.2.2.2,
    actual_rational_coprime mn hmn⟩
end H1.NegFinite
end
end

/- Source module: H1NegLogLowCases. -/
section
noncomputable section
namespace H1.NegFinite
open Polynomial
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : CharZero TwoAdicClosure :=
  (RingHom.charZero_iff closureRat.injective).mp inferInstance
private theorem pow_ge_mul_from_eleven (d : ℕ) (hd : 11 ≤ d) :
    11*d ≤ 2^(d-4) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [show (d+1)-4=(d-4)+1 by omega,pow_succ]
    omega
private theorem all_small_forced_pairs :
    ∀ t : Fin 3, ∀ d : Fin 10, ∀ e : Fin 108,
      0 < t.val → 1 < d.val → d.val % 2=1 → e.val % 2=1 →
      d.val < e.val → e.val < 12*d.val →
      2^(d.val-(t.val+2)) ∣ e.val-d.val →
      ¬2^(d.val-(t.val+2)+1) ∣ e.val-d.val →
      ((2^t.val*d.val,2^t.val*e.val):ℕ×ℕ) ∈ pairs := by
  decide +kernel
theorem degree_pair_mem_of_low_exact_shell {t d e : ℕ} (ht0 : 0 < t) (ht2 : t≤2)
    (hd1 : 1 < d) (hd : Odd d) (he : Odd e) (hde : d < e)
    (hratio : e < 12*d)
    (hshell : (d:ℚ) = (padicValNat 2 (e-d):ℚ)+2*(t:ℚ)-1+4/((2^t:ℕ):ℚ)) :
    ((2^t*d,2^t*e):ℕ×ℕ) ∈ pairs := by
  let s := padicValNat 2 (e-d)
  have hs : d=s+(t+2) := by
    have hT : t=1 ∨ t=2 := by omega
    rcases hT with rfl|rfl
    · have h : (d:ℚ) = (s:ℚ)+3 := by
        change (d:ℚ)=(s:ℚ)+2*(1:ℚ)-1+4/((2^1:ℕ):ℚ) at hshell
        linarith
      exact_mod_cast h
    · have h : (d:ℚ) = (s:ℚ)+4 := by
        change (d:ℚ)=(s:ℚ)+2*(2:ℚ)-1+4/((2^2:ℕ):ℚ) at hshell
        linarith
      exact_mod_cast h
  have hdvd : (2:ℕ)^s ∣ e-d := pow_padicValNat_dvd
  have hpos : 0 < e-d := by omega
  have hnot : ¬ (2:ℕ)^(s+1) ∣ e-d :=
    pow_succ_padicValNat_not_dvd hpos.ne'
  have hd10 : d≤10 := by
    by_contra! h11
    have hpow : 2^(d-4) ∣ e-d :=
      (pow_dvd_pow 2 (show d-4≤s by omega)).trans hdvd
    have hmin := Nat.le_of_dvd hpos hpow
    have hgeo := pow_ge_mul_from_eleven d (by omega)
    omega
  have hdo := Nat.odd_iff.mp hd
  have heo := Nat.odd_iff.mp he
  have hd9 : d<10 := by omega
  have he108 : e<108 := by omega
  have ht3 : t<3 := by omega
  have haux : d-(t+2)=s := by omega
  exact all_small_forced_pairs ⟨t,ht3⟩ ⟨d,hd9⟩ ⟨e,he108⟩
    ht0 hd1 hdo heo hde hratio (by rwa [haux]) (by rwa [haux])
private theorem no_negative_root_from_pair_certificate (M N : ℕ) (hmn : (M,N) ∈ pairs)
    (x : TwoAdicClosure) (hneg : closureVal x < 0)
    (hr : (rationalP M).eval₂ closureRat x=0) (hs : (rationalP N).eval₂ closureRat x=0) :
    False := by
  obtain ⟨U,V,hU,hV,hcop⟩ := actual_rational_factor_and_coprime (M,N) hmn
  change rationalP M=standardFactor ℚ*U at hU
  change rationalP N=standardFactor ℚ*V at hV
  have hx0 : x≠0 := by
    intro hx
    rw [hx,closureVal.map_zero] at hneg
    exact not_top_lt hneg
  have hx1 : x≠1 := by
    intro hx
    rw [hx,closureVal.map_one] at hneg
    exact lt_irrefl _ hneg
  have hb : (standardFactor ℚ).eval₂ closureRat x≠0 := by
    unfold standardFactor
    simp [eval₂_mul,eval₂_pow,eval₂_sub,hx0,sub_ne_zero.mpr hx1]
  rw [hU,eval₂_mul] at hr
  rw [hV,eval₂_mul] at hs
  have hUr := (mul_eq_zero.mp hr).resolve_left hb
  have hVr := (mul_eq_zero.mp hs).resolve_left hb
  have hcr := hcop.map (eval₂RingHom closureRat x)
  change IsCoprime (U.eval₂ closureRat x) (V.eval₂ closureRat x) at hcr
  rw [hUr,hVr] at hcr
  obtain ⟨a,b,hab⟩ := hcr
  simp at hab
theorem no_common_negative_under_ratio {t u d e : ℕ}
    (ht : 0<t) (hu : 0<u) (hd : Odd d) (he : Odd e)
    (hord : 2^t*d < 2^u*e)
    (hScaleRatio : t=u → t≤2 → 2^u*e < 12*(2^t*d))
    (x : TwoAdicClosure) (hneg : closureVal x < 0)
    (hr : (rationalP (2^t*d)).eval₂ closureRat x=0)
    (hs : (rationalP (2^u*e)).eval₂ closureRat x=0) : False := by
  have htEq := common_negative_root_equal_scale_closure x t u d e ht hu hd he hneg hr hs
  subst u
  have hde : d<e := Nat.lt_of_mul_lt_mul_left hord
  by_cases h3 : 3≤t
  · exact actual_no_common_negative_ge_three h3 hd he hde x hneg hr hs
  by_cases hd1 : 1<d
  · have ht2 : t≤2 := by omega
    have hratio := hScaleRatio rfl ht2
    rw [Nat.mul_left_comm 12 (2^t) d] at hratio
    have hrde : e<12*d := Nat.lt_of_mul_lt_mul_left hratio
    have hshell := actual_uniform_negative_shell ht hd he hd1 hde x hneg hr hs
    have hmem := degree_pair_mem_of_low_exact_shell ht ht2 hd1 hd he hde hrde hshell
    exact no_negative_root_from_pair_certificate _ _ hmem x hneg hr hs
  · have h : d=1 := by rcases hd with ⟨k,hk⟩; omega
    have hz : (rationalP (2^t)).eval₂ closureRat x=0 := by simpa [h] using hr
    exact (not_lt_of_ge (actual_pure_roots_integral_closure x t hz)) hneg
private theorem dyadic_odd_part (n : ℕ) (hn : n≠0) :
    ∃ d : ℕ, n=2^(padicValNat 2 n)*d ∧ Odd d := by
  let a := padicValNat 2 n
  let d := n/2^a
  have hd : n=2^a*d := (Nat.mul_div_cancel' (pow_padicValNat_dvd (p:=2) (n:=n))).symm
  refine ⟨d,hd,Nat.not_even_iff_odd.mp ?_⟩
  intro he
  have hD : 2∣d := even_iff_two_dvd.mp he
  have hh : 2^(a+1)∣n := by
    obtain ⟨b,hb⟩ := hD
    rw [hd,hb,pow_succ,←mul_assoc]
    exact dvd_mul_right _ b
  exact pow_succ_padicValNat_not_dvd hn hh
theorem no_common_negative_even_under_ratio {M N : ℕ} (hM : 0<M) (hMN : M<N)
    (heM : Even M) (heN : Even N)
    (hScaleRatio : padicValNat 2 M=padicValNat 2 N → padicValNat 2 M≤2 → N<12*M)
    (x : TwoAdicClosure) (hneg : closureVal x<0)
    (hr : (rationalP M).eval₂ closureRat x=0) (hs : (rationalP N).eval₂ closureRat x=0) :
    False := by
  obtain ⟨d,hD,hd⟩ := dyadic_odd_part M hM.ne'
  obtain ⟨e,hE,he⟩ := dyadic_odd_part N (hM.trans hMN).ne'
  have hTwo {k : ℕ} (hk : k≠0) (he : Even k) : 0<padicValNat 2 k := by
    apply (padicValNat_dvd_iff_le (p:=2) (n:=1) hk).mp
    simpa using even_iff_two_dvd.mp he
  refine no_common_negative_under_ratio (hTwo hM.ne' heM) (hTwo (hM.trans hMN).ne' heN)
    hd he ?_ ?_ x hneg ?_ ?_
  · rwa [←hD,←hE]
  · intro htu ht2
    rw [←hD,←hE]
    exact hScaleRatio htu ht2
  · rwa [←hD]
  · rwa [←hE]
end H1.NegFinite
end
end

/- Source module: H1EndBand. -/
section
noncomputable section
namespace H1.EndpointDisks
open Polynomial Finset H1.NegFinite
variable {K : Type*} [Field K]
def sliceTerm (x : K) (P : K[X]) (i : ℕ) : K := P.coeff i*x^i
structure AtBand (v : AddValuation K (WithTop ℚ)) (x : K) (P : K[X])
    (m : ℚ) (lo hi : ℕ) : Prop where
  ordered : lo ≤ hi
  bound : ∀ i, (m:WithTop ℚ) ≤ v (sliceTerm x P i)
  low_hit : v (sliceTerm x P lo)=(m:WithTop ℚ)
  high_hit : v (sliceTerm x P hi)=(m:WithTop ℚ)
  outside_low : ∀ i, i < lo → (m:WithTop ℚ) < v (sliceTerm x P i)
  outside_high : ∀ i, hi < i → (m:WithTop ℚ) < v (sliceTerm x P i)
namespace AtBand
variable {v : AddValuation K (WithTop ℚ)} {x : K} {P Q : K[X]} {m n : ℚ}
    {lo hi lq hq : ℕ}
theorem unique_edges (h : AtBand v x P m lo hi) (h' : AtBand v x P n lq hq) :
    lo=lq ∧ hi=hq := by
  have he : (m:WithTop ℚ)=(n:WithTop ℚ) := by
    apply le_antisymm
    · simpa only [h'.low_hit] using h.bound lq
    · simpa only [h.low_hit] using h'.bound lo
  constructor
  · by_contra hn
    rcases lt_or_gt_of_ne hn with ha|hb
    · have h0 := h'.outside_low lo ha
      rw [h.low_hit,he] at h0
      exact lt_irrefl _ h0
    · have h0 := h.outside_low lq hb
      rw [h'.low_hit,he] at h0
      exact lt_irrefl _ h0
  · by_contra hn
    rcases lt_or_gt_of_ne hn with ha|hb
    · have h0 := h.outside_high hq ha
      rw [h'.high_hit,he] at h0
      exact lt_irrefl _ h0
    · have h0 := h'.outside_high hi hb
      rw [h.high_hit,he] at h0
      exact lt_irrefl _ h0
private theorem sliceTerm_mul (x : K) (P Q : K[X]) (k : ℕ) :
    sliceTerm x (P*Q) k =
      ∑ ij∈antidiagonal k, sliceTerm x P ij.1*sliceTerm x Q ij.2 := by
  rw [sliceTerm,coeff_mul,sum_mul]
  apply sum_congr rfl
  intro ij hij
  have h := mem_antidiagonal.mp hij
  rw [←h,pow_add]
  unfold sliceTerm
  ring
private theorem exact_min_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → K) (i : ι) (hi : i∈s) (m : ℚ)
    (he : v (f i)=(m:WithTop ℚ)) (hlt : ∀ j∈s, j≠i → (m:WithTop ℚ) < v (f j)) :
    v (∑ j∈s, f j)=(m:WithTop ℚ) := by
  have ht : v (f i) < v (∑ j∈s.erase i, f j) := by
    rw [he]
    apply v.map_lt_sum' (WithTop.coe_lt_top _)
    exact fun j hj => hlt j (mem_of_mem_erase hj) (ne_of_mem_erase hj)
  have hh := v.map_add_eq_of_lt_right ht
  rwa [sum_erase_add _ _ hi,he] at hh
theorem mul (hp : AtBand v x P m lo hi) (hq' : AtBand v x Q n lq hq) :
    AtBand v x (P*Q) (m+n) (lo+lq) (hi+hq) := by
  let f := fun ij : ℕ×ℕ => sliceTerm x P ij.1*sliceTerm x Q ij.2
  have w (ij : ℕ×ℕ) : ((m+n:ℚ):WithTop ℚ) ≤ v (f ij) := by
    rw [WithTop.coe_add]
    exact (add_le_add (hp.bound ij.1) (hq'.bound ij.2)).trans_eq (v.map_mul _ _).symm
  have sl (ij : ℕ×ℕ) (hs : (m:WithTop ℚ) < v (sliceTerm x P ij.1)) :
      ((m+n:ℚ):WithTop ℚ) < v (f ij) := by
    rw [WithTop.coe_add,show v (f ij)=_ from v.map_mul _ _]
    exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top hs (hq'.bound ij.2)
  have sr (ij : ℕ×ℕ) (hs : (n:WithTop ℚ) < v (sliceTerm x Q ij.2)) :
      ((m+n:ℚ):WithTop ℚ) < v (f ij) := by
    rw [WithTop.coe_add,show v (f ij)=_ from v.map_mul _ _]
    exact WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top (hp.bound ij.1) hs
  have hits (i j : ℕ) (hi : v (sliceTerm x P i)=(m:WithTop ℚ))
      (hj : v (sliceTerm x Q j)=(n:WithTop ℚ)) :
      v (f (i,j))=((m+n:ℚ):WithTop ℚ) := by
    rw [show v (f (i,j)) = _ from v.map_mul _ _,hi,hj,WithTop.coe_add]
  refine ⟨add_le_add hp.ordered hq'.ordered,?_,?_,?_,?_,?_⟩
  · intro i
    rw [sliceTerm_mul]
    exact v.map_le_sum (fun ij _ => w ij)
  · rw [sliceTerm_mul]
    apply exact_min_sum (antidiagonal (lo+lq)) f (lo,lq) (mem_antidiagonal.mpr rfl) _ (hits _ _ hp.low_hit hq'.low_hit)
    intro ij hmem hne
    have he := mem_antidiagonal.mp hmem
    have hind : ij.1≠lo ∨ ij.2≠lq := by
      by_contra! h
      exact hne (Prod.ext h.1 h.2)
    by_cases h : ij.1 < lo
    · exact sl ij (hp.outside_low _ h)
    · exact sr ij (hq'.outside_low _ (by omega))
  · rw [sliceTerm_mul]
    apply exact_min_sum (antidiagonal (hi+hq)) f (hi,hq) (mem_antidiagonal.mpr rfl) _ (hits _ _ hp.high_hit hq'.high_hit)
    intro ij hmem hne
    have he := mem_antidiagonal.mp hmem
    have hind : ij.1≠hi ∨ ij.2≠hq := by
      by_contra! h
      exact hne (Prod.ext h.1 h.2)
    by_cases h : hi < ij.1
    · exact sl ij (hp.outside_high _ h)
    · exact sr ij (hq'.outside_high _ (by omega))
  · intro k hk
    rw [sliceTerm_mul]
    apply v.map_lt_sum' (WithTop.coe_lt_top _)
    intro ij hij
    have he := mem_antidiagonal.mp hij
    by_cases h : ij.1 < lo
    · exact sl ij (hp.outside_low _ h)
    · exact sr ij (hq'.outside_low _ (by omega))
  · intro k hk
    rw [sliceTerm_mul]
    apply v.map_lt_sum' (WithTop.coe_lt_top _)
    intro ij hij
    have he := mem_antidiagonal.mp hij
    by_cases h : hi < ij.1
    · exact sl ij (hp.outside_high _ h)
    · exact sr ij (hq'.outside_high _ (by omega))
private theorem term_C_zero (c : K) : sliceTerm x (C c) 0=c := by simp [sliceTerm]
private theorem term_C_pos (c : K) {i : ℕ} (hi : i≠0) : sliceTerm x (C c) i=0 := by
  rw [sliceTerm,coeff_C,if_neg hi,zero_mul]
theorem constant {c : K} (hc : v c=(m:WithTop ℚ)) : AtBand v x (C c) m 0 0 := by
  have hC0 : v (sliceTerm x (C c) 0)=(m:WithTop ℚ) := by rw [term_C_zero,hc]
  refine ⟨le_rfl,?_,hC0,hC0,?_,?_⟩
  · intro i
    by_cases hi : i=0
    · simp [hi,hC0]
    · rw [term_C_pos _ hi,v.map_zero]; exact le_top
  · intro i hi; omega
  · intro i hi
    rw [term_C_pos _ hi.ne',v.map_zero]
    exact WithTop.coe_lt_top _
private theorem term_linear_zero (z : K) : sliceTerm x (X-C z) 0= -z := by simp [sliceTerm]
private theorem term_linear_one (z : K) : sliceTerm x (X-C z) 1=x := by simp [sliceTerm]
private theorem term_linear_hi (z : K) {i : ℕ} (hi : 1 < i) : sliceTerm x (X-C z) i=0 := by
  rw [sliceTerm,coeff_sub,coeff_X,coeff_C,if_neg (by omega),if_neg (by omega),sub_zero,zero_mul]
theorem linear_width (z : K) (hx : v x=(m:WithTop ℚ)) :
    ∃ w : ℚ, ∃ a b : ℕ, AtBand v x (X-C z) w a b ∧
      b-a= if v z=v x then 1 else 0 := by
  classical
  have h0 : v (sliceTerm x (X-C z) 0)=v z := by rw [term_linear_zero,v.map_neg]
  have h1 : v (sliceTerm x (X-C z) 1)=(m:WithTop ℚ) := by rw [term_linear_one,hx]
  have hi (i : ℕ) (hi : 1 < i) : v (sliceTerm x (X-C z) i)=⊤ := by
    rw [term_linear_hi _ hi,v.map_zero]
  rcases lt_trichotomy (v z) ((m:ℚ):WithTop ℚ) with hz|hz|hz
  · have hf : v z≠⊤ := (hz.trans (WithTop.coe_lt_top _)).ne
    obtain ⟨w,hw⟩ := WithTop.ne_top_iff_exists.mp hf
    have h0' := h0.trans hw.symm
    refine ⟨w,0,0,⟨le_rfl,?_,h0',h0',?_,?_⟩,?_⟩
    · intro i
      by_cases hi0 : i=0
      · simp [hi0,h0']
      by_cases hi1 : i=1
      · rw [hi1,h1,hw]; exact hz.le
      · rw [hi i (by omega)]; exact le_top
    · intro i h'; omega
    · intro i hi0
      by_cases hi1 : i=1
      · rw [hi1,h1,hw]; exact hz
      · rw [hi i (by omega)]; exact WithTop.coe_lt_top _
    · rw [hx,if_neg hz.ne]
  · refine ⟨m,0,1,⟨by omega,?_,h0.trans hz,h1,?_,?_⟩,?_⟩
    · intro i
      by_cases hi0 : i=0
      · simp [hi0,h0,hz]
      by_cases hi1 : i=1
      · simp [hi1,h1]
      · rw [hi i (by omega)]; exact le_top
    · intro i h'; omega
    · intro i h'; rw [hi i h']; exact WithTop.coe_lt_top _
    · rw [hx,if_pos hz]
  · refine ⟨m,1,1,⟨le_rfl,?_,h1,h1,?_,?_⟩,?_⟩
    · intro i
      by_cases hi0 : i=0
      · rw [hi0,h0]; exact hz.le
      by_cases hi1 : i=1
      · simp [hi1,h1]
      · rw [hi i (by omega)]; exact le_top
    · intro i h'; have h'0 : i=0 := by omega
      rw [h'0,h0]; exact hz
    · intro i h'; rw [hi i h']; exact WithTop.coe_lt_top _
    · rw [hx,if_neg hz.ne']
theorem prod_linear_width {m : ℚ} (hx : v x=(m:WithTop ℚ)) (S : Multiset K) :
    ∃ w : ℚ, ∃ a b : ℕ,
      AtBand v x (S.map (fun z => (X:K[X])-C z)).prod w a b ∧
      b-a = S.countP (fun z => v z=v x) := by
  classical
  induction S using Multiset.induction_on with
  | empty =>
    refine ⟨0,0,0,?_,by simp⟩
    simp only [Multiset.map_zero,Multiset.prod_zero,← C_1]
    exact constant (by simp)
  | cons z S ih =>
    obtain ⟨w,a,b,h,zv⟩ := linear_width (v:=v) z hx
    obtain ⟨w',a',b',h',hS⟩ := ih
    refine ⟨w+w',a+a',b+b',?_,?_⟩
    · simpa only [Multiset.map_cons,Multiset.prod_cons] using h.mul h'
    · have ho := h.ordered
      have ho' := h'.ordered
      by_cases hh : v z=v x
      · simp [hh] at zv ⊢
        omega
      · simp [hh] at zv ⊢
        omega
end AtBand
end H1.EndpointDisks
end
end

/- Source module: H1EndIdentities. -/
section
noncomputable section
namespace H1.EndpointDisks
open Polynomial Finset H1.NegFinite
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : CharZero TwoAdicClosure :=
  (RingHom.charZero_iff closureRat.injective).mp inferInstance
def scaledBernPoly (K : ℕ) : ℚ[X] := C 2 * Polynomial.bernoulli K
def scaledP (K : ℕ) : ℚ[X] := C 2 * rationalP K
theorem scaledP_derivative (K : ℕ) :
    (scaledP K).derivative = C (K:ℚ)*scaledBernPoly (K-1) := by
  rw [scaledP, rationalP, derivative_C_mul, derivative_sub, derivative_C, sub_zero,
    derivative_bernoulli, scaledBernPoly, C_eq_natCast]
  simp only [map_ofNat]
  ring
theorem scaledP_comp_neg (K : ℕ) (hK : Even K) :
    (scaledP K).comp (-X) = scaledP K + C (2*(K:ℚ))*X^(K-1) := by
  unfold scaledP rationalP
  rw [mul_comp,C_comp,sub_comp,C_comp,bernoulli_comp_neg_X]
  simp only [show (-1:ℤ)^K=1 from by simpa using hK.neg_pow (1:ℤ), one_zsmul,
    nsmul_eq_mul,←C_eq_natCast,map_mul]
  ring
theorem scaledP_comp_reflect (K : ℕ) (hK : Even K) :
    (scaledP K).comp (1-X) = scaledP K := by
  unfold scaledP rationalP
  rw [mul_comp,C_comp,sub_comp,C_comp,bernoulli_comp_one_sub_X]
  simp [show (-1:ℚ[X])^K=1 from by simpa using hK.neg_pow (1:ℚ[X])]
theorem scaledP_eval_reflect (K : ℕ) (hK : Even K) (x : TwoAdicClosure) :
    (scaledP K).eval₂ closureRat (1-x) = (scaledP K).eval₂ closureRat x := by
  have h := congrArg (fun f : ℚ[X] => f.eval₂ closureRat x) (scaledP_comp_reflect K hK)
  simpa only [eval₂_comp,eval₂_sub,eval₂_one,eval₂_X] using h
theorem scaledP_eval_neg_at_root (K : ℕ) (hK : Even K) (x : TwoAdicClosure)
    (hx : (scaledP K).eval₂ closureRat x=0) :
    (scaledP K).eval₂ closureRat (-x) = closureRat (2*(K:ℚ))*x^(K-1) := by
  have h := congrArg (fun f : ℚ[X] => f.eval₂ closureRat x) (scaledP_comp_neg K hK)
  simpa only [eval₂_comp,eval₂_neg,eval₂_X,eval₂_add,eval₂_mul,eval₂_C,eval₂_pow,hx,zero_add] using h
theorem scaledP_eval_two_sub_at_root (K : ℕ) (hK : Even K) (x : TwoAdicClosure)
    (hx : (scaledP K).eval₂ closureRat x=0) :
    (scaledP K).eval₂ closureRat (2-x) = closureRat (2*(K:ℚ))*(1-x)^(K-1) := by
  have hy : (scaledP K).eval₂ closureRat (1-x)=0 := (scaledP_eval_reflect K hK x).trans hx
  have hz := scaledP_eval_neg_at_root K hK (1-x) hy
  simpa only [show 2-x=1-(-(1-x)) by ring,scaledP_eval_reflect K hK] using hz
theorem closure_doubleBern_nonneg (n : ℕ) :
    0≤closureVal (closureRat (2*_root_.bernoulli n)) := by
  have h2 : padicValRat 2 (2:ℚ)=1 := by simpa using padicValRat.self (p:=2) (by decide)
  rw [closureVal_rat]
  by_cases hn : _root_.bernoulli n=0
  · simp [hn,ratV2]
  rw [ratV2,if_neg (mul_ne_zero (by norm_num) hn),padicValRat.mul (by norm_num) hn,h2,
    ←WithTop.coe_zero,WithTop.coe_le_coe]
  have hv := bernoulli_ratVal_lower n
  exact_mod_cast (show (0:ℤ)≤1+padicValRat 2 (_root_.bernoulli n) by omega)
theorem closure_doubleBern_even_exact (n : ℕ) (hn : 2≤n) (he : Even n) :
    closureVal (closureRat (2*_root_.bernoulli n))=0 := by
  have hb := bernoulli_even_ne_via_local n hn he
  have h2 : padicValRat 2 (2:ℚ)=1 := by simpa using padicValRat.self (p:=2) (by decide)
  rw [closureVal_rat,ratV2,if_neg (mul_ne_zero (by norm_num) hb),padicValRat.mul (by norm_num) hb,
    h2,bernoulli_even_ratVal n hn he]
  norm_num
theorem scaledBernPoly_coeff_exact (K j : ℕ) (hj : j≤K) :
    (scaledBernPoly K).coeff j = (2*_root_.bernoulli (K-j)) * (K.choose j:ℚ) := by
  rw [scaledBernPoly,coeff_C_mul,coeff_bernoulli,if_pos hj,mul_assoc]
theorem scaledBernPoly_coeff_integral (K j : ℕ) :
    0≤closureVal (closureRat ((scaledBernPoly K).coeff j)) := by
  by_cases hj : j≤K
  · rw [scaledBernPoly_coeff_exact K j hj,map_mul,closureVal.map_mul]
    refine add_nonneg (closure_doubleBern_nonneg _) ?_
    by_cases h : K.choose j=0
    · simp [h,closureVal.map_zero]
    rw [closureVal_nat h,←WithTop.coe_zero,WithTop.coe_le_coe]
    positivity
  · rw [scaledBernPoly,coeff_C_mul,coeff_bernoulli,if_neg hj,mul_zero,map_zero,closureVal.map_zero]
    exact le_top
theorem scaledBernPoly_predecessor_zero (K : ℕ) (hK : 4≤K) (he : Even K) :
    (scaledBernPoly (K-1)).coeff 0=0 := by
  have hodd : Odd (K-1) := by
    rcases he with ⟨r,hr⟩
    refine ⟨r-1,?_⟩
    omega
  rw [scaledBernPoly_coeff_exact _ _ (Nat.zero_le _),Nat.sub_zero,
    bernoulli_eq_zero_of_odd hodd (by omega),mul_zero,zero_mul]
theorem scaledBernPoly_predecessor_linear_unit (K : ℕ) (hK : 4≤K) (he : Even K) :
    closureVal (closureRat ((scaledBernPoly (K-1)).coeff 1))=0 := by
  have hEven : Even (K-2) := (Nat.even_sub (by omega)).mpr (by simp [he])
  have hOdd : Odd (K-1) := by
    rcases he with ⟨r,hr⟩
    refine ⟨r-1,?_⟩
    omega
  have hp : padicValNat 2 (K-1)=0 := by simpa using v2_twoPow_mul_odd 0 (K-1) hOdd
  rw [scaledBernPoly_coeff_exact _ _ (by omega),show K-1-1=K-2 by omega,Nat.choose_one_right,
    map_mul,closureVal.map_mul,closure_doubleBern_even_exact _ (by omega) hEven,zero_add,
    closureVal_nat (by omega),hp]
  simp
theorem scaledBern_predecessor_positive_eval (K : ℕ) (hK : 4≤K) (he : Even K)
    (x : TwoAdicClosure) {δ : ℚ} (hx : closureVal x=(δ:WithTop ℚ)) (hδ : 0<δ) :
    closureVal ((scaledBernPoly (K-1)).eval₂ closureRat x) = (δ:WithTop ℚ) := by
  let P := scaledBernPoly (K-1)
  let a := fun j => closureRat (P.coeff j)*x^j
  have hl : closureVal (closureRat (P.coeff 1))=0 :=
    scaledBernPoly_predecessor_linear_unit K hK he
  have hl0 : P.coeff 1≠0 := by
    intro hz
    rw [hz,map_zero,closureVal.map_zero] at hl
    exact (ne_of_gt (show (0:WithTop ℚ)<⊤ by rw [←WithTop.coe_zero]; exact WithTop.coe_lt_top _)) hl
  have hj : 1∈range (P.natDegree+1) := mem_range.mpr
    (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hl0))
  have hval : closureVal (a 1)=(δ:WithTop ℚ) := by
    change closureVal (closureRat (P.coeff 1)*x^1) = _
    rw [pow_one,closureVal.map_mul,hl,zero_add,hx]
  have htail : closureVal (a 1)<closureVal (∑ j∈(range (P.natDegree+1)).erase 1,a j) := by
    rw [hval]
    apply closureVal.map_lt_sum' (WithTop.coe_lt_top _)
    intro j hm
    by_cases hj0 : j=0
    · subst j
      rw [show a 0=0 by simp [a,P,scaledBernPoly_predecessor_zero K hK he],closureVal.map_zero]
      exact WithTop.coe_lt_top _
    · have hj2 : (1:ℚ)<j := by exact_mod_cast (show 1 < j by
        have := ne_of_mem_erase hm
        omega)
      change (δ:WithTop ℚ) < closureVal (closureRat (P.coeff j)*x^j)
      rw [closureVal.map_mul,closureVal.map_pow,hx,←WithTop.coe_nsmul,nsmul_eq_mul]
      refine lt_of_lt_of_le ?_ (add_le_add (scaledBernPoly_coeff_integral (K-1) j) (le_refl _))
      rw [zero_add,WithTop.coe_lt_coe]
      simpa using mul_lt_mul_of_pos_right hj2 hδ
  have hEq := closureVal.map_add_eq_of_lt_right htail
  rw [sum_erase_add _ _ hj,hval] at hEq
  simpa only [Polynomial.eval₂_eq_sum_range] using hEq
theorem scaledP_derivative_positive_exact (K : ℕ) (hK : 4≤K) (he : Even K)
    (x : TwoAdicClosure) {δ : ℚ} (hx : closureVal x=(δ:WithTop ℚ)) (hδ : 0<δ) :
    closureVal ((scaledP K).derivative.eval₂ closureRat x) =
      (((padicValNat 2 K:ℚ)+δ:ℚ):WithTop ℚ) := by
  rw [scaledP_derivative,eval₂_mul,eval₂_C,closureVal.map_mul,closureVal_nat (by omega),
    scaledBern_predecessor_positive_eval K hK he x hx hδ,← WithTop.coe_add]
theorem scaledP_neg_positive_exact (K : ℕ) (hK : 4≤K) (he : Even K)
    (x : TwoAdicClosure) {δ : ℚ} (hx : closureVal x=(δ:WithTop ℚ))
    (hr : (scaledP K).eval₂ closureRat x=0) :
    closureVal ((scaledP K).eval₂ closureRat (-x)) =
      ((1+(padicValNat 2 K:ℚ)+(K-1:ℕ)*δ:ℚ):WithTop ℚ) := by
  rw [scaledP_eval_neg_at_root K he x hr,map_mul closureRat,closureVal.map_mul,closureVal.map_mul,
    closureVal_two,closureVal_nat (by omega),closureVal.map_pow,hx,
    ← WithTop.coe_one,← WithTop.coe_nsmul,nsmul_eq_mul,← WithTop.coe_add,← WithTop.coe_add]
end H1.EndpointDisks
end
end

/- Source module: H1EndCoefficients. -/
section
noncomputable section
namespace H1.EndpointDisks
open Polynomial H1.NegFinite
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
def closureP (K : ℕ) : TwoAdicClosure[X] := (scaledP K).map closureRat
theorem closureP_coeff_zero (K : ℕ) : (closureP K).coeff 0=0 := by
  rw [closureP,coeff_map,scaledP,coeff_C_mul,rationalP_coeff_zero,mul_zero,map_zero]
theorem closureP_coeff_pos (K j : ℕ) (hj : 0 < j) (hJ : j ≤ K) :
    (closureP K).coeff j =
      closureRat (2*_root_.bernoulli (K-j)) * closureRat (K.choose j:ℚ) := by
  rw [closureP,coeff_map,scaledP,coeff_C_mul,rationalP_coeff_pos K j hj hJ,←mul_assoc,map_mul]
theorem closureP_coeff_lead (K : ℕ) (hK : 0 < K) :
    (closureP K).coeff K=(2:TwoAdicClosure) := by
  rw [closureP,coeff_map,scaledP,coeff_C_mul,rationalP_coeff_lead K hK,mul_one,map_ofNat]
theorem closureP_natDegree (K : ℕ) (hK : 0 < K) : (closureP K).natDegree=K := by
  rw [closureP,natDegree_map_eq_of_injective closureRat.injective,scaledP,natDegree_C_mul
    (by norm_num : (2:ℚ)≠0),rationalP_degree_exact K hK]
theorem closureP_coeff_integral (K j : ℕ) (hK : 0 < K) :
    0 ≤ closureVal ((closureP K).coeff j) := by
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · rw [closureP_coeff_zero,closureVal.map_zero]; exact le_top
  by_cases hJ : j ≤ K
  · rw [closureP_coeff_pos K j hj hJ,closureVal.map_mul,closureVal_nat (Nat.choose_pos hJ).ne']
    exact add_nonneg (closure_doubleBern_nonneg _) (by
      rw [←WithTop.coe_zero,WithTop.coe_le_coe]; positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [closureP_natDegree K hK]; omega),
      closureVal.map_zero]
    exact le_top
theorem closureP_coeff_binomial_lower (K j : ℕ) (hj : 0 < j) (hJ : j ≤ K) :
    ((((padicValNat 2 K:ℚ)-(padicValNat 2 j:ℚ)):ℚ):WithTop ℚ) ≤ closureVal ((closureP K).coeff j) := by
  rw [closureP_coeff_pos K j hj hJ,closureVal.map_mul,closureVal_nat (Nat.choose_pos hJ).ne']
  have hnat := choose_val_lower K j hj hJ
  have hrat : (padicValNat 2 K:ℚ) ≤ (padicValNat 2 (K.choose j):ℚ)+(padicValNat 2 j:ℚ) := by
    exact_mod_cast hnat
  have hlow : (0:WithTop ℚ) ≤ closureVal (closureRat (2*_root_.bernoulli (K-j))) :=
    closure_doubleBern_nonneg _
  refine le_trans ?_ (add_le_add hlow (le_refl _))
  rw [zero_add,WithTop.coe_le_coe]
  linarith
private theorem choose_power_v_exact (K k : ℕ)
    (hK : (2^k:ℕ) ≤ K) (hD : (2^k:ℕ) ∣ K) :
    padicValNat 2 (K.choose (2^k)) + k = padicValNat 2 K := by
  let H := 2^k
  have hp : 0 < H := Nat.pow_pos (by decide)
  have hpre := choose_prefix_v2_zero K k hK hD (H-1) (by omega)
  have he : K * (K-1).choose (H-1) = K.choose H * H := by
    have hc := Nat.add_one_mul_choose_eq (K-1) (H-1)
    rwa [show K-1+1=K by omega,show H-1+1=H by omega] at hc
  have hv := congrArg (padicValNat 2) he
  have hs : (K-1).choose (H-1) ≠0 := (Nat.choose_pos (by omega)).ne'
  have hc : K.choose H≠0 := (Nat.choose_pos hK).ne'
  rw [padicValNat.mul (by omega : K≠0) hs,padicValNat.mul hc hp.ne',hpre,add_zero,
    show padicValNat 2 H=k from padicValNat.prime_pow k] at hv
  exact hv.symm
theorem closureP_vertex_exact (K k : ℕ) (hEven : Even K) (hk : 0 < k)
    (hK : (2^k:ℕ) < K) (hkT : k ≤ padicValNat 2 K) :
    closureVal ((closureP K).coeff (2^k)) =
      (((padicValNat 2 K:ℚ)-(k:ℚ):ℚ):WithTop ℚ) := by
  have hPowerEven : Even (2^k:ℕ) := by
    obtain ⟨r,rfl⟩ : ∃ r,k=r+1 := ⟨k-1,by omega⟩
    exact ⟨2^r,by rw [pow_succ,mul_two]⟩
  have hE : Even (K-2^k) := (Nat.even_sub hK.le).mpr (by simp [hEven,hPowerEven])
  have hH : 0 < (2^k:ℕ) := Nat.pow_pos (by decide)
  have hN : K≠0 := (hH.trans hK).ne'
  have hD := (padicValNat_dvd_iff_le (p:=2) (n:=k) hN).mpr hkT
  have hv := choose_power_v_exact K k hK.le hD
  have h2 : 2 ≤ K-2^k := by
    have hp : 0 < K-2^k := Nat.sub_pos_of_lt hK
    rcases hE with ⟨a,ha⟩
    omega
  rw [closureP_coeff_pos _ _ hH hK.le,closureVal.map_mul,closure_doubleBern_even_exact _ h2 hE,zero_add,
    closureVal_nat (Nat.choose_pos hK.le).ne',WithTop.coe_inj]
  have hq : (padicValNat 2 (K.choose (2^k)):ℚ)+(k:ℚ)=(padicValNat 2 K:ℚ) := by exact_mod_cast hv
  linarith
theorem closureP_leading_val (K : ℕ) (hK : 0 < K) :
    closureVal ((closureP K).coeff K)=1 := by
  rw [closureP_coeff_lead K hK,←show closureRat 2=(2:TwoAdicClosure) by exact map_ofNat _ _,
    closureVal_two]
theorem v₂_lt_between_dyadic {j k : ℕ} (hl : (2^k:ℕ) < j) (hr : j < 2^(k+1)) :
    padicValNat 2 j < k := by
  have hp : 0 < (2^k:ℕ) := Nat.pow_pos (by decide)
  have hj : 0 < j := hp.trans hl
  by_contra! h
  obtain ⟨n,hn⟩ := (padicValNat_dvd_iff_le (p:=2) (n:=k) hj.ne').mpr h
  have hn2 : 2 ≤ n := by
    by_contra! hn'
    have hN : n ≤ 1 := by omega
    have hm := Nat.mul_le_mul_left (2^k) hN
    rw [mul_one,←hn] at hm
    omega
  have hm := Nat.mul_le_mul_left (2^k) hn2
  rw [←pow_succ,←hn] at hm
  omega
theorem closureP_nonvertex_strict (K j k : ℕ) (hl : (2^k:ℕ) < j)
    (hr : j < 2^(k+1)) (hJ : j ≤ K) :
    (((padicValNat 2 K:ℚ)-(k:ℚ):ℚ):WithTop ℚ) < closureVal ((closureP K).coeff j) := by
  have h := v₂_lt_between_dyadic hl hr
  have hq : (padicValNat 2 j:ℚ) < (k:ℚ) := by exact_mod_cast h
  refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ?_) (closureP_coeff_binomial_lower K j (by omega) hJ)
  linarith
end H1.EndpointDisks
end
end

/- Source module: H1EndSlice. -/
section
noncomputable section
namespace H1.EndpointDisks
open Polynomial Finset H1.NegFinite
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private def vertexWeight (K : ℕ) (δ : ℚ) (i : ℕ) : ℚ :=
  (padicValNat 2 K:ℚ)-(i:ℚ)+((2^i:ℕ):ℚ)*δ
private theorem vertexWeight_succ (K : ℕ) (δ : ℚ) (i : ℕ) :
    vertexWeight K δ (i+1)-vertexWeight K δ i = ((2^i:ℕ):ℚ)*δ-1 := by
  unfold vertexWeight
  rw [Nat.cast_succ,pow_succ,Nat.cast_mul]
  norm_num
  ring
private theorem closureP_linear_zero (K : ℕ) (hK : 4 ≤ K) (he : Even K) :
    (closureP K).coeff 1=0 := by
  have hOdd : Odd (K-1) := by
    rcases he with ⟨r,hr⟩
    exact ⟨r-1,by omega⟩
  rw [closureP_coeff_pos _ _ (by omega) (by omega),
    bernoulli_eq_zero_of_odd hOdd (by omega),mul_zero,map_zero,zero_mul]
private theorem v_positive_term (P : TwoAdicClosure[X]) (x : TwoAdicClosure) {δ : ℚ}
    (hx : closureVal x=(δ:WithTop ℚ)) (j : ℕ) :
    closureVal (sliceTerm x P j)=closureVal (P.coeff j)+(((j:ℚ)*δ:ℚ):WithTop ℚ) := by
  rw [sliceTerm,closureVal.map_mul,closureVal.map_pow,hx,←WithTop.coe_nsmul,nsmul_eq_mul]
private theorem lastVertex_exists (K : ℕ) (hK : 4 ≤ K) (he : Even K) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ padicValNat 2 K ∧ (2^b:ℕ) < K ∧
      ∀ j, (2^b:ℕ) < j →
        (((padicValNat 2 K:ℚ)-(b:ℚ):ℚ):WithTop ℚ) ≤ closureVal ((closureP K).coeff j) := by
  let t := padicValNat 2 K
  have hK0 : 0 < K := by omega
  have ht : 1 ≤ t := (padicValNat_dvd_iff_le (p:=2) (n:=1) hK0.ne').mp
    (by simpa using even_iff_two_dvd.mp he)
  have hpow : 2^t ≤ K := Nat.le_of_dvd hK0 pow_padicValNat_dvd
  rcases lt_or_eq_of_le hpow with hlt|heq
  · refine ⟨t,ht,le_rfl,hlt,?_⟩
    intro j hj
    change (((t:ℚ)-(t:ℚ):ℚ):WithTop ℚ)≤closureVal ((closureP K).coeff j)
    simpa only [sub_self,WithTop.coe_zero] using closureP_coeff_integral K j hK0
  · have ht2 : 2 ≤ t := by
      by_contra! h
      have ht1 : t=1 := by omega
      simp [ht1] at heq
      omega
    let b := t-1
    have hb : b+1=t := by dsimp [b]; omega
    have hbpos : 1 ≤ b := by dsimp [b]; omega
    have hbT : b ≤ t := by dsimp [b]; omega
    have hp : (2^b:ℕ) < K := by
      rw [←heq]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    refine ⟨b,hbpos,hbT,hp,?_⟩
    intro j hj
    have htb : ((t:ℚ)-(b:ℚ))=1 := by
      have hQ : (b:ℚ)+1=t := by exact_mod_cast hb
      linarith
    change (((t:ℚ)-(b:ℚ):ℚ):WithTop ℚ) ≤ closureVal ((closureP K).coeff j)
    rw [htb,WithTop.coe_one]
    by_cases hJ : j ≤ K
    · rcases lt_or_eq_of_le hJ with hjK|rfl
      · have hj0 : 0 < j := (Nat.pow_pos (by decide : 0 < 2)).trans hj
        have hlt := val2_lt_exponent_of_lt_twoPow j t hj0 (heq ▸ hjK)
        have hlo := closureP_coeff_binomial_lower K j hj0 hjK.le
        refine le_trans ?_ hlo
        rw [←WithTop.coe_one,WithTop.coe_le_coe]
        have hh : (padicValNat 2 j:ℚ)+1 ≤ (t:ℚ) := by exact_mod_cast hlt
        change (1:ℚ) ≤ (t:ℚ)-(padicValNat 2 j:ℚ)
        linarith
      · rw [closureP_leading_val _ hK0]
    · have hx : K < j := by omega
      rw [coeff_eq_zero_of_natDegree_lt (by rw [closureP_natDegree K hK0]; exact hx),closureVal.map_zero]
      exact le_top
private theorem vertex_val (K b i : ℕ) (he : Even K)
    (hB : b ≤ padicValNat 2 K) (hBK : (2^b:ℕ) < K) (hi : i∈Icc 1 b)
    {δ : ℚ} (x : TwoAdicClosure) (hx : closureVal x=(δ:WithTop ℚ)) :
    closureVal (sliceTerm x (closureP K) (2^i)) = ((vertexWeight K δ i):WithTop ℚ) := by
  have hI := mem_Icc.mp hi
  have hQ : (2^i:ℕ) < K := (Nat.pow_le_pow_right (by decide) hI.2).trans_lt hBK
  rw [v_positive_term _ _ hx,closureP_vertex_exact K i he (by omega) hQ (hI.2.trans hB),
    ←WithTop.coe_add,vertexWeight]
private theorem vertex_or_strictly_above (K b j : ℕ)
    (hK : 4 ≤ K) (he : Even K) (hb : 1 ≤ b) (hB : b ≤ padicValNat 2 K) (hBK : (2^b:ℕ) < K)
    (hLast : ∀ j, (2^b:ℕ) < j →
      (((padicValNat 2 K:ℚ)-(b:ℚ):ℚ):WithTop ℚ) ≤ closureVal ((closureP K).coeff j))
    {δ : ℚ} (x : TwoAdicClosure) (hx : closureVal x=(δ:WithTop ℚ)) (hδ : 0 < δ) :
    (∃ i∈Icc 1 b, j=2^i) ∨
      ∃ i∈Icc 1 b, ((vertexWeight K δ i):WithTop ℚ) < closureVal (sliceTerm x (closureP K) j) := by
  by_cases hj2 : 2 ≤ j
  · by_cases hRight : (2^b:ℕ) < j
    · right
      refine ⟨b,mem_Icc.mpr ⟨hb,le_rfl⟩,?_⟩
      rw [v_positive_term _ _ hx]
      refine lt_of_lt_of_le ?_ (add_le_add (hLast j hRight) (le_refl _))
      rw [←WithTop.coe_add,WithTop.coe_lt_coe,vertexWeight]
      have hN : ((2^b:ℕ):ℚ) < j := by exact_mod_cast hRight
      have hm := mul_lt_mul_of_pos_right hN hδ
      linarith
    · let i := Nat.log 2 j
      have hj0 : j≠0 := by omega
      have hjB : j ≤ 2^b := by omega
      have hi0 : 1 ≤ i := Nat.log_pos (by decide) hj2
      have hiB : i ≤ b := by
        have h := Nat.log_mono_right (b:=2) hjB
        rwa [Nat.log_pow (by decide)] at h
      have hiL : (2^i:ℕ) ≤ j := Nat.pow_log_le_self 2 hj0
      rcases lt_or_eq_of_le hiL with hiL'|hiE
      · right
        refine ⟨i,mem_Icc.mpr ⟨hi0,hiB⟩,?_⟩
        have hiR : j < 2^(i+1) := Nat.lt_pow_succ_log_self (by decide) j
        have hJ : j ≤ K := hjB.trans hBK.le
        have hS := closureP_nonvertex_strict K j i hiL' hiR hJ
        have hN : ((2^i:ℕ):ℚ) ≤ j := by exact_mod_cast hiL
        have hw : ((((2^i:ℕ):ℚ)*δ:ℚ):WithTop ℚ) ≤ (((j:ℚ)*δ:ℚ):WithTop ℚ) :=
          WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hN hδ.le)
        rw [v_positive_term _ _ hx,vertexWeight,WithTop.coe_add]
        exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top hS hw
      · exact Or.inl ⟨i,mem_Icc.mpr ⟨hi0,hiB⟩,hiE.symm⟩
  · right
    refine ⟨1,mem_Icc.mpr ⟨le_rfl,hb⟩,?_⟩
    have h : j=0 ∨ j=1 := by omega
    rcases h with rfl|rfl
    · rw [sliceTerm,closureP_coeff_zero,zero_mul,closureVal.map_zero]
      exact WithTop.coe_lt_top _
    · rw [sliceTerm,closureP_linear_zero K hK he,zero_mul,closureVal.map_zero]
      exact WithTop.coe_lt_top _
private theorem minimizing_vertices_adjacent {K b i j : ℕ} {δ : ℚ} (hδ : 0 < δ)
    (hi : i∈Icc 1 b) (hj : j∈Icc 1 b) (hij : i < j)
    (hmin : ∀ k∈Icc 1 b, vertexWeight K δ i ≤ vertexWeight K δ k)
    (hEq : vertexWeight K δ j = vertexWeight K δ i) :
    j=i+1 := by
  by_contra hne
  have hi' : i+1∈Icc 1 b := mem_Icc.mpr (by
    have h := mem_Icc.mp hi
    have h' := mem_Icc.mp hj
    constructor <;> omega)
  have hj' : j-1∈Icc 1 b := mem_Icc.mpr (by
    have h := mem_Icc.mp hi
    have h' := mem_Icc.mp hj
    constructor <;> omega)
  have ha := hmin (i+1) hi'
  have hb := hmin (j-1) hj'
  have hc := vertexWeight_succ K δ i
  have hd := vertexWeight_succ K δ (j-1)
  rw [show j-1+1=j by omega,hEq] at hd
  have hp : ((2^i:ℕ):ℚ) < ((2^(j-1):ℕ):ℚ) := by
    exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : i < j-1)
  have hm := mul_lt_mul_of_pos_right hp hδ
  linarith
theorem positive_root_band (K : ℕ) (hK : 4 ≤ K) (he : Even K)
    (x : TwoAdicClosure) {δ : ℚ} (hx : closureVal x=(δ:WithTop ℚ)) (hδ : 0 < δ)
    (hroot : (closureP K).eval x=0) :
    ∃ i : ℕ, 1 ≤ i ∧ δ=1/((2^i:ℕ):ℚ) ∧
      AtBand closureVal x (closureP K) (vertexWeight K δ i) (2^i) (2^(i+1)) := by
  obtain ⟨b,hb,hB,hBK,hLast⟩ := lastVertex_exists K hK he
  obtain ⟨r,hr,hm⟩ := exists_min_image (Icc 1 b) (vertexWeight K δ)
    ⟨1,mem_Icc.mpr ⟨le_rfl,hb⟩⟩
  have hall (j : ℕ) := vertex_or_strictly_above K b j hK he hb hB hBK hLast x hx hδ
  have hV (i : ℕ) (hi : i∈Icc 1 b) := vertex_val K b i he hB hBK hi x hx
  have h₂ : ∃ s∈Icc 1 b, s≠r ∧ vertexWeight K δ s=vertexWeight K δ r := by
    by_contra! hn
    let P := closureP K
    have hMember : (2^r:ℕ)∈range (P.natDegree+1) := by
      rw [closureP_natDegree K (by omega : 0 < K),mem_range]
      have hP := Nat.pow_le_pow_right (by decide : 0 < 2) (mem_Icc.mp hr).2
      omega
    have hFin : closureVal (sliceTerm x P (2^r)) < ⊤ := by rw [hV r hr]; exact WithTop.coe_lt_top _
    have hz := Newton.sum_ne_zero_of_unique_min closureVal (range (P.natDegree+1))
      (sliceTerm x P) hMember hFin
    have hh : ∑ i∈range (P.natDegree+1),sliceTerm x P i =0 := by
      simpa only [sliceTerm,Polynomial.eval_eq_sum_range] using hroot
    apply (hz ?_) hh
    intro j hj hje
    rw [hV r hr]
    rcases hall j with ⟨s,hs,h⟩|⟨s,hs,h⟩
    · have hsne : s≠r := by rintro rfl; exact hje h
      rw [h,hV s hs,WithTop.coe_lt_coe]
      exact lt_of_le_of_ne (hm s hs) (hn s hs hsne).symm
    · exact (WithTop.coe_le_coe.mpr (hm s hs)).trans_lt h
  obtain ⟨s,hs,hsne,hEq⟩ := h₂
  have hex : ∃ i, i∈Icc 1 b ∧ i+1∈Icc 1 b ∧
      vertexWeight K δ (i+1)=vertexWeight K δ i ∧
      ∀ j∈Icc 1 b, vertexWeight K δ i ≤ vertexWeight K δ j := by
    rcases lt_or_gt_of_ne hsne with hsr|hrs
    · have hm' : ∀ j∈Icc 1 b, vertexWeight K δ s ≤ vertexWeight K δ j := by
        rw [hEq]; exact hm
      have ha := minimizing_vertices_adjacent hδ hs hr hsr hm' hEq.symm
      exact ⟨s,hs,ha ▸ hr,ha ▸ hEq.symm,hm'⟩
    · have ha := minimizing_vertices_adjacent hδ hr hs hrs hm hEq
      exact ⟨r,hr,ha ▸ hs,ha ▸ hEq,hm⟩
  obtain ⟨i,hi,hi1,hiEq,hiMin⟩ := hex
  have hw := vertexWeight_succ K δ i
  rw [hiEq,sub_self] at hw
  have hPow : ((2^i:ℕ):ℚ)≠0 := by positivity
  have hδEq : δ=1/((2^i:ℕ):ℚ) := by
    rw [eq_div_iff hPow]
    nlinarith
  have hStrict (s : ℕ) (hs : s∈Icc 1 b) (hsn : s≠i) (hsn' : s≠i+1) :
      vertexWeight K δ i < vertexWeight K δ s := by
    refine lt_of_le_of_ne (hiMin s hs) ?_
    intro ha
    by_cases hsi : s < i
    · have hmin : ∀ k∈Icc 1 b, vertexWeight K δ s ≤ vertexWeight K δ k := by
        rw [←ha]; exact hiMin
      have h' := minimizing_vertices_adjacent hδ hs hi1 (by omega : s < i+1) hmin (hiEq.trans ha)
      omega
    · have h' := minimizing_vertices_adjacent hδ hi hs (by omega : i < s) hiMin ha.symm
      omega
  refine ⟨i,(mem_Icc.mp hi).1,hδEq,⟨Nat.pow_le_pow_right (by decide) (by omega),?_,hV i hi,?_,?_,?_⟩⟩
  · intro j
    rcases hall j with ⟨s,hs,h⟩|⟨s,hs,h⟩
    · rw [h,hV s hs,WithTop.coe_le_coe]; exact hiMin s hs
    · exact ((WithTop.coe_le_coe.mpr (hiMin s hs)).trans_lt h).le
  · rw [hV (i+1) hi1,hiEq]
  · intro j hj
    rcases hall j with ⟨s,hs,h⟩|⟨s,hs,h⟩
    · have hsn : s≠i := by intro hh; rw [h,hh] at hj; exact lt_irrefl _ hj
      have hsn' : s≠i+1 := by
        intro hh; rw [h,hh] at hj
        exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega))) hj
      rw [h,hV s hs,WithTop.coe_lt_coe]; exact hStrict s hs hsn hsn'
    · exact (WithTop.coe_le_coe.mpr (hiMin s hs)).trans_lt h
  · intro j hj
    rcases hall j with ⟨s,hs,h⟩|⟨s,hs,h⟩
    · have hsn : s≠i := by
        intro hh; rw [h,hh] at hj
        exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega))) hj
      have hsn' : s≠i+1 := by intro hh; rw [h,hh] at hj; exact lt_irrefl _ hj
      rw [h,hV s hs,WithTop.coe_lt_coe]; exact hStrict s hs hsn hsn'
    · exact (WithTop.coe_le_coe.mpr (hiMin s hs)).trans_lt h
end H1.EndpointDisks
end
end

/- Source module: H1EndShellFactor. -/
section
noncomputable section
namespace H1.EndpointDisks
open Polynomial Finset H1.NegFinite
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Algebra.IsAlgebraic ℚ_[2] TwoAdicClosure := AlgebraicClosure.isAlgebraic _
theorem count_roots_eq_band_width {K : Type*} [Field K] {v : AddValuation K (WithTop ℚ)}
    {x : K} {P : K[X]} {m q : ℚ} {lo hi : ℕ}
    (hx : v x=(q:WithTop ℚ)) (hp : P≠0) (hs : P.Splits) (h : AtBand v x P m lo hi) :
    P.roots.countP (fun z => v z = v x) = hi-lo := by
  classical
  obtain ⟨w,a,b,hp',hcount⟩ := AtBand.prod_linear_width hx P.roots
  have hLC : v P.leadingCoeff≠⊤ := v.ne_top_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hLC
  have hC : AtBand v x (C P.leadingCoeff) u 0 0 := AtBand.constant hu.symm
  have hp'' := hC.mul hp'
  have hc : AtBand v x P (u+w) a b := by
    rw [hs.eq_prod_roots]
    simpa only [zero_add] using hp''
  obtain ⟨ha,hb⟩ := h.unique_edges hc
  rw [ha,hb, hcount]
theorem positive_root_count (K : ℕ) (hK : 4 ≤ K) (he : Even K)
    (x : TwoAdicClosure) {δ : ℚ} (hx : closureVal x=(δ:WithTop ℚ)) (hδ : 0 < δ)
    (hroot : (closureP K).eval x=0) :
    ∃ i : ℕ, 1 ≤ i ∧ δ=1/((2^i:ℕ):ℚ) ∧
      (closureP K).roots.countP (fun z => closureVal z=closureVal x)=2^i := by
  obtain ⟨i,hi,hval,hBand⟩ := positive_root_band K hK he x hx hδ hroot
  have hp : closureP K≠0 := by
    intro h
    have h' := closureP_natDegree K (by omega)
    rw [h,natDegree_zero] at h'
    omega
  have hr := count_roots_eq_band_width hx hp (IsAlgClosed.splits (closureP K)) hBand
  rw [pow_succ] at hr
  exact ⟨i,hi,hval,by omega⟩
private theorem closureVal_nonzero_of_finite {x : TwoAdicClosure} {q : ℚ}
    (h : closureVal x=(q:WithTop ℚ)) : x≠0 :=
  closureVal.ne_top_iff.mp (h ▸ WithTop.coe_ne_top)
private theorem minimal_natDegree_lower {x : TwoAdicClosure} (i : ℕ)
    (hx : closureVal x=((1/((2^i:ℕ):ℚ):ℚ):WithTop ℚ)) :
    (2^i:ℕ) ≤ (minpoly ℚ_[2] x).natDegree := by
  let D := (minpoly ℚ_[2] x).natDegree
  let a := Padic.valuation ((minpoly ℚ_[2] x).coeff 0)
  have hD : 0 < D := minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hDQ : (0:ℚ) < D := by exact_mod_cast hD
  have hH : (0:ℚ) < ((2^i:ℕ):ℚ) := by positivity
  have he := WithTop.coe_inj.mp ((closureVal_of_ne_zero (closureVal_nonzero_of_finite hx)).symm.trans hx)
  change (a:ℚ)/(D:ℚ)=1/((2^i:ℕ):ℚ) at he
  have hm := (div_eq_div_iff hDQ.ne' hH.ne').mp he
  rw [one_mul] at hm
  have hp : 0 < (a:ℚ) := pos_of_mul_pos_left (hm ▸ hDQ) hH.le
  have ha : 1 ≤ a := by exact_mod_cast hp
  have haQ : (1:ℚ) ≤ a := by exact_mod_cast ha
  have hd := mul_le_mul_of_nonneg_right haQ hH.le
  rw [one_mul,hm] at hd
  exact_mod_cast hd
def minimalInClosure (x : TwoAdicClosure) : TwoAdicClosure[X] :=
  (minpoly ℚ_[2] x).map (algebraMap ℚ_[2] TwoAdicClosure)
theorem minimalInClosure_eval (x : TwoAdicClosure) : (minimalInClosure x).eval x=0 := by
  rw [minimalInClosure,eval_map,←aeval_def,minpoly.aeval]
private theorem minimalInClosure_ne_zero (x : TwoAdicClosure) : minimalInClosure x≠0 := by
  unfold minimalInClosure
  exact Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
private theorem minimal_conjugate_val {x z : TwoAdicClosure} (hx : x≠0)
    (hz : z∈(minimalInClosure x).roots) : closureVal z=closureVal x := by
  have hr := (mem_roots (minimalInClosure_ne_zero x)).mp hz
  change (minimalInClosure x).eval z=0 at hr
  rw [minimalInClosure,eval_map,←aeval_def] at hr
  have hm := minpoly.eq_of_root (K:=ℚ_[2]) (Algebra.IsAlgebraic.isAlgebraic x) hr
  have hzn : z≠0 := by
    intro hZ
    have hc := minpoly.coeff_zero_ne_zero (A:=ℚ_[2]) (Algebra.IsAlgebraic.isAlgebraic x).isIntegral hx
    rw [hZ,minpoly.zero] at hm
    have hc' : (minpoly ℚ_[2] x).coeff 0=0 := by
      rw [←hm,coeff_X_zero]
    exact hc hc'
  rw [closureVal_of_ne_zero hzn,closureVal_of_ne_zero hx,closureExponent,closureExponent,hm]
theorem positive_shell_cofactor (K : ℕ) (hK : 4 ≤ K) (he : Even K)
    (x : TwoAdicClosure) {δ : ℚ} (hx : closureVal x=(δ:WithTop ℚ)) (hδ : 0 < δ)
    (hroot : (closureP K).eval x=0) :
    ∃ Q : TwoAdicClosure[X], closureP K=minimalInClosure x*Q ∧ Q≠0 ∧
      ∀ z∈Q.roots, closureVal z≠closureVal x := by
  let F₂ := (scaledP K).map (Rat.castHom ℚ_[2])
  have hF : (aeval x) F₂=0 := by
    dsimp only [F₂]
    rw [aeval_def,eval₂_map]
    simpa only [closureP,eval_map] using hroot
  obtain ⟨Q₂,hFQ⟩ := minpoly.dvd ℚ_[2] x hF
  let Q := Q₂.map (algebraMap ℚ_[2] TwoAdicClosure)
  have hPQ : closureP K = minimalInClosure x*Q := by
    change (scaledP K).map closureRat=
      ((minpoly ℚ_[2] x).map (algebraMap ℚ_[2] TwoAdicClosure))*
        (Q₂.map (algebraMap ℚ_[2] TwoAdicClosure))
    rw [← Polynomial.map_mul,← hFQ]
    dsimp only [F₂]
    rw [Polynomial.map_map]
  have hp : closureP K≠0 := by
    intro h
    have hh := closureP_natDegree K (by omega)
    rw [h,natDegree_zero] at hh
    omega
  have hpQ : minimalInClosure x*Q≠0 := by rwa [←hPQ]
  have hQ : Q≠0 := (mul_ne_zero_iff.mp hpQ).2
  obtain ⟨i,hi,hval,hcount⟩ := positive_root_count K hK he x hx hδ hroot
  have hx0 := closureVal_nonzero_of_finite hx
  have hGcount : (minimalInClosure x).roots.countP (fun z => closureVal z=closureVal x) =
      (minpoly ℚ_[2] x).natDegree := by
    rw [Multiset.countP_eq_card.mpr (fun z hz => minimal_conjugate_val hx0 hz)]
    have hs := (splits_iff_card_roots.mp (IsAlgClosed.splits (minimalInClosure x)))
    rw [hs,minimalInClosure,natDegree_map_eq_of_injective (algebraMap ℚ_[2] TwoAdicClosure).injective]
  have hD := minimal_natDegree_lower i (hval ▸ hx)
  rw [hPQ,roots_mul hpQ,Multiset.countP_add,hGcount] at hcount
  have h0 : Q.roots.countP (fun z => closureVal z=closureVal x)=0 := by omega
  exact ⟨Q,hPQ,hQ,Multiset.countP_eq_zero.mp h0⟩
end H1.EndpointDisks
end
end

/- Source module: H1EndDisks. -/
section
noncomputable section
namespace H1.EndpointDisks
open Polynomial H1.NegFinite
private theorem sub_neg_val_same {x z : TwoAdicClosure} (h : closureVal z≠closureVal x) :
    closureVal (-x-z)=closureVal (x-z) := by
  rcases lt_or_gt_of_ne h with hh|hh
  · rw [closureVal.map_sub_eq_of_lt_right (by rwa [closureVal.map_neg]),
      closureVal.map_sub_eq_of_lt_right hh]
  · rw [closureVal.map_sub_eq_of_lt_left (by rwa [closureVal.map_neg]),
      closureVal.map_sub_eq_of_lt_left hh, closureVal.map_neg]
private theorem prod_maps_val_eq {T : Type*} (s : Multiset T) (f g : T → TwoAdicClosure)
    (h : ∀ r∈s, closureVal (f r)=closureVal (g r)) :
    closureVal (s.map f).prod=closureVal (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
      closureVal.map_mul,closureVal.map_mul,
      h r (Multiset.mem_cons_self _ _),ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))]
theorem cofactor_val_opposite (Q : TwoAdicClosure[X]) (x : TwoAdicClosure)
    (hQ : ∀ z∈Q.roots, closureVal z≠closureVal x) :
    closureVal (Q.eval (-x))=closureVal (Q.eval x) := by
  have hs := IsAlgClosed.splits Q
  rw [hs.eval_eq_prod_roots,hs.eval_eq_prod_roots,closureVal.map_mul,closureVal.map_mul]
  rw [prod_maps_val_eq _ _ _ (fun z hz => sub_neg_val_same (hQ z hz))]
private theorem no_top_add {a b : WithTop ℚ} {q : ℚ} (h : a+b=(q:WithTop ℚ)) :
    a≠⊤ ∧ b≠⊤ := by
  constructor
  · intro ht; rw [ht,WithTop.top_add] at h; exact WithTop.coe_ne_top h.symm
  · intro ht; rw [ht,WithTop.add_top] at h; exact WithTop.coe_ne_top h.symm
theorem minimal_balance_on_positive_shell (K : ℕ) (hK : 4 ≤ K) (he : Even K)
    (x : TwoAdicClosure) {δ : ℚ} (hval : closureVal x=(δ:WithTop ℚ)) (hδ : 0 < δ)
    (hr : (closureP K).eval x=0) :
    closureVal ((minimalInClosure x).eval (-x)) -
      closureVal ((minimalInClosure x).derivative.eval x) =
      ((1+((K:ℚ)-2)*δ:ℚ):WithTop ℚ) := by
  obtain ⟨Q,hQ,_hq0,hqr⟩ := positive_shell_cofactor K hK he x hval hδ hr
  have hQVal := cofactor_val_opposite Q x hqr
  have hx : (scaledP K).eval₂ closureRat x=0 := by
    simpa only [closureP,eval_map] using hr
  have hDVal : closureVal ((closureP K).derivative.eval x) =
      (((padicValNat 2 K:ℚ)+δ:ℚ):WithTop ℚ) := by
    simpa only [closureP,derivative_map,eval_map] using scaledP_derivative_positive_exact K hK he x hval hδ
  have hNVal : closureVal ((closureP K).eval (-x)) =
      ((1+(padicValNat 2 K:ℚ)+(K-1:ℕ)*δ:ℚ):WithTop ℚ) := by
    simpa only [closureP,eval_map] using scaledP_neg_positive_exact K hK he x hval hx
  rw [hQ,derivative_mul,eval_add,eval_mul,eval_mul,minimalInClosure_eval,zero_mul,add_zero,
    closureVal.map_mul] at hDVal
  rw [hQ,eval_mul,closureVal.map_mul,hQVal] at hNVal
  obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp (no_top_add hDVal).1
  obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp (no_top_add hNVal).1
  obtain ⟨c,hc⟩ := WithTop.ne_top_iff_exists.mp (no_top_add hDVal).2
  rw [←ha,←hc,←WithTop.coe_add,WithTop.coe_inj] at hDVal
  rw [←hb,←hc,←WithTop.coe_add,WithTop.coe_inj] at hNVal
  rw [←ha,←hb,←WithTop.LinearOrderedAddCommGroup.coe_sub,WithTop.coe_inj]
  have hKq : ((K-1:ℕ):ℚ)=(K:ℚ)-1 := by norm_cast; exact Nat.cast_sub (by omega)
  rw [hKq] at hNVal
  nlinarith
theorem common_positive_disk_is_zero {M N : ℕ} (hM : 4 ≤ M) (hN : 4 ≤ N)
    (heM : Even M) (heN : Even N) (hMN : M≠N)
    (x : TwoAdicClosure) (hval : 0 < closureVal x)
    (hr : (closureP M).eval x=0) (hs : (closureP N).eval x=0) : x=0 := by
  by_contra hx0
  let δ := closureExponent x
  have hx := closureVal_of_ne_zero hx0
  have hδ : 0 < δ := by
    rwa [hx,←WithTop.coe_zero,WithTop.coe_lt_coe] at hval
  have hMa := minimal_balance_on_positive_shell M hM heM x hx hδ hr
  have hNa := minimal_balance_on_positive_shell N hN heN x hx hδ hs
  have hEq := WithTop.coe_inj.mp (hMa.symm.trans hNa)
  have hm : ((M:ℚ)-(N:ℚ))*δ=0 := by nlinarith
  have hz := (mul_eq_zero.mp hm).resolve_right hδ.ne'
  have hE : (M:ℚ)=(N:ℚ) := sub_eq_zero.mp hz
  exact hMN (by exact_mod_cast hE)
theorem closureP_eval_reflect (K : ℕ) (he : Even K) (x : TwoAdicClosure) :
    (closureP K).eval (1-x)=(closureP K).eval x := by
  simpa only [closureP,eval_map] using scaledP_eval_reflect K he x
theorem common_positive_disk_one_is_one {M N : ℕ} (hM : 4 ≤ M) (hN : 4 ≤ N)
    (heM : Even M) (heN : Even N) (hMN : M≠N)
    (x : TwoAdicClosure) (hval : 0 < closureVal (1-x))
    (hr : (closureP M).eval x=0) (hs : (closureP N).eval x=0) : x=1 := by
  have hR : (closureP M).eval (1-x)=0 := (closureP_eval_reflect M heM x).trans hr
  have hS : (closureP N).eval (1-x)=0 := (closureP_eval_reflect N heN x).trans hs
  exact (sub_eq_zero.mp (common_positive_disk_is_zero hM hN heM heN hMN (1-x) hval hR hS)).symm
theorem centered_common_endpoint_disks {M N : ℕ} (hM : 4 ≤ M) (hN : 4 ≤ N)
    (heM : Even M) (heN : Even N) (hMN : M≠N)
    (x : TwoAdicClosure) (hval : 0 < closureVal x ∨ 0 < closureVal (1-x))
    (hr : (rationalP M).eval₂ closureRat x=0) (hs : (rationalP N).eval₂ closureRat x=0) :
    x=0 ∨ x=1 := by
  have hR : (closureP M).eval x=0 := by simp [closureP,scaledP,eval_map,eval₂_mul,eval₂_C,hr]
  have hS : (closureP N).eval x=0 := by simp [closureP,scaledP,eval_map,eval₂_mul,eval₂_C,hs]
  rcases hval with h|h
  · exact Or.inl (common_positive_disk_is_zero hM hN heM heN hMN x h hR hS)
  · exact Or.inr (common_positive_disk_one_is_one hM hN heM heN hMN x h hR hS)
end H1.EndpointDisks
end
end

/- Source module: PolynomialLocal. -/
section
noncomputable section
open Finset Polynomial
namespace H2Bernoulli
def bernoulliNumeratorLocal (n : ℕ) : TwoLocal[X] :=
  ∑ k ∈ range (n+1),
    C (bernoulliWeightedLocal k * (n.choose k : TwoLocal)) * (X^(n-k)+(1+X)^(n-k))
@[simp] theorem map_twoToRat_bernoulliNumeratorLocal (n : ℕ) :
    (bernoulliNumeratorLocal n).map twoToRat = C 2 * Polynomial.bernoulli n := by
  simp only [bernoulliNumeratorLocal, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one,
    map_mul twoToRat, twoToRat_bernoulliWeightedLocal, map_natCast twoToRat, mul_add,
    sum_add_distrib]
  exact (bernoulli_duplication_sum n).symm
theorem coeff_bernoulliNumeratorLocal (n i : ℕ) :
    (bernoulliNumeratorLocal n).coeff i =
      if i ≤ n then bernoulliScaledLocal (n-i) * (n.choose i : TwoLocal) else 0 := by
  apply twoToRat_injective
  rw [← Polynomial.coeff_map, map_twoToRat_bernoulliNumeratorLocal, Polynomial.coeff_C_mul,
    Polynomial.coeff_bernoulli]
  split_ifs <;> simp [mul_assoc]
theorem map_twoResidue_bernoulliNumeratorLocal (n : ℕ) (hn : 1 ≤ n) :
    (bernoulliNumeratorLocal n).map twoResidue =
      X^n+(1+X)^n + (n : (ZMod 2)[X]) * (X^(n-1)+(1+X)^(n-1)) := by
  simp only [bernoulliNumeratorLocal, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one,
    map_mul twoResidue, map_natCast twoResidue]
  rw [show range (n+1) = range (2+(n-1)) by congr 1; omega, sum_range_add]
  have hx : (∑ k ∈ range (n-1),
      C (twoResidue (bernoulliWeightedLocal (2+k)) * (n.choose (2+k) : ZMod 2)) *
        (X^(n-(2+k))+(1+X)^(n-(2+k)))) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    rw [twoResidue_bernoulliWeightedLocal_ge_two (by omega), zero_mul, map_zero, zero_mul]
  rw [hx,add_zero]
  simp [sum_range_succ, Nat.choose_one_right]
theorem map_twoResidue_bernoulliNumeratorLocal_odd (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) :
    (bernoulliNumeratorLocal n).map twoResidue =
      X*(X+1)*((X+1)^(n-2)+X^(n-2)) := by
  have hOdd : (n : (ZMod 2)[X]) = 1 := by
    rw [← map_natCast C, ho.natCast_zmod_two, map_one]
  rw [map_twoResidue_bernoulliNumeratorLocal n (by omega),hOdd,one_mul]
  have hbig (p : (ZMod 2)[X]) : p^n=p^(n-2)*p^2 := by
    nth_rw 1 [show n = (n-2)+2 by omega]
    exact pow_add _ _ _
  have hsmall (p : (ZMod 2)[X]) : p^(n-1)=p^(n-2)*p := by
    nth_rw 1 [show n-1 = (n-2)+1 by omega]
    rw [pow_succ]
  rw [hbig X, hbig (1+X), hsmall X, hsmall (1+X)]
  have htwo : (1+X : (ZMod 2)[X]) + 1 = X := by
    rw [add_comm 1 X, add_assoc, ← two_mul (1 : (ZMod 2)[X]), ← map_ofNat C]
    have h : (2 : ZMod 2) = 0 := by decide +kernel
    simp [h]
  calc
    _ = X*(X+1)*X^(n-2) + (1+X)*((1+X)+1)*(1+X)^(n-2) := by ring
    _ = _ := by rw [htwo]; ring
end H2Bernoulli
end
end

/- Source module: H1NPReduction. -/
section
noncomputable section
namespace H1.Nonendpoint
open Polynomial H1.NegFinite H1.EndpointDisks H2Bernoulli
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev closureO := (AddValuation.toValuation closureVal).valuationSubring
abbrev closureResidue := IsLocalRing.ResidueField closureO
abbrev red : closureO →+* closureResidue := IsLocalRing.residue closureO
theorem mem_closureO (x : TwoAdicClosure) : x∈closureO ↔ 0 ≤ closureVal x := Iff.rfl
theorem red_eq_zero_iff_val_pos (x : closureO) :
    red x=0 ↔ 0 < closureVal (x:TwoAdicClosure) := by
  exact (IsLocalRing.residue_eq_zero_iff x).trans
    (Valuation.mem_maximalIdeal_iff TwoAdicClosure (AddValuation.toValuation closureVal))
theorem integral_of_mem (x : closureO) : 0 ≤ closureVal (x:TwoAdicClosure) :=
  (mem_closureO _).mp x.property
theorem red_ne_zero_iff_val_zero (x : closureO) :
    red x≠0 ↔ closureVal (x:TwoAdicClosure)=0 := by
  rw [ne_eq,red_eq_zero_iff_val_pos,not_lt]
  exact ⟨fun h => le_antisymm h (integral_of_mem x),fun h => h.le⟩
private theorem closureVal_two_H1NPReduction : closureVal (2:TwoAdicClosure)=1 := by
  rw [←show closureRat 2=(2:TwoAdicClosure) by exact map_ofNat _ _,closureVal_two]
theorem red_two : red 2=0 := by
  rw [red_eq_zero_iff_val_pos]
  change 0 < closureVal (closureO.subtype 2)
  rw [map_ofNat,closureVal_two_H1NPReduction,←WithTop.coe_one,←WithTop.coe_zero,WithTop.coe_lt_coe]
  norm_num
instance : CharP closureResidue 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  change (2:closureResidue)=0
  exact (map_ofNat red 2).symm.trans red_two
abbrev residueFromF2 : ZMod 2 →+* closureResidue := ZMod.castHom (dvd_refl 2) closureResidue
@[simp] theorem closureResidue_two : (2:closureResidue)=0 := by
  simpa using CharP.cast_eq_zero closureResidue 2
private theorem localized_integral (z : TwoLocal) :
    0 ≤ closureVal (closureRat (twoToRat z)) := by
  obtain ⟨⟨a,b⟩, rfl⟩ := IsLocalization.mk'_surjective twoPrime.primeCompl (S := TwoLocal) z
  have hb : ¬ (2:ℤ) ∣ (b:ℤ) := (twoPrime_compl b).mp b.property
  have hbn : (b:ℤ)≠0 := by
    intro h
    exact hb (h.symm ▸ dvd_zero _)
  have hbq : ((b:ℤ):ℚ)≠0 := by exact_mod_cast hbn
  have hm : twoToRat (IsLocalization.mk' TwoLocal a b)=(a:ℚ)/((b:ℤ):ℚ) := by
    unfold twoToRat
    apply (IsLocalization.lift_mk'_spec _ a _ b).2
    change (a:ℚ)=((b:ℤ):ℚ)*((a:ℚ)/((b:ℤ):ℚ))
    field_simp
  rw [hm,closureVal_rat]
  by_cases ha : a=0
  · simp [ha,ratV2]
  have haq : (a:ℚ)≠0 := by exact_mod_cast ha
  rw [ratV2,if_neg (div_ne_zero haq hbq),padicValRat.div haq hbq,
    padicValRat.of_int,padicValRat.of_int,padicValInt.eq_zero_of_not_dvd hb,
    Nat.cast_zero,sub_zero,←WithTop.coe_zero,WithTop.coe_le_coe]
  exact_mod_cast (show (0:ℤ) ≤ padicValInt 2 a by positivity)
def twoLocalO : TwoLocal →+* closureO :=
  (closureRat.comp twoToRat).codRestrict closureO
    (fun z => (mem_closureO _).mpr (localized_integral z))
theorem twoLocalO_field : closureO.subtype.comp twoLocalO=closureRat.comp twoToRat := rfl
theorem twoLocalO_residue : red.comp twoLocalO=residueFromF2.comp twoResidue := by
  apply IsLocalization.ringHom_ext twoPrime.primeCompl
  exact RingHom.ext_int _ _
def S (R : Type*) [CommRing R] (n : ℕ) : R[X] := X^n+(1+X)^n-1
theorem S_map {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (n : ℕ) :
    (S R n).map f=S T n := by simp [S]
def localCentered (n : ℕ) : TwoLocal[X] :=
  bernoulliNumeratorLocal n - C (bernoulliScaledLocal n)
def OCentered (n : ℕ) : closureO[X] := (localCentered n).map twoLocalO
theorem OCentered_field (n : ℕ) : (OCentered n).map closureO.subtype=closureP n := by
  rw [OCentered,map_map,twoLocalO_field,←map_map,localCentered,Polynomial.map_sub,
    map_twoToRat_bernoulliNumeratorLocal,Polynomial.map_C,twoToRat_bernoulliScaledLocal]
  unfold closureP scaledP rationalP
  rw [mul_sub,←Polynomial.C_mul]
theorem localCentered_mod2 (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    (localCentered n).map twoResidue=S (ZMod 2) n := by
  have hn2 : (n:ZMod 2)=0 := (ZMod.natCast_eq_zero_iff n 2).mpr (even_iff_two_dvd.mp he)
  have hp : (n:(ZMod 2)[X])=0 := by
    simpa only [map_natCast,map_zero] using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) hn2
  rw [localCentered,Polynomial.map_sub,Polynomial.map_C,
    map_twoResidue_bernoulliNumeratorLocal n (by omega),hp,zero_mul,add_zero,
    twoResidue_bernoulliScaledLocal n hn,hn2,sub_zero,C_1]
  rfl
theorem OCentered_reduction (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    (OCentered n).map red=S closureResidue n := by
  rw [OCentered,map_map,twoLocalO_residue,←map_map,localCentered_mod2 n hn he,S_map]
theorem S_frobenius (d t : ℕ) :
    S closureResidue (2^t*d)=(S closureResidue d)^(2^t) := by
  have hc (a : closureResidue[X]) : -a=a := by
    have ht : (2:closureResidue[X])=0 :=
      (map_ofNat (C : closureResidue →+* closureResidue[X]) 2).symm.trans
        (by rw [closureResidue_two,map_zero])
    exact neg_eq_of_add_eq_zero_left (by rw [←two_mul,ht,zero_mul])
  simp only [S,Nat.mul_comm (2^t) d,pow_mul,sub_eq_add_neg,hc (1:closureResidue[X]),
    add_pow_char_pow _ _ 2,one_pow]
theorem S_one_zero : S closureResidue 1=0 := by
  unfold S
  simp only [pow_one]
  have h : (2:closureResidue[X])=0 :=
    (map_ofNat (C : closureResidue →+* closureResidue[X]) 2).symm.trans
      (by rw [closureResidue_two,map_zero])
  rw [show X+(1+X)-1=(2:closureResidue[X])*X by ring,h,zero_mul]
theorem S_odd_ne_zero (d : ℕ) (hd : Odd d) (hd1 : 1 < d) : S closureResidue d≠0 := by
  have hc : (d:closureResidue)=1 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,closureResidue_two,zero_mul,zero_add,Nat.cast_one]
  have h : (S closureResidue d).coeff (d-1)=1 := by
    unfold S
    rw [coeff_sub,coeff_add,coeff_X_pow,if_neg (by omega),zero_add,coeff_one_add_X_pow,
      Nat.choose_symm (by omega : 1 ≤ d),Nat.choose_one_right,
      coeff_one,if_neg (by omega),sub_zero,hc]
  intro h0
  rw [h0,coeff_zero] at h
  exact zero_ne_one h
theorem residue_root_of_even_root (t d : ℕ) (ht : 0 < t) (hd : 0 < d) (x : closureO)
    (hx : (closureP (2^t*d)).eval (x:TwoAdicClosure)=0) :
    (S closureResidue d).eval (red x)=0 := by
  have hE : Even (2^t*d) := by
    obtain ⟨r,rfl⟩ : ∃ r,t=r+1 := ⟨t-1,by omega⟩
    refine ⟨2^r*d,?_⟩
    ring
  have hN : 2 ≤ 2^t*d := by
    have hT : 2 ≤ 2^t := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ht
    exact hT.trans (by simpa using Nat.mul_le_mul_left (2^t) hd)
  have hxO : (OCentered (2^t*d)).eval x=0 := by
    apply (show Function.Injective closureO.subtype from Subtype.val_injective)
    rw [map_zero,←eval₂_at_apply,←eval_map]
    rwa [OCentered_field]
  have hz := congrArg red hxO
  rw [map_zero,←eval₂_at_apply,←eval_map,OCentered_reduction _ hN hE,S_frobenius,eval_pow] at hz
  exact (pow_eq_zero_iff (pow_ne_zero t (by decide : (2:ℕ)≠0))).mp hz
end H1.Nonendpoint
end
end

/- Source module: H1NPSign. -/
section
noncomputable section
namespace H1.Nonendpoint
open Polynomial Finset H1.NegFinite H1.EndpointDisks
private theorem closureVal_two_H1NPSign : closureVal (2:TwoAdicClosure)=1 := by
  rw [←show closureRat 2=(2:TwoAdicClosure) by exact map_ofNat _ _,closureVal_two]
def IntegralCoefficients (P : TwoAdicClosure[X]) : Prop := ∀ i, 0 ≤ closureVal (P.coeff i)
theorem integral_eval {P : TwoAdicClosure[X]} (hP : IntegralCoefficients P)
    {x : TwoAdicClosure} (hx : 0 ≤ closureVal x) : 0 ≤ closureVal (P.eval x) := by
  rw [Polynomial.eval_eq_sum_range]
  apply closureVal.map_le_sum
  intro i hi
  rw [closureVal.map_mul,closureVal.map_pow]
  exact add_nonneg (hP i) (nsmul_nonneg hx _)
theorem integral_eval_neg_difference {P : TwoAdicClosure[X]} (hP : IntegralCoefficients P)
    {x : TwoAdicClosure} (hx : 0 ≤ closureVal x) :
    1 ≤ closureVal (P.eval (-x)-P.eval x) := by
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range,←sum_sub_distrib]
  apply closureVal.map_le_sum
  intro i hi
  rw [←mul_sub]
  rcases i.even_or_odd with he|ho
  · rw [he.neg_pow,sub_self,mul_zero,closureVal.map_zero]
    exact le_top
  · rw [ho.neg_pow,show -(x^i)-x^i=-(2*x^i) by ring,closureVal.map_mul,closureVal.map_neg,
      closureVal.map_mul,closureVal_two_H1NPSign,closureVal.map_pow]
    have hi0 : (0:WithTop ℚ) ≤ i • closureVal x := nsmul_nonneg hx _
    simpa only [add_zero,zero_add] using add_le_add (hP i) (add_le_add (le_refl 1) hi0)
theorem integral_eval_neg_unit {P : TwoAdicClosure[X]} (hP : IntegralCoefficients P)
    {x : TwoAdicClosure} (hx : 0 ≤ closureVal x) (hUnit : closureVal (P.eval x)=0) :
    closureVal (P.eval (-x))=0 := by
  have hD := integral_eval_neg_difference hP hx
  have hlt : closureVal (P.eval x) < closureVal (P.eval (-x)-P.eval x) := by
    rw [hUnit]
    exact (show (0:WithTop ℚ) < 1 by rw [←WithTop.coe_zero,←WithTop.coe_one,WithTop.coe_lt_coe]; norm_num).trans_le hD
  nth_rw 1 [←sub_add_cancel (P.eval (-x)) (P.eval x)]
  rw [closureVal.map_add_eq_of_lt_right hlt,hUnit]
theorem closureP_sign_unit_exact (K : ℕ) (hK : 4 ≤ K) (he : Even K)
    (x : TwoAdicClosure) (hx : closureVal x=0) (hr : (closureP K).eval x=0) :
    closureVal ((closureP K).eval (-x)) =
      ((1+(padicValNat 2 K:ℚ):ℚ):WithTop ℚ) := by
  have hx' : closureVal x=((0:ℚ):WithTop ℚ) := by simpa only [WithTop.coe_zero] using hx
  have hr' : (scaledP K).eval₂ closureRat x=0 := by
    simpa only [closureP,eval_map] using hr
  simpa only [closureP,eval_map,mul_zero,add_zero] using scaledP_neg_positive_exact K hK he x hx' hr'
theorem sign_excludes_smaller_scale {M N : ℕ} (hM : 4 ≤ M) (hN : 4 ≤ N)
    (heM : Even M) (heN : Even N) (hMN : padicValNat 2 M < padicValNat 2 N)
    (x : TwoAdicClosure) (hx : closureVal x=0)
    (hr : (closureP M).eval x=0) (hs : (closureP N).eval x=0)
    (G Q₁ Q₂ : TwoAdicClosure[X]) (hF₁ : closureP M=G*Q₁) (hF₂ : closureP N=G*Q₂)
    (hQ₁ : IntegralCoefficients Q₁) (hQ₂ : IntegralCoefficients Q₂)
    (hUnit : closureVal (Q₂.eval x)=0) : False := by
  have hx' : 0 ≤ closureVal (-x) := by rw [closureVal.map_neg,hx]
  have hA := closureP_sign_unit_exact M hM heM x hx hr
  have hB := closureP_sign_unit_exact N hN heN x hx hs
  rw [hF₁,eval_mul,closureVal.map_mul] at hA
  rw [hF₂,eval_mul,closureVal.map_mul,integral_eval_neg_unit hQ₂ hx.symm.le hUnit,add_zero] at hB
  have hL : closureVal (G.eval (-x)) ≤ closureVal (G.eval (-x))+closureVal (Q₁.eval (-x)) := by
    simpa only [add_zero] using add_le_add_right (integral_eval hQ₁ hx') (closureVal (G.eval (-x)))
  rw [hA,hB,WithTop.coe_le_coe] at hL
  have hh : (padicValNat 2 M:ℚ) < padicValNat 2 N := by exact_mod_cast hMN
  linarith
end H1.Nonendpoint
end
end

/- Source module: H1NPLocalCount. -/
section
noncomputable section
namespace H1.Nonendpoint
open Polynomial Finset H1.NegFinite H1.EndpointDisks
structure LocalShape (P : TwoAdicClosure[X]) (h : ℕ) : Prop where
  hpos : 0 < h
  const_exact : closureVal (P.coeff 0)=1
  cutoff_unit : closureVal (P.coeff h)=0
  before : ∀ i, i < h → 1 ≤ closureVal (P.coeff i)
  integral : IntegralCoefficients P
private theorem localTerm_val (P : TwoAdicClosure[X]) (x : TwoAdicClosure) {δ : ℚ}
    (hx : closureVal x=(δ:WithTop ℚ)) (j : ℕ) :
    closureVal (sliceTerm x P j)=closureVal (P.coeff j)+(((j:ℚ)*δ:ℚ):WithTop ℚ) := by
  rw [sliceTerm,closureVal.map_mul,closureVal.map_pow,hx,←WithTop.coe_nsmul,nsmul_eq_mul]
private theorem localTerm_lower (P : TwoAdicClosure[X]) (x : TwoAdicClosure) {δ : ℚ}
    (hx : closureVal x=(δ:WithTop ℚ)) (j : ℕ) (a : ℚ)
    (ha : (a:WithTop ℚ) ≤ closureVal (P.coeff j)) :
    ((a+(j:ℚ)*δ:ℚ):WithTop ℚ) ≤ closureVal (sliceTerm x P j) := by
  rw [localTerm_val _ _ hx,WithTop.coe_add]
  exact add_le_add ha (le_refl _)
theorem no_positive_root_all_coeff_high {P : TwoAdicClosure[X]}
    (h0 : closureVal (P.coeff 0)=1) (hP : ∀ i, 0 < i → 1 ≤ closureVal (P.coeff i))
    (x : TwoAdicClosure) {δ : ℚ} (hx : closureVal x=(δ:WithTop ℚ)) (hδ : 0 < δ) :
    P.eval x≠0 := by
  let a := sliceTerm x P
  have hA : closureVal (a 0)=1 := by simpa [a,sliceTerm] using h0
  have hz := Newton.sum_ne_zero_of_unique_min closureVal (range (P.natDegree+1)) a
    (show 0∈range (P.natDegree+1) by simp)
    (show closureVal (a 0) < ⊤ by rw [hA,←WithTop.coe_one]; exact WithTop.coe_lt_top _)
  rw [Polynomial.eval_eq_sum_range]
  apply hz
  intro i hi hne
  have hip : (0:ℚ) < (i:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hne
  have ha := localTerm_lower P x hx i 1 (by simpa only [WithTop.coe_one] using hP i (by omega))
  rw [hA,←WithTop.coe_one]
  exact (WithTop.coe_lt_coe.mpr (by linarith [mul_pos hip hδ])).trans_le ha
theorem positive_root_local_band {P : TwoAdicClosure[X]} {h : ℕ}
    (hShape : LocalShape P h) (x : TwoAdicClosure) {δ : ℚ}
    (hx : closureVal x=(δ:WithTop ℚ)) (hδ : 0 < δ) (hr : P.eval x=0) :
    δ=1/(h:ℚ) ∧ AtBand closureVal x P 1 0 h := by
  let a := sliceTerm x P
  have hz : closureVal (a 0)=(1:WithTop ℚ) := by simpa [a,sliceTerm] using hShape.const_exact
  have hh : closureVal (a h)=(((h:ℚ)*δ:ℚ):WithTop ℚ) := by
    change closureVal (sliceTerm x P h)=_
    rw [localTerm_val _ _ hx,hShape.cutoff_unit,zero_add]
  have hp : P.coeff h≠0 := by
    intro h0
    have h1 := hShape.cutoff_unit
    rw [h0,closureVal.map_zero] at h1
    exact WithTop.coe_ne_top (by simpa using h1.symm : (0:WithTop ℚ)=⊤)
  have hmem : h ∈ range (P.natDegree+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hp))
  have hBefore (i : ℕ) (hip : 0 < i) (hi : i < h) : closureVal (a 0) < closureVal (a i) := by
    have ha := localTerm_lower P x hx i 1 (by simpa only [WithTop.coe_one] using hShape.before i hi)
    rw [hz,←WithTop.coe_one]
    have hip' : (0:ℚ) < i := by exact_mod_cast hip
    exact (WithTop.coe_lt_coe.mpr (by linarith [mul_pos hip' hδ])).trans_le ha
  have hAfter (i : ℕ) (hi : h < i) : closureVal (a h) < closureVal (a i) := by
    have ha := localTerm_lower P x hx i 0 (by simpa only [WithTop.coe_zero] using hShape.integral i)
    rw [hh]
    have hi' : (h:ℚ) < i := by exact_mod_cast hi
    exact (WithTop.coe_lt_coe.mpr (by simpa using mul_lt_mul_of_pos_right hi' hδ)).trans_le ha
  have hsum : (∑ i ∈ range (P.natDegree+1), a i)=0 := by
    simpa only [Polynomial.eval_eq_sum_range,sliceTerm,a] using hr
  have htie : closureVal (a 0)=closureVal (a h) := by
    rcases lt_trichotomy (closureVal (a 0)) (closureVal (a h)) with hlt|he|hgt
    · exfalso
      apply Newton.sum_ne_zero_of_unique_min closureVal (range (P.natDegree+1)) a
        (show 0∈range (P.natDegree+1) by simp)
        (show closureVal (a 0) < ⊤ by rw [hz,←WithTop.coe_one]; exact WithTop.coe_lt_top _) _ hsum
      intro i hi hne
      rcases lt_trichotomy i h with h₁|h₂|h₃
      · exact hBefore i (by omega) h₁
      · rwa [h₂]
      · exact hlt.trans (hAfter i h₃)
    · exact he
    · exfalso
      apply Newton.sum_ne_zero_of_unique_min closureVal (range (P.natDegree+1)) a hmem
        (show closureVal (a h) < ⊤ by rw [hh]; exact WithTop.coe_lt_top _) _ hsum
      intro i hi hne
      by_cases hi0 : i=0
      · rwa [hi0]
      rcases lt_or_gt_of_ne hne with h₁|h₃
      · exact hgt.trans (hBefore i (by omega) h₁)
      · exact hAfter i h₃
  have hδ' : δ=1/(h:ℚ) := by
    have hc : (h:ℚ)≠0 := by exact_mod_cast hShape.hpos.ne'
    rw [hz,←WithTop.coe_one,hh,WithTop.coe_inj] at htie
    rw [eq_div_iff hc]
    linarith [mul_comm (h:ℚ) δ]
  refine ⟨hδ',⟨Nat.zero_le _,?_,?_,?_,?_,?_⟩⟩
  · intro i
    rw [WithTop.coe_one,←hz]
    rcases lt_trichotomy i h with h₁|h₂|h₃
    · by_cases hi0 : i=0
      · subst i; exact le_rfl
      · exact (hBefore i (by omega) h₁).le
    · rw [h₂,htie]
    · exact (htie.trans_lt (hAfter i h₃)).le
  · simpa only [WithTop.coe_one] using hz
  · simpa only [WithTop.coe_one] using htie.symm.trans hz
  · intro i hi; omega
  · intro i hi
    rw [WithTop.coe_one,←hz,htie]
    exact hAfter i hi
theorem positive_root_local_count {P : TwoAdicClosure[X]} {h : ℕ}
    (hShape : LocalShape P h) (x : TwoAdicClosure) {δ : ℚ}
    (hx : closureVal x=(δ:WithTop ℚ)) (hδ : 0 < δ) (hr : P.eval x=0) :
    δ=1/(h:ℚ) ∧ P.roots.countP (fun z => closureVal z=closureVal x)=h := by
  have hn : P≠0 := by
    intro hz
    have h := hShape.const_exact
    rw [hz,coeff_zero,closureVal.map_zero] at h
    rw [←WithTop.coe_one] at h
    exact WithTop.coe_ne_top h.symm
  obtain ⟨hEq,hBand⟩ := positive_root_local_band hShape x hx hδ hr
  refine ⟨hEq,?_⟩
  simpa only [Nat.sub_zero] using
    count_roots_eq_band_width hx hn (IsAlgClosed.splits P) hBand
end H1.Nonendpoint
end
end

/- Source module: H1NPConstant. -/
section
noncomputable section
namespace H1.Nonendpoint
open Polynomial Finset H1.NegFinite H1.EndpointDisks
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
theorem S_eval {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (S R n).eval x=x^n+(1+x)^n-1 := by simp [S]
theorem S_eval_integral (j : ℕ) (A : closureO) :
    0 ≤ closureVal ((S TwoAdicClosure j).eval (A:TwoAdicClosure)) := by
  have hp := integral_of_mem ((S closureO j).eval A)
  change 0 ≤ closureVal (closureO.subtype ((S closureO j).eval A)) at hp
  rw [←eval₂_at_apply,←eval_map,S_map] at hp
  exact hp
theorem closureP_duplication (K : ℕ) (x : TwoAdicClosure) :
    (closureP K).eval x =
      ∑ j∈range K, closureRat (logSourceCoeff K j)*(S TwoAdicClosure (K-j)).eval x := by
  have hd (u : TwoAdicClosure) :
      (C (2:ℚ)*Polynomial.bernoulli K).eval₂ closureRat u =
      ∑ j∈range (K+1), closureRat (logSourceCoeff K j) * (u^(K-j)+(1+u)^(K-j)) := by
    have h := congrArg (fun P : ℚ[X] => P.eval₂ closureRat u)
      (H2Bernoulli.bernoulli_duplication_sum K)
    simp only [eval₂_add,eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,eval₂_one] at h
    rw [←sum_add_distrib] at h
    simpa only [mul_add,logSourceCoeff,eval₂_mul,eval₂_C] using h
  have hzero (p : ℚ[X]) : p.eval₂ closureRat 0 = closureRat (p.eval 0) := by
    rw [←map_zero closureRat,eval₂_at_apply]
  have he : (closureP K).eval x =
      (C (2:ℚ)*Polynomial.bernoulli K).eval₂ closureRat x -
        (C (2:ℚ)*Polynomial.bernoulli K).eval₂ closureRat 0 := by
    rw [closureP,eval_map,scaledP,rationalP,eval₂_mul,eval₂_C,eval₂_sub,eval₂_C,mul_sub]
    rw [hzero,eval_mul,eval_C,bernoulli_eval_zero,map_mul,eval₂_mul,eval₂_C]
  rw [he,hd,hd,←sum_sub_distrib,sum_range_succ]
  simp only [Nat.sub_self,pow_zero,sub_self,add_zero]
  apply sum_congr rfl
  intro j hj
  rw [←mul_sub,S_eval,zero_pow (by have h := mem_range.mp hj; omega),zero_add,one_pow]
private theorem two_power_nat_exact (n : ℕ) (hn : 0 < n) :
    closureVal (closureRat (n:ℚ)) = ((padicValNat 2 n:ℚ):WithTop ℚ) :=
  closureVal_nat hn.ne'
private theorem source_coeff_ge_two (K j : ℕ) (hK : 2 ≤ padicValNat 2 K)
    (hj : 0 < j) (hjK : j < K) :
    (2:WithTop ℚ) ≤ closureVal (closureRat (logSourceCoeff K j)) := by
  by_cases hj3 : 3 ≤ j
  · have h := logSourceCoeff_val_lower K j hj
    have hq : (3:ℚ) ≤ j := by exact_mod_cast hj3
    rw [←WithTop.coe_ofNat]
    exact (WithTop.coe_le_coe.mpr (by linarith)).trans h
  have hj12 : j=1 ∨ j=2 := by omega
  rcases hj12 with rfl|rfl
  · have hh : logSourceCoeff K 1= -(K:ℚ) := by
      norm_num [logSourceCoeff,_root_.bernoulli_one,Nat.choose_one_right]
    rw [hh,map_neg,closureVal.map_neg,two_power_nat_exact K (by omega),←WithTop.coe_ofNat,WithTop.coe_le_coe]
    exact_mod_cast hK
  · have hB : closureVal (closureRat ((2:ℚ)^2*_root_.bernoulli 2))=1 := by
      rw [show (2:ℚ)^2*_root_.bernoulli 2=2*(2*_root_.bernoulli 2) by ring,
        map_mul,closureVal.map_mul,closureVal_two,closure_doubleBern_even_exact 2 (by decide) (by decide),add_zero]
    have hc := choose_val_lower K 2 (by decide) hjK.le
    have hval2 : padicValNat 2 2=1 := by simpa using padicValNat.prime_pow (p:=2) 1
    rw [hval2] at hc
    have hC : 1 ≤ padicValNat 2 (K.choose 2) := by omega
    have hrq : (1:ℚ) ≤ padicValNat 2 (K.choose 2) := by exact_mod_cast hC
    rw [logSourceCoeff,map_mul,closureVal.map_mul,hB,closureVal_nat (Nat.choose_pos hjK.le).ne',
      ←WithTop.coe_one,←WithTop.coe_add,←WithTop.coe_ofNat,WithTop.coe_le_coe]
    linarith
theorem closureP_S_difference_val_two (K : ℕ) (hK4 : 2 ≤ padicValNat 2 K)
    (hK : 0 < K) (A : closureO) :
    2 ≤ closureVal ((closureP K).eval (A:TwoAdicClosure)-
      (S TwoAdicClosure K).eval (A:TwoAdicClosure)) := by
  have hj : 0∈range K := mem_range.mpr hK
  rw [closureP_duplication,←sum_erase_add _ _ hj,logSourceCoeff_zero,map_one,Nat.sub_zero,
    one_mul,add_sub_cancel_right]
  apply closureVal.map_le_sum
  intro j hj'
  have hJ : j < K := mem_range.mp (mem_of_mem_erase hj')
  have hj0 : 0 < j := Nat.pos_of_ne_zero (ne_of_mem_erase hj')
  rw [closureVal.map_mul]
  simpa only [add_zero] using add_le_add (source_coeff_ge_two K j hK4 hj0 hJ)
    (S_eval_integral (K-j) A)
private theorem S_double (j : ℕ) (A : TwoAdicClosure) :
    (S TwoAdicClosure (2*j)).eval A =
      ((S TwoAdicClosure j).eval A)^2 - (2:TwoAdicClosure)*(A^j-1)*((1+A)^j-1) := by
  rw [S_eval,S_eval,Nat.mul_comm 2 j,pow_mul,pow_mul]
  ring
theorem centered_at_lift_val_one (j : ℕ) (hK4 : 2 ≤ padicValNat 2 (2*j)) (hj : 0 < j)
    (A : closureO) (hA : red A≠0) (hA₁ : red A≠1)
    (hr : (S closureResidue j).eval (red A)=0)
    (hLift : 0 < closureVal ((S TwoAdicClosure j).eval (A:TwoAdicClosure)) →
      1 ≤ closureVal ((S TwoAdicClosure j).eval (A:TwoAdicClosure))) :
    closureVal ((closureP (2*j)).eval (A:TwoAdicClosure))=1 := by
  have hred : red ((S closureO j).eval A)=0 := by
    rw [←eval₂_at_apply,←eval_map,S_map]
    exact hr
  have hPos := (red_eq_zero_iff_val_pos _).mp hred
  change 0 < closureVal (closureO.subtype ((S closureO j).eval A)) at hPos
  rw [←eval₂_at_apply,←eval_map,S_map] at hPos
  have hSq : 2 ≤ closureVal (((S TwoAdicClosure j).eval (A:TwoAdicClosure))^2) := by
    rw [closureVal.map_pow,two_nsmul]
    have h := add_le_add (hLift hPos) (hLift hPos)
    simpa only [one_add_one_eq_two] using h
  have ha : (red A)^j+(1+red A)^j=1 := by
    rwa [S_eval,sub_eq_zero] at hr
  have hb : 1+red A≠0 := by
    intro hh
    have h : red A= -1 := by linear_combination hh
    have hn : (-1:closureResidue)=1 := by
      apply neg_eq_of_add_eq_zero_left
      simpa only [one_add_one_eq_two] using closureResidue_two
    rw [hn] at h
    exact hA₁ h
  have hc₁ : (red A)^j≠1 := by
    intro h
    have h0 : (1+red A)^j=0 := by rw [h,add_eq_left] at ha; exact ha
    exact pow_ne_zero _ hb h0
  have hc₂ : (1+red A)^j≠1 := by
    intro h
    have h0 : (red A)^j=0 := by rw [h,add_eq_right] at ha; exact ha
    exact pow_ne_zero _ hA h0
  have hUnit₁ : closureVal ((A:TwoAdicClosure)^j-1)=0 := by
    have hNe : red (A^j-1)≠0 := by
      rw [map_sub,map_pow,map_one]; exact sub_ne_zero.mpr hc₁
    have hval := (red_ne_zero_iff_val_zero _).mp hNe
    change closureVal (closureO.subtype (A^j-1))=0 at hval
    simpa only [map_sub,map_pow,map_one,ValuationSubring.coe_subtype] using hval
  have hUnit₂ : closureVal ((1+(A:TwoAdicClosure))^j-1)=0 := by
    have hNe : red ((1+A)^j-1)≠0 := by
      rw [map_sub,map_pow,map_add,map_one]; exact sub_ne_zero.mpr hc₂
    have hval := (red_ne_zero_iff_val_zero _).mp hNe
    change closureVal (closureO.subtype ((1+A)^j-1))=0 at hval
    simpa only [map_sub,map_pow,map_add,map_one,ValuationSubring.coe_subtype] using hval
  have htwo : closureVal (2:TwoAdicClosure)=1 := by
    rw [←show closureRat 2=(2:TwoAdicClosure) by exact map_ofNat _ _,closureVal_two]
  have hProd : closureVal ((2:TwoAdicClosure)*((A:TwoAdicClosure)^j-1)*((1+(A:TwoAdicClosure))^j-1))=1 := by
    rw [closureVal.map_mul,closureVal.map_mul,htwo,hUnit₁,hUnit₂,add_zero,add_zero]
  have hval : closureVal ((S TwoAdicClosure (2*j)).eval (A:TwoAdicClosure))=1 := by
    rw [S_double,closureVal.map_sub_eq_of_lt_right, hProd]
    rw [hProd]
    exact (show (1:WithTop ℚ) < 2 by
      rw [←WithTop.coe_one,←WithTop.coe_ofNat,WithTop.coe_lt_coe]; norm_num).trans_le hSq
  have hDiff := closureP_S_difference_val_two (2*j) hK4 (by omega) A
  nth_rw 1 [←sub_add_cancel ((closureP (2*j)).eval (A:TwoAdicClosure))
    ((S TwoAdicClosure (2*j)).eval (A:TwoAdicClosure))]
  rw [closureVal.map_add_eq_of_lt_right,hval]
  rw [hval]
  exact (show (1:WithTop ℚ) < 2 by
    rw [←WithTop.coe_one,←WithTop.coe_ofNat,WithTop.coe_lt_coe]; norm_num).trans_le hDiff
end H1.Nonendpoint
end
end

/- Source module: H1NPLiftRoot. -/
section
noncomputable section
namespace H1.Nonendpoint
open Polynomial H1.NegFinite H1.EndpointDisks
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
theorem closureVal_padic_nonzero (q : ℚ_[2]) (hq : q≠0) :
    closureVal (algebraMap ℚ_[2] TwoAdicClosure q) = (((q.valuation:ℤ):ℚ):WithTop ℚ) := by
  rw [closureVal_extends]
  change (Int.castAddHom ℚ).withTopMap (Padic.addValuationDef q)=_
  rw [Padic.addValuationDef,if_neg hq]
  rfl
def padicIntegerO : ℤ_[2] →+* closureO :=
  ((algebraMap ℚ_[2] TwoAdicClosure).comp PadicInt.Coe.ringHom).codRestrict closureO
    (by
      intro z
      apply (mem_closureO _).mpr
      change 0 ≤ closureVal (algebraMap ℚ_[2] TwoAdicClosure (z:ℚ_[2]))
      by_cases hz : (z:ℚ_[2])=0
      · rw [hz,map_zero,closureVal.map_zero]
        exact le_top
      · rw [closureVal_padic_nonzero _ hz,←WithTop.coe_zero,WithTop.coe_le_coe]
        exact_mod_cast (PadicInt.valuation_coe_nonneg (x:=z)))
theorem padicIntegerO_field :
    closureO.subtype.comp padicIntegerO=(algebraMap ℚ_[2] TwoAdicClosure).comp PadicInt.Coe.ringHom := rfl
theorem padicIntegerO_red :
    red.comp padicIntegerO=residueFromF2.comp PadicInt.toZMod := by
  ext x
  have h := PadicInt.sub_zmodRepr_mem x
  rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at h
  obtain ⟨a,ha⟩ := h
  change x-(x.zmodRepr:ℤ_[2])=(2:ℤ_[2])*a at ha
  have hEq := congrArg (red.comp padicIntegerO) ha
  simp only [map_sub,map_mul,map_natCast,map_ofNat,RingHom.comp_apply,closureResidue_two,
    zero_mul,sub_eq_zero] at hEq
  have ht : residueFromF2 (PadicInt.toZMod x)=(x.zmodRepr:closureResidue) := by
    rw [←PadicInt.val_toZMod_eq_zmodRepr]
    exact (by rw [←map_natCast residueFromF2,ZMod.natCast_zmod_val])
  change red (padicIntegerO x)=residueFromF2 (PadicInt.toZMod x)
  rwa [ht]
private theorem padicInt_lift_monic {m : (ZMod 2)[X]} (hm : m.Monic) :
    ∃ P : ℤ_[2][X], P.map PadicInt.toZMod=m ∧ P.natDegree=m.natDegree ∧ P.Monic := by
  have hh : m∈Polynomial.lifts (PadicInt.toZMod : ℤ_[2] →+* ZMod 2) := by
    apply (Polynomial.lifts_iff_coeff_lifts m).mpr
    intro i
    exact ZMod.ringHom_surjective _ (m.coeff i)
  exact lifts_and_natDegree_eq_and_monic hh hm
private theorem monic_val_root_integral {P : TwoAdicClosure[X]} (hp : P.Monic)
    (hInt : ∀ i, 0 ≤ closureVal (P.coeff i)) {z : TwoAdicClosure} (hz : P.IsRoot z) :
    0 ≤ closureVal z := by
  by_contra! hNeg
  have h0 : z≠0 := by
    rintro rfl
    rw [closureVal.map_zero] at hNeg
    exact not_top_lt hNeg
  have hv := closureVal_of_ne_zero h0
  have hδ : closureExponent z < 0 := by
    rwa [hv,←WithTop.coe_zero,WithTop.coe_lt_coe] at hNeg
  exact Newton.no_negative_root_integral_polynomial closureVal z (closureExponent z) hv P hδ
    (by rw [hp.coeff_natDegree,closureVal.map_one]) (fun i _ => hInt i) hz
private theorem val_prod_eq_zero_of_all_zero {T : Type*} (s : Multiset T) (f : T → TwoAdicClosure)
    (h : ∀ z∈s, closureVal (f z)=0) : closureVal (s.map f).prod=0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,closureVal.map_mul,h z (Multiset.mem_cons_self _ _),
      ih (fun a ha => h a (Multiset.mem_cons_of_mem ha)),add_zero]
theorem exists_root_lift {m : (ZMod 2)[X]} (hm : m.Monic) (x : closureO)
    (hx : (m.map residueFromF2).eval (red x)=0) :
    ∃ P : ℤ_[2][X], ∃ A : closureO,
      P.map PadicInt.toZMod=m ∧ P.natDegree=m.natDegree ∧ P.Monic ∧
      ((P.map PadicInt.Coe.ringHom).map (algebraMap ℚ_[2] TwoAdicClosure)).eval (A:TwoAdicClosure)=0 ∧
      red A=red x := by
  obtain ⟨P,hPm,hPd,hPmo⟩ := padicInt_lift_monic hm
  let P_O := P.map padicIntegerO
  let P_F := P_O.map closureO.subtype
  have hPo : P_F.Monic := (hPmo.map _).map _
  have hPFr : P_F = (P.map PadicInt.Coe.ringHom).map (algebraMap ℚ_[2] TwoAdicClosure) := by
    dsimp only [P_F,P_O]
    rw [Polynomial.map_map,padicIntegerO_field,Polynomial.map_map]
  have hPr : P_O.map red=m.map residueFromF2 := by
    dsimp only [P_O]
    rw [Polynomial.map_map,padicIntegerO_red,←Polynomial.map_map,hPm]
  have hVal : 0 < closureVal (P_F.eval (x:TwoAdicClosure)) := by
    have h0 : red (P_O.eval x)=0 := by
      rw [←eval₂_at_apply,←eval_map,hPr]
      exact hx
    have h := (red_eq_zero_iff_val_pos _).mp h0
    change 0 < closureVal (closureO.subtype (P_O.eval x)) at h
    rw [←eval₂_at_apply,←eval_map] at h
    exact h
  have hInt : ∀ i, 0 ≤ closureVal (P_F.coeff i) := by
    intro i
    dsimp only [P_F]
    rw [coeff_map]
    exact integral_of_mem _
  have hp := IsAlgClosed.splits P_F
  have hr (z : TwoAdicClosure) (hz : z∈P_F.roots) : 0 ≤ closureVal z :=
    monic_val_root_integral hPo hInt ((mem_roots hPo.ne_zero).mp hz)
  have hSome : ∃ z∈P_F.roots, 0 < closureVal ((x:TwoAdicClosure)-z) := by
    by_contra! hn
    have he (z : TwoAdicClosure) (hz : z∈P_F.roots) :
        closureVal ((x:TwoAdicClosure)-z)=0 := by
      refine le_antisymm (hn z hz) ?_
      rw [sub_eq_add_neg]
      exact (le_min (integral_of_mem x) (by rw [closureVal.map_neg]; exact hr z hz)).trans
        (closureVal.map_add _ _)
    have hEq := hp.eval_eq_prod_roots (x:TwoAdicClosure)
    rw [hPo.leadingCoeff,one_mul] at hEq
    rw [hEq,val_prod_eq_zero_of_all_zero _ _ he] at hVal
    exact lt_irrefl _ hVal
  obtain ⟨z,hz,hPos⟩ := hSome
  let A : closureO := ⟨z,(mem_closureO _).mpr (hr z hz)⟩
  have hA : red A=red x := by
    have h : red (x-A)=0 := by
      apply (red_eq_zero_iff_val_pos _).mpr
      change 0 < closureVal (closureO.subtype (x-A))
      rw [map_sub]
      exact hPos
    rw [map_sub,sub_eq_zero] at h
    exact h.symm
  refine ⟨P,A,hPm,hPd,hPmo,?_,hA⟩
  rw [←hPFr]
  exact (mem_roots hPo.ne_zero).mp hz
end H1.Nonendpoint
end
end

/- Source module: H1NPLiftField. -/
section
noncomputable section
namespace H1.Nonendpoint
open Polynomial Finset H1.NegFinite
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Algebra (ZMod 2) closureResidue := residueFromF2.toAlgebra
private abbrev ι₂ := algebraMap ℚ_[2] TwoAdicClosure
private abbrev ιᵢ : ℤ_[2] →+* ℚ_[2] := PadicInt.Coe.ringHom
def IntegerValued (E : IntermediateField ℚ_[2] TwoAdicClosure) : Prop :=
  ∀ x : TwoAdicClosure, x∈E → x≠0 → ∃ a : ℤ, closureVal x=(((a:ℤ):ℚ):WithTop ℚ)
theorem integer_valuation_pos_at_least_one {E : IntermediateField ℚ_[2] TwoAdicClosure}
    (hE : IntegerValued E) {x : TwoAdicClosure} (hx : x∈E)
    (hp : 0 < closureVal x) : 1 ≤ closureVal x := by
  by_cases hz : x=0
  · rw [hz,closureVal.map_zero]
    exact le_top
  obtain ⟨a,ha⟩ := hE x hx hz
  rw [ha,←WithTop.coe_zero,WithTop.coe_lt_coe] at hp
  rw [ha,←WithTop.coe_one,WithTop.coe_le_coe]
  have h : (0:ℤ) < a := by exact_mod_cast hp
  exact_mod_cast h
private theorem padicInt_injective : Function.Injective (ιᵢ : ℤ_[2] →+* ℚ_[2]) :=
  Subtype.val_injective
private theorem two_zpow_val (a : ℤ) : ((2:ℚ_[2])^a).valuation=a := by
  rw [Padic.valuation_zpow]
  have h : (2:ℚ_[2]).valuation=1 := by simpa using (Padic.valuation_p (p:=2))
  rw [h,mul_one]
theorem short_eval_integer_valuation (A : closureO) (p : ℚ_[2][X]) (hp : p≠0)
    (hshort : p.natDegree < (minpoly (ZMod 2) (red A)).natDegree) :
    ∃ k : ℤ, closureVal (aeval (A:TwoAdicClosure) p)=(((k:ℤ):ℚ):WithTop ℚ) := by
  classical
  obtain ⟨i,hi,hm⟩ := exists_min_image p.support (fun j => (p.coeff j).valuation)
    (support_nonempty.mpr hp)
  let k := (p.coeff i).valuation
  let c : ℚ_[2] := 2^(-k:ℤ)
  let q : ℚ_[2][X] := C c*p
  have hc : c≠0 := zpow_ne_zero _ (by norm_num)
  have hcV : c.valuation= -k := two_zpow_val _
  have hki : p.coeff i≠0 := mem_support_iff.mp hi
  have hqval : (q.coeff i).valuation=0 := by
    rw [show q=C c*p from rfl,coeff_C_mul,Padic.valuation_mul hc hki,hcV]
    change -k+k=0
    exact neg_add_cancel k
  have hqi : q.coeff i≠0 := by
    rw [show q=C c*p from rfl,coeff_C_mul]
    exact mul_ne_zero hc hki
  have hqi' : closureVal (ι₂ (q.coeff i))=0 := by
    rw [closureVal_padic_nonzero _ hqi,hqval]
    simp
  have hqInt : q∈Polynomial.lifts ιᵢ := by
    apply (Polynomial.lifts_iff_coeff_lifts q).mpr
    intro j
    have hji : 0 ≤ (q.coeff j).valuation := by
      rw [show q=C c*p from rfl,coeff_C_mul]
      by_cases h0 : p.coeff j=0
      · rw [h0,mul_zero,Padic.valuation_zero]
      · rw [Padic.valuation_mul hc h0,hcV]
        have h := hm j (mem_support_iff.mpr h0)
        change k ≤ (p.coeff j).valuation at h
        omega
    refine ⟨⟨q.coeff j,?_⟩,rfl⟩
    exact (Padic.norm_le_one_iff_val_nonneg _).mpr hji
  obtain ⟨Q,hQ⟩ := (Polynomial.mem_lifts q).mp hqInt
  let qred := Q.map PadicInt.toZMod
  have hQO : closureVal ((padicIntegerO (Q.coeff i):closureO):TwoAdicClosure)=0 := by
    have hcoeff := congrArg (fun f : ℚ_[2][X] => f.coeff i) hQ
    rw [coeff_map] at hcoeff
    change closureVal (closureO.subtype (padicIntegerO (Q.coeff i)))=0
    rw [show closureO.subtype (padicIntegerO (Q.coeff i))=ι₂ (ιᵢ (Q.coeff i)) from rfl,hcoeff]
    exact hqi'
  have hRedCoeff : red (padicIntegerO (Q.coeff i))≠0 :=
    (red_ne_zero_iff_val_zero _).mpr hQO
  have hRedNonzero : qred≠0 := by
    intro hz
    apply hRedCoeff
    have hzi : PadicInt.toZMod (Q.coeff i)=0 := by
      simpa only [qred,coeff_map,coeff_zero] using congrArg (fun f : (ZMod 2)[X] => f.coeff i) hz
    change (red.comp padicIntegerO) (Q.coeff i)=0
    rw [padicIntegerO_red,RingHom.comp_apply,hzi,map_zero]
  have hDeg : qred.natDegree < (minpoly (ZMod 2) (red A)).natDegree := by
    apply natDegree_map_le.trans_lt
    rw [←natDegree_map_eq_of_injective padicInt_injective Q,hQ,
      show q=C c*p from rfl,natDegree_C_mul hc]
    exact hshort
  have hNo : (aeval (red A)) qred≠0 := by
    intro hz
    have hdv := minpoly.dvd (ZMod 2) (red A) hz
    exact (not_lt_of_ge (natDegree_le_of_dvd hdv hRedNonzero)) hDeg
  have hRedEval : red ((Q.map padicIntegerO).eval A)≠0 := by
    rw [←eval₂_at_apply,←eval_map,Polynomial.map_map,padicIntegerO_red,←Polynomial.map_map,
      eval_map]
    change (aeval (red A)) qred≠0
    exact hNo
  have hEq := (red_ne_zero_iff_val_zero _).mp hRedEval
  change closureVal (closureO.subtype ((Q.map padicIntegerO).eval A))=0 at hEq
  rw [←eval₂_at_apply,←eval_map,Polynomial.map_map,padicIntegerO_field,←Polynomial.map_map,
    hQ,eval_map,←aeval_def,show q=C c*p from rfl,map_mul,aeval_C,closureVal.map_mul,
    closureVal_padic_nonzero c hc,hcV] at hEq
  change (((-k:ℤ):ℚ):WithTop ℚ)+closureVal (aeval (A:TwoAdicClosure) p)=0 at hEq
  have hNZ : closureVal (aeval (A:TwoAdicClosure) p)≠⊤ := by
    intro ht
    rw [ht,WithTop.add_top,←WithTop.coe_zero] at hEq
    exact WithTop.coe_ne_top hEq.symm
  obtain ⟨w,hw⟩ := WithTop.ne_top_iff_exists.mp hNZ
  rw [←hw,←WithTop.coe_add,←WithTop.coe_zero,WithTop.coe_inj] at hEq
  have hW : w=(k:ℚ) := by push_cast at hEq; linarith
  exact ⟨k,hw.symm.trans (by rw [hW])⟩
private theorem eval_remainder_eq {P : ℚ_[2][X]} {A : TwoAdicClosure}
    (hPA : (aeval A) P=0) (p : ℚ_[2][X]) :
    (aeval A) (p %ₘ P)=(aeval A) p := by
  have h := congrArg (aeval A) (modByMonic_add_div p P)
  simpa only [map_add,map_mul,hPA,zero_mul,add_zero] using h
theorem adjoin_integerValued (A : closureO) (P : ℤ_[2][X]) (hP : P.Monic)
    (hPd : P.natDegree=(minpoly (ZMod 2) (red A)).natDegree)
    (hDeg : 0 < (minpoly (ZMod 2) (red A)).natDegree)
    (hPA : ((P.map ιᵢ).map ι₂).eval (A:TwoAdicClosure)=0) :
    IntegerValued (IntermediateField.adjoin ℚ_[2] {(A:TwoAdicClosure)}) := by
  intro x hx hx0
  obtain ⟨p,r,hxq⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ_[2] x).mp hx
  let P₂ := P.map ιᵢ
  have hPm : P₂.Monic := hP.map _
  have hP₂d : P₂.natDegree = (minpoly (ZMod 2) (red A)).natDegree := by
    rwa [natDegree_map_eq_of_injective padicInt_injective]
  have hP₂n : P₂≠1 := by
    intro h
    rw [h,natDegree_one] at hP₂d
    omega
  have hP₂a : (aeval (A:TwoAdicClosure)) P₂=0 := by
    simpa only [aeval_def,P₂,eval_map] using hPA
  have hPe := eval_remainder_eq hP₂a p
  have hRe := eval_remainder_eq hP₂a r
  rw [←hPe,←hRe] at hxq
  have hPr : p %ₘ P₂≠0 := by
    intro h
    apply hx0
    rw [hxq,h,map_zero,zero_div]
  have hRr : r %ₘ P₂≠0 := by
    intro h
    apply hx0
    rw [hxq,h,map_zero,div_zero]
  have hPbound : (p %ₘ P₂).natDegree < (minpoly (ZMod 2) (red A)).natDegree := by
    rw [←hP₂d]
    exact natDegree_modByMonic_lt _ hPm hP₂n
  have hRbound : (r %ₘ P₂).natDegree < (minpoly (ZMod 2) (red A)).natDegree := by
    rw [←hP₂d]
    exact natDegree_modByMonic_lt _ hPm hP₂n
  obtain ⟨a,ha⟩ := short_eval_integer_valuation A (p %ₘ P₂) hPr hPbound
  obtain ⟨b,hb⟩ := short_eval_integer_valuation A (r %ₘ P₂) hRr hRbound
  refine ⟨a-b,?_⟩
  rw [hxq,closureVal.map_div,ha,hb,←WithTop.LinearOrderedAddCommGroup.coe_sub]
  rw [Int.cast_sub]
theorem exists_integral_lift_field (x : closureO)
    (hx : IsAlgebraic (ZMod 2) (red x)) :
    ∃ A : closureO, ∃ E : IntermediateField ℚ_[2] TwoAdicClosure,
      (A:TwoAdicClosure)∈E ∧ red A=red x ∧ IntegerValued E := by
  let m := minpoly (ZMod 2) (red x)
  have hm := minpoly.monic hx.isIntegral
  have hr : (m.map residueFromF2).eval (red x)=0 := by
    rw [eval_map]
    change (aeval (red x)) m=0
    exact minpoly.aeval _ _
  obtain ⟨P,A,hP,hPd,hPm,hPA,hA⟩ := exists_root_lift hm x hr
  let E := IntermediateField.adjoin ℚ_[2] {(A:TwoAdicClosure)}
  have hMin : minpoly (ZMod 2) (red A)=m := by rw [hA]
  have hD : 0 < m.natDegree := minpoly.natDegree_pos hx.isIntegral
  refine ⟨A,E,IntermediateField.mem_adjoin_simple_self _ _,hA,?_⟩
  apply adjoin_integerValued A P hPm _ _ hPA
  · exact hMin.symm ▸ hPd
  · exact hMin.symm ▸ hD
end H1.Nonendpoint
end
end

/- Source module: H1NPChart. -/
section
noncomputable section
namespace H1.Nonendpoint
open Polynomial H1.NegFinite H1.EndpointDisks
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Algebra (ZMod 2) closureResidue := residueFromF2.toAlgebra
private theorem S_double_eval (j : ℕ) (A : TwoAdicClosure) :
    (S TwoAdicClosure (2*j)).eval A =
      ((S TwoAdicClosure j).eval A)^2 - (2:TwoAdicClosure)*(A^j-1)*((1+A)^j-1) := by
  rw [S_eval,S_eval,Nat.mul_comm 2 j,pow_mul,pow_mul]
  ring
private theorem closureVal_two_H1NPChart : closureVal (2:TwoAdicClosure)=1 := by
  rw [←show closureRat 2=(2:TwoAdicClosure) by exact map_ofNat _ _,closureVal_two]
private theorem S_pure_val_high (t : ℕ) (A : closureO) :
    1 ≤ closureVal ((S TwoAdicClosure (2^t)).eval (A:TwoAdicClosure)) := by
  induction t with
  | zero =>
    rw [pow_zero,S_eval]
    simp only [pow_one]
    rw [show (A:TwoAdicClosure)+(1+(A:TwoAdicClosure))-1=2*(A:TwoAdicClosure) by ring,
      closureVal.map_mul,closureVal_two_H1NPChart]
    simpa only [add_zero] using add_le_add_right (integral_of_mem A) (1:WithTop ℚ)
  | succ t ih =>
    rw [pow_succ,mul_comm (2^t) 2,S_double_eval,sub_eq_add_neg]
    have h1 : 1 ≤ closureVal (((S TwoAdicClosure (2^t)).eval (A:TwoAdicClosure))^2) := by
      rw [closureVal.map_pow,two_nsmul]
      simpa only [add_zero] using add_le_add ih (le_trans (show (0:WithTop ℚ) ≤ 1 by
        rw [←WithTop.coe_zero,←WithTop.coe_one,WithTop.coe_le_coe]; norm_num) ih)
    have h2a := integral_of_mem (A^(2^t)-1)
    have h2b := integral_of_mem ((1+A)^(2^t)-1)
    change 0 ≤ closureVal (closureO.subtype (A^(2^t)-1)) at h2a
    change 0 ≤ closureVal (closureO.subtype ((1+A)^(2^t)-1)) at h2b
    simp only [map_sub,map_pow,map_add,map_one,ValuationSubring.coe_subtype] at h2a h2b
    have h2 : 1 ≤ closureVal (-(2*(A:TwoAdicClosure)^(2^t) - 2 : TwoAdicClosure)*
        ((1+(A:TwoAdicClosure))^(2^t)-1)) := by
      rw [show -(2*(A:TwoAdicClosure)^(2^t)-2) = -(2*((A:TwoAdicClosure)^(2^t)-1)) by ring,
        closureVal.map_mul,closureVal.map_neg,closureVal.map_mul,closureVal_two_H1NPChart]
      simpa only [add_zero] using add_le_add (add_le_add (le_refl (1:WithTop ℚ)) h2a) h2b
    have h2' : 1 ≤ closureVal (-(2*((A:TwoAdicClosure)^(2^t)-1)*
        ((1+(A:TwoAdicClosure))^(2^t)-1))) := by
      convert h2 using 1
      ring
    exact (le_min h1 h2').trans (closureVal.map_add _ _)
theorem pure_nonendpoint_no_root (t : ℕ) (ht : 2 ≤ t) (x : closureO)
    (h0 : red x≠0) (h1 : red x≠1) :
    (closureP (2^t)).eval (x:TwoAdicClosure)≠0 := by
  obtain ⟨j,rfl⟩ : ∃ j, t=j+1 := ⟨t-1,by omega⟩
  have hPow : (2^j:ℕ) > 0 := Nat.pow_pos (by decide)
  have hEq : (2^(j+1):ℕ)=2*2^j := by rw [pow_succ,mul_comm]
  have hK : 2 ≤ padicValNat 2 (2*2^j) := by
    rw [←hEq,padicValNat.prime_pow]
    exact ht
  have hR : (S closureResidue (2^j)).eval (red x)=0 := by
    nth_rw 1 [←Nat.mul_one (2^j)]
    rw [S_frobenius,S_one_zero,zero_pow hPow.ne',eval_zero]
  have hV := centered_at_lift_val_one (2^j) hK hPow x h0 h1 hR
    (fun _ => S_pure_val_high j x)
  rw [hEq]
  intro h
  rw [h,closureVal.map_zero,←WithTop.coe_one] at hV
  exact WithTop.coe_ne_top hV.symm
theorem nonpure_residue_algebraic (t d : ℕ) (ht : 0 < t) (hd : Odd d) (hd1 : 1 < d)
    (x : closureO) (hx : (closureP (2^t*d)).eval (x:TwoAdicClosure)=0) :
    IsAlgebraic (ZMod 2) (red x) := by
  have hR := residue_root_of_even_root t d ht (by omega) x hx
  refine ⟨S (ZMod 2) d,?_,?_⟩
  · intro h
    exact S_odd_ne_zero d hd hd1 (by rw [←S_map residueFromF2 d,h,Polynomial.map_zero])
  · change (S (ZMod 2) d).eval₂ residueFromF2 (red x)=0
    rw [←eval_map,S_map]
    exact hR
private theorem subfield_eval_S (E : IntermediateField ℚ_[2] TwoAdicClosure)
    (A : closureO) (hA : (A:TwoAdicClosure)∈E) (j : ℕ) :
    (S TwoAdicClosure j).eval (A:TwoAdicClosure)∈E := by
  let a : E := ⟨(A:TwoAdicClosure),hA⟩
  let ι : E →+* TwoAdicClosure := algebraMap E TwoAdicClosure
  have hEq : ι ((S E j).eval a)=(S TwoAdicClosure j).eval (A:TwoAdicClosure) := by
    rw [←eval₂_at_apply,←eval_map,S_map]
    rfl
  rw [←hEq]
  exact ((S E j).eval a).property
theorem taylor_coeff_in_lift_field (E : IntermediateField ℚ_[2] TwoAdicClosure)
    (A : closureO) (hA : (A:TwoAdicClosure)∈E) (K i : ℕ) :
    ((taylor (A:TwoAdicClosure)) (closureP K)).coeff i∈E := by
  let a : E := ⟨(A:TwoAdicClosure),hA⟩
  let ι : E →+* TwoAdicClosure := algebraMap E TwoAdicClosure
  let F_E := (scaledP K).map (Rat.castHom E)
  have hE : F_E.map ι=closureP K := by
    rw [closureP]
    dsimp only [F_E]
    rw [Polynomial.map_map,RingHom.ext_rat (ι.comp (Rat.castHom E)) closureRat]
  have hEq : ι (((taylor a) F_E).coeff i) = ((taylor (A:TwoAdicClosure)) (closureP K)).coeff i := by
    rw [←coeff_map,map_taylor,hE]
    rfl
  rw [←hEq]
  exact (((taylor a) F_E).coeff i).property
theorem taylor_integral (A : closureO) (K : ℕ) :
    IntegralCoefficients ((taylor (A:TwoAdicClosure)) (closureP K)) := by
  intro i
  have hp := integral_of_mem (((taylor A) (OCentered K)).coeff i)
  change 0 ≤ closureVal (closureO.subtype (((taylor A) (OCentered K)).coeff i)) at hp
  rw [←coeff_map,map_taylor,OCentered_field] at hp
  exact hp
theorem nonpure_local_shape (t d : ℕ) (ht : 2 ≤ t) (hd : Odd d) (hd1 : 1 < d)
    (x A : closureO) (hA : red A=red x) (hx0 : red x≠0) (hx1 : red x≠1)
    (hx : (closureP (2^t*d)).eval (x:TwoAdicClosure)=0)
    (E : IntermediateField ℚ_[2] TwoAdicClosure) (hE : IntegerValued E)
    (hAE : (A:TwoAdicClosure)∈E) :
    ∃ h : ℕ, LocalShape ((taylor (A:TwoAdicClosure)) (closureP (2^t*d))) h := by
  let K := 2^t*d
  let P := (taylor (A:TwoAdicClosure)) (closureP K)
  let P_O := (taylor A) (OCentered K)
  have hK : 2 ≤ K := by
    have hp : 2 ≤ 2^t := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ t)
    exact hp.trans (by simpa [K] using Nat.mul_le_mul_left (2^t) hd1.le)
  have hEven : Even K := by
    obtain ⟨i,hi⟩ : ∃ i,t=i+1 := ⟨t-1,by omega⟩
    refine ⟨2^i*d,?_⟩
    dsimp only [K]
    rw [hi,pow_succ]
    ring
  have hR : (S closureResidue d).eval (red A)=0 := by
    rw [hA]
    exact residue_root_of_even_root t d (by omega) (by omega) x hx
  have hT : (S closureResidue K).eval (red A)=0 := by
    dsimp only [K]
    rw [S_frobenius,eval_pow,hR,zero_pow (pow_ne_zero _ (by decide : (2:ℕ)≠0))]
  have hPow : ∃ j, 0 < j ∧ K=2*j := by
    rcases hEven with ⟨j,hj⟩
    exact ⟨j,by omega,by omega⟩
  obtain ⟨j,hj,hKJ⟩ := hPow
  have hK4 : 2 ≤ padicValNat 2 (2*j) := by
    rw [←hKJ]
    dsimp only [K]
    rwa [v2_twoPow_mul_odd t d hd]
  have hRj : (S closureResidue j).eval (red A)=0 := by
    have hk : K=2^1*j := hKJ
    rw [hk,S_frobenius,eval_pow] at hT
    exact (pow_eq_zero_iff (by decide : (2^1:ℕ)≠0)).mp hT
  have hC : closureVal (P.coeff 0)=1 := by
    dsimp only [P]
    rw [taylor_coeff_zero,hKJ]
    apply centered_at_lift_val_one j hK4 hj A (by simpa only [hA] using hx0) (by simpa only [hA] using hx1) hRj
    exact integer_valuation_pos_at_least_one hE (subfield_eval_S E A hAE j)
  have hred : P_O.map red = (taylor (red A)) (S closureResidue K) := by
    dsimp only [P_O]
    rw [map_taylor,OCentered_reduction K hK hEven]
  have hP_field : P_O.map closureO.subtype=P := by
    dsimp only [P_O,P]
    rw [map_taylor,OCentered_field]
    rfl
  have hred0 : P_O.map red≠0 := by
    rw [hred]
    intro h0
    have hb := (taylor_injective (red A)) (h0.trans (map_zero (taylor (red A))).symm)
    dsimp only [K] at hb
    rw [S_frobenius] at hb
    exact (pow_ne_zero _ (S_odd_ne_zero d hd hd1)) hb
  let h := (P_O.map red).natTrailingDegree
  have hAt : (P_O.map red).coeff h≠0 := coeff_natTrailingDegree_ne_zero.mpr hred0
  have hPos : 0 < h := by
    by_contra! hneg
    have h0 : h=0 := by omega
    rw [h0,hred,taylor_coeff_zero,hT] at hAt
    exact hAt rfl
  refine ⟨h,⟨hPos,hC,?_,?_,taylor_integral A K⟩⟩
  · have hN : red (P_O.coeff h)≠0 := by rwa [coeff_map] at hAt
    have hb := (red_ne_zero_iff_val_zero _).mp hN
    change closureVal (closureO.subtype (P_O.coeff h))=0 at hb
    rwa [←coeff_map,hP_field] at hb
  · intro i hi
    have hh : red (P_O.coeff i)=0 := by
      rw [←coeff_map]
      exact coeff_eq_zero_of_lt_natTrailingDegree hi
    have hp := (red_eq_zero_iff_val_pos _).mp hh
    change 0 < closureVal (closureO.subtype (P_O.coeff i)) at hp
    rw [←coeff_map,hP_field] at hp
    exact integer_valuation_pos_at_least_one hE (taylor_coeff_in_lift_field E A hAE K i) hp
end H1.Nonendpoint
end
end

/- Source module: H1NPFactors. -/
section
noncomputable section
namespace H1.Nonendpoint
open Polynomial Finset H1.NegFinite H1.EndpointDisks
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Algebra.IsAlgebraic ℚ_[2] TwoAdicClosure := AlgebraicClosure.isAlgebraic _
def liftMinimal (E : IntermediateField ℚ_[2] TwoAdicClosure) (z : TwoAdicClosure) :
    TwoAdicClosure[X] := (minpoly E z).map (algebraMap E TwoAdicClosure)
theorem liftMinimal_monic (E : IntermediateField ℚ_[2] TwoAdicClosure) (z : TwoAdicClosure) :
    (liftMinimal E z).Monic := by
  exact (minpoly.monic
    (IsIntegral.tower_top (A:=E) (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ_[2]) z).isIntegral)).map _
theorem liftMinimal_coeff_mem (E : IntermediateField ℚ_[2] TwoAdicClosure)
    (z : TwoAdicClosure) (i : ℕ) : (liftMinimal E z).coeff i ∈ E := by
  simp only [liftMinimal,coeff_map]
  exact ((minpoly E z).coeff i).property
private theorem liftMinimal_dvd_Q2 (E : IntermediateField ℚ_[2] TwoAdicClosure)
    (z : TwoAdicClosure) : liftMinimal E z ∣ minimalInClosure z := by
  have hv : (aeval z) ((minpoly ℚ_[2] z).map (algebraMap ℚ_[2] E)) = 0 := by
    rw [aeval_map_algebraMap,minpoly.aeval]
  obtain ⟨q,hq⟩ := minpoly.dvd E z hv
  refine ⟨q.map (algebraMap E TwoAdicClosure),?_⟩
  rw [liftMinimal,minimalInClosure,←Polynomial.map_mul,←hq,Polynomial.map_map,
    ←IsScalarTower.algebraMap_eq]
theorem liftMinimal_conjugate_val (E : IntermediateField ℚ_[2] TwoAdicClosure)
    {z y : TwoAdicClosure} (hz : z ≠ 0) (hy : y ∈ (liftMinimal E z).roots) :
    closureVal y = closureVal z := by
  have hr := (mem_roots (liftMinimal_monic E z).ne_zero).mp hy
  change (liftMinimal E z).eval y=0 at hr
  obtain ⟨q,hq⟩ := liftMinimal_dvd_Q2 E z
  have he : (aeval y) (minpoly ℚ_[2] z)=0 := by
    rw [aeval_def,←eval_map]
    change (minimalInClosure z).eval y=0
    rw [hq,eval_mul,hr,zero_mul]
  have hm := minpoly.eq_of_root (K:=ℚ_[2]) (Algebra.IsAlgebraic.isAlgebraic z) he
  have hyn : y ≠ 0 := by
    intro hY
    have hc := minpoly.coeff_zero_ne_zero (A:=ℚ_[2]) (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ_[2]) z).isIntegral hz
    rw [hY,minpoly.zero] at hm
    have hc' : (minpoly ℚ_[2] z).coeff 0=0 := by rw [←hm,coeff_X_zero]
    exact hc hc'
  rw [closureVal_of_ne_zero hyn,closureVal_of_ne_zero hz,closureExponent,closureExponent,hm]
theorem taylor_liftMinimal_dvd (E : IntermediateField ℚ_[2] TwoAdicClosure)
    (A : closureO) (hAE : (A:TwoAdicClosure) ∈ E) (x : TwoAdicClosure) (K : ℕ)
    (hx : (closureP K).eval x=0) :
    liftMinimal E (x-(A:TwoAdicClosure)) ∣ (taylor (A:TwoAdicClosure)) (closureP K) := by
  let a : E := ⟨(A:TwoAdicClosure),hAE⟩
  let ι : E →+* TwoAdicClosure := algebraMap E TwoAdicClosure
  let F := (taylor a) ((scaledP K).map (Rat.castHom E))
  have hMap : F.map ι=(taylor (A:TwoAdicClosure)) (closureP K) := by
    dsimp only [F]
    rw [map_taylor,Polynomial.map_map,closureP,RingHom.ext_rat (ι.comp (Rat.castHom E)) closureRat]
    rfl
  have hEval : (aeval (x-(A:TwoAdicClosure))) F=0 := by
    rw [aeval_def,←eval_map,hMap,taylor_eval_sub]
    exact hx
  obtain ⟨q,hq⟩ := minpoly.dvd E (x-(A:TwoAdicClosure)) hEval
  refine ⟨q.map ι,?_⟩
  rw [←hMap,liftMinimal,←Polynomial.map_mul,←hq]
theorem integralCoefficients_has_lift {P : TwoAdicClosure[X]} (hP : IntegralCoefficients P) :
    ∃ Q : closureO[X], Q.map closureO.subtype=P := by
  apply (Polynomial.mem_lifts (f:=closureO.subtype) P).mp
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro i
  exact ⟨⟨P.coeff i,(mem_closureO _).mpr (hP i)⟩,rfl⟩
theorem integralCoefficients_of_lift (p : closureO[X]) :
    IntegralCoefficients (p.map closureO.subtype) := by
  intro i
  rw [coeff_map]
  exact integral_of_mem (p.coeff i)
theorem integralCoefficients_mul {P Q : TwoAdicClosure[X]}
    (hP : IntegralCoefficients P) (hQ : IntegralCoefficients Q) :
    IntegralCoefficients (P*Q) := by
  obtain ⟨p,rfl⟩ := integralCoefficients_has_lift hP
  obtain ⟨q,rfl⟩ := integralCoefficients_has_lift hQ
  rw [←Polynomial.map_mul]
  exact integralCoefficients_of_lift _
theorem integralCoefficients_taylor {P : TwoAdicClosure[X]} (hP : IntegralCoefficients P)
    (a : closureO) : IntegralCoefficients ((taylor (a:TwoAdicClosure)) P) := by
  obtain ⟨p,rfl⟩ := integralCoefficients_has_lift hP
  have hm := integralCoefficients_of_lift ((taylor a) p)
  rwa [map_taylor] at hm
private theorem monic_of_lift_map {G : closureO[X]} (hG : (G.map closureO.subtype).Monic) :
    G.Monic := by
  apply (ValuationSubring.subtype_injective closureO)
  change closureO.subtype G.leadingCoeff=closureO.subtype 1
  rw [map_one,←leadingCoeff_map_of_injective (ValuationSubring.subtype_injective closureO)]
  exact hG
theorem integralCoefficients_monic_quotient {P G Q : TwoAdicClosure[X]}
    (hP : IntegralCoefficients P) (hG : IntegralCoefficients G)
    (hm : G.Monic) (hPQ : P=G*Q) : IntegralCoefficients Q := by
  obtain ⟨p,hp⟩ := integralCoefficients_has_lift hP
  obtain ⟨g,hg⟩ := integralCoefficients_has_lift hG
  have hgm : g.Monic := monic_of_lift_map (hg.symm ▸ hm)
  have hq : (p /ₘ g).map closureO.subtype=Q := by
    rw [map_divByMonic closureO.subtype hgm,hp,hg,hPQ,mul_divByMonic_cancel_left _ hm]
  rw [←hq]
  exact integralCoefficients_of_lift _
private theorem monic_integral_of_roots {G : TwoAdicClosure[X]} (hm : G.Monic)
    (hV : ∀ y ∈ G.roots, 0 ≤ closureVal y) : IntegralCoefficients G := by
  rw [(IsAlgClosed.splits G).eq_prod_roots_of_monic hm]
  generalize G.roots=s at hV ⊢
  induction s using Multiset.induction_on with
  | empty =>
      simp only [Multiset.map_zero,Multiset.prod_zero]
      simpa only [Polynomial.map_one] using integralCoefficients_of_lift 1
  | cons a s ih =>
      rw [Multiset.map_cons,Multiset.prod_cons]
      apply integralCoefficients_mul _ (ih (fun y hy => hV y (Multiset.mem_cons_of_mem hy)))
      let ao : closureO := ⟨a,(mem_closureO _).mpr (hV a (Multiset.mem_cons_self a s))⟩
      have h := integralCoefficients_of_lift (X-C ao)
      rw [Polynomial.map_sub,map_X,map_C] at h
      exact h
theorem liftMinimal_integral (E : IntermediateField ℚ_[2] TwoAdicClosure)
    {z : TwoAdicClosure} (hz : z ≠ 0) (hv : 0 ≤ closureVal z) :
    IntegralCoefficients (liftMinimal E z) :=
  monic_integral_of_roots (liftMinimal_monic E z) (fun y hy => by
    rwa [liftMinimal_conjugate_val E hz hy])
private theorem val_multiset_neg_product (s : Multiset TwoAdicClosure) (q : ℚ)
    (h : ∀ y ∈ s, closureVal y=(q:WithTop ℚ)) :
    closureVal ((s.map (fun y => -y)).prod)=(((s.card:ℚ)*q:ℚ):WithTop ℚ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,closureVal.map_mul,closureVal.map_neg,
        h a (Multiset.mem_cons_self a s),ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)),
        Multiset.card_cons,Nat.cast_add,Nat.cast_one,←WithTop.coe_add,WithTop.coe_inj]
      ring
theorem liftMinimal_const_val (E : IntermediateField ℚ_[2] TwoAdicClosure)
    {z : TwoAdicClosure} (hz : z ≠ 0) {q : ℚ} (hq : closureVal z=(q:WithTop ℚ)) :
    closureVal ((liftMinimal E z).coeff 0) =
      (((liftMinimal E z).natDegree:ℚ)*q:ℚ) := by
  let G := liftMinimal E z
  have hV := val_multiset_neg_product G.roots q (fun y hy => (liftMinimal_conjugate_val E hz hy).trans hq)
  have hs := IsAlgClosed.splits G
  have hm := liftMinimal_monic E z
  change closureVal (G.coeff 0)=_
  rw [coeff_zero_eq_eval_zero,hs.eval_eq_prod_roots,show G.leadingCoeff=1 from hm,one_mul]
  simp only [zero_sub] at *
  rw [hV,splits_iff_card_roots.mp hs]
end H1.Nonendpoint
end
end

/- Source module: H1NPFinish. -/
section
noncomputable section
namespace H1.Nonendpoint
open Polynomial Finset H1.NegFinite H1.EndpointDisks
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private theorem unit_at_positive_argument {Q : TwoAdicClosure[X]} (hQ : IntegralCoefficients Q)
    {z : TwoAdicClosure} {q : ℚ} (hz : closureVal z=(q:WithTop ℚ))
    (hp : 0 < q) (hc : closureVal (Q.coeff 0)=0) : closureVal (Q.eval z)=0 := by
  rw [eval_eq_sum_range,←sum_erase_add _ _ (show 0∈range (Q.natDegree+1) by simp)]
  have hC : closureVal (Q.coeff 0 * z^0)=0 := by simpa only [pow_zero,mul_one] using hc
  have hS : 0 < closureVal (∑ i ∈ (range (Q.natDegree+1)).erase 0, Q.coeff i * z^i) := by
    apply closureVal.map_lt_sum' (show (0:WithTop ℚ) < ⊤ by
      rw [←WithTop.coe_zero]; exact WithTop.coe_lt_top _)
    intro i hi
    have hi0 : 0 < i := Nat.pos_of_ne_zero (mem_erase.mp hi).1
    rw [closureVal.map_mul,closureVal.map_pow,hz,←WithTop.coe_nsmul,nsmul_eq_mul]
    have hQp : (0:ℚ) < (i:ℚ)*q := mul_pos (by exact_mod_cast hi0) hp
    exact (WithTop.coe_pos.mpr hQp).trans_le
      (by simpa only [zero_add] using add_le_add (hQ i) (le_refl ((((i:ℚ)*q):ℚ):WithTop ℚ)))
  rw [closureVal.map_add_eq_of_lt_right (hC.symm ▸ hS),hC]
theorem local_minimal_unit_cofactor {P Q : TwoAdicClosure[X]} {h : ℕ}
    (hP : LocalShape P h) (E : IntermediateField ℚ_[2] TwoAdicClosure) (hE : IntegerValued E)
    (z : TwoAdicClosure) (hz : z ≠ 0) {q : ℚ} (hv : closureVal z=(q:WithTop ℚ))
    (hp : 0 < q) (hr : P.eval z=0) (hPQ : P=liftMinimal E z*Q) :
    IntegralCoefficients Q ∧ closureVal (Q.eval z)=0 := by
  let G := liftMinimal E z
  have hMonic : G.Monic := liftMinimal_monic E z
  have hiG : IntegralCoefficients G := liftMinimal_integral E hz
    (by rw [hv]; exact (WithTop.coe_pos.mpr hp).le)
  have hiQ := integralCoefficients_monic_quotient hP.integral hiG hMonic hPQ
  obtain ⟨hQeq,hCount⟩ := positive_root_local_count hP z hv hp hr
  have hP0 : P ≠ 0 := by
    intro hn
    have hc := hP.const_exact
    rw [hn,coeff_zero,closureVal.map_zero,←WithTop.coe_one] at hc
    exact WithTop.coe_ne_top hc.symm
  have hGQ : G*Q ≠ 0 := by rwa [←hPQ]
  have hGC : G.roots.countP (fun y => closureVal y=closureVal z)=G.natDegree := by
    rw [Multiset.countP_eq_card.mpr (fun y hy => liftMinimal_conjugate_val E hz hy),
      splits_iff_card_roots.mp (IsAlgClosed.splits G)]
  rw [hPQ,roots_mul hGQ,Multiset.countP_add,hGC] at hCount
  have hDle : G.natDegree ≤ h := by omega
  have hConst := liftMinimal_const_val E hz hv
  change closureVal (G.coeff 0)=_ at hConst
  have hDe : 0 < G.natDegree := by
    dsimp only [G]
    rw [liftMinimal,natDegree_map_eq_of_injective (algebraMap E TwoAdicClosure).injective]
    have hi : IsIntegral ℚ_[2] z :=
      (AlgebraicClosure.isAlgebraic ℚ_[2]).isAlgebraic z |>.isIntegral
    exact minpoly.natDegree_pos (IsIntegral.tower_top (A:=E) hi)
  have hConst' : 1 ≤ closureVal (G.coeff 0) := by
    apply integer_valuation_pos_at_least_one hE (liftMinimal_coeff_mem E z 0)
    rw [hConst]
    exact WithTop.coe_pos.mpr (mul_pos (by exact_mod_cast hDe) hp)
  have hCD : G.natDegree = h := by
    have hL : (1:ℚ) ≤ (G.natDegree:ℚ)*q := by
      rw [hConst,←WithTop.coe_one,WithTop.coe_le_coe] at hConst'
      exact hConst'
    have hHR : (0:ℚ) < h := by exact_mod_cast hP.hpos
    have hMul : (h:ℚ)*q=1 := by rw [hQeq,mul_one_div_cancel hHR.ne']
    have hDg : h ≤ G.natDegree := by
      by_contra! hn
      have hlt : (G.natDegree:ℚ) < h := by exact_mod_cast hn
      have hc := mul_lt_mul_of_pos_right hlt hp
      rw [hMul] at hc
      exact (not_lt_of_ge hL) hc
    exact le_antisymm hDle hDg
  have hG0 : closureVal (G.coeff 0)=1 := by
    have hHR : (0:ℚ) < h := by exact_mod_cast hP.hpos
    change closureVal (G.coeff 0)=(((G.natDegree:ℚ)*q:ℚ):WithTop ℚ) at hConst
    rw [hConst,hCD,hQeq,mul_one_div_cancel hHR.ne',WithTop.coe_one]
  have hc := hP.const_exact
  rw [hPQ,mul_coeff_zero,closureVal.map_mul,hG0] at hc
  have hc' : 1+closureVal (Q.coeff 0)=1+0 := by simpa only [add_zero] using hc
  have hQ0 : closureVal (Q.coeff 0)=0 :=
    WithTop.add_left_cancel (show (1:WithTop ℚ) ≠ ⊤ by
      rw [←WithTop.coe_one]; exact WithTop.coe_ne_top) hc'
  exact ⟨hiQ,unit_at_positive_argument hiQ hv hp hQ0⟩
private theorem dyadic_odd_part (n : ℕ) (hn : n ≠ 0) :
    ∃ d : ℕ, n=2^(padicValNat 2 n)*d ∧ Odd d := by
  let a := padicValNat 2 n
  let d := n/2^a
  have hd : n=2^a*d := (Nat.mul_div_cancel' (pow_padicValNat_dvd (p:=2) (n:=n))).symm
  refine ⟨d,hd,Nat.not_even_iff_odd.mp ?_⟩
  intro he
  have hD : 2∣d := even_iff_two_dvd.mp he
  have hh : 2^(a+1)∣n := by
    obtain ⟨b,hb⟩ := hD
    rw [hd,hb,pow_succ,←mul_assoc]
    exact dvd_mul_right _ b
  exact pow_succ_padicValNat_not_dvd hn hh
private theorem untaylor_factor {M : ℕ} (A : TwoAdicClosure) (P Q : TwoAdicClosure[X])
    (h : (taylor A) (closureP M)=P*Q) :
    closureP M=(taylor (-A)) P * (taylor (-A)) Q := by
  have hh := congrArg (taylor (-A)) h
  rwa [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul] at hh
private theorem untaylor_eval (A x : TwoAdicClosure) (Q : TwoAdicClosure[X]) :
    ((taylor (-A)) Q).eval x=Q.eval (x-A) := by
  simpa only [sub_neg_eq_add,sub_add_cancel] using taylor_eval_sub (-A) Q (x-A)
theorem nonendpoint_unequal_no_common {M N : ℕ} (hM : 4 ≤ M) (hN : 4 ≤ N)
    (heM : Even M) (heN : Even N) (hMN : padicValNat 2 M < padicValNat 2 N)
    (x : closureO) (hx0 : red x ≠ 0) (hx1 : red x ≠ 1)
    (hxM : (closureP M).eval (x:TwoAdicClosure)=0)
    (hxN : (closureP N).eval (x:TwoAdicClosure)=0) : False := by
  let t := padicValNat 2 N
  have hV2M : 0 < padicValNat 2 M := by
    apply (padicValNat_dvd_iff_le (p:=2) (n:=1) (show M ≠ 0 by omega)).mp
    simpa only [pow_one] using even_iff_two_dvd.mp heM
  have ht : 2 ≤ t := by dsimp only [t]; omega
  obtain ⟨d,hNrep,hd⟩ := dyadic_odd_part N (by omega)
  have hDpos : 0 < d := hd.pos
  change N=2^t*d at hNrep
  by_cases hD1 : d=1
  · rw [hNrep,hD1,mul_one] at hxN
    exact pure_nonendpoint_no_root t ht x hx0 hx1 hxN
  have hd1 : 1 < d := by omega
  have hxN' : (closureP (2^t*d)).eval (x:TwoAdicClosure)=0 := hNrep ▸ hxN
  obtain ⟨A,E,hAE,hA,hE⟩ := exists_integral_lift_field x
    (nonpure_residue_algebraic t d (by omega) hd hd1 x hxN')
  obtain ⟨h,hShape⟩ := nonpure_local_shape t d ht hd hd1 x A hA hx0 hx1 hxN' E hE hAE
  rw [←hNrep] at hShape
  let z := (x:TwoAdicClosure)-(A:TwoAdicClosure)
  have zpos : 0 < closureVal z := by
    apply (red_eq_zero_iff_val_pos (x-A)).mp
    rw [map_sub,hA,sub_self]
  have hz : z ≠ 0 := by
    intro hZ
    have h := hShape.const_exact
    rw [taylor_coeff_zero] at h
    have ha : (x:TwoAdicClosure)=(A:TwoAdicClosure) := sub_eq_zero.mp hZ
    rw [←ha,hxN,closureVal.map_zero,←WithTop.coe_one] at h
    exact WithTop.coe_ne_top h.symm
  obtain ⟨q,hq⟩ := WithTop.ne_top_iff_exists.mp (closureVal.ne_top_iff.mpr hz)
  have hqpos : 0 < q := WithTop.coe_pos.mp (hq.symm ▸ zpos)
  let G := liftMinimal E z
  obtain ⟨QM,hQM⟩ := taylor_liftMinimal_dvd E A hAE (x:TwoAdicClosure) M hxM
  obtain ⟨QN,hQN⟩ := taylor_liftMinimal_dvd E A hAE (x:TwoAdicClosure) N hxN
  have hR : ((taylor (A:TwoAdicClosure)) (closureP N)).eval z=0 := by
    rw [taylor_eval_sub]
    exact hxN
  have hQMInt : IntegralCoefficients QM :=
    integralCoefficients_monic_quotient (taylor_integral A M)
      (liftMinimal_integral E hz zpos.le) (liftMinimal_monic E z) hQM
  obtain ⟨hQNInt,hQNUnit⟩ := local_minimal_unit_cofactor hShape E hE z hz hq.symm hqpos hR hQN
  have hXv := (red_ne_zero_iff_val_zero x).mp hx0
  have hQM' := integralCoefficients_taylor hQMInt (-A)
  have hQN' := integralCoefficients_taylor hQNInt (-A)
  have hQNu : closureVal (((taylor (-(A:TwoAdicClosure))) QN).eval (x:TwoAdicClosure))=0 := by
    rw [untaylor_eval]
    exact hQNUnit
  exact sign_excludes_smaller_scale hM hN heM heN hMN (x:TwoAdicClosure) hXv hxM hxN
    ((taylor (-(A:TwoAdicClosure))) G) ((taylor (-(A:TwoAdicClosure))) QM)
    ((taylor (-(A:TwoAdicClosure))) QN) (untaylor_factor _ _ _ hQM) (untaylor_factor _ _ _ hQN)
    hQM' hQN' hQNu
end H1.Nonendpoint
end
end

/- Source module: H1NPSplice. -/
section
noncomputable section
namespace H1.Nonendpoint
open Polynomial H1.NegFinite H1.EndpointDisks
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
theorem centered_common_unequal_only_endpoints {M N : ℕ} (hM : 4 ≤ M) (hN : 4 ≤ N)
    (heM : Even M) (heN : Even N) (hMN : padicValNat 2 M ≠ padicValNat 2 N)
    (x : TwoAdicClosure)
    (hxM : (rationalP M).eval₂ closureRat x=0) (hxN : (rationalP N).eval₂ closureRat x=0) :
    x=0 ∨ x=1 := by
  have hDistinct : M ≠ N := fun h => hMN (congrArg (padicValNat 2) h)
  by_cases hneg : closureVal x < 0
  · exfalso
    rcases lt_or_gt_of_ne hDistinct with hlt|hgt
    · exact no_common_negative_even_under_ratio (by omega) hlt heM heN
        (fun h _ => (hMN h).elim) x hneg hxM hxN
    · exact no_common_negative_even_under_ratio (by omega) hgt heN heM
        (fun h _ => (hMN h.symm).elim) x hneg hxN hxM
  let xO : closureO := ⟨x,(mem_closureO x).mpr (not_lt.mp hneg)⟩
  by_cases h0 : red xO=0
  · exact centered_common_endpoint_disks hM hN heM heN hDistinct x
      (Or.inl ((red_eq_zero_iff_val_pos xO).mp h0)) hxM hxN
  by_cases h1 : red xO=1
  · have hOne : 0 < closureVal (1-x) := by
      apply (red_eq_zero_iff_val_pos (1-xO)).mp
      rw [map_sub,map_one,h1,sub_self]
    exact centered_common_endpoint_disks hM hN heM heN hDistinct x (Or.inr hOne) hxM hxN
  have hMM : (closureP M).eval x=0 := by simp [closureP,scaledP,eval_map,hxM]
  have hNN : (closureP N).eval x=0 := by simp [closureP,scaledP,eval_map,hxN]
  exfalso
  rcases lt_or_gt_of_ne hMN with hlt|hgt
  · exact nonendpoint_unequal_no_common hM hN heM heN hlt xO h0 h1 hMM hNN
  · exact nonendpoint_unequal_no_common hN hM heN heM hgt xO h0 h1 hNN hMM
end H1.Nonendpoint
end
end

/- Source module: H1CenterSign. -/
section
namespace H1.Center
open Polynomial
open scoped Real Nat BigOperators
theorem at_zero_sign {k : ℕ} (hk : k ≠ 0) :
    0 < (-1 : ℝ) ^ (k+1) * (_root_.bernoulli (2*k) : ℝ) := by
  have hp := hasSum_zeta_nat hk
  have hz : 0 < ∑' n : ℕ, 1 / (n : ℝ) ^ (2*k) :=
    hp.summable.tsum_pos (fun _ => by positivity) 1 (by norm_num)
  rw [hp.tsum_eq] at hz
  have hc : (0 : ℝ) <
      (2 : ℝ) ^ (2*k-1) * π ^ (2*k) / ((2*k)! : ℝ) := by positivity
  have hh : (0 : ℝ) < ((-1 : ℝ) ^ (k+1) * (_root_.bernoulli (2*k) : ℝ)) *
      ((2 : ℝ) ^ (2*k-1) * π ^ (2*k) / ((2*k)! : ℝ)) := by
    convert hz using 1
    ring
  exact pos_of_mul_pos_left hh hc.le
theorem at_half_odd (k : ℕ) :
    (Polynomial.bernoulli (2*k+1)).eval ((2:ℚ)⁻¹) = 0 := by
  have h := Polynomial.bernoulli_eval_one_sub (2*k+1) ((2:ℚ)⁻¹)
  have he : (1 : ℚ) - 2⁻¹ = 2⁻¹ := by norm_num
  rw [he, (show Odd (2*k+1) from ⟨k, by omega⟩).neg_one_pow] at h
  linarith
private theorem cast_eval_half (n : ℕ) :
    (((Polynomial.bernoulli n).eval ((2:ℚ)⁻¹) : ℚ) : ℝ) = bernoulliFun n ((2:ℝ)⁻¹) := by
  rw [bernoulliFun]
  have h := Polynomial.eval_map_apply (f := algebraMap ℚ ℝ)
      (p := Polynomial.bernoulli n) (x := ((2:ℚ)⁻¹))
  simpa only [eq_ratCast, Rat.cast_inv, Rat.cast_ofNat] using h.symm
theorem at_half_even_sign (k : ℕ) :
    0 < (-1 : ℝ)^k * (((Polynomial.bernoulli (2*k)).eval ((2:ℚ)⁻¹) : ℚ) : ℝ) := by
  rw [cast_eval_half]
  obtain rfl | hk := eq_or_ne k 0
  · norm_num [bernoulliFun_eval_half]
  have hp : (4 : ℝ) ≤ (2 : ℝ) ^ (2*k) := by
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 2 ≤ 2*k by omega)
    norm_num at h ⊢
    exact h
  have hn : (0 : ℝ) < 1 - 2 / (2 : ℝ) ^ (2*k) := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2*k))).2
    linarith
  rw [bernoulliFun_eval_half]
  have h := at_zero_sign hk
  calc
    0 < ((-1 : ℝ)^(k+1) * (_root_.bernoulli (2*k) : ℝ)) *
        (1 - 2 / (2 : ℝ)^(2*k)) := mul_pos h hn
    _ = _ := by rw [pow_succ]; ring
end H1.Center
end

/- Source module: H1RealFourier. -/
section
namespace H1.RealRoots
open scoped Real Nat BigOperators
open Set
noncomputable def centered (n : ℕ) (x : ℝ) : ℝ :=
  bernoulliFun n x - (_root_.bernoulli n : ℝ)
noncomputable def loss (x : ℝ) : ℝ := 1 - Real.cos (2 * π * x)
private noncomputable def term (k : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  (1 - Real.cos (2 * π * j * x)) / (j : ℝ) ^ (2*k)
noncomputable def fourier (k : ℕ) (x : ℝ) : ℝ := ∑' j, term k x j
noncomputable def scale (k : ℕ) : ℝ := (2*π)^(2*k) / 2 / ((2*k)! : ℝ)
theorem scale_pos (k : ℕ) : 0 < scale k := by
  unfold scale
  positivity
private theorem hasSum_fourier {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (term k x) (((-1 : ℝ)^k) * scale k * centered (2*k) x) := by
  have h0 := hasSum_one_div_nat_pow_mul_cos hk (x := 0) (by simp)
  have ht := hasSum_one_div_nat_pow_mul_cos hk hx
  change HasSum _ (((-1 : ℝ)^(k+1)) * (2*π)^(2*k) / 2 / ((2*k)! : ℝ) *
    bernoulliFun (2*k) 0) at h0
  change HasSum _ (((-1 : ℝ)^(k+1)) * (2*π)^(2*k) / 2 / ((2*k)! : ℝ) *
    bernoulliFun (2*k) x) at ht
  have hterm : term k x = fun j : ℕ =>
      1 / (j : ℝ)^(2*k) * Real.cos (2*π*j*0) -
        1 / (j : ℝ)^(2*k) * Real.cos (2*π*j*x) := by
    funext j
    simp only [term, mul_zero, Real.cos_zero, mul_one]
    ring
  have hval :
      (-1 : ℝ)^k * scale k * centered (2*k) x =
        (-1 : ℝ)^(k+1) * (2*π)^(2*k)/2/((2*k)! : ℝ) * bernoulliFun (2*k) 0 -
        (-1 : ℝ)^(k+1) * (2*π)^(2*k)/2/((2*k)! : ℝ) * bernoulliFun (2*k) x := by
    rw [bernoulliFun_eval_zero, pow_succ]
    unfold scale centered
    ring
  rw [hterm, hval]
  exact h0.sub ht
theorem fourier_eq {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    fourier k x = (-1 : ℝ)^k * scale k * centered (2*k) x :=
  (hasSum_fourier hk hx).tsum_eq
theorem loss_pos {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) : 0 < loss x := by
  have ha : 0 < 2 * π * x := by positivity
  have hb : 2 * π * x < 2 * π := by nlinarith [Real.pi_pos]
  have hc : -(2 * π) < 2 * π * x := by nlinarith [Real.pi_pos]
  have hn : Real.cos (2 * π * x) ≠ 1 := by
    intro he
    exact ha.ne' ((Real.cos_eq_one_iff_of_lt_of_lt hc hb).mp he)
  exact sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) hn)
theorem loss_le_fourier {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    loss x ≤ fourier k x := by
  have hs := (hasSum_fourier hk hx).summable
  have h := hs.le_tsum 1 (fun j _ => div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity))
  simpa [term, loss, fourier] using h
theorem no_root_between {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    centered (2*k) x ≠ 0 := by
  intro h
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hx₀.le,hx₁.le⟩
  have hp := (loss_pos hx₀ hx₁).trans_le (loss_le_fourier hk hx)
  rw [fourier_eq hk hx, h, mul_zero] at hp
  exact (lt_irrefl 0) hp
private theorem sine_multiple_bound (v : ℝ) (j : ℕ) :
    |Real.sin ((j : ℝ)*v)| ≤ (j : ℝ) * |Real.sin v| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    calc
      _ ≤ |Real.sin ((j : ℝ)*v) * Real.cos v| +
          |Real.cos ((j : ℝ)*v) * Real.sin v| := abs_add_le _ _
      _ ≤ |Real.sin ((j : ℝ)*v)| * 1 + 1 * |Real.sin v| := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
      _ ≤ _ := by nlinarith
private theorem loss_multiple_bound (x : ℝ) (j : ℕ) :
    1 - Real.cos (2 * π * j * x) ≤ (j : ℝ)^2 * loss x := by
  have h := sine_multiple_bound (π*x) j
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  unfold loss
  have ha : 2 * π * j * x = 2 * ((j : ℝ) * (π*x)) := by ring
  have hb : 2 * π * x = 2 * (π*x) := by ring
  rw [ha, hb, Real.cos_two_mul, Real.cos_two_mul]
  have h₁ := Real.sin_sq_add_cos_sq ((j : ℝ) * (π*x))
  have h₂ := Real.sin_sq_add_cos_sq (π*x)
  nlinarith [mul_nonneg (sq_nonneg (j : ℝ)) (sq_nonneg (Real.sin (π*x))),
    congrArg (fun z : ℝ => (j : ℝ)^2 * z) h₂]
theorem fourier_le_three_loss {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    fourier k x ≤ 3 * loss x := by
  have hX : 0 ≤ loss x := sub_nonneg.mpr (Real.cos_le_one _)
  have htwo := hasSum_zeta_two.mul_left (loss x)
  have hsum := (hasSum_fourier (by omega : k ≠ 0) hx).summable
  have hcomp (j : ℕ) : term k x j ≤ loss x * (1 / (j : ℝ)^2) := by
    obtain rfl | hj := eq_or_ne j 0
    · simp [term, show 2*k ≠ 0 by omega]
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    have hp : (0 : ℝ) < j := by linarith
    unfold term
    calc
      _ ≤ (j : ℝ)^2 * loss x / (j : ℝ)^(2*k) :=
        div_le_div_of_nonneg_right (loss_multiple_bound x j) (by positivity)
      _ ≤ (j : ℝ)^2 * loss x / (j : ℝ)^4 := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hj' (by omega))
      _ = _ := by field_simp
  have hu := hsum.tsum_le_tsum hcomp htwo.summable
  change fourier k x ≤ _ at hu
  rw [htwo.tsum_eq] at hu
  refine hu.trans ?_
  have hpi : π ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four _
  have hconst : π ^ 2 / 6 ≤ 3 := by linarith
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hconst hX
end H1.RealRoots
end

/- Source module: H1L2Coefficients. -/
section
namespace H1.Ratio12
open scoped Real Nat BigOperators
open Set Polynomial
private theorem zeta_le_fourth {k : ℕ} (hk : 2 ≤ k) :
    (∑' j : ℕ, 1/(j:ℝ)^(2*k)) ≤ π^4/90 := by
  have hn : k ≠ 0 := by omega
  have h := hasSum_zeta_nat hn
  have hu := hasSum_zeta_four
  rw [← hu.tsum_eq]
  apply h.summable.tsum_le_tsum _ hu.summable
  intro j
  obtain rfl | hj := eq_or_ne j 0
  · simp [show 2*k ≠ 0 by omega]
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have hpos : (0:ℝ) < j := by linarith
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ hj' (by omega))
theorem bernoulli_abs_bound {k : ℕ} (hk : 2 ≤ k) :
    |(_root_.bernoulli (2*k) : ℝ)| ≤ (((2*k)! : ℕ) : ℝ) / (720 * (4:ℝ)^(2*k-4)) := by
  let A : ℝ := 2*π
  let F : ℝ := ((2*k)! : ℕ)
  let D := 2*k-4
  let b : ℝ := _root_.bernoulli (2*k)
  have hA : (4:ℝ) ≤ A := by dsimp [A]; linarith [Real.two_le_pi]
  have hA' : 0 < A := by linarith
  have hF : 0 < F := by dsimp [F]; positivity
  have hscale := H1.RealRoots.scale_pos k
  have h0 := hasSum_one_div_nat_pow_mul_cos (by omega : k ≠ 0)
    (x:=0) (left_mem_Icc.mpr (show (0:ℝ)≤1 by norm_num))
  have hzero : HasSum (fun j : ℕ => 1/(j:ℝ)^(2*k))
      ((-1:ℝ)^(k+1) * H1.RealRoots.scale k * b) := by
    change HasSum _ ((-1:ℝ)^(k+1) * (2*π)^(2*k)/2/((2*k)!:ℝ) *
      bernoulliFun (2*k) 0) at h0
    rw [bernoulliFun_eval_zero] at h0
    simpa [H1.RealRoots.scale,b,mul_assoc,div_eq_mul_inv] using h0
  have hpos : 0 ≤ (∑' j : ℕ, 1/(j:ℝ)^(2*k)) :=
    tsum_nonneg (fun _ => by positivity)
  have hnorm : |b| * H1.RealRoots.scale k ≤ π^4/90 := calc
    _ = |(-1:ℝ)^(k+1) * H1.RealRoots.scale k * b| := by
      rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos hscale]
      ring
    _ = (∑' j : ℕ, 1/(j:ℝ)^(2*k)) := by rw [← hzero.tsum_eq,abs_of_nonneg hpos]
    _ ≤ _ := zeta_le_fourth hk
  change |b| ≤ F / (720 * (4:ℝ)^D)
  have hd : 2*k=4+D := by dsimp [D]; omega
  calc
    _ ≤ (π^4/90) / H1.RealRoots.scale k := (le_div_iff₀ hscale).2 hnorm
    _ = F / (720 * A^D) := by
      change (π^4/90) / (A^(2*k) / 2 / F) = F / (720 * A^D)
      have he : A^(2*k) = (2*π)^4 * A^D := by rw [hd,pow_add]
      rw [he]
      field_simp [Real.pi_ne_zero]
      ring
    _ ≤ _ := div_le_div_of_nonneg_left hF.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hA _) (by norm_num))
theorem midpoint_abs_bound {j : ℕ} (hj : 4 ≤ j) :
    |bernoulliFun j (2:ℝ)⁻¹| ≤ (((j)! : ℕ) : ℝ) / (720 * (4:ℝ)^(j-4)) := by
  rcases Nat.even_or_odd j with he|ho
  · obtain ⟨k,hk⟩ := he
    have he' : j=2*k := by omega
    have hkk : 2≤k := by omega
    rw [he',bernoulliFun_eval_half,abs_mul]
    have hp : (2:ℝ) ≤ (2:ℝ)^(2*k) := by
      have h := pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num)
        (show 1≤2*k by omega)
      simpa using h
    have hq : 0 ≤ (2:ℝ)/(2:ℝ)^(2*k) := by positivity
    have hr : (2:ℝ)/(2:ℝ)^(2*k) ≤ 1 := (div_le_one (by positivity)).2 hp
    have hf : |2/(2:ℝ)^(2*k)-1| ≤ 1 :=
      abs_le.mpr ⟨by linarith,by linarith⟩
    calc
      _ ≤ 1*|(_root_.bernoulli (2*k):ℝ)| :=
        mul_le_mul_of_nonneg_right hf (abs_nonneg _)
      _ ≤ _ := by simpa using bernoulli_abs_bound hkk
  · obtain ⟨k,rfl⟩ := ho
    rw [bernoulliFun_eval_half_eq_zero,abs_zero]
    positivity
theorem midpoint_abs_two : |bernoulliFun 2 (2:ℝ)⁻¹| = 1/12 := by
  norm_num [bernoulliFun_two]
theorem center_coefficient_bound {M j : ℕ} (hj : 4 ≤ j) :
    (M.choose j : ℝ) * |bernoulliFun j (2:ℝ)⁻¹| ≤
      (M:ℝ)^j / (720 * (4:ℝ)^(j-4)) := by
  have hD : M.choose j * (j)! ≤ M^j := by
    rw [Nat.mul_comm (M.choose j), ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have hD' : (M.choose j : ℝ) * (((j)! : ℕ) : ℝ) ≤ (M:ℝ)^j := by exact_mod_cast hD
  calc
    _ ≤ (M.choose j : ℝ) * ((((j)! : ℕ) : ℝ) / (720 * (4:ℝ)^(j-4))) :=
      mul_le_mul_of_nonneg_left (midpoint_abs_bound hj) (by positivity)
    _ ≤ _ := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hD' (by positivity)
end H1.Ratio12
end

/- Source module: H1L2RootRadius. -/
section
namespace H1.Ratio12
open Polynomial
open scoped Real Nat BigOperators
private theorem hasse_bernoulli (n j : ℕ) :
    hasseDeriv j (Polynomial.bernoulli n) =
      C (n.choose j : ℚ) * Polynomial.bernoulli (n-j) := by
  ext i
  rw [hasseDeriv_coeff, coeff_C_mul, coeff_bernoulli, coeff_bernoulli]
  by_cases h : i+j ≤ n
  · have hi : i ≤ n-j := by omega
    rw [if_pos h, if_pos hi, show n-(i+j) = n-j-i by omega]
    have hc := Nat.choose_mul (n := n) (k := i+j) (s := j) (by omega)
    rw [Nat.add_sub_cancel] at hc
    have hc' : (n.choose (i+j) : ℚ) * ((i+j).choose j : ℚ) =
        (n.choose j : ℚ) * ((n-j).choose i : ℚ) := by exact_mod_cast hc
    calc
      _ = (n.choose (i+j) : ℚ) * ((i+j).choose j : ℚ) * _root_.bernoulli (n-j-i) := by ring
      _ = _ := by rw [hc']; ring
  · rw [if_neg h]
    rw [mul_zero]
    by_cases hj : j ≤ n
    · rw [if_neg (by omega), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
private theorem center_eval_expand (n : ℕ) (z : ℂ) :
    (Polynomial.bernoulli n).eval₂ (algebraMap ℚ ℂ) (z + (((2:ℚ)⁻¹ : ℚ) : ℂ)) =
      ∑ j ∈ Finset.range (n+1),
        (((n.choose j : ℚ) * (Polynomial.bernoulli (n-j)).eval (2:ℚ)⁻¹ : ℚ) : ℂ) * z^j := by
  have hd : (Polynomial.bernoulli n).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_bernoulli, if_neg (by omega)]
  have hp : (taylor ((2:ℚ)⁻¹) (Polynomial.bernoulli n)).natDegree < n+1 := by
    rw [natDegree_taylor]
    omega
  have h := congrArg (fun p : ℚ[X] => p.eval₂ (algebraMap ℚ ℂ) z)
    ((taylor ((2:ℚ)⁻¹) (Polynomial.bernoulli n)).as_sum_range' (n+1) hp)
  simp only [taylor_coeff, hasse_bernoulli, eval_mul, eval_C] at h
  simpa only [taylor_apply, eval₂_comp, eval₂_add, eval₂_X, eval₂_C, eval₂_finsetSum,
    eval₂_monomial, eq_ratCast] using h
private noncomputable def midpoint (j : ℕ) : ℚ :=
  (Polynomial.bernoulli j).eval (2:ℚ)⁻¹
private theorem cast_midpoint (j : ℕ) :
    (midpoint j : ℝ) = bernoulliFun j (2:ℝ)⁻¹ := by
  rw [bernoulliFun]
  have h := Polynomial.eval_map_apply (f := algebraMap ℚ ℝ)
      (p := Polynomial.bernoulli j) (x := ((2:ℚ)⁻¹))
  simpa only [midpoint,eq_ratCast,Rat.cast_inv,Rat.cast_ofNat] using h.symm
private noncomputable def normalizedTerm (M : ℕ) (u : ℂ) (j : ℕ) : ℂ :=
  (((M.choose j : ℚ)*midpoint j : ℚ) : ℂ) / u^j
private theorem expansion_normalized (M : ℕ) {u : ℂ} (hu : u ≠ 0) :
    (Polynomial.bernoulli M).eval₂ (algebraMap ℚ ℂ) (u + (((2:ℚ)⁻¹:ℚ):ℂ)) =
      u^M * ∑ j ∈ Finset.range (M+1), normalizedTerm M u j := by
  rw [center_eval_expand, Finset.mul_sum]
  let f : ℕ → ℂ := fun j =>
    (((M.choose j : ℚ)*midpoint (M-j) : ℚ) : ℂ)*u^j
  change (∑ j ∈ Finset.range (M+1), f j) =
    ∑ j ∈ Finset.range (M+1), u^M * normalizedTerm M u j
  rw [← Finset.sum_range_reflect f (M+1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j≤M := Finset.mem_range_succ_iff.mp hj
  have he : M+1-1-j=M-j := by omega
  have hM : M = M-j+j := by omega
  unfold f normalizedTerm
  rw [he,Nat.sub_sub_self hj',Nat.choose_symm hj']
  rw [show u^M = u^(M-j)*u^j by rw [← pow_add, ← hM]]
  field_simp [pow_ne_zero j hu]
private theorem norm_term (M : ℕ) (u : ℂ) (j : ℕ) :
    ‖normalizedTerm M u j‖ =
      (M.choose j : ℝ) * |bernoulliFun j (2:ℝ)⁻¹| / ‖u‖^j := by
  rw [normalizedTerm,norm_div,norm_pow,Complex.norm_ratCast,Rat.cast_mul,Rat.cast_natCast,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (M.choose j : ℝ)),cast_midpoint]
private theorem ratio_pow_bound {M j : ℕ} {r : ℝ} (hr : 0 < r)
    (hrM : (M:ℝ)/3 ≤ r) (hj : 4 ≤ j) :
    ((M:ℝ)^j / (720*(4:ℝ)^(j-4))) / r^j ≤ (9/80:ℝ)*(3/4)^(j-4) := by
  have hdiv : (M:ℝ)/r ≤ 3 := (div_le_iff₀ hr).2 (by linarith)
  have hp : ((M:ℝ)/r)^j ≤ (3:ℝ)^j := pow_le_pow_left₀ (by positivity) hdiv _
  calc
    _ = ((M:ℝ)/r)^j / (720*(4:ℝ)^(j-4)) := by rw [div_pow]; ring
    _ ≤ (3:ℝ)^j / (720*(4:ℝ)^(j-4)) := div_le_div_of_nonneg_right hp (by positivity)
    _ = _ := by
      have he : (3:ℝ)^j = 81 * (3:ℝ)^(j-4) := by
        conv_lhs => rw [show j=4+(j-4) by omega]
        rw [pow_add]
        norm_num
      rw [he,div_pow]
      ring
private theorem bound_two (M : ℕ) (u : ℂ) (hr : 0 < ‖u‖) (hrM : (M:ℝ)/3 ≤ ‖u‖) :
    ‖normalizedTerm M u 2‖ ≤ 3/8 := by
  rw [norm_term,midpoint_abs_two]
  have hD : M.choose 2 * 2 ≤ M^2 := by
    have h := Nat.descFactorial_le_pow M 2
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    norm_num at h
    omega
  have hM : (M.choose 2:ℝ) * 2 ≤ (M:ℝ)^2 := by exact_mod_cast hD
  have hdiv : (M:ℝ)/‖u‖ ≤ 3 := (div_le_iff₀ hr).2 (by linarith)
  have hp := pow_le_pow_left₀ (show 0 ≤ (M:ℝ)/‖u‖ by positivity) hdiv 2
  rw [div_pow, div_le_iff₀ (by positivity : 0 < ‖u‖^2)] at hp
  apply (div_le_iff₀ (by positivity : 0 < ‖u‖^2)).2
  linarith
private theorem bound_constant {k : ℕ} (hk : 2 ≤ k) (u : ℂ)
    (hr : 0 < ‖u‖) (hrM : ((2*k:ℕ):ℝ)/3 ≤ ‖u‖) :
    ‖((_root_.bernoulli (2*k):ℚ):ℂ) / u^(2*k)‖ ≤ 9/80 := by
  rw [norm_div,norm_pow,Complex.norm_ratCast]
  have hF : ((2*k)!:ℝ) ≤ (((2*k:ℕ):ℝ))^(2*k) := by
    exact_mod_cast Nat.factorial_le_pow (2*k)
  calc
    _ ≤ ((((2*k:ℕ):ℝ))^(2*k) / (720*(4:ℝ)^(2*k-4))) / ‖u‖^(2*k) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (bernoulli_abs_bound hk).trans (div_le_div_of_nonneg_right hF (by positivity))
    _ ≤ (9/80:ℝ)*(3/4)^(2*k-4) := ratio_pow_bound hr hrM (by omega)
    _ ≤ _ := by
      have h : (3/4:ℝ)^(2*k-4) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      simpa using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 9/80)
private theorem tail_sum_bound (N : ℕ) :
    (∑ i ∈ Finset.range N, (3/4:ℝ)^i) ≤ 4 := by
  have h := hasSum_geometric_of_lt_one (r:=3/4) (by norm_num) (by norm_num)
  have h' := Summable.sum_le_tsum (Finset.range N) (fun i _ => by positivity) h.summable
  rw [h.tsum_eq] at h'
  norm_num at h' ⊢
  exact h'
private theorem bound_sum {M : ℕ} (hM : 4 ≤ M) (u : ℂ)
    (hr : 0 < ‖u‖) (hrM : (M:ℝ)/3 ≤ ‖u‖) :
    (∑ j ∈ Finset.range M, ‖normalizedTerm M u (j+1)‖) ≤ 33/40 := by
  let f : ℕ → ℝ := fun j => ‖normalizedTerm M u (j+1)‖
  change (∑ j ∈ Finset.range M, f j) ≤ 33/40
  have hsmall : (∑ j ∈ Finset.range 3, f j) ≤ 3/8 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ,Finset.sum_range_one]
    have hz₀ : f 0 = 0 := by simp [f,normalizedTerm,midpoint]
    have hz₂ : f 2 = 0 := by simp [f,normalizedTerm,midpoint,H1.Center.at_half_odd 1]
    rw [hz₀,hz₂,zero_add,add_zero]
    exact bound_two M u hr hrM
  have htail : (∑ j ∈ Finset.range (M-3), f (3+j)) ≤ 9/20 := calc
    _ ≤ ∑ j ∈ Finset.range (M-3), (9/80:ℝ)*(3/4)^j := by
      apply Finset.sum_le_sum
      intro j hj
      have he : 3+j+1-4=j := by omega
      change ‖normalizedTerm M u (3+j+1)‖ ≤ _
      rw [norm_term]
      exact (div_le_div_of_nonneg_right (center_coefficient_bound (by omega)) (by positivity)).trans
        (by simpa only [he] using ratio_pow_bound hr hrM (show 4≤3+j+1 by omega))
    _ = (9/80:ℝ) * ∑ j ∈ Finset.range (M-3), (3/4:ℝ)^j := by rw [Finset.mul_sum]
    _ ≤ _ := by linarith [tail_sum_bound (M-3)]
  have he : (∑ j ∈ Finset.range M, f j) =
      (∑ j ∈ Finset.range 3, f j) + ∑ j ∈ Finset.range (M-3), f (3+j) := by
    have h := Finset.sum_range_add f 3 (M-3)
    rwa [show 3+(M-3)=M by omega] at h
  rw [he]
  linarith
theorem root_radius {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hroot : (Polynomial.bernoulli (2*k) - C (_root_.bernoulli (2*k))).eval₂
      (algebraMap ℚ ℂ) z = 0) :
    ‖z-(1/2:ℂ)‖ < ((2*k:ℕ):ℝ)/3 := by
  by_contra! hrM
  let qh : ℂ := ((2:ℚ)⁻¹ : ℚ)
  let u := z-qh
  have hqh : qh = (1/2:ℂ) := by norm_num [qh]
  have hlow : ((2*k:ℕ):ℝ)/3 ≤ ‖u‖ := by simpa only [u,hqh] using hrM
  have hr : 0 < ‖u‖ := lt_of_lt_of_le (by positivity) hlow
  have hu : u ≠ 0 := norm_pos_iff.mp hr
  rw [eval₂_sub,eval₂_C,eq_ratCast,sub_eq_zero] at hroot
  have he := expansion_normalized (2*k) hu
  have heval : u+(((2:ℚ)⁻¹:ℚ):ℂ) = z := by change z-qh+qh=z; ring
  rw [heval,hroot] at he
  have hnorm :
      (∑ j ∈ Finset.range (2*k+1), normalizedTerm (2*k) u j) =
        ((_root_.bernoulli (2*k):ℚ):ℂ)/u^(2*k) := by
    apply (eq_div_iff (pow_ne_zero _ hu)).2
    rw [mul_comm]
    exact he.symm
  rw [Finset.sum_range_succ'] at hnorm
  have hterm : normalizedTerm (2*k) u 0=1 := by simp [normalizedTerm,midpoint]
  rw [hterm] at hnorm
  have h1 : (1:ℂ) = ((_root_.bernoulli (2*k):ℚ):ℂ)/u^(2*k) -
      (∑ j ∈ Finset.range (2*k), normalizedTerm (2*k) u (j+1)) := by
    linear_combination hnorm
  have hc := bound_constant hk u hr hlow
  have hs := (norm_sum_le (Finset.range (2*k)) (fun j =>
    normalizedTerm (2*k) u (j+1))).trans (bound_sum (by omega) u hr hlow)
  have hbad : (1:ℝ) ≤ 9/80 + 33/40 := calc
    _ = ‖(1:ℂ)‖ := norm_one.symm
    _ = _ := congrArg norm h1
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add hc hs
  norm_num at hbad
theorem final_exponential_comparison {M N : ℕ} (hM : M ≠ 0) (hN : 12*M ≤ N)
    {v : ℝ} (hv₀ : 0 < v) (hv₁ : v ≤ 1) :
    ((19/24:ℝ)*v)^N < (v/3)^(2*M) := by
  have h₁ : (19/24:ℝ)^N ≤ (19/24:ℝ)^(12*M) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
  have h₂ : v^N ≤ v^(2*M) := pow_le_pow_of_le_one hv₀.le hv₁ (by omega)
  have h₃ : (19/24:ℝ)^(12*M) < (1/3:ℝ)^(2*M) := by
    rw [pow_mul,pow_mul]
    exact pow_lt_pow_left₀ (by norm_num) (by norm_num) hM
  calc
    _ = (19/24:ℝ)^N * v^N := mul_pow _ _ _
    _ ≤ (19/24:ℝ)^(12*M) * v^(2*M) :=
      mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ < (1/3:ℝ)^(2*M) * v^(2*M) :=
      mul_lt_mul_of_pos_right h₃ (by positivity)
    _ = _ := by rw [←mul_pow]; congr 1; ring
end H1.Ratio12
end

/- Source module: H1L2Shift. -/
section
namespace H1.Ratio12
open Polynomial
open scoped Real Nat BigOperators
noncomputable def centeredPoly (n : ℕ) : ℚ[X] :=
  Polynomial.bernoulli n - C (_root_.bernoulli n)
noncomputable def value (n : ℕ) (z : ℂ) : ℂ :=
  (centeredPoly n).aeval z
theorem value_eq_eval₂ (n : ℕ) (z : ℂ) :
    value n z = (Polynomial.bernoulli n - C (_root_.bernoulli n)).eval₂ (algebraMap ℚ ℂ) z := rfl
theorem value_zero (n : ℕ) : value n 0 = 0 := by
  rw [value_eq_eval₂,eval₂_sub,eval₂_C,eval₂_at_zero,coeff_zero_eq_eval_zero,
    Polynomial.bernoulli_eval_zero,sub_self]
theorem shift_one (n : ℕ) (z : ℂ) :
    value n (1+z) = value n z + (n:ℂ)*z^(n-1) := by
  have h := congrArg (fun f : ℚ[X] => f.aeval z) (Polynomial.bernoulli_comp_one_add_X n)
  have he : (Polynomial.bernoulli n).aeval (1+z) =
      (Polynomial.bernoulli n).aeval z + (n:ℂ)*z^(n-1) := by
    simpa [aeval_comp,nsmul_eq_mul] using h
  simp only [value,centeredPoly,map_sub,aeval_C,he]
  ring
theorem shift_nat (n m : ℕ) (z : ℂ) :
    value n (z+m) = value n z + (n:ℂ) * ∑ j ∈ Finset.range m, (z+j)^(n-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,show z+((m:ℂ)+1)=1+(z+m) by ring,shift_one,ih,Finset.sum_range_succ]
    ring
theorem value_nat (n m : ℕ) :
    value n m = (n:ℂ) * ∑ j ∈ Finset.range m, (j:ℂ)^(n-1) := by
  simpa [value_zero] using shift_nat n m 0
theorem root_radius_value {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : value (2*k) z=0) :
    ‖z-(1/2:ℂ)‖ < ((2*k:ℕ):ℝ)/3 := by
  apply root_radius hk
  rwa [value_eq_eval₂] at hz
private theorem norm_step_le {m j : ℕ} (hm : 2 ≤ m) (hj : j<m) {w : ℂ}
    (hr : |w.re| ≤ 1/2) (hi : |w.im| ≤ 1) : ‖w+(j:ℂ)‖ ≤ m := by
  have hj' : (j:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hj
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hreal : |(w+(j:ℂ)).re| ≤ (m:ℝ)-1/2 := by
    rw [Complex.add_re,Complex.natCast_re]
    calc
      _ ≤ |w.re|+|(j:ℝ)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (show (0:ℝ) ≤ (j:ℝ) by positivity)]
        linarith
  have him : |(w+(j:ℂ)).im| ≤ 1 := by simpa using hi
  have hR := pow_le_pow_left₀ (abs_nonneg _) hreal 2
  have hI := pow_le_pow_left₀ (abs_nonneg _) him 2
  rw [sq_abs] at hR hI
  have hnorm : ‖w+(j:ℂ)‖^2 ≤ (m:ℝ)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith
  by_contra! H
  exact (not_lt_of_ge hnorm) (pow_lt_pow_left₀ H (by positivity) (by decide))
theorem shifted_root_upper {n m : ℕ} (hn : n ≠ 0) (hm : 2 ≤ m) {w : ℂ}
    (hr : |w.re| ≤ 1/2) (hi : |w.im| ≤ 1) (hroot : value n (w+m)=0) :
    ‖value n w‖ ≤ (n:ℝ)*(m:ℝ)^n := by
  rw [shift_nat] at hroot
  have he : value n w = -((n:ℂ) * ∑ j ∈ Finset.range m, (w+j)^(n-1)) :=
    eq_neg_of_add_eq_zero_left hroot
  rw [he,norm_neg,norm_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  calc
    _ ≤ ∑ j ∈ Finset.range m, ‖(w+(j:ℂ))^(n-1)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range m, (m:ℝ)^(n-1) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_step_le hm (Finset.mem_range.mp hj) hr hi) _
    _ = _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]
      exact (pow_succ (m:ℝ) (n-1)).symm.trans (by rw [show n-1+1=n by omega])
theorem integer_value_lower {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ((m:ℝ)/2)^n ≤ ‖value n (m:ℂ)‖ := by
  have hn : n ≠ 0 := by omega
  have H : (∑ j ∈ Finset.range m, (j:ℝ)^(n-1)) ≥ ((m:ℝ)-1)^(n-1) := by
    have hmem : m-1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have h := Finset.single_le_sum (f := fun j : ℕ => (j:ℝ)^(n-1))
      (fun j _ => by positivity) hmem
    simpa only [Nat.cast_sub (show 1≤m by omega),Nat.cast_one] using h
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have he : value n (m:ℂ) =
      (((n:ℝ)*∑ j ∈ Finset.range m, (j:ℝ)^(n-1) : ℝ) : ℂ) := by
    rw [value_nat]
    simp [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]
  have hn' : n=(n-1)+1 := by omega
  calc
    _ = ((m:ℝ)/2)^(n-1) * ((m:ℝ)/2) := by exact congrArg _ hn' |>.trans (pow_succ _ _)
    _ ≤ ((m:ℝ)-1)^(n-1) * (n:ℝ) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) (by linarith)
        (by positivity) (pow_nonneg (by linarith) _)
    _ ≤ (n:ℝ)*∑ j ∈ Finset.range m, (j:ℝ)^(n-1) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left H (by positivity)
    _ = (value n (m:ℂ)).re := by rw [he,Complex.ofReal_re]
    _ ≤ _ := Complex.re_le_norm _
end H1.Ratio12
end

/- Source module: H1L2Displacement. -/
section
namespace H1.Ratio12
open Polynomial
open scoped Real Nat BigOperators
noncomputable def centeredComplex (n : ℕ) : ℂ[X] :=
  (centeredPoly n).map (algebraMap ℚ ℂ)
theorem eval_centeredComplex (n : ℕ) (z : ℂ) :
    (centeredComplex n).eval z = value n z := by
  rw [value_eq_eval₂, eval₂_eq_eval_map]
  rfl
private theorem coeff_at_degree {n : ℕ} (hn : n ≠ 0) : (centeredPoly n).coeff n = 1 := by
  rw [centeredPoly,coeff_sub,coeff_bernoulli,coeff_C,if_pos le_rfl,if_neg hn]
  simp
private theorem degree_at_most (n : ℕ) : (centeredPoly n).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [centeredPoly,coeff_sub,coeff_bernoulli,coeff_C,if_neg (by omega),if_neg (by omega),sub_zero]
theorem centeredPoly_monic {n : ℕ} (hn : n ≠ 0) : (centeredPoly n).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ (degree_at_most n) (coeff_at_degree hn)
theorem centeredComplex_monic {n : ℕ} (hn : n ≠ 0) : (centeredComplex n).Monic :=
  (centeredPoly_monic hn).map _
theorem centeredComplex_degree {n : ℕ} (hn : n ≠ 0) : (centeredComplex n).natDegree=n := by
  rw [centeredComplex,(centeredPoly_monic hn).natDegree_map]
  exact le_antisymm (degree_at_most n)
      (le_natDegree_of_ne_zero (by rw [coeff_at_degree hn]; exact one_ne_zero))
private theorem norm_multiset_le {s : Multiset ℂ} {R : ℝ} (hR : 0 ≤ R) (f : ℂ → ℂ)
    (hf : ∀ a ∈ s, ‖f a‖ ≤ R) : ‖(s.map f).prod‖ ≤ R^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ]
    calc
      _ ≤ R * R^s.card := mul_le_mul (hf a (Multiset.mem_cons_self _ _))
        (ih (fun j hj => hf j (Multiset.mem_cons_of_mem hj))) (norm_nonneg _) hR
      _ = _ := mul_comm _ _
theorem norm_eval_bound_of_splits {p : ℂ[X]} (hs : p.Splits) (hm : p.Monic)
    {z x : ℂ} (hz : p.eval z=0) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ a, p.eval a=0 → ‖x-a‖ ≤ D) :
    ‖p.eval x‖ ≤ ‖x-z‖ * D^(p.natDegree-1) := by
  classical
  have hmem : z∈p.roots := (mem_roots hm.ne_zero).2 hz
  let s := p.roots.erase z
  have hcard : s.card=p.natDegree-1 := by
    rw [hs.natDegree_eq_card_roots]
    exact Multiset.card_erase_of_mem hmem
  have hfactor : p.eval x = (x-z) * (s.map (x - ·)).prod := by
    rw [hs.eval_eq_prod_roots_of_monic hm x,← Multiset.cons_erase hmem,
      Multiset.map_cons,Multiset.prod_cons]
  rw [hfactor,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [←hcard]
  apply norm_multiset_le hD
  intro a ha
  exact hb a ((mem_roots hm.ne_zero).1 (Multiset.mem_of_mem_erase ha))
private theorem nearest_integer_limits {k m : ℕ} (hk : 3 ≤ k) (hm : 2 ≤ m) {z : ℂ}
    (hz : value (2*k) z=0) (hne : |(z-(m:ℂ)).re| ≤ 1/2) :
    (m:ℝ) ≤ ((2*k:ℕ):ℝ)/2 ∧ ‖(m:ℂ)-(1/2:ℂ)‖ ≤ ((2*k:ℕ):ℝ)/3+1/2 := by
  have hnorm := root_radius_value (by omega : 2 ≤ k) hz
  have hRe := Complex.re_le_norm (z-(1/2:ℂ))
  have he : (z-(1/2:ℂ)).re=z.re-1/2 := by norm_num [Complex.sub_re,Complex.div_re]
  rw [he] at hRe
  rw [Complex.sub_re,Complex.natCast_re] at hne
  have hdiff := (abs_le.mp hne).1
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hco : (m:ℂ)-(1/2:ℂ) = (((m:ℝ)-1/2:ℝ):ℂ) := by simp
  rw [hco,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  push_cast at hnorm ⊢
  exact ⟨by linarith,by linarith⟩
theorem shifted_root_lower_of_splits {k m : ℕ} (hk : 3 ≤ k) (hm : 2 ≤ m) {z : ℂ}
    (hz : value (2*k) z=0) (hne : |(z-(m:ℂ)).re| ≤ 1/2)
    (hs : (centeredComplex (2*k)).Splits) :
    (2*(m:ℝ)/(3*((2*k:ℕ):ℝ)))^(2*k) ≤ ‖z-(m:ℂ)‖ := by
  let D : ℝ := 3*((2*k:ℕ):ℝ)/4
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hD : 1 ≤ D := by dsimp [D]; push_cast; linarith
  have hD' : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hn : 2*k ≠ 0 := by omega
  have hp : (centeredComplex (2*k)).Monic := centeredComplex_monic hn
  obtain ⟨hmn,hdist⟩ := nearest_integer_limits hk hm hz hne
  have hmn' : m ≤ 2*k := by
    have h : (m:ℝ) ≤ ((2*k:ℕ):ℝ) := hmn.trans (by linarith)
    exact_mod_cast h
  have hroots (a : ℂ) (ha : (centeredComplex (2*k)).eval a=0) : ‖(m:ℂ)-a‖ ≤ D := by
    have har := root_radius_value (by omega : 2≤k) (by rwa [eval_centeredComplex] at ha)
    calc
      _ = ‖((m:ℂ)-(1/2:ℂ))+((1/2:ℂ)-a)‖ := by congr 1; ring
      _ ≤ ‖(m:ℂ)-(1/2:ℂ)‖ + ‖(1/2:ℂ)-a‖ := norm_add_le _ _
      _ ≤ D := by rw [norm_sub_rev (1/2:ℂ) a]; dsimp [D]; push_cast at hdist har ⊢; linarith
  have hz' : (centeredComplex (2*k)).eval z=0 := by rwa [eval_centeredComplex]
  have htop := norm_eval_bound_of_splits hs hp hz' hD'.le hroots
  rw [eval_centeredComplex,centeredComplex_degree hn,norm_sub_rev (m:ℂ) z] at htop
  have hbase : 2*(m:ℝ)/(3*((2*k:ℕ):ℝ)) = ((m:ℝ)/2)/D := by
    dsimp [D]
    field_simp <;> ring
  rw [hbase,div_pow]
  apply (div_le_iff₀ (by positivity : 0 < D^(2*k))).2
  exact ((integer_value_lower hm hmn').trans htop).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by omega)) (norm_nonneg _))
end H1.Ratio12
end

/- Source module: H1L2ContourBounds. -/
section
namespace H1.Ratio12
open scoped Real BigOperators
theorem contour_exp_sub_one_lower {t : ℂ} (ht : ‖t‖=3*π) :
    (1/2:ℝ) ≤ ‖Complex.exp t-1‖ := by
  have hExp : (2:ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1:ℝ)
    norm_num at h ⊢
    exact h
  have htriangle := abs_norm_sub_norm_le (Complex.exp t) (1:ℂ)
  rw [Complex.norm_exp,norm_one] at htriangle
  by_cases hpos : 1 ≤ t.re
  · have he : (2:ℝ) ≤ Real.exp t.re := hExp.trans (Real.exp_le_exp.mpr hpos)
    rw [abs_of_nonneg (by linarith)] at htriangle
    linarith
  by_cases hneg : t.re ≤ -1
  · have hNeg : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hExp
    have he := (Real.exp_le_exp.mpr hneg).trans hNeg
    rw [abs_of_nonpos (by linarith)] at htriangle
    linarith
  have hre : |t.re| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hsq := congrArg (fun x : ℝ => x^2) ht
  rw [Complex.sq_norm,Complex.normSq_apply] at hsq
  have hp : (2:ℝ) ≤ π := Real.two_le_pi
  have hpp : (4:ℝ) ≤ π^2 := by nlinarith [sq_nonneg (π-2)]
  have hR := pow_le_pow_left₀ (abs_nonneg _) hre 2
  rw [sq_abs] at hR
  have him₀ : 5*π/2 ≤ |t.im| := by
    by_contra! h
    have hs := pow_lt_pow_left₀ h (abs_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs] at hs
    nlinarith
  have him₁ : |t.im| ≤ 3*π := by simpa only [ht] using Complex.abs_im_le_norm t
  have hcos : Real.cos t.im ≤ 0 := calc
    _ = Real.cos |t.im| := (Real.cos_abs _).symm
    _ = Real.cos (|t.im|-2*π) := (Real.cos_sub_two_pi _).symm
    _ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
  have hsign : (Complex.exp t-1).re ≤ -1 := by
    rw [Complex.sub_re,Complex.exp_re,Complex.one_re]
    have h := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t.re).le hcos
    linarith
  have hn := Complex.abs_re_le_norm (Complex.exp t-1)
  rw [abs_of_nonpos (by linarith)] at hn
  linarith
theorem contour_numerator_bound {t z : ℂ} (ht : ‖t‖=3*π) :
    ‖t*(Complex.exp (z*t)-1)/(Complex.exp t-1)‖ ≤
      2*(3*π)*(Real.exp ((3*π)*‖z‖)+1) := by
  rw [norm_div,norm_mul,ht]
  have hden := contour_exp_sub_one_lower ht
  have hn : ‖Complex.exp (z*t)-1‖ ≤ Real.exp ((3*π)*‖z‖)+1 := calc
    _ ≤ ‖Complex.exp (z*t)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_one,mul_comm (3*π) ‖z‖,←ht,←norm_mul]
      exact add_le_add (Complex.norm_exp_le_exp_norm _) le_rfl
  calc
    _ ≤ (3*π)*(Real.exp ((3*π)*‖z‖)+1) / ‖Complex.exp t-1‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) (norm_nonneg _)
    _ ≤ (3*π)*(Real.exp ((3*π)*‖z‖)+1) / (1/2:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = _ := by ring
theorem contour_subtracted_numerator_bound {t z : ℂ} (ht : ‖t‖=3*π) :
    ‖t*(Complex.exp (z*t)-1-z*t)/(Complex.exp t-1)‖ ≤
      2*(3*π)^3*Real.exp ((3*π)*‖z‖)*‖z‖^2 := by
  have heq : (∑ j ∈ Finset.range 2, (z*t)^j / ((Nat.factorial j : ℕ) : ℂ)) = 1+z*t := by
    norm_num [Finset.sum_range_succ]
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (z*t) 2
  rw [heq,show Complex.exp (z*t)-(1+z*t)=Complex.exp (z*t)-1-z*t by ring,
    norm_mul,ht] at h
  rw [norm_div,norm_mul,ht]
  have hd := contour_exp_sub_one_lower ht
  calc
    _ ≤ (3*π)*((‖z‖*(3*π))^2 * Real.exp (‖z‖*(3*π))) / ‖Complex.exp t-1‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (norm_nonneg _)
    _ ≤ (3*π)*((‖z‖*(3*π))^2 * Real.exp (‖z‖*(3*π))) / (1/2:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
    _ = _ := by rw [mul_comm ‖z‖ (3*π)]; ring
end H1.Ratio12
end

/- Source module: H1L2PrincipalParts. -/
section
namespace H1.Ratio12
open scoped Real Topology
open Filter Set
noncomputable def pole : ℂ := 2*(π:ℂ)*Complex.I
noncomputable def numerator (z t : ℂ) : ℂ := t*(Complex.exp (z*t)-1)
noncomputable def kernel (z t : ℂ) : ℂ := numerator z t / (Complex.exp t-1)
noncomputable def residue (z a : ℂ) : ℂ := numerator z a
theorem pole_norm : ‖pole‖ = 2*π := by
  simp [pole,Real.pi_nonneg]
theorem pole_ne_zero : pole ≠ 0 := by
  intro h
  have hp := pole_norm
  rw [h,norm_zero] at hp
  linarith [Real.pi_pos]
@[simp] theorem exp_pole : Complex.exp pole = 1 := Complex.exp_two_pi_mul_I
@[simp] theorem exp_neg_pole : Complex.exp (-pole) = 1 := by
  rw [Complex.exp_neg,exp_pole,inv_one]
theorem exp_eq_one_in_contour {t : ℂ} (ht : ‖t‖ ≤ 3*π) (he : Complex.exp t=1) :
    t=0 ∨ t=pole ∨ t=-pole := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
  change t=(n:ℂ)*pole at hn
  rw [hn,norm_mul,Complex.norm_intCast,pole_norm] at ht
  have habs : |(n:ℝ)| ≤ 3/2 := by
    apply (le_of_mul_le_mul_right _ (show 0 < 2*π by positivity))
    linarith
  have h₁ : (-2:ℤ)<n := by
    have h : (-2:ℝ)<(n:ℝ) := by linarith [(abs_le.mp habs).1]
    exact_mod_cast h
  have h₂ : n<(2:ℤ) := by
    have h : (n:ℝ)<2 := by linarith [(abs_le.mp habs).2]
    exact_mod_cast h
  have hh : n=0 ∨ n=1 ∨ n=-1 := by omega
  rcases hh with hh|hh|hh <;> simp [hh] at hn <;> simp [hn]
theorem pole_residue_limit (z : ℂ) {a : ℂ} (ha : Complex.exp a=1) :
    Tendsto (fun t : ℂ => (t-a)*kernel z t) (𝓝[≠] a) (𝓝 (residue z a)) := by
  have hder : HasDerivAt Complex.exp 1 a := by simpa only [ha] using Complex.hasDerivAt_exp a
  have hs : Tendsto (fun t : ℂ => (Complex.exp t-1)/(t-a)) (𝓝[≠] a) (𝓝 1) := by
    simpa only [slope_fun_def_field,ha] using hder.tendsto_slope
  have hnum : Continuous (numerator z) := by unfold numerator; fun_prop
  have hn : Tendsto (numerator z) (𝓝[≠] a) (𝓝 (numerator z a)) :=
    hnum.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := hn.div hs (one_ne_zero : (1:ℂ)≠0)
  have H : (numerator z / fun t : ℂ => (Complex.exp t-1)/(t-a)) =
      fun t : ℂ => (t-a)*kernel z t := by
    funext t
    change numerator z t / ((Complex.exp t-1)/(t-a)) = (t-a)*kernel z t
    unfold kernel
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  rw [H,div_one] at h
  exact h
theorem positive_pole_residue (z : ℂ) :
    Tendsto (fun t : ℂ => (t-pole)*kernel z t) (𝓝[≠] pole) (𝓝 (residue z pole)) :=
  pole_residue_limit z exp_pole
theorem negative_pole_residue (z : ℂ) :
    Tendsto (fun t : ℂ => (t-(-pole))*kernel z t) (𝓝[≠] (-pole)) (𝓝 (residue z (-pole))) :=
  pole_residue_limit z exp_neg_pole
end H1.Ratio12
end

/- Source module: H1L2PoleRemoval. -/
section
namespace H1.Ratio12
open scoped Real Topology
open Filter Set
noncomputable def quotientDiff (f : ℂ → ℂ) (a t : ℂ) : ℂ :=
  if t=a then deriv f a else (f t-f a)/(t-a)
theorem quotientDiff_analytic {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (quotientDiff f a) a := by
  let fa : ℂ → ℂ := fun w => f (a+w)
  have hfa : AnalyticAt ℂ fa 0 := by
    have h₁ : AnalyticAt ℂ f ((fun w : ℂ => a+w) 0) := by simpa
    exact h₁.fun_comp (by fun_prop)
  obtain ⟨g,hg,hg'⟩ := hfa.exists_eq_sum_add_pow_mul 1
  have he (w : ℂ) : fa w = f a + w*g w := by
    simpa [fa,Finset.sum_range_one,iteratedDeriv_zero,smul_eq_mul] using hg' w
  have h' : HasDerivAt fa (deriv f a) 0 := by
    have h₁ : HasDerivAt f (deriv f a) (a+(0:ℂ)) := by
      simpa using hf.differentiableAt.hasDerivAt
    simpa only [fa,Function.comp_def,id_eq,mul_one] using h₁.comp 0 ((hasDerivAt_id (0:ℂ)).const_add a)
  have hprod : HasDerivAt (fun w : ℂ => f a + w*g w) (g 0) 0 := by
    have hmul := ((hasDerivAt_id (0:ℂ)).mul hg.differentiableAt.hasDerivAt).const_add (f a)
    simpa using hmul
  have hg0 : g 0 = deriv f a := (hprod.congr_of_eventuallyEq (Eventually.of_forall he)).unique h'
  have ht : AnalyticAt ℂ (fun w : ℂ => g (w-a)) a := by
    have h₁ : AnalyticAt ℂ g ((fun w : ℂ => w-a) a) := by simpa using hg
    exact h₁.fun_comp (f:=fun w : ℂ => w-a) (by fun_prop)
  apply ht.congr
  apply Eventually.of_forall
  intro t
  by_cases ht : t=a
  · simp [ht,quotientDiff,hg0]
  have H := he (t-a)
  change f (a+(t-a)) = _ at H
  rw [show a+(t-a)=t by ring] at H
  rw [quotientDiff,if_neg ht,H,add_sub_cancel_left,mul_comm]
  exact (mul_div_cancel_right₀ _ (sub_ne_zero.mpr ht)).symm
private theorem quotientDiff_exp_at_self {a : ℂ} (ha : Complex.exp a=1) :
    quotientDiff Complex.exp a a=1 := by
  rw [quotientDiff,if_pos rfl,(Complex.hasDerivAt_exp a).deriv,ha]
noncomputable def atZero (z t : ℂ) : ℂ :=
  (Complex.exp (z*t)-1) / quotientDiff Complex.exp 0 t
theorem atZero_eq_kernel (z t : ℂ) : atZero z t=kernel z t := by
  by_cases ht : t=0
  · simp [ht,atZero,kernel,numerator]
  rw [atZero,kernel,numerator,quotientDiff,if_neg ht,sub_zero,Complex.exp_zero,
    div_div_eq_mul_div,mul_comm]
theorem kernel_analyticAt_zero (z : ℂ) : AnalyticAt ℂ (kernel z) 0 := by
  have h₁ : AnalyticAt ℂ (fun t : ℂ => Complex.exp (z*t)-1) 0 := by fun_prop
  have h₂ := quotientDiff_analytic (a:=0) (f:=Complex.exp) analyticAt_cexp
  have h := h₁.fun_div h₂ (by rw [quotientDiff_exp_at_self Complex.exp_zero]; exact one_ne_zero)
  exact h.congr (Eventually.of_forall (atZero_eq_kernel z))
noncomputable def unpole (z a : ℂ) : ℂ → ℂ :=
  quotientDiff (fun t : ℂ => numerator z t / quotientDiff Complex.exp a t) a
theorem unpole_analyticAt (z : ℂ) {a : ℂ} (ha : Complex.exp a=1) :
    AnalyticAt ℂ (unpole z a) a := by
  refine quotientDiff_analytic (AnalyticAt.fun_div ?_ ?_ ?_)
  · unfold numerator
    fun_prop
  · exact quotientDiff_analytic analyticAt_cexp
  · rw [quotientDiff_exp_at_self ha]
    exact one_ne_zero
theorem unpole_eq (z : ℂ) {a t : ℂ} (ha : Complex.exp a=1) (ht : t≠a) :
    unpole z a t=kernel z t-residue z a/(t-a) := by
  rw [unpole,quotientDiff,if_neg ht,quotientDiff_exp_at_self ha,div_one,sub_div]
  rw [show residue z a=numerator z a by rfl]
  congr 1
  rw [quotientDiff,if_neg ht,ha,kernel]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp [sub_ne_zero.mpr ht]
theorem pole_ne_neg : pole≠ -pole := by
  intro h
  apply pole_ne_zero
  linear_combination (1/2:ℂ) * h
noncomputable def corrected (z t : ℂ) : ℂ :=
  if t=pole then unpole z pole t - residue z (-pole)/(t-(-pole))
  else if t= -pole then unpole z (-pole) t - residue z pole/(t-pole)
  else kernel z t - residue z pole/(t-pole) - residue z (-pole)/(t-(-pole))
theorem corrected_eq {z t : ℂ} (hp : t≠pole) (hn : t≠ -pole) :
    corrected z t=kernel z t-residue z pole/(t-pole)-residue z (-pole)/(t-(-pole)) := by
  simp [corrected,hp,hn]
private theorem principal_analyticAt (z a t : ℂ) (ht : t≠a) :
    AnalyticAt ℂ (fun x : ℂ => residue z a/(x-a)) t :=
  analyticAt_const.fun_div (by fun_prop) (sub_ne_zero.mpr ht)
private theorem corrected_analyticAt_pos (z : ℂ) : AnalyticAt ℂ (corrected z) pole := by
  apply ((unpole_analyticAt z exp_pole).fun_sub (principal_analyticAt _ _ _ pole_ne_neg)).congr
  filter_upwards [eventually_ne_nhds pole_ne_neg] with t ht
  change unpole z pole t - residue z (-pole)/(t-(-pole)) = corrected z t
  by_cases h : t=pole
  · simp [h,corrected]
  · rw [corrected_eq h ht,unpole_eq z exp_pole h]
private theorem corrected_analyticAt_neg (z : ℂ) : AnalyticAt ℂ (corrected z) (-pole) := by
  apply ((unpole_analyticAt z exp_neg_pole).fun_sub (principal_analyticAt _ _ _ pole_ne_neg.symm)).congr
  filter_upwards [eventually_ne_nhds pole_ne_neg.symm] with t ht
  change unpole z (-pole) t - residue z pole/(t-pole) = corrected z t
  by_cases h : t= -pole
  · simp [h,pole_ne_neg.symm,corrected]
  · rw [corrected_eq ht h,unpole_eq z exp_neg_pole h]
    ring
theorem corrected_analyticAt {t : ℂ} (z : ℂ) (ht : ‖t‖≤3*π) :
    AnalyticAt ℂ (corrected z) t := by
  by_cases hp : t=pole
  · simpa only [hp] using corrected_analyticAt_pos z
  by_cases hn : t= -pole
  · simpa only [hn] using corrected_analyticAt_neg z
  have hker : AnalyticAt ℂ (kernel z) t := by
    by_cases he : Complex.exp t=1
    · rcases exp_eq_one_in_contour ht he with h|h|h
      · simpa only [h] using kernel_analyticAt_zero z
      · exact False.elim (hp h)
      · exact False.elim (hn h)
    unfold kernel
    exact AnalyticAt.fun_div (by unfold numerator; fun_prop) (by fun_prop) (sub_ne_zero.mpr he)
  apply ((hker.fun_sub (principal_analyticAt _ _ _ hp)).fun_sub
    (principal_analyticAt _ _ _ hn)).congr
  filter_upwards [eventually_ne_nhds hp,eventually_ne_nhds hn] with t h1 h2
  exact (corrected_eq h1 h2).symm
end H1.Ratio12
end

/- Source module: H1L2TaylorBridge. -/
section
namespace H1.Ratio12
open Polynomial Filter Set
open scoped Real Nat BigOperators Topology
noncomputable def taylorPS (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / ((Nat.factorial n : ℕ) : ℂ)
theorem taylorPS_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    taylorPS f = taylorPS g := by
  ext n
  simp only [taylorPS, PowerSeries.coeff_mk, h.iteratedDeriv_eq n]
theorem taylorPS_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorPS (f*g) = taylorPS f * taylorPS g := by
  ext n
  simp only [taylorPS,PowerSeries.coeff_mk,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j≤n := Finset.mem_range_succ_iff.mp hj
  have hnat := Nat.choose_mul_factorial_mul_factorial hj'
  have hc : (n.choose j:ℂ)*((j)!:ℂ)*((n-j)!:ℂ) = (n)! := by exact_mod_cast hnat
  have hn0 : (↑(Nat.factorial n):ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hj0 : (↑(Nat.factorial j):ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hd0 : (↑(Nat.factorial (n-j)):ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (n-j)
  field_simp [hn0,hj0,hd0]
  linear_combination (iteratedDeriv j f 0 * iteratedDeriv (n-j) g 0) * hc
theorem taylorPS_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorPS (f-g) = taylorPS f - taylorPS g := by
  ext n
  simp only [taylorPS,map_sub,PowerSeries.coeff_mk,iteratedDeriv_sub hf.contDiffAt hg.contDiffAt,sub_div]
theorem taylorPS_one : taylorPS (1 : ℂ → ℂ) = 1 := by
  ext n
  cases n with
  | zero => simp [taylorPS]
  | succ n =>
    simp [taylorPS,iteratedDeriv_succ']
theorem taylorPS_id : taylorPS (fun t : ℂ => t) = PowerSeries.X := by
  ext n
  by_cases hn : n=1
  · subst n
    simp [taylorPS,iteratedDeriv_fun_id_zero]
  · simp [taylorPS,iteratedDeriv_fun_id_zero,PowerSeries.coeff_X,hn]
private theorem iteratedDeriv_exp_linear (z : ℂ) (n : ℕ) (t : ℂ) :
    iteratedDeriv n (fun w : ℂ=>Complex.exp (z*w)) t = z^n*Complex.exp (z*t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (fun w : ℂ=>Complex.exp (z*w)) =
          fun w=>z^n*Complex.exp (z*w) := funext ih
    rw [he]
    have hcomp := (Complex.hasDerivAt_exp (z*t)).comp t ((hasDerivAt_id t).const_mul z)
    have h := (hcomp.const_mul (z^n)).deriv
    simpa [Function.comp_def,pow_succ,mul_comm,mul_left_comm,mul_assoc] using h
theorem taylorPS_exp_linear (z : ℂ) : taylorPS (fun t : ℂ=>Complex.exp (z*t)) =
    PowerSeries.rescale z (PowerSeries.exp ℂ) := by
  ext n
  simp only [taylorPS,PowerSeries.coeff_mk,iteratedDeriv_exp_linear,mul_zero,Complex.exp_zero,
    mul_one,PowerSeries.coeff_rescale,PowerSeries.coeff_exp,div_eq_mul_inv,one_mul,
    eq_ratCast,Rat.cast_inv,Rat.cast_natCast]
noncomputable def bernoulliGF (z : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => ((Polynomial.bernoulli n).aeval z) / ((Nat.factorial n : ℕ) : ℂ)
noncomputable def centeredGF (z : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => value n z / ((Nat.factorial n : ℕ) : ℂ)
private theorem bernoulliGF_identity (z : ℂ) :
    bernoulliGF z * (PowerSeries.exp ℂ-1) = PowerSeries.X * PowerSeries.rescale z (PowerSeries.exp ℂ) := by
  simpa [bernoulliGF,Algebra.smul_def,eq_ratCast,div_eq_mul_inv,mul_comm] using
    Polynomial.bernoulli_generating_function z
private theorem aeval_bernoulli_zero (n : ℕ) :
    (Polynomial.bernoulli n).aeval (0:ℂ) = (_root_.bernoulli n:ℂ) := by
  rw [aeval_def,eval₂_at_zero,coeff_zero_eq_eval_zero,Polynomial.bernoulli_eval_zero,eq_ratCast]
theorem centeredGF_identity (z : ℂ) :
    centeredGF z * (PowerSeries.exp ℂ-1) =
      PowerSeries.X * (PowerSeries.rescale z (PowerSeries.exp ℂ)-1) := by
  have hd : centeredGF z=bernoulliGF z-bernoulliGF 0 := by
    ext n
    simp only [centeredGF,bernoulliGF,PowerSeries.coeff_mk,map_sub,aeval_bernoulli_zero,
      value, centeredPoly,aeval_C,eq_ratCast,sub_div]
  have hz : PowerSeries.rescale (0:ℂ) (PowerSeries.exp ℂ)=1 := by
    ext n
    cases n <;> simp
  rw [hd,sub_mul,bernoulliGF_identity,bernoulliGF_identity,hz,mul_sub]
private theorem kernel_mul_near_zero (z : ℂ) :
    (fun t : ℂ => kernel z t*(Complex.exp t-1)) =ᶠ[𝓝 0] numerator z := by
  have hball : Metric.ball (0:ℂ) (2*π) ∈ 𝓝 (0:ℂ) := Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [hball] with t ht
  have ht' : ‖t‖<2*π := by simpa [Metric.mem_ball,Complex.dist_eq] using ht
  by_cases h0 : t=0
  · simp [h0,kernel,numerator]
  have h₁ : Complex.exp t≠1 := by
    intro he
    have hle : ‖t‖≤3*π := by linarith [Real.pi_pos]
    rcases exp_eq_one_in_contour hle he with h|h|h
    · exact h0 h
    · rw [h,pole_norm] at ht'
      exact (lt_irrefl _) ht'
    · rw [h,norm_neg,pole_norm] at ht'
      exact (lt_irrefl _) ht'
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr h₁)
theorem taylorPS_kernel (z : ℂ) : taylorPS (kernel z) = centeredGF z := by
  have he := taylorPS_congr (kernel_mul_near_zero z)
  change taylorPS (kernel z * ((fun t : ℂ => Complex.exp t)-1)) =
    taylorPS ((fun t : ℂ => t) * ((fun t : ℂ => Complex.exp (z*t))-1)) at he
  have hce : AnalyticAt ℂ Complex.exp 0 := analyticAt_cexp
  have hzce : AnalyticAt ℂ (fun t : ℂ => Complex.exp (z*t)) 0 := by fun_prop
  have hone : AnalyticAt ℂ (1:ℂ→ℂ) 0 := analyticAt_const
  have ha := hce.sub hone
  have hb := hzce.sub hone
  rw [taylorPS_mul (kernel_analyticAt_zero z) ha,taylorPS_mul (by fun_prop) hb,taylorPS_id,
    taylorPS_sub hce hone,taylorPS_sub hzce hone,taylorPS_one,taylorPS_exp_linear z] at he
  have hExp : taylorPS (fun t : ℂ=>Complex.exp t)=PowerSeries.exp ℂ := by
    simpa using taylorPS_exp_linear (1:ℂ)
  rw [hExp] at he
  have he' : PowerSeries.exp ℂ-1≠0 := by
    intro h
    have h₁ := congrArg (PowerSeries.coeff (R:=ℂ) 1) h
    norm_num [PowerSeries.coeff_exp] at h₁
  apply mul_right_cancel₀ he'
  exact he.trans (centeredGF_identity z).symm
theorem kernel_iterated_coefficient (z : ℂ) (n : ℕ) :
    iteratedDeriv n (kernel z) 0 / ((Nat.factorial n : ℕ) : ℂ) =
      value n z / ((Nat.factorial n : ℕ) : ℂ) := by
  have h := congrArg (PowerSeries.coeff (R:=ℂ) n) (taylorPS_kernel z)
  simpa only [taylorPS,centeredGF,PowerSeries.coeff_mk] using h
end H1.Ratio12
end

/- Source module: H1L2CauchyExtraction. -/
section
namespace H1.Ratio12
open Polynomial Filter Set Metric
open scoped Real Nat BigOperators Topology
private theorem principal_coefficient {a : ℂ} (ha : a≠0) (z : ℂ) (n : ℕ) :
    iteratedDeriv n (fun t : ℂ => residue z a / (t-a)) 0 / ((Nat.factorial n : ℕ) : ℂ) =
      -(Complex.exp (z*a)-1) / a^n := by
  have hd : iteratedDeriv n (fun t : ℂ => (t-a)⁻¹) 0 =
      (-1:ℂ)^n*((n)!:ℂ)*(-a)^(-1-(n:ℤ)) := by
    rw [iteratedDeriv_eq_iterate]
    simpa only [one_mul,mul_one,one_pow,zero_sub] using
      congrFun (iter_deriv_inv_linear_sub n (1:ℂ) a) (0:ℂ)
  simp only [div_eq_mul_inv]
  rw [iteratedDeriv_const_mul_field,hd,
    show -1-(n:ℤ)=-((n+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,neg_pow a (n+1),mul_inv_rev]
  have hinv : ((-1:ℂ)^(n+1))⁻¹=(-1:ℂ)^(n+1) := by rw [← inv_pow,inv_neg,inv_one]
  rw [hinv]
  have hsign : (-1:ℂ)^n*(-1:ℂ)^(n+1) = -1 := by
    rw [pow_succ,←mul_assoc,←pow_add,←two_mul,pow_mul,neg_one_sq,one_pow,one_mul]
  have hf : (↑(Nat.factorial n):ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  calc
    _ = residue z a * (((-1:ℂ)^n*(-1:ℂ)^(n+1)) * (a^(n+1))⁻¹) := by
      rw [show residue z a * (((-1:ℂ)^n*↑(Nat.factorial n)) *
          ((a^(n+1))⁻¹*(-1:ℂ)^(n+1))) * (↑(Nat.factorial n):ℂ)⁻¹ =
        residue z a * (((-1:ℂ)^n*(-1:ℂ)^(n+1)) * (a^(n+1))⁻¹) *
          ((↑(Nat.factorial n):ℂ)*(↑(Nat.factorial n):ℂ)⁻¹) by ring,
        mul_inv_cancel₀ hf,mul_one]
    _ = _ := by
      rw [hsign,residue,numerator,pow_succ,mul_inv_rev]
      field_simp [ha,pow_ne_zero n ha] <;> ring
theorem paired_principal_coefficient (z : ℂ) {n : ℕ} (hn : Even n) :
    iteratedDeriv n (fun t : ℂ => residue z pole/(t-pole)) 0 / ((Nat.factorial n : ℕ) : ℂ) +
    iteratedDeriv n (fun t : ℂ => residue z (-pole)/(t-(-pole))) 0 /
        ((Nat.factorial n : ℕ) : ℂ) =
      -2*(Complex.cos (2*(π:ℂ)*z)-1)/pole^n := by
  rw [principal_coefficient pole_ne_zero,principal_coefficient (neg_ne_zero.mpr pole_ne_zero),
    hn.neg_pow,show z*pole=2*(π:ℂ)*z*Complex.I by unfold pole;ring,
    show z*(-pole)=-(2*(π:ℂ)*z)*Complex.I by unfold pole;ring]
  unfold Complex.cos
  ring
private theorem principal_analytic_zero (z : ℂ) {a : ℂ} (ha : a≠0) :
    AnalyticAt ℂ (fun t : ℂ => residue z a/(t-a)) 0 :=
  analyticAt_const.fun_div (by fun_prop) (by simpa using ha)
theorem corrected_coefficient (z : ℂ) {n : ℕ} (hn : Even n) :
    iteratedDeriv n (corrected z) 0 / ((Nat.factorial n : ℕ) : ℂ) =
      value n z / ((Nat.factorial n : ℕ) : ℂ) +
        2*(Complex.cos (2*(π:ℂ)*z)-1)/pole^n := by
  let pp : ℂ→ℂ := fun t => residue z pole/(t-pole)
  let pn : ℂ→ℂ := fun t => residue z (-pole)/(t-(-pole))
  have hp : AnalyticAt ℂ pp 0 := principal_analytic_zero z pole_ne_zero
  have hm : AnalyticAt ℂ pn 0 := principal_analytic_zero z (neg_ne_zero.mpr pole_ne_zero)
  have he : corrected z =ᶠ[𝓝 0] (kernel z-pp-pn) := by
    filter_upwards [eventually_ne_nhds (Ne.symm pole_ne_zero),
      eventually_ne_nhds (Ne.symm (neg_ne_zero.mpr pole_ne_zero))] with t hP hN
    exact corrected_eq hP hN
  have h := taylorPS_congr he
  rw [taylorPS_sub ((kernel_analyticAt_zero z).sub hp) hm,
    taylorPS_sub (kernel_analyticAt_zero z) hp,taylorPS_kernel z] at h
  have hc := congrArg (PowerSeries.coeff (R:=ℂ) n) h
  simp only [taylorPS,centeredGF,map_sub,PowerSeries.coeff_mk,pp,pn] at hc
  have hh := paired_principal_coefficient z hn
  linear_combination hc - hh
noncomputable def contourError (z : ℂ) (n : ℕ) : ℂ :=
  pole⁻¹ * ∮ t in C((0:ℂ),3*π), (1/t^(n+1))*corrected z t
theorem cauchy_corrected_coefficient (z : ℂ) (n : ℕ) :
    contourError z n = iteratedDeriv n (corrected z) 0 / ((Nat.factorial n : ℕ) : ℂ) := by
  have hdiff : DifferentiableOn ℂ (corrected z) (Metric.closedBall (0:ℂ) (3*π)) := by
    intro t ht
    have hr : ‖t‖≤3*π := by simpa [Metric.mem_closedBall,Complex.dist_eq] using ht
    exact (corrected_analyticAt z hr).differentiableAt.differentiableWithinAt
  have h := hdiff.circleIntegral_one_div_sub_center_pow_smul (by positivity : 0 < 3*π) n
  have hi : (∮ t in C((0:ℂ),3*π), (1/t^(n+1))*corrected z t) =
      pole*(iteratedDeriv n (corrected z) 0 / ((Nat.factorial n : ℕ) : ℂ)) := by
    simpa only [pole,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
      using h
  rw [contourError,hi,← mul_assoc,inv_mul_cancel₀ pole_ne_zero,one_mul]
theorem residue_extraction (z : ℂ) {n : ℕ} (hn : Even n) :
    value n z / ((Nat.factorial n : ℕ) : ℂ) =
      -2*(Complex.cos (2*(π:ℂ)*z)-1)/pole^n + contourError z n := by
  rw [cauchy_corrected_coefficient,corrected_coefficient z hn]
  ring
end H1.Ratio12
end

/- Source module: H1L2CauchyError. -/
section
namespace H1.Ratio12
open scoped Real Nat BigOperators Topology
open Metric Set
private noncomputable def weightedPole (a : ℂ) (n : ℕ) (t : ℂ) : ℂ :=
  (t^n)⁻¹*(t-a)⁻¹
private theorem sphere_ne_zero {R : ℝ} (hR : 0<R) {t : ℂ}
    (ht : t∈sphere (0:ℂ) R) : t≠0 := by
  intro hz
  have h : ‖t‖=R := by simpa only [mem_sphere_iff_norm,sub_zero] using ht
  rw [hz,norm_zero] at h
  linarith
private theorem sphere_ne_inside {R : ℝ} {a t : ℂ}
    (ha : ‖a‖<R) (ht : t∈sphere (0:ℂ) R) : t≠a := by
  intro h
  have h' : ‖t‖=R := by simpa only [mem_sphere_iff_norm,sub_zero] using ht
  rw [← h,h'] at ha
  exact (lt_irrefl _) ha
private theorem weight_continuous {R : ℝ} (hR : 0<R) (n : ℕ) :
    ContinuousOn (fun t : ℂ => (t^n)⁻¹) (sphere (0:ℂ) R) :=
  (by fun_prop : ContinuousOn (fun t : ℂ => t^n) (sphere (0:ℂ) R)).inv₀
    (fun _ ht => pow_ne_zero _ (sphere_ne_zero hR ht))
private theorem weightedPole_continuous {R : ℝ} (hR : 0<R) {a : ℂ} (ha : ‖a‖<R) (n : ℕ) :
    ContinuousOn (weightedPole a n) (sphere (0:ℂ) R) :=
  (weight_continuous hR n).mul
    ((by fun_prop : ContinuousOn (fun t : ℂ => t-a) (sphere (0:ℂ) R)).inv₀
      (fun _ ht=>sub_ne_zero.mpr (sphere_ne_inside ha ht)))
private theorem weight_integral {R : ℝ} (hR : 0<R) (n : ℕ) :
    (∮ t in C((0:ℂ),R), (t^(n+1))⁻¹) = if n=0 then pole else 0 := by
  by_cases h : n=0
  · simpa [h,pole] using circleIntegral.integral_sub_center_inv (0:ℂ) hR.ne'
  · have hz : (-((n+1:ℕ):ℤ)) ≠ -1 := by omega
    simpa only [if_neg h,sub_zero,zpow_neg,zpow_natCast] using
      circleIntegral.integral_sub_zpow_of_ne hz (0:ℂ) 0 R
private theorem weighted_pole_integral_zero {R : ℝ} (hR : 0<R) {a : ℂ}
    (ha₀ : a≠0) (ha : ‖a‖<R) (n : ℕ) :
    (∮ t in C((0:ℂ),R), weightedPole a (n+1) t) = 0 := by
  have hstep (j : ℕ) : a*(∮ t in C((0:ℂ),R), weightedPole a (j+1) t) =
      (∮ t in C((0:ℂ),R), weightedPole a j t) - (∮ t in C((0:ℂ),R), (t^(j+1))⁻¹) := by
    rw [← circleIntegral.integral_const_mul,← circleIntegral.integral_sub
      ((weightedPole_continuous hR ha j).circleIntegrable hR.le)
      ((weight_continuous hR (j+1)).circleIntegrable hR.le)]
    apply circleIntegral.integral_congr hR.le
    intro t ht
    have ht₀ := sphere_ne_zero hR ht
    have ht₁ := sub_ne_zero.mpr (sphere_ne_inside ha ht)
    change a*weightedPole a (j+1) t=weightedPole a j t-(t^(j+1))⁻¹
    unfold weightedPole
    rw [pow_succ]
    field_simp [ht₀,ht₁,pow_ne_zero j ht₀] <;> ring
  induction n with
  | zero =>
    have hb : (∮ t in C((0:ℂ),R), weightedPole a 0 t)=pole := by
      have ha' : a ∈ ball (0:ℂ) R := by simpa only [mem_ball_iff_norm,sub_zero] using ha
      simpa [weightedPole,pole] using circleIntegral.integral_sub_inv_of_mem_ball ha'
    have h := hstep 0
    rw [hb,weight_integral hR,if_pos rfl,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left ha₀
  | succ n hn =>
    have h := hstep (n+1)
    rw [hn,weight_integral hR,if_neg (by omega),sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left ha₀
theorem contourError_eq_raw (z : ℂ) (n : ℕ) :
    contourError z n = pole⁻¹ * ∮ t in C((0:ℂ),3*π), (1/t^(n+1))*kernel z t := by
  let R : ℝ := 3*π
  have hR : 0<R := by dsimp [R]; positivity
  have hp : ‖pole‖<R := by rw [pole_norm]; dsimp [R]; linarith [Real.pi_pos]
  have hn : ‖(-pole)‖<R := by simpa only [norm_neg] using hp
  let F : ℂ→ℂ := fun t => (t^(n+1))⁻¹*kernel z t
  let U : ℂ→ℂ := fun t => residue z pole * weightedPole pole (n+1) t
  let V : ℂ→ℂ := fun t => residue z (-pole) * weightedPole (-pole) (n+1) t
  have hK : ContinuousOn (kernel z) (sphere (0:ℂ) R) := by
    unfold kernel
    refine ContinuousOn.div (by unfold numerator; fun_prop) (by fun_prop) ?_
    intro t ht h
    have ht' : ‖t‖=3*π := by simpa only [R,mem_sphere_iff_norm,sub_zero] using ht
    have H := contour_exp_sub_one_lower ht'
    rw [h,norm_zero] at H
    norm_num at H
  have hF : CircleIntegrable F 0 R :=
    ((weight_continuous hR (n+1)).mul hK).circleIntegrable hR.le
  have hU : CircleIntegrable U 0 R :=
    (continuousOn_const.mul (weightedPole_continuous hR hp (n+1))).circleIntegrable hR.le
  have hV : CircleIntegrable V 0 R :=
    (continuousOn_const.mul (weightedPole_continuous hR hn (n+1))).circleIntegrable hR.le
  have hUz : (∮ t in C((0:ℂ),R), U t)=0 := by
    dsimp only [U]
    rw [circleIntegral.integral_const_mul,weighted_pole_integral_zero hR pole_ne_zero hp,mul_zero]
  have hVz : (∮ t in C((0:ℂ),R), V t)=0 := by
    dsimp only [V]
    rw [circleIntegral.integral_const_mul,
      weighted_pole_integral_zero hR (neg_ne_zero.mpr pole_ne_zero) hn,mul_zero]
  have hEq : (∮ t in C((0:ℂ),R), (1/t^(n+1))*corrected z t) =
      (∮ t in C((0:ℂ),R), F t-U t-V t) := by
    apply circleIntegral.integral_congr hR.le
    intro t ht
    change (1/t^(n+1))*corrected z t=F t-U t-V t
    rw [corrected_eq (sphere_ne_inside hp ht) (sphere_ne_inside hn ht)]
    unfold F U V weightedPole
    simp only [div_eq_mul_inv]
    ring
  change (∮ t in C((0:ℂ),R), (1/t^(n+1))*corrected z t) =
    (∮ t in C((0:ℂ),R), (F-U) t-V t) at hEq
  rw [circleIntegral.integral_sub (hF.sub hU) hV] at hEq
  change (∮ t in C((0:ℂ),R), (1/t^(n+1))*corrected z t) =
    (∮ t in C((0:ℂ),R), F t-U t) - (∮ t in C((0:ℂ),R), V t) at hEq
  rw [circleIntegral.integral_sub hF hU,hUz,hVz,sub_zero,sub_zero] at hEq
  unfold contourError
  simpa only [R,F,one_div] using congrArg (fun t : ℂ => pole⁻¹*t) hEq
theorem contour_error_norm_bound (z : ℂ) (n : ℕ) :
    ‖contourError z n‖ ≤ 2*(3*π)*(Real.exp ((3*π)*‖z‖)+1)/(3*π)^n := by
  let R : ℝ := 3*π
  have hR : 0<R := by dsimp [R]; positivity
  have hb (t : ℂ) (ht : t∈sphere (0:ℂ) R) :
      ‖(1/t^(n+1))*kernel z t‖ ≤ 2*R*(Real.exp (R*‖z‖)+1)/R^(n+1) := by
    have ht' : ‖t‖=R := by simpa only [mem_sphere_iff_norm,sub_zero] using ht
    have H := contour_numerator_bound (z:=z) (show ‖t‖=3*π from ht')
    rw [norm_mul,norm_div,norm_one,norm_pow,ht']
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right H (by positivity)
  have H := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hb
  rw [contourError_eq_raw]
  change ‖pole⁻¹ * (∮ t in C((0:ℂ),R), (1/t^(n+1))*kernel z t)‖ ≤
    2*R*(Real.exp (R*‖z‖)+1)/R^n
  calc
    _ ≤ R*(2*R*(Real.exp (R*‖z‖)+1)/R^(n+1)) := by simpa only [pole,smul_eq_mul] using H
    _ = _ := by rw [pow_succ]; field_simp [hR.ne']
theorem root_cosine_deficit_bound {z : ℂ} {n : ℕ} (hn : Even n) (hz : value n z=0) :
    ‖Complex.cos (2*(π:ℂ)*z)-1‖ ≤ (3*π)*(Real.exp ((3*π)*‖z‖)+1)*(2/3:ℝ)^n := by
  have h := residue_extraction z hn
  rw [hz,zero_div] at h
  have he : (2:ℂ)*(Complex.cos (2*(π:ℂ)*z)-1)/pole^n = contourError z n := by
    linear_combination h
  have hb := contour_error_norm_bound z n
  rw [←he,norm_div,norm_mul,norm_pow,pole_norm] at hb
  have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h2,div_le_iff₀ (by positivity : 0 < (2*π)^n)] at hb
  have heq : 2*(3*π)*(Real.exp ((3*π)*‖z‖)+1)/(3*π)^n*(2*π)^n =
      2*((3*π)*(Real.exp ((3*π)*‖z‖)+1)*(2/3:ℝ)^n) := by
    have hp : (2*π:ℝ)^n/(3*π)^n=(2/3:ℝ)^n := by
      rw [←div_pow]
      congr 1
      field_simp [Real.pi_ne_zero]
    calc
      _ = 2*(3*π)*(Real.exp ((3*π)*‖z‖)+1)*((2*π)^n/(3*π)^n) := by ring
      _ = _ := by rw [hp]; ring
  rw [heq] at hb
  linarith
end H1.Ratio12
end

/- Source module: H1L2LargeIm. -/
section
namespace H1.Ratio12
open scoped Real Nat BigOperators
theorem contour_ratio_small {M N : ℕ} (hM : 6≤M) (hN : 12*M≤N) {s : ℝ}
    (hs₀ : 0≤s) (hs : s≤(M:ℝ)/3+1/2) :
    (3*π)*(Real.exp ((3*π)*s)+1)*(2/3:ℝ)^N < 1 := by
  have hr : 3*π≤10 := by linarith [Real.pi_lt_d2]
  have he : Real.exp 1≤11/4 := by linarith [Real.exp_one_lt_d9]
  have he5 : Real.exp 5≤(11/4:ℝ)^5 := by
    rw [show Real.exp 5=(Real.exp 1)^5 by simpa using Real.exp_nat_mul 5 1]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he _
  have he3 : Real.exp 3≤(11/4:ℝ)^3 := by
    rw [show Real.exp 3=(Real.exp 1)^3 by simpa using Real.exp_nat_mul 3 1]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he _
  have he₁ : Real.exp (1/3)≤3/2 := by
    have h := Real.exp_bound_div_one_sub_of_interval (x := 1/3) (by norm_num) (by norm_num)
    rwa [show 1/(1-(1/3:ℝ))=3/2 by norm_num] at h
  have he₁₀ : Real.exp (10/3)≤32 := calc
    _ = Real.exp 3 * Real.exp (1/3) := by rw [←Real.exp_add]; congr 1; norm_num
    _ ≤ (11/4:ℝ)^3*(3/2:ℝ) :=
      mul_le_mul he3 he₁ (Real.exp_pos _).le (by norm_num)
    _ ≤ _ := by norm_num
  have hx : (3*π)*s ≤ 5+(M:ℝ)*(10/3) := calc
    _ ≤ 10*s := mul_le_mul_of_nonneg_right hr hs₀
    _ ≤ 10*((M:ℝ)/3+1/2) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by ring
  have hExp : Real.exp ((3*π)*s) ≤ (11/4:ℝ)^5*(32:ℝ)^M := calc
    _ ≤ Real.exp (5+(M:ℝ)*(10/3)) := Real.exp_le_exp.mpr hx
    _ = Real.exp 5*(Real.exp (10/3))^M := by rw [Real.exp_add,Real.exp_nat_mul]
    _ ≤ _ := mul_le_mul he5 (pow_le_pow_left₀ (Real.exp_pos _).le he₁₀ _) (by positivity) (by positivity)
  have hexp₁ : 1 ≤ Real.exp ((3*π)*s) := Real.one_le_exp (by positivity)
  have hBase : (32:ℝ)*(2/3:ℝ)^12 ≤ 1 := by norm_num
  calc
    _ ≤ 10*(2*Real.exp ((3*π)*s))*(2/3:ℝ)^(12*M) :=
      mul_le_mul (mul_le_mul hr (by linarith) (by positivity) (by norm_num))
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hN) (by positivity) (by positivity)
    _ ≤ (20*(11/4:ℝ)^5)*(32:ℝ)^M*(2/3:ℝ)^(12*M) := by
      have HP := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp
        (show (0:ℝ)≤20 by norm_num)) (show (0:ℝ)≤(2/3:ℝ)^(12*M) by positivity)
      nlinarith only [HP]
    _ = (20*(11/4:ℝ)^5)*((32:ℝ)*(2/3:ℝ)^12)^M := by rw [mul_pow,pow_mul]; ring
    _ ≤ (20*(11/4:ℝ)^5)*((32:ℝ)*(2/3:ℝ)^12)^6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hBase hM) (by positivity)
    _ < _ := by norm_num
theorem norm_cos_sub_one (w : ℂ) :
    ‖Complex.cos w-1‖ = Real.cosh w.im-Real.cos w.re := by
  have hcos :
      Complex.cos w =
        (((Real.cos w.re*Real.cosh w.im):ℝ):ℂ) -
        (((Real.sin w.re*Real.sinh w.im):ℝ):ℂ)*Complex.I := calc
    _ = Complex.cos ((w.re:ℂ)+(w.im:ℂ)*Complex.I) := congrArg Complex.cos (Complex.re_add_im w).symm
    _ = _ := by
      rw [Complex.cos_add_mul_I]
      simp only [Complex.ofReal_mul,Complex.ofReal_cos,Complex.ofReal_cosh,
        Complex.ofReal_sin,Complex.ofReal_sinh]
  have hRe : (Complex.cos w-1).re=Real.cos w.re*Real.cosh w.im-1 := by
    rw [hcos,Complex.sub_re,Complex.sub_re,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re]
    ring
  have hIm : (Complex.cos w-1).im= -(Real.sin w.re*Real.sinh w.im) := by
    rw [hcos,Complex.sub_im,Complex.sub_im,Complex.mul_im]
    simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_im]
    ring
  have hsq : ‖Complex.cos w-1‖^2=(Real.cosh w.im-Real.cos w.re)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,hRe,hIm]
    have hC := Real.cosh_sq_sub_sinh_sq w.im
    have hS := Real.sin_sq_add_cos_sq w.re
    nlinarith only [hC,hS,
      congrArg (fun a : ℝ => a*(Real.cosh w.im)^2) hS,
      congrArg (fun a : ℝ => a*(Real.sin w.re)^2) hC]
  have hC₁ : 1 ≤ Real.cosh w.im := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (Real.cosh_pos w.im).le (by decide : 2≠0)
    nlinarith [Real.cosh_sq w.im,sq_nonneg (Real.sinh w.im)]
  have hnonneg : 0≤Real.cosh w.im-Real.cos w.re :=
    sub_nonneg.mpr ((Real.cos_le_one _).trans hC₁)
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).elim id (fun h => by linarith [norm_nonneg (Complex.cos w-1)])
theorem cos_deficit_forces_imag {z : ℂ}
    (h : ‖Complex.cos (2*(π:ℂ)*z)-1‖<1) : |z.im|<1 := by
  let w : ℂ := 2*(π:ℂ)*z
  change ‖Complex.cos w-1‖<1 at h
  rw [norm_cos_sub_one] at h
  have him : w.im=(2*π)*z.im := by simp [w,Complex.mul_im]
  have hcos : Real.cos w.re ≤ 1 := Real.cos_le_one _
  by_contra! hn
  have hAbs : 4≤|w.im| := by
    rw [him,abs_mul,abs_of_pos Real.two_pi_pos]
    nlinarith [Real.two_le_pi,mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hn)]
  have hC : (5/2:ℝ)≤Real.cosh w.im := by
    rw [← Real.cosh_abs,Real.cosh_eq]
    linarith [Real.add_one_le_exp |w.im|, Real.exp_pos (-|w.im|)]
  linarith
theorem shared_root_im_small {k n : ℕ} (hk : 3≤k) (hn : Even n) (hGap : 12*(2*k)≤n)
    {z : ℂ} (h₁ : value (2*k) z=0) (h₂ : value n z=0) : |z.im|<1 := by
  have hrad := root_radius_value (by omega : 2≤k) h₁
  have hz : ‖z‖≤((2*k:ℕ):ℝ)/3+1/2 := calc
    _ = ‖(z-(1/2:ℂ))+(1/2:ℂ)‖ := by rw [sub_add_cancel]
    _ ≤ ‖z-(1/2:ℂ)‖+‖(1/2:ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by
      norm_num [norm_div]
      push_cast at hrad
      linarith
  exact cos_deficit_forces_imag ((root_cosine_deficit_bound hn h₂).trans_lt
    (contour_ratio_small (by omega) hGap (norm_nonneg z) hz))
end H1.Ratio12
end

/- Source module: H1L2FinalNumbers. -/
section
namespace H1.Ratio12
open Polynomial
open scoped Real Nat BigOperators
theorem value_reflect {n : ℕ} (hn : Even n) (z : ℂ) : value n (1-z)=value n z := by
  have h := congrArg (fun p : ℚ[X] => p.aeval z) (Polynomial.bernoulli_comp_one_sub_X n)
  have he : (Polynomial.bernoulli n).aeval (1-z) = (Polynomial.bernoulli n).aeval z := by
    simpa [aeval_comp,hn.neg_one_pow (α:=ℂ)] using h
  simp only [value,centeredPoly,map_sub,aeval_C,he]
theorem value_four (z : ℂ) : value 4 z = z^2*(z-1)^2 := by
  have hb₂ : _root_.bernoulli 2=1/6 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : (2:ℕ)≠1)]
    exact bernoulli'_two
  have hb₃ : _root_.bernoulli 3=0 :=
    bernoulli_eq_zero_of_odd ⟨1,by decide⟩ (by decide)
  norm_num [value,centeredPoly,Polynomial.bernoulli_def,Finset.sum_range_succ,hb₂,hb₃,
    _root_.bernoulli_one,aeval_monomial,Nat.choose]
  ring
theorem degree_four_roots {z : ℂ} (h : value 4 z=0) : z=0 ∨ z=1 := by
  rw [value_four] at h
  rcases mul_eq_zero.mp h with h|h
  · by_contra hh
    exact (pow_ne_zero _ (not_or.mp hh).1) h
  · by_contra hh
    exact (pow_ne_zero _ (sub_ne_zero.mpr (not_or.mp hh).2)) h
private theorem cast_le_pow_eleven_tenths {N : ℕ} (hN : 72≤N) :
    (N:ℝ)≤(11/10:ℝ)^N := by
  induction N,hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    have H : (72:ℝ)≤N := by exact_mod_cast hN
    rw [Nat.cast_succ,pow_succ]
    exact (show (N:ℝ)+1≤(N:ℝ)*(11/10) by linarith).trans
      (mul_le_mul_of_nonneg_right ih (by norm_num))
theorem final_shift_factorial_bound {N m : ℕ} (hN : 72≤N) :
    (2*π)^N / ((Nat.factorial N:ℕ):ℝ) * ((N:ℝ)*(m:ℝ)^N) ≤
      (19*(m:ℝ)/(N:ℝ))^N := by
  have hN' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hS := Real.sum_le_exp_of_nonneg hN'.le (N+1)
  have h1 : (N:ℝ)^N/((Nat.factorial N:ℕ):ℝ) ≤
      ∑ j ∈ Finset.range (N+1), (N:ℝ)^j/((Nat.factorial j:ℕ):ℝ) :=
    Finset.single_le_sum (f:=fun j : ℕ => (N:ℝ)^j/((Nat.factorial j:ℕ):ℝ))
      (fun j _=>by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N))
  have he := h1.trans hS
  let u : ℝ := (2*π)*(m:ℝ)/(N:ℝ)
  have hu : 0≤u := by dsimp [u]; positivity
  have hp : (11/10:ℝ)*(2*π)*Real.exp 1≤19 := calc
    _ ≤ (11/10:ℝ)*(2*(3.15:ℝ))*2.72 :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left Real.pi_lt_d2.le (by norm_num)) (by norm_num))
        (Real.exp_one_lt_d9.le.trans (by norm_num)) (Real.exp_pos _).le (by norm_num)
    _ ≤ _ := by norm_num
  calc
    _ = (N:ℝ)*u^N*((N:ℝ)^N/((Nat.factorial N:ℕ):ℝ)) := by
      dsimp [u]
      rw [div_pow,mul_pow]
      field_simp [hN'.ne',pow_ne_zero N hN'.ne']
      ring
    _ ≤ ((11/10:ℝ)^N*u^N)*Real.exp (N:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (cast_le_pow_eleven_tenths hN) (pow_nonneg hu _))
        he (by positivity) (by positivity)
    _ = (((11/10:ℝ)*(2*π)*Real.exp 1)*(m:ℝ)/(N:ℝ))^N := by
      rw [show Real.exp (N:ℝ)=(Real.exp (1:ℝ))^N by simpa using Real.exp_nat_mul N 1,
        ←mul_pow,←mul_pow]
      congr 1
      dsimp [u]
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity)) hN'.le) _
end H1.Ratio12
end

/- Source module: H1L2NearError. -/
section
namespace H1.Ratio12
open Metric Set
open scoped Real Nat BigOperators Topology Interval
private theorem circleIntegral_comp_neg (f : ℂ → ℂ) (R : ℝ) :
    (∮ t in C((0:ℂ),R), f (-t)) = -(∮ t in C((0:ℂ),R), f t) := by
  let g : ℝ→ℂ := fun θ => deriv (circleMap 0 R) θ • f (circleMap 0 R θ)
  have pg : Function.Periodic g (2*π) := by
    intro θ
    simp only [g,deriv_circleMap,periodic_circleMap 0 R θ]
  have hm (θ : ℝ) : circleMap 0 R (θ+π)=-(circleMap 0 R θ) := by
    rw [← circleMap_neg_radius]
    simp [circleMap_zero]
  have hshift : (∫ θ : ℝ in 0..2*π, g (θ+π)) = ∫ θ : ℝ in 0..2*π, g θ := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*π) π]
    simpa only [zero_add] using pg.intervalIntegral_add_eq π 0
  have hpoint : (fun θ : ℝ => deriv (circleMap 0 R) θ • f (-(circleMap 0 R θ))) =
      fun θ => -g (θ+π) := by
    funext θ
    simp only [g,deriv_circleMap,hm,smul_eq_mul,neg_mul,neg_neg]
  unfold circleIntegral
  rw [hpoint,intervalIntegral.integral_neg,hshift]
noncomputable def linearKernel (z t : ℂ) : ℂ := z*t^2/(Complex.exp t-1)
noncomputable def subtractedKernel (z t : ℂ) : ℂ :=
  t*(Complex.exp (z*t)-1-z*t)/(Complex.exp t-1)
theorem kernel_sub_linear (z t : ℂ) :
    kernel z t-linearKernel z t=subtractedKernel z t := by
  unfold kernel linearKernel subtractedKernel numerator
  simp only [div_eq_mul_inv]
  ring
private theorem sphere_radius {t : ℂ} (ht : t∈sphere (0:ℂ) (3*π)) : ‖t‖=3*π := by
  simpa only [mem_sphere_iff_norm,sub_zero] using ht
private theorem exp_sub_one_ne_zero {t : ℂ} (ht : ‖t‖=3*π) :
    Complex.exp t-1 ≠ 0 := by
  intro h
  have H := contour_exp_sub_one_lower ht
  rw [h,norm_zero] at H
  norm_num at H
private theorem nonzero_on_contour {t : ℂ} (ht : t∈sphere (0:ℂ) (3*π)) : t≠0 := by
  intro h
  have H := sphere_radius ht
  rw [h,norm_zero] at H
  linarith [Real.pi_pos]
private theorem weighted_linear_eq (z : ℂ) {n : ℕ} (hn : 2≤n) {t : ℂ} (ht : t≠0) :
    (1/t^(n+1))*linearKernel z t = z*(t^(n-1))⁻¹*(Complex.exp t-1)⁻¹ := by
  have he : n+1=(n-1)+2 := by omega
  unfold linearKernel
  simp only [div_eq_mul_inv,one_mul]
  rw [he,pow_add,mul_inv_rev]
  field_simp [ht,pow_ne_zero (n-1) ht]
theorem linear_integral_zero (z : ℂ) {n : ℕ} (hn : Even n) (h4 : 4≤n) :
    (∮ t in C((0:ℂ),3*π), (1/t^(n+1))*linearKernel z t)=0 := by
  let R := 3*π
  have hR : 0<R := by dsimp [R]; positivity
  let F : ℂ→ℂ := fun t => (1/t^(n+1))*linearKernel z t
  let G : ℂ→ℂ := fun t => z*(t^(n-1))⁻¹
  have hG : CircleIntegrable G 0 R :=
    (continuousOn_const.mul
      ((by fun_prop : ContinuousOn (fun t : ℂ => t^(n-1)) (sphere (0:ℂ) R)).inv₀
        (fun _ ht=>pow_ne_zero _ (nonzero_on_contour ht)))).circleIntegrable hR.le
  have hF : CircleIntegrable F 0 R := by
    apply ContinuousOn.circleIntegrable hR.le
    have hL : ContinuousOn (linearKernel z) (sphere (0:ℂ) R) := by
      unfold linearKernel
      exact ContinuousOn.div (by fun_prop) (by fun_prop)
        (fun _ ht=>exp_sub_one_ne_zero (sphere_radius ht))
    exact (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun _ ht=>pow_ne_zero _ (nonzero_on_contour ht))).mul hL
  have hG0 : (∮ t in C((0:ℂ),R), G t)=0 := by
    have hpow : (-((n-1:ℕ):ℤ))≠ -1 := by omega
    dsimp only [G]
    rw [circleIntegral.integral_const_mul]
    have h := circleIntegral.integral_sub_zpow_of_ne hpow (0:ℂ) 0 R
    rw [show (∮ t in C((0:ℂ),R), (t^(n-1))⁻¹)=0 by
      simpa only [sub_zero,zpow_neg,zpow_natCast] using h,mul_zero]
  have hsym : (∮ t in C((0:ℂ),R), F (-t)) = ∮ t in C((0:ℂ),R), F t+G t := by
    apply circleIntegral.integral_congr hR.le
    intro t ht
    have ht₀ := nonzero_on_contour ht
    have hden := exp_sub_one_ne_zero (sphere_radius ht)
    have hden' : (Complex.exp t)⁻¹-1≠0 := by
      rw [← Complex.exp_neg]
      exact exp_sub_one_ne_zero (by simpa only [norm_neg] using sphere_radius ht)
    have hx : (Complex.exp (-t)-1)⁻¹ = -1-(Complex.exp t-1)⁻¹ := by
      rw [Complex.exp_neg]
      let E := Complex.exp t
      have he : E≠0 := Complex.exp_ne_zero t
      have hD : E-1≠0 := hden
      have hh : E⁻¹-1=-(E-1)/E := by field_simp [he]; ring
      rw [hh,div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg]
      calc
        _ = -(E*(E-1)⁻¹) := by ring
        _ = -((E-1+1)*(E-1)⁻¹) := by congr 1; ring
        _ = _ := by rw [add_mul,mul_inv_cancel₀ hD,one_mul]; ring
    have hp : Odd (n-1) := by
      obtain ⟨d,hd⟩ := hn
      refine ⟨d-1,?_⟩
      omega
    change F (-t)=F t+G t
    unfold F G
    rw [weighted_linear_eq z (by omega) (neg_ne_zero.mpr ht₀),weighted_linear_eq z (by omega) ht₀,
      hp.neg_pow,inv_neg,hx]
    ring
  rw [circleIntegral_comp_neg,circleIntegral.integral_add hF hG,hG0,add_zero] at hsym
  change (∮ t in C((0:ℂ),R), F t)=0
  linear_combination -(1/2:ℂ)*hsym
theorem contourError_eq_subtracted (z : ℂ) {n : ℕ} (hn : Even n) (h4 : 4≤n) :
    contourError z n = pole⁻¹ * ∮ t in C((0:ℂ),3*π), (1/t^(n+1))*subtractedKernel z t := by
  let R := 3*π
  have hR : 0<R := by dsimp [R]; positivity
  rw [contourError_eq_raw]
  let F : ℂ→ℂ := fun t => (1/t^(n+1))*kernel z t
  let G : ℂ→ℂ := fun t => (1/t^(n+1))*linearKernel z t
  have hpow : ContinuousOn (fun t : ℂ => 1/t^(n+1)) (sphere (0:ℂ) R) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ ht=>pow_ne_zero _ (nonzero_on_contour ht))
  have hden : ∀ t∈sphere (0:ℂ) R, Complex.exp t-1≠0 :=
    fun _ ht=>exp_sub_one_ne_zero (sphere_radius ht)
  have hf : CircleIntegrable F 0 R := (hpow.mul
    (ContinuousOn.div (by unfold numerator; fun_prop) (by fun_prop) hden)).circleIntegrable hR.le
  have hg : CircleIntegrable G 0 R := (hpow.mul
    (ContinuousOn.div (by fun_prop) (by fun_prop) hden)).circleIntegrable hR.le
  have h : (∮ t in C((0:ℂ),R), (1/t^(n+1))*subtractedKernel z t) =
      (∮ t in C((0:ℂ),R),F t-G t) := by
    apply circleIntegral.integral_congr hR.le
    intro t ht
    change (1/t^(n+1))*subtractedKernel z t=F t-G t
    rw [← kernel_sub_linear]
    unfold F G
    ring
  rw [circleIntegral.integral_sub hf hg] at h
  have hg₀ : (∮ t in C((0:ℂ),R), G t)=0 := linear_integral_zero z hn h4
  rw [hg₀,sub_zero] at h
  change pole⁻¹*(∮ t in C((0:ℂ),R),F t) = pole⁻¹*(∮ t in C((0:ℂ),R), (1/t^(n+1))*subtractedKernel z t)
  rw [h]
theorem contour_error_quad_bound (z : ℂ) {n : ℕ} (hn : Even n) (h4 : 4≤n) :
    ‖contourError z n‖ ≤ 2*(3*π)^3*Real.exp ((3*π)*‖z‖)*‖z‖^2/(3*π)^n := by
  let R := 3*π
  have hR : 0<R := by dsimp [R]; positivity
  have h (t : ℂ) (ht : t∈sphere (0:ℂ) R) :
      ‖(1/t^(n+1))*subtractedKernel z t‖ ≤ 2*R^3*Real.exp (R*‖z‖)*‖z‖^2/R^(n+1) := by
    have hx := contour_subtracted_numerator_bound (z:=z) (sphere_radius ht)
    rw [norm_mul,norm_div,norm_one,norm_pow,show ‖t‖=R from sphere_radius ht,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right hx (by positivity)
  have H := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le h
  rw [contourError_eq_subtracted z hn h4]
  change ‖pole⁻¹*(∮ t in C((0:ℂ),R), (1/t^(n+1))*subtractedKernel z t)‖ ≤
    2*R^3*Real.exp (R*‖z‖)*‖z‖^2/R^n
  calc
    _ ≤ R*(2*R^3*Real.exp (R*‖z‖)*‖z‖^2/R^(n+1)) := by simpa only [pole,smul_eq_mul] using H
    _ = _ := by rw [pow_succ]; field_simp [hR.ne']; rw [pow_succ]; ring
end H1.Ratio12
end

/- Source module: H1L2NearNormalized. -/
section
namespace H1.Ratio12
open scoped Real BigOperators
private theorem norm_small_rectangle {w : ℂ} (hr : |w.re|≤1/2) (hi : |w.im|≤1) :
    ‖w‖≤6/5 := by
  have hR := pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hI := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hR hI
  have hN : ‖w‖^2 ≤ (6/5:ℝ)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith only [hR,hI]
  by_contra! h
  exact (not_lt_of_ge hN) (pow_lt_pow_left₀ h (by norm_num) (by decide))
theorem near_contour_constants {n : ℕ} (hn : 72≤n) {s : ℝ} (hs₀ : 0≤s) (hs : s≤6/5) :
    2*(3*π)^3*Real.exp ((3*π)*s)*(2/3:ℝ)^n≤1 := by
  have hr : 3*π≤10 := by linarith [Real.pi_lt_d2]
  have he : Real.exp 1≤11/4 := by linarith [Real.exp_one_lt_d9]
  have h12 : Real.exp 12≤(11/4:ℝ)^12 := calc
    _ = (Real.exp 1)^12 := by simp [← Real.exp_nat_mul]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le he _
  have hExp : Real.exp ((3*π)*s) ≤ (11/4:ℝ)^12 := by
    refine (Real.exp_le_exp.mpr ?_).trans h12
    have H := mul_le_mul hr hs hs₀ (by norm_num)
    linarith
  have hR3 : (3*π)^3≤(10:ℝ)^3 := pow_le_pow_left₀ (by positivity) hr _
  calc
    _ ≤ (2*(10:ℝ)^3*(11/4:ℝ)^12)*(2/3:ℝ)^72 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hR3 (by norm_num)) hExp
        (by positivity) (by positivity))
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by positivity) (by positivity)
    _ ≤ _ := by norm_num
theorem normalized_near_contour_error {w : ℂ} {n : ℕ} (hn : Even n) (h72 : 72≤n)
    (hr : |w.re|≤1/2) (hi : |w.im|≤1) :
    ‖contourError w n‖*(2*π)^n ≤ ‖w‖^2 := by
  have H := mul_le_mul_of_nonneg_right (contour_error_quad_bound w hn (by omega))
    (show (0:ℝ) ≤ (2*π)^n by positivity)
  have hRatio : (2*π:ℝ)^n/(3*π)^n=(2/3:ℝ)^n := by
    rw [←div_pow]
    congr 1
    field_simp [Real.pi_ne_zero]
  have hBound := near_contour_constants h72 (norm_nonneg w) (norm_small_rectangle hr hi)
  calc
    _ ≤ _ := H
    _ = (2*(3*π)^3*Real.exp ((3*π)*‖w‖)*(2/3:ℝ)^n)*‖w‖^2 := by
      rw [←hRatio]
      ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hBound (sq_nonneg ‖w‖)
private theorem abs_le_abs_sinh (x : ℝ) : |x|≤|Real.sinh x| := by
  by_cases hx : 0≤x
  · rw [abs_of_nonneg hx,abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx)]
    exact Real.self_le_sinh_iff.mpr hx
  · have h' : 0≤ -x := by linarith
    have H := Real.self_le_sinh_iff.mpr h'
    have hval : |x| = -x := abs_of_neg (lt_of_not_ge hx)
    have hsin : |Real.sinh x| = Real.sinh (-x) := by
      rw [Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr (by linarith))]
    rw [hval,hsin]
    exact H
theorem near_cosine_deficit_lower {w : ℂ} (hr : |w.re|≤1/2) :
    8*‖w‖^2 ≤ ‖Complex.cos (2*(π:ℂ)*w)-1‖ := by
  have harg : |π*w.re|≤π/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left (by simpa [div_eq_mul_inv] using hr) Real.pi_pos.le
  have ha := Real.mul_abs_le_abs_sin harg
  rw [abs_mul,abs_of_pos Real.pi_pos,
    show 2/π*(π*|w.re|)=2*|w.re| by field_simp [Real.pi_ne_zero]] at ha
  have hSin := pow_le_pow_left₀ (by positivity : 0≤2*|w.re|) ha 2
  rw [mul_pow,sq_abs,sq_abs] at hSin
  have hsb : 2*|w.im|≤|Real.sinh (π*w.im)| := calc
    _ ≤ π*|w.im| := mul_le_mul_of_nonneg_right Real.two_le_pi (abs_nonneg _)
    _ = |π*w.im| := by rw [abs_mul,abs_of_pos Real.pi_pos]
    _ ≤ _ := abs_le_abs_sinh _
  have hSinh := pow_le_pow_left₀ (by positivity : 0≤2*|w.im|) hsb 2
  rw [mul_pow,sq_abs,sq_abs] at hSinh
  rw [norm_cos_sub_one,Complex.sq_norm,Complex.normSq_apply]
  have hre : (2*(π:ℂ)*w).re=2*(π*w.re) := by simp [Complex.mul_re,mul_assoc]
  have him : (2*(π:ℂ)*w).im=2*(π*w.im) := by simp [Complex.mul_im,mul_assoc]
  rw [hre,him,Real.cos_two_mul,Real.cosh_two_mul,Real.cosh_sq]
  nlinarith only [hSin,hSinh,Real.sin_sq_add_cos_sq (π*w.re)]
theorem near_value_lower {w : ℂ} {n : ℕ} (hn : Even n) (h72 : 72≤n)
    (hr : |w.re|≤1/2) (hi : |w.im|≤1) :
    ‖w‖^2 ≤ (2*π)^n / ((Nat.factorial n:ℕ):ℝ) * ‖value n w‖ := by
  have hc := near_cosine_deficit_lower hr
  have hE := normalized_near_contour_error hn h72 hr hi
  have hh := residue_extraction w hn
  have hd : -(2:ℂ)*(Complex.cos (2*(π:ℂ)*w)-1)/pole^n =
      value n w / ((Nat.factorial n:ℕ):ℂ) - contourError w n := by
    linear_combination -hh
  have H := norm_sub_le (value n w / ((Nat.factorial n:ℕ):ℂ)) (contourError w n)
  rw [←hd,norm_div,norm_mul,norm_neg,show ‖(2:ℂ)‖=2 by norm_num,norm_pow,pole_norm,
    norm_div,Complex.norm_natCast] at H
  have H' := mul_le_mul_of_nonneg_right H (show 0≤(2*π)^n by positivity)
  rw [div_mul_cancel₀ _ (by positivity : (2*π)^n≠0),add_mul] at H'
  have hNorm : ‖value n w‖ / ((Nat.factorial n:ℕ):ℝ)*(2*π)^n =
      (2*π)^n / ((Nat.factorial n:ℕ):ℝ) * ‖value n w‖ := by ring
  rw [hNorm] at H'
  nlinarith only [H',hE,hc,sq_nonneg ‖w‖]
end H1.Ratio12
end

/- Source module: H1L2Complete. -/
section
namespace H1.Ratio12
open Polynomial
open scoped Real Nat
private theorem endpoint_if_right {k n : ℕ} (hk : 3≤k) (hn : Even n)
    (hgap : 12*(2*k)≤n) {z : ℂ} (hK : value (2*k) z=0) (hN : value n z=0)
    (hR : 1/2≤z.re) : z=1 := by
  have h72 : 72≤n := by omega
  have hI : |z.im|≤1 := (shared_root_im_small hk hn hgap hK hN).le
  let m := ⌊z.re+(1/2:ℝ)⌋₊
  let w := z-(m:ℂ)
  have hm : 1≤m := (Nat.one_le_floor_iff _).2 (by linarith)
  have hfloor : (m:ℝ)≤z.re+1/2 := Nat.floor_le (by linarith)
  have hceil : z.re+1/2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hre : w.re=z.re-(m:ℝ) := by simp [w,Complex.sub_re]
  have him : w.im=z.im := by simp [w,Complex.sub_im]
  have hwR : |w.re|≤1/2 := by rw [hre,abs_le]; constructor <;> linarith
  have hwI : |w.im|≤1 := by rwa [him]
  by_cases hm1 : m=1
  · have hrew : (1-z:ℂ)=-w := by simp [w,hm1]
    have hsmall := near_value_lower hn h72 (w:=1-z)
      (by simpa [hrew] using hwR) (by simpa [hrew] using hwI)
    rw [value_reflect hn,hN,norm_zero,mul_zero] at hsmall
    have hzero : (1-z:ℂ)=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (1-z:ℂ)])
    exact (sub_eq_zero.mp hzero).symm
  · have hm2 : 2≤m := by omega
    have hmv : (m:ℝ) ≤ ((2*k:ℕ):ℝ)/2 := by
      have hnorm := root_radius_value (by omega : 2≤k) hK
      have hrel := Complex.re_le_norm (z-(1/2:ℂ))
      have he : (z-(1/2:ℂ)).re=z.re-1/2 := by norm_num [Complex.sub_re,Complex.div_re]
      rw [he] at hrel
      have hk' : (3:ℝ)≤k := by exact_mod_cast hk
      push_cast at hnorm ⊢
      linarith
    let v : ℝ := (2*(m:ℝ))/((2*k:ℕ):ℝ)
    have hv0 : 0<v := by
      have : 0<m := by omega
      have : 0<2*k := by omega
      dsimp [v]
      positivity
    have hv1 : v≤1 := by
      have hpos : (0:ℝ)<((2*k:ℕ):ℝ) := by
        exact_mod_cast (show 0<2*k by omega)
      dsimp [v]
      apply (div_le_iff₀ hpos).2
      linarith
    have hz : w+(m:ℂ)=z := by simp [w]
    have hA : ‖w‖^2≤(19*(m:ℝ)/(n:ℝ))^n := calc
      _ ≤ _ := near_value_lower hn h72 hwR hwI
      _ ≤ (2*π)^n / ((Nat.factorial n:ℕ):ℝ) * ((n:ℝ)*(m:ℝ)^n) :=
        mul_le_mul_of_nonneg_left
          (shifted_root_upper (by omega) hm2 hwR hwI (by simpa only [hz] using hN))
          (by positivity)
      _ ≤ _ := final_shift_factorial_bound h72
    have hbase : 19*(m:ℝ)/(n:ℝ)≤(19/24:ℝ)*v := by
      have h1 : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      have h2 : (0:ℝ)<((2*k:ℕ):ℝ) := by exact_mod_cast (show 0<2*k by omega)
      have hG : (12:ℝ)*((2*k:ℕ):ℝ)≤n := by exact_mod_cast hgap
      have hh := mul_le_mul_of_nonneg_left hG (show (0:ℝ)≤m by positivity)
      dsimp [v]
      field_simp [h1.ne', h2.ne']
      nlinarith [hh]
    have hUpper := hA.trans (pow_le_pow_left₀ (by positivity) hbase n)
    have hlow := shifted_root_lower_of_splits hk hm2 hK
      (by simpa only [w] using hwR) (IsAlgClosed.splits _)
    have hlow' : (v/3)^(2*k)≤‖w‖ := by
      convert hlow using 2
      dsimp [v]
      ring
    have hh := pow_le_pow_left₀ (by positivity) hlow' 2
    have hLower : (v/3)^(2*(2*k))≤‖w‖^2 := by
      simpa [pow_mul, Nat.mul_comm 2 (2*k)] using hh
    have hcmp := final_exponential_comparison (show 2*k≠0 by omega) hgap hv0 hv1
    exact (not_lt_of_ge (hLower.trans hUpper) hcmp).elim
theorem complex_roots_only_endpoints_of_ratio12 {k n : ℕ} (hk : 2≤k) (hn : Even n)
    (hgap : 12*(2*k)≤n) {z : ℂ} (hK : value (2*k) z=0) (hN : value n z=0) :
    z=0 ∨ z=1 := by
  by_cases hkk : k=2
  · exact degree_four_roots (by simpa [hkk] using hK)
  · have hk3 : 3≤k := by omega
    by_cases hR : 1/2≤z.re
    · exact Or.inr (endpoint_if_right hk3 hn hgap hK hN hR)
    · have hEven : Even (2*k) := ⟨k,by omega⟩
      have hR' : 1/2≤(1-z:ℂ).re := by
        simp [Complex.sub_re]
        by_contra! h
        linarith
      have h' := endpoint_if_right hk3 hn hgap (by rwa [value_reflect hEven])
        (by rwa [value_reflect hn]) hR'
      exact Or.inl (by linear_combination -h')
end H1.Ratio12
end

/- Source module: H1NPRatioSplice. -/
section
noncomputable section
namespace H1.Nonendpoint
open Polynomial H1.NegFinite H1.EndpointDisks
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private theorem aeval_at_closureRat (x : TwoAdicClosure) (P : ℚ[X]) :
    (aeval x) P=P.eval₂ closureRat x := by
  rw [aeval_def,RingHom.ext_rat (algebraMap ℚ TwoAdicClosure) closureRat]
private theorem rational_minpoly_endpoint_transfer {x : TwoAdicClosure}
    (hx : IsAlgebraic ℚ x) (a : ℚ)
    (hA : (aeval ((algebraMap ℚ ℂ) a)) (minpoly ℚ x)=0) :
    x=(algebraMap ℚ TwoAdicClosure) a := by
  have hQ : (minpoly ℚ x).eval a=0 := by
    rw [aeval_def,eval₂_at_apply] at hA
    exact (algebraMap ℚ ℂ).injective (hA.trans (map_zero _).symm)
  have hV : (aeval ((algebraMap ℚ TwoAdicClosure) a)) (minpoly ℚ x)=0 := by
    rw [aeval_def,eval₂_at_apply,hQ,map_zero]
  have hEq := minpoly.eq_of_root hx hV
  rw [minpoly.eq_X_sub_C] at hEq
  have hX := minpoly.aeval ℚ x
  rw [←hEq,map_sub,aeval_X,aeval_C] at hX
  exact sub_eq_zero.mp hX
private theorem ratio_of_nonendpoint_common_root {M N : ℕ} (hM : 4 ≤ M)
    (heM : Even M) (heN : Even N) (x : TwoAdicClosure) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hxM : (rationalP M).eval₂ closureRat x=0) (hxN : (rationalP N).eval₂ closureRat x=0) :
    N < 12*M := by
  by_contra! hRatio
  have h₁ : (aeval x) (rationalP M)=0 := by rwa [aeval_at_closureRat]
  have h₂ : (aeval x) (rationalP N)=0 := by rwa [aeval_at_closureRat]
  have hxalg : IsAlgebraic ℚ x := ⟨rationalP M,rationalP_even_ne_zero M hM heM,h₁⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (minpoly ℚ x)
    (minpoly.degree_pos hxalg.isIntegral).ne'
  obtain ⟨R,hR⟩ := minpoly.dvd ℚ x h₁
  obtain ⟨S,hS⟩ := minpoly.dvd ℚ x h₂
  have hzM : H1.Ratio12.value M z=0 := by
    rw [H1.Ratio12.value_eq_eval₂]
    change (rationalP M).eval₂ (algebraMap ℚ ℂ) z=0
    rw [←aeval_def,hR,map_mul,hz,zero_mul]
  have hzN : H1.Ratio12.value N z=0 := by
    rw [H1.Ratio12.value_eq_eval₂]
    change (rationalP N).eval₂ (algebraMap ℚ ℂ) z=0
    rw [←aeval_def,hS,map_mul,hz,zero_mul]
  obtain ⟨k,hk⟩ := heM
  have hk' : M=2*k := by omega
  have hGap : 12*(2*k) ≤ N := by simpa only [←hk'] using hRatio
  rw [hk'] at hzM
  rcases H1.Ratio12.complex_roots_only_endpoints_of_ratio12 (by omega) heN hGap hzM hzN
    with h0 | h1
  · apply hx0
    simpa only [map_zero] using rational_minpoly_endpoint_transfer hxalg 0
      (by simpa only [map_zero,h0] using hz)
  · apply hx1
    simpa only [map_one] using rational_minpoly_endpoint_transfer hxalg 1
      (by simpa only [map_one,h1] using hz)
theorem remaining_centered_common_root {M N : ℕ} (hM : 4 ≤ M) (hMN : M < N)
    (heM : Even M) (heN : Even N) (x : TwoAdicClosure) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hxM : (rationalP M).eval₂ closureRat x=0) (hxN : (rationalP N).eval₂ closureRat x=0) :
    N < 12*M ∧ padicValNat 2 M=padicValNat 2 N ∧
      ∃ U : closureO, (U:TwoAdicClosure)=x ∧ red U ≠ 0 ∧ red U ≠ 1 := by
  have hN : 4 ≤ N := by omega
  have hRatio := ratio_of_nonendpoint_common_root hM heM heN x hx0 hx1 hxM hxN
  have hEq : padicValNat 2 M=padicValNat 2 N := by
    by_contra hne
    rcases centered_common_unequal_only_endpoints hM hN heM heN hne x hxM hxN with h0|h1
    · exact hx0 h0
    · exact hx1 h1
  have hInt : 0 ≤ closureVal x := by
    by_contra! hneg
    exact no_common_negative_even_under_ratio (by omega) hMN heM heN
      (fun _ _ => hRatio) x hneg hxM hxN
  let U : closureO := ⟨x,(mem_closureO x).mpr hInt⟩
  have hEndpoint (hp : 0 < closureVal x ∨ 0 < closureVal (1-x)) : False := by
    rcases centered_common_endpoint_disks hM hN heM heN hMN.ne x hp hxM hxN with h0|h1
    · exact hx0 h0
    · exact hx1 h1
  refine ⟨hRatio,hEq,U,rfl,?_,?_⟩
  · intro h0
    exact hEndpoint (Or.inl ((red_eq_zero_iff_val_pos U).mp h0))
  · intro h1
    apply hEndpoint
    right
    apply (red_eq_zero_iff_val_pos (1-U)).mp
    rw [map_sub,map_one,h1,sub_self]
theorem centered_rational_endpoint_multiplicities {M N : ℕ}
    (hM : 4 ≤ M) (hN : 4 ≤ N) (heM : Even M) (heN : Even N) :
    (rationalP M).rootMultiplicity 0=2 ∧ (rationalP M).rootMultiplicity 1=2 ∧
    (rationalP N).rootMultiplicity 0=2 ∧ (rationalP N).rootMultiplicity 1=2 :=
  ⟨rootMultiplicity_rationalP_zero M hM heM, rootMultiplicity_rationalP_one M hM heM,
    rootMultiplicity_rationalP_zero N hN heN, rootMultiplicity_rationalP_one N hN heN⟩
end H1.Nonendpoint
end
end

/- Source module: H1LocalizedLeaf. -/
section
noncomputable section
namespace H1.LocalizedLeaf
open Polynomial H1.NegFinite H1.EndpointDisks H1.Nonendpoint
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Algebra.IsAlgebraic ℚ_[2] TwoAdicClosure := AlgebraicClosure.isAlgebraic _
theorem spectral_unit_of_closureVal_zero (x : TwoAdicClosure) (hx : x ≠ 0)
    (hV : closureVal x = 0) : spectralNorm ℚ_[2] TwoAdicClosure x = 1 := by
  have hV' := hV
  rw [closureVal_of_ne_zero hx, ←WithTop.coe_zero] at hV'
  have hE : closureExponent x = 0 := WithTop.coe_injective hV'
  let p := minpoly ℚ_[2] x
  have hxInt : IsIntegral ℚ_[2] x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hp0 : p.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hxInt hx
  have hpPos : 0 < p.natDegree := minpoly.natDegree_pos hxInt
  have hd : (p.natDegree : ℚ) ≠ 0 := by exact_mod_cast hpPos.ne'
  have hQ : ((p.coeff 0).valuation : ℚ) / (p.natDegree:ℚ) = 0 := hE
  have hZero : (p.coeff 0).valuation = 0 := by
    have he := (div_eq_zero_iff.mp hQ).resolve_right hd
    exact_mod_cast he
  rw [show spectralNorm ℚ_[2] TwoAdicClosure x =
    ‖p.coeff 0‖ ^ (1 / (p.natDegree:ℝ)) from
      spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow _ _ _,
    Padic.norm_eq_zpow_neg_valuation hp0,hZero,neg_zero,zpow_zero,Real.one_rpow]
theorem spectral_unit_of_nonzero_residue (x : closureO) (hR : red x ≠ 0) :
    spectralNorm ℚ_[2] TwoAdicClosure (x:TwoAdicClosure) = 1 := by
  have hV0 : 0 ≤ closureVal (x:TwoAdicClosure) :=
    (mem_closureO _).mp x.property
  have hV1 : closureVal (x:TwoAdicClosure) ≤ 0 := by
    by_contra! hh
    exact hR ((red_eq_zero_iff_val_pos x).mpr hh)
  have hx0 : (x:TwoAdicClosure) ≠ 0 := by
    intro hz
    have h : x=0 := Subtype.ext hz
    exact hR (by rw [h,map_zero])
  exact spectral_unit_of_closureVal_zero _ hx0 (le_antisymm hV1 hV0)
private theorem aeval_rat_eval (x : TwoAdicClosure) (p : ℚ[X]) :
    (aeval x) p = p.eval₂ closureRat x := by
  rw [aeval_def,RingHom.ext_rat (algebraMap ℚ TwoAdicClosure) closureRat]
set_option maxHeartbeats 300000 in
theorem checked : OMA.R_mo_490214_R1_H1_R1.H1 := by
  intro M N hM hMN heM heN x hxM hxN hx0 hx1
  have hM' : (rationalP M).eval₂ closureRat x=0 := by
    rw [←aeval_rat_eval]
    exact hxM
  have hN' : (rationalP N).eval₂ closureRat x=0 := by
    rw [←aeval_rat_eval]
    exact hxN
  obtain ⟨hRatio,hEqual,z,hz,hz0,hz1⟩ :=
    remaining_centered_common_root hM hMN heM heN x hx0 hx1 hM' hN'
  have hn : red (1-z) ≠ 0 := by
    rw [map_sub,map_one,sub_ne_zero]
    exact Ne.symm hz1
  have hZ : spectralNorm ℚ_[2] TwoAdicClosure (z:TwoAdicClosure) = 1 :=
    spectral_unit_of_nonzero_residue z hz0
  have hW : spectralNorm ℚ_[2] TwoAdicClosure (1-(z:TwoAdicClosure)) = 1 :=
    spectral_unit_of_nonzero_residue (1-z) hn
  rw [hz] at hZ hW
  exact ⟨hRatio,hEqual,hZ,hW⟩
end H1.LocalizedLeaf
end
end

theorem OMA.solution : OMA.R_mo_490214_R1_H1_R1.H1 := H1.LocalizedLeaf.checked
