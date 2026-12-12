import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H2_R1

-- Step RiemannHypothesis.robin_criterion.R1.H2.R1.H2: Robin's inequality for every n > 5040 implies the Riemann Hypothesis, given H1
-- Submitted by @ASamSam. This file is not original work: it is copied, declaration by declaration, from
--   Robin1984 by Jonas Whidden, https://github.com/kimihiro64/Robin1984 (commit e3697139), Apache-2.0: 26 modules
--   PrimeNumberTheoremAnd by Alex Kontorovich, Terence Tao and contributors, https://github.com/AlexKontorovich/PrimeNumberTheoremAnd (as forked by Robin1984, https://github.com/kimihiro64/PrimeNumberTheoremAnd, commit f8f58c7), Apache-2.0: 2 modules
-- under the Apache License 2.0 (http://www.apache.org/licenses/LICENSE-2.0). Notices of the source files used:
--   Copyright (c) 2026 Jonas Whidden. All rights reserved.
--   Authors: Jonas Whidden
-- Changes made in copying (by a script, so that the site's checker can compile it on Mathlib alone):
--   - comments and blueprint marks (LeanArchitect) removed
--   - `attribute` commands removed
--   - attributes other than @[simp] and `set_option`s other than maxHeartbeats removed
--   - 1 proofs that relied on a removed attribute or option, or that became ambiguous with all of Mathlib imported, repaired by hand (listed in the pull request)
--   - the theorem the reduction takes as hypothesis H1 is a class whose instance the solution builds; the declarations resting on it take it with `variable [..] in`
--   - 486 declaration names that are not Mathlib's shortened to Q... to fit the size limit of one file (the table is in the pull request)

open Chebyshev Real Finset Nat MeasureTheory Filter Asymptotics in
class RS_prime.pntFact : Prop where
  out : ∃ C ≥ 0, ∀ x ≥ 2, |θ x - x| ≤ C * x / log x ^ 2

section
namespace Robin1984.Core
noncomputable def Q7r (n : Nat) : Nat :=
  ArithmeticFunction.sigma 1 n
noncomputable def Q4z (n : Nat) : Prop :=
  (Q7r n : Real) <
    Real.exp Real.eulerMascheroniConstant * (n : Real) *
      Real.log (Real.log (n : Real))
noncomputable def Q7z : Prop :=
  forall n : Nat, 5040 < n -> Q4z n
end Robin1984.Core
namespace Robin1984
end Robin1984
end
section
namespace Robin1984
noncomputable def Q4e (n : Nat) : Real :=
  (Core.Q7r n : Real) / (n : Real)
noncomputable def Q2w (n : Nat) : Real :=
  Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : Real))
theorem Qb3
    {n : Nat} (hnCut : 5040 < n) :
    0 < Q2w n := by
  unfold Q2w
  have hnPos : (0 : Real) < (n : Real) := by
    exact_mod_cast (Nat.zero_lt_of_lt hnCut)
  have hlogGtOne : (1 : Real) < Real.log (n : Real) := by
    rw [Real.lt_log_iff_exp_lt hnPos]
    exact lt_trans Real.exp_one_lt_three
      (by exact_mod_cast (by omega : 3 < n))
  have hloglogPos : 0 < Real.log (Real.log (n : Real)) :=
    Real.log_pos hlogGtOne
  positivity
theorem Qan
    {n : Nat} (hnCut : 5040 < n) :
    Real.log (Q2w n) =
      Real.eulerMascheroniConstant +
        Real.log (Real.log (Real.log (n : Real))) := by
  unfold Q2w
  have hnPos : (0 : Real) < (n : Real) := by
    exact_mod_cast (Nat.zero_lt_of_lt hnCut)
  have hlogGtOne : (1 : Real) < Real.log (n : Real) := by
    rw [Real.lt_log_iff_exp_lt hnPos]
    exact lt_trans Real.exp_one_lt_three
      (by exact_mod_cast (by omega : 3 < n))
  have hloglogPos : 0 < Real.log (Real.log (n : Real)) :=
    Real.log_pos hlogGtOne
  rw [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hloglogPos), Real.log_exp]
theorem Q8t
    {n : Nat} (hn : 0 < n) :
    Core.Q4z n <-> Q4e n < Q2w n := by
  unfold Core.Q4z Q4e Q2w
  have hnReal : (0 : Real) < (n : Real) := by exact_mod_cast hn
  constructor
  . intro h
    have hdiv := div_lt_div_of_pos_right h hnReal
    have hright :
        (Real.exp Real.eulerMascheroniConstant * (n : Real) *
            Real.log (Real.log (n : Real))) / (n : Real) =
          Real.exp Real.eulerMascheroniConstant *
            Real.log (Real.log (n : Real)) := by
      field_simp [hnReal.ne']
    simpa [Q4e, Q2w, hright] using hdiv
  . intro h
    have hmul := mul_lt_mul_of_pos_right h hnReal
    have hleft :
        ((Core.Q7r n : Real) / (n : Real)) * (n : Real) =
          (Core.Q7r n : Real) := by
      field_simp [hnReal.ne']
    have hright :
        (Real.exp Real.eulerMascheroniConstant *
            Real.log (Real.log (n : Real))) * (n : Real) =
          Real.exp Real.eulerMascheroniConstant * (n : Real) *
            Real.log (Real.log (n : Real)) := by
      ring
    simpa [Q4e, Q2w, hleft, hright] using hmul
theorem Qd1 {n : Nat} (hn : 0 < n) :
    0 < Core.Q7r n := by
  unfold Core.Q7r
  exact ArithmeticFunction.sigma_pos 1 n (Nat.ne_of_gt hn)
theorem Qdb {n : Nat} (hn : 0 < n) :
    0 < Q4e n := by
  unfold Q4e
  exact div_pos
    (by exact_mod_cast Qd1 hn)
    (by exact_mod_cast hn)
end Robin1984
end
section
namespace Robin1984
def Q5x (P : ℕ) : Finset ℕ :=
  (Finset.range (P + 1)).filter Nat.Prime
end Robin1984
end
section
namespace Robin1984
end Robin1984
namespace Robin1984
noncomputable def Qs (p j : Nat) : Real :=
  - Real.log (1 - (p : Real) ^ (-(j + 1 : Int)))
theorem Q7d
    {p : Nat} (hp : 1 < (p : Real)) {j : Nat} (hj : 0 < j) :
    0 < 1 - (p : Real) ^ (-(j : Int)) := by
  have hp_nonneg : 0 <= (p : Real) := le_of_lt (lt_trans zero_lt_one hp)
  have hpow_gt_one : 1 < (p : Real) ^ j := by
    exact (one_lt_pow_iff_of_nonneg hp_nonneg hj.ne').mpr hp
  have hinv_lt_one : ((p : Real) ^ j)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hpow_gt_one
  rw [zpow_neg, zpow_natCast]
  exact sub_pos.mpr hinv_lt_one
theorem Q7c
    {p k : Nat} (hp : 1 < (p : Real)) :
    Qs p 0 - Qs p k =
      Real.log
        (((Finset.range (k + 1)).sum (fun i => (p : Real) ^ i)) /
          ((p : Real) ^ k)) := by
  have hA : 0 < 1 - (p : Real) ^ (-(k + 1 : Int)) := by
    simpa using
      Q7d (p := p) hp (j := k + 1)
        (Nat.succ_pos k)
  have hB : 0 < 1 - (p : Real) ^ (-(1 : Int)) := by
    simpa using
      Q7d (p := p) hp (j := 1)
        (by norm_num : 0 < 1)
  have hlog :
      Qs p 0 - Qs p k =
        Real.log
          (((1 - (p : Real) ^ (-(k + 1 : Int))) /
            (1 - (p : Real) ^ (-(1 : Int))))) := by
    dsimp [Qs]
    rw [Real.log_div (ne_of_gt hA) (ne_of_gt hB)]
    ring
  rw [hlog]
  apply congrArg Real.log
  have hp_pos : 0 < (p : Real) := lt_trans zero_lt_one hp
  have hp0 : (p : Real) ≠ 0 := ne_of_gt hp_pos
  have hp1 : (p : Real) ≠ 1 := ne_of_gt hp
  have hz : (p : Real) ^ ((k : Int) + 1) = (p : Real) ^ (k + 1) := by
    simpa using zpow_natCast (p : Real) (k + 1)
  rw [geom_sum_eq hp1]
  rw [zpow_neg, zpow_neg, hz]
  norm_num
  field_simp [hp0, hp1]
  ring
theorem Q67
    {n : Nat} (hn : n ≠ 0) :
    n.factorization.sum
        (fun p k =>
          Qs p 0 - Qs p k) =
      Real.log (Q4e n) := by
  classical
  let localGain : Nat → Real := fun p =>
    ((Finset.range (n.factorization p + 1)).sum
        (fun i => (p : Real) ^ i)) /
      ((p : Real) ^ n.factorization p)
  have hsum :
      n.factorization.sum
          (fun p k =>
            Qs p 0 - Qs p k) =
        ∑ p ∈ n.factorization.support, Real.log (localGain p) := by
    rw [Finsupp.sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpPrime : Nat.Prime p :=
      Nat.prime_of_mem_primeFactors (by
        simpa [Nat.support_factorization] using hp)
    have hpReal : 1 < (p : Real) := by exact_mod_cast hpPrime.one_lt
    simp [localGain,
      Q7c
        (p := p) (k := n.factorization p) hpReal]
  have hlocal_ne :
      ∀ p ∈ n.factorization.support, localGain p ≠ 0 := by
    intro p hp
    have hpPrime : Nat.Prime p :=
      Nat.prime_of_mem_primeFactors (by
        simpa [Nat.support_factorization] using hp)
    have hp_pos : 0 < (p : Real) := by exact_mod_cast hpPrime.pos
    have hden : (p : Real) ^ n.factorization p ≠ 0 :=
      pow_ne_zero _ (ne_of_gt hp_pos)
    have hnum_pos :
        0 <
          (Finset.range (n.factorization p + 1)).sum
            (fun i => (p : Real) ^ i) := by
      refine Finset.sum_pos (fun i _hi => pow_pos hp_pos i) ?_
      exact ⟨0, by simp⟩
    dsimp [localGain]
    exact div_ne_zero (ne_of_gt hnum_pos) hden
  have hprod_log :
      (∑ p ∈ n.factorization.support, Real.log (localGain p)) =
        Real.log (∏ p ∈ n.factorization.support, localGain p) :=
    (Real.log_prod hlocal_ne).symm
  rw [hsum, hprod_log]
  apply congrArg Real.log
  unfold Q4e
  have hsigma :
      (Robin1984.Core.Q7r n : Real) =
        ∏ p ∈ n.factorization.support,
          (Finset.range (n.factorization p + 1)).sum
            (fun i => (p : Real) ^ i) := by
    have h :=
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
        (k := 1) (n := n) hn
    unfold Robin1984.Core.Q7r
    rw [h]
    simp [Nat.support_factorization]
  have hnprod :
      (n : Real) =
        ∏ p ∈ n.factorization.support,
          (p : Real) ^ n.factorization p := by
    have hNat :
        (∏ p ∈ n.factorization.support, p ^ n.factorization p) = n := by
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn
    exact_mod_cast hNat.symm
  rw [hsigma, hnprod]
  dsimp [localGain]
  rw [Finset.prod_div_distrib]
end Robin1984
end
section
namespace Robin1984
open MeasureTheory
noncomputable section
theorem Q6e
    {P p : Nat} (hp : Nat.Prime p) :
    (Nat.lcmUpto P).factorization p <= 1 ↔ P < p ^ 2 := by
  rw [Nat.factorization_lcmUpto P hp]
  constructor
  · intro hLog
    have hTop := Nat.lt_pow_succ_log_self hp.one_lt P
    exact lt_of_lt_of_le hTop
      (pow_le_pow_right' hp.one_lt.le (by omega))
  · intro hSq
    have hLog : p.log P < 2 :=
      Nat.log_lt_of_lt_pow' (by norm_num) hSq
    omega
theorem Qbl
    {z : Real} (hzNonneg : 0 <= z) (hzHalf : z <= 1 / 2) :
    -Real.log (1 - z) <= 2 * z := by
  have hDenPos : 0 < 1 - z := by linarith
  have hLog :
      Real.log ((1 - z)⁻¹) <= (1 - z)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hDenPos)
  have hLogEq : Real.log ((1 - z)⁻¹) = -Real.log (1 - z) := by
    rw [Real.log_inv]
  have hFrac : (1 - z)⁻¹ - 1 = z / (1 - z) := by
    field_simp [ne_of_gt hDenPos]
    ring
  have hTwoDen : 1 <= 2 * (1 - z) := by linarith
  have hScaled : z <= z * (2 * (1 - z)) := by
    simpa using mul_le_mul_of_nonneg_left hTwoDen hzNonneg
  have hRatio : z / (1 - z) <= 2 * z := by
    apply (div_le_iff₀ hDenPos).2
    nlinarith
  rw [hLogEq, hFrac] at hLog
  exact hLog.trans hRatio
theorem Q4r
    {p k : Nat} (hp : Nat.Prime p) :
    Qs p k <=
      2 * ((p : Real)⁻¹) ^ (k + 1) := by
  let x : Real := (p : Real)⁻¹
  let z : Real := x ^ (k + 1)
  have hpReal : 2 <= (p : Real) := by exact_mod_cast hp.two_le
  have hpPos : 0 < (p : Real) := by positivity
  have hxNonneg : 0 <= x := by dsimp [x]; positivity
  have hxHalf : x <= 1 / 2 := by
    dsimp [x]
    simpa [one_div] using (inv_le_inv₀ hpPos (by norm_num)).2 hpReal
  have hxOne : x <= 1 := hxHalf.trans (by norm_num)
  have hzNonneg : 0 <= z := by dsimp [z]; positivity
  have hzLeX : z <= x := by
    dsimp [z]
    simpa using
      (pow_le_pow_of_le_one hxNonneg hxOne (by omega : 1 <= k + 1))
  have hzHalf : z <= 1 / 2 := hzLeX.trans hxHalf
  have hLog := Qbl hzNonneg hzHalf
  unfold Qs
  have hExp : -((k : Int) + 1) = -((k + 1 : Nat) : Int) := by omega
  rw [hExp, zpow_neg, zpow_natCast]
  simpa [z, x, inv_pow] using hLog
theorem Q89
    {P p : Nat} (hP : 0 < P) (hp : Nat.Prime p) :
    Qs p ((Nat.lcmUpto P).factorization p) <=
      2 / (P : Real) := by
  let k := p.log P
  have hGeneric :=
    Q4r (p := p) (k := k) hp
  have hTop : P < p ^ (k + 1) := by
    simpa [k] using Nat.lt_pow_succ_log_self hp.one_lt P
  have hPRealPos : 0 < (P : Real) := by exact_mod_cast hP
  have hPowCast :
      ((p : Real)⁻¹) ^ (k + 1) =
        (((p ^ (k + 1) : Nat) : Real))⁻¹ := by
    rw [inv_pow]
    norm_cast
  have hInv :
      (((p ^ (k + 1) : Nat) : Real))⁻¹ <= (P : Real)⁻¹ :=
    inv_anti₀ hPRealPos (by exact_mod_cast hTop.le)
  rw [Nat.factorization_lcmUpto P hp]
  dsimp [k] at hGeneric hPowCast ⊢
  rw [hPowCast] at hGeneric
  exact hGeneric.trans (by simpa [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hInv (by norm_num : (0 : Real) <= 2))
end
end Robin1984
end
section
namespace Real
open Filter Asymptotics
theorem Qbv : (fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)) := by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp
end Real
section Issue1584
open MeasureTheory Set Filter Topology
private lemma Q99 :
    IntegrableOn (fun v : ℝ => Real.log v * Real.exp (-v)) (Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · 
    have hlog : IntegrableOn (fun v : ℝ => Real.log v) (Ioc 0 1) volume := by
      have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)] at this
    apply Integrable.mono' hlog.norm
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      have h2 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv.1])
      rw [h1]
      nlinarith [abs_nonneg (Real.log v), Real.exp_pos (-v)]
  · 
    have hexp : IntegrableOn (fun v : ℝ => (2 : ℝ) * Real.exp ((-1/2) * v)) (Ioi 1) volume := by
      exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 1).const_mul 2
    apply Integrable.mono' hexp
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1 : (1 : ℝ) ≤ v := le_of_lt hv
      have hvpos : (0 : ℝ) < v := by linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hlogabs : |Real.log v| = Real.log v :=
        abs_of_nonneg (Real.log_nonneg hv1)
      have hexpabs : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      rw [hlogabs, hexpabs]
      
      have hlogv : Real.log v ≤ v := (Real.log_le_sub_one_of_pos hvpos).trans (by linarith)
      
      have hvexp : v ≤ 2 * Real.exp (v/2) := by
        have := Real.add_one_le_exp (v/2)
        nlinarith [Real.exp_pos (v/2)]
      
      have hstep : Real.log v * Real.exp (-v) ≤ 2 * Real.exp (v/2) * Real.exp (-v) := by
        apply mul_le_mul_of_nonneg_right (hlogv.trans hvexp) (le_of_lt (Real.exp_pos _))
      have heq : 2 * Real.exp (v/2) * Real.exp (-v) = 2 * Real.exp ((-1/2) * v) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      rw [heq] at hstep
      exact hstep
private lemma Q9k :
    ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) = deriv Real.Gamma 1 := by
  set I : ℝ := ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) with hI
  
  have h1 := Complex.hasDerivAt_GammaIntegral (s := (1 : ℂ)) (by norm_num)
  
  have hval : (∫ t : ℝ in Ioi 0, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t))))
      = (I : ℂ) := by
    have key : ∀ t : ℝ, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t)))
        = ((Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
      intro t
      rw [sub_self, Complex.cpow_zero, one_mul, Complex.ofReal_mul]
    simp_rw [key]
    rw [integral_complex_ofReal, hI]
  rw [hval] at h1
  
  have h2 : HasDerivAt Complex.Gamma (I : ℂ) 1 := by
    apply h1.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by norm_num)] with z hz
    exact Complex.Gamma_eq_integral hz
  
  have h3 := h2.real_of_complex
  have h4 : HasDerivAt Real.Gamma I 1 := by
    have hcongr : (fun x : ℝ => (Complex.Gamma ↑x).re) = Real.Gamma := by
      funext x
      rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    rw [hcongr, Complex.ofReal_re] at h3
    exact h3
  rw [← h4.deriv]
private theorem Qc0 (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) =
      - Real.log (s - 1) + deriv Real.Gamma 1 := by
  have hs0 : 0 < s - 1 := by linarith
  set f : ℝ → ℝ := fun x => (s - 1) * Real.log x with hf_def
  set f' : ℝ → ℝ := fun x => (s - 1) / x with hf'_def
  set g : ℝ → ℝ := fun u => (Real.log u - Real.log (s - 1)) * Real.exp (-u) with hg_def
  
  have hf1 : f 1 = 0 := by simp [hf_def]
  
  have hf_cont : ContinuousOn f (Ici 1) := by
    apply ContinuousOn.mul continuousOn_const
    apply Real.continuousOn_log.mono
    intro x hx
    simp only [mem_Ici] at hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith
  
  have hft : Tendsto f atTop atTop := by
    apply Filter.Tendsto.const_mul_atTop hs0
    exact Real.tendsto_log_atTop
  
  have hff' : ∀ x ∈ Ioi (1:ℝ), HasDerivWithinAt f (f' x) (Ioi x) x := by
    intro x hx
    simp only [mem_Ioi] at hx
    have hxne : x ≠ 0 := by linarith
    have := (Real.hasDerivAt_log hxne).const_mul (s - 1)
    have h2 : HasDerivAt f ((s - 1) * x⁻¹) x := this
    have : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
    rw [this] at h2
    exact h2.hasDerivWithinAt
  
  have hmono : StrictMonoOn f (Ici 1) := by
    intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    apply mul_lt_mul_of_pos_left _ hs0
    exact Real.log_lt_log (by linarith) hab
  have himg_Ioi : f '' Ioi 1 = Ioi 0 := by
    ext y
    simp only [Set.mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 < Real.log x := Real.log_pos hx
      positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_lt_exp_iff.mpr (div_pos hy hs0)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have himg_Ici : f '' Ici 1 = Ici 0 := by
    ext y
    simp only [Set.mem_image, mem_Ici]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 ≤ Real.log x := Real.log_nonneg hx
      rw [hf_def]; positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_le_exp_iff.mpr (div_nonneg hy hs0.le)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  
  have hg_cont : ContinuousOn g (f '' Ioi 1) := by
    rw [himg_Ioi]
    apply ContinuousOn.mul
    · apply ContinuousOn.sub _ continuousOn_const
      apply Real.continuousOn_log.mono
      intro u hu
      simp only [mem_Ioi] at hu
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  
  have hg1 : IntegrableOn g (f '' Ici 1) := by
    rw [himg_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      Q99
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have : g = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [this]
    exact e1.sub e2
  
  have hg2 : IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici 1) := by
    
    have hff'_Ici : ∀ x ∈ Ici (1:ℝ), HasDerivWithinAt f (f' x) (Ici 1) x := by
      intro x hx
      simp only [mem_Ici] at hx
      have hxne : x ≠ 0 := by linarith
      have hd : HasDerivAt f ((s - 1) * x⁻¹) x := (Real.hasDerivAt_log hxne).const_mul (s - 1)
      have heq : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
      rw [heq] at hd
      exact hd.hasDerivWithinAt
    
    have hinj : InjOn f (Ici 1) := hmono.injOn
    
    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ici (1:ℝ)) (f := f) (f' := f') measurableSet_Ici hff'_Ici hinj g
    rw [hiff] at hg1
    
    apply hg1.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with x hx
    simp only [mem_Ici] at hx
    have hxpos : (0:ℝ) < x := by linarith
    have hf'pos : 0 < f' x := by rw [hf'_def]; positivity
    simp only [smul_eq_mul, Function.comp, abs_of_pos hf'pos]
    ring
  
  have hcov := integral_comp_mul_deriv_Ioi hf_cont hft hff' hg_cont hg1 hg2
  rw [hf1] at hcov
  
  have hrhs : ∫ u in Ioi (0:ℝ), g u = deriv Real.Gamma 1 - Real.log (s - 1) := by
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      Q99
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hsplit : (fun u => g u)
        = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [show (∫ u in Ioi (0:ℝ), g u)
        = ∫ u in Ioi (0:ℝ), (Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u))
        from by rw [hsplit]]
    rw [integral_sub e1 e2, Q9k]
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  
  have hlhs : ∫ x in Ioi (1:ℝ), (g ∘ f) x * f' x
      = (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) := by
    have hpt : ∀ x ∈ Ioi (1:ℝ), (g ∘ f) x * f' x
        = (s - 1) * (Real.log (Real.log x) * x ^ (-s)) := by
      intro x hx
      simp only [mem_Ioi] at hx
      have hxpos : (0:ℝ) < x := by linarith
      have hlogpos : 0 < Real.log x := Real.log_pos hx
      have hlogne : Real.log x ≠ 0 := ne_of_gt hlogpos
      have hs1ne : s - 1 ≠ 0 := ne_of_gt hs0
      simp only [Function.comp, hf_def, hg_def, hf'_def]
      
      rw [Real.log_mul hs1ne hlogne]
      
      have hexp : Real.exp (-((s - 1) * Real.log x)) = x ^ (-(s - 1)) := by
        rw [Real.rpow_def_of_pos hxpos]
        ring_nf
      rw [hexp]
      
      have hx1 : x ^ (-(s - 1)) * ((s - 1) / x) = (s - 1) * x ^ (-s) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one x]
        rw [show x ^ (-(s - 1)) * ((s - 1) * x ^ (-1 : ℝ))
            = (s - 1) * (x ^ (-(s - 1)) * x ^ (-1 : ℝ)) by ring]
        rw [← Real.rpow_add hxpos]
        ring_nf
      rw [show (Real.log (s - 1) + Real.log (Real.log x) - Real.log (s - 1))
          = Real.log (Real.log x) by ring]
      linear_combination Real.log (Real.log x) * hx1
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  rw [hlhs, hrhs] at hcov
  rw [hcov]
  ring
end Issue1584
namespace Mertens
open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log
lemma Q22 {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa
theorem Qdf {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)
lemma Qd7 {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]
theorem Qdh {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [Qd7 (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]
theorem Qa1 {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]
noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
theorem Qb6 (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind
theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    Qa1 ▸ Qdh hx
  _ = _ := by ring
theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, Qa1]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact Qdf hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring
theorem Qc5 {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]
theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ Qc5 hx⟩
noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
theorem Qay (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
    grind
theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity
theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]
noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
lemma E₁.Qca (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl
theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.Qca fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity
private lemma Qao :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]
private lemma Q96 :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)
private lemma Qb5 :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith
private lemma Q9d :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp
private lemma Qa2 :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' Qb5 Q96 Q9d
private lemma Qcj :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' Qb5 Q96 Q9d]
  ring_nf
private lemma Qch :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact Qao.summable_of_integrableOn_Ioi_zero Qa2 Q96
private lemma Qcu :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact Qao.tsum_add_one_le_integral Qa2 Q96
  _ = _ := by
    exact Qcj
theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact Qch.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [Qcu]
    ring_nf
    rfl
theorem E₁Λ.Qct {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.Qca p
theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.Qct hx, E₁Λ.ge hx]
theorem Qc1 {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    have h1 := E₁p.ge hx
    have h2 := E₁.le
    linarith
theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ Qc1  hx⟩
noncomputable abbrev γ : ℝ := (∫ t in Set.Ioi 2, E₁Λ t / (t * log t^2)) + 1 - log (log 2)
noncomputable abbrev E₂Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ
lemma Q6w {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [Q22 hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
private theorem Qcb {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← Q6w (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← Q6w (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← Q6w (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
private theorem Q1q {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)
private theorem Q2h {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (Q1q c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
private theorem Q2o {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (Q1q c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field
lemma Q9w {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)
lemma Q7j {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)
theorem E₂Λ.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂Λ x = E₁Λ x / log x - ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) := by
  unfold E₂Λ
  rw [← Q22 (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field : Λ n / (n * log n) = (Λ n / n) / log n)]
  rw [Qcb hx]
  rw [Q22 (Nat.le_floor (by grind)) (by simp), Qb6]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, Λ n / n) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁Λ t / (t * log t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [Q22 (Nat.le_floor (by grind)) (by simp), Qb6]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [Q9w hx, add_div, div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x / log x + (∫ (x : ℝ) in 2..x, E₁Λ x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁Λ t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (Q2h (by rfl)) (Q2h hx)]
      ring
  · exact Q7j hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact Q2h (x := 2) (by rfl)|>.mono (by grind) (by rfl)
private theorem Q7k {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (Q1q c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp
theorem E₂Λ.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂Λ.eq hx, abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≥ - 2 / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (Q1q (-2) hx)
            (Q2h hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _ := Q7k (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (Q2h hx)
            (Q1q (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _ := Q7k (log 4 + 4) hx
    grw [this]
    grind
theorem E₂Λ.bound : E₂Λ =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6, 2
    intro x hx
    convert E₂Λ.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]
theorem E₂Λ.bound' : E₂Λ =o[atTop] (fun _ ↦ (1:ℝ)) := E₂Λ.bound.trans_isLittleO Qbv
theorem Qd6 (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = ∑' n, Λ n / (n^s * log n) := by
  have hsc : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs
  
  have hep := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) hsc
  set S : ℂ := ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) with hS
  
  have hcpow : ∀ p : Nat.Primes, (p : ℂ) ^ (-(s : ℂ)) = (((p : ℝ) ^ (-s) : ℝ) : ℂ) := by
    intro p
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf
  
  set z : Nat.Primes → ℝ := fun p => (p : ℝ) ^ (-s) with hz
  
  have hz_pos : ∀ p : Nat.Primes, 0 < z p := fun p => by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    positivity
  have hz_lt_one : ∀ p : Nat.Primes, z p < 1 := by
    intro p
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    change (p : ℝ) ^ (-s) < 1
    rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
    right
    exact (Real.one_lt_rpow_iff_of_pos (by positivity)).mpr (Or.inl ⟨hp1, by linarith⟩)
  
  have hterm : ∀ p : Nat.Primes,
      -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) = ((-Real.log (1 - z p) : ℝ) : ℂ) := by
    intro p
    rw [hcpow p]
    have h1z : (0 : ℝ) < 1 - z p := by have := hz_lt_one p; linarith
    rw [show (1 : ℂ) - ((z p : ℝ) : ℂ) = (((1 - z p : ℝ)) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_log h1z.le]
    push_cast; ring
  
  set Sr : ℝ := ∑' p : Nat.Primes, -Real.log (1 - z p) with hSr
  have hSeq : S = (Sr : ℂ) := by
    rw [hS, hSr, Complex.ofReal_tsum]
    exact tsum_congr hterm
  have hSim : S.im = 0 := by rw [hSeq]; exact Complex.ofReal_im _
  have hSre : S.re = Sr := by rw [hSeq]; exact Complex.ofReal_re _
  
  have hlog_zeta : Complex.log (riemannZeta (s : ℂ)) = S := by
    rw [← hep, Complex.log_exp (by rw [hSim]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [hSim]; exact Real.pi_pos.le)]
  
  have hkey : Real.log (riemannZeta (s : ℂ)).re = Sr := by
    have hζim : (riemannZeta (s : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hs
    have hζeq : riemannZeta (s : ℂ) = ((riemannZeta (s : ℂ)).re : ℂ) := by
      apply Complex.ext <;> simp [hζim]
    have : Real.log (riemannZeta (s : ℂ)).re
        = (Complex.log (riemannZeta (s : ℂ))).re := by
      conv_rhs => rw [hζeq]
      rw [Complex.log_ofReal_re]
    rw [this, hlog_zeta, hSre]
  rw [hkey]
  
  
  have habs : ∀ p : Nat.Primes, |z p| < 1 := by
    intro p
    rw [abs_of_pos (hz_pos p)]; exact hz_lt_one p
  have htaylor : ∀ p : Nat.Primes,
      HasSum (fun n : ℕ => (z p) ^ (n + 1) / (n + 1)) (-Real.log (1 - z p)) :=
    fun p => hasSum_pow_div_log_of_abs_lt_one (habs p)
  have hSr_double : Sr = ∑' (p : Nat.Primes) (n : ℕ), (z p) ^ (n + 1) / (n + 1) := by
    rw [hSr]
    exact tsum_congr fun p => ((htaylor p).tsum_eq).symm
  
  have hsummable_z : Summable z := Nat.Primes.summable_rpow.mpr (by linarith)
  
  have hsummable_prime : Summable (fun p : Nat.Primes => -Real.log (1 - z p)) := by
    have := Real.summable_log_one_add_of_summable hsummable_z.neg
    convert! this.neg using 1
  
  have hg_nonneg : ∀ pk : Nat.Primes × ℕ, 0 ≤ (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1) := by
    intro pk; positivity [hz_pos pk.1]
  have hsummable_g : Summable (fun pk : Nat.Primes × ℕ => (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1)) := by
    rw [summable_prod_of_nonneg hg_nonneg]
    refine ⟨fun p => (htaylor p).summable, ?_⟩
    refine hsummable_prime.congr (fun p => ?_)
    exact ((htaylor p).tsum_eq).symm
  
  have hpoint : ∀ (p : Nat.Primes) (n : ℕ),
      Λ ((p : ℕ) ^ (n + 1)) /
        ((((p : ℕ) ^ (n + 1) : ℕ) : ℝ) ^ s * Real.log (((p : ℕ) ^ (n + 1) : ℕ) : ℝ))
      = (z p) ^ (n + 1) / (n + 1) := by
    intro p n
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero n), vonMangoldt_apply_prime p.prop]
    have hcast : (((p : ℕ) ^ (n + 1) : ℕ) : ℝ) = (p : ℝ) ^ (n + 1) := by push_cast; ring
    rw [hcast, Real.log_pow]
    rw [show (z p) ^ (n + 1) = ((p : ℝ) ^ (n + 1)) ^ (-s) by
      rw [hz]; rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)) (n + 1),
        ← Real.rpow_natCast ((p : ℝ)) (n + 1), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]; ring_nf]
    rw [Real.rpow_neg (by positivity)]
    field_simp
    push_cast
    ring
  
  set F : ℕ → ℝ := fun n => Λ n / ((n : ℝ) ^ s * Real.log n) with hF
  
  have hsupp : Function.support F ⊆ {n : ℕ | IsPrimePow n} := by
    intro n hn
    rw [Function.mem_support] at hn
    simp only [Set.mem_setOf_eq]
    by_contra hpp
    apply hn
    simp only [hF, vonMangoldt_eq_zero_iff.mpr hpp, zero_div]
  
  have hprod_eq : (∑' pk : Nat.Primes × ℕ, (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1))
      = ∑' m : {n : ℕ // IsPrimePow n}, F m.val := by
    rw [← Equiv.tsum_eq Nat.Primes.prodNatEquiv (fun m : {n : ℕ // IsPrimePow n} => F m.val)]
    apply tsum_congr
    intro pk
    rw [Nat.Primes.coe_prodNatEquiv_apply, hF]
    exact (hpoint pk.1 pk.2).symm
  
  rw [hSr_double, ← hsummable_g.tsum_prod' (fun p => (htaylor p).summable), hprod_eq]
  exact tsum_subtype_eq_of_support_subset hsupp
section
open MeasureTheory Set
namespace LogZetaInteg
private noncomputable def c (d : ℕ) : ℝ := Λ d / (d * Real.log d)
private noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x
@[simp] private lemma c_zero : c 0 = 0 := by simp [c]
@[simp] private lemma c_one : c 1 = 0 := by simp [c, vonMangoldt_apply_one]
private lemma c_nonneg (d : ℕ) : 0 ≤ c d := by
  unfold c
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · apply div_nonneg vonMangoldt_nonneg
    have : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
    have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity
private lemma Qbk (a : ℝ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (Real.log n) ^ a / (n:ℝ) ^ s) := by
  have hε : (0:ℝ) < (s - 1) / 2 := by linarith
  refine summable_of_isBigO_nat (g := fun n : ℕ => (n:ℝ) ^ ((s - 1) / 2 - s)) ?_ ?_
  · rw [Real.summable_nat_rpow]; linarith
  · have ho : (fun x : ℝ => (Real.log x) ^ a) =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2)) :=
      (isLittleO_log_rpow_rpow_atTop a hε).isBigO
    have hmul : (fun x : ℝ => (Real.log x) ^ a / x ^ s)
        =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s) := by
      simpa only [div_eq_mul_inv] using ho.mul (isBigO_refl (fun x : ℝ => (x ^ s)⁻¹) atTop)
    have heq : (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s)
        =ᶠ[atTop] (fun x : ℝ => x ^ ((s - 1) / 2 - s)) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
    exact (hmul.trans_eventuallyEq heq).natCast_atTop
private lemma Qb1 (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => (Λ n : ℝ) / (n:ℝ) ^ s) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg vonMangoldt_nonneg (by positivity)) ?_
    (Qbk 1 hs)
  intro n
  rw [Real.rpow_one]
  gcongr
  exact vonMangoldt_le_log
private lemma Qd3 (s : ℝ) (hs : 1 < s) :
    Summable (fun d : ℕ => c d * ((d:ℝ) ^ (1 - s) / (s - 1))) := by
  have hs1 : (0:ℝ) < s - 1 := by linarith
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((Qb1 s hs).mul_left (1 / (Real.log 2 * (s - 1))))
  · 
    refine mul_nonneg (c_nonneg d) (div_nonneg ?_ hs1.le)
    rcases eq_or_ne (d:ℝ) 0 with hd | hd
    · rw [hd, Real.zero_rpow (by linarith : (1 - s) ≠ 0)]
    · positivity
  · 
    rcases lt_or_ge d 2 with hd | hd
    · have hc : c d = 0 := by interval_cases d <;> simp
      rw [hc, zero_mul]
      exact mul_nonneg (by positivity) (div_nonneg vonMangoldt_nonneg (by positivity))
    · have hd2 : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      have hd0 : (0:ℝ) < (d:ℝ) := by linarith
      have hlogge : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd2
      have hds : (0:ℝ) < (d:ℝ) ^ s := Real.rpow_pos_of_pos hd0 s
      have hkey : c d * ((d:ℝ) ^ (1 - s) / (s - 1)) = Λ d / ((d:ℝ) ^ s * Real.log d * (s - 1)) := by
        unfold c
        rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hd0, Real.rpow_one, Real.rpow_neg hd0.le]
        field_simp
      
      have hcb : (d:ℝ) ^ s * Real.log 2 * (s - 1) ≤ (d:ℝ) ^ s * Real.log d * (s - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogge hds.le) hs1.le
      rw [hkey, show (1 / (Real.log 2 * (s - 1))) * ((Λ d : ℝ) / (d:ℝ) ^ s)
          = Λ d / ((d:ℝ) ^ s * Real.log 2 * (s - 1)) from by field_simp]
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) hcb
theorem Qc9 (s : ℝ) (hs : 1 < s) :
    Real.log (riemannZeta (s:ℂ)).re =
      (s - 1) * ∫ x in Set.Ioi 1, (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) := by
  rw [Mertens.Qd6 s hs]
  symm
  have hstep1 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s)
        = (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, c d) * x ^ (-s) := by
    intro x hx
    simp only [Mertens.E₂Λ, c]
    ring
  have hstep2 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) = ∑' d : ℕ, f s d x := by
    intro x hx
    rw [hstep1 x hx]
    simp only [f]
    rw [Finset.sum_mul]
    have hx0 : (0:ℝ) ≤ x := by have := hx; simp only [Set.mem_Ioi] at this; linarith
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊) ?_]
    · apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_Ioc] at hd
      have hdx : (d:ℝ) ≤ x := by
        rw [← Nat.le_floor_iff hx0]; exact hd.2
      rw [Set.indicator_of_mem (by simpa using hdx)]
    · intro d hd
      simp only [Finset.mem_Ioc, not_and, not_le] at hd
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · subst hd0; simp
      · have hfloor : ⌊x⌋₊ < d := hd hd0
        have hdx : x < (d:ℝ) := by
          rw [← Nat.floor_lt hx0]; exact hfloor
        rw [Set.indicator_of_notMem (by simpa using not_le.mpr hdx)]
        ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hstep2]
  have hperterm : ∀ d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0; simp [f]
    simp only [f]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator measurableSet_Ici]
    congr 1
    have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd0
    have hdR0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    set A : Set ℝ := Set.Ioi (1:ℝ) ∩ Set.Ici (d:ℝ) with hA
    have hae : A =ᵐ[volume] Set.Ioi (d:ℝ) := by
      have h1 : A =ᵐ[volume] (Set.Ici (1:ℝ) ∩ Set.Ici (d:ℝ) : Set ℝ) :=
        MeasureTheory.ae_eq_set_inter MeasureTheory.Ioi_ae_eq_Ici (ae_eq_refl _)
      rw [Set.Ici_inter_Ici, max_eq_right hdR] at h1
      exact h1.trans MeasureTheory.Ioi_ae_eq_Ici.symm
    rw [MeasureTheory.setIntegral_congr_set hae]
    rw [integral_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) hdR0,
      show (-s + 1 : ℝ) = 1 - s by ring]
    have hs1 : (1 - s) ≠ 0 := by linarith
    have hs2 : (s - 1) ≠ 0 := by linarith
    field_simp
    ring
  have hint : ∀ d : ℕ, MeasureTheory.IntegrableOn (f s d) (Set.Ioi (1:ℝ)) := by
    intro d
    unfold f
    apply MeasureTheory.Integrable.const_mul
    rw [show MeasureTheory.Integrable ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
        (volume.restrict (Set.Ioi (1:ℝ)))
      ↔ MeasureTheory.IntegrableOn ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
          (Set.Ioi (1:ℝ)) volume from Iff.rfl,
      MeasureTheory.integrableOn_indicator_iff measurableSet_Ici]
    apply MeasureTheory.IntegrableOn.mono_set
      (integrableOn_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) (by norm_num : (0:ℝ) < 1/2))
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi] at hx ⊢
    linarith [hx.2]
  have hnorm_int : ∀ d : ℕ,
      ∫ x in Set.Ioi (1:ℝ), ‖f s d x‖ = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rw [← hperterm d]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hfnn : 0 ≤ f s d x := by
      simp only [f]
      apply mul_nonneg (c_nonneg d)
      by_cases hxd : (d:ℝ) ≤ x
      · rw [Set.indicator_of_mem (by simpa using hxd)]
        exact le_of_lt (Real.rpow_pos_of_pos (by linarith) _)
      · rw [Set.indicator_of_notMem (by simpa using hxd)]
    change ‖f s d x‖ = f s d x
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
  have hinterchange : ∫ x in Set.Ioi (1:ℝ), ∑' d : ℕ, f s d x
      = ∑' d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x := by
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm hint ?_).symm
    apply (Qd3 s hs).congr
    intro d
    exact (hnorm_int d).symm
  rw [hinterchange]
  simp_rw [hperterm]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro d
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0; simp
  · have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    have hsub : (d:ℝ) ^ (1 - s) = (d:ℝ) ^ (-s) * (d:ℝ) := by
      rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hdR, Real.rpow_one]
    have hs1 : s - 1 ≠ 0 := by linarith
    have hneg : (d:ℝ) ^ (-s) = ((d:ℝ) ^ s)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hdR)]
    unfold c
    rw [hsub, hneg]
    field_simp
end LogZetaInteg
end
private theorem Qcw (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = (s - 1) * ∫ x in .Ioi 1, (log (log x) + γ + E₂Λ x) * x^(-s) :=
  LogZetaInteg.Qc9 s hs
private theorem Qcf (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in .Ioi 1, log (log x) * x^(-s) = - log (s - 1) + deriv Gamma 1 :=
  Qc0 s hs
private theorem Qcq (s) (hs : 1 < s) : (s - 1) * ∫ x in .Ioi 1, γ * x^(-s) = γ := by
  rw [MeasureTheory.integral_const_mul γ (· ^ (-s)), @integral_Ioi_rpow_of_lt (-s), one_rpow] <;>
    grind
private theorem Q5z
    {c B a s : ℝ} (hc : 0 < c) (has : a + 1 < s) {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ x ∈ Set.Ioi c, |f x| ≤ B * x ^ a) :
    MeasureTheory.IntegrableOn (fun x => f x * x ^ (-s)) (Set.Ioi c) := by
  have hg : MeasureTheory.IntegrableOn (fun x => B * x ^ (a - s)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : a - s < -1) hc).const_mul B
  refine MeasureTheory.Integrable.mono' hg
    (hf.mul (measurable_id.pow_const (-s))).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : (0:ℝ) < x := hc.trans hx
  have hxs : (0:ℝ) < x ^ (-s) := Real.rpow_pos_of_pos hxpos _
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos hxs]
  calc |f x| * x ^ (-s) ≤ B * x ^ a * x ^ (-s) :=
        mul_le_mul_of_nonneg_right (hbound x hx) hxs.le
    _ = B * x ^ (a - s) := by rw [mul_assoc, ← Real.rpow_add hxpos, sub_eq_add_neg]
private theorem Q66 (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => log (log x) * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ) ≤ 2)]
  apply MeasureTheory.IntegrableOn.union
  · 
    have hll : MeasureTheory.IntegrableOn (fun x => log (log x)) (Set.Ioc 1 2) := by
      have h : IntervalIntegrable (log ∘ log) MeasureTheory.volume 1 2 := by
        apply MeromorphicOn.intervalIntegrable_log
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
        exact (analyticAt_log (by linarith [hx.1] : 0 < x)).meromorphicAt
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h
    have hmul : MeasureTheory.IntegrableOn (fun x => x ^ (-s) * log (log x)) (Set.Ioc 1 2) := by
      apply hll.bdd_mul (c := 1)
      · fun_prop
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x) _)]
        calc x ^ (-s) ≤ (1:ℝ) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1.le (by linarith)
          _ = 1 := Real.one_rpow _
    simpa [mul_comm] using hmul
  · 
    set ε := (s - 1) / 2 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    refine Q5z (a := ε) (B := 1 / ε + |log (log 2)|)
      (by norm_num) (by rw [hε]; linarith) (Real.measurable_log.comp Real.measurable_log) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hx1 : (1:ℝ) ≤ x ^ ε := Real.one_le_rpow (by linarith) hεpos.le
    have hlogx : 0 < log x := Real.log_pos (by linarith)
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hmono : log 2 ≤ log x := Real.log_le_log (by norm_num) (by linarith)
    have hub : log (log x) ≤ x ^ ε / ε :=
      calc log (log x) ≤ log x := (Real.log_le_sub_one_of_pos hlogx).trans (by linarith)
        _ ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hεpos
    have hlb : log (log 2) ≤ log (log x) := Real.log_le_log hlog2 hmono
    have hxε : 0 ≤ x ^ ε / ε := by positivity
    calc |log (log x)| ≤ x ^ ε / ε + |log (log 2)| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (log (log 2))],
            by linarith [abs_nonneg (log (log 2))]⟩
      _ ≤ (1 / ε + |log (log 2)|) * x ^ ε := by
          have h2 : |log (log 2)| ≤ |log (log 2)| * x ^ ε := le_mul_of_one_le_right (abs_nonneg _) hx1
          have h1 : x ^ ε / ε = 1 / ε * x ^ ε := by ring
          rw [add_mul]; linarith
private theorem Q83 (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => γ * x ^ (-s)) (Set.Ioi 1) := by
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) one_pos).const_mul γ
private theorem Q9a (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => E₂Λ x * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num : (1:ℝ) < 2)]
  apply MeasureTheory.IntegrableOn.union
  · 
    have hsub : Set.Ioo (1:ℝ) 2 ⊆ Set.Ioi 1 := fun x hx => hx.1
    have h1 := (Q83 s hs).mono_set hsub
    have h2 := (Q66 s hs).mono_set hsub
    have hb : MeasureTheory.IntegrableOn
        (fun x => -(log (log x) * x ^ (-s)) - γ * x ^ (-s)) (Set.Ioo 1 2) :=
      h2.neg.sub h1
    apply hb.congr_fun _ measurableSet_Ioo
    intro x hx
    simp only [Set.mem_Ioo] at hx
    have hfloor : ⌊ x ⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      exact ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
    have hsum : (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / ((d:ℝ) * log d)) = 0 := by rw [hfloor]; norm_num
    change -(log (log x) * x ^ (-s)) - γ * x ^ (-s)
        = (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ) * x ^ (-s)
    rw [hsum]; ring
  · 
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine Q5z (a := 0) (B := (log 4 + 6) / log 2)
      (by norm_num) (by linarith) (by fun_prop) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hc : 0 ≤ log 4 + 6 := by positivity
    rw [Real.rpow_zero, mul_one]
    have hb2 : (log 4 + 6) / log x ≤ (log 4 + 6) / log 2 :=
      div_le_div_of_nonneg_left hc hlog2 (Real.log_le_log (by norm_num) (le_of_lt hx))
    exact (E₂Λ.abs_le (le_of_lt hx)).trans hb2
private theorem Qde (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = - log (s - 1) + deriv Gamma 1 + γ + (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x^(-s) := by
  
  rw [Qcw s hs]
  
  have key : (∫ x in Set.Ioi 1, (log (log x) + γ + E₂Λ x) * x ^ (-s))
      = (∫ x in Set.Ioi 1, log (log x) * x ^ (-s))
        + (∫ x in Set.Ioi 1, γ * x ^ (-s))
        + (∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)) := by
    rw [← MeasureTheory.integral_add (Q66 s hs)
      (Q83 s hs)]
    rw [← MeasureTheory.integral_add (f := fun x => log (log x) * x ^ (-s) + γ * x ^ (-s))
      (g := fun x => E₂Λ x * x ^ (-s))
      ((Q66 s hs).add (Q83 s hs))
      (Q9a s hs)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    ring
  
  rw [key, mul_add, mul_add, Qcf s hs, Qcq s hs]
private lemma Qba :
    Filter.Tendsto (fun s : ℝ => (s - 1) * (riemannZeta (s : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  have hofReal :
      Filter.Tendsto (fun s : ℝ => (s : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
        (nhdsWithin (1 : ℂ) ({1} : Set ℂ)ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_compl_singleton_iff.mpr (by
        norm_num
        exact ne_of_gt (Set.mem_Ioi.mp hs))
  have hcomplex :
      Filter.Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta (s : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    riemannZeta_residue_one.comp hofReal
  have hreal :
      Filter.Tendsto
        (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ)).re)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 : ℝ)) :=
    (Complex.continuous_re.tendsto (1 : ℂ)).comp hcomplex
  simpa [Complex.ofReal_sub, Complex.ofReal_mul] using hreal
private theorem Qd9 :
    Filter.Tendsto
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hlog :
      Filter.Tendsto
        (fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log 1)) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
      Qba
  have hEq :
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
        =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos : 0 < s - 1 := sub_pos.mpr (Set.mem_Ioi.mp hs)
    have hzpos : 0 < (riemannZeta (s : ℂ)).re :=
      riemannZeta_re_pos_of_one_lt (Set.mem_Ioi.mp hs)
    rw [Real.log_mul hspos.ne' hzpos.ne']
    ring
  simpa using hlog.congr' (hEq.mono fun s hs => hs.symm)
section
open MeasureTheory Set
private lemma Qbp : Measurable E₂Λ := by fun_prop
private lemma Qcz {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    E₂Λ x = - log (log x) - γ := by
  obtain ⟨h1, h2⟩ := hx
  have hf : ⌊x⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
  unfold E₂Λ
  rw [hf]
  simp
private lemma Qce {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    |E₂Λ x| ≤ |log (x - 1)| + log 2 + |γ| := by
  obtain ⟨hx1, hx2⟩ := hx
  have hloglog : |log (log x)| ≤ |log (x - 1)| + log 2 := by
    have hxpos : (0:ℝ) < x := by linarith
    have hlogx_pos : 0 < log x := Real.log_pos hx1
    have hxm1 : 0 < x - 1 := by linarith
    have hub : log x ≤ x - 1 := by have := Real.log_le_sub_one_of_pos hxpos; linarith
    have hlb2 : (x - 1) / 2 ≤ log x := by
      have h := Real.log_le_sub_one_of_pos (x := 1 / x) (by positivity)
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one] at h
      simp only [zero_sub] at h
      have h12 : (x - 1) / 2 ≤ 1 - 1 / x := by
        rw [← sub_nonneg]
        have e : (1 - 1 / x) - (x - 1) / 2 = (3 * x - 2 - x ^ 2) / (2 * x) := by field_simp; ring
        rw [e]; exact div_nonneg (by nlinarith [hx1, hx2]) (by positivity)
      linarith
    have hupper : log (log x) ≤ log (x - 1) := Real.log_le_log hlogx_pos hub
    have hlower : log (x - 1) - log 2 ≤ log (log x) := by
      have := Real.log_le_log (show (0:ℝ) < (x - 1) / 2 by positivity) hlb2
      rwa [Real.log_div (by linarith) (by norm_num)] at this
    have h2 : (0:ℝ) ≤ log 2 := Real.log_nonneg (by norm_num)
    rw [abs_le]
    exact ⟨by have := neg_abs_le (log (x - 1)); linarith,
          by have := le_abs_self (log (x - 1)); linarith⟩
  rw [Qcz ⟨hx1, hx2⟩]
  have htri : |(- log (log x) - γ)| ≤ |log (log x)| + |γ| := by
    have h := abs_sub (-log (log x)) γ
    rwa [abs_neg] at h
  linarith
private lemma Qck {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log 2 :=
  (E₂Λ.abs_le hx).trans <| div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)
private lemma Qaw :
    IntegrableOn (fun x => |log (x - 1)| + log 2 + |γ|) (Set.Ioo 1 2) volume := by
  have hlog : IntegrableOn (fun x => |log (x - 1)|) (Set.Ioo 1 2) volume := by
    have h0 : IntervalIntegrable (fun x => log x) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'
    have h1 : IntervalIntegrable (fun x => log (x - 1)) volume (0 + 1) (1 + 1) :=
      h0.comp_sub_right 1
    norm_num at h1
    exact (h1.1.mono_set Set.Ioo_subset_Ioc_self).abs
  have hc : IntegrableOn (fun _ : ℝ => log 2 + |γ|) (Set.Ioo (1 : ℝ) 2) volume :=
    integrableOn_const (measure_Ioo_lt_top).ne (by finiteness)
  have hsum : IntegrableOn (fun x => |log (x - 1)| + (log 2 + |γ|)) (Set.Ioo 1 2) volume :=
    hlog.add hc
  exact hsum.congr_fun (fun x _ => by ring) measurableSet_Ioo
private lemma Qc7 {X : ℝ} (_hX : 2 ≤ X) :
    IntegrableOn E₂Λ (Set.Ioo 1 X) volume := by
  have hsub : Set.Ioo (1 : ℝ) X ⊆ Set.Ioo 1 2 ∪ Set.Icc 2 X := by
    intro x hx; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Icc] at *
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2.le⟩
  apply IntegrableOn.mono_set _ hsub
  apply IntegrableOn.union
  · have hg := Qaw
    refine Integrable.mono' hg Qbp.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]; exact Qce hx
  · refine Integrable.mono' (g := fun _ => (log 4 + 6) / log 2) ?_
      Qbp.aestronglyMeasurable ?_
    · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by finiteness)
    · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs]; exact Qck hx.1
private lemma Q9z :
    Filter.Tendsto (fun s : ℝ => (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  
  obtain ⟨X₀, hX₀⟩ : ∃ X, ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := by
    have := E₂Λ.bound'.def (by positivity : (0:ℝ) < ε / 2)
    simp only [Real.norm_eq_abs, abs_one, mul_one] at this
    rw [Filter.eventually_atTop] at this; exact this
  set X := max X₀ 2 with hXdef
  have hX2 : 2 ≤ X := le_max_right _ _
  have hXge : ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := fun x hx => hX₀ x (le_trans (le_max_left _ _) hx)
  
  set B := ∫ x in Set.Ioo 1 X, |E₂Λ x| with hBdef
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo (fun x _ => abs_nonneg _)
  refine ⟨min 1 (ε / 2 / (B + 1)), by positivity, ?_⟩
  intro s hs hdist
  simp only [Set.mem_Ioi] at hs
  rw [Real.dist_eq] at hdist
  have hs1 : s - 1 < min 1 (ε / 2 / (B + 1)) := by
    rw [abs_of_pos (by linarith)] at hdist; exact hdist
  have hsm1 : 0 < s - 1 := by linarith
  
  have hintAbs : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi 1) volume := by
    have h2 : IntegrableOn (fun x => |E₂Λ x * x ^ (-s)|) (Set.Ioi 1) volume :=
      (Q9a s hs).abs
    refine h2.congr_fun ?_ measurableSet_Ioi
    intro x hx; simp only [Set.mem_Ioi] at hx
    change |E₂Λ x * x ^ (-s)| = |E₂Λ x| * x ^ (-s)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hintAbsIoc : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioc 1 X) volume :=
    hintAbs.mono_set Set.Ioc_subset_Ioi_self
  have hintAbsIoiX : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi X) volume :=
    hintAbs.mono_set (Set.Ioi_subset_Ioi (by linarith))
  
  have hsplit : ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) =
      (∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s)) + ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) := by
    have hu : Set.Ioi (1:ℝ) = Set.Ioc 1 X ∪ Set.Ioi X :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hu, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_left))
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_right))]
  
  have hp1 : ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ B := by
    rw [hBdef]
    have ha : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioo 1 X) volume := (Qc7 hX2).abs
    have habsIoc : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioc 1 X) volume :=
      ha.congr_set_ae (Ioo_ae_eq_Ioc).symm
    rw [← integral_Ioc_eq_integral_Ioo]
    apply setIntegral_mono_on hintAbsIoc habsIoc measurableSet_Ioc
    intro x hx
    have hx1 : (1:ℝ) ≤ x := by have := hx.1; linarith
    have hle1 : x ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    calc |E₂Λ x| * x ^ (-s) ≤ |E₂Λ x| * 1 := by gcongr
      _ = |E₂Λ x| := mul_one _
  
  have hp2 : ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ (ε / 2) * (X ^ (1 - s) / (s - 1)) := by
    have hrpow_int : IntegrableOn (fun x : ℝ => x ^ (-s)) (Set.Ioi X) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X)
    have hval : ∫ x in Set.Ioi X, x ^ (-s) = X ^ (1 - s) / (s - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X),
        show -s + 1 = 1 - s by ring, show (1:ℝ) - s = -(s - 1) by ring]
      rw [div_neg, neg_div, neg_neg]
    rw [← hval, ← integral_const_mul]
    apply setIntegral_mono_on hintAbsIoiX (hrpow_int.const_mul (ε / 2)) measurableSet_Ioi
    intro x hx
    have hxpos : (0:ℝ) < x := by simp only [Set.mem_Ioi] at hx; linarith
    have hnn : 0 ≤ x ^ (-s) := Real.rpow_nonneg hxpos.le _
    have hb : |E₂Λ x| ≤ ε / 2 := hXge x (by simp only [Set.mem_Ioi] at hx; linarith)
    gcongr
  have hXpow : X ^ (1 - s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  
  have hbound : (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B + ε / 2 := by
    rw [hsplit, mul_add]
    have ht2 : (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ ε / 2 := by
      calc (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s)
          ≤ (s - 1) * ((ε / 2) * (X ^ (1 - s) / (s - 1))) :=
            mul_le_mul_of_nonneg_left hp2 hsm1.le
        _ = (ε / 2) * X ^ (1 - s) := by
              have hne : s - 1 ≠ 0 := by linarith
              field_simp
        _ ≤ (ε / 2) * 1 := by gcongr
        _ = ε / 2 := mul_one _
    have ht1 : (s - 1) * ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B :=
      mul_le_mul_of_nonneg_left hp1 hsm1.le
    linarith
  
  have habs_le : |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := by
    rw [abs_mul, abs_of_pos hsm1]
    gcongr
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [Set.mem_Ioi] at hx
    change ‖E₂Λ x * x ^ (-s)‖ = |E₂Λ x| * x ^ (-s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  rw [Real.dist_eq, sub_zero]
  
  have hfin : (s - 1) * B + ε / 2 < ε := by
    have hlt : s - 1 < ε / 2 / (B + 1) := lt_of_lt_of_le hs1 (min_le_right _ _)
    have hBp : 0 < B + 1 := by linarith
    have h1 : (s - 1) * B ≤ (s - 1) * (B + 1) := by nlinarith
    have h2 : (s - 1) * (B + 1) < (ε / 2 / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hlt hBp
    have h3 : (ε / 2 / (B + 1)) * (B + 1) = ε / 2 := by field_simp
    linarith
  calc |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := habs_le
    _ ≤ (s - 1) * B + ε / 2 := hbound
    _ < ε := hfin
end
theorem Qbo : deriv Gamma 1 + γ = 0 := by
  
  have key : ∀ s : ℝ, 1 < s →
      (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s) = deriv Gamma 1 + γ := by
    intro s hs
    have h := Qde s hs
    linarith
  
  have hconst : Filter.Tendsto
      (fun s : ℝ => (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (deriv Gamma 1 + γ)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (key s hs).symm
  
  have hlim := Qd9.sub Q9z
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hconst hlim
theorem γ.Qco : γ = eulerMascheroniConstant := by
  linarith [Real.eulerMascheroniConstant_eq_neg_deriv, Qbo]
theorem Qbz : γ = eulerMascheroniConstant :=
  γ.Qco
noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)
noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M
theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← Q22 (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [Qcb hx, Q22 (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [Qay]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [Q22 (Nat.le_floor (by grind)) (by simp), ← sum_filter, Qay]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [Q9w hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (Q2o (by rfl)) (Q2o hx)]
      ring
  · exact Q7j hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact Q2o (x := 2) (by rfl)|>.mono (by grind) (by rfl)
theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (Q1q (-2 - E₁) hx)
            (Q2o hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := Q7k (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (Q2o hx)
            (Q1q (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := Q7k (log 4 + 4) hx
    grw [this]
    grind
theorem E₂p.bound : E₂p =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6 + E₁, 2
    intro x hx
    convert E₂p.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]
theorem E₂p.bound' : E₂p =o[atTop] (fun _ ↦ (1:ℝ)) := E₂p.bound.trans_isLittleO Qbv
theorem Q94 :
    (fun x : ℝ =>
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - log (log x) - M) =o[atTop]
        (fun _ => (1 : ℝ)) := by
  simpa only [E₂p, Nat.primesLE_eq_filter_Ioc_zero] using E₂p.bound'
lemma Q80 {p : ℕ} (hp : p.Prime) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) / (( n + 1) * p ^ (n + 1))) (log (1 - 1 / p)) := by
  convert! Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / p) _|>.neg using 1
  · ext
    rw [div_pow, one_pow, div_div]
    ring
  · ring
  · simp only [one_div, abs_inv, Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt)
lemma Qby :
    Tendsto (E₂Λ - E₂p) atTop (nhds 0) := by
  exact isLittleO_one_iff ℝ|>.mp <| E₂Λ.bound'.sub E₂p.bound'
noncomputable abbrev M_eq_f (n : ℕ) :=
    if ¬n.Prime then Λ n /(n * log n) else 0
lemma Qci (x : ℝ) :
    E₂Λ x - E₂p x = ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n - (γ - M) := by
  calc
  _ = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / (n * log n) - ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p - (γ - M) := by ring
  _ = _ := by
    rw [sum_filter, ← sum_sub_distrib]
    congr
    ext n
    split_ifs with hn
    · rw [vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · ring
lemma M_eq_f.Qdd :
    Tendsto (fun (x : ℝ) ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n) atTop (nhds (γ - M)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  convert Qby using 1
  ext
  rw [← Qci]
  simp
lemma M_eq_f.Qdc :
    Tendsto (fun (N : ℕ) ↦ ∑ n ∈ range N, M_eq_f n) atTop (nhds (γ - M)) := by
  have : Tendsto (fun (N : ℕ) ↦ (∑ n ∈ Ioc 0 ⌊(N : ℝ)⌋₊, M_eq_f n)) atTop (nhds (γ - M)) := M_eq_f.Qdd.comp tendsto_natCast_atTop_atTop
  simp_rw [Nat.floor_natCast] at this
  apply (this.comp (tendsto_sub_atTop_nat 1)).congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  rw [Nat.range_eq_Icc_zero_sub_one, ← add_sum_Ioc_eq_sum_Icc] <;> grind
lemma M_eq_f.HasSum :
    HasSum M_eq_f (γ - M) := by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) _|>.mpr M_eq_f.Qdc
  unfold M_eq_f
  split_ifs with hn
  · rfl
  · exact div_nonneg vonMangoldt_nonneg (by positivity)
lemma M_eq_f.Qdg :
    ∑' (p : Nat.Primes), M_eq_f p = 0 := by
  convert! tsum_zero with p
  grind
lemma Qc6 (f : ℕ → ℝ) :
    ∑' (n : Nat.Primes), f n = ∑' (n : ℕ), if n.Prime then f n else 0 := by
  convert! _root_.tsum_subtype Nat.Prime f using 2
  ext
  simp [Set.indicator]
  congr
lemma Qcm :
    -∑' (n : ℕ), M_eq_f n = ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers M_eq_f.HasSum.summable
    (fun n hn ↦ (by simp_all [vonMangoldt_ne_zero_iff])), M_eq_f.Qdg, zero_add,
    Qc6 (fun p ↦ ∑' (k : ℕ), M_eq_f (p ^ (k + 2))), ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · rw [← Q80 hn|>.tsum_eq, Q80 hn|>.summable.tsum_eq_zero_add]
    simp only [ite_not, Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_ofNat, CharP.cast_eq_zero,
      zero_add, pow_one, one_mul, Nat.cast_one, one_div]
    trans -∑' (k : ℕ), (1 : ℝ) / ((k + 2) * n ^ (k + 2))
    · congr
      ext k
      have : ¬(Nat.Prime (n ^ (k + 2))) := by exact Nat.Prime.not_prime_pow (by grind)
      simp only [this, ↓reduceIte, one_div, mul_inv_rev]
      rw [vonMangoldt_apply_pow (by grind), vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · rw [← tsum_neg]
      ring_nf
      congr
      ext
      ring_nf
  · ring
theorem M.eq : M = γ + ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [← Qcm, M_eq_f.HasSum.tsum_eq]
  ring
noncomputable abbrev Q3h (p : ℕ) := if p.Prime then log (1 - 1 / p) + 1 / p else 0
lemma Qbg (n : ℕ) :
    |Q3h n| ≤ 2 / n ^ 2 := by
  unfold Q3h
  split_ifs with h
  · trans 1 / n ^ 2 / (1 - 1 / n)
    · convert abs_log_sub_add_sum_range_le (x := 1 / n) _ 1 using 1
      · rw [add_comm]
        simp
      · rw [abs_of_nonneg (by simp)]
        ring
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast h.one_lt)
    rw [(by ring : (2 : ℝ) / n ^ 2 = 1 / n ^ 2 / (1 / 2))]
    gcongr
    suffices (1 : ℝ) / n ≤ 1 / 2 by linarith
    gcongr
    exact_mod_cast h.two_le
  · rw [abs_zero]
    positivity
lemma Qcg : Summable Q3h := by
  apply Summable.of_abs
  exact Summable.of_nonneg_of_le (by simp) Qbg (Summable.const_div (by simp) _)
lemma Qcd :
    ∑' (n : ℕ), Q3h n = M - γ := by
  rw [M.eq]
  grind
lemma Qcv {N : ℝ} (hN : 1 ≤ N) :
    ∑' (n : ℕ), (1 : ℝ) / (n + N) ^ 2 ≤ 2 / N := by
  grw [AntitoneOn.tsum_le_integral (f := (fun t ↦ 1 / (t + N) ^ 2))]
  · have hd : ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ -1 / (t + N)) (1 / (x + N) ^ 2) x := by
      intro t ht
      convert! HasDerivAt.fun_div (d' := (1 : ℝ)) (hasDerivAt_const ..) _ _ using 1
      · ring
      · simpa using hasDerivAt_id' t
      · simp at ht
        linarith
    have lim : Tendsto (fun t ↦ -1 / (t + N)) atTop (nhds 0) := by
      exact (tendsto_atTop_add_const_right atTop N tendsto_id).const_div_atTop _
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ ↦ (by positivity)) lim]
    ring_nf
    rw [mul_two]
    gcongr
    field_simp
    exact hN
  · unfold AntitoneOn
    intro a ha b hb h
    beta_reduce
    simp at ha hb
    gcongr
  · convert! integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1) (by linarith : -N < 0) using 2
    simp
  · exact fun _ _ ↦ (by positivity)
lemma Qcl {N : ℕ} (hN : 0 < N) :
    |∑ n ∈ range N, Q3h n - (M - γ)| ≤ 4 / N := by
  rw [← Qcd, ← Qcg.sum_add_tsum_nat_add N]
  simp only [sub_add_cancel_left, abs_neg]
  rw [← norm_eq_abs]
  have summable := summable_nat_add_iff N|>.mpr Qcg.norm
  apply norm_tsum_le_tsum_norm summable|>.trans
  apply Summable.tsum_le_tsum (fun _ ↦ Qbg _) summable _|>.trans
  · conv => lhs; arg 1; ext; rw [← mul_one_div]
    rw [tsum_mul_left]
    push_cast
    grw [Qcv (mod_cast hN)]
    ring_nf
    rfl
  · exact (summable_nat_add_iff N|>.mpr (summable_one_div_nat_pow.mpr one_lt_two))|>.const_div _
lemma Qcc {x : ℝ} (hx : 2 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, Q3h n - (M - γ)| ≤ 4 / x := by
  have := Qcl (by grind : 0 < ⌊x⌋₊ + 1)
  rw [Nat.range_eq_Icc_zero_sub_one _ (by grind), ← add_sum_Ioc_eq_sum_Icc (by grind),
    (by simp : Q3h 0 = 0), zero_add] at this
  simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one] at this
  grw [this]
  gcongr
  exact Nat.lt_floor_add_one _|>.le
end Mertens
end
section
public section
namespace ProbabilityTheory
open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
theorem Q1n
    {Omega : Type*} [MeasurableSpace Omega]
    {X : Omega -> Real} {mu : Measure Omega}
    {l a r : Real}
    (hl : Membership.mem (integrableExpSet X mu) l)
    (hr : Membership.mem (integrableExpSet X mu) r)
    (hla : l < a) (har : a < r) :
    Membership.mem (interior (integrableExpSet X mu)) a := by
  rw [mem_interior_iff_mem_nhds]
  let eps : Real := min (a - l) (r - a) / 2
  have hMinPos : 0 < min (a - l) (r - a) :=
    lt_min (sub_pos.mpr hla) (sub_pos.mpr har)
  have hEpsPos : 0 < eps := by
    dsimp [eps]
    positivity
  apply mem_of_superset (Metric.ball_mem_nhds a hEpsPos)
  intro y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have hEpsLeft : eps <= a - l := by
    dsimp [eps]
    have hMinLe := min_le_left (a - l) (r - a)
    linarith
  have hEpsRight : eps <= r - a := by
    dsimp [eps]
    have hMinLe := min_le_right (a - l) (r - a)
    linarith
  have hyLeft : l <= y := by
    have hyLower := (abs_lt.mp hy).1
    linarith
  have hyRight : y <= r := by
    have hyUpper := (abs_lt.mp hy).2
    linarith
  exact convex_integrableExpSet.ordConnected.out hl hr
    (And.intro hyLeft hyRight)
theorem Q8p
    {Omega : Type*} [MeasurableSpace Omega]
    {X : Omega -> Real} {mu : Measure Omega} {a d : Real}
    (hX : Filter.Eventually (fun w => 0 <= X w) (ae mu))
    (ha : Membership.mem
      (interior (ProbabilityTheory.integrableExpSet X mu)) a)
    (hd : 0 <= d)
    (hSummable : Summable (fun n : Nat =>
      (integral mu (fun w => X w ^ n * Real.exp (a * X w)) /
          (Nat.factorial n : Real)) * d ^ n)) :
    Membership.mem (ProbabilityTheory.integrableExpSet X mu) (a + d) := by
  let term : Nat -> Omega -> Real := fun n w =>
    (d ^ n / (Nat.factorial n : Real)) *
      (X w ^ n * Real.exp (a * X w))
  have hMomentIntegrable : forall n : Nat,
      Integrable (fun w => X w ^ n * Real.exp (a * X w)) mu := by
    intro n
    exact ProbabilityTheory.integrable_pow_mul_exp_of_mem_interior_integrableExpSet
      ha n
  have hTermIntegrable : forall n : Nat, Integrable (term n) mu := by
    intro n
    exact (hMomentIntegrable n).const_mul
      (d ^ n / (Nat.factorial n : Real))
  have hTermNonneg : forall n : Nat,
      Filter.Eventually (fun w => 0 <= term n w) (ae mu) := by
    intro n
    filter_upwards [hX] with w hw
    exact mul_nonneg
      (div_nonneg (pow_nonneg hd n) (Nat.cast_nonneg (Nat.factorial n)))
      (mul_nonneg (pow_nonneg hw n) (Real.exp_pos _).le)
  have hTermIntegral : forall n : Nat,
      integral mu (term n) =
        (integral mu (fun w => X w ^ n * Real.exp (a * X w)) /
          (Nat.factorial n : Real)) * d ^ n := by
    intro n
    dsimp [term]
    rw [integral_const_mul]
    ring
  have hTermSummable : forall w : Omega, Summable (fun n : Nat => term n w) := by
    intro w
    have hExp : Summable (fun n : Nat =>
        (d * X w) ^ n / (Nat.factorial n : Real)) :=
      NormedSpace.expSeries_div_summable (d * X w)
    have hScaled := hExp.mul_left (Real.exp (a * X w))
    apply hScaled.congr
    intro n
    dsimp [term]
    rw [mul_pow]
    ring
  have hPointwise : forall w : Omega,
      Real.exp ((a + d) * X w) = tsum (fun n : Nat => term n w) := by
    intro w
    calc
      Real.exp ((a + d) * X w) =
          Real.exp (a * X w) * Real.exp (d * X w) := by
        rw [add_mul, Real.exp_add]
      _ = Real.exp (a * X w) *
          tsum (fun n : Nat =>
            (d * X w) ^ n / (Nat.factorial n : Real)) := by
        have hExpTsum : Real.exp (d * X w) =
            tsum (fun n : Nat =>
              (d * X w) ^ n / (Nat.factorial n : Real)) := by
          apply Complex.ofReal_injective
          rw [Complex.ofReal_exp, Complex.exp]
          have hCast :
              ((tsum (fun n : Nat =>
                (d * X w) ^ n / (Nat.factorial n : Real)) : Real) : Complex) =
                tsum (fun n : Nat =>
                  ((d * X w : Real) : Complex) ^ n /
                    (Nat.factorial n : Complex)) := by
            rw [Complex.ofReal_tsum]
            apply tsum_congr
            intro n
            push_cast
            rfl
          rw [hCast]
          exact tendsto_nhds_unique
            (Complex.exp' (((d * X w : Real) : Complex))).tendsto_limit
            (NormedSpace.expSeries_div_summable
              (((d * X w : Real) : Complex))).hasSum.tendsto_sum_nat
        rw [hExpTsum]
      _ = tsum (fun n : Nat =>
          Real.exp (a * X w) *
            ((d * X w) ^ n / (Nat.factorial n : Real))) := by
        rw [<- (NormedSpace.expSeries_div_summable
          (d * X w)).tsum_mul_left]
      _ = tsum (fun n : Nat => term n w) := by
        apply tsum_congr
        intro n
        dsimp [term]
        rw [mul_pow]
        ring
  change Integrable (fun w => Real.exp ((a + d) * X w)) mu
  have hXMeasurable : AEMeasurable X mu :=
    ProbabilityTheory.aemeasurable_of_mem_interior_integrableExpSet ha
  refine And.intro
    ((Real.measurable_exp.comp_aemeasurable
      (hXMeasurable.const_mul (a + d))).aestronglyMeasurable) ?_
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (fun w => (Real.exp_pos _).le))]
  calc
    lintegral mu (fun w => ENNReal.ofReal (Real.exp ((a + d) * X w))) =
        lintegral mu (fun w => tsum (fun n : Nat =>
          ENNReal.ofReal (term n w))) := by
      apply lintegral_congr_ae
      filter_upwards [hX] with w hw
      rw [hPointwise w]
      exact ENNReal.ofReal_tsum_of_nonneg
        (fun n => by
          dsimp [term]
          exact mul_nonneg
            (div_nonneg (pow_nonneg hd n)
              (Nat.cast_nonneg (Nat.factorial n)))
            (mul_nonneg (pow_nonneg hw n) (Real.exp_pos _).le))
        (hTermSummable w)
    _ = tsum (fun n : Nat =>
        lintegral mu (fun w => ENNReal.ofReal (term n w))) := by
      rw [lintegral_tsum]
      intro n
      exact (hTermIntegrable n).aemeasurable.ennreal_ofReal
    _ = tsum (fun n : Nat => ENNReal.ofReal
        ((integral mu (fun w => X w ^ n * Real.exp (a * X w)) /
          (Nat.factorial n : Real)) * d ^ n)) := by
      apply tsum_congr
      intro n
      rw [<- ofReal_integral_eq_lintegral_ofReal
        (hTermIntegrable n) (hTermNonneg n), hTermIntegral]
    _ < Top.top := hSummable.tsum_ofReal_lt_top
theorem Q6y
    {Omega : Type*} [MeasurableSpace Omega]
    {X : Omega -> Real} {mu : Measure Omega} {a d : Real}
    {H : Real -> Real} {p : FormalMultilinearSeries Real Real Real}
    {r : ENNReal}
    (hX : Filter.Eventually (fun w => 0 <= X w) (ae mu))
    (ha : Membership.mem
      (interior (ProbabilityTheory.integrableExpSet X mu)) a)
    (hH : HasFPowerSeriesOnBall H p a r)
    (hEq : Filter.EventuallyEq (nhds a) (ProbabilityTheory.mgf X mu) H)
    (hd : 0 <= d)
    (hdBall : Membership.mem (Metric.eball a r) (a + d)) :
    Membership.mem (ProbabilityTheory.integrableExpSet X mu) (a + d) := by
  let q : FormalMultilinearSeries Real Real Real :=
    FormalMultilinearSeries.ofScalars Real (fun n : Nat =>
      (integral mu (fun w => X w ^ n * Real.exp (a * X w)) /
        (Nat.factorial n : Real)))
  have hMgf : HasFPowerSeriesAt (ProbabilityTheory.mgf X mu) q a := by
    dsimp [q]
    exact ProbabilityTheory.hasFPowerSeriesAt_mgf ha
  have hHq : HasFPowerSeriesAt H q a := hMgf.congr hEq
  choose rq hHqBall using hHq
  have hTransferred : HasFPowerSeriesOnBall H q a r :=
    hHqBall.exchange_radius hH
  have hSeries := hTransferred.hasSum_sub hdBall
  have hSummable : Summable (fun n : Nat =>
      (integral mu (fun w => X w ^ n * Real.exp (a * X w)) /
        (Nat.factorial n : Real)) * d ^ n) := by
    apply hSeries.summable.congr
    intro n
    dsimp [q]
    rw [FormalMultilinearSeries.ofScalars_apply_eq]
    simp only [add_sub_cancel_left, smul_eq_mul]
  exact Q8p hX ha hd hSummable
theorem Q53
    {Omega : Type*} [MeasurableSpace Omega]
    {X : Omega -> Real} {mu : Measure Omega}
    {a d sigma : Real} {H : Real -> Real}
    {p : FormalMultilinearSeries Real Real Real} {r : ENNReal}
    (hX : Filter.Eventually (fun w => 0 <= X w) (ae mu))
    (ha : Membership.mem
      (interior (ProbabilityTheory.integrableExpSet X mu)) a)
    (hH : HasFPowerSeriesOnBall H p sigma r)
    (haCenter : enorm (a - sigma) < r)
    (hEq : Filter.EventuallyEq (nhds a) (ProbabilityTheory.mgf X mu) H)
    (hd : 0 < d)
    (hCross : sigma < a + d)
    (hTarget : Membership.mem
      (Metric.eball a (r - enorm (a - sigma))) (a + d)) :
    And (sigma < a + d)
      (Membership.mem (ProbabilityTheory.integrableExpSet X mu) (a + d)) := by
  have hRecentered : HasFPowerSeriesOnBall H
      (p.changeOrigin (a - sigma)) a (r - enorm (a - sigma)) := by
    have hShift := hH.changeOrigin haCenter
    convert hShift using 1
    . ring
    . simp [enorm_eq_nnnorm]
  exact And.intro hCross
    (Q6y
      hX ha hRecentered hEq hd.le hTarget)
theorem Q27
    {Omega : Type*} [MeasurableSpace Omega]
    {X : Omega -> Real} {mu : Measure Omega}
    {sigma : Real} {H : Real -> Real}
    (hX : Filter.Eventually (fun w => 0 <= X w) (ae mu))
    (hBelow : forall a : Real, a < sigma ->
      Membership.mem
        (interior (ProbabilityTheory.integrableExpSet X mu)) a)
    (hH : AnalyticAt Real H sigma)
    (hEq : forall a : Real, a < sigma ->
      ProbabilityTheory.mgf X mu a = H a) :
    Exists fun t : Real => And (sigma < t)
      (Membership.mem (ProbabilityTheory.integrableExpSet X mu) t) := by
  choose p hp using hH
  choose r hBall using hp
  let r0 : ENNReal := min r 1
  have hr0Pos : 0 < r0 := by
    exact lt_min hBall.r_pos zero_lt_one
  have hr0Top : Not (r0 = Top.top) := by
    exact ne_of_lt (lt_of_le_of_lt (min_le_right r 1) ENNReal.one_lt_top)
  have hSmallBall : HasFPowerSeriesOnBall H p sigma r0 :=
    hBall.mono hr0Pos (min_le_left r 1)
  let R : Real := r0.toReal
  have hRPos : 0 < R := ENNReal.toReal_pos hr0Pos.ne' hr0Top
  have hRNonneg : 0 <= R := hRPos.le
  have hr0Eq : ENNReal.ofReal R = r0 := by
    exact ENNReal.ofReal_toReal hr0Top
  let eps : Real := R / 4
  let a : Real := sigma - eps
  let d : Real := 2 * eps
  have hEpsPos : 0 < eps := by
    dsimp [eps]
    positivity
  have hAPos : a < sigma := by
    dsimp [a]
    linarith
  have ha : Membership.mem
      (interior (ProbabilityTheory.integrableExpSet X mu)) a :=
    hBelow a hAPos
  have hEqNhd : Filter.EventuallyEq (nhds a)
      (ProbabilityTheory.mgf X mu) H := by
    filter_upwards [Iio_mem_nhds hAPos] with x hx
    exact hEq x hx
  have haCenter : enorm (a - sigma) < r0 := by
    rw [<- hr0Eq]
    rw [Real.enorm_eq_ofReal_abs]
    rw [ENNReal.ofReal_lt_ofReal_iff hRPos]
    dsimp [a, eps]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hdPos : 0 < d := by
    dsimp [d]
    positivity
  have hCross : sigma < a + d := by
    dsimp [a, d]
    linarith
  have hTarget : Membership.mem
      (Metric.eball a (r0 - enorm (a - sigma))) (a + d) := by
    rw [Metric.mem_eball, edist_dist]
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hdPos.le]
    rw [Real.enorm_eq_ofReal_abs]
    rw [abs_of_nonpos (by dsimp [a]; linarith : a - sigma <= 0)]
    rw [neg_sub]
    rw [<- hr0Eq, <- ENNReal.ofReal_sub R
      (by dsimp [a]; linarith : 0 <= sigma - a)]
    rw [ENNReal.ofReal_lt_ofReal_iff]
    . dsimp [a, d, eps]
      linarith
    . dsimp [a, eps]
      linarith
  have hStrict :=
    Q53
      hX ha hSmallBall haCenter hEqNhd hdPos hCross hTarget
  exact Exists.intro (a + d) hStrict
end
end ProbabilityTheory
end
end
section
public section
namespace RiemannZeta
open Filter MeasureTheory ProbabilityTheory Set
noncomputable section
def Qbd (s : Complex) : Complex :=
  Function.update
    (fun w : Complex => riemannZeta w - 1 / (w - 1)) 1
    (limUnder (nhdsWithin 1 (Set.compl {(1 : Complex)}))
      (fun w : Complex => riemannZeta w - 1 / (w - 1))) s
theorem Qc2
    {s : Complex} (hs : Not (s = 1)) :
    Qbd s = riemannZeta s - 1 / (s - 1) := by
  simp [Qbd, hs]
theorem Qbm :
    Differentiable Complex Qbd := by
  intro s
  let f : Complex -> Complex := fun w => riemannZeta w - 1 / (w - 1)
  by_cases hs : s = 1
  . subst s
    have hDiffAway : DifferentiableOn Complex f
        (Set.univ \ {1}) := by
      intro w hw
      have hwOne : Not (w = 1) := by
        exact Set.mem_compl_singleton_iff.mp hw.2
      have hNumerator : DifferentiableAt Complex
          (fun _ : Complex => (1 : Complex)) w := by fun_prop
      have hDenominator : DifferentiableAt Complex
          (fun z : Complex => z - 1) w := by fun_prop
      dsimp [f]
      exact ((differentiableAt_riemannZeta hwOne).sub
        (hNumerator.div hDenominator (sub_ne_zero.mpr hwOne))).differentiableWithinAt
    have hLittleO : (fun w : Complex => f w - f 1) =o[
        nhdsWithin 1 (Set.compl {(1 : Complex)})]
        (fun w : Complex => Inv.inv (w - 1)) := by
      refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
      . filter_upwards [self_mem_nhdsWithin] with w hw hwInv
        rw [inv_eq_zero, sub_eq_zero] at hwInv
        tauto
      . simp_rw [div_eq_mul_inv, inv_inv, sub_mul,
          (by ring_nf : nhds (0 : Complex) =
            nhds ((1 - 1) - f 1 * (1 - 1)))]
        apply Tendsto.sub
        . simp_rw [mul_comm (f _), f, mul_sub]
          apply riemannZeta_residue_one.sub
          refine Tendsto.congr' ?_
            (tendsto_const_nhds.mono_left nhdsWithin_le_nhds)
          filter_upwards [self_mem_nhdsWithin] with w hw
          field_simp [sub_ne_zero.mpr
            (Set.mem_compl_singleton_iff.mp hw)]
        . exact ((tendsto_id.sub tendsto_const_nhds).mono_left
            nhdsWithin_le_nhds).const_mul _
    have hFilled := Complex.differentiableOn_update_limUnder_of_isLittleO
      (s := Set.univ) (c := (1 : Complex)) univ_mem hDiffAway hLittleO
    change DifferentiableAt Complex
      (Function.update f 1
        (limUnder (nhdsWithin 1 (Set.compl {(1 : Complex)})) f)) 1
    exact (hFilled 1 (Set.mem_univ 1)).differentiableAt Filter.univ_mem
  . have hBase : DifferentiableAt Complex f s := by
      have hNumerator : DifferentiableAt Complex
          (fun _ : Complex => (1 : Complex)) s := by fun_prop
      have hDenominator : DifferentiableAt Complex
          (fun z : Complex => z - 1) s := by fun_prop
      dsimp [f]
      exact (differentiableAt_riemannZeta hs).sub
        (hNumerator.div hDenominator (sub_ne_zero.mpr hs))
    change DifferentiableAt Complex
      (Function.update f 1
        (limUnder (nhdsWithin 1 (Set.compl {(1 : Complex)})) f)) s
    apply hBase.congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with w hw
    simp [Function.update_of_ne
      (Set.mem_compl_singleton_iff.mp hw)]
def Q2t (s : Complex) : Complex :=
  1 + (s - 1) * Qbd s
theorem Q9q :
    Differentiable Complex Q2t := by
  intro s
  unfold Q2t
  have hConst : DifferentiableAt Complex
      (fun _ : Complex => (1 : Complex)) s := by fun_prop
  have hDifference : DifferentiableAt Complex
      (fun w : Complex => w - 1) s := by fun_prop
  exact hConst.add
    (hDifference.mul (Qbm s))
@[simp] theorem Qd8 :
    Q2t 1 = 1 := by
  unfold Q2t
  ring
theorem Q95
    {s : Complex} (hs : Not (s = 1)) :
    riemannZeta s = Q2t s / (s - 1) := by
  unfold Q2t
  rw [Qc2 hs]
  field_simp [sub_ne_zero.mpr hs]
  ring
theorem Q9e
    {s : Complex} (hsOne : Not (s = 1))
    (hZeta : Not (riemannZeta s = 0)) :
    Not (Q2t s = 0) := by
  intro hFactor
  have hIdentity := Q95 hsOne
  rw [hFactor, zero_div] at hIdentity
  exact hZeta hIdentity
def Q5o (x : Real) : Real :=
  x + 1 - (Int.ceil x : Real)
theorem Qcs (x : Real) :
    0 < Q5o x := by
  unfold Q5o
  have h := Int.ceil_lt_add_one x
  linarith
theorem Qd5 (x : Real) :
    Q5o x <= 1 := by
  unfold Q5o
  have h := Int.le_ceil x
  linarith
theorem Qbf
    (n : Nat) {x : Real}
    (hx : Membership.mem (Ioc ((n : Real) + 1) ((n : Real) + 2)) x) :
    Q5o x = x - ((n : Real) + 1) := by
  have hCeil : Int.ceil x = (n : Int) + 2 := by
    apply Int.ceil_eq_iff.mpr
    constructor
    case left =>
      push_cast
      linarith [hx.1]
    case right =>
      push_cast
      linarith [hx.2]
  unfold Q5o
  rw [hCeil]
  push_cast
  ring
theorem Qbq :
    (iUnion fun n : Nat =>
      Ioc ((n : Real) + 1) ((n : Real) + 2)) = Ioi (1 : Real) := by
  apply Set.ext
  intro x
  constructor
  case mp =>
    intro hx
    rw [mem_iUnion] at hx
    choose n hn using hx
    have hnNonneg : (0 : Real) <= (n : Real) := Nat.cast_nonneg n
    have hOneLe : (1 : Real) <= (n : Real) + 1 := by linarith
    exact hOneLe.trans_lt hn.1
  case mpr =>
    intro hx
    change 1 < x at hx
    have hxNonneg : 0 <= x := le_trans (by norm_num) hx.le
    let m : Nat := Nat.ceil x
    have hUpper : x <= (m : Real) := by
      exact Nat.le_ceil x
    have hLower : (m : Real) - 1 < x := by
      have h := Nat.ceil_lt_add_one hxNonneg
      dsimp [m] at hUpper h
      linarith
    have hmTwo : 2 <= m := by
      by_contra hm
      have hmLe : m <= 1 := by omega
      have hmCast : (m : Real) <= 1 := by exact_mod_cast hmLe
      exact (not_lt_of_ge (hUpper.trans hmCast)) hx
    let n : Nat := m - 2
    rw [mem_iUnion]
    refine Exists.intro n ?_
    have hnOne : n + 1 = m - 1 := by
      dsimp [n]
      omega
    have hnTwo : n + 2 = m := by
      dsimp [n]
      omega
    have hmOne : 1 <= m := le_trans (by norm_num) hmTwo
    constructor
    case left =>
      calc
        (n : Real) + 1 = ((n + 1 : Nat) : Real) := by push_cast; rfl
        _ = ((m - 1 : Nat) : Real) := congrArg Nat.cast hnOne
        _ = (m : Real) - 1 := by rw [Nat.cast_sub hmOne]; norm_num
        _ < x := hLower
    case right =>
      calc
        x <= (m : Real) := hUpper
        _ = ((n + 2 : Nat) : Real) := congrArg Nat.cast hnTwo.symm
        _ = (n : Real) + 2 := by push_cast; rfl
theorem Qbc :
    Pairwise (Function.onFun Disjoint fun n : Nat =>
      Ioc ((n : Real) + 1) ((n : Real) + 2)) := by
  intro i j hij
  obtain hijLt | hjiLt := lt_or_gt_of_ne hij
  case inl =>
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hCast : (i : Real) + 2 <= (j : Real) + 1 := by
      have hNat : i + 2 <= j + 1 := by omega
      exact_mod_cast hNat
    linarith [hxi.2, hxj.1]
  case inr =>
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hCast : (j : Real) + 2 <= (i : Real) + 1 := by
      have hNat : j + 2 <= i + 1 := by omega
      exact_mod_cast hNat
    linarith [hxj.2, hxi.1]
def Q13 (s x : Real) : Real :=
  Q5o x / x ^ (s + 1)
def Q9x (s : Real) : Real :=
  integral (volume.restrict (Ioi 1))
    (fun x : Real => Q13 s x)
theorem Q9u
    {s : Real} (hs : 0 < s) :
    IntegrableOn (Q13 s) (Ioi 1) := by
  have hMajorant : IntegrableOn (fun x : Real => x ^ (-(s + 1))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  apply hMajorant.mono'
  case hf =>
    apply Measurable.aestronglyMeasurable
    unfold Q13 Q5o
    measurability
  case h =>
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hxPos : 0 < x := lt_trans (by norm_num) hx
    have hDenomNonneg : 0 <= x ^ (s + 1) :=
      Real.rpow_nonneg hxPos.le _
    have hValueNonneg : 0 <= Q13 s x := by
      unfold Q13
      exact div_nonneg (Qcs x).le hDenomNonneg
    calc
      norm (Q13 s x) =
          Q13 s x := abs_of_nonneg hValueNonneg
      _ <= 1 / x ^ (s + 1) := by
        unfold Q13
        exact div_le_div_of_nonneg_right (Qd5 x) hDenomNonneg
      _ = x ^ (-(s + 1)) := by
        rw [Real.rpow_neg hxPos.le]
        simp only [one_div]
theorem Qbh
    (n : Nat) (s : Real) :
    integral (volume.restrict (Ioc ((n : Real) + 1) ((n : Real) + 2)))
        (fun x : Real => Q13 s x) =
      ZetaAsymptotics.term (n + 1) s := by
  unfold ZetaAsymptotics.term
  rw [intervalIntegral.integral_of_le (by linarith :
    ((n + 1 : Nat) : Real) <= ((n + 1 : Nat) : Real) + 1)]
  push_cast
  ring_nf
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hxCell : Membership.mem
      (Ioc ((n : Real) + 1) ((n : Real) + 2)) x := by
    simpa [add_comm] using hx
  unfold Q13
  rw [Qbf n hxCell]
  push_cast
  ring
theorem Qbj
    {s : Real} (hs : 0 < s) :
    Q9x s = ZetaAsymptotics.termTSum s := by
  unfold Q9x ZetaAsymptotics.termTSum
  rw [Qbq.symm]
  rw [MeasureTheory.integral_iUnion
    (fun _ => measurableSet_Ioc)
    Qbc
    (by simpa [Qbq] using
      Q9u hs)]
  apply tsum_congr
  intro n
  exact Qbh n s
def Q6v (x : Real) : NNReal :=
  Real.toNNReal (Q5o x / x)
theorem Qa3 :
    Measurable Q6v := by
  unfold Q6v Q5o
  measurability
def Q6z : Measure Real :=
  (volume.restrict (Ioi 1)).withDensity
    (fun x : Real => Q6v x)
theorem Qcy
    {x : Real} (hx : 1 < x) :
    (Q6v x : Real) = Q5o x / x := by
  unfold Q6v
  rw [Real.coe_toNNReal]
  exact div_nonneg (Qcs x).le (le_trans (by norm_num) hx.le)
theorem Q7t
    {t x : Real} (hx : 1 < x) :
    (Q6v x : Real) * Real.exp (t * Real.log x) =
      Q13 (-t) x := by
  have hxPos : 0 < x := lt_trans (by norm_num) hx
  rw [Qcy hx]
  unfold Q13
  rw [Real.rpow_def_of_pos hxPos]
  have hExp : Real.exp (t * Real.log x) *
      Real.exp (Real.log x * (-t + 1)) = x := by
    calc
      Real.exp (t * Real.log x) * Real.exp (Real.log x * (-t + 1)) =
          Real.exp (t * Real.log x + Real.log x * (-t + 1)) :=
        (Real.exp_add _ _).symm
      _ = Real.exp (Real.log x) := by congr 1; ring
      _ = x := Real.exp_log hxPos
  field_simp [Real.exp_ne_zero, hxPos.ne']
  calc
    Q5o x * Real.exp (t * Real.log x) *
        Real.exp (Real.log x * (-t + 1)) =
      Q5o x *
        (Real.exp (t * Real.log x) *
          Real.exp (Real.log x * (-t + 1))) := by ring
    _ = Q5o x * x := by rw [hExp]
theorem Qa9
    {s : Real} (_hs : 0 < s) :
    ProbabilityTheory.mgf Real.log Q6z (-s) =
      Q9x s := by
  unfold ProbabilityTheory.mgf Q6z Q9x
  rw [integral_withDensity_eq_integral_smul Qa3]
  apply integral_congr_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  change (Q6v x : Real) * Real.exp (-s * Real.log x) =
    Q13 s x
  simpa using Q7t (t := -s) hx
theorem Q9o
    {t : Real} (ht : t < 0) :
    Integrable (fun x : Real => Real.exp (t * Real.log x))
      Q6z := by
  unfold Q6z
  rw [integrable_withDensity_iff_integrable_smul Qa3]
  apply (Q9u (neg_pos.mpr ht)).congr_fun
  case hst =>
    intro x hx
    change Q13 (-t) x =
      (Q6v x : Real) * Real.exp (t * Real.log x)
    exact (Q7t (t := t) hx).symm
  case hs =>
    exact measurableSet_Ioi
theorem Q8z
    {t : Real} (ht : t < 0) :
    Membership.mem
      (ProbabilityTheory.integrableExpSet Real.log Q6z) t :=
  Q9o ht
theorem Qbn
    {s : Real} (hs : 0 < s) :
    AnalyticAt Real ZetaAsymptotics.termTSum s := by
  have hLeft := Q8z
    (t := -2 * s) (by linarith)
  have hRight := Q8z
    (t := -s / 2) (by linarith)
  have hInterior := Q1n
    hLeft hRight (by linarith : -2 * s < -s) (by linarith : -s < -s / 2)
  have hMgf : AnalyticAt Real
      (ProbabilityTheory.mgf Real.log Q6z) (-s) :=
    ProbabilityTheory.analyticAt_mgf hInterior
  have hComp : AnalyticAt Real
      (fun u : Real =>
        ProbabilityTheory.mgf Real.log Q6z (-u)) s := by
    simpa [Function.comp_def] using hMgf.comp (analyticAt_id.neg)
  have hEq : Filter.EventuallyEq (nhds s)
      (fun u : Real =>
        ProbabilityTheory.mgf Real.log Q6z (-u))
      ZetaAsymptotics.termTSum := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    rw [Qa9 hu]
    exact Qbj hu
  exact (analyticAt_congr hEq).mp hComp
theorem Qd2
    {s : Real} (_hs : 0 < s) :
    0 <= ZetaAsymptotics.termTSum s := by
  unfold ZetaAsymptotics.termTSum
  exact tsum_nonneg (fun n => ZetaAsymptotics.term_nonneg (n + 1) s)
set_option maxHeartbeats 300000 in
theorem Qaf
    {s : Real} (hs : 1 < s) :
    Q2t (s : Complex) =
      (s * (1 - (s - 1) * ZetaAsymptotics.termTSum s) : Real) := by
  let Z : Real := tsum fun n : Nat =>
    1 / ((n : Real) + 1) ^ s
  let T : Real := ZetaAsymptotics.termTSum s
  change Q2t (s : Complex) =
    ((s * (1 - (s - 1) * T) : Real) : Complex)
  have hRealSummable : Summable (fun n : Nat =>
      1 / ((n : Real) + 1) ^ s) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_rpow.mpr hs))
  have hCast : (Z : Complex) = tsum fun n : Nat =>
      1 / ((n : Complex) + 1) ^ (s : Complex) := by
    dsimp [Z]
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [Complex.ofReal_div, Complex.ofReal_one]
    rw [Complex.ofReal_cpow (by positivity : 0 <= (n : Real) + 1) s]
    push_cast
    rfl
  have hZeta : riemannZeta (s : Complex) = (Z : Complex) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
    exact hCast.symm
  have hLimit := ZetaAsymptotics.zeta_limit_aux1 hs
  change Z - 1 / (s - 1) =
    1 - s * T at hLimit
  have hsOne : Not ((s : Complex) = 1) := by
    exact Complex.ofReal_ne_one.mpr (ne_of_gt hs)
  have hPole := Q95 hsOne
  rw [hZeta] at hPole
  have hsSub : Not (s - 1 = 0) := sub_ne_zero.mpr (ne_of_gt hs)
  have hPoleMul : Q2t (s : Complex) =
      (Z : Complex) * ((s : Complex) - 1) := by
    exact (div_eq_iff (sub_ne_zero.mpr hsOne)).mp hPole.symm
  have hReal : Z * (s - 1) =
      s * (1 - (s - 1) * T) := by
    have hZ : Z = 1 / (s - 1) +
        (1 - s * T) := by
      linarith [hLimit]
    calc
      Z * (s - 1) =
          (1 / (s - 1) +
            (1 - s * T)) * (s - 1) := by
        rw [hZ]
      _ = 1 + (1 - s * T) * (s - 1) := by
        rw [add_mul]
        simp [hsSub]
      _ = s * (1 - (s - 1) * T) := by
        ring
  calc
    Q2t (s : Complex) =
        (Z : Complex) * ((s : Complex) - 1) := hPoleMul
    _ = ((Z * (s - 1) : Real) : Complex) := by push_cast; rfl
    _ = ((s * (1 - (s - 1) * T) : Real) : Complex) :=
      congrArg Complex.ofReal hReal
theorem Qag
    {s : Real} (hs : 0 < s) :
    (Q2t (s : Complex)).re =
      s * (1 - (s - 1) * ZetaAsymptotics.termTSum s) := by
  let F : Real -> Real := fun u => (Q2t (u : Complex)).re
  let G : Real -> Real := fun u =>
    u * (1 - (u - 1) * ZetaAsymptotics.termTSum u)
  have hF : AnalyticOnNhd Real F (Ioi 0) := by
    intro u hu
    exact Q9q.analyticAt (u : Complex) |>.re_ofReal
  have hG : AnalyticOnNhd Real G (Ioi 0) := by
    intro u hu
    have hTerm := Qbn hu
    have hSub : AnalyticAt Real (fun v : Real => v - 1) u :=
      analyticAt_id.sub analyticAt_const
    have hProduct : AnalyticAt Real
        (fun v : Real => (v - 1) * ZetaAsymptotics.termTSum v) u :=
      hSub.mul hTerm
    have hBracket : AnalyticAt Real
        (fun v : Real => 1 -
          (v - 1) * ZetaAsymptotics.termTSum v) u :=
      analyticAt_const.sub hProduct
    have hReal : AnalyticAt Real
        (fun v : Real => v *
          (1 - (v - 1) * ZetaAsymptotics.termTSum v)) u :=
      analyticAt_id.mul hBracket
    exact hReal
  have hEqNhd : Filter.EventuallyEq (nhds (2 : Real)) F G := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 : Real) < 2)] with u hu
    have hIdentity := Qaf hu
    simpa [F, G] using congrArg Complex.re hIdentity
  have hEqOn : EqOn F G (Ioi 0) :=
    hF.eqOn_of_preconnected_of_eventuallyEq
      hG (convex_Ioi (0 : Real)).isPreconnected (by norm_num) hEqNhd
  exact hEqOn hs
theorem Q6d
    {s : Real} (hs : Membership.mem (Ioo (0 : Real) 1) s) :
    Not (Q2t (s : Complex) = 0) := by
  have hIdentity := Qag hs.1
  have hTermNonneg := Qd2 hs.1
  have hCoefficientNonpos :
      (s - 1) * ZetaAsymptotics.termTSum s <= 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2.le) hTermNonneg
  have hRealPos :
      0 < s * (1 - (s - 1) * ZetaAsymptotics.termTSum s) := by
    apply mul_pos hs.1
    linarith
  intro hZero
  have hReZero : (Q2t (s : Complex)).re = 0 := by
    rw [hZero]
    exact Complex.zero_re
  rw [hIdentity] at hReZero
  linarith
theorem Qam
    {s : Real} (hs : Membership.mem (Ioo (0 : Real) 1) s) :
    Not (riemannZeta (s : Complex) = 0) := by
  have hsOne : Not ((s : Complex) = 1) := by
    exact Complex.ofReal_ne_one.mpr (ne_of_lt hs.2)
  rw [Q95 hsOne]
  exact div_ne_zero
    (Q6d hs)
    (sub_ne_zero.mpr hsOne)
theorem Qau
    {s : Real} (hs : 0 < s) :
    Not (Q2t (s : Complex) = 0) := by
  by_cases hsLt : s < 1
  case pos =>
    exact Q6d
      (And.intro hs hsLt)
  case neg =>
    by_cases hsEq : s = 1
    case pos =>
      subst s
      simp
    case neg =>
      have hsGt : 1 < s := lt_of_le_of_ne (not_lt.mp hsLt) (Ne.symm hsEq)
      have hsOne : Not ((s : Complex) = 1) :=
        Complex.ofReal_ne_one.mpr (ne_of_gt hsGt)
      have hZeta : Not (riemannZeta (s : Complex) = 0) :=
        riemannZeta_ne_zero_of_one_lt_re (by simpa using hsGt)
      exact Q9e hsOne hZeta
end
end RiemannZeta
end
end
section
namespace RS_prime
open scoped Topology
open Chebyshev Finset Nat Real MeasureTheory Filter Asymptotics
variable [RS_prime.pntFact] in
theorem pnt : ∃ C ≥ 0, ∀ x ≥ 2, |θ x - x| ≤ C * x / log x ^ 2 := RS_prime.pntFact.out
theorem eq_413 {f : ℝ → ℝ} {x : ℝ} (hx : 2 ≤ x) (hf : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ f t)
    (hd : IntervalIntegrable (fun t => deriv (fun s ↦ f s / log s) t) volume 2 x) :
    ∑ p ∈ filter Prime (Iic ⌊x⌋₊), f p = f x * θ x / log x -
      ∫ y in 2..x, θ y * deriv (fun t ↦ f t / log t) y := by
  rw [sum_filter, Iic_eq_Icc, bot_eq_zero]
  let a : ℕ → ℝ := Set.indicator (setOf Nat.Prime) (fun n ↦ log n)
  have ha (n : ℕ) : a n = if Nat.Prime n then Real.log n else 0 := by
    by_cases h : Nat.Prime n
    · rw [if_pos h]
      exact Set.indicator_of_mem h _
    · rw [if_neg h]
      exact Set.indicator_of_notMem h _
  have hsum (y : ℝ) :
      (∑ n ∈ Icc 0 ⌊y⌋₊, if Nat.Prime n then Real.log n else 0) = θ y := by
    rw [theta_eq_sum_Icc, Finset.sum_filter]
  trans ∑ n ∈ Icc 0 ⌊x⌋₊, (f n / Real.log n) * a n
  · refine sum_congr rfl fun n hn ↦ ?_
    split_ifs with h
    · have : Real.log n ≠ 0 := log_ne_zero_of_pos_of_ne_one (mod_cast h.pos) (mod_cast h.ne_one)
      rw [ha n, if_pos h]
      field_simp
    · rw [ha n, if_neg h]
      simp
  rw [sum_mul_eq_sub_integral_mul₁ a (f := fun n ↦ (f n / log n)) (by simp [a]) (by simp [a]) _ _ (intervalIntegrable_iff_integrableOn_Icc_of_le hx|>.mp hd),
    ← intervalIntegral.integral_of_le hx, theta_eq_sum_Icc]
  · simp_rw [ha, hsum]
    rw [← theta_eq_sum_Icc]
    ring_nf
    congr 1
    apply intervalIntegral.integral_congr
    intro y hy
    ring
  · intro t ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
private lemma Qcr {a b : ℝ} (h : a < b) :
    Set.Ioc a b \ Set.Ioo a b = {b} := by
  ext t
  simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_singleton_iff, not_and, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact le_antisymm h2 (h3 h1)
  · rintro rfl; exact ⟨⟨h, le_refl _⟩, fun _ => le_refl _⟩
theorem eq_414 {f : ℝ → ℝ} {x : ℝ} (hx : 2 ≤ x) (hf : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ f t)
    (hd : IntervalIntegrable (fun t => deriv (fun s ↦ f s / log s) t) volume 2 x) :
    ∑ p ∈ filter Prime (Iic ⌊x⌋₊), f p =
    (∫ y in 2..x, f y / log y) + 2 * f 2 / Real.log 2 +
    f x * (θ x - x) / log x -
    ∫ y in 2..x, (θ y - y) * deriv (fun s ↦ f s / log s) y :=
  let hcc := Set.uIcc_of_le hx
  let hoc := Set.uIoc_of_le hx
  have hm : Set.Ioo 2 x ∈ ae (volume.restrict (Set.Ioc 2 x)) := by
    by_cases hp : 2 < x
    · rw [mem_ae_iff, Measure.restrict_apply' measurableSet_Ioc, ← Set.sdiff_eq_compl_inter,
        Qcr hp, volume_singleton]
    · simp_all
  have hae : (fun t ↦ deriv (fun s ↦ f s / log s) t) =ᶠ[ae (volume.restrict (Set.Ioc 2 x))]
    derivWithin (fun t ↦ f t / log t) (Set.uIcc 2 x) := by
    filter_upwards [hm] with y hy
    have : Set.Icc 2 x ∈ 𝓝 y := mem_nhds_iff.2
      ⟨Set.Ioo 2 x, Set.Ioo_subset_Icc_self, ⟨isOpen_Ioo, hy⟩⟩
    refine (DifferentiableAt.derivWithin ?_ (uniqueDiffWithinAt_of_mem_nhds (hcc ▸ this))).symm
    refine (hf y (Set.Ioo_subset_Icc_self hy)).fun_div
      (differentiableAt_log (by simp_all; linarith)) ?_
    linarith [Real.log_pos (by simp_all; linarith)]
  calc
  _ = f x * (θ x - x) / log x + x * f x / log x -
    (∫ y in 2..x, (θ y - y) * deriv (fun t ↦ f t / log t) y) -
    ∫ y in 2..x, y * deriv (fun t ↦ f t / log t) y := by
    rw [eq_413 hx hf hd, ← tsub_add_eq_tsub_tsub, ← intervalIntegral.integral_add _
      (hd.continuousOn_mul (by fun_prop))]
    · ring_nf
    · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).2 ?_
      have hb : ∀ᵐ y ∂volume.restrict (Set.Ioc 2 x), ‖θ y - y‖ ≤ θ x + x := by
        refine ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => ?_)
        calc
        _ ≤ ‖θ y‖ + ‖y‖ := by bound
        _ = θ y + y := by rw [norm_of_nonneg (theta_nonneg y), norm_of_nonneg (by grind : 0 ≤ y)]
        _ ≤ θ x + x := add_le_add (theta_mono hy.2) hy.2
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).1 hd).bdd_mul
        (theta_mono.measurable.aestronglyMeasurable.sub (by fun_prop)) hb
  _ = f x * (θ x - x) / log x +
    ((∫ y in 2..x, 1 * (f y / log y) + y * derivWithin (fun t ↦ f t / log t) (Set.uIcc 2 x) y) +
    2 * f 2 / log (2 : ℝ)) -
    (∫ y in 2..x, (θ y - y) * deriv (fun t ↦ f t / log t) y) -
    ∫ y in 2..x, y * deriv (fun t ↦ f t / log t) y := by
    rw [← sub_add_cancel (x * f x / log x) (2 * f 2 / log (2 : ℝ)),
      intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivWithinAt, mul_div, mul_div]
    · intro y _; exact (hasDerivAt_id' y).hasDerivWithinAt
    · refine fun y hy ↦ (hf y (hcc ▸ hy)|>.fun_div ?_ ?_).differentiableWithinAt.hasDerivWithinAt
      · exact differentiableAt_log (by simp_all; linarith)
      · linarith [Real.log_pos (by simp_all; linarith)]
    · exact intervalIntegrable_const
    · exact hd.congr_ae (hoc ▸ hae)
  _ = f x * (θ x - x) / log x +
    ((∫ y in 2..x, f y / log y) + (∫ y in 2..x, y * deriv (fun t ↦ f t / log t) y) +
    2 * f 2 / log (2 : ℝ)) -
    (∫ y in 2..x, (θ y - y) * deriv (fun t ↦ f t / log t) y) -
    ∫ y in 2..x, y * deriv (fun t ↦ f t / log t) y := by
    have : (fun y ↦ y * deriv (fun t ↦ f t / log t) y) =ᶠ[ae (volume.restrict (Set.Ioc 2 x))]
      fun y ↦ y * derivWithin (fun t ↦ f t / log t) (Set.uIcc 2 x) y := by
      filter_upwards [Filter.eventually_iff.1 hae.eventually] with y hy
      grind
    have hi := intervalIntegral.integral_congr_ae_restrict (hoc ▸ this)
    simp only [one_mul, sub_left_inj, add_right_inj, add_left_inj, hi]
    refine intervalIntegral.integral_add (ContinuousOn.intervalIntegrable_of_Icc hx ?_) ?_
    · refine ContinuousOn.div₀ ?_ (continuousOn_log.mono (by grind))
        (fun x hx => by linarith [Real.log_pos (by simp_all; linarith)])
      exact fun y hy ↦ (hf y hy).continuousAt.continuousWithinAt
    · exact (hd.continuousOn_mul (by fun_prop)).congr_ae (hoc ▸ this)
  _ = _ := by ring
noncomputable def L (f : ℝ → ℝ) : ℝ :=
    2 * f 2 / Real.log 2 - ∫ y in Set.Ioi 2, (θ y - y) * deriv (fun t ↦ f t / log t) y
open intervalIntegral in
theorem _root_.intervalIntegral.Qbw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {f : ℝ → E} {μ : Measure ℝ} (ha : IntegrableOn f (Set.Ioi a) μ)
    (hb : IntegrableOn f (Set.Ioi b) μ) :
    ∫ (x : ℝ) in a..b, f x ∂μ + ∫ (x : ℝ) in Set.Ioi b, f x ∂μ
    = ∫ (x : ℝ) in Set.Ioi a, f x ∂μ := by
  wlog hab : a ≤ b generalizing a b
  · rw [integral_symm, ← this hb ha (le_of_not_ge hab)]; grind
  rw [integral_of_le hab, ← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (ha.mono_set Set.Ioc_subset_Ioi_self) hb, Set.Ioc_union_Ioi_eq_Ioi hab]
theorem Q3p (n : ℕ) (m : ℕ) {x : ℝ} (hx : 1 < x) (y : ℝ) :
    IntegrableOn (fun t ↦ 1 / (t ^ n * Real.log t ^ m)) (Set.Ioc x y) volume := by
  by_cases h : x < y
  · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    refine ContinuousOn.div₀ (by fun_prop) (ContinuousOn.mul (by fun_prop) ?_) ?_
    · exact (continuousOn_log.mono (by grind)).pow m
    · simp_all; grind
  · simp_all
theorem Q9p {n : ℕ} (hn : 1 < n) {x : ℝ} (hx : 1 < x) :
    IntegrableOn (fun t ↦ 1 / (t * Real.log t ^ n)) (Set.Ioi x) volume := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (log x ^ (1 - (n : ℝ)) / (n - 1)) x
    (fun k => ?_) tendsto_natCast_atTop_atTop ?_
  · simpa using Q3p 1 n hx k
  · have : 0 < (n : ℝ) - 1 := by linarith [(one_lt_cast (α := ℝ)).2 hn]
    refine Tendsto.congr' (f₁ := fun i : ℕ => (log i : ℝ) ^ (1 - (n : ℝ)) / (1 - (n : ℝ)) -
      (log x) ^ (1 - (n : ℝ)) / (1 - (n : ℝ))) ?_ ?_
    · have := tendsto_def.1 tendsto_natCast_atTop_atTop (Set.Ici x) (Ici_mem_atTop x)
      filter_upwards [this] with i hi
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r => log r ^ (1 - (n : ℝ)) / (1 - (n : ℝ))) (fun z hz => ?_) ?_).symm
      · simp_all only [preimage_Ici, Set.mem_Ici, ceil_le, Set.uIcc_of_le, Set.mem_Icc]
        have := Real.log_pos (by linarith)
        rw [norm_of_nonneg <| one_div_nonneg.2 (mul_nonneg (by grind) (pow_nonneg this.le n))]
        refine (((hasDerivAt_log (by grind)).rpow_const (by grind)).div_const _).congr_deriv ?_
        have : 1 - (n : ℝ) ≠ 0 := by linarith
        simp [field]
      · apply IntervalIntegrable.norm
        simpa using (intervalIntegrable_iff_integrableOn_Ioc_of_le hi).2
          (Q3p 1 n hx i)
    · suffices h : Tendsto (fun i : ℕ ↦ Real.log i ^ (1 - (n : ℝ)) / (1 - n)) atTop (𝓝 0) from by
        have : (log x ^ (1 - (n : ℝ)) / (n - 1)) = 0 - (log x ^ (1 - (n : ℝ)) / (1 - n)) := by grind
        exact this ▸ h.sub_const (log x ^ (1 - (n : ℝ)) / (1 - n))
      simpa using (((tendsto_rpow_neg_atTop this).comp tendsto_log_atTop).comp
        tendsto_natCast_atTop_atTop).div_const (1 - (n : ℝ))
theorem Qcx {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Set.Ici 2)) {C : ℝ}
    (hC : ∀ x ∈ Set.Ici 2, |f x| ≤ C / x ∧ |deriv f x| ≤ C / x ^ 2) :
    ∀ᵐ (a : ℝ) ∂volume.restrict (Set.Ioi 2), ‖deriv (fun t ↦ f t / log t) a‖ ≤
    C * (1 / (a ^ 2 * log a) + 1 / (a ^ 2 * log a ^ 2)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  calc
  _ = ‖deriv f a / log a - f a / (a * log a ^ 2)‖ := by
    congr
    rw [deriv_fun_div, deriv_log]
    · field_simp
    · exact hf.differentiableAt (mem_nhds_iff.2 ⟨Set.Ioi 2, Set.Ioi_subset_Ici_self,
        ⟨isOpen_Ioi, ha⟩⟩)
    · exact differentiableAt_log_iff.2 (by grind)
    · simp_all; grind
  _ ≤ ‖deriv f a‖ / ‖log a‖ + ‖f a‖ / ‖a * log a ^ 2‖ := by rw [← norm_div, ← norm_div]; bound
  _ = |deriv f a| / ‖log a‖ + |f a| / ‖a * log a ^ 2‖ := by simp
  _ ≤ C / a ^ 2 / ‖log a‖ + C / a / ‖a * log a ^ 2‖ := by
    gcongr
    exacts [(hC a (Set.Ioi_subset_Ici_self ha)).2, (hC a (Set.Ioi_subset_Ici_self ha)).1]
  _ = C / a ^ 2 / log a + C / a / (a * log a ^ 2) := by
    congr <;> rw [norm_of_nonneg]
    · exact log_nonneg (by grind)
    · exact mul_nonneg (by grind) (pow_nonneg (log_nonneg (by grind)) 2)
  _ = _ := by field_simp
variable [RS_prime.pntFact] in
theorem Qcp {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Set.Ici 2)) {C : ℝ}
    (hC : ∀ x ∈ Set.Ici 2, |f x| ≤ C / x ∧ |deriv f x| ≤ C / x ^ 2) :
    IntegrableOn (fun y ↦ (θ y - y) * deriv (fun t ↦ f t / log t) y) (Set.Ioi 2) volume
    ∧ ∀ x ≥ 2, IntervalIntegrable (fun t ↦ deriv (fun s ↦ f s / Real.log s) t) volume 2 x := by
  obtain ⟨A, hA⟩ := pnt
  refine ⟨Integrable.mono' (g := fun t => (A * C) * (1 / (t * log t ^ 3) + 1 / (t * log t ^ 4)))
    ?_ ?_ ?_, fun x hx => ?_⟩
  · refine ((Q9p ?_ ?_).add (Q9p ?_ ?_)).const_mul
      (A * C) <;> linarith
  · exact (theta_mono.measurable.aestronglyMeasurable.sub (by fun_prop)).mul
      (aestronglyMeasurable_deriv _ _)
  · filter_upwards [Qcx hf hC, ae_restrict_mem measurableSet_Ioi] with a ha ho
    calc
    _ = |(θ a - a)| * ‖deriv (fun t ↦ f t / log t) a‖ := by simp
    _ ≤ A * a / log a ^ 2 * (C * (1 / (a ^ 2 * log a) + 1 / (a ^ 2 * log a ^ 2))) := by
      gcongr
      · exact div_nonneg (mul_nonneg hA.1 (by grind)) (pow_nonneg (log_nonneg (by grind)) 2)
      · exact hA.2 a (Set.mem_Ioi.1 ho).le
    _ = _ := by field_simp
  · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).2 (Integrable.mono'
      (Integrable.const_mul (Integrable.add ?_ ?_) C) (aestronglyMeasurable_deriv _ _)
      (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Ioi_self (Qcx hf hC)))
    · simpa using! Q3p 2 1 (by linarith : 1 < (2 : ℝ)) x
    · simpa using! Q3p 2 2 (by linarith : 1 < (2 : ℝ)) x
theorem eq_415 {f : ℝ → ℝ} (hf : ∀ t ∈ Set.Ici 2, DifferentiableAt ℝ f t) {x : ℝ} (hx : 2 ≤ x)
    (hft : IntegrableOn (fun y ↦ (θ y - y) * deriv (fun t ↦ f t / log t) y) (Set.Ioi 2) volume)
    (hfi : IntervalIntegrable (fun t ↦ deriv (fun s ↦ f s / Real.log s) t) volume 2 x) :
    ∑ p ∈ filter Prime (Iic ⌊x⌋₊), f p = (∫ y in 2..x, f y / log y) + L f +
    f x * (θ x - x) / log x + ∫ y in Set.Ioi x, (θ y - y) * deriv (fun s ↦ f s / log s) y := by
  rw [eq_414 hx (fun t ht ↦ hf t (by grind)) hfi, L, ← intervalIntegral.Qbw hft
    (hft.mono_set (Set.Ioi_subset_Ioi hx))]
  ring
theorem Qc3 {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {μ : Measure ℝ} (a : ℝ) (hfi : IntegrableOn f (Set.Ioi a) μ)
    {l : Filter ι} {b : ι → ℝ} [IsCountablyGenerated l] (hb : Tendsto b l atTop) :
    Tendsto (fun i => ∫ x in Set.Ioi (b i), f x ∂μ) l (𝓝 0) := by
  have : ∀ᶠ i in l, ∫ x in Set.Ioi a, f x ∂μ - ∫ x in a..b i, f x ∂μ =
    ∫ x in Set.Ioi (b i), f x ∂μ := by
    filter_upwards [hb.eventually_mem (Ici_mem_atTop a)] with i hi
    rw [sub_eq_iff_eq_add', intervalIntegral.Qbw hfi
      (hfi.mono_set (Set.Ioi_subset_Ioi hi))]
  exact Tendsto.congr' this (sub_self (∫ x in Set.Ioi a, f x ∂μ) ▸ (Tendsto.const_sub _ <|
    intervalIntegral_tendsto_integral_Ioi a hfi hb))
noncomputable def _root_.Q2d : ℝ := - log (log 2) + L (fun x => 1 / x)
variable [RS_prime.pntFact] in
theorem Q3q : IntegrableOn (fun y ↦ (θ y - y) *
    deriv (fun t ↦ 1 / t / Real.log t) y) (Set.Ioi 2) volume ∧
    ∀ x ≥ 2, IntervalIntegrable (fun t ↦ deriv (fun s ↦ 1 / s / Real.log s) t) volume 2 x := by
  refine Qcp (C := 1) (by fun_prop (disch := grind)) (fun x hx => ⟨?_, ?_⟩)
  · rw [abs_of_nonneg (one_div_nonneg.2 (by grind))]
  · rw [deriv_fun_div (differentiableAt_const 1) differentiableAt_id (by grind), abs_div]
    simp
variable [RS_prime.pntFact] in
theorem Q8c {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ filter Prime (Iic ⌊x⌋₊), 1 / (p : ℝ) =
    log (log x) + Q2d + (θ x - x) / (x * log x) +
    ∫ y in Set.Ioi x, (θ y - y) * deriv (fun s ↦ 1 / s / Real.log s) y := by
  have integral_eq_loglog : ∫ y in 2..x, 1 / y / log y = log (log x) - log (log 2) := by
    have {y} (hy : y ∈ Set.uIcc 2 x) := (Set.uIcc_of_le hx ▸ hy).1
    have {y} (hy : y ∈ Set.uIcc 2 x) : log y ≠ 0 :=
      log_ne_zero_of_pos_of_ne_one (by grind) (by grind)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log ∘ log) (fun y hy => ?_) ?_
    · convert! (hasDerivAt_log (this hy)).comp y (hasDerivAt_log (by grind)) using 1
      field_simp
    · exact ContinuousOn.intervalIntegrable_of_Icc hx (by fun_prop (disch := aesop))
  rw [eq_415 (by fun_prop (disch := grind)) hx Q3q.1
    (Q3q.2 x hx), integral_eq_loglog, Q2d]
  ring
variable [RS_prime.pntFact] in
theorem Qc8 : Filter.atTop.Tendsto (fun x : ℝ ↦
    ∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊), 1 / (p : ℝ) - log (log x)) (𝓝 Q2d) := by
  have lem : ∀ᶠ x in atTop, Q2d + ((θ x - x) / (x * log x) +
    ∫ y in Set.Ioi x, (θ y - y) * deriv (fun s ↦ 1 / s / Real.log s) y) =
    ∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊), 1 / (p : ℝ) - log (log x):= by
    filter_upwards [Ici_mem_atTop 2] with y hy
    rw [Q8c hy]
    ring
  rw [← add_zero Q2d, ← add_zero 0]
  refine (tendsto_const_nhds.add (Tendsto.add ?_
    (Qc3 2 Q3q.1 tendsto_id))).congr' lem
  · obtain ⟨C, hC⟩ := pnt
    refine squeeze_zero_norm' (a := fun x => C / Real.log x ^ 3) ?_ ?_
    · filter_upwards [Ici_mem_atTop 2] with y hy
      have h1 {y : ℝ} (hy : y ∈ Set.Ici 2) : 0 < y := by grind
      have h2 {y : ℝ} (hy : y ∈ Set.Ici 2) : 0 ≤ log y := log_nonneg (by grind)
      simp only [norm_div, norm_mul, norm_of_nonneg (h1 hy).le, norm_eq_abs, norm_of_nonneg (h2 hy)]
      grw [hC.2 y hy]
      · rw [div_right_comm, ← div_div, mul_div_cancel_right₀ _ (by grind)]; field_simp; rfl
      · exact mul_nonneg (h1 hy).le (h2 hy)
    · exact ((tendsto_pow_atTop (by linarith : 3 ≠ 0)).comp tendsto_log_atTop).const_div_atTop C
variable [RS_prime.pntFact] in
theorem eq_419 {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ filter Prime (Iic ⌊x⌋₊), 1 / (p : ℝ) =
    log (log x) + Q2d + (θ x - x) / (x * log x)
    - ∫ y in Set.Ioi x, (θ y - y) * (1 + log y) / (y ^ 2 * log y ^ 2) := by
  simp_rw [Q8c hx, sub_eq_add_neg _ (∫ y in Set.Ioi x, _),
    ← integral_neg, ← div_neg, mul_div_assoc]
  have : ∫ (y : ℝ) in Set.Ioi x, (θ y - y) * deriv (fun s ↦ 1 / s / Real.log s) y =
    ∫ (a : ℝ) in Set.Ioi x, (θ a - a) * ((1 + Real.log a) / -(a ^ 2 * Real.log a ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => mul_eq_mul_left_iff.2 (Or.inl ?_)
    have := deriv_fun_inv'' (y.hasDerivAt_mul_log (by grind)).differentiableAt
      (mul_ne_zero_iff.2 ⟨by grind, by linarith [Real.log_pos (by grind : 1 < y)]⟩)
    simp_all [deriv_mul_log (by grind : y ≠ 0), div_eq_mul_inv, mul_comm]
    ring
  congr
end RS_prime
end
section
public section
namespace Asymptotics
open Asymptotics Filter
noncomputable section
def Q2e (g h : Real -> Real) : Prop :=
  Exists fun c : Real =>
    0 < c /\
      forall X : Real, Exists fun x : Real => X <= x /\ c * h x <= g x
def Qn (g h : Real -> Real) : Prop :=
  Q2e (fun x => -g x) h
theorem Q2e.add_isLittleO
    {g e h : Real -> Real}
    (hg : Q2e g h)
    (hPos : Filter.Eventually (fun x => 0 < h x) Filter.atTop)
    (he : Asymptotics.IsLittleO Filter.atTop e h) :
    Q2e (fun x => g x + e x) h := by
  choose c hc hLarge using hg
  refine Exists.intro (c / 2) (And.intro (half_pos hc) ?_)
  intro X
  have hError : Filter.Eventually
      (fun x => |e x| <= (c / 2) * |h x|) Filter.atTop := by
    simpa only [Real.norm_eq_abs] using he.bound (half_pos hc)
  choose Y hY using Filter.eventually_atTop.mp (hError.and hPos)
  choose x hx hMain using hLarge (max X Y)
  refine Exists.intro x (And.intro (le_trans (le_max_left X Y) hx) ?_)
  have hxY : Y <= x := le_trans (le_max_right X Y) hx
  have hErrorX := (hY x hxY).1
  have hScaleX := (hY x hxY).2
  rw [abs_of_pos hScaleX] at hErrorX
  have hErrorLower : -(c / 2) * h x <= e x := by
    calc
      -(c / 2) * h x <= -|e x| := by linarith
      _ <= e x := neg_abs_le (e x)
  linarith
theorem Qn.add_isLittleO
    {g e h : Real -> Real}
    (hg : Qn g h)
    (hPos : Filter.Eventually (fun x => 0 < h x) Filter.atTop)
    (he : Asymptotics.IsLittleO Filter.atTop e h) :
    Qn (fun x => g x + e x) h := by
  unfold Qn at hg
  unfold Qn
  choose c hc hLarge using hg
  refine Exists.intro (c / 2) (And.intro (half_pos hc) ?_)
  intro X
  have hError : Filter.Eventually
      (fun x => |e x| <= (c / 2) * |h x|) Filter.atTop := by
    simpa only [Real.norm_eq_abs] using he.bound (half_pos hc)
  choose Y hY using Filter.eventually_atTop.mp (hError.and hPos)
  choose x hx hMain using hLarge (max X Y)
  refine Exists.intro x (And.intro (le_trans (le_max_left X Y) hx) ?_)
  have hxY : Y <= x := le_trans (le_max_right X Y) hx
  have hErrorX := (hY x hxY).1
  have hScaleX := (hY x hxY).2
  rw [abs_of_pos hScaleX] at hErrorX
  have hErrorUpper : e x <= (c / 2) * h x := by
    calc
      e x <= |e x| := le_abs_self (e x)
      _ <= (c / 2) * h x := hErrorX
  dsimp only
  linarith
theorem Q42
    {b : Real} (hb : b < 1 / 2) :
    Asymptotics.IsLittleO Filter.atTop
      (fun x : Real => x ^ (-(1 / 2 : Real)))
      (fun x : Real => x ^ (-b)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have hDecay : Filter.Tendsto
      (fun x : Real => x ^ (-((1 / 2 : Real) - b)))
      Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hSmall : Filter.Eventually
      (fun x : Real => x ^ (-((1 / 2 : Real) - b)) < c)
      Filter.atTop := hDecay.eventually_lt_const hc
  filter_upwards [hSmall, Filter.eventually_gt_atTop (0 : Real)] with x hxSmall hxPos
  have hHalfPos : 0 < x ^ (-(1 / 2 : Real)) :=
    Real.rpow_pos_of_pos hxPos _
  have hMainPos : 0 < x ^ (-b) := Real.rpow_pos_of_pos hxPos _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hHalfPos,
    abs_of_pos hMainPos]
  have hFactor :
      x ^ (-(1 / 2 : Real)) =
        x ^ (-b) * x ^ (-((1 / 2 : Real) - b)) := by
    rw [<- Real.rpow_add hxPos]
    congr 1
    ring
  rw [hFactor]
  calc
    x ^ (-b) * x ^ (-((1 / 2 : Real) - b)) <= x ^ (-b) * c :=
      mul_le_mul_of_nonneg_left hxSmall.le hMainPos.le
    _ = c * x ^ (-b) := by ring
end
end Asymptotics
end
end
section
namespace Robin1984
open Asymptotics Filter
noncomputable section
abbrev Q2e : (Real -> Real) -> (Real -> Real) -> Prop :=
  Asymptotics.Q2e
abbrev Qn : (Real -> Real) -> (Real -> Real) -> Prop :=
  Asymptotics.Qn
theorem Qn.add_isLittleO
    {g e h : Real -> Real}
    (hg : Qn g h)
    (hPos : Filter.Eventually (fun x => 0 < h x) Filter.atTop)
    (he : Asymptotics.IsLittleO Filter.atTop e h) :
    Qn (fun x => g x + e x) h :=
  Asymptotics.Qn.add_isLittleO hg hPos he
theorem Q42
    {b : Real} (hb : b < 1 / 2) :
    Asymptotics.IsLittleO Filter.atTop
      (fun x : Real => x ^ (-(1 / 2 : Real)))
      (fun x : Real => x ^ (-b)) :=
  Asymptotics.Q42 hb
end
end Robin1984
end
section
public section
namespace Chebyshev
noncomputable section
def Q4y (x : Real) : Real := by
  classical
  exact Finset.prod (Nat.primesLE (Nat.floor x))
    (fun p => 1 - 1 / (p : Real))
theorem Qc4 (x : Real) :
    Q4y (Nat.floor x : Real) = Q4y x := by
  unfold Q4y
  simp only [Nat.floor_natCast]
end
end Chebyshev
end
end
section
namespace Robin1984
noncomputable section
noncomputable abbrev Q17 : Real -> Real :=
  Chebyshev.Q4y
def Q78 (x : Real) : Real :=
  Real.exp Real.eulerMascheroniConstant *
    Real.log (Chebyshev.theta x) * Q17 x
def Qo (x : Real) : Real :=
  Real.log (Q78 x)
theorem Qav (x : Real) :
    Q17 (Nat.floor x : Real) = Q17 x :=
  Chebyshev.Qc4 x
theorem Qbx (x : Real) :
    Q78 (Nat.floor x : Real) = Q78 x := by
  unfold Q78
  rw [Qav]
  have hTheta :
      Chebyshev.theta (Nat.floor x : Real) = Chebyshev.theta x :=
    (Chebyshev.theta_eq_theta_coe_floor x).symm
  rw [hTheta]
theorem Q9s (x : Real) :
    Qo (Nat.floor x : Real) =
      Qo x := by
  unfold Qo
  rw [Qbx]
end
end Robin1984
end
section
namespace Robin1984
open Asymptotics Filter MeasureTheory Set
noncomputable section
def Qv (x : Real) : Real :=
  Chebyshev.theta x - x
def Q7 (x : Real) : Real :=
  Chebyshev.psi x - x
def Qc (t : Real) : Real :=
  (1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2
def Qah (x : Real) : Real :=
  integral (volume.restrict (Ioi x))
    (fun t => Qv t * Qc t)
def Qf (x : Real) : Real :=
  integral (volume.restrict (Ioi x))
    (fun t => Q7 t * Qc t)
def Q75 (x : Real) : Real :=
  integral (volume.restrict (Ioi x))
    (fun t => (Chebyshev.psi t - Chebyshev.theta t) * Qc t)
theorem Qax (x : Real) :
    Q7 x - Qv x =
      Chebyshev.psi x - Chebyshev.theta x := by
  unfold Q7 Qv
  ring
theorem Q84 {t : Real} (ht : 1 <= t) :
    0 <= Qc t := by
  unfold Qc
  have hLog : 0 <= Real.log t := Real.log_nonneg ht
  positivity
theorem Qb9 {x : Real} (hx : 1 <= x) :
    0 <= Q75 x := by
  unfold Q75
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  exact mul_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi t))
    (Q84 (le_trans hx ht.le))
theorem Qbb {x : Real} (hx : 2 <= x) :
    |Finset.sum (Finset.Ioc 0 (Nat.floor x))
        (fun n => Mertens.Q3h n) -
      (Mertens.M - Real.eulerMascheroniConstant)| <= 4 / x := by
  have hTail := Mertens.Qcc hx
  simpa only [Mertens.Qbz] using hTail
theorem Qbr (x : Real) :
    0 < Q17 x := by
  classical
  unfold Q17 Chebyshev.Q4y
  apply Finset.prod_pos
  intro p hp
  have hpPrime : Nat.Prime p := Nat.prime_of_mem_primesLE hp
  have hpPos : (0 : Real) < p := by exact_mod_cast hpPrime.pos
  have hpOne : (1 : Real) < p := by exact_mod_cast hpPrime.one_lt
  have hFrac : (1 : Real) / p < 1 := (div_lt_one hpPos).2 hpOne
  linarith
theorem Q5a
    (x : Real) :
    Real.log (Q17 x) =
      Finset.sum (Finset.Ioc 0 (Nat.floor x))
          (fun n => Mertens.Q3h n) -
        Finset.sum (Nat.primesLE (Nat.floor x))
          (fun p => 1 / (p : Real)) := by
  classical
  unfold Q17 Chebyshev.Q4y
  have hFactors : forall p : Nat,
      Membership.mem (Nat.primesLE (Nat.floor x)) p ->
      Not (1 - 1 / (p : Real) = 0) := by
    intro p hp
    have hpPrime : Nat.Prime p := Nat.prime_of_mem_primesLE hp
    have hpPos : (0 : Real) < p := by exact_mod_cast hpPrime.pos
    have hpOne : (1 : Real) < p := by exact_mod_cast hpPrime.one_lt
    have hFrac : (1 : Real) / p < 1 := (div_lt_one hpPos).2 hpOne
    linarith
  rw [Real.log_prod hFactors]
  change Finset.sum (Nat.primesLE (Nat.floor x))
      (fun p => Real.log (1 - 1 / (p : Real))) = _
  simp only [Mertens.Q3h]
  rw [<- Finset.sum_filter]
  rw [<- Nat.primesLE_eq_filter_Ioc_zero]
  rw [Finset.sum_add_distrib]
  ring
variable [RS_prime.pntFact] in
theorem Qa5 :
    Q2d = Mertens.M := by
  have hFinset (N : Nat) :
      Finset.filter Nat.Prime (Finset.Iic N) = Nat.primesLE N := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Iic, Nat.mem_primesLE]
  have hRS : Tendsto
      (fun x : Real =>
        Finset.sum (Nat.primesLE (Nat.floor x))
          (fun p => 1 / (p : Real)) - Real.log (Real.log x))
      atTop (nhds Q2d) := by
    simpa only [hFinset] using RS_prime.Qc8
  have hError : Tendsto
      (fun x : Real =>
        Finset.sum (Nat.primesLE (Nat.floor x))
            (fun p => 1 / (p : Real)) -
          Real.log (Real.log x) - Mertens.M)
      atTop (nhds 0) :=
    Mertens.Q94.tendsto_zero_of_tendsto
      (tendsto_const_nhds : Tendsto (fun _ : Real => (1 : Real)) atTop (nhds 1))
  have hMRaw := hError.add
    (tendsto_const_nhds :
      Tendsto (fun _ : Real => Mertens.M) atTop (nhds Mertens.M))
  have hM : Tendsto
      (fun x : Real =>
        Finset.sum (Nat.primesLE (Nat.floor x))
          (fun p => 1 / (p : Real)) - Real.log (Real.log x))
      atTop (nhds Mertens.M) := by
    convert hMRaw using 1
    . funext x
      ring
    . ring
  exact tendsto_nhds_unique hRS hM
variable [RS_prime.pntFact] in
theorem Qb8
    {x : Real} (hx : 2 <= x) :
    Finset.sum (Nat.primesLE (Nat.floor x))
        (fun p => 1 / (p : Real)) =
      Real.log (Real.log x) + Mertens.M +
        Qv x / (x * Real.log x) - Qah x := by
  have hFinset :
      Finset.filter Nat.Prime (Finset.Iic (Nat.floor x)) =
        Nat.primesLE (Nat.floor x) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Iic, Nat.mem_primesLE]
  have hRS := RS_prime.eq_419 hx
  rw [hFinset, Qa5] at hRS
  have hIntegral :
      integral (volume.restrict (Ioi x))
          (fun y => (Chebyshev.theta y - y) * (1 + Real.log y) /
            (y ^ 2 * Real.log y ^ 2)) =
        integral (volume.restrict (Ioi x))
          (fun y => Qv y * Qc y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hyPos : 0 < y := lt_trans (by norm_num) (lt_of_le_of_lt hx hy)
    have hyOne : Not (y = 1) := by
      exact ne_of_gt (lt_trans (by norm_num) (lt_of_le_of_lt hx hy))
    have hLog : Not (Real.log y = 0) :=
      Real.log_ne_zero_of_pos_of_ne_one hyPos hyOne
    unfold Qv Qc
    field_simp
    ring
  rw [hIntegral] at hRS
  simpa only [Qv, Qah] using hRS
theorem Qad
    {a b : Real} (ha : 0 < a) (hb : 0 < b) :
    Real.log a - Real.log b <= (a - b) / b := by
  calc
    Real.log a - Real.log b = Real.log (a / b) := by
      rw [Real.log_div ha.ne' hb.ne']
    _ <= a / b - 1 :=
      Real.log_le_sub_one_of_pos (div_pos ha hb)
    _ = (a - b) / b := by
      field_simp [hb.ne']
theorem Q7s
    {x : Real} (hx : 3 <= x) :
    1 < Chebyshev.theta x := by
  have hThetaThree : Chebyshev.theta (3 : Real) = Real.log 6 := by
    rw [Chebyshev.theta_eq_log_primorial]
    have hPrimorial : primorial 3 = 6 := by decide
    have hFloor : Nat.floor (3 : Real) = 3 := by norm_num
    rw [hFloor, hPrimorial]
    norm_num
  have hLogSix : (1 : Real) < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : Real) < 6)]
    exact lt_trans Real.exp_one_lt_three (by norm_num)
  have hThetaMono := Chebyshev.theta_mono hx
  rw [hThetaThree] at hThetaMono
  exact lt_of_lt_of_le hLogSix hThetaMono
theorem Q9y
    {x : Real} (hx : 3 <= x) :
    Real.log (Real.log (Chebyshev.theta x)) -
        Real.log (Real.log x) <=
      Qv x / (x * Real.log x) := by
  have hxPos : 0 < x := lt_of_lt_of_le (by norm_num : (0 : Real) < 3) hx
  have hxOne : 1 < x := lt_of_lt_of_le (by norm_num : (1 : Real) < 3) hx
  have hThetaOne : 1 < Chebyshev.theta x :=
    Q7s hx
  have hLogX : 0 < Real.log x := Real.log_pos hxOne
  have hLogTheta : 0 < Real.log (Chebyshev.theta x) :=
    Real.log_pos hThetaOne
  have hOuter := Qad hLogTheta hLogX
  have hInner := Qad
    (lt_trans (by norm_num : (0 : Real) < 1) hThetaOne) hxPos
  calc
    Real.log (Real.log (Chebyshev.theta x)) - Real.log (Real.log x)
        <= (Real.log (Chebyshev.theta x) - Real.log x) / Real.log x := hOuter
    _ <= ((Chebyshev.theta x - x) / x) / Real.log x :=
      (div_le_div_iff_of_pos_right hLogX).2 hInner
    _ = Qv x / (x * Real.log x) := by
      unfold Qv
      field_simp [hxPos.ne', hLogX.ne'] <;> ring
variable [RS_prime.pntFact] in
theorem Q98
    {x : Real} (hx : 3 <= x) :
    Qo x =
      (Finset.sum (Finset.Ioc 0 (Nat.floor x))
          (fun n => Mertens.Q3h n) -
        (Mertens.M - Real.eulerMascheroniConstant)) +
      (Real.log (Real.log (Chebyshev.theta x)) -
        Real.log (Real.log x) -
        Qv x / (x * Real.log x)) +
      Qah x := by
  have hxTwo : (2 : Real) <= x := le_trans (by norm_num) hx
  have hThetaOne : 1 < Chebyshev.theta x :=
    Q7s hx
  have hLogTheta : 0 < Real.log (Chebyshev.theta x) :=
    Real.log_pos hThetaOne
  have hProduct : 0 < Q17 x :=
    Qbr x
  unfold Qo Q78
  rw [Real.log_mul
      (mul_ne_zero (Real.exp_pos _).ne' hLogTheta.ne') hProduct.ne',
    Real.log_mul (Real.exp_pos _).ne' hLogTheta.ne', Real.log_exp,
    Q5a,
    Qb8 hxTwo]
  ring
variable [RS_prime.pntFact] in
theorem Q8d
    {x : Real} (hx : 3 <= x) :
    Qo x <= Qah x + 4 / x := by
  have hxTwo : (2 : Real) <= x := le_trans (by norm_num) hx
  have hSummand := Qbb hxTwo
  have hSummandUpper :
      Finset.sum (Finset.Ioc 0 (Nat.floor x))
          (fun n => Mertens.Q3h n) -
        (Mertens.M - Real.eulerMascheroniConstant) <= 4 / x :=
    le_trans (le_abs_self _) hSummand
  have hHeight := Q9y hx
  rw [Q98 hx]
  linarith
theorem Q97
    {t : Real} (ht : 1 < t) :
    Qc t =
      -deriv (fun s : Real => 1 / s / Real.log s) t := by
  have htPos : 0 < t := lt_trans (by norm_num) ht
  have hLog : 0 < Real.log t := Real.log_pos ht
  have hDeriv := deriv_fun_inv''
    (t.hasDerivAt_mul_log htPos.ne').differentiableAt
    (mul_ne_zero htPos.ne' hLog.ne')
  have hMulDeriv :
      deriv (fun s : Real => s * Real.log s) t = 1 + Real.log t := by
    have hMul := (hasDerivAt_id t).mul (Real.hasDerivAt_log htPos.ne')
    have hMulValue := hMul.deriv
    have hFun : (id * Real.log : Real -> Real) =
        (fun s : Real => s * Real.log s) := by
      funext s
      rfl
    rw [hFun] at hMulValue
    simp only [id_eq, one_mul] at hMulValue
    rw [hMulValue]
    field_simp [htPos.ne']
    ring
  simp only [div_div, fun s : Real => one_div (s * Real.log s), hDeriv,
    hMulDeriv]
  unfold Qc
  field_simp [htPos.ne', hLog.ne']
  ring
variable [RS_prime.pntFact] in
theorem Q6l :
    IntegrableOn
      (fun t => Qv t * Qc t) (Ioi 2) := by
  have hBase := RS_prime.Q3q.1.neg
  apply hBase.congr_fun
  . intro t ht
    have htOne : 1 < t := lt_trans (by norm_num) ht
    change -((Chebyshev.theta t - t) *
        deriv (fun s : Real => 1 / s / Real.log s) t) =
      Qv t * Qc t
    rw [Q97 htOne]
    unfold Qv
    ring
  . exact measurableSet_Ioi
theorem Qa8
    {t : Real} (ht : 3 < t) :
    norm ((Chebyshev.psi t - Chebyshev.theta t) * Qc t) <=
      4 * t ^ (-(3 / 2 : Real)) := by
  have htPos : 0 < t := lt_trans (by norm_num) ht
  have htOne : 1 < t := lt_trans (by norm_num) ht
  have hLog : 0 < Real.log t := Real.log_pos htOne
  have hLogOne : 1 < Real.log t := by
    rw [Real.lt_log_iff_exp_lt htPos]
    exact lt_trans Real.exp_one_lt_three ht
  have hGapNonneg : 0 <= Chebyshev.psi t - Chebyshev.theta t :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi t)
  have hKernelNonneg : 0 <= Qc t :=
    Q84 htOne.le
  have hGap := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log
    (le_trans (by norm_num) ht.le)
  rw [abs_of_nonneg hGapNonneg] at hGap
  have hInvLog : 1 / Real.log t <= 1 :=
    (div_le_one hLog).2 hLogOne.le
  have hPower : Real.sqrt t / t ^ 2 = t ^ (-(3 / 2 : Real)) := by
    rw [Real.sqrt_eq_rpow, <- Real.rpow_natCast t 2, div_eq_mul_inv,
      <- Real.rpow_neg htPos.le, <- Real.rpow_add htPos]
    norm_num
  calc
    norm ((Chebyshev.psi t - Chebyshev.theta t) * Qc t) =
        (Chebyshev.psi t - Chebyshev.theta t) * Qc t := by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg hGapNonneg hKernelNonneg)]
    _ <= (2 * Real.sqrt t * Real.log t) * Qc t :=
      mul_le_mul_of_nonneg_right hGap hKernelNonneg
    _ = (2 * Real.sqrt t / t ^ 2) *
        (1 + 1 / Real.log t) := by
      unfold Qc
      field_simp [htPos.ne', hLog.ne']
    _ <= (2 * Real.sqrt t / t ^ 2) * 2 := by
      apply mul_le_mul_of_nonneg_left
      . linarith
      . positivity
    _ = 4 * t ^ (-(3 / 2 : Real)) := by
      rw [show 2 * Real.sqrt t / t ^ 2 =
        2 * (Real.sqrt t / t ^ 2) by ring, hPower]
      ring
theorem Q7y :
    IntegrableOn
      (fun t => (Chebyshev.psi t - Chebyshev.theta t) *
        Qc t) (Ioi 3) := by
  apply Integrable.mono'
    (g := fun t : Real => 4 * t ^ (-(3 / 2 : Real)))
  . exact (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul 4
  . have hKernelMeas : Measurable Qc := by
      unfold Qc
      measurability
    exact ((Chebyshev.psi_mono.measurable.sub
      Chebyshev.theta_mono.measurable).mul hKernelMeas).aestronglyMeasurable
  . filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Qa8 ht
variable [RS_prime.pntFact] in
theorem Q6n :
    IntegrableOn
      (fun t => Q7 t * Qc t) (Ioi 3) := by
  have hTheta := Q6l.mono_set
    (Ioi_subset_Ioi (by norm_num : (2 : Real) <= 3))
  have hSum := hTheta.add Q7y
  apply hSum.congr_fun
  . intro t ht
    change Qv t * Qc t +
        (Chebyshev.psi t - Chebyshev.theta t) * Qc t =
      Q7 t * Qc t
    unfold Q7 Qv
    ring
  . exact measurableSet_Ioi
variable [RS_prime.pntFact] in
theorem Qaa :
    Filter.Eventually (fun x : Real =>
      And
        (IntegrableOn
          (fun t => Qv t * Qc t) (Ioi x))
        (IntegrableOn
          (fun t => Q7 t * Qc t) (Ioi x))) atTop := by
  filter_upwards [eventually_ge_atTop (3 : Real)] with x hx
  exact And.intro
    (Q6l.mono_set
      (Ioi_subset_Ioi (le_trans (by norm_num) hx)))
    (Q6n.mono_set (Ioi_subset_Ioi hx))
theorem Qak
    {x : Real}
    (hK : IntegrableOn
      (fun t => Qv t * Qc t) (Ioi x))
    (hJ : IntegrableOn
      (fun t => Q7 t * Qc t) (Ioi x)) :
    Qf x = Qah x + Q75 x := by
  have hGap : IntegrableOn
      (fun t => (Chebyshev.psi t - Chebyshev.theta t) *
        Qc t) (Ioi x) := by
    have hSub := hJ.sub hK
    apply hSub.congr_fun
    . intro t ht
      change Q7 t * Qc t -
        Qv t * Qc t =
          (Chebyshev.psi t - Chebyshev.theta t) * Qc t
      rw [<- sub_mul, Qax]
    . exact measurableSet_Ioi
  unfold Qf Qah Q75
  rw [<- integral_add hK hGap]
  apply integral_congr_ae
  filter_upwards with t
  unfold Q7 Qv
  ring
theorem Qda
    {x : Real} (hx : 1 <= x)
    (hK : IntegrableOn
      (fun t => Qv t * Qc t) (Ioi x))
    (hJ : IntegrableOn
      (fun t => Q7 t * Qc t) (Ioi x)) :
    Qah x <= Qf x := by
  rw [Qak hK hJ]
  exact le_add_of_nonneg_right (Qb9 hx)
variable [RS_prime.pntFact] in
theorem Q8e
    {x : Real} (hx : 3 <= x)
    (hK : IntegrableOn
      (fun t => Qv t * Qc t) (Ioi x))
    (hJ : IntegrableOn
      (fun t => Q7 t * Qc t) (Ioi x)) :
    Qo x <= Qf x + 4 / x := by
  exact (Q8d hx).trans
    (add_le_add (Qda (le_trans (by norm_num) hx) hK hJ)
      (le_refl (4 / x)))
theorem Qn.Qd4
    {f g h : Real -> Real}
    (hg : Qn g h)
    (hfg : Filter.Eventually (fun x => f x <= g x) atTop) :
    Qn f h := by
  unfold Qn Asymptotics.Qn at hg
  unfold Qn Asymptotics.Qn
  choose c hc hLarge using hg
  refine Exists.intro c (And.intro hc ?_)
  intro X
  choose Y hY using eventually_atTop.mp hfg
  choose x hx hMain using hLarge (max X Y)
  refine Exists.intro x (And.intro (le_trans (le_max_left X Y) hx) ?_)
  have hxY : Y <= x := le_trans (le_max_right X Y) hx
  exact hMain.trans (neg_le_neg (hY x hxY))
theorem Qat
    {b : Real} (hb : b < 1) :
    IsLittleO atTop
      (fun x : Real => x ^ (-(1 : Real)))
      (fun x : Real => x ^ (-b)) := by
  apply IsLittleO.of_bound
  intro c hc
  have hDecay : Tendsto
      (fun x : Real => x ^ (-(1 - b))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hSmall : Filter.Eventually
      (fun x : Real => x ^ (-(1 - b)) < c) atTop :=
    hDecay.eventually_lt_const hc
  filter_upwards [hSmall, eventually_gt_atTop (0 : Real)] with x hxSmall hxPos
  have hRecipPos : 0 < x ^ (-(1 : Real)) :=
    Real.rpow_pos_of_pos hxPos _
  have hMainPos : 0 < x ^ (-b) := Real.rpow_pos_of_pos hxPos _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hRecipPos,
    abs_of_pos hMainPos]
  have hFactor :
      x ^ (-(1 : Real)) = x ^ (-b) * x ^ (-(1 - b)) := by
    rw [<- Real.rpow_add hxPos]
    congr 1
    ring
  rw [hFactor]
  calc
    x ^ (-b) * x ^ (-(1 - b)) <= x ^ (-b) * c :=
      mul_le_mul_of_nonneg_left hxSmall.le hMainPos.le
    _ = c * x ^ (-b) := by ring
theorem Qbe
    {b : Real} (hb : b < 1) :
    IsLittleO atTop
      (fun x : Real => 4 / x)
      (fun x : Real => x ^ (-b)) := by
  simpa only [Real.rpow_neg_one, div_eq_mul_inv] using
    (Qat hb).const_mul_left 4
theorem Q8y
    {b : Real} {e : Real -> Real}
    (hJ : Qn Qf (fun x : Real => x ^ (-b)))
    (he : IsLittleO atTop e (fun x : Real => x ^ (-b)))
    (hUpper : Filter.Eventually (fun x =>
      Qo x <= Qf x + e x) atTop) :
    Qn Qo
      (fun x : Real => x ^ (-b)) := by
  have hScalePos : Filter.Eventually
      (fun x : Real => 0 < x ^ (-b)) atTop := by
    filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
    exact Real.rpow_pos_of_pos hx _
  exact (hJ.add_isLittleO hScalePos he).Qd4 hUpper
variable [RS_prime.pntFact] in
theorem Q6p
    {b : Real} (hb : b < 1)
    (hJ : Qn Qf (fun x : Real => x ^ (-b)))
    (hIntegrable : Filter.Eventually (fun x : Real =>
      And
        (IntegrableOn
          (fun t => Qv t * Qc t) (Ioi x))
        (IntegrableOn
          (fun t => Q7 t * Qc t) (Ioi x))) atTop) :
    Qn Qo
      (fun x : Real => x ^ (-b)) := by
  apply Q8y hJ
    (Qbe hb)
  filter_upwards [hIntegrable, eventually_ge_atTop (3 : Real)] with x hInt hx
  exact Q8e hx hInt.1 hInt.2
variable [RS_prime.pntFact] in
theorem Q6c
    {b : Real} (hb : b < 1)
    (hJ : Qn Qf (fun x : Real => x ^ (-b))) :
    Qn Qo
      (fun x : Real => x ^ (-b)) := by
  exact Q6p hb hJ
    Qaa
end
end Robin1984
end
section
namespace Robin1984
open Asymptotics Filter MeasureTheory Set
noncomputable section
theorem Q8k
    {s : Complex} (hz : riemannZeta s = 0)
    (hNontrivial : Not (Exists fun n : Nat => s = -2 * (n + 1)))
    (hOne : Not (s = 1)) :
    riemannZeta (1 - s) = 0 := by
  have hsZero : Not (s = 0) := by
    intro hs
    subst s
    norm_num [riemannZeta_zero] at hz
  have hCompleted : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hsZero] at hz
    rcases div_eq_zero_iff.mp hz with hCompleted | hGammaFactor
    . exact hCompleted
    . change
        (Real.pi : Complex) ^ (-s / 2) * Complex.Gamma (s / 2) = 0 at hGammaFactor
      rcases mul_eq_zero.mp hGammaFactor with hPiPower | hGamma
      . have hPi : Not ((Real.pi : Complex) = 0) :=
          Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact (Complex.cpow_ne_zero_iff.mpr (Or.inl hPi) hPiPower).elim
      . choose m hm using (Complex.Gamma_eq_zero_iff (s / 2)).mp hGamma
        have hsEq : s = -2 * (m : Complex) := by
          calc
            s = 2 * (s / 2) := by ring
            _ = 2 * (-(m : Complex)) := by rw [hm]
            _ = -2 * (m : Complex) := by ring
        cases m with
        | zero => exact (hsZero (by simpa using hsEq)).elim
        | succ n =>
            exact (hNontrivial (Exists.intro n (by
              simpa [Nat.cast_add, Nat.cast_one] using hsEq))).elim
  have hMirrorCompleted : completedRiemannZeta (1 - s) = 0 := by
    rw [completedRiemannZeta_one_sub]
    exact hCompleted
  have hMirrorNeZero : Not (1 - s = 0) :=
    sub_ne_zero.mpr (Ne.symm hOne)
  rw [riemannZeta_def_of_ne_zero hMirrorNeZero, hMirrorCompleted, zero_div]
theorem Q5s
    (hNotRH : Not RiemannHypothesis) :
    Exists fun rho : Complex =>
      And (riemannZeta rho = 0)
        (And ((1 / 2 : Real) < rho.re) (rho.re < 1)) := by
  unfold RiemannHypothesis at hNotRH
  push_neg at hNotRH
  choose z hz hNontrivial hzOne hzOff using hNotRH
  have hNontrivialExists :
      Not (Exists fun n : Nat => z = -2 * (n + 1)) := by
    intro hExists
    choose n hn using hExists
    exact hNontrivial n hn
  have hzLt : z.re < 1 := by
    by_contra hNotLt
    exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hNotLt) hz
  have hMirrorZero : riemannZeta (1 - z) = 0 :=
    Q8k hz hNontrivialExists hzOne
  have hzPos : 0 < z.re := by
    by_contra hNotPos
    have hMirrorRe : 1 <= (1 - z).re := by
      change 1 <= 1 - z.re
      linarith
    exact riemannZeta_ne_zero_of_one_le_re hMirrorRe hMirrorZero
  by_cases hRight : (1 / 2 : Real) < z.re
  . exact Exists.intro z (And.intro hz (And.intro hRight hzLt))
  . have hzLeft : z.re < (1 / 2 : Real) :=
      lt_of_le_of_ne (le_of_not_gt hRight) hzOff
    refine Exists.intro (1 - z) (And.intro hMirrorZero (And.intro ?_ ?_))
    . change (1 / 2 : Real) < 1 - z.re
      linarith
    . change 1 - z.re < (1 : Real)
      linarith
theorem Q9t :
    (fun n : Nat =>
      Finset.sum (Finset.Icc 1 n)
        (fun k => ArithmeticFunction.vonMangoldt k)) =O[atTop]
      (fun n : Nat => (n : Real) ^ (1 : Real)) := by
  apply (IsBigOWith.of_bound
    (c := Real.log 4 + 4) (Eventually.of_forall fun n => ?_)).isBigO
  have hSum :
      Finset.sum (Finset.Icc 1 n)
          (fun k => ArithmeticFunction.vonMangoldt k) =
        Chebyshev.psi (n : Real) := by
    rw [Chebyshev.psi_eq_sum_Icc]
    rw [Nat.floor_natCast]
    symm
    rw [<- Finset.insert_Icc_add_one_left_eq_Icc n.zero_le,
      Finset.sum_insert (by aesop)]
    simp
  rw [hSum, Real.norm_eq_abs,
    abs_of_nonneg (Chebyshev.psi_nonneg (n : Real)), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) 1), Real.rpow_one]
  exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
theorem Qb7
    {s : Complex} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s =
      s * integral (volume.restrict (Ioi (1 : Real)))
        (fun t => (Chebyshev.psi t : Complex) *
          (t : Complex) ^ (-(s + 1))) := by
  have hAbel := LSeries_eq_mul_integral_of_nonneg
    (fun n : Nat => ArithmeticFunction.vonMangoldt n)
    (r := (1 : Real)) (by norm_num) hs
    Q9t
    (fun n => ArithmeticFunction.vonMangoldt_nonneg)
  calc
    -deriv riemannZeta s / riemannZeta s =
        LSeries (fun n : Nat =>
          (ArithmeticFunction.vonMangoldt n : Complex)) s := by
      symm
      exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
    _ = s * integral (volume.restrict (Ioi (1 : Real)))
        (fun t => (Finset.sum (Finset.Icc 1 (Nat.floor t))
          (fun k => (ArithmeticFunction.vonMangoldt k : Complex))) *
          (t : Complex) ^ (-(s + 1))) := hAbel
    _ = s * integral (volume.restrict (Ioi (1 : Real)))
        (fun t => (Chebyshev.psi t : Complex) *
          (t : Complex) ^ (-(s + 1))) := by
      have hIntegral :
          integral (volume.restrict (Ioi (1 : Real)))
              (fun t => (Finset.sum (Finset.Icc 1 (Nat.floor t))
                (fun k => (ArithmeticFunction.vonMangoldt k : Complex))) *
                (t : Complex) ^ (-(s + 1))) =
            integral (volume.restrict (Ioi (1 : Real)))
              (fun t => (Chebyshev.psi t : Complex) *
                (t : Complex) ^ (-(s + 1))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change
          (Finset.sum (Finset.Icc 1 (Nat.floor t))
              (fun k => (ArithmeticFunction.vonMangoldt k : Complex))) *
              (t : Complex) ^ (-(s + 1)) =
            (Chebyshev.psi t : Complex) *
              (t : Complex) ^ (-(s + 1))
        congr 1
        rw [Chebyshev.psi_eq_sum_Icc]
        push_cast
        symm
        rw [<- Finset.insert_Icc_add_one_left_eq_Icc
            (Nat.zero_le (Nat.floor t)),
          Finset.sum_insert (by aesop)]
        simp
      rw [hIntegral]
theorem Q9g
    {s : Complex} (hs : 1 < s.re) :
    IntegrableOn
      (fun t : Real => (Chebyshev.psi t : Complex) *
        (t : Complex) ^ (-(s + 1))) (Ioi 1) := by
  let c : Real := Real.log 4 + 4
  have hcPos : 0 < c := by
    dsimp [c]
    positivity
  have hPower : IntegrableOn
      (fun t : Real => (c : Complex) * (t : Complex) ^ (-s)) (Ioi 1) := by
    exact (integrableOn_Ioi_cpow_of_lt
      (by simp only [Complex.neg_re]; linarith) (by norm_num)).const_mul (c : Complex)
  apply Integrable.mono
    (g := fun t : Real => (c : Complex) * (t : Complex) ^ (-s)) hPower
  . have hCpow : ContinuousOn
        (fun t : Real => (t : Complex) ^ (-(s + 1))) (Ioi 1) :=
      continuousOn_of_forall_continuousAt fun t ht =>
        Complex.continuousAt_ofReal_cpow_const t (-(s + 1))
          (Or.inr (ne_of_gt (lt_trans (by norm_num) ht)))
    exact ((Complex.measurable_ofReal.comp
      Chebyshev.psi_mono.measurable).aestronglyMeasurable.mul
        (hCpow.aestronglyMeasurable measurableSet_Ioi))
  . filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htPos : 0 < t := lt_trans (by norm_num) ht
    have hPsi := Chebyshev.psi_le_const_mul_self htPos.le
    have hPowNonneg : 0 <= t ^ (-(s + 1)).re :=
      Real.rpow_nonneg htPos.le _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Chebyshev.psi_nonneg t), abs_of_pos hcPos,
      Complex.norm_cpow_eq_rpow_re_of_pos htPos]
    calc
      Chebyshev.psi t * t ^ (-(s + 1)).re <=
          (c * t) * t ^ (-(s + 1)).re :=
        mul_le_mul_of_nonneg_right hPsi hPowNonneg
      _ = c * t ^ (-s).re := by
        calc
          (c * t) * t ^ (-(s + 1)).re =
              c * (t ^ (1 : Real) * t ^ (-(s + 1)).re) := by
            rw [Real.rpow_one]
            ring
          _ = c * t ^ ((1 : Real) + (-(s + 1)).re) := by
            rw [Real.rpow_add htPos]
          _ = c * t ^ (-s).re := by
            congr 2
            simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
            ring
theorem Q8n
    {s : Complex} (hs : 1 < s.re) :
    IntegrableOn
      (fun t : Real => (t : Complex) *
        (t : Complex) ^ (-(s + 1))) (Ioi 1) := by
  have hPower : IntegrableOn
      (fun t : Real => (t : Complex) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt
      (by simp only [Complex.neg_re]; linarith) (by norm_num)
  apply hPower.congr_fun
  . intro t ht
    have htZero : Not ((t : Complex) = 0) := by
      exact Complex.ofReal_ne_zero.mpr
        (ne_of_gt (lt_trans (by norm_num) ht))
    change (t : Complex) ^ (-s) =
      (t : Complex) * (t : Complex) ^ (-(s + 1))
    symm
    calc
      (t : Complex) * (t : Complex) ^ (-(s + 1)) =
          (t : Complex) ^ (1 : Complex) *
            (t : Complex) ^ (-(s + 1)) := by
        rw [Complex.cpow_one]
      _ = (t : Complex) ^ ((1 : Complex) + -(s + 1)) := by
        rw [Complex.cpow_add _ _ htZero]
      _ = (t : Complex) ^ (-s) := by
        congr 1
        ring
  . exact measurableSet_Ioi
theorem Qae
    {s : Complex} (hs : 1 < s.re) :
    integral (volume.restrict (Ioi (1 : Real)))
        (fun t => (Q7 t : Complex) *
          (t : Complex) ^ (-(s + 1))) =
      (-deriv riemannZeta s / riemannZeta s) / s -
        1 / (s - 1) := by
  have hsZero : Not (s = 0) := by
    intro hZero
    subst s
    norm_num at hs
  have hsOne : Not (s = 1) := by
    intro hOne
    subst s
    norm_num at hs
  have hLinear :
      integral (volume.restrict (Ioi (1 : Real)))
          (fun t => (t : Complex) * (t : Complex) ^ (-(s + 1))) =
        1 / (s - 1) := by
    calc
      integral (volume.restrict (Ioi (1 : Real)))
          (fun t => (t : Complex) * (t : Complex) ^ (-(s + 1))) =
          integral (volume.restrict (Ioi (1 : Real)))
            (fun t => (t : Complex) ^ (-s)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have htZero : Not ((t : Complex) = 0) := by
          exact Complex.ofReal_ne_zero.mpr
            (ne_of_gt (lt_trans (by norm_num) ht))
        change (t : Complex) * (t : Complex) ^ (-(s + 1)) =
          (t : Complex) ^ (-s)
        calc
          (t : Complex) * (t : Complex) ^ (-(s + 1)) =
              (t : Complex) ^ (1 : Complex) *
                (t : Complex) ^ (-(s + 1)) := by
            rw [Complex.cpow_one]
          _ = (t : Complex) ^ ((1 : Complex) + -(s + 1)) := by
            rw [Complex.cpow_add _ _ htZero]
          _ = (t : Complex) ^ (-s) := by
            congr 1
            ring
      _ = 1 / (s - 1) := by
        rw [integral_Ioi_cpow_of_lt
          (by simp only [Complex.neg_re]; linarith) (by norm_num)]
        rw [Complex.ofReal_one, Complex.one_cpow]
        rw [show -s + 1 = -(s - 1) by ring, neg_div_neg_eq]
  rw [show (fun t : Real => (Q7 t : Complex) *
      (t : Complex) ^ (-(s + 1))) =
      (fun t : Real =>
        (Chebyshev.psi t : Complex) * (t : Complex) ^ (-(s + 1)) -
        (t : Complex) * (t : Complex) ^ (-(s + 1))) by
      funext t
      unfold Q7
      push_cast
      ring]
  rw [integral_sub (Q9g hs)
    (Q8n hs), hLinear]
  have hLog := Qb7 hs
  congr 1
  symm
  apply (div_eq_iff hsZero).2
  rw [hLog]
  ring
theorem Q2g
    {s : Complex} (hs : 1 < s.re) :
    IntegrableOn
      (fun t : Real => (Q7 t : Complex) *
        (t : Complex) ^ (-(s + 1))) (Ioi 1) := by
  have hSub := (Q9g hs).sub
    (Q8n hs)
  apply hSub.congr_fun
  . intro t ht
    change
      (Chebyshev.psi t : Complex) * (t : Complex) ^ (-(s + 1)) -
          (t : Complex) * (t : Complex) ^ (-(s + 1)) =
        (Q7 t : Complex) * (t : Complex) ^ (-(s + 1))
    unfold Q7
    push_cast
    ring
  . exact measurableSet_Ioi
def Qy (s : Complex) : Complex :=
  (-deriv riemannZeta s / riemannZeta s) / s - 1 / (s - 1)
def Qz (x : Real) (s : Complex) : Complex :=
  integral (volume.restrict (Ioc (1 : Real) x))
    (fun t : Real => (Q7 t : Complex) *
      (t : Complex) ^ (-(s + 1)))
def Qb (x : Real) (s : Complex) : Complex :=
  Qy s - Qz x s
theorem Q39
    {x : Real} (hx : 1 <= x) {s : Complex} (hs : 1 < s.re) :
    integral (volume.restrict (Ioi x))
        (fun t : Real => (Q7 t : Complex) *
          (t : Complex) ^ (-(s + 1))) =
      Qb x s := by
  have hFull := Q2g hs
  have hStartup : IntegrableOn
      (fun t : Real => (Q7 t : Complex) *
        (t : Complex) ^ (-(s + 1))) (Ioc 1 x) :=
    hFull.mono_set Ioc_subset_Ioi_self
  have hTail : IntegrableOn
      (fun t : Real => (Q7 t : Complex) *
        (t : Complex) ^ (-(s + 1))) (Ioi x) :=
    hFull.mono_set (Ioi_subset_Ioi hx)
  have hSplit :
      integral (volume.restrict (Ioi (1 : Real)))
          (fun t : Real => (Q7 t : Complex) *
            (t : Complex) ^ (-(s + 1))) =
        integral (volume.restrict (Ioc (1 : Real) x))
            (fun t : Real => (Q7 t : Complex) *
              (t : Complex) ^ (-(s + 1))) +
          integral (volume.restrict (Ioi x))
            (fun t : Real => (Q7 t : Complex) *
              (t : Complex) ^ (-(s + 1))) := by
    rw [<- Ioc_union_Ioi_eq_Ioi hx,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
    . exact hStartup
    . exact hTail
  unfold Qb Qy
    Qz
  rw [<- Qae hs]
  rw [hSplit]
  ring
theorem Q6m
    {r : Real} (hr : 0 < r) :
    IntegrableOn (fun u : Real => u * Real.exp (-(r * u))) (Ioi 0) := by
  have hGamma : IntegrableOn
      (fun u : Real => Real.exp (-u) * u ^ ((2 : Real) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by norm_num)
  have hScaled : IntegrableOn
      (fun u : Real =>
        Real.exp (-(r * u)) * (r * u) ^ ((2 : Real) - 1)) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff
      (fun u : Real => Real.exp (-u) * u ^ ((2 : Real) - 1)) 0 hr).2
    simpa using hGamma
  have hDiv := hScaled.const_mul (1 / r)
  change Integrable (fun u : Real => u * Real.exp (-(r * u)))
    (volume.restrict (Ioi 0))
  apply hDiv.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  calc
    (1 / r) *
        (Real.exp (-(r * u)) * (r * u) ^ ((2 : Real) - 1)) =
        (1 / r) * (Real.exp (-(r * u)) * (r * u)) := by
      rw [show (2 : Real) - 1 = 1 by norm_num, Real.rpow_one]
    _ = u * Real.exp (-(r * u)) := by
      field_simp [hr.ne']
theorem Qb0
    {r : Real} (hr : 0 < r) :
    integral (volume.restrict (Ioi (0 : Real)))
        (fun u : Real => Real.exp (-(r * u))) =
      1 / r := by
  have hValue := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (1 : Real)) (r := r) (by norm_num) hr
  simpa using hValue
theorem Qab
    {r : Real} (hr : 0 < r) :
    integral (volume.restrict (Ioi (0 : Real)))
        (fun u : Real => u * Real.exp (-(r * u))) =
      1 / r ^ 2 := by
  have hValue := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (2 : Real)) (r := r) (by norm_num) hr
  convert hValue using 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change u * Real.exp (-(r * u)) =
    u ^ ((2 : Real) - 1) * Real.exp (-(r * u))
  rw [show (2 : Real) - 1 = 1 by norm_num, Real.rpow_one]
  norm_num [Real.Gamma_ofNat_eq_factorial, div_pow]
theorem Q61
    {t : Real} (ht : 1 < t) :
    Qc t =
      integral (volume.restrict (Ioi (0 : Real)))
        (fun u : Real => (u + 1) * t ^ (-(u + 2))) := by
  have htPos : 0 < t := lt_trans (by norm_num) ht
  have hLog : 0 < Real.log t := Real.log_pos ht
  have hPoint : forall u : Real,
      (u + 1) * t ^ (-(u + 2)) =
        t ^ (-(2 : Real)) *
          (u * Real.exp (-(Real.log t * u)) +
            Real.exp (-(Real.log t * u))) := by
    intro u
    have hPower : t ^ (-(u + 2)) =
        t ^ (-(2 : Real)) * Real.exp (-(Real.log t * u)) := by
      rw [Real.rpow_def_of_pos htPos, Real.rpow_def_of_pos htPos]
      rw [<- Real.exp_add]
      congr 1
      ring
    rw [hPower]
    ring
  have hExpInt : IntegrableOn
      (fun u : Real => Real.exp (-(Real.log t * u))) (Ioi 0) := by
    have hBase := integrableOn_exp_mul_Ioi
      (a := -Real.log t) (by linarith) 0
    apply hBase.congr_fun
    . intro u hu
      congr 1
      ring
    . exact measurableSet_Ioi
  have hMulInt := Q6m hLog
  calc
    Qc t =
        t ^ (-(2 : Real)) *
          (1 / (Real.log t) ^ 2 + 1 / Real.log t) := by
      unfold Qc
      rw [Real.rpow_neg htPos.le, Real.rpow_two]
      field_simp [htPos.ne', hLog.ne']
      ring
    _ = t ^ (-(2 : Real)) *
        (integral (volume.restrict (Ioi (0 : Real)))
            (fun u : Real => u * Real.exp (-(Real.log t * u))) +
          integral (volume.restrict (Ioi (0 : Real)))
            (fun u : Real => Real.exp (-(Real.log t * u)))) := by
      rw [Qab hLog,
        Qb0 hLog]
    _ = integral (volume.restrict (Ioi (0 : Real)))
        (fun u : Real => (u + 1) * t ^ (-(u + 2))) := by
      rw [<- integral_add hMulInt hExpInt, <- integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      symm
      exact hPoint u
theorem Qai
    {t : Real} (ht : 1 < t) :
    IntegrableOn (fun u : Real => (u + 1) * t ^ (-(u + 2))) (Ioi 0) := by
  have htPos : 0 < t := lt_trans (by norm_num) ht
  have hLog : 0 < Real.log t := Real.log_pos ht
  have hExpInt : IntegrableOn
      (fun u : Real => Real.exp (-(Real.log t * u))) (Ioi 0) := by
    have hBase := integrableOn_exp_mul_Ioi
      (a := -Real.log t) (by linarith) 0
    apply hBase.congr_fun
    . intro u hu
      congr 1
      ring
    . exact measurableSet_Ioi
  have hMulInt := Q6m hLog
  have hSumInt := hMulInt.add hExpInt
  have hScaled := hSumInt.const_mul (t ^ (-(2 : Real)))
  change Integrable (fun u : Real => (u + 1) * t ^ (-(u + 2)))
    (volume.restrict (Ioi 0))
  apply hScaled.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hPower : t ^ (-(u + 2)) =
      t ^ (-(2 : Real)) * Real.exp (-(Real.log t * u)) := by
    rw [Real.rpow_def_of_pos htPos, Real.rpow_def_of_pos htPos]
    rw [<- Real.exp_add]
    congr 1
    ring
  calc
    t ^ (-(2 : Real)) *
        (u * Real.exp (-(Real.log t * u)) +
          Real.exp (-(Real.log t * u))) =
        (u + 1) * t ^ (-(u + 2)) := by
      rw [hPower]
      ring
theorem Qbi
    {x : Real} (hx : 1 <= x) :
    Qf x =
      integral (volume.restrict (Ioi x)) (fun t : Real =>
        integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
          Q7 t * (u + 1) * t ^ (-(u + 2)))) := by
  unfold Qf
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have htOne : 1 < t := lt_of_le_of_lt hx ht
  change Q7 t * Qc t =
    integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
      Q7 t * (u + 1) * t ^ (-(u + 2)))
  rw [Q61 htOne]
  rw [<- integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  ring
variable [RS_prime.pntFact] in
theorem Q4v
    {x : Real} (hx : 3 <= x) :
    Integrable
      (fun p : Prod Real Real =>
        Q7 p.1 * (p.2 + 1) * p.1 ^ (-(p.2 + 2)))
      ((volume.restrict (Ioi x)).prod
        (volume.restrict (Ioi (0 : Real)))) := by
  let f : Prod Real Real -> Real := fun p =>
    Q7 p.1 * (p.2 + 1) * p.1 ^ (-(p.2 + 2))
  have hMeas : AEStronglyMeasurable f
      ((volume.restrict (Ioi x)).prod
        (volume.restrict (Ioi (0 : Real)))) := by
    apply AEMeasurable.aestronglyMeasurable
    have hFst : AEMeasurable (fun p : Prod Real Real => p.1)
        ((volume.restrict (Ioi x)).prod
          (volume.restrict (Ioi (0 : Real)))) :=
      measurable_fst.aemeasurable
    have hSnd : AEMeasurable (fun p : Prod Real Real => p.2)
        ((volume.restrict (Ioi x)).prod
          (volume.restrict (Ioi (0 : Real)))) :=
      measurable_snd.aemeasurable
    have hPsi : AEMeasurable
        (fun p : Prod Real Real => Q7 p.1)
        ((volume.restrict (Ioi x)).prod
          (volume.restrict (Ioi (0 : Real)))) := by
      unfold Q7
      exact ((Chebyshev.psi_mono.measurable.comp_aemeasurable hFst).sub hFst)
    have hExponent : AEMeasurable
        (fun p : Prod Real Real => -(p.2 + 2))
        ((volume.restrict (Ioi x)).prod
          (volume.restrict (Ioi (0 : Real)))) :=
      (hSnd.add_const 2).neg
    have hPower : AEMeasurable
        (fun p : Prod Real Real => p.1 ^ (-(p.2 + 2)))
        ((volume.restrict (Ioi x)).prod
          (volume.restrict (Ioi (0 : Real)))) :=
      hFst.pow hExponent
    exact (hPsi.mul (hSnd.add_const 1)).mul hPower
  change Integrable f
    ((volume.restrict (Ioi x)).prod
      (volume.restrict (Ioi (0 : Real))))
  apply (integrable_prod_iff hMeas).2
  constructor
  . filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htOne : 1 < t :=
      lt_trans (by norm_num) (lt_of_le_of_lt hx ht)
    have hKernel := Qai htOne
    have hScaled := hKernel.const_mul (Q7 t)
    change Integrable (fun u : Real => f (t, u))
      (volume.restrict (Ioi (0 : Real)))
    apply hScaled.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    dsimp [f]
    ring
  . have hTail := Q6n.mono_set
      (Ioi_subset_Ioi hx)
    have hTailNorm := hTail.norm
    change Integrable
      (fun t : Real => integral (volume.restrict (Ioi (0 : Real)))
        (fun u : Real => norm (f (t, u))))
      (volume.restrict (Ioi x))
    apply hTailNorm.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htOne : 1 < t :=
      lt_trans (by norm_num) (lt_of_le_of_lt hx ht)
    have hKernelNonneg : 0 <= Qc t :=
      Q84 htOne.le
    change norm (Q7 t * Qc t) =
      integral (volume.restrict (Ioi (0 : Real)))
        (fun u : Real => norm (f (t, u)))
    calc
      norm (Q7 t * Qc t) =
          |Q7 t| * Qc t := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hKernelNonneg]
      _ = |Q7 t| *
          integral (volume.restrict (Ioi (0 : Real)))
            (fun u : Real => (u + 1) * t ^ (-(u + 2))) := by
        rw [Q61 htOne]
      _ = integral (volume.restrict (Ioi (0 : Real)))
          (fun u : Real => |Q7 t| *
            ((u + 1) * t ^ (-(u + 2)))) := by
        rw [integral_const_mul]
      _ = integral (volume.restrict (Ioi (0 : Real)))
          (fun u : Real => norm (f (t, u))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro u hu
        have huPos : 0 < u := hu
        have huNonneg : 0 <= u + 1 := by linarith
        have htPos : 0 < t := lt_trans (by norm_num) htOne
        have hPowerNonneg : 0 <= t ^ (-(u + 2)) :=
          Real.rpow_nonneg htPos.le _
        dsimp [f]
        rw [abs_mul, abs_mul,
          abs_of_nonneg huNonneg, abs_of_nonneg hPowerNonneg]
        ring
theorem Qbt
    {a b : Real} {z : Complex} (ha : 0 < a) (hab : a <= b)
    (hz : Not (z = 0)) :
    integral (volume.restrict (Ioc a b)) (fun x : Real =>
        (x : Complex) ^ (z - 1)) =
      ((b : Complex) ^ z - (a : Complex) ^ z) / z := by
  rw [<- intervalIntegral.integral_of_le hab]
  have hExponent : Not (z - 1 = -1) := by
    intro h
    apply hz
    calc
      z = (z - 1) + 1 := by ring
      _ = -1 + 1 := by rw [h]
      _ = 0 := by ring
  have hZeroOutside : Not (And (a <= 0) (0 <= b)) := by
    intro h
    linarith
  rw [integral_cpow (Or.inr (And.intro hExponent (by
    simpa only [uIcc_of_le hab, mem_Icc] using hZeroOutside)))]
  congr 3 <;> ring
theorem Qa4
    {a : Real} {s z : Complex} (ha : 1 <= a) (hs : 1 < s.re)
    (hzRe : z.re < 0) :
    integral (volume.restrict (Ioi a)) (fun t : Real =>
        ((Q7 t : Complex) *
          (t : Complex) ^ (-(s + 1))) *
          (((t : Complex) ^ z - (a : Complex) ^ z) / z)) =
      (Qb a (s - z) -
        (a : Complex) ^ z * Qb a s) / z := by
  have haPos : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hzZero : Not (z = 0) := by
    intro hz
    subst z
    norm_num at hzRe
  have hsShift : 1 < (s - z).re := by
    simp only [Complex.sub_re]
    linarith
  let hfun : Real -> Complex := fun t =>
    (Q7 t : Complex) * (t : Complex) ^ (-(s + 1))
  let hShift : Real -> Complex := fun t =>
    (Q7 t : Complex) *
      (t : Complex) ^ (-((s - z) + 1))
  have hH : Integrable hfun (volume.restrict (Ioi a)) := by
    dsimp [hfun]
    exact (Q2g hs).mono_set
      (Ioi_subset_Ioi ha)
  have hHShift : Integrable hShift (volume.restrict (Ioi a)) := by
    dsimp [hShift]
    exact (Q2g hsShift).mono_set
      (Ioi_subset_Ioi ha)
  have hPowerShift : forall t : Real, a < t ->
      hfun t * (t : Complex) ^ z = hShift t := by
    intro t ht
    have htZero : Not ((t : Complex) = 0) :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans haPos ht))
    dsimp [hfun, hShift]
    calc
      ((Q7 t : Complex) *
          (t : Complex) ^ (-(s + 1))) * (t : Complex) ^ z =
          (Q7 t : Complex) *
            ((t : Complex) ^ (-(s + 1)) * (t : Complex) ^ z) := by
        ring
      _ = (Q7 t : Complex) *
          (t : Complex) ^ (-(s + 1) + z) := by
        rw [Complex.cpow_add _ _ htZero]
      _ = (Q7 t : Complex) *
          (t : Complex) ^ (-((s - z) + 1)) := by
        congr 2
        ring
  change integral (volume.restrict (Ioi a)) (fun t : Real =>
      hfun t * (((t : Complex) ^ z - (a : Complex) ^ z) / z)) = _
  calc
    integral (volume.restrict (Ioi a)) (fun t : Real =>
        hfun t * (((t : Complex) ^ z - (a : Complex) ^ z) / z)) =
        integral (volume.restrict (Ioi a)) (fun t : Real =>
          (hShift t - (a : Complex) ^ z * hfun t) / z) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      calc
        hfun t * (((t : Complex) ^ z - (a : Complex) ^ z) / z) =
            (hfun t * (t : Complex) ^ z -
              (a : Complex) ^ z * hfun t) / z := by
          ring
        _ = (hShift t - (a : Complex) ^ z * hfun t) / z := by
          rw [hPowerShift t ht]
    _ = (integral (volume.restrict (Ioi a)) hShift -
        (a : Complex) ^ z * integral (volume.restrict (Ioi a)) hfun) / z := by
      rw [integral_div]
      rw [integral_sub hHShift (hH.const_mul ((a : Complex) ^ z))]
      rw [integral_const_mul]
    _ = (Qb a (s - z) -
        (a : Complex) ^ z * Qb a s) / z := by
      dsimp [hShift, hfun]
      rw [Q39 ha hsShift,
        Q39 ha hs]
def Q3k (z : Complex) : Complex :=
  integral (volume.restrict (Ioi (3 : Real))) (fun x : Real =>
    (x : Complex) ^ (z - 1) * (Qf x : Complex))
variable [RS_prime.pntFact] in
theorem Q3j
    {z : Complex} (hzRe : z.re < 0) :
    Integrable
      ({p : Prod Real (Prod Real Real) | p.1 < p.2.1}.indicator
        (fun p : Prod Real (Prod Real Real) =>
          (p.1 : Complex) ^ (z - 1) *
            ((Q7 p.2.1 * (p.2.2 + 1) *
              p.2.1 ^ (-(p.2.2 + 2)) : Real) : Complex)))
      ((volume.restrict (Ioi (3 : Real))).prod
        ((volume.restrict (Ioi (3 : Real))).prod
          (volume.restrict (Ioi (0 : Real))))) := by
  have hG : Integrable
      (fun x : Real => (x : Complex) ^ (z - 1))
      (volume.restrict (Ioi (3 : Real))) := by
    exact integrableOn_Ioi_cpow_of_lt
      (by simp only [Complex.sub_re, Complex.one_re]; linarith) (by norm_num)
  have hBaseReal : Integrable
      (fun p : Prod Real Real =>
        Q7 p.1 * (p.2 + 1) * p.1 ^ (-(p.2 + 2)))
      ((volume.restrict (Ioi (3 : Real))).prod
        (volume.restrict (Ioi (0 : Real)))) :=
    Q4v (by norm_num)
  have hBaseComplex : Integrable
      (fun p : Prod Real Real =>
        ((Q7 p.1 * (p.2 + 1) *
          p.1 ^ (-(p.2 + 2)) : Real) : Complex))
      ((volume.restrict (Ioi (3 : Real))).prod
        (volume.restrict (Ioi (0 : Real)))) := by
    exact Complex.ofRealCLM.integrable_comp hBaseReal
  have hProduct := hG.mul_prod hBaseComplex
  have hDomain : MeasurableSet
      {p : Prod Real (Prod Real Real) | p.1 < p.2.1} :=
    measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)
  exact hProduct.indicator hDomain
variable [RS_prime.pntFact] in
theorem Q65
    {z : Complex} {x : Real} (hx : 3 <= x) :
    integral
        ((volume.restrict (Ioi (3 : Real))).prod
          (volume.restrict (Ioi (0 : Real))))
        (fun p : Prod Real Real =>
          {q : Prod Real (Prod Real Real) | q.1 < q.2.1}.indicator
            (fun q : Prod Real (Prod Real Real) =>
              (q.1 : Complex) ^ (z - 1) *
                ((Q7 q.2.1 * (q.2.2 + 1) *
                  q.2.1 ^ (-(q.2.2 + 2)) : Real) : Complex))
            (x, p)) =
      (x : Complex) ^ (z - 1) * (Qf x : Complex) := by
  let g : Complex := (x : Complex) ^ (z - 1)
  let baseReal : Prod Real Real -> Real := fun p =>
    Q7 p.1 * (p.2 + 1) * p.1 ^ (-(p.2 + 2))
  let baseComplex : Prod Real Real -> Complex := fun p =>
    (baseReal p : Complex)
  let dx : Set (Prod Real Real) := {p | x < p.1}
  have hBaseReal : Integrable baseReal
      ((volume.restrict (Ioi (3 : Real))).prod
        (volume.restrict (Ioi (0 : Real)))) := by
    dsimp [baseReal]
    exact Q4v (by norm_num)
  have hBaseComplex : Integrable baseComplex
      ((volume.restrict (Ioi (3 : Real))).prod
        (volume.restrict (Ioi (0 : Real)))) := by
    dsimp [baseComplex]
    exact Complex.ofRealCLM.integrable_comp hBaseReal
  have hdx : MeasurableSet dx := by
    dsimp [dx]
    exact measurableSet_lt measurable_const measurable_fst
  have hSection : Integrable (dx.indicator (fun p => g * baseComplex p))
      ((volume.restrict (Ioi (3 : Real))).prod
        (volume.restrict (Ioi (0 : Real)))) :=
    (hBaseComplex.const_mul g).indicator hdx
  have hCast :
      integral (volume.restrict (Ioi x)) (fun t : Real =>
          integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
            baseComplex (t, u))) =
        ((integral (volume.restrict (Ioi x)) (fun t : Real =>
          integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
            baseReal (t, u))) : Real) : Complex) := by
    calc
      integral (volume.restrict (Ioi x)) (fun t : Real =>
          integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
            baseComplex (t, u))) =
          integral (volume.restrict (Ioi x)) (fun t : Real =>
            ((integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
              baseReal (t, u)) : Real) : Complex)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp [baseComplex]
        exact integral_ofReal
      _ = ((integral (volume.restrict (Ioi x)) (fun t : Real =>
          integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
            baseReal (t, u))) : Real) : Complex) := by
        exact integral_ofReal
  change integral
      ((volume.restrict (Ioi (3 : Real))).prod
        (volume.restrict (Ioi (0 : Real))))
      (dx.indicator (fun p => g * baseComplex p)) =
    g * (Qf x : Complex)
  calc
    integral
        ((volume.restrict (Ioi (3 : Real))).prod
          (volume.restrict (Ioi (0 : Real))))
        (dx.indicator (fun p => g * baseComplex p)) =
        integral (volume.restrict (Ioi (3 : Real))) (fun t : Real =>
          integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
            dx.indicator (fun p => g * baseComplex p) (t, u))) := by
      exact integral_prod _ hSection
    _ = integral (volume.restrict (Ioi (3 : Real)))
        ((Ioi x).indicator (fun t : Real =>
          g * integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
            baseComplex (t, u)))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      by_cases hxt : x < t
      . simp [dx, Set.indicator, hxt, integral_const_mul]
      . simp [dx, Set.indicator, hxt]
    _ = integral (volume.restrict (Set.inter (Ioi (3 : Real)) (Ioi x)))
        (fun t : Real =>
          g * integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
            baseComplex (t, u))) := by
      rw [setIntegral_indicator measurableSet_Ioi]
      rfl
    _ = integral (volume.restrict (Ioi x)) (fun t : Real =>
        g * integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
          baseComplex (t, u))) := by
      have hInter : Set.inter (Ioi (3 : Real)) (Ioi x) = Ioi x :=
        inter_eq_right.mpr (Ioi_subset_Ioi hx)
      rw [hInter]
    _ = g * integral (volume.restrict (Ioi x)) (fun t : Real =>
        integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
          baseComplex (t, u))) := by
      rw [integral_const_mul]
    _ = g * (Qf x : Complex) := by
      rw [hCast]
      rw [Qbi (le_trans (by norm_num) hx)]
theorem Qar
    {z : Complex} {t u : Real} (hzRe : z.re < 0) (ht : 3 < t) :
    integral (volume.restrict (Ioi (3 : Real))) (fun x : Real =>
        {q : Prod Real (Prod Real Real) | q.1 < q.2.1}.indicator
          (fun q : Prod Real (Prod Real Real) =>
            (q.1 : Complex) ^ (z - 1) *
              ((Q7 q.2.1 * (q.2.2 + 1) *
                q.2.1 ^ (-(q.2.2 + 2)) : Real) : Complex))
          (x, (t, u))) =
      ((Q7 t * (u + 1) * t ^ (-(u + 2)) : Real) : Complex) *
        (((t : Complex) ^ z - (3 : Complex) ^ z) / z) := by
  let c : Complex :=
    ((Q7 t * (u + 1) * t ^ (-(u + 2)) : Real) : Complex)
  let g : Real -> Complex := fun x => (x : Complex) ^ (z - 1)
  let dt : Set Real := Iio t
  change integral (volume.restrict (Ioi (3 : Real)))
      (dt.indicator (fun x : Real => g x * c)) =
    c * (((t : Complex) ^ z - (3 : Complex) ^ z) / z)
  rw [setIntegral_indicator measurableSet_Iio]
  have hInter : Set.inter (Ioi (3 : Real)) (Iio t) = Ioo 3 t := by
    ext x
    simp [Set.inter]
  change integral
      (volume.restrict (Set.inter (Ioi (3 : Real)) (Iio t)))
      (fun x : Real => g x * c) = _
  rw [hInter]
  calc
    integral (volume.restrict (Ioo (3 : Real) t)) (fun x : Real =>
        g x * c) =
        integral (volume.restrict (Ioo (3 : Real) t)) (fun x : Real =>
          c * g x) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      ring
    _ = c * integral (volume.restrict (Ioo (3 : Real) t)) g := by
      rw [integral_const_mul]
    _ = c * integral (volume.restrict (Ioc (3 : Real) t)) g := by
      rw [integral_Ioc_eq_integral_Ioo]
    _ = c * (((t : Complex) ^ z - (3 : Complex) ^ z) / z) := by
      dsimp [g]
      rw [Qbt (by norm_num) ht.le (by
        intro hz
        subst z
        norm_num at hzRe)]
      norm_num
variable [RS_prime.pntFact] in
theorem Qas
    {z : Complex} (hzRe : z.re < 0) :
    Q3k z =
      integral
        ((volume.restrict (Ioi (3 : Real))).prod
          (volume.restrict (Ioi (0 : Real))))
        (fun p : Prod Real Real =>
          integral (volume.restrict (Ioi (3 : Real))) (fun x : Real =>
            {q : Prod Real (Prod Real Real) | q.1 < q.2.1}.indicator
              (fun q : Prod Real (Prod Real Real) =>
                (q.1 : Complex) ^ (z - 1) *
                  ((Q7 q.2.1 * (q.2.2 + 1) *
                    q.2.1 ^ (-(q.2.2 + 2)) : Real) : Complex))
              (x, p))) := by
  have hUncurried : Integrable
      (Function.uncurry (fun x : Real => fun p : Prod Real Real =>
        {q : Prod Real (Prod Real Real) | q.1 < q.2.1}.indicator
          (fun q : Prod Real (Prod Real Real) =>
            (q.1 : Complex) ^ (z - 1) *
              ((Q7 q.2.1 * (q.2.2 + 1) *
                q.2.1 ^ (-(q.2.2 + 2)) : Real) : Complex))
          (x, p)))
      ((volume.restrict (Ioi (3 : Real))).prod
        ((volume.restrict (Ioi (3 : Real))).prod
          (volume.restrict (Ioi (0 : Real))))) := by
    change Integrable
      ({p : Prod Real (Prod Real Real) | p.1 < p.2.1}.indicator
        (fun p : Prod Real (Prod Real Real) =>
          (p.1 : Complex) ^ (z - 1) *
            ((Q7 p.2.1 * (p.2.2 + 1) *
              p.2.1 ^ (-(p.2.2 + 2)) : Real) : Complex)))
      ((volume.restrict (Ioi (3 : Real))).prod
        ((volume.restrict (Ioi (3 : Real))).prod
          (volume.restrict (Ioi (0 : Real)))))
    exact Q3j hzRe
  unfold Q3k
  calc
    integral (volume.restrict (Ioi (3 : Real))) (fun x : Real =>
        (x : Complex) ^ (z - 1) * (Qf x : Complex)) =
        integral (volume.restrict (Ioi (3 : Real))) (fun x : Real =>
          integral
            ((volume.restrict (Ioi (3 : Real))).prod
              (volume.restrict (Ioi (0 : Real))))
            (fun p : Prod Real Real =>
              {q : Prod Real (Prod Real Real) | q.1 < q.2.1}.indicator
                (fun q : Prod Real (Prod Real Real) =>
                  (q.1 : Complex) ^ (z - 1) *
                    ((Q7 q.2.1 * (q.2.2 + 1) *
                      q.2.1 ^ (-(q.2.2 + 2)) : Real) : Complex))
                (x, p))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      exact (Q65 hx.le).symm
    _ = integral
        ((volume.restrict (Ioi (3 : Real))).prod
          (volume.restrict (Ioi (0 : Real))))
        (fun p : Prod Real Real =>
          integral (volume.restrict (Ioi (3 : Real))) (fun x : Real =>
            {q : Prod Real (Prod Real Real) | q.1 < q.2.1}.indicator
              (fun q : Prod Real (Prod Real Real) =>
                (q.1 : Complex) ^ (z - 1) *
                  ((Q7 q.2.1 * (q.2.2 + 1) *
                    q.2.1 ^ (-(q.2.2 + 2)) : Real) : Complex))
              (x, p))) := integral_integral_swap hUncurried
theorem Qap
    {z : Complex} {u : Real} (hzRe : z.re < 0) (hu : 0 < u) :
    integral (volume.restrict (Ioi (3 : Real))) (fun t : Real =>
        ((Q7 t * (u + 1) * t ^ (-(u + 2)) : Real) : Complex) *
          (((t : Complex) ^ z - (3 : Complex) ^ z) / z)) =
      ((u + 1 : Real) : Complex) *
        ((Qb 3
            (((u + 1 : Real) : Complex) - z) -
          (3 : Complex) ^ z * Qb 3
            ((u + 1 : Real) : Complex)) / z) := by
  let s : Complex := ((u + 1 : Real) : Complex)
  let c : Complex := ((u + 1 : Real) : Complex)
  have hs : 1 < s.re := by
    dsimp [s]
    linarith
  have hPoint : forall t : Real, 3 < t ->
      ((Q7 t * (u + 1) * t ^ (-(u + 2)) : Real) : Complex) *
          (((t : Complex) ^ z - (3 : Complex) ^ z) / z) =
        c * (((Q7 t : Complex) *
          (t : Complex) ^ (-(s + 1))) *
            (((t : Complex) ^ z - (3 : Complex) ^ z) / z)) := by
    intro t ht
    have htPos : 0 < t := lt_trans (by norm_num) ht
    have hPower :
        ((t ^ (-(u + 2)) : Real) : Complex) =
          (t : Complex) ^ (-(s + 1)) := by
      rw [Complex.ofReal_cpow htPos.le]
      congr 1
      dsimp [s]
      push_cast
      ring
    dsimp [c]
    push_cast
    rw [hPower]
    ring
  calc
    integral (volume.restrict (Ioi (3 : Real))) (fun t : Real =>
        ((Q7 t * (u + 1) * t ^ (-(u + 2)) : Real) : Complex) *
          (((t : Complex) ^ z - (3 : Complex) ^ z) / z)) =
        integral (volume.restrict (Ioi (3 : Real))) (fun t : Real =>
          c * (((Q7 t : Complex) *
            (t : Complex) ^ (-(s + 1))) *
              (((t : Complex) ^ z - (3 : Complex) ^ z) / z))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact hPoint t ht
    _ = c * integral (volume.restrict (Ioi (3 : Real))) (fun t : Real =>
        ((Q7 t : Complex) *
          (t : Complex) ^ (-(s + 1))) *
            (((t : Complex) ^ z - (3 : Complex) ^ z) / z)) := by
      rw [integral_const_mul]
    _ = c *
        ((Qb 3 (s - z) -
          (3 : Complex) ^ z * Qb 3 s) / z) := by
      congr 1
      simpa using (Qa4
        (a := (3 : Real)) (s := s) (z := z) (by norm_num) hs hzRe)
    _ = ((u + 1 : Real) : Complex) *
        ((Qb 3
            (((u + 1 : Real) : Complex) - z) -
          (3 : Complex) ^ z * Qb 3
            ((u + 1 : Real) : Complex)) / z) := by
      rfl
variable [RS_prime.pntFact] in
theorem Q82
    {z : Complex} (hzRe : z.re < 0) :
    Q3k z =
      integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
        ((u + 1 : Real) : Complex) *
          ((Qb 3
              (((u + 1 : Real) : Complex) - z) -
            (3 : Complex) ^ z * Qb 3
              ((u + 1 : Real) : Complex)) / z)) := by
  let triple : Prod Real (Prod Real Real) -> Complex := fun q =>
    {p : Prod Real (Prod Real Real) | p.1 < p.2.1}.indicator
      (fun p : Prod Real (Prod Real Real) =>
        (p.1 : Complex) ^ (z - 1) *
          ((Q7 p.2.1 * (p.2.2 + 1) *
            p.2.1 ^ (-(p.2.2 + 2)) : Real) : Complex)) q
  have hTriple : Integrable triple
      ((volume.restrict (Ioi (3 : Real))).prod
        ((volume.restrict (Ioi (3 : Real))).prod
          (volume.restrict (Ioi (0 : Real))))) := by
    dsimp [triple]
    exact Q3j hzRe
  have hOuter : Integrable
      (fun p : Prod Real Real =>
        integral (volume.restrict (Ioi (3 : Real))) (fun x : Real =>
          triple (x, p)))
      ((volume.restrict (Ioi (3 : Real))).prod
        (volume.restrict (Ioi (0 : Real)))) :=
    hTriple.integral_prod_right
  calc
    Q3k z = integral
        ((volume.restrict (Ioi (3 : Real))).prod
          (volume.restrict (Ioi (0 : Real))))
        (fun p : Prod Real Real =>
          integral (volume.restrict (Ioi (3 : Real))) (fun x : Real =>
            triple (x, p))) := by
      rw [Qas hzRe]
    _ = integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
        integral (volume.restrict (Ioi (3 : Real))) (fun t : Real =>
          integral (volume.restrict (Ioi (3 : Real))) (fun x : Real =>
            triple (x, (t, u))))) := by
      exact integral_prod_symm _ hOuter
    _ = integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
        integral (volume.restrict (Ioi (3 : Real))) (fun t : Real =>
          ((Q7 t * (u + 1) * t ^ (-(u + 2)) : Real) : Complex) *
            (((t : Complex) ^ z - (3 : Complex) ^ z) / z))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp [triple]
      exact Qar hzRe ht
    _ = integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
        ((u + 1 : Real) : Complex) *
          ((Qb 3
              (((u + 1 : Real) : Complex) - z) -
            (3 : Complex) ^ z * Qb 3
              ((u + 1 : Real) : Complex)) / z)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      exact Qap hzRe hu
theorem Q91
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hOne : Not (rho = 1)) :
    meromorphicOrderAt (logDeriv riemannZeta) rho = -1 := by
  have hAnalyticRho : AnalyticAt Complex riemannZeta rho :=
    analyticOn_riemannZeta rho (by simpa using hOne)
  have hMeromorphicRho : MeromorphicAt riemannZeta rho :=
    hAnalyticRho.meromorphicAt
  have hTendstoZero : Tendsto riemannZeta
      (nhdsWithin rho (Set.compl {rho})) (nhds 0) := by
    have hCont : Tendsto riemannZeta
        (nhdsWithin rho (Set.compl {rho})) (nhds (riemannZeta rho)) :=
      hAnalyticRho.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [hZero] using hCont
  have hOrderPos : 0 < meromorphicOrderAt riemannZeta rho :=
    (tendsto_zero_iff_meromorphicOrderAt_pos hMeromorphicRho).1 hTendstoZero
  have hAnalyticTwo : AnalyticAt Complex riemannZeta 2 :=
    analyticOn_riemannZeta 2 (by norm_num)
  have hMeromorphicTwo : MeromorphicAt riemannZeta 2 :=
    hAnalyticTwo.meromorphicAt
  have hZetaTwo : Not (riemannZeta 2 = 0) :=
    riemannZeta_ne_zero_of_one_le_re (by norm_num)
  have hTendstoTwo : Tendsto riemannZeta
      (nhdsWithin (2 : Complex) (Set.compl {(2 : Complex)}))
      (nhds (riemannZeta 2)) :=
    hAnalyticTwo.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hOrderTwo : meromorphicOrderAt riemannZeta 2 = 0 :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hMeromorphicTwo).1
      (Exists.intro (riemannZeta 2)
        (And.intro hZetaTwo hTendstoTwo))
  have hMeromorphicOn : MeromorphicOn riemannZeta (Set.compl {1}) :=
    analyticOn_riemannZeta.meromorphicOn
  apply meromorphicOrderAt_logDeriv_eq_neg_one hMeromorphicRho
    (ne_of_gt hOrderPos)
  apply hMeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    (x := (2 : Complex))
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
  . exact Set.mem_compl_singleton_iff.mpr (by norm_num)
  . exact Set.mem_compl_singleton_iff.mpr hOne
  . rw [hOrderTwo]
    simp
theorem Q8o
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hRhoZero : Not (rho = 0)) (hOne : Not (rho = 1)) :
    meromorphicOrderAt Qy rho = -1 := by
  let logF : Complex -> Complex := fun w => logDeriv riemannZeta w
  let negLogF : Complex -> Complex := fun w => -logF w
  let idF : Complex -> Complex := fun w => w
  let first : Complex -> Complex := fun w => negLogF w / idF w
  let regular : Complex -> Complex := fun w => -(Inv.inv (w - 1))
  have hZetaMeromorphic : MeromorphicAt riemannZeta rho :=
    (analyticOn_riemannZeta rho
      (Set.mem_compl_singleton_iff.mpr hOne)).meromorphicAt
  have hLogMeromorphic : MeromorphicAt logF rho := by
    dsimp [logF]
    exact hZetaMeromorphic.logDeriv
  have hNegLogMeromorphic : MeromorphicAt negLogF rho := by
    dsimp [negLogF]
    exact hLogMeromorphic.neg
  have hIdMeromorphic : MeromorphicAt idF rho := by
    dsimp [idF]
    fun_prop
  have hFirstMeromorphic : MeromorphicAt first rho := by
    dsimp [first]
    exact hNegLogMeromorphic.div hIdMeromorphic
  have hDen : Not (rho - 1 = 0) := sub_ne_zero.mpr hOne
  have hRegularAnalytic : AnalyticAt Complex regular rho := by
    dsimp [regular]
    have hOneAnalytic : AnalyticAt Complex
        (fun _ : Complex => (1 : Complex)) rho := analyticAt_const
    exact ((analyticAt_id.sub hOneAnalytic).inv hDen).neg
  have hRegularMeromorphic : MeromorphicAt regular rho :=
    hRegularAnalytic.meromorphicAt
  have hLogOrder : meromorphicOrderAt logF rho = -1 := by
    dsimp [logF]
    exact Q91 hZero hOne
  have hNegLogOrder : meromorphicOrderAt negLogF rho = -1 := by
    dsimp [negLogF]
    rw [<- meromorphicOrderAt_fun_neg]
    exact hLogOrder
  have hIdTendsto : Tendsto idF
      (nhdsWithin rho (Set.compl {rho})) (nhds rho) := by
    dsimp [idF]
    exact tendsto_id.mono_left nhdsWithin_le_nhds
  have hIdOrder : meromorphicOrderAt idF rho = 0 :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hIdMeromorphic).1
      (Exists.intro rho (And.intro hRhoZero hIdTendsto))
  have hFirstOrder : meromorphicOrderAt first rho = -1 := by
    change meromorphicOrderAt (negLogF / idF) rho = -1
    rw [meromorphicOrderAt_div hNegLogMeromorphic hIdMeromorphic,
      hNegLogOrder, hIdOrder]
    norm_num
  have hRegularNonneg : 0 <= meromorphicOrderAt regular rho :=
    hRegularAnalytic.meromorphicOrderAt_nonneg
  have hOrdersNe : Not (meromorphicOrderAt first rho =
      meromorphicOrderAt regular rho) := by
    intro hEq
    rw [hFirstOrder] at hEq
    rw [<- hEq] at hRegularNonneg
    have hNegOne : ((-1 : Int) : WithTop Int) <
        ((0 : Int) : WithTop Int) := WithTop.coe_lt_coe.mpr (by norm_num)
    exact (not_lt_of_ge hRegularNonneg) hNegOne
  have hSumOrder : meromorphicOrderAt (first + regular) rho = -1 := by
    rw [meromorphicOrderAt_add_of_ne hFirstMeromorphic
      hRegularMeromorphic hOrdersNe, hFirstOrder]
    rw [min_eq_left]
    have hNegOne : ((-1 : Int) : WithTop Int) <
        ((0 : Int) : WithTop Int) := WithTop.coe_lt_coe.mpr (by norm_num)
    exact le_of_lt (lt_of_lt_of_le hNegOne hRegularNonneg)
  have hOrderCongr :
      meromorphicOrderAt Qy rho =
        meromorphicOrderAt (first + regular) rho := by
    apply meromorphicOrderAt_congr
    exact Filter.Eventually.of_forall fun w => by
      unfold Qy
      dsimp [first, regular, negLogF, logF, idF]
      rw [logDeriv_apply]
      ring
  exact hOrderCongr.trans hSumOrder
theorem Q4x (s0 : Complex) :
    ContinuousAt (Qz 3) s0 := by
  let base : Real -> Complex := fun t =>
    (Q7 t : Complex) * (t : Complex) ^ (-3 : Complex)
  let ratio : Complex -> Real -> Complex := fun s t =>
    (t : Complex) ^ ((2 : Complex) - s)
  let majorant : Real -> Real := fun t =>
    norm (base t) * (3 : Real) ^ (abs s0.re + 4)
  have hBaseIntegrable : Integrable base
      (volume.restrict (Ioc (1 : Real) 3)) := by
    dsimp [base]
    change IntegrableOn
      (fun t : Real => (Q7 t : Complex) *
        (t : Complex) ^ (-3 : Complex)) (Ioc (1 : Real) 3)
    have h :=
      (Q2g (s := (2 : Complex)) (by norm_num)).mono_set
        (show Ioc (1 : Real) 3 <= Ioi 1 from Ioc_subset_Ioi_self)
    apply h.congr_fun
    . intro t ht
      congr 2
      norm_num
    . exact measurableSet_Ioc
  have hMajorantIntegrable : Integrable majorant
      (volume.restrict (Ioc (1 : Real) 3)) := by
    have h := hBaseIntegrable.norm.const_mul
      ((3 : Real) ^ (abs s0.re + 4))
    simpa [majorant, mul_comm] using h
  have hMeasurable : forall s : Complex, AEStronglyMeasurable
      (fun t : Real => (Q7 t : Complex) *
        (t : Complex) ^ (-(s + 1)))
      (volume.restrict (Ioc (1 : Real) 3)) := by
    intro s
    have hRatioContinuous : ContinuousOn (ratio s) (Ioc (1 : Real) 3) := by
      apply continuousOn_of_forall_continuousAt
      intro t ht
      dsimp [ratio]
      have htPos : 0 < t := lt_trans zero_lt_one ht.1
      exact (continuousAt_cpow_const
        (Complex.ofReal_mem_slitPlane.2 htPos)).comp
          Complex.continuous_ofReal.continuousAt
    have hProduct := hBaseIntegrable.aestronglyMeasurable.mul
      (hRatioContinuous.aestronglyMeasurable measurableSet_Ioc)
    apply hProduct.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htZero : Not ((t : Complex) = 0) :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one ht.1))
    dsimp [base, ratio]
    rw [mul_assoc, <- Complex.cpow_add _ _ htZero]
    congr 2
    ring
  have hBound : forall s : Complex, dist s s0 < 1 ->
      forall t : Real, 1 < t -> t <= 3 ->
        norm ((Q7 t : Complex) *
          (t : Complex) ^ (-(s + 1))) <= majorant t := by
    intro s hs t htOneStrict htThree
    have hDist : norm (s - s0) < 1 := by
      simpa [dist_eq_norm] using hs
    have hReAbs : abs (s.re - s0.re) <= norm (s - s0) := by
      simpa using Complex.abs_re_le_norm (s - s0)
    have hReLower : s0.re - 1 < s.re := by
      have hAbsLt : abs (s.re - s0.re) < 1 := lt_of_le_of_lt hReAbs hDist
      linarith [(abs_lt.mp hAbsLt).1]
    have htPos : 0 < t := lt_trans zero_lt_one htOneStrict
    have htOne : 1 <= t := le_of_lt htOneStrict
    have hExponent : 2 - s.re <= abs s0.re + 4 := by
      have hNeg : -s0.re <= abs s0.re := neg_le_abs s0.re
      linarith
    have hExponentNonneg : 0 <= abs s0.re + 4 := by positivity
    have hRatioBound : norm (ratio s t) <=
        (3 : Real) ^ (abs s0.re + 4) := by
      dsimp [ratio]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos htPos]
      calc
        t ^ (2 - s.re) <= t ^ (abs s0.re + 4) :=
          Real.rpow_le_rpow_of_exponent_le htOne hExponent
        _ <= (3 : Real) ^ (abs s0.re + 4) :=
          Real.rpow_le_rpow (le_of_lt htPos) htThree hExponentNonneg
    have htZero : Not ((t : Complex) = 0) :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt htPos)
    rw [show -(s + 1) = (-3 : Complex) + ((2 : Complex) - s) by ring,
      Complex.cpow_add _ _ htZero, norm_mul]
    dsimp [majorant, base]
    simp only [norm_mul]
    simpa [mul_assoc] using
      (mul_le_mul_of_nonneg_left hRatioBound
        (mul_nonneg (norm_nonneg
          ((Q7 t : Complex)))
          (norm_nonneg ((t : Complex) ^ (-3 : Complex)))))
  unfold Qz
  apply continuousAt_of_dominated
      (F := fun s : Complex => fun t : Real =>
        (Q7 t : Complex) * (t : Complex) ^ (-(s + 1)))
      (bound := majorant)
  . exact Eventually.of_forall hMeasurable
  . filter_upwards [Metric.ball_mem_nhds s0 zero_lt_one] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hBound s (by simpa [Metric.mem_ball] using hs) t ht.1 ht.2
  . exact hMajorantIntegrable
  . filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htZero : Not ((t : Complex) = 0) :=
      Complex.ofReal_ne_zero.mpr
        (ne_of_gt (lt_trans zero_lt_one ht.1))
    have hExponent : ContinuousAt (fun s : Complex => -(s + 1)) s0 := by
      fun_prop
    exact continuousAt_const.mul
      ((continuousAt_const_cpow htZero).comp hExponent)
theorem Q6u
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hRhoZero : Not (rho = 0)) (hOne : Not (rho = 1)) :
    Exists fun c : Complex => And (Not (c = 0))
      (Tendsto
        (fun s : Complex => (s - rho) *
          Qb 3 s)
        (nhdsWithin rho (Set.compl {rho})) (nhds c)) := by
  have hOrder : meromorphicOrderAt Qy rho = -1 :=
    Q8o hZero hRhoZero hOne
  have hOrderNeg : meromorphicOrderAt Qy rho < 0 := by
    rw [hOrder]
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  have hMeromorphic : MeromorphicAt Qy rho :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero hOrderNeg.ne
  choose g hgAnalytic hgZero hgFactor using
    (meromorphicOrderAt_eq_int_iff hMeromorphic).1 hOrder
  have hFullScaled : Tendsto
      (fun s : Complex => (s - rho) * Qy s)
      (nhdsWithin rho (Set.compl {rho})) (nhds (g rho)) := by
    apply hgAnalytic.continuousAt.continuousWithinAt.tendsto.congr'
    filter_upwards [hgFactor, self_mem_nhdsWithin] with s hs hsrho
    have hsNe : Not (s - rho = 0) := by
      exact sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hsrho)
    rw [hs]
    simp [zpow_neg_one, hsNe]
  have hDifference : Tendsto (fun s : Complex => s - rho)
      (nhdsWithin rho (Set.compl {rho})) (nhds 0) := by
    have hContinuous : ContinuousAt (fun s : Complex => s - rho) rho := by
      fun_prop
    simpa using hContinuous.tendsto.mono_left nhdsWithin_le_nhds
  have hStartup : Tendsto (Qz 3)
      (nhdsWithin rho (Set.compl {rho}))
      (nhds (Qz 3 rho)) :=
    (Q4x rho).tendsto.mono_left
      nhdsWithin_le_nhds
  have hStartupScaled : Tendsto
      (fun s : Complex => (s - rho) * Qz 3 s)
      (nhdsWithin rho (Set.compl {rho})) (nhds 0) := by
    simpa using hDifference.mul hStartup
  refine Exists.intro (g rho) (And.intro hgZero ?_)
  have hTail := hFullScaled.sub hStartupScaled
  convert hTail using 1
  . funext s
    unfold Qb
    ring
  . ring
theorem Q69
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hRhoZero : Not (rho = 0)) (hOne : Not (rho = 1)) :
    Exists fun c : Complex => And (Not (c = 0))
      (Tendsto
        (fun u : Real => (u : Complex) *
          Qb 3 (rho + (u : Complex)))
        (nhdsWithin 0 (Ioi 0)) (nhds c)) := by
  choose c hc hLimit using
    Q6u
      hZero hRhoZero hOne
  have hRay : Tendsto (fun u : Real => rho + (u : Complex))
      (nhdsWithin 0 (Ioi 0))
      (nhdsWithin rho (Set.compl {rho})) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    . have hContinuous : ContinuousAt
          (fun u : Real => rho + (u : Complex)) 0 := by
        fun_prop
      simpa using hContinuous.tendsto.mono_left nhdsWithin_le_nhds
    . filter_upwards [self_mem_nhdsWithin] with u hu
      apply Set.mem_compl_singleton_iff.mpr
      intro hEq
      have huZero : ((u : Real) : Complex) = 0 := by
        apply add_left_cancel (a := rho)
        simpa using hEq
      exact (Complex.ofReal_ne_zero.mpr (ne_of_gt hu)) huZero
  refine Exists.intro c (And.intro hc ?_)
  simpa [Function.comp_def] using hLimit.comp hRay
noncomputable abbrev Q6 : Complex -> Complex :=
  RiemannZeta.Q2t
theorem Qx :
    Differentiable Complex Q6 :=
  RiemannZeta.Q9q
@[simp] theorem Qbu :
    Q6 1 = 1 :=
  RiemannZeta.Qd8
theorem Q16
    {s : Complex} (hs : Not (s = 1)) :
    riemannZeta s = Q6 s / (s - 1) :=
  RiemannZeta.Q95 hs
theorem Q9n
    {s : Complex} (hs : Not (s = 1))
    (hZeta : Not (riemannZeta s = 0)) :
    logDeriv riemannZeta s =
      logDeriv Q6 s - 1 / (s - 1) := by
  have hLocal : Filter.EventuallyEq (nhds s) riemannZeta
      (fun w : Complex => Q6 w / (w - 1)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with w hw
    exact Q16
      (Set.mem_compl_singleton_iff.mp hw)
  have hLogCongr := logDeriv_congr_nhds hLocal
  have hLogAt : logDeriv riemannZeta s =
      logDeriv (fun w : Complex => Q6 w / (w - 1)) s :=
    hLogCongr.self_of_nhds
  have hFactor : Not (Q6 s = 0) := by
    intro hFactorZero
    have hIdentity := Q16 hs
    rw [hFactorZero, zero_div] at hIdentity
    exact hZeta hIdentity
  calc
    logDeriv riemannZeta s =
        logDeriv (fun w : Complex =>
          Q6 w / (w - 1)) s := hLogAt
    _ = logDeriv Q6 s -
        logDeriv (fun w : Complex => w - 1) s :=
      logDeriv_div s hFactor (sub_ne_zero.mpr hs)
        (Qx s) (by fun_prop)
    _ = logDeriv Q6 s - 1 / (s - 1) := by
      congr 1
      simp [logDeriv_apply]
theorem Q51
    {s : Complex} (hsZero : Not (s = 0)) (hsOne : Not (s = 1))
    (hZeta : Not (riemannZeta s = 0)) :
    Qy s =
      -(logDeriv Q6 s + 1) / s := by
  unfold Qy
  have hLog := Q9n hsOne hZeta
  rw [show -deriv riemannZeta s / riemannZeta s =
      -(logDeriv riemannZeta s) by
        rw [logDeriv_apply]
        ring,
    hLog]
  field_simp [hsZero, sub_ne_zero.mpr hsOne]
  ring
theorem Q8a :
    ContinuousAt (logDeriv Q6) 1 := by
  rw [show logDeriv Q6 =
      (fun s : Complex => deriv Q6 s /
        Q6 s) by rfl]
  exact (Qx.deriv 1).continuousAt.div
    (Qx 1).continuousAt (by simp)
theorem Q9h :
    Tendsto Qy
      (nhdsWithin 1 (Set.compl {(1 : Complex)}))
      (nhds (-(logDeriv Q6 1 + 1))) := by
  have hRegular : Tendsto
      (fun s : Complex => -(logDeriv Q6 s + 1) / s)
      (nhdsWithin 1 (Set.compl {(1 : Complex)}))
      (nhds (-(logDeriv Q6 1 + 1))) := by
    have hContinuous : ContinuousAt
        (fun s : Complex => -(logDeriv Q6 s + 1) / s) 1 :=
      (Q8a.add
        continuousAt_const).neg.div continuousAt_id (by norm_num)
    simpa using hContinuous.tendsto.mono_left nhdsWithin_le_nhds
  have hZeroNeighborhood :
      Membership.mem (nhds (1 : Complex)) (Set.compl {(0 : Complex)}) :=
    isOpen_compl_singleton.mem_nhds
      (Set.mem_compl_singleton_iff.mpr (by norm_num))
  have hZeroWithin : Membership.mem
      (nhdsWithin 1 (Set.compl {(1 : Complex)}))
      (Set.compl {(0 : Complex)}) :=
    nhdsWithin_le_nhds hZeroNeighborhood
  apply hRegular.congr'
  filter_upwards
      [riemannZeta_eventually_ne_zero_nhds_one.filter_mono
        nhdsWithin_le_nhds,
      hZeroWithin,
      self_mem_nhdsWithin] with s hZeta hsZeroMem hs
  have hsOne : Not (s = 1) := Set.mem_compl_singleton_iff.mp hs
  have hsZero : Not (s = 0) :=
    Set.mem_compl_singleton_iff.mp hsZeroMem
  exact (Q51
    hsZero hsOne hZeta).symm
theorem Q7l :
    Tendsto (Qb 3)
      (nhdsWithin 1 (Set.compl {(1 : Complex)}))
      (nhds (-(logDeriv Q6 1 + 1) -
        Qz 3 1)) := by
  have hStartup : Tendsto (Qz 3)
      (nhdsWithin 1 (Set.compl {(1 : Complex)}))
      (nhds (Qz 3 1)) :=
    (Q4x 1).tendsto.mono_left
      nhdsWithin_le_nhds
  have hDifference := Q9h.sub hStartup
  convert hDifference using 1
  . rfl
def Q1e (z : Complex) (u : Real) : Complex :=
  ((u + 1 : Real) : Complex) *
    ((Qb 3
          (((u + 1 : Real) : Complex) - z) -
        (3 : Complex) ^ z * Qb 3
          ((u + 1 : Real) : Complex)) / z)
theorem Q7p
    {b : Real}
    (hNot : Not (Qn Qf (fun x : Real => x ^ (-b)))) :
    Filter.Eventually
      (fun x : Real => 0 < Qf x + x ^ (-b)) atTop := by
  unfold Qn Asymptotics.Qn at hNot
  unfold Asymptotics.Q2e at hNot
  push Not at hNot
  specialize hNot 1 zero_lt_one
  choose X hX using hNot
  filter_upwards [eventually_ge_atTop X] with x hx
  have hStrict := hX x hx
  linarith
theorem Q9m
    {b : Real}
    (hNot : Not (Qn Qf (fun x : Real => x ^ (-b)))) :
    Exists fun X : Real => And (3 <= X)
      (forall x : Real, X < x -> 0 <= Qf x + x ^ (-b)) := by
  have hEventually :=
    Q7p hNot
  choose X hX using eventually_atTop.1 hEventually
  refine Exists.intro (max 3 X) (And.intro (le_max_left 3 X) ?_)
  intro x hx
  exact (hX x ((le_max_right 3 X).trans hx.le)).le
end
end Robin1984
end
section
namespace Robin1984
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
noncomputable section
def Q8 (b x : Real) : Real :=
  Qf x + x ^ (-b)
def Qq (b x : Real) : ENNReal :=
  ENNReal.ofReal (x ^ (-1 : Real) * Q8 b x)
def Qe (X b : Real) : Measure Real :=
  (volume.restrict (Ioi X)).withDensity
    (Qq b)
def Q2k (X b a : Real) : Real :=
  integral (volume.restrict (Ioi X)) (fun x : Real =>
    x ^ (a - 1) * Q8 b x)
def Q10 (X b a : Real) : Real :=
  X ^ (a - b) / (b - a)
def Q21 (a : Real) : Real :=
  Complex.re (integral (volume.restrict (Ioi (0 : Real)))
    (Q1e (a : Complex)))
def Q2z (X a : Real) : Real :=
  integral (volume.restrict (Ioc (3 : Real) X)) (fun x : Real =>
    x ^ (a - 1) * Qf x)
def Q1h (X b a : Real) : Real :=
  Q21 a - Q2z X a +
    Q10 X b a
def Q1t (s : Complex) : Complex :=
  -(logDeriv Q6 s + 1) / s
theorem Q7u :
    AnalyticAt Complex Q1t 1 := by
  have hFactor : AnalyticAt Complex Q6 1 :=
    Qx.analyticAt 1
  have hFactorDeriv : AnalyticAt Complex
      (deriv Q6) 1 :=
    Qx.deriv.analyticAt 1
  have hLogDeriv : AnalyticAt Complex
      (logDeriv Q6) 1 := by
    unfold logDeriv
    exact hFactorDeriv.div hFactor (by simp)
  unfold Q1t
  have hOne : AnalyticAt Complex (fun _ : Complex => (1 : Complex)) 1 :=
    analyticAt_const
  have hNumerator : AnalyticAt Complex
      (fun s : Complex => -(logDeriv Q6 s + 1)) 1 :=
    (hLogDeriv.add hOne).neg
  exact hNumerator.div analyticAt_id (by norm_num)
theorem Q9f
    {s : Complex} (hsZero : Not (s = 0)) (hsOne : Not (s = 1))
    (hZeta : Not (riemannZeta s = 0)) :
    Q1t s =
      Qy s := by
  exact (Q51
    hsZero hsOne hZeta).symm
theorem Q8f (s0 : Complex) :
    DifferentiableAt Complex (Qz 3) s0 := by
  letI : AddCommGroup Complex := Complex.addCommGroup
  letI : Module Complex Complex := Semiring.toModule
  let F : Complex -> Real -> Complex := fun s t =>
    (Q7 t : Complex) * (t : Complex) ^ (-(s + 1))
  let F' : Complex -> Real -> Complex := fun s t =>
    -((Real.log t : Real) : Complex) * F s t
  let base : Real -> Complex := fun t =>
    (Q7 t : Complex) * (t : Complex) ^ (-3 : Complex)
  let ratio : Complex -> Real -> Complex := fun s t =>
    (t : Complex) ^ ((2 : Complex) - s)
  let majorant : Real -> Real := fun t =>
    norm (base t) * (3 : Real) ^ (abs s0.re + 4)
  have hBaseIntegrable : Integrable base
      (volume.restrict (Ioc (1 : Real) 3)) := by
    dsimp [base]
    change IntegrableOn
      (fun t : Real => (Q7 t : Complex) *
        (t : Complex) ^ (-3 : Complex)) (Ioc (1 : Real) 3)
    have h :=
      (Q2g (s := (2 : Complex))
        (by norm_num)).mono_set
        (show Ioc (1 : Real) 3 <= Ioi 1 from Ioc_subset_Ioi_self)
    apply h.congr_fun
    . intro t ht
      congr 2
      norm_num
    . exact measurableSet_Ioc
  have hMajorantIntegrable : Integrable majorant
      (volume.restrict (Ioc (1 : Real) 3)) := by
    have h := hBaseIntegrable.norm.const_mul
      ((3 : Real) ^ (abs s0.re + 4))
    simpa [majorant, mul_comm] using h
  have hMeasurable : forall s : Complex, AEStronglyMeasurable (F s)
      (volume.restrict (Ioc (1 : Real) 3)) := by
    intro s
    have hRatioContinuous : ContinuousOn (ratio s) (Ioc (1 : Real) 3) := by
      apply continuousOn_of_forall_continuousAt
      intro t ht
      dsimp [ratio]
      have htPos : 0 < t := lt_trans zero_lt_one ht.1
      exact (continuousAt_cpow_const
        (Complex.ofReal_mem_slitPlane.2 htPos)).comp
          Complex.continuous_ofReal.continuousAt
    have hProduct := hBaseIntegrable.aestronglyMeasurable.mul
      (hRatioContinuous.aestronglyMeasurable measurableSet_Ioc)
    apply hProduct.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htZero : Not ((t : Complex) = 0) :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one ht.1))
    dsimp [F, base, ratio]
    rw [mul_assoc, <- Complex.cpow_add _ _ htZero]
    congr 2
    ring
  have hBound : forall s : Complex, dist s s0 < 1 ->
      forall t : Real, 1 < t -> t <= 3 ->
        norm (F s t) <= majorant t := by
    intro s hs t htOneStrict htThree
    have hDist : norm (s - s0) < 1 := by
      simpa [dist_eq_norm] using hs
    have hReAbs : abs (s.re - s0.re) <= norm (s - s0) := by
      simpa using Complex.abs_re_le_norm (s - s0)
    have hReLower : s0.re - 1 < s.re := by
      have hAbsLt : abs (s.re - s0.re) < 1 := lt_of_le_of_lt hReAbs hDist
      linarith [(abs_lt.mp hAbsLt).1]
    have htPos : 0 < t := lt_trans zero_lt_one htOneStrict
    have htOne : 1 <= t := le_of_lt htOneStrict
    have hExponent : 2 - s.re <= abs s0.re + 4 := by
      have hNeg : -s0.re <= abs s0.re := neg_le_abs s0.re
      linarith
    have hExponentNonneg : 0 <= abs s0.re + 4 := by positivity
    have hRatioBound : norm (ratio s t) <=
        (3 : Real) ^ (abs s0.re + 4) := by
      dsimp [ratio]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos htPos]
      calc
        t ^ (2 - s.re) <= t ^ (abs s0.re + 4) :=
          Real.rpow_le_rpow_of_exponent_le htOne hExponent
        _ <= (3 : Real) ^ (abs s0.re + 4) :=
          Real.rpow_le_rpow (le_of_lt htPos) htThree hExponentNonneg
    have htZero : Not ((t : Complex) = 0) :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt htPos)
    dsimp [F]
    rw [show -(s + 1) = (-3 : Complex) + ((2 : Complex) - s) by ring,
      Complex.cpow_add _ _ htZero, norm_mul]
    dsimp [majorant, base]
    simp only [norm_mul]
    simpa [mul_assoc] using
      (mul_le_mul_of_nonneg_left hRatioBound
        (mul_nonneg (norm_nonneg ((Q7 t : Complex)))
          (norm_nonneg ((t : Complex) ^ (-3 : Complex)))))
  have hFIntegrable : Integrable (F s0)
      (volume.restrict (Ioc (1 : Real) 3)) := by
    apply Integrable.mono hMajorantIntegrable (hMeasurable s0)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hMajorantNonneg : 0 <= majorant t := by
      dsimp [majorant]
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hMajorantNonneg]
    exact hBound s0 (by simp [dist_self]) t ht.1 ht.2
  have hDerivativeMeasurable : AEStronglyMeasurable (F' s0)
      (volume.restrict (Ioc (1 : Real) 3)) := by
    have hRealLogOn : ContinuousOn (fun t : Real => Real.log t)
        (Ioc (1 : Real) 3) := by
      apply Real.continuousOn_log.mono
      intro t ht
      exact Set.mem_compl_singleton_iff.mpr
        (ne_of_gt (lt_trans zero_lt_one ht.1))
    have hRealLog : AEStronglyMeasurable (fun t : Real => Real.log t)
        (volume.restrict (Ioc (1 : Real) 3)) :=
      hRealLogOn.aestronglyMeasurable measurableSet_Ioc
    have hLog : AEStronglyMeasurable
        (fun t : Real => ((Real.log t : Real) : Complex))
        (volume.restrict (Ioc (1 : Real) 3)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hRealLog
    exact hLog.neg.mul (hMeasurable s0)
  have hDerivativeBound : Filter.Eventually
      (fun t : Real => forall s : Complex, Membership.mem (Metric.ball s0 1) s ->
        norm (F' s t) <= 3 * majorant t)
      (ae (volume.restrict (Ioc (1 : Real) 3))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro s hs
    have htPos : 0 < t := lt_trans zero_lt_one ht.1
    have hLogNonneg : 0 <= Real.log t := Real.log_nonneg ht.1.le
    have hLogBound : Real.log t <= 3 := by
      have hLogSub := Real.log_le_sub_one_of_pos htPos
      linarith [ht.2]
    have hFBound : norm (F s t) <= majorant t :=
      hBound s (by simpa [Metric.mem_ball] using hs) t ht.1 ht.2
    dsimp [F']
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hLogNonneg]
    exact mul_le_mul hLogBound hFBound (norm_nonneg _) (by norm_num)
  have hDerivativeIntegrable : Integrable (fun t : Real => 3 * majorant t)
      (volume.restrict (Ioc (1 : Real) 3)) :=
    hMajorantIntegrable.const_mul 3
  have hDerivative : Filter.Eventually
      (fun t : Real => forall s : Complex, Membership.mem (Metric.ball s0 1) s ->
        HasDerivAt (fun z : Complex => F z t) (F' s t) s)
      (ae (volume.restrict (Ioc (1 : Real) 3))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro s hs
    have htPos : 0 < t := lt_trans zero_lt_one ht.1
    have htZero : Not ((t : Complex) = 0) :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt htPos)
    have hExponent : HasDerivAt (fun z : Complex => -(z + 1)) (-1) s := by
      have hRaw := ((hasDerivAt_id' s).add_const 1).neg
      exact hRaw.congr_of_eventuallyEq
        (Eventually.of_forall (fun _ => rfl))
    have hPower := hExponent.const_cpow (Or.inl htZero)
    have hProduct := hPower.const_smul (Q7 t : Complex)
    have hProduct' : HasDerivAt
        (fun z : Complex => (Q7 t : Complex) *
          (t : Complex) ^ (-(z + 1)))
        ((Q7 t : Complex) *
          ((t : Complex) ^ (-(s + 1)) * Complex.log (t : Complex) * -1)) s := by
      convert hProduct using 1 <;> try rfl
    dsimp [F, F']
    apply hProduct'.congr_deriv
    rw [Complex.ofReal_log htPos.le]
    ring
  unfold Qz
  have hMain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s0 zero_lt_one)
    (Eventually.of_forall hMeasurable) hFIntegrable
    hDerivativeMeasurable hDerivativeBound hDerivativeIntegrable hDerivative
  exact hMain.2.differentiableAt
theorem Q8r :
    Differentiable Complex (Qz 3) :=
  Q8f
theorem Q2b (s0 : Complex) :
    AnalyticAt Complex (Qz 3) s0 :=
  Q8r.analyticAt s0
def Q1 (s : Complex) : Complex :=
  Q1t s - Qz 3 s
theorem Q24 :
    AnalyticAt Complex Q1 1 := by
  unfold Q1
  exact Q7u.sub
    (Q2b 1)
theorem Q4c
    {s : Complex} (hsZero : Not (s = 0)) (hsOne : Not (s = 1))
    (hZeta : Not (riemannZeta s = 0)) :
    Q1 s =
      Qb 3 s := by
  unfold Q1
    Qb
  rw [Q9f hsZero hsOne hZeta]
theorem Q1i
    {s : Complex} (hsOne : Not (s = 1))
    (hZeta : Not (riemannZeta s = 0)) :
    Not (Q6 s = 0) := by
  intro hFactor
  have hIdentity := Q16 hsOne
  rw [hFactor, zero_div] at hIdentity
  exact hZeta hIdentity
theorem Q2u
    {s : Complex} (hsZero : Not (s = 0))
    (hFactor : Not (Q6 s = 0)) :
    AnalyticAt Complex Q1t s := by
  have hPoleFactor : AnalyticAt Complex Q6 s :=
    Qx.analyticAt s
  have hPoleFactorDeriv : AnalyticAt Complex
      (deriv Q6) s :=
    Qx.deriv.analyticAt s
  have hLogDeriv : AnalyticAt Complex
      (logDeriv Q6) s := by
    unfold logDeriv
    exact hPoleFactorDeriv.div hPoleFactor hFactor
  have hOne : AnalyticAt Complex (fun _ : Complex => (1 : Complex)) s :=
    analyticAt_const
  have hNumerator : AnalyticAt Complex
      (fun w : Complex => -(logDeriv Q6 w + 1)) s :=
    (hLogDeriv.add hOne).neg
  unfold Q1t
  exact hNumerator.div analyticAt_id hsZero
theorem Qj
    {s : Complex} (hs : 1 < s.re) :
    AnalyticAt Complex Q1 s := by
  have hsZero : Not (s = 0) := by
    intro hZero
    rw [hZero] at hs
    norm_num at hs
  have hsOne : Not (s = 1) := by
    intro hOne
    rw [hOne] at hs
    norm_num at hs
  have hZeta : Not (riemannZeta s = 0) :=
    riemannZeta_ne_zero_of_one_lt_re hs
  have hFactor := Q1i hsOne hZeta
  unfold Q1
  exact (Q2u hsZero hFactor).sub
    (Q2b s)
theorem Q1c
    {s : Complex} (hs : 1 < s.re) :
    Q1 s =
      Qb 3 s := by
  have hsZero : Not (s = 0) := by
    intro hZero
    rw [hZero] at hs
    norm_num at hs
  have hsOne : Not (s = 1) := by
    intro hOne
    rw [hOne] at hs
    norm_num at hs
  exact Q4c
    hsZero hsOne (riemannZeta_ne_zero_of_one_lt_re hs)
theorem Qb2
    {t : Real} (ht : 0 <= t) :
    abs (Q7 t) <= (Real.log 4 + 5) * t := by
  have hPsiNonneg : 0 <= Chebyshev.psi t := Chebyshev.psi_nonneg t
  have hPsi := Chebyshev.psi_le_const_mul_self ht
  unfold Q7
  calc
    abs (Chebyshev.psi t - t) <=
        abs (Chebyshev.psi t) + abs t := abs_sub _ _
    _ = Chebyshev.psi t + t := by
      rw [abs_of_nonneg hPsiNonneg, abs_of_nonneg ht]
    _ <= (Real.log 4 + 4) * t + t := by
      simpa [add_comm] using add_le_add_right hPsi t
    _ = (Real.log 4 + 5) * t := by ring
theorem Q15
    {s : Complex} (hs : 1 < s.re) :
    norm (Q1 s) <=
      (Real.log 4 + 5) * (3 ^ (1 - s.re) / (s.re - 1)) := by
  let c : Real := Real.log 4 + 5
  have hcPos : 0 < c := by
    dsimp [c]
    positivity
  have hPowerIntegrable : IntegrableOn
      (fun t : Real => t ^ (-s.re)) (Ioi (3 : Real)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  have hMajorantIntegrable : IntegrableOn
      (fun t : Real => c * t ^ (-s.re)) (Ioi (3 : Real)) :=
    hPowerIntegrable.const_mul c
  have hIntegralEq :
      integral (volume.restrict (Ioi (3 : Real))) (fun t : Real =>
          (Q7 t : Complex) *
            (t : Complex) ^ (-(s + 1))) =
        Q1 s := by
    calc
      integral (volume.restrict (Ioi (3 : Real))) (fun t : Real =>
          (Q7 t : Complex) *
            (t : Complex) ^ (-(s + 1))) =
          Qb 3 s :=
        Q39 (by norm_num) hs
      _ = Q1 s :=
        (Q1c hs).symm
  have hNormIntegral :
      norm (integral (volume.restrict (Ioi (3 : Real))) (fun t : Real =>
          (Q7 t : Complex) *
            (t : Complex) ^ (-(s + 1)))) <=
        integral (volume.restrict (Ioi (3 : Real)))
          (fun t : Real => c * t ^ (-s.re)) := by
    apply MeasureTheory.norm_integral_le_of_norm_le hMajorantIntegrable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htPos : 0 < t := lt_trans (by norm_num) ht
    have hError := Qb2 htPos.le
    have hPowNonneg : 0 <= t ^ (-(s + 1)).re :=
      Real.rpow_nonneg htPos.le _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos htPos]
    calc
      abs (Q7 t) * t ^ (-(s + 1)).re <=
          (c * t) * t ^ (-(s + 1)).re :=
        mul_le_mul_of_nonneg_right (by simpa [c] using hError) hPowNonneg
      _ = c * t ^ (-s.re) := by
        calc
          (c * t) * t ^ (-(s + 1)).re =
              c * (t ^ (1 : Real) * t ^ (-(s + 1)).re) := by
            rw [Real.rpow_one]
            ring
          _ = c * t ^ ((1 : Real) + (-(s + 1)).re) := by
            rw [Real.rpow_add htPos]
          _ = c * t ^ (-s.re) := by
            congr 2
            simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
            ring
  rw [<- hIntegralEq]
  calc
    norm (integral (volume.restrict (Ioi (3 : Real))) (fun t : Real =>
        (Q7 t : Complex) *
          (t : Complex) ^ (-(s + 1)))) <=
        integral (volume.restrict (Ioi (3 : Real)))
          (fun t : Real => c * t ^ (-s.re)) := hNormIntegral
    _ = c * (-3 ^ (-s.re + 1) / (-s.re + 1)) := by
      rw [integral_const_mul,
        integral_Ioi_rpow_of_lt (by linarith) (by norm_num)]
    _ = (Real.log 4 + 5) * (3 ^ (1 - s.re) / (s.re - 1)) := by
      dsimp [c]
      have hDen : Not (s.re - 1 = 0) := ne_of_gt (sub_pos.mpr hs)
      have hDenLeft : Not (-s.re + 1 = 0) := by linarith
      field_simp [hDen, hDenLeft]
      ring
def Q3 (u : Real) (z : Complex) : Complex :=
  Q1
      (((u + 1 : Real) : Complex) - z) -
    (3 : Complex) ^ z * Q1
      ((u + 1 : Real) : Complex)
theorem Q1j (u : Real) :
    Q3 u 0 = 0 := by
  unfold Q3
  simp
theorem Q9v
    {u : Real} (hu : 1 < u) {z : Complex}
    (hz : Membership.mem (Metric.closedBall (0 : Complex) (1 / 4 : Real)) z) :
    norm (Q3 u z) <=
      3 * (Real.log 4 + 5) *
        (3 : Real) ^ (-u + (1 / 4 : Real)) := by
  have hzNorm : norm z <= (1 / 4 : Real) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hzRe : z.re <= (1 / 4 : Real) :=
    (Complex.re_le_norm z).trans hzNorm
  let s0 : Complex := ((u + 1 : Real) : Complex)
  let s1 : Complex := s0 - z
  have hs0 : 1 < s0.re := by
    dsimp [s0]
    linarith
  have hs1 : 1 < s1.re := by
    dsimp [s1, s0]
    linarith
  have hDen1 : (3 / 4 : Real) < s1.re - 1 := by
    dsimp [s1, s0]
    linarith
  have hShiftRaw := Q15 hs1
  have hShiftNumerator : (3 : Real) ^ (1 - s1.re) <=
      (3 : Real) ^ (-u + (1 / 4 : Real)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    dsimp [s1, s0]
    linarith
  have hShiftPowerNonneg : 0 <= (3 : Real) ^ (1 - s1.re) :=
    Real.rpow_nonneg (by norm_num) _
  have hShiftFraction : (3 : Real) ^ (1 - s1.re) / (s1.re - 1) <=
      2 * (3 : Real) ^ (-u + (1 / 4 : Real)) := by
    calc
      (3 : Real) ^ (1 - s1.re) / (s1.re - 1) <=
          (3 : Real) ^ (1 - s1.re) / (3 / 4 : Real) :=
        div_le_div_of_nonneg_left hShiftPowerNonneg (by norm_num) hDen1.le
      _ <= 2 * (3 : Real) ^ (1 - s1.re) := by
        nlinarith
      _ <= 2 * (3 : Real) ^ (-u + (1 / 4 : Real)) :=
        mul_le_mul_of_nonneg_left hShiftNumerator (by norm_num)
  have hShift : norm (Q1 s1) <=
      2 * (Real.log 4 + 5) *
        (3 : Real) ^ (-u + (1 / 4 : Real)) := by
    calc
      norm (Q1 s1) <=
          (Real.log 4 + 5) *
            ((3 : Real) ^ (1 - s1.re) / (s1.re - 1)) := hShiftRaw
      _ <= (Real.log 4 + 5) *
          (2 * (3 : Real) ^ (-u + (1 / 4 : Real))) :=
        mul_le_mul_of_nonneg_left hShiftFraction (by positivity)
      _ = 2 * (Real.log 4 + 5) *
          (3 : Real) ^ (-u + (1 / 4 : Real)) := by ring
  have hBaseRaw := Q15 hs0
  have hBase : norm (Q1 s0) <=
      (Real.log 4 + 5) * (3 : Real) ^ (-u) := by
    have huPos : 0 < u := lt_trans zero_lt_one hu
    have hPowNonneg : 0 <= (3 : Real) ^ (-u) :=
      Real.rpow_nonneg (by norm_num) _
    have hS0Exponent : 1 - s0.re = -u := by
      dsimp [s0]
      ring
    have hS0Denominator : s0.re - 1 = u := by
      dsimp [s0]
      ring
    rw [hS0Exponent, hS0Denominator] at hBaseRaw
    calc
      norm (Q1 s0) <=
          (Real.log 4 + 5) * ((3 : Real) ^ (-u) / u) := hBaseRaw
      _ <= (Real.log 4 + 5) * ((3 : Real) ^ (-u) / 1) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hPowNonneg zero_lt_one hu.le)
          (by positivity)
      _ = (Real.log 4 + 5) * (3 : Real) ^ (-u) := by ring
  have hPowerNorm : norm ((3 : Complex) ^ z) =
      (3 : Real) ^ z.re := by
    change norm (((3 : Real) : Complex) ^ z) =
      (3 : Real) ^ z.re
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  have hPowerProduct : norm ((3 : Complex) ^ z *
      Q1 s0) <=
      (Real.log 4 + 5) *
        (3 : Real) ^ (-u + (1 / 4 : Real)) := by
    rw [norm_mul, hPowerNorm]
    calc
      (3 : Real) ^ z.re *
          norm (Q1 s0) <=
          (3 : Real) ^ z.re *
            ((Real.log 4 + 5) * (3 : Real) ^ (-u)) :=
        mul_le_mul_of_nonneg_left hBase
          (Real.rpow_nonneg (by norm_num) _)
      _ = (Real.log 4 + 5) *
          ((3 : Real) ^ z.re * (3 : Real) ^ (-u)) := by ring
      _ = (Real.log 4 + 5) * (3 : Real) ^ (z.re + (-u)) := by
        rw [Real.rpow_add (by norm_num : (0 : Real) < 3)]
      _ = (Real.log 4 + 5) * (3 : Real) ^ (z.re - u) := by
        congr 2
      _ <= (Real.log 4 + 5) *
          (3 : Real) ^ (-u + (1 / 4 : Real)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith
  unfold Q3
  change norm (Q1 s1 -
      (3 : Complex) ^ z * Q1 s0) <= _
  calc
    norm (Q1 s1 -
        (3 : Complex) ^ z * Q1 s0) <=
        norm (Q1 s1) +
          norm ((3 : Complex) ^ z *
            Q1 s0) := norm_sub_le _ _
    _ <= 2 * (Real.log 4 + 5) *
          (3 : Real) ^ (-u + (1 / 4 : Real)) +
        (Real.log 4 + 5) *
          (3 : Real) ^ (-u + (1 / 4 : Real)) :=
      add_le_add hShift hPowerProduct
    _ = 3 * (Real.log 4 + 5) *
        (3 : Real) ^ (-u + (1 / 4 : Real)) := by ring
theorem Q3c
    {u : Real} (hu : 1 < u) :
    DifferentiableOn Complex (Q3 u)
      (Metric.ball (0 : Complex) (1 / 4 : Real)) := by
  intro z hz
  have hzNorm : norm z < (1 / 4 : Real) := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hzRe : z.re < (1 / 4 : Real) :=
    (Complex.re_le_norm z).trans_lt hzNorm
  let s0 : Complex := ((u + 1 : Real) : Complex)
  let s1 : Complex := s0 - z
  have hs1 : 1 < s1.re := by
    dsimp [s1, s0]
    linarith
  have hTail : AnalyticAt Complex
      Q1 s1 :=
    Qj hs1
  have hAffine : AnalyticAt Complex (fun w : Complex => s0 - w) z :=
    analyticAt_const.sub analyticAt_id
  have hShift : AnalyticAt Complex (fun w : Complex =>
      Q1 (s0 - w)) z := by
    have hComp := hTail.comp_of_eq hAffine (by dsimp [s1])
    apply hComp.congr
    exact Eventually.of_forall (fun _ => rfl)
  have hPowerDifferentiable : Differentiable Complex
      (fun w : Complex => (3 : Complex) ^ w) := by
    intro w
    exact DifferentiableAt.const_cpow differentiableAt_id
      (Or.inl (by norm_num))
  have hPower : AnalyticAt Complex
      (fun w : Complex => (3 : Complex) ^ w) z :=
    hPowerDifferentiable.analyticAt z
  have hTailConst : AnalyticAt Complex (fun _ : Complex =>
      Q1 s0) z := analyticAt_const
  unfold Q3
  change DifferentiableWithinAt Complex (fun w : Complex =>
      Q1 (s0 - w) -
        (3 : Complex) ^ w *
          Q1 s0)
    (Metric.ball (0 : Complex) (1 / 4 : Real)) z
  exact (hShift.sub (hPower.mul hTailConst)).differentiableAt.differentiableWithinAt
theorem Q8v
    {u : Real} (hu : 0 < u) :
    AnalyticAt Complex (Q3 u) 0 := by
  let s : Complex := ((u + 1 : Real) : Complex)
  have hs : 1 < s.re := by
    dsimp [s]
    simp
    linarith
  have hTail : AnalyticAt Complex
      Q1 s :=
    Qj hs
  have hAffine : AnalyticAt Complex (fun z : Complex => s - z) 0 :=
    analyticAt_const.sub analyticAt_id
  have hShift : AnalyticAt Complex
      (fun z : Complex =>
        Q1 (s - z)) 0 :=
    by
      have hComp := hTail.comp_of_eq hAffine (by simp)
      apply hComp.congr
      exact Eventually.of_forall (fun _ => rfl)
  have hPowerDifferentiable : Differentiable Complex
      (fun z : Complex => (3 : Complex) ^ z) := by
    intro z
    exact DifferentiableAt.const_cpow differentiableAt_id
      (Or.inl (by norm_num))
  have hPower : AnalyticAt Complex
      (fun z : Complex => (3 : Complex) ^ z) 0 :=
    hPowerDifferentiable.analyticAt 0
  have hTailConst : AnalyticAt Complex
      (fun _ : Complex => Q1 s) 0 :=
    analyticAt_const
  unfold Q3
  change AnalyticAt Complex (fun z : Complex =>
    Q1 (s - z) -
      (3 : Complex) ^ z * Q1 s) 0
  exact hShift.sub (hPower.mul hTailConst)
def Q0 (z : Complex) (u : Real) : Complex :=
  ((u + 1 : Real) : Complex) *
    dslope (Q3 u) 0 z
theorem Q35
    {u : Real} (hu : 1 < u) {z : Complex}
    (hz : Membership.mem (Metric.ball (0 : Complex) (1 / 4 : Real)) z) :
    norm (Q0 z u) <=
      12 * (Real.log 4 + 5) * (u + 1) *
        (3 : Real) ^ (-u + (1 / 4 : Real)) := by
  let R : Real := 1 / 4
  let M : Real := 3 * (Real.log 4 + 5) *
    (3 : Real) ^ (-u + (1 / 4 : Real))
  have hMNonneg : 0 <= M := by
    dsimp [M]
    positivity
  have hMaps : MapsTo (Q3 u)
      (Metric.ball (0 : Complex) R)
      (Metric.closedBall (Q3 u 0) M) := by
    intro w hw
    rw [Q1j]
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Q9v hu
      (Metric.ball_subset_closedBall hw)
  have hDslope := Complex.norm_dslope_le_div_of_mapsTo_ball
    (Q3c hu)
    hMaps hz
  have huOnePos : 0 < u + 1 := by linarith
  unfold Q0
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos huOnePos]
  calc
    (u + 1) * norm (dslope (Q3 u) 0 z) <=
        (u + 1) * (M / R) :=
      mul_le_mul_of_nonneg_left hDslope huOnePos.le
    _ = 12 * (Real.log 4 + 5) * (u + 1) *
        (3 : Real) ^ (-u + (1 / 4 : Real)) := by
      dsimp [M, R]
      ring
def Q2l (u : Real) : Real :=
  12 * (Real.log 4 + 5) * (u + 1) *
    (3 : Real) ^ (-u + (1 / 4 : Real))
theorem Q7i :
    IntegrableOn Q2l (Ioi (1 : Real)) := by
  have hLog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hExp : IntegrableOn
      (fun u : Real => Real.exp (-(Real.log 3) * u))
      (Ioi (1 : Real)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1 : Real)) (s := (0 : Real)) (b := Real.log 3)
      (by norm_num) (by norm_num) hLog
    have hSubset : Ioi (1 : Real) <= Ioi (0 : Real) := by
      intro u hu
      exact zero_lt_one.trans (mem_Ioi.mp hu)
    apply (h.mono_set hSubset).congr_fun _ measurableSet_Ioi
    intro u hu
    simp
  have hUExp : IntegrableOn
      (fun u : Real => u * Real.exp (-(Real.log 3) * u))
      (Ioi (1 : Real)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1 : Real)) (s := (1 : Real)) (b := Real.log 3)
      (by norm_num) (by norm_num) hLog
    have hSubset : Ioi (1 : Real) <= Ioi (0 : Real) := by
      intro u hu
      exact zero_lt_one.trans (mem_Ioi.mp hu)
    apply (h.mono_set hSubset).congr_fun _ measurableSet_Ioi
    intro u hu
    simp
  have hLinear : IntegrableOn
      (fun u : Real => (u + 1) * Real.exp (-(Real.log 3) * u))
      (Ioi (1 : Real)) := by
    apply (hUExp.add hExp).congr_fun _ measurableSet_Ioi
    intro u hu
    change u * Real.exp (-(Real.log 3) * u) +
      Real.exp (-(Real.log 3) * u) =
        (u + 1) * Real.exp (-(Real.log 3) * u)
    ring
  have hScaled : IntegrableOn
      (fun u : Real =>
        (12 * (Real.log 4 + 5) * Real.exp (Real.log 3 / 4)) *
          ((u + 1) * Real.exp (-(Real.log 3) * u)))
      (Ioi (1 : Real)) :=
    hLinear.const_mul
      (12 * (Real.log 4 + 5) * Real.exp (Real.log 3 / 4))
  apply hScaled.congr_fun _ measurableSet_Ioi
  intro u hu
  unfold Q2l
  rw [Real.rpow_def_of_pos (by norm_num : (0 : Real) < 3)]
  rw [show Real.log 3 * (-u + (1 / 4 : Real)) =
      Real.log 3 / 4 + (-(Real.log 3) * u) by ring]
  rw [Real.exp_add]
  ring
theorem Q19
    {u : Real} (hu : 0 < u) :
    AnalyticAt Complex (fun z : Complex =>
      Q0 z u) 0 := by
  have hNumerator := Q8v hu
  have hPunctured : Filter.Eventually
      (fun z : Complex => DifferentiableAt Complex
        (dslope (Q3 u) 0) z)
      (nhdsWithin 0 (Set.compl {(0 : Complex)})) := by
    filter_upwards
        [hNumerator.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with z hzAnalytic hzNe
    exact (differentiableAt_dslope_of_ne
      (Set.mem_compl_singleton_iff.mp hzNe)).2 hzAnalytic.differentiableAt
  have hDslopeContinuous : ContinuousAt
      (dslope (Q3 u) 0) 0 :=
    continuousAt_dslope_same.2 hNumerator.differentiableAt
  have hDslope : AnalyticAt Complex
      (dslope (Q3 u) 0) 0 :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      hPunctured hDslopeContinuous
  unfold Q0
  exact analyticAt_const.mul hDslope
theorem Q1w
    {u : Real} (hu : 1 < u) :
    DifferentiableOn Complex
      (fun z : Complex => Q0 z u)
      (Metric.ball (0 : Complex) (1 / 4 : Real)) := by
  intro z hz
  by_cases hzZero : z = 0
  case pos =>
    subst z
    exact (Q19
      (by linarith)).differentiableAt.differentiableWithinAt
  case neg =>
    have hNumeratorAt : DifferentiableAt Complex
        (Q3 u) z :=
      (Q3c hu z hz).differentiableAt
        (Metric.isOpen_ball.mem_nhds hz)
    have hDslopeAt : DifferentiableAt Complex
        (dslope (Q3 u) 0) z :=
      (differentiableAt_dslope_of_ne hzZero).2 hNumeratorAt
    unfold Q0
    exact (analyticAt_const.differentiableAt.mul hDslopeAt).differentiableWithinAt
theorem Q85
    {u : Real} (hu : 1 < u) {z : Complex}
    (hz : Membership.mem (Metric.ball (0 : Complex) (1 / 8 : Real)) z) :
    norm (deriv (fun w : Complex =>
      Q0 w u) z) <=
      16 * Q2l u := by
  let f : Complex -> Complex := fun w : Complex =>
    Q0 w u
  let R : Real := 1 / 8
  let M : Real := Q2l u
  have hSmallSubset : Metric.ball z R <=
      Metric.ball (0 : Complex) (1 / 4 : Real) := by
    intro w hw
    rw [Metric.mem_ball] at hw hz
    rw [Metric.mem_ball]
    calc
      dist w 0 <= dist w z + dist z 0 := dist_triangle w z 0
      _ < (1 / 8 : Real) + (1 / 8 : Real) := add_lt_add hw hz
      _ = (1 / 4 : Real) := by norm_num
  have hzQuarter : Membership.mem
      (Metric.ball (0 : Complex) (1 / 4 : Real)) z := by
    apply hSmallSubset
    exact Metric.mem_ball_self (by norm_num)
  have hDiff : DifferentiableOn Complex f (Metric.ball z R) :=
    (Q1w hu).mono
      hSmallSubset
  have hMaps : MapsTo f (Metric.ball z R)
      (Metric.closedBall (f z) (2 * M)) := by
    intro w hw
    have hwQuarter := hSmallSubset hw
    have hwBound : norm (f w) <= M := by
      dsimp [f, M]
      simpa [Q2l] using
        Q35 hu hwQuarter
    have hzBound : norm (f z) <= M := by
      dsimp [f, M]
      simpa [Q2l] using
        Q35 hu hzQuarter
    rw [Metric.mem_closedBall]
    calc
      dist (f w) (f z) <= norm (f w) + norm (f z) := by
        simpa [dist_eq_norm] using norm_sub_le (f w) (f z)
      _ <= M + M := add_le_add hwBound hzBound
      _ = 2 * M := by ring
  have hCauchy := Complex.norm_deriv_le_div_of_mapsTo_ball
    hDiff hMaps (by norm_num : 0 < R)
  change norm (deriv f z) <= 16 * M
  calc
    norm (deriv f z) <= (2 * M) / R := hCauchy
    _ = 16 * M := by
      dsimp [R]
      ring
theorem Q4s
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) (1 / 4 : Real)) z) :
    ContinuousOn (fun u : Real => Q3 u z)
      (Ioi (1 : Real)) := by
  let s0 : Real -> Complex := fun u : Real => ((u + 1 : Real) : Complex)
  let s1 : Real -> Complex := fun u : Real => s0 u - z
  have hS0 : Continuous s0 := by
    dsimp [s0]
    fun_prop
  have hS1 : Continuous s1 := by
    dsimp [s1]
    exact hS0.sub continuous_const
  intro u hu
  have huOne : 1 < u := mem_Ioi.mp hu
  have hzNorm : norm z < (1 / 4 : Real) := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hzRe : z.re < (1 / 4 : Real) :=
    (Complex.re_le_norm z).trans_lt hzNorm
  have hs0 : 1 < (s0 u).re := by
    dsimp [s0]
    linarith
  have hs1 : 1 < (s1 u).re := by
    dsimp [s1, s0]
    linarith
  have hTail0 : ContinuousAt (fun v : Real =>
      Q1 (s0 v)) u :=
    (Qj hs0).continuousAt.comp
      hS0.continuousAt
  have hTail1 : ContinuousAt (fun v : Real =>
      Q1 (s1 v)) u :=
    (Qj hs1).continuousAt.comp
      hS1.continuousAt
  unfold Q3
  change ContinuousWithinAt (fun v : Real =>
    Q1 (s1 v) -
      (3 : Complex) ^ z *
        Q1 (s0 v))
    (Ioi (1 : Real)) u
  exact (hTail1.sub (continuousAt_const.mul hTail0)).continuousWithinAt
theorem Q6s
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) (1 / 4 : Real)) z)
    (hzZero : Not (z = 0)) :
    ContinuousOn (fun u : Real =>
      Q0 z u) (Ioi (1 : Real)) := by
  have hNumeratorZ := Q4s hz
  have hZeroMem : Membership.mem
      (Metric.ball (0 : Complex) (1 / 4 : Real)) (0 : Complex) :=
    Metric.mem_ball_self (by norm_num)
  have hNumeratorZero :=
    Q4s hZeroMem
  have hU : Continuous (fun u : Real => ((u + 1 : Real) : Complex)) := by
    fun_prop
  have hInv : Continuous (fun _ : Real => Inv.inv (z - 0)) :=
    continuous_const
  have hEq : (fun u : Real => Q0 z u) =
      (fun u : Real => ((u + 1 : Real) : Complex) *
        Inv.inv (z - 0) *
          (Q3 u z -
            Q3 u 0)) := by
    funext u
    unfold Q0
    rw [dslope_of_ne _ hzZero]
    unfold slope
    simp only [smul_eq_mul, vsub_eq_sub]
    ring
  rw [hEq]
  exact (hU.continuousOn.mul hInv.continuousOn).mul
    (hNumeratorZ.sub hNumeratorZero)
theorem Q2r
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) (1 / 4 : Real)) z)
    (hzZero : Not (z = 0)) :
    AEStronglyMeasurable (fun u : Real =>
      Q0 z u)
      (volume.restrict (Ioi (1 : Real))) :=
  (Q6s
    hz hzZero).aestronglyMeasurable measurableSet_Ioi
theorem Q1r :
    AEStronglyMeasurable (fun u : Real =>
      Q0 0 u)
      (volume.restrict (Ioi (1 : Real))) := by
  let zseq : Nat -> Complex := fun n : Nat =>
    (((1 : Real) / (8 * ((n : Real) + 1)) : Real) : Complex)
  have hZPos : forall n : Nat,
      0 < (1 : Real) / (8 * ((n : Real) + 1)) := by
    intro n
    positivity
  have hZMem : forall n : Nat, Membership.mem
      (Metric.ball (0 : Complex) (1 / 4 : Real)) (zseq n) := by
    intro n
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [zseq]
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hZPos n)]
    have hn : 0 <= (n : Real) := by positivity
    apply one_div_lt_one_div_of_lt (by norm_num : (0 : Real) < 4)
    nlinarith
  have hZNe : forall n : Nat, Not (zseq n = 0) := by
    intro n
    dsimp [zseq]
    exact Complex.ofReal_ne_zero.mpr
      (div_ne_zero (by norm_num) (by positivity))
  have hRecip : Tendsto
      (fun n : Nat => (1 : Real) / ((n : Real) + 1))
      atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hScaled : Tendsto
      (fun n : Nat => (1 / 8 : Real) *
        ((1 : Real) / ((n : Real) + 1)))
      atTop (nhds ((1 / 8 : Real) * 0)) :=
    tendsto_const_nhds.mul hRecip
  have hReal : Tendsto
      (fun n : Nat => (1 : Real) / (8 * ((n : Real) + 1)))
      atTop (nhds 0) := by
    have hFunctions :
        (fun n : Nat => (1 : Real) / (8 * ((n : Real) + 1))) =
          (fun n : Nat => (1 / 8 : Real) *
            ((1 : Real) / ((n : Real) + 1))) := by
      funext n
      field_simp
    rw [hFunctions]
    simpa using hScaled
  have hZ : Tendsto zseq atTop (nhds (0 : Complex)) := by
    have hCast := Complex.continuous_ofReal.continuousAt.tendsto.comp hReal
    change Tendsto
      (fun n : Nat =>
        (((1 : Real) / (8 * ((n : Real) + 1)) : Real) : Complex))
      atTop (nhds (0 : Complex)) at hCast
    change Tendsto
      (fun n : Nat =>
        (((1 : Real) / (8 * ((n : Real) + 1)) : Real) : Complex))
      atTop (nhds (0 : Complex))
    exact hCast
  have hMeas : forall n : Nat, AEMeasurable
      (fun u : Real => Q0 (zseq n) u)
      (volume.restrict (Ioi (1 : Real))) := by
    intro n
    exact (Q2r
      (hZMem n) (hZNe n)).aemeasurable
  have hTendsto : Filter.Eventually
      (fun u : Real => Tendsto
        (fun n : Nat => Q0 (zseq n) u)
        atTop (nhds (Q0 0 u)))
      (ae (volume.restrict (Ioi (1 : Real)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have huPos : 0 < u := zero_lt_one.trans hu
    exact (Q19
      huPos).continuousAt.tendsto.comp hZ
  exact (aemeasurable_of_tendsto_metrizable_ae' hMeas hTendsto).aestronglyMeasurable
theorem Q1g
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) (1 / 4 : Real)) z) :
    AEStronglyMeasurable (fun u : Real =>
      Q0 z u)
      (volume.restrict (Ioi (1 : Real))) := by
  by_cases hzZero : z = 0
  case pos =>
    subst z
    exact Q1r
  case neg =>
    exact Q2r
      hz hzZero
theorem Q3d
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) (1 / 8 : Real)) z) :
    IntegrableOn (fun u : Real =>
      Q0 z u) (Ioi (1 : Real)) := by
  have hzQuarter : Membership.mem
      (Metric.ball (0 : Complex) (1 / 4 : Real)) z := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  apply Integrable.mono' Q7i
    (Q1g hzQuarter)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  simpa [Q2l] using
    Q35 (mem_Ioi.mp hu) hzQuarter
def Q2m (u : Real) : Real :=
  16 * Q2l u
theorem Q8w :
    IntegrableOn Q2m (Ioi (1 : Real)) := by
  unfold Q2m
  exact Q7i.const_mul 16
def Qh (n : Nat) : Complex :=
  (((1 : Real) / (8 * ((n : Real) + 1)) : Real) : Complex)
theorem Q5l (n : Nat) :
    Not (Qh n = 0) := by
  unfold Qh
  exact Complex.ofReal_ne_zero.mpr
    (div_ne_zero (by norm_num) (by positivity))
theorem Q5h (n : Nat) :
    norm (Qh n) <= (1 / 8 : Real) := by
  unfold Qh
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity :
      0 < (1 : Real) / (8 * ((n : Real) + 1)))]
  apply one_div_le_one_div_of_le (by norm_num : (0 : Real) < 8)
  have hn : 0 <= (n : Real) := by positivity
  nlinarith
theorem Q41 :
    Tendsto Qh atTop (nhds (0 : Complex)) := by
  have hRecip : Tendsto
      (fun n : Nat => (1 : Real) / ((n : Real) + 1))
      atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hScaled : Tendsto
      (fun n : Nat => (1 / 8 : Real) *
        ((1 : Real) / ((n : Real) + 1)))
      atTop (nhds ((1 / 8 : Real) * 0)) :=
    tendsto_const_nhds.mul hRecip
  have hFunctions :
      (fun n : Nat => (1 : Real) / (8 * ((n : Real) + 1))) =
        (fun n : Nat => (1 / 8 : Real) *
          ((1 : Real) / ((n : Real) + 1))) := by
    funext n
    field_simp
  have hReal : Tendsto
      (fun n : Nat => (1 : Real) / (8 * ((n : Real) + 1)))
      atTop (nhds 0) := by
    rw [hFunctions]
    simpa using hScaled
  have hCast := Complex.continuous_ofReal.continuousAt.tendsto.comp hReal
  change Tendsto Qh atTop (nhds (0 : Complex)) at hCast
  exact hCast
theorem Q5b
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) (1 / 8 : Real)) z) :
    AEStronglyMeasurable (fun u : Real =>
      deriv (fun w : Complex =>
        Q0 w u) z)
      (volume.restrict (Ioi (1 : Real))) := by
  let slopeSeq : Nat -> Real -> Complex := fun n : Nat => fun u : Real =>
    slope (fun w : Complex => Q0 w u)
      z (z + Qh n)
  have hzNorm : norm z < (1 / 8 : Real) := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hzQuarter : Membership.mem
      (Metric.ball (0 : Complex) (1 / 4 : Real)) z := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hShiftQuarter : forall n : Nat, Membership.mem
      (Metric.ball (0 : Complex) (1 / 4 : Real))
      (z + Qh n) := by
    intro n
    rw [Metric.mem_ball, dist_zero_right]
    calc
      norm (z + Qh n) <=
          norm z + norm (Qh n) := norm_add_le _ _
      _ < (1 / 8 : Real) + (1 / 8 : Real) :=
        add_lt_add_of_lt_of_le hzNorm (Q5h n)
      _ = (1 / 4 : Real) := by norm_num
  have hMeas : forall n : Nat, AEMeasurable (slopeSeq n)
      (volume.restrict (Ioi (1 : Real))) := by
    intro n
    have hShift :=
      Q1g
        (hShiftQuarter n)
    have hBase :=
      Q1g hzQuarter
    have hEq : slopeSeq n = fun u : Real =>
        Inv.inv ((z + Qh n) - z) *
          (Q0
              (z + Qh n) u -
            Q0 z u) := by
      funext u
      dsimp [slopeSeq]
      unfold slope
      simp only [smul_eq_mul, vsub_eq_sub]
    rw [hEq]
    exact ((hShift.sub hBase).const_mul
      (Inv.inv ((z + Qh n) - z))).aemeasurable
  have hStepWithin : Tendsto Qh atTop
      (nhdsWithin (0 : Complex) (Set.compl {(0 : Complex)})) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact And.intro Q41
      (Eventually.of_forall (fun n : Nat =>
        Set.mem_compl_singleton_iff.mpr
          (Q5l n)))
  have hTendsto : Filter.Eventually
      (fun u : Real => Tendsto (fun n : Nat => slopeSeq n u) atTop
        (nhds (deriv (fun w : Complex =>
          Q0 w u) z)))
      (ae (volume.restrict (Ioi (1 : Real)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have huOne : 1 < u := mem_Ioi.mp hu
    have hDiffAt : DifferentiableAt Complex
        (fun w : Complex => Q0 w u) z :=
      (Q1w
        huOne z hzQuarter).differentiableAt
          (Metric.isOpen_ball.mem_nhds hzQuarter)
    have hSlope := hDiffAt.hasDerivAt.tendsto_slope_zero.comp hStepWithin
    change Tendsto (fun n : Nat =>
      Inv.inv (Qh n) *
        (Q0
            (z + Qh n) u -
          Q0 z u))
      atTop (nhds (deriv (fun w : Complex =>
        Q0 w u) z)) at hSlope
    dsimp [slopeSeq]
    unfold slope
    simp only [smul_eq_mul, vsub_eq_sub, add_sub_cancel_left]
    exact hSlope
  exact (aemeasurable_of_tendsto_metrizable_ae' hMeas hTendsto).aestronglyMeasurable
def Q9 (z : Complex) : Complex :=
  integral (volume.restrict (Ioi (1 : Real)))
    (Q0 z)
theorem Q6h
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) (1 / 8 : Real)) z) :
    HasDerivAt Q9
      (integral (volume.restrict (Ioi (1 : Real))) (fun u : Real =>
        deriv (fun w : Complex =>
          Q0 w u) z)) z := by
  let s : Set Complex := Metric.ball (0 : Complex) (1 / 8 : Real)
  let F : Complex -> Real -> Complex := fun w : Complex => fun u : Real =>
    Q0 w u
  let F' : Complex -> Real -> Complex := fun w : Complex => fun u : Real =>
    deriv (fun v : Complex => Q0 v u) w
  have hsNhd : Membership.mem (nhds z) s := by
    dsimp [s]
    exact Metric.isOpen_ball.mem_nhds hz
  have hFMeas : Filter.Eventually
      (fun w : Complex => AEStronglyMeasurable (F w)
        (volume.restrict (Ioi (1 : Real)))) (nhds z) := by
    filter_upwards [hsNhd] with w hw
    have hwQuarter : Membership.mem
        (Metric.ball (0 : Complex) (1 / 4 : Real)) w := by
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    exact Q1g
      hwQuarter
  have hFInt : Integrable (F z)
      (volume.restrict (Ioi (1 : Real))) := by
    exact Q3d hz
  have hF'Meas : AEStronglyMeasurable (F' z)
      (volume.restrict (Ioi (1 : Real))) := by
    exact Q5b hz
  have hBound : Filter.Eventually
      (fun u : Real => forall w : Complex, Membership.mem s w ->
        norm (F' w u) <= Q2m u)
      (ae (volume.restrict (Ioi (1 : Real)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro w hw
    dsimp [F', s]
    unfold Q2m
    exact Q85
      (mem_Ioi.mp hu) hw
  have hDiff : Filter.Eventually
      (fun u : Real => forall w : Complex, Membership.mem s w ->
        HasDerivAt (fun v : Complex => F v u) (F' w u) w)
      (ae (volume.restrict (Ioi (1 : Real)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro w hw
    have hwQuarter : Membership.mem
        (Metric.ball (0 : Complex) (1 / 4 : Real)) w := by
      dsimp [s] at hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hAt : DifferentiableAt Complex
        (fun v : Complex => Q0 v u) w :=
      (Q1w
        (mem_Ioi.mp hu) w hwQuarter).differentiableAt
          (Metric.isOpen_ball.mem_nhds hwQuarter)
    dsimp [F, F']
    exact hAt.hasDerivAt
  have hMain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := Q2m)
    hsNhd hFMeas hFInt hF'Meas hBound
    Q8w hDiff
  unfold Q9
  simpa [F, F'] using hMain.2
theorem Q52 :
    DifferentiableOn Complex Q9
      (Metric.ball (0 : Complex) (1 / 8 : Real)) := by
  intro z hz
  exact (Q6h
    hz).differentiableAt.differentiableWithinAt
theorem Q1o :
    Exists fun r : Real => And (0 < r)
      (forall s : Complex, Membership.mem
        (Metric.ball (1 : Complex) r) s ->
          AnalyticAt Complex Q1 s) := by
  have hEventually :=
    Q24.eventually_analyticAt
  choose r hrPos hrSubset using Metric.mem_nhds_iff.1 hEventually
  refine Exists.intro r (And.intro hrPos ?_)
  intro s hs
  exact hrSubset hs
theorem Q55
    {z : Complex} (hzRe : z.re < 0) {u : Real} (hu : 0 < u) :
    Q0 z u =
      Q1e z u := by
  have hzZero : Not (z = 0) := by
    intro hZero
    rw [hZero] at hzRe
    norm_num at hzRe
  have hBaseRe : 1 < (((u + 1 : Real) : Complex)).re := by
    simp
    linarith
  have hShiftRe : 1 <
      ((((u + 1 : Real) : Complex) - z)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  have hBaseEq :=
    Q1c hBaseRe
  have hShiftEq :=
    Q1c hShiftRe
  unfold Q0
  rw [dslope_of_ne _ hzZero]
  unfold slope
  rw [Q1j]
  unfold Q3 Q1e
  rw [hBaseEq, hShiftEq]
  simp only [sub_zero, smul_eq_mul, vsub_eq_sub]
  field_simp [hzZero]
def Qd (z : Complex) : Complex :=
  integral (volume.restrict (Ioi (0 : Real)))
    (Q0 z)
def Q14 (a : Real) : Real :=
  Complex.re (Qd (a : Complex))
theorem Q8s
    {a : Real} (ha : a < 0) :
    Q14 a =
      Q21 a := by
  unfold Q14
    Qd
    Q21
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  exact Q55
    (by simpa using ha) hu
theorem Q93
    {X b a : Real} (hX : 0 < X) (ha : a < b) :
    integral (volume.restrict (Ioi X)) (fun x : Real =>
        x ^ (a - 1) * x ^ (-b)) =
      Q10 X b a := by
  calc
    integral (volume.restrict (Ioi X)) (fun x : Real =>
        x ^ (a - 1) * x ^ (-b)) =
        integral (volume.restrict (Ioi X)) (fun x : Real =>
          x ^ (a - b - 1)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hxPos : 0 < x := hX.trans hx
      change x ^ (a - 1) * x ^ (-b) = x ^ (a - b - 1)
      rw [<- Real.rpow_add hxPos]
      congr 1
      ring
    _ = -X ^ (a - b - 1 + 1) / (a - b - 1 + 1) := by
      exact integral_Ioi_rpow_of_lt (by linarith) hX
    _ = Q10 X b a := by
      unfold Q10
      have hab : Not (a - b = 0) := sub_ne_zero.mpr (ne_of_lt ha)
      have hba : Not (b - a = 0) := sub_ne_zero.mpr (Ne.symm (ne_of_lt ha))
      rw [show a - b - 1 + 1 = a - b by ring]
      field_simp [hab, hba]
      ring
theorem Q48
    {X b sigma : Real} (hX : 0 < X) (hSigma : sigma < b) :
    AnalyticAt Real (Q10 X b) sigma := by
  have hFunction : Q10 X b =
      fun a : Real => Real.exp (Real.log X * (a - b)) / (b - a) := by
    funext a
    unfold Q10
    rw [Real.rpow_def_of_pos hX]
  rw [hFunction]
  have hNumerator : AnalyticAt Real
      (fun a : Real => Real.exp (Real.log X * (a - b))) sigma := by
    fun_prop
  have hDenominator : AnalyticAt Real (fun a : Real => b - a) sigma := by
    fun_prop
  exact hNumerator.div hDenominator (sub_ne_zero.mpr (ne_of_gt hSigma))
variable [RS_prime.pntFact] in
theorem Q9r :
    IntegrableOn
      (fun t : Real => Q7 t * Qc t)
      (Ioi (3 : Real)) := by
  have hDouble := Q4v
    (x := (3 : Real)) (by norm_num)
  have hSlice := hDouble.integral_prod_left
  apply hSlice.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htOne : 1 < t := lt_trans (by norm_num) ht
  change
    integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
      Q7 t * (u + 1) * t ^ (-(u + 2))) =
        Q7 t * Qc t
  rw [Q61 htOne, <- integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  ring
variable [RS_prime.pntFact] in
theorem Q25
    {a : Real} (ha : a < 0) :
    IntegrableOn (fun x : Real =>
      x ^ (a - 1) * Qf x) (Ioi (3 : Real)) := by
  have hTriple := Q3j
    (z := (a : Complex)) (by simpa using ha)
  have hOuter := hTriple.integral_prod_left
  have hComplex : Integrable
      (fun x : Real =>
        (x : Complex) ^ ((a : Complex) - 1) * (Qf x : Complex))
      (volume.restrict (Ioi (3 : Real))) := by
    apply hOuter.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact Q65 hx.le
  have hRealPart := Complex.reCLM.integrable_comp hComplex
  apply hRealPart.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hxPos : 0 < x := lt_trans (by norm_num) hx
  have hPower : (x : Complex) ^ ((a : Complex) - 1) =
      ((x ^ (a - 1) : Real) : Complex) := by
    rw [show (a : Complex) - 1 = ((a - 1 : Real) : Complex) by
      push_cast
      rfl]
    rw [<- Complex.ofReal_cpow hxPos.le]
  rw [hPower]
  simp
variable [RS_prime.pntFact] in
theorem Q8i
    {a : Real} (ha : a < 0) :
    integral (volume.restrict (Ioi (3 : Real))) (fun x : Real =>
        x ^ (a - 1) * Qf x) =
      Q21 a := by
  have hCast :
      ((integral (volume.restrict (Ioi (3 : Real))) (fun x : Real =>
        x ^ (a - 1) * Qf x) : Real) : Complex) =
        Q3k (a : Complex) := by
    unfold Q3k
    calc
      ((integral (volume.restrict (Ioi (3 : Real))) (fun x : Real =>
          x ^ (a - 1) * Qf x) : Real) : Complex) =
          integral (volume.restrict (Ioi (3 : Real))) (fun x : Real =>
            ((x ^ (a - 1) * Qf x : Real) : Complex)) :=
        integral_ofReal.symm
      _ = integral (volume.restrict (Ioi (3 : Real))) (fun x : Real =>
          (x : Complex) ^ ((a : Complex) - 1) *
            (Qf x : Complex)) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hxPos : 0 < x := lt_trans (by norm_num) hx
        have hPower : (x : Complex) ^ ((a : Complex) - 1) =
            ((x ^ (a - 1) : Real) : Complex) := by
          rw [show (a : Complex) - 1 = ((a - 1 : Real) : Complex) by
            push_cast
            rfl]
          rw [<- Complex.ofReal_cpow hxPos.le]
        rw [hPower]
        push_cast
        rfl
  have hShift := Q82
    (z := (a : Complex)) (by simpa using ha)
  unfold Q21
  have hValue :
      ((integral (volume.restrict (Ioi (3 : Real))) (fun x : Real =>
        x ^ (a - 1) * Qf x) : Real) : Complex) =
        integral (volume.restrict (Ioi (0 : Real)))
          (Q1e (a : Complex)) := by
    rw [hCast, hShift]
    rfl
  exact Complex.ofReal_injective (by
    simpa using congrArg Complex.re hValue)
variable [RS_prime.pntFact] in
theorem Q3s
    {X b a : Real} (hX : 3 <= X) (hb : 0 < b) (ha : a < 0) :
    Q2k X b a =
      Q1h X b a := by
  have hJThree := Q25 ha
  have hJX : IntegrableOn (fun x : Real =>
      x ^ (a - 1) * Qf x) (Ioi X) :=
    hJThree.mono_set (Ioi_subset_Ioi hX)
  have hJStartup : IntegrableOn (fun x : Real =>
      x ^ (a - 1) * Qf x) (Ioc 3 X) :=
    hJThree.mono_set Ioc_subset_Ioi_self
  have hJSplit :
      integral (volume.restrict (Ioi (3 : Real))) (fun x : Real =>
          x ^ (a - 1) * Qf x) =
        Q2z X a +
          integral (volume.restrict (Ioi X)) (fun x : Real =>
            x ^ (a - 1) * Qf x) := by
    unfold Q2z
    rw [<- Ioc_union_Ioi_eq_Ioi hX,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
    . exact hJStartup
    . exact hJX
  have hXPos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have haB : a < b := lt_trans ha hb
  have hRpowBase : IntegrableOn (fun x : Real =>
      x ^ (a - b - 1)) (Ioi X) := by
    rw [integrableOn_Ioi_rpow_iff hXPos]
    linarith
  have hRpow : IntegrableOn (fun x : Real =>
      x ^ (a - 1) * x ^ (-b)) (Ioi X) := by
    apply hRpowBase.congr_fun
    . intro x hx
      have hxPos : 0 < x := hXPos.trans hx
      change x ^ (a - b - 1) = x ^ (a - 1) * x ^ (-b)
      rw [<- Real.rpow_add hxPos]
      congr 1
      ring
    . exact measurableSet_Ioi
  unfold Q2k Q8
    Q1h
  have hDecomp :
      (fun x : Real => x ^ (a - 1) * (Qf x + x ^ (-b))) =
        (fun x : Real => x ^ (a - 1) * Qf x) +
          (fun x : Real => x ^ (a - 1) * x ^ (-b)) := by
    funext x
    dsimp
    ring
  rw [hDecomp]
  change integral (volume.restrict (Ioi X)) (fun x : Real =>
      x ^ (a - 1) * Qf x + x ^ (a - 1) * x ^ (-b)) =
    Q21 a - Q2z X a +
      Q10 X b a
  rw [integral_add hJX hRpow]
  rw [Q93 hXPos haB]
  rw [Q8i ha] at hJSplit
  linarith
variable [RS_prime.pntFact] in
theorem Q4f
    {X b a : Real} (hX : 3 <= X) (hb : 0 < b) (ha : a < 0) :
    IntegrableOn (fun x : Real =>
      x ^ (a - 1) * Q8 b x) (Ioi X) := by
  have hJ : IntegrableOn (fun x : Real =>
      x ^ (a - 1) * Qf x) (Ioi X) :=
    Q25 ha |>.mono_set
      (Ioi_subset_Ioi hX)
  have hXPos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hPowerBase : IntegrableOn (fun x : Real =>
      x ^ (a - b - 1)) (Ioi X) := by
    rw [integrableOn_Ioi_rpow_iff hXPos]
    linarith
  have hRpow : IntegrableOn (fun x : Real =>
      x ^ (a - 1) * x ^ (-b)) (Ioi X) := by
    apply hPowerBase.congr_fun
    . intro x hx
      have hxPos : 0 < x := hXPos.trans hx
      change x ^ (a - b - 1) = x ^ (a - 1) * x ^ (-b)
      rw [<- Real.rpow_add hxPos]
      congr 1
      ring
    . exact measurableSet_Ioi
  apply (hJ.add hRpow).congr_fun
  . intro x hx
    unfold Q8
    change x ^ (a - 1) * Qf x + x ^ (a - 1) * x ^ (-b) =
      x ^ (a - 1) * (Qf x + x ^ (-b))
    ring
  . exact measurableSet_Ioi
variable [RS_prime.pntFact] in
theorem Qa7
    {X : Real} (hX : 3 <= X) :
    AEMeasurable Qf (volume.restrict (Ioi X)) := by
  let q : Real -> Real := fun t : Real =>
    Q7 t * Qc t
  have hq : IntegrableOn q (Ioi (3 : Real)) := by
    simpa [q] using Q9r
  let q0 : Real -> Real := (Ioi (3 : Real)).indicator q
  have hq0 : Integrable q0 volume := by
    dsimp [q0]
    exact hq.integrable_indicator measurableSet_Ioi
  let tailPrimitive : Real -> Real := fun x : Real =>
    integral (volume.restrict (Ioi (3 : Real))) q -
      intervalIntegral q0 3 x volume
  have hContinuous : Continuous tailPrimitive := by
    dsimp [tailPrimitive]
    exact continuous_const.sub (hq0.continuous_primitive 3)
  have hEq : Filter.Eventually
      (fun x : Real => Qf x = tailPrimitive x)
      (ae (volume.restrict (Ioi X))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxThree : 3 <= x := hX.trans hx.le
    have hqx : IntegrableOn q (Ioi x) :=
      hq.mono_set (Ioi_subset_Ioi hxThree)
    have hSplit := intervalIntegral.integral_interval_add_Ioi hq hqx
    have hInterval : intervalIntegral q0 3 x volume =
        intervalIntegral q 3 x volume := by
      apply intervalIntegral.integral_congr_Ioo_of_le hxThree
      intro t ht
      simpa [q, ht.1]
    unfold Qf
    dsimp [tailPrimitive, q]
    rw [hInterval]
    linarith
  have hEqSymm : Filter.Eventually
      (fun x : Real => tailPrimitive x = Qf x)
      (ae (volume.restrict (Ioi X))) := by
    filter_upwards [hEq] with x hx
    exact hx.symm
  exact hContinuous.aemeasurable.congr hEqSymm
variable [RS_prime.pntFact] in
theorem Q3a
    {X b : Real} (hX : 3 <= X) :
    AEMeasurable (Qq b)
      (volume.restrict (Ioi X)) := by
  have hJ := Qa7 hX
  have hInv : AEMeasurable (fun x : Real => x ^ (-1 : Real))
      (volume.restrict (Ioi X)) :=
    measurable_id.aemeasurable.pow aemeasurable_const
  have hPower : AEMeasurable (fun x : Real => x ^ (-b))
      (volume.restrict (Ioi X)) :=
    measurable_id.aemeasurable.pow aemeasurable_const
  exact (hInv.mul (hJ.add hPower)).ennreal_ofReal
theorem Q9c
    {X b : Real} (hX : 3 <= X) :
    Filter.Eventually (fun x : Real => 0 <= Real.log x)
      (ae (Qe X b)) := by
  have hBase : Filter.Eventually (fun x : Real => 0 <= Real.log x)
      (ae (volume.restrict (Ioi X))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact Real.log_nonneg (le_trans (by norm_num) (hX.trans hx.le))
  exact (withDensity_absolutelyContinuous
    (volume.restrict (Ioi X)) (Qq b)).ae_le hBase
variable [RS_prime.pntFact] in
theorem Q4a
    {X b a : Real} (hX : 3 <= X)
    (hPos : forall x : Real, X < x ->
      0 <= Q8 b x) :
    mgf (fun x : Real => Real.log x)
        (Qe X b) a =
      Q2k X b a := by
  have hDensity := Q3a
    (X := X) (b := b) hX
  let measurableDensity : Real -> ENNReal :=
    hDensity.mk (Qq b)
  have hDensityEq : Filter.Eventually
      (fun x : Real => Qq b x =
        measurableDensity x)
      (ae (volume.restrict (Ioi X))) := hDensity.ae_eq_mk
  have hDensityTop : Filter.Eventually
      (fun x : Real => measurableDensity x < Top.top)
      (ae (volume.restrict (Ioi X))) := by
    filter_upwards [hDensityEq] with x hx
    rw [<- hx]
    exact ENNReal.ofReal_lt_top
  have hMeasureEq :
      (volume.restrict (Ioi X)).withDensity
          (Qq b) =
        (volume.restrict (Ioi X)).withDensity measurableDensity :=
    withDensity_congr_ae hDensityEq
  unfold mgf Qe
  rw [hMeasureEq, integral_withDensity_eq_integral_toReal_smul
    hDensity.measurable_mk hDensityTop]
  unfold Q2k
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hDensityEq] with x hx hdx
  have hxPos : 0 < x := lt_of_lt_of_le (by norm_num) (hX.trans hx.le)
  have hTail : 0 <= Q8 b x := hPos x hx
  have hWeighted : 0 <= x ^ (-1 : Real) *
      Q8 b x :=
    mul_nonneg (Real.rpow_nonneg hxPos.le _) hTail
  change (measurableDensity x).toReal * Real.exp (a * Real.log x) =
    x ^ (a - 1) * Q8 b x
  rw [<- hdx]
  unfold Qq
  rw [ENNReal.toReal_ofReal hWeighted]
  rw [Real.rpow_def_of_pos hxPos, Real.rpow_def_of_pos hxPos]
  calc
    Real.exp (Real.log x * -1) * Q8 b x *
        Real.exp (a * Real.log x) =
        (Real.exp (Real.log x * -1) *
          Real.exp (a * Real.log x)) *
            Q8 b x := by ring
    _ = Real.exp (Real.log x * -1 + a * Real.log x) *
        Q8 b x := by rw [Real.exp_add]
    _ = Real.exp (Real.log x * (a - 1)) *
        Q8 b x := by
      congr 2
      ring
variable [RS_prime.pntFact] in
theorem Q9b
    {X b a : Real} (hX : 3 <= X)
    (hPos : forall x : Real, X < x ->
      0 <= Q8 b x) :
    Membership.mem
        (integrableExpSet (fun x : Real => Real.log x)
          (Qe X b)) a <->
      IntegrableOn (fun x : Real =>
        x ^ (a - 1) * Q8 b x) (Ioi X) := by
  have hDensity := Q3a
    (X := X) (b := b) hX
  let measurableDensity : Real -> ENNReal :=
    hDensity.mk (Qq b)
  have hDensityEq : Filter.Eventually
      (fun x : Real => Qq b x =
        measurableDensity x)
      (ae (volume.restrict (Ioi X))) := hDensity.ae_eq_mk
  have hDensityTop : Filter.Eventually
      (fun x : Real => measurableDensity x < Top.top)
      (ae (volume.restrict (Ioi X))) := by
    filter_upwards [hDensityEq] with x hx
    rw [<- hx]
    exact ENNReal.ofReal_lt_top
  have hMeasureEq :
      (volume.restrict (Ioi X)).withDensity
          (Qq b) =
        (volume.restrict (Ioi X)).withDensity measurableDensity :=
    withDensity_congr_ae hDensityEq
  change Integrable (fun x : Real => Real.exp (a * Real.log x))
      (Qe X b) <->
    Integrable (fun x : Real =>
      x ^ (a - 1) * Q8 b x)
      (volume.restrict (Ioi X))
  unfold Qe
  rw [hMeasureEq, integrable_withDensity_iff
    hDensity.measurable_mk hDensityTop]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hDensityEq] with x hx hdx
  have hxPos : 0 < x := lt_of_lt_of_le (by norm_num) (hX.trans hx.le)
  have hTail : 0 <= Q8 b x := hPos x hx
  have hWeighted : 0 <= x ^ (-1 : Real) *
      Q8 b x :=
    mul_nonneg (Real.rpow_nonneg hxPos.le _) hTail
  change Real.exp (a * Real.log x) * (measurableDensity x).toReal =
    x ^ (a - 1) * Q8 b x
  rw [<- hdx]
  unfold Qq
  rw [ENNReal.toReal_ofReal hWeighted]
  rw [Real.rpow_def_of_pos hxPos, Real.rpow_def_of_pos hxPos]
  calc
    Real.exp (a * Real.log x) *
        (Real.exp (Real.log x * -1) *
          Q8 b x) =
        (Real.exp (a * Real.log x) *
          Real.exp (Real.log x * -1)) *
            Q8 b x := by ring
    _ = Real.exp (a * Real.log x + Real.log x * -1) *
        Q8 b x := by rw [Real.exp_add]
    _ = Real.exp (Real.log x * (a - 1)) *
        Q8 b x := by
      congr 2
      ring
variable [RS_prime.pntFact] in
theorem Q3f
    {X b sigma : Real} (hX : 3 <= X)
    (hPos : forall x : Real, X < x ->
      0 <= Q8 b x)
    (hBelow : forall a : Real, a < sigma ->
      IntegrableOn (fun x : Real =>
        x ^ (a - 1) * Q8 b x) (Ioi X)) :
    forall a : Real, a < sigma ->
      Membership.mem
        (interior (integrableExpSet (fun x : Real => Real.log x)
          (Qe X b))) a := by
  intro a ha
  rw [mem_interior_iff_mem_nhds]
  let eps : Real := (sigma - a) / 2
  have hEps : 0 < eps := by
    dsimp [eps]
    linarith
  apply mem_of_superset (Metric.ball_mem_nhds a hEps)
  intro y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have hySigma : y < sigma := by
    have hAbs := (abs_lt.mp hy).2
    dsimp [eps] at hAbs
    linarith
  exact (Q9b hX hPos).2
    (hBelow y hySigma)
end
end Robin1984
end
section
namespace Robin1984
open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
def Q1d : Real :=
  Classical.choose
    Q1o
theorem Q9l : 0 < Q1d :=
  (Classical.choose_spec
    Q1o).1
theorem Qaq
    {s : Complex}
    (hs : Membership.mem
      (Metric.ball (1 : Complex) Q1d) s) :
    AnalyticAt Complex Q1 s :=
  (Classical.choose_spec
    Q1o).2 s hs
def Q5 : Real :=
  min (Q1d / 16) (1 / 64)
theorem Qt : 0 < Q5 := by
  unfold Q5
  exact lt_min (div_pos Q9l (by norm_num))
    (by norm_num)
theorem Q8g :
    Q5 <= Q1d / 16 := by
  unfold Q5
  exact min_le_left _ _
theorem Q5w :
    Q5 <= 1 / 64 := by
  unfold Q5
  exact min_le_right _ _
theorem Q2p
    {u : Real} (hu : Membership.mem (Icc (0 : Real) 1) u) :
    AnalyticAt Complex Q1
      (((u + 1 : Real) : Complex)) := by
  by_cases huZero : u = 0
  case pos =>
    subst u
    simpa using Q24
  case neg =>
    apply Qj
    simp only [Complex.ofReal_re]
    have huPos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm huZero)
    linarith
theorem Q2j
    {u : Real} (hu : Membership.mem (Icc (0 : Real) 1) u)
    {z : Complex}
    (hz : norm z < 4 * Q5) :
    AnalyticAt Complex Q1
      (((u + 1 : Real) : Complex) - z) := by
  have hRadius := Q9l
  have hFourRadius :
      4 * Q5 <= Q1d / 4 := by
    calc
      4 * Q5 <=
          4 * (Q1d / 16) :=
        mul_le_mul_of_nonneg_left
          Q8g (by norm_num)
      _ = Q1d / 4 := by ring
  have hzRadius : norm z < Q1d / 4 :=
    hz.trans_le hFourRadius
  by_cases huSmall : u < Q1d / 2
  case pos =>
    apply Qaq
    rw [Metric.mem_ball, dist_eq_norm]
    have hDifference :
        (((u + 1 : Real) : Complex) - z) - (1 : Complex) =
          (u : Complex) - z := by
      push_cast
      ring
    rw [hDifference]
    calc
      norm ((u : Complex) - z) <= norm (u : Complex) + norm z :=
        norm_sub_le _ _
      _ = u + norm z := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
      _ < Q1d / 2 +
          Q1d / 4 := add_lt_add huSmall hzRadius
      _ < Q1d := by linarith
  case neg =>
    apply Qj
    have hzRe : z.re <= norm z := Complex.re_le_norm z
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
theorem Q8b
    {u : Real} (hu : Membership.mem (Icc (0 : Real) 1) u)
    {z : Complex}
    (hz : norm z < 4 * Q5) :
    AnalyticAt Complex (Q3 u) z := by
  let s : Complex := ((u + 1 : Real) : Complex)
  have hTailShift : AnalyticAt Complex
      Q1 (s - z) := by
    dsimp [s]
    exact Q2j
      hu hz
  have hAffine : AnalyticAt Complex (fun w : Complex => s - w) z :=
    analyticAt_const.sub analyticAt_id
  have hShift : AnalyticAt Complex (fun w : Complex =>
      Q1 (s - w)) z := by
    have hComp := hTailShift.comp_of_eq hAffine rfl
    apply hComp.congr
    exact Eventually.of_forall (fun _ => rfl)
  have hPowerDifferentiable : Differentiable Complex
      (fun w : Complex => (3 : Complex) ^ w) := by
    intro w
    exact DifferentiableAt.const_cpow differentiableAt_id
      (Or.inl (by norm_num))
  have hPower : AnalyticAt Complex
      (fun w : Complex => (3 : Complex) ^ w) z :=
    hPowerDifferentiable.analyticAt z
  have hTailBase : AnalyticAt Complex
      Q1 s := by
    dsimp [s]
    exact Q2p hu
  have hTailConst : AnalyticAt Complex (fun _ : Complex =>
      Q1 s) z := analyticAt_const
  unfold Q3
  change AnalyticAt Complex (fun w : Complex =>
    Q1 (s - w) -
      (3 : Complex) ^ w * Q1 s) z
  exact hShift.sub (hPower.mul hTailConst)
def Q1k : Set (Prod Real Complex) :=
  Set.prod (Icc (0 : Real) 1)
    (Metric.closedBall (0 : Complex) (3 * Q5))
theorem Q3u :
    ContinuousOn (fun p : Prod Real Complex =>
      Q3 p.1 p.2)
      Q1k := by
  intro p hp
  have hu : Membership.mem (Icc (0 : Real) 1) p.1 := hp.1
  have hzClosed : Membership.mem
      (Metric.closedBall (0 : Complex) (3 * Q5)) p.2 :=
    hp.2
  have hzNorm : norm p.2 <= 3 * Q5 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hzClosed
  have hzStrict : norm p.2 < 4 * Q5 := by
    have hRadius := Qt
    linarith
  let s0 : Prod Real Complex -> Complex := fun q =>
    (((q.1 + 1 : Real) : Complex))
  let s1 : Prod Real Complex -> Complex := fun q => s0 q - q.2
  have hs0Continuous : ContinuousAt s0 p := by
    dsimp [s0]
    fun_prop
  have hs1Continuous : ContinuousAt s1 p := by
    dsimp [s1]
    exact hs0Continuous.sub continuousAt_snd
  have hTailBase : ContinuousAt
      (fun q : Prod Real Complex =>
        Q1 (s0 q)) p := by
    exact
      (Q2p hu).continuousAt.comp_of_eq
        hs0Continuous rfl
  have hTailShift : ContinuousAt
      (fun q : Prod Real Complex =>
        Q1 (s1 q)) p := by
    exact
      (Q2j
        hu hzStrict).continuousAt.comp_of_eq hs1Continuous rfl
  have hPower : ContinuousAt
      (fun q : Prod Real Complex => (3 : Complex) ^ q.2) p := by
    exact continuousAt_snd.const_cpow (Or.inl (by norm_num))
  unfold Q3
  change ContinuousWithinAt (fun q : Prod Real Complex =>
    Q1 (s1 q) -
      (3 : Complex) ^ q.2 *
        Q1 (s0 q))
    Q1k p
  exact (hTailShift.sub (hPower.mul hTailBase)).continuousWithinAt
theorem Q9j :
    IsCompact Q1k := by
  unfold Q1k
  exact isCompact_Icc.prod (isCompact_closedBall _ _)
theorem Q76 :
    Exists fun C : Real =>
      forall u : Real,
        Membership.mem (Icc (0 : Real) 1) u ->
        forall z : Complex,
          Membership.mem
            (Metric.closedBall (0 : Complex)
              (3 * Q5)) z ->
          norm (Q3 u z) <= C := by
  let f : Prod Real Complex -> Real := fun p =>
    norm (Q3 p.1 p.2)
  have hf : ContinuousOn f Q1k := by
    dsimp [f]
    exact Q3u.norm
  have hBound : BddAbove (f '' Q1k) :=
    Q9j.bddAbove_image
      hf
  choose C hC using hBound
  refine Exists.intro C ?_
  intro u hu z hz
  have hMember : Membership.mem (f '' Q1k)
      (f (u, z)) := by
    apply mem_image_of_mem
    change And
      (Membership.mem (Icc (0 : Real) 1) u)
      (Membership.mem
        (Metric.closedBall (0 : Complex) (3 * Q5)) z)
    exact And.intro hu hz
  have hValue := hC hMember
  dsimp [f] at hValue
  exact hValue
def Q1z : Real :=
  max (Classical.choose Q76) 0
theorem Qa0 :
    0 <= Q1z := by
  unfold Q1z
  exact le_max_right _ _
theorem Q8x
    {u : Real} (hu : Membership.mem (Icc (0 : Real) 1) u)
    {z : Complex}
    (hz : Membership.mem
      (Metric.closedBall (0 : Complex)
        (3 * Q5)) z) :
    norm (Q3 u z) <=
      Q1z := by
  have hChosen :=
    (Classical.choose_spec Q76) u hu z hz
  exact hChosen.trans (le_max_left _ _)
theorem Q3e
    {u : Real} (hu : Membership.mem (Icc (0 : Real) 1) u) :
    DifferentiableOn Complex (Q3 u)
      (Metric.ball (0 : Complex) (3 * Q5)) := by
  intro z hz
  have hzNorm : norm z < 3 * Q5 := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hzFour : norm z < 4 * Q5 := by
    have hRadius := Qt
    linarith
  exact
    (Q8b hu hzFour).differentiableAt.differentiableWithinAt
theorem Q2c
    {u : Real} (hu : Membership.mem (Icc (0 : Real) 1) u)
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) (3 * Q5)) z) :
    norm (Q0 z u) <=
      2 * (Q1z /
        (3 * Q5)) := by
  let R : Real := 3 * Q5
  let M : Real := Q1z
  have hRPos : 0 < R := by
    dsimp [R]
    exact mul_pos (by norm_num) Qt
  have hMNonneg : 0 <= M := by
    dsimp [M]
    exact Qa0
  have hMaps : MapsTo (Q3 u)
      (Metric.ball (0 : Complex) R)
      (Metric.closedBall (Q3 u 0) M) := by
    intro w hw
    rw [Q1j]
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Q8x hu
    exact Metric.ball_subset_closedBall hw
  have hDslope := Complex.norm_dslope_le_div_of_mapsTo_ball
    (Q3e hu)
    hMaps hz
  have huOnePos : 0 < u + 1 := by linarith [hu.1]
  have huOneLe : u + 1 <= 2 := by linarith [hu.2]
  have hQuotientNonneg : 0 <= M / R := div_nonneg hMNonneg hRPos.le
  unfold Q0
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos huOnePos]
  calc
    (u + 1) * norm (dslope (Q3 u) 0 z) <=
        (u + 1) * (M / R) :=
      mul_le_mul_of_nonneg_left hDslope huOnePos.le
    _ <= 2 * (M / R) :=
      mul_le_mul_of_nonneg_right huOneLe hQuotientNonneg
    _ = 2 * (Q1z /
        (3 * Q5)) := by
      dsimp [M, R]
def Q1y : Real :=
  2 * (Q1z /
    (3 * Q5))
theorem Q1v
    {u : Real} (hu : Membership.mem (Ioc (0 : Real) 1) u) :
    DifferentiableOn Complex
      (fun z : Complex => Q0 z u)
      (Metric.ball (0 : Complex) (3 * Q5)) := by
  have huClosed : Membership.mem (Icc (0 : Real) 1) u :=
    And.intro hu.1.le hu.2
  intro z hz
  by_cases hzZero : z = 0
  case pos =>
    subst z
    exact (Q19
      hu.1).differentiableAt.differentiableWithinAt
  case neg =>
    have hNumeratorAt : DifferentiableAt Complex
        (Q3 u) z :=
      (Q3e
        huClosed z hz).differentiableAt
          (Metric.isOpen_ball.mem_nhds hz)
    have hDslopeAt : DifferentiableAt Complex
        (dslope (Q3 u) 0) z :=
      (differentiableAt_dslope_of_ne hzZero).2 hNumeratorAt
    unfold Q0
    exact (analyticAt_const.differentiableAt.mul hDslopeAt).differentiableWithinAt
theorem Q6j
    {u : Real} (hu : Membership.mem (Ioc (0 : Real) 1) u)
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) Q5) z) :
    norm (deriv (fun w : Complex =>
      Q0 w u) z) <=
      (2 * Q1y) /
        Q5 := by
  let f : Complex -> Complex := fun w : Complex =>
    Q0 w u
  let R : Real := Q5
  let M : Real := Q1y
  have hRPos : 0 < R := by
    dsimp [R]
    exact Qt
  have hSmallSubset : Metric.ball z R <=
      Metric.ball (0 : Complex) (3 * R) := by
    intro w hw
    rw [Metric.mem_ball] at hw hz
    rw [Metric.mem_ball]
    calc
      dist w 0 <= dist w z + dist z 0 := dist_triangle w z 0
      _ < R + R := add_lt_add hw hz
      _ < 3 * R := by linarith
  have hzLarge : Membership.mem
      (Metric.ball (0 : Complex) (3 * R)) z := by
    apply hSmallSubset
    exact Metric.mem_ball_self hRPos
  have hDiff : DifferentiableOn Complex f (Metric.ball z R) :=
    (Q1v hu).mono
      hSmallSubset
  have hMaps : MapsTo f (Metric.ball z R)
      (Metric.closedBall (f z) (2 * M)) := by
    intro w hw
    have hwLarge := hSmallSubset hw
    have hwBound : norm (f w) <= M := by
      dsimp [f, M, R] at hwLarge
      dsimp [f, M]
      simpa [Q1y] using
        Q2c
          (And.intro hu.1.le hu.2) hwLarge
    have hzBound : norm (f z) <= M := by
      dsimp [f, M, R] at hzLarge
      dsimp [f, M]
      simpa [Q1y] using
        Q2c
          (And.intro hu.1.le hu.2) hzLarge
    rw [Metric.mem_closedBall]
    calc
      dist (f w) (f z) <= norm (f w) + norm (f z) := by
        simpa [dist_eq_norm] using norm_sub_le (f w) (f z)
      _ <= M + M := add_le_add hwBound hzBound
      _ = 2 * M := by ring
  have hCauchy := Complex.norm_deriv_le_div_of_mapsTo_ball
    hDiff hMaps hRPos
  change norm (deriv f z) <= (2 * M) / R
  exact hCauchy
theorem Q3n
    {z : Complex}
    (hz : Membership.mem
      (Metric.closedBall (0 : Complex)
        (3 * Q5)) z) :
    ContinuousOn (fun u : Real => Q3 u z)
      (Icc (0 : Real) 1) := by
  intro u hu
  have hJoint :=
    Q3u (u, z)
      (And.intro hu hz)
  have hPair : ContinuousWithinAt (fun v : Real => (v, z))
      (Icc (0 : Real) 1) u :=
    (continuousAt_id.prodMk continuousAt_const).continuousWithinAt
  have hMaps : MapsTo (fun v : Real => (v, z))
      (Icc (0 : Real) 1) Q1k := by
    intro v hv
    exact And.intro hv hz
  have hComp := ContinuousWithinAt.comp
    (f := fun v : Real => (v, z))
    (g := fun p : Prod Real Complex =>
      Q3 p.1 p.2)
    hJoint hPair hMaps
  simpa [Function.comp_def] using hComp
theorem Q50
    {z : Complex}
    (hz : Membership.mem
      (Metric.closedBall (0 : Complex)
        (3 * Q5)) z)
    (hzZero : Not (z = 0)) :
    ContinuousOn (fun u : Real =>
      Q0 z u)
      (Icc (0 : Real) 1) := by
  have hZeroMem : Membership.mem
      (Metric.closedBall (0 : Complex)
        (3 * Q5)) (0 : Complex) := by
    rw [Metric.mem_closedBall, dist_self]
    exact (mul_pos (by norm_num) Qt).le
  have hNumeratorZ :=
    Q3n hz
  have hNumeratorZero :=
    Q3n hZeroMem
  have hU : Continuous (fun u : Real => ((u + 1 : Real) : Complex)) := by
    fun_prop
  have hInv : Continuous (fun _ : Real => Inv.inv (z - 0)) :=
    continuous_const
  have hEq : (fun u : Real => Q0 z u) =
      (fun u : Real => ((u + 1 : Real) : Complex) *
        Inv.inv (z - 0) *
          (Q3 u z -
            Q3 u 0)) := by
    funext u
    unfold Q0
    rw [dslope_of_ne _ hzZero]
    unfold slope
    simp only [smul_eq_mul, vsub_eq_sub]
    ring
  rw [hEq]
  exact (hU.continuousOn.mul hInv.continuousOn).mul
    (hNumeratorZ.sub hNumeratorZero)
theorem Q28
    {z : Complex}
    (hz : Membership.mem
      (Metric.closedBall (0 : Complex)
        (3 * Q5)) z)
    (hzZero : Not (z = 0)) :
    AEStronglyMeasurable (fun u : Real =>
      Q0 z u)
      (volume.restrict (Ioc (0 : Real) 1)) := by
  have hContinuous :=
    Q50
      hz hzZero
  have hSubset : Ioc (0 : Real) 1 <= Icc (0 : Real) 1 := by
    intro u hu
    exact And.intro hu.1.le hu.2
  exact (hContinuous.mono hSubset).aestronglyMeasurable measurableSet_Ioc
def Ql (n : Nat) : Complex :=
  (((Q5 / 2) *
    ((1 : Real) / ((n : Real) + 1)) : Real) : Complex)
theorem Q70 (n : Nat) :
    Not (Ql n = 0) := by
  unfold Ql
  apply Complex.ofReal_ne_zero.mpr
  exact mul_ne_zero
    (div_ne_zero (ne_of_gt Qt) (by norm_num))
    (div_ne_zero (by norm_num) (by positivity))
theorem Q6t (n : Nat) :
    norm (Ql n) < Q5 := by
  have hRadius := Qt
  have hRecipPos : 0 < (1 : Real) / ((n : Real) + 1) := by
    positivity
  have hRecipLe : (1 : Real) / ((n : Real) + 1) <= 1 := by
    apply (div_le_one (by positivity)).2
    norm_num
  unfold Ql
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos (div_pos hRadius (by norm_num)) hRecipPos)]
  calc
    Q5 / 2 * ((1 : Real) / ((n : Real) + 1)) <=
        Q5 / 2 * 1 :=
      mul_le_mul_of_nonneg_left hRecipLe
        (div_nonneg hRadius.le (by norm_num))
    _ < Q5 := by linarith
theorem Q56 :
    Tendsto Ql atTop (nhds (0 : Complex)) := by
  have hRecip : Tendsto
      (fun n : Nat => (1 : Real) / ((n : Real) + 1))
      atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hScaled : Tendsto
      (fun n : Nat => (Q5 / 2) *
        ((1 : Real) / ((n : Real) + 1)))
      atTop (nhds ((Q5 / 2) * 0)) :=
    tendsto_const_nhds.mul hRecip
  have hCast := Complex.continuous_ofReal.continuousAt.tendsto.comp hScaled
  have hFunctions :
      Function.comp Complex.ofReal (fun n : Nat =>
        (Q5 / 2) *
          ((1 : Real) / ((n : Real) + 1))) =
        Ql := by
    funext n
    rfl
  have hTarget : Tendsto
      (Function.comp Complex.ofReal (fun n : Nat =>
        (Q5 / 2) *
          ((1 : Real) / ((n : Real) + 1))))
      atTop (nhds (0 : Complex)) := by
    simpa using hCast
  rw [hFunctions] at hTarget
  exact hTarget
theorem Q4b :
    AEStronglyMeasurable (fun u : Real =>
      Q0 0 u)
      (volume.restrict (Ioc (0 : Real) 1)) := by
  have hZMem : forall n : Nat,
      Membership.mem
        (Metric.closedBall (0 : Complex)
          (3 * Q5))
        (Ql n) := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    have hStep := Q6t n
    have hRadius := Qt
    linarith
  have hMeas : forall n : Nat, AEMeasurable
      (fun u : Real => Q0
        (Ql n) u)
      (volume.restrict (Ioc (0 : Real) 1)) := by
    intro n
    exact
      (Q28
        (hZMem n) (Q70 n)).aemeasurable
  have hTendsto : Filter.Eventually
      (fun u : Real => Tendsto
        (fun n : Nat => Q0
          (Ql n) u)
        atTop (nhds (Q0 0 u)))
      (ae (volume.restrict (Ioc (0 : Real) 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (Q19
      hu.1).continuousAt.tendsto.comp
        Q56
  exact
    (aemeasurable_of_tendsto_metrizable_ae' hMeas hTendsto).aestronglyMeasurable
theorem Q18
    {z : Complex}
    (hz : Membership.mem
      (Metric.closedBall (0 : Complex)
        (3 * Q5)) z) :
    AEStronglyMeasurable (fun u : Real =>
      Q0 z u)
      (volume.restrict (Ioc (0 : Real) 1)) := by
  by_cases hzZero : z = 0
  case pos =>
    subst z
    exact Q4b
  case neg =>
    exact
      Q28
        hz hzZero
theorem Q36
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) (3 * Q5)) z) :
    IntegrableOn (fun u : Real =>
      Q0 z u) (Ioc (0 : Real) 1) := by
  have hMajorant : IntegrableOn
      (fun _ : Real => Q1y)
      (Ioc (0 : Real) 1) := integrableOn_const measure_Ioc_lt_top.ne
  apply Integrable.mono' hMajorant
    (Q18
      (Metric.ball_subset_closedBall hz))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  simpa [Q1y] using
    Q2c
      (And.intro hu.1.le hu.2) hz
def Q3b : Real :=
  (2 * Q1y) /
    Q5
theorem Q8m :
    IntegrableOn (fun _ : Real => Q3b)
      (Ioc (0 : Real) 1) :=
  integrableOn_const measure_Ioc_lt_top.ne
theorem Q49
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) Q5) z) :
    AEStronglyMeasurable (fun u : Real =>
      deriv (fun w : Complex =>
        Q0 w u) z)
      (volume.restrict (Ioc (0 : Real) 1)) := by
  let slopeSeq : Nat -> Real -> Complex := fun n : Nat => fun u : Real =>
    slope (fun w : Complex => Q0 w u)
      z (z + Ql n)
  have hzNorm : norm z < Q5 := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hzLarge : Membership.mem
      (Metric.closedBall (0 : Complex)
        (3 * Q5)) z := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hRadius := Qt
    linarith
  have hShiftLarge : forall n : Nat,
      Membership.mem
        (Metric.closedBall (0 : Complex)
          (3 * Q5))
        (z + Ql n) := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (calc
        norm (z + Ql n) <=
            norm z + norm (Ql n) := norm_add_le _ _
        _ < Q5 + Q5 :=
          add_lt_add hzNorm (Q6t n)
        _ < 3 * Q5 := by
          linarith [Qt]).le
  have hMeas : forall n : Nat, AEMeasurable (slopeSeq n)
      (volume.restrict (Ioc (0 : Real) 1)) := by
    intro n
    have hShift :=
      Q18
        (hShiftLarge n)
    have hBase :=
      Q18
        hzLarge
    have hEq : slopeSeq n = fun u : Real =>
        Inv.inv ((z + Ql n) - z) *
          (Q0
              (z + Ql n) u -
            Q0 z u) := by
      funext u
      dsimp [slopeSeq]
      unfold slope
      simp only [smul_eq_mul, vsub_eq_sub]
    rw [hEq]
    exact ((hShift.sub hBase).const_mul
      (Inv.inv ((z + Ql n) - z))).aemeasurable
  have hStepWithin : Tendsto Ql atTop
      (nhdsWithin (0 : Complex) (Set.compl {(0 : Complex)})) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact And.intro Q56
      (Eventually.of_forall (fun n : Nat =>
        Set.mem_compl_singleton_iff.mpr
          (Q70 n)))
  have hTendsto : Filter.Eventually
      (fun u : Real => Tendsto (fun n : Nat => slopeSeq n u) atTop
        (nhds (deriv (fun w : Complex =>
          Q0 w u) z)))
      (ae (volume.restrict (Ioc (0 : Real) 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hzLargeBall : Membership.mem
        (Metric.ball (0 : Complex)
          (3 * Q5)) z := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [Qt]
    have hDiffAt : DifferentiableAt Complex
        (fun w : Complex => Q0 w u) z :=
      (Q1v
        hu z hzLargeBall).differentiableAt
          (Metric.isOpen_ball.mem_nhds hzLargeBall)
    have hSlope := hDiffAt.hasDerivAt.tendsto_slope_zero.comp hStepWithin
    change Tendsto (fun n : Nat =>
      Inv.inv (Ql n) *
        (Q0
            (z + Ql n) u -
          Q0 z u))
      atTop (nhds (deriv (fun w : Complex =>
        Q0 w u) z)) at hSlope
    dsimp [slopeSeq]
    unfold slope
    simp only [smul_eq_mul, vsub_eq_sub, add_sub_cancel_left]
    exact hSlope
  exact
    (aemeasurable_of_tendsto_metrizable_ae' hMeas hTendsto).aestronglyMeasurable
def Qa (z : Complex) : Complex :=
  integral (volume.restrict (Ioc (0 : Real) 1))
    (Q0 z)
theorem Q68
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) Q5) z) :
    HasDerivAt Qa
      (integral (volume.restrict (Ioc (0 : Real) 1)) (fun u : Real =>
        deriv (fun w : Complex =>
          Q0 w u) z)) z := by
  let s : Set Complex :=
    Metric.ball (0 : Complex) Q5
  let F : Complex -> Real -> Complex := fun w : Complex => fun u : Real =>
    Q0 w u
  let F' : Complex -> Real -> Complex := fun w : Complex => fun u : Real =>
    deriv (fun v : Complex => Q0 v u) w
  have hsNhd : Membership.mem (nhds z) s := by
    dsimp [s]
    exact Metric.isOpen_ball.mem_nhds hz
  have hFMeas : Filter.Eventually
      (fun w : Complex => AEStronglyMeasurable (F w)
        (volume.restrict (Ioc (0 : Real) 1))) (nhds z) := by
    filter_upwards [hsNhd] with w hw
    have hwLarge : Membership.mem
        (Metric.closedBall (0 : Complex)
          (3 * Q5)) w := by
      dsimp [s] at hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [Qt]
    exact Q18
      hwLarge
  have hzLarge : Membership.mem
      (Metric.ball (0 : Complex)
        (3 * Q5)) z := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    linarith [Qt]
  have hFInt : Integrable (F z)
      (volume.restrict (Ioc (0 : Real) 1)) := by
    exact Q36 hzLarge
  have hF'Meas : AEStronglyMeasurable (F' z)
      (volume.restrict (Ioc (0 : Real) 1)) := by
    exact Q49
      hz
  have hBound : Filter.Eventually
      (fun u : Real => forall w : Complex, Membership.mem s w ->
        norm (F' w u) <= Q3b)
      (ae (volume.restrict (Ioc (0 : Real) 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    intro w hw
    dsimp [F', s] at hw
    dsimp [F']
    unfold Q3b
    exact Q6j hu hw
  have hDiff : Filter.Eventually
      (fun u : Real => forall w : Complex, Membership.mem s w ->
        HasDerivAt (fun v : Complex => F v u) (F' w u) w)
      (ae (volume.restrict (Ioc (0 : Real) 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    intro w hw
    have hwLarge : Membership.mem
        (Metric.ball (0 : Complex)
          (3 * Q5)) w := by
      dsimp [s] at hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [Metric.mem_ball, dist_zero_right]
      linarith [Qt]
    have hAt : DifferentiableAt Complex
        (fun v : Complex => Q0 v u) w :=
      (Q1v
        hu w hwLarge).differentiableAt
          (Metric.isOpen_ball.mem_nhds hwLarge)
    dsimp [F, F']
    exact hAt.hasDerivAt
  have hMain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F')
    (bound := fun _ : Real => Q3b)
    hsNhd hFMeas hFInt hF'Meas hBound
    Q8m hDiff
  unfold Qa
  simpa [F, F'] using hMain.2
theorem Q4w :
    DifferentiableOn Complex Qa
      (Metric.ball (0 : Complex) Q5) := by
  intro z hz
  exact
    (Q68
      hz).differentiableAt.differentiableWithinAt
theorem Q58
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) Q5) z) :
    Qd z =
      Qa z +
        Q9 z := by
  have hzNorm : norm z < Q5 := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hzCompact : Membership.mem
      (Metric.ball (0 : Complex)
        (3 * Q5)) z := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [Qt]
  have hzLarge : Membership.mem
      (Metric.ball (0 : Complex) (1 / 8 : Real)) z := by
    rw [Metric.mem_ball, dist_zero_right]
    have hRadiusBound := Q5w
    linarith
  have hCompactInt :=
    Q36 hzCompact
  have hLargeInt :=
    Q3d hzLarge
  unfold Qd
    Qa
    Q9
  rw [<- Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : Real) <= 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
  . exact hCompactInt
  . exact hLargeInt
theorem Q3y :
    DifferentiableOn Complex Qd
      (Metric.ball (0 : Complex) Q5) := by
  have hLargeSubset : Metric.ball (0 : Complex) Q5 <=
      Metric.ball (0 : Complex) (1 / 8 : Real) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    have hRadiusBound := Q5w
    linarith
  have hSum : DifferentiableOn Complex
      (fun z : Complex =>
        Qa z +
          Q9 z)
      (Metric.ball (0 : Complex) Q5) :=
    Q4w.add
      (Q52.mono
        hLargeSubset)
  exact hSum.congr (fun z hz =>
    Q58 hz)
theorem Q6g :
    AnalyticAt Complex Qd 0 := by
  apply
    Q3y.analyticAt
  exact Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self Qt)
def Qr (X : Real) (s : Complex) : Complex :=
  integral (volume.restrict (Ioc (3 : Real) X)) (fun x : Real =>
    (x : Complex) ^ (s - 1) * (Qf x : Complex))
variable [RS_prime.pntFact] in
theorem Q8l
    {X : Real} (hX : 3 <= X) (s0 : Complex) :
    DifferentiableAt Complex (Qr X) s0 := by
  let F : Complex -> Real -> Complex := fun s x =>
    (x : Complex) ^ (s - 1) * (Qf x : Complex)
  let F' : Complex -> Real -> Complex := fun s x =>
    ((Real.log x : Real) : Complex) * F s x
  let base : Real -> Complex := fun x =>
    (x : Complex) ^ (-3 : Complex) * (Qf x : Complex)
  let ratio : Complex -> Real -> Complex := fun s x =>
    (x : Complex) ^ (s + 2)
  let majorant : Real -> Real := fun x =>
    norm (base x) * X ^ (abs s0.re + 4)
  have hRealBase : IntegrableOn (fun x : Real =>
      x ^ (-3 : Real) * Qf x) (Ioc (3 : Real) X) := by
    have h := Q25
      (a := (-2 : Real)) (by norm_num)
    have hRestricted := h.mono_set
      (show Ioc (3 : Real) X <= Ioi 3 from Ioc_subset_Ioi_self)
    apply hRestricted.congr_fun
    . intro x hx
      congr 2
      norm_num
    . exact measurableSet_Ioc
  have hCastBase : IntegrableOn (fun x : Real =>
      ((x ^ (-3 : Real) * Qf x : Real) : Complex))
      (Ioc (3 : Real) X) :=
    Complex.ofRealCLM.integrable_comp hRealBase
  have hBaseIntegrable : Integrable base
      (volume.restrict (Ioc (3 : Real) X)) := by
    apply hCastBase.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hxPos : 0 < x := lt_trans (by norm_num) hx.1
    dsimp [base]
    rw [show (-3 : Complex) = ((-3 : Real) : Complex) by norm_num,
      <- Complex.ofReal_cpow hxPos.le]
    push_cast
    rfl
  have hXPos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hMajorantIntegrable : Integrable majorant
      (volume.restrict (Ioc (3 : Real) X)) := by
    have h := hBaseIntegrable.norm.const_mul
      (X ^ (abs s0.re + 4))
    simpa [majorant, mul_comm] using h
  have hMeasurable : forall s : Complex, AEStronglyMeasurable (F s)
      (volume.restrict (Ioc (3 : Real) X)) := by
    intro s
    have hRatioContinuous : ContinuousOn (ratio s) (Ioc (3 : Real) X) := by
      apply continuousOn_of_forall_continuousAt
      intro x hx
      dsimp [ratio]
      have hxPos : 0 < x := lt_trans (by norm_num) hx.1
      exact (continuousAt_cpow_const
        (Complex.ofReal_mem_slitPlane.2 hxPos)).comp
          Complex.continuous_ofReal.continuousAt
    have hProduct := hBaseIntegrable.aestronglyMeasurable.mul
      (hRatioContinuous.aestronglyMeasurable measurableSet_Ioc)
    apply hProduct.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hxPos : 0 < x := lt_trans (by norm_num) hx.1
    have hxZero : Not ((x : Complex) = 0) :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt hxPos)
    have hPower : (x : Complex) ^ (-3 : Complex) *
        (x : Complex) ^ (s + 2) = (x : Complex) ^ (s - 1) := by
      rw [<- Complex.cpow_add _ _ hxZero]
      congr 1
      ring
    dsimp [F, base, ratio]
    calc
      (x : Complex) ^ (-3 : Complex) * (Qf x : Complex) *
          (x : Complex) ^ (s + 2) =
          ((x : Complex) ^ (-3 : Complex) *
            (x : Complex) ^ (s + 2)) * (Qf x : Complex) := by ring
      _ = (x : Complex) ^ (s - 1) * (Qf x : Complex) := by
        rw [hPower]
  have hBound : forall s : Complex, dist s s0 < 1 ->
      forall x : Real, 3 < x -> x <= X ->
        norm (F s x) <= majorant x := by
    intro s hs x hxThree hxX
    have hDist : norm (s - s0) < 1 := by
      simpa [dist_eq_norm] using hs
    have hReAbs : abs (s.re - s0.re) <= norm (s - s0) := by
      simpa using Complex.abs_re_le_norm (s - s0)
    have hReUpper : s.re < s0.re + 1 := by
      have hAbsLt : abs (s.re - s0.re) < 1 := lt_of_le_of_lt hReAbs hDist
      linarith [(abs_lt.mp hAbsLt).2]
    have hxPos : 0 < x := lt_trans (by norm_num) hxThree
    have hxOne : 1 <= x := by linarith
    have hExponent : s.re + 2 <= abs s0.re + 4 := by
      have hPosPart : s0.re <= abs s0.re := le_abs_self s0.re
      linarith
    have hExponentNonneg : 0 <= abs s0.re + 4 := by positivity
    have hRatioBound : norm (ratio s x) <=
        X ^ (abs s0.re + 4) := by
      dsimp [ratio]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxPos]
      calc
        x ^ (s.re + 2) <= x ^ (abs s0.re + 4) :=
          Real.rpow_le_rpow_of_exponent_le hxOne hExponent
        _ <= X ^ (abs s0.re + 4) :=
          Real.rpow_le_rpow hxPos.le hxX hExponentNonneg
    have hxZero : Not ((x : Complex) = 0) :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt hxPos)
    have hFactor : F s x = base x * ratio s x := by
      have hPower : (x : Complex) ^ (-3 : Complex) *
          (x : Complex) ^ (s + 2) = (x : Complex) ^ (s - 1) := by
        rw [<- Complex.cpow_add _ _ hxZero]
        congr 1
        ring
      dsimp [F, base, ratio]
      calc
        (x : Complex) ^ (s - 1) * (Qf x : Complex) =
            ((x : Complex) ^ (-3 : Complex) *
              (x : Complex) ^ (s + 2)) * (Qf x : Complex) := by
          rw [hPower]
        _ = ((x : Complex) ^ (-3 : Complex) *
            (Qf x : Complex)) * (x : Complex) ^ (s + 2) := by ring
    rw [hFactor, norm_mul]
    dsimp [majorant]
    exact mul_le_mul_of_nonneg_left hRatioBound (norm_nonneg (base x))
  have hFIntegrable : Integrable (F s0)
      (volume.restrict (Ioc (3 : Real) X)) := by
    apply Integrable.mono hMajorantIntegrable (hMeasurable s0)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hMajorantNonneg : 0 <= majorant x := by
      dsimp [majorant]
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hMajorantNonneg]
    exact hBound s0 (by simp [dist_self]) x hx.1 hx.2
  have hDerivativeMeasurable : AEStronglyMeasurable (F' s0)
      (volume.restrict (Ioc (3 : Real) X)) := by
    have hRealLogOn : ContinuousOn (fun x : Real => Real.log x)
        (Ioc (3 : Real) X) := by
      apply Real.continuousOn_log.mono
      intro x hx
      exact Set.mem_compl_singleton_iff.mpr
        (ne_of_gt (lt_trans (by norm_num) hx.1))
    have hRealLog : AEStronglyMeasurable (fun x : Real => Real.log x)
        (volume.restrict (Ioc (3 : Real) X)) :=
      hRealLogOn.aestronglyMeasurable measurableSet_Ioc
    have hLog : AEStronglyMeasurable
        (fun x : Real => ((Real.log x : Real) : Complex))
        (volume.restrict (Ioc (3 : Real) X)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hRealLog
    exact hLog.mul (hMeasurable s0)
  have hDerivativeBound : Filter.Eventually
      (fun x : Real => forall s : Complex, Membership.mem (Metric.ball s0 1) s ->
        norm (F' s x) <= X * majorant x)
      (ae (volume.restrict (Ioc (3 : Real) X))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    intro s hs
    have hxPos : 0 < x := lt_trans (by norm_num) hx.1
    have hxOne : 1 <= x := by linarith [hx.1]
    have hLogNonneg : 0 <= Real.log x := Real.log_nonneg hxOne
    have hLogBound : Real.log x <= X := by
      have hLogSub := Real.log_le_sub_one_of_pos hxPos
      linarith [hx.2]
    have hFBound : norm (F s x) <= majorant x :=
      hBound s (by simpa [Metric.mem_ball] using hs) x hx.1 hx.2
    dsimp [F']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hLogNonneg]
    exact mul_le_mul hLogBound hFBound (norm_nonneg _) hXPos.le
  have hDerivativeIntegrable : Integrable (fun x : Real => X * majorant x)
      (volume.restrict (Ioc (3 : Real) X)) :=
    hMajorantIntegrable.const_mul X
  have hDerivative : Filter.Eventually
      (fun x : Real => forall s : Complex, Membership.mem (Metric.ball s0 1) s ->
        HasDerivAt (fun z : Complex => F z x) (F' s x) s)
      (ae (volume.restrict (Ioc (3 : Real) X))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    intro s hs
    have hxPos : 0 < x := lt_trans (by norm_num) hx.1
    have hxZero : Not ((x : Complex) = 0) :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt hxPos)
    have hExponent : HasDerivAt (fun z : Complex => z - 1) 1 s :=
      (hasDerivAt_id' s).sub_const 1
    have hPower := hExponent.const_cpow (Or.inl hxZero)
    have hProduct := hPower.mul_const (Qf x : Complex)
    dsimp [F, F']
    apply hProduct.congr_deriv
    rw [Complex.ofReal_log hxPos.le]
    ring
  unfold Qr
  have hMain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s0 zero_lt_one)
    (Eventually.of_forall hMeasurable) hFIntegrable
    hDerivativeMeasurable hDerivativeBound hDerivativeIntegrable hDerivative
  exact hMain.2.differentiableAt
variable [RS_prime.pntFact] in
theorem Q2f
    {X : Real} (hX : 3 <= X) (s0 : Complex) :
    AnalyticAt Complex (Qr X) s0 := by
  have hDifferentiable : Differentiable Complex
      (Qr X) := by
    intro s
    exact Q8l hX s
  exact hDifferentiable.analyticAt s0
theorem Q23
    {f : Complex -> Complex} {a : Real}
    (hf : AnalyticAt Complex f (a : Complex)) :
    AnalyticAt Real (fun x : Real => Complex.re (f (x : Complex))) a := by
  have hRestricted : AnalyticAt Real f (a : Complex) :=
    hf.restrictScalars
  have hInput : AnalyticAt Real
      (Function.comp f Complex.ofRealCLM) a :=
    hRestricted.compContinuousLinearMap
  change AnalyticAt Real
    (Function.comp Complex.reCLM
      (Function.comp f Complex.ofRealCLM)) a
  choose p hp using hInput
  choose r hr using hp
  refine Exists.intro (Complex.reCLM.compFormalMultilinearSeries p) ?_
  exact Exists.intro r (Complex.reCLM.comp_hasFPowerSeriesOnBall hr)
theorem Q73 :
    AnalyticAt Real Q14 0 := by
  unfold Q14
  exact Q23
    Q6g
def Qi
    (X b a : Real) : Real :=
  Q14 a -
    Complex.re (Qr X (a : Complex)) +
      Q10 X b a
variable [RS_prime.pntFact] in
theorem Q59
    {X b : Real} (hX : 3 <= X) (hb : 0 < b) :
    AnalyticAt Real (Qi X b) 0 := by
  have hStartup : AnalyticAt Real
      (fun a : Real =>
        Complex.re (Qr X (a : Complex))) 0 :=
    Q23
      (Q2f hX 0)
  have hRpow := Q48
    (X := X) (b := b) (sigma := (0 : Real))
    (lt_of_lt_of_le (by norm_num) hX) hb
  unfold Qi
  exact Q73.sub
    hStartup |>.add hRpow
variable [RS_prime.pntFact] in
theorem Q8h
    {X a : Real} (hX : 3 <= X) (ha : a < 0) :
    Complex.re (Qr X (a : Complex)) =
      Q2z X a := by
  have hReal : IntegrableOn (fun x : Real =>
      x ^ (a - 1) * Qf x) (Ioc (3 : Real) X) :=
    (Q25 ha).mono_set
      Ioc_subset_Ioi_self
  have hCast : IntegrableOn (fun x : Real =>
      ((x ^ (a - 1) * Qf x : Real) : Complex))
      (Ioc (3 : Real) X) :=
    Complex.ofRealCLM.integrable_comp hReal
  have hComplex : IntegrableOn (fun x : Real =>
      (x : Complex) ^ ((a : Complex) - 1) * (Qf x : Complex))
      (Ioc (3 : Real) X) := by
    apply hCast.congr_fun
    . intro x hx
      have hxPos : 0 < x := lt_trans (by norm_num) hx.1
      change ((x ^ (a - 1) * Qf x : Real) : Complex) =
        (x : Complex) ^ ((a : Complex) - 1) * (Qf x : Complex)
      rw [show (a : Complex) - 1 = ((a - 1 : Real) : Complex) by
        push_cast
        rfl]
      rw [<- Complex.ofReal_cpow hxPos.le (a - 1)]
      push_cast
      rfl
    . exact measurableSet_Ioc
  have hRe := integral_re hComplex
  unfold Qr Q2z
  calc
    Complex.re (integral (volume.restrict (Ioc (3 : Real) X))
        (fun x : Real =>
          (x : Complex) ^ ((a : Complex) - 1) * (Qf x : Complex))) =
        integral (volume.restrict (Ioc (3 : Real) X)) (fun x : Real =>
          Complex.re ((x : Complex) ^ ((a : Complex) - 1) *
            (Qf x : Complex))) := hRe.symm
    _ = integral (volume.restrict (Ioc (3 : Real) X)) (fun x : Real =>
          x ^ (a - 1) * Qf x) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      have hxPos : 0 < x := lt_trans (by norm_num) hx.1
      rw [show (a : Complex) - 1 = ((a - 1 : Real) : Complex) by
        push_cast
        rfl]
      have hPoint :
          (x : Complex) ^ ((a - 1 : Real) : Complex) *
              (Qf x : Complex) =
            ((x ^ (a - 1) * Qf x : Real) : Complex) := by
        calc
          (x : Complex) ^ ((a - 1 : Real) : Complex) *
                (Qf x : Complex) =
              ((x ^ (a - 1) : Real) : Complex) *
                (Qf x : Complex) := by
            congr 1
            exact (Complex.ofReal_cpow hxPos.le (a - 1)).symm
          _ = ((x ^ (a - 1) * Qf x : Real) : Complex) := by
            push_cast
            rfl
      change Complex.re
          ((x : Complex) ^ ((a - 1 : Real) : Complex) *
            (Qf x : Complex)) =
        x ^ (a - 1) * Qf x
      rw [hPoint]
      simp
variable [RS_prime.pntFact] in
theorem Q2x
    {X b a : Real} (hX : 3 <= X) (ha : a < 0) :
    Qi X b a =
      Q1h X b a := by
  unfold Qi
    Q1h
  rw [Q8s ha,
    Q8h hX ha]
end
end Robin1984
end
section
namespace Robin1984
open Filter MeasureTheory Set
noncomputable section
alias riemannZeta_real_ne_zero_of_mem_Ioo_zero_one :=
  RiemannZeta.Qam
alias nicolasZetaPoleFactor_ne_zero_of_pos_real :=
  RiemannZeta.Qau
theorem Q31
    {s : Real} (hs : 0 < s) :
    AnalyticAt Complex Q1 (s : Complex) := by
  by_cases hsOne : s = 1
  case pos =>
    subst s
    exact Q24
  case neg =>
    have hsZero : Not ((s : Complex) = 0) :=
      Complex.ofReal_ne_zero.mpr hs.ne'
    have hFactor := nicolasZetaPoleFactor_ne_zero_of_pos_real hs
    unfold Q1
    exact (Q2u hsZero hFactor).sub
      (Q2b (s : Complex))
theorem Q7v
    {u : Real} (hu : 1 < u) {z : Complex}
    (hz : Membership.mem (Metric.closedBall (0 : Complex) (3 / 4 : Real)) z) :
    norm (Q3 u z) <=
      5 * (Real.log 4 + 5) *
        (3 : Real) ^ (-u + (3 / 4 : Real)) := by
  have hzNorm : norm z <= (3 / 4 : Real) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hzRe : z.re <= (3 / 4 : Real) :=
    (Complex.re_le_norm z).trans hzNorm
  let s0 : Complex := ((u + 1 : Real) : Complex)
  let s1 : Complex := s0 - z
  have hs0 : 1 < s0.re := by
    dsimp [s0]
    linarith
  have hs1 : 1 < s1.re := by
    dsimp [s1, s0]
    linarith
  have hDen1 : (1 / 4 : Real) < s1.re - 1 := by
    dsimp [s1, s0]
    linarith
  have hShiftRaw := Q15 hs1
  have hShiftNumerator : (3 : Real) ^ (1 - s1.re) <=
      (3 : Real) ^ (-u + (3 / 4 : Real)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    dsimp [s1, s0]
    linarith
  have hShiftPowerNonneg : 0 <= (3 : Real) ^ (1 - s1.re) :=
    Real.rpow_nonneg (by norm_num) _
  have hShiftFraction : (3 : Real) ^ (1 - s1.re) / (s1.re - 1) <=
      4 * (3 : Real) ^ (-u + (3 / 4 : Real)) := by
    calc
      (3 : Real) ^ (1 - s1.re) / (s1.re - 1) <=
          (3 : Real) ^ (1 - s1.re) / (1 / 4 : Real) :=
        div_le_div_of_nonneg_left hShiftPowerNonneg (by norm_num) hDen1.le
      _ = 4 * (3 : Real) ^ (1 - s1.re) := by ring
      _ <= 4 * (3 : Real) ^ (-u + (3 / 4 : Real)) :=
        mul_le_mul_of_nonneg_left hShiftNumerator (by norm_num)
  have hShift : norm (Q1 s1) <=
      4 * (Real.log 4 + 5) *
        (3 : Real) ^ (-u + (3 / 4 : Real)) := by
    calc
      norm (Q1 s1) <=
          (Real.log 4 + 5) *
            ((3 : Real) ^ (1 - s1.re) / (s1.re - 1)) := hShiftRaw
      _ <= (Real.log 4 + 5) *
          (4 * (3 : Real) ^ (-u + (3 / 4 : Real))) :=
        mul_le_mul_of_nonneg_left hShiftFraction (by positivity)
      _ = 4 * (Real.log 4 + 5) *
          (3 : Real) ^ (-u + (3 / 4 : Real)) := by ring
  have hBaseRaw := Q15 hs0
  have hBase : norm (Q1 s0) <=
      (Real.log 4 + 5) * (3 : Real) ^ (-u) := by
    have huPos : 0 < u := lt_trans zero_lt_one hu
    have hPowNonneg : 0 <= (3 : Real) ^ (-u) :=
      Real.rpow_nonneg (by norm_num) _
    have hS0Exponent : 1 - s0.re = -u := by
      dsimp [s0]
      ring
    have hS0Denominator : s0.re - 1 = u := by
      dsimp [s0]
      ring
    rw [hS0Exponent, hS0Denominator] at hBaseRaw
    calc
      norm (Q1 s0) <=
          (Real.log 4 + 5) * ((3 : Real) ^ (-u) / u) := hBaseRaw
      _ <= (Real.log 4 + 5) * ((3 : Real) ^ (-u) / 1) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hPowNonneg zero_lt_one hu.le)
          (by positivity)
      _ = (Real.log 4 + 5) * (3 : Real) ^ (-u) := by ring
  have hPowerNorm : norm ((3 : Complex) ^ z) =
      (3 : Real) ^ z.re := by
    change norm (((3 : Real) : Complex) ^ z) =
      (3 : Real) ^ z.re
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  have hPowerProduct : norm ((3 : Complex) ^ z *
      Q1 s0) <=
      (Real.log 4 + 5) *
        (3 : Real) ^ (-u + (3 / 4 : Real)) := by
    rw [norm_mul, hPowerNorm]
    calc
      (3 : Real) ^ z.re *
          norm (Q1 s0) <=
          (3 : Real) ^ z.re *
            ((Real.log 4 + 5) * (3 : Real) ^ (-u)) :=
        mul_le_mul_of_nonneg_left hBase
          (Real.rpow_nonneg (by norm_num) _)
      _ = (Real.log 4 + 5) *
          ((3 : Real) ^ z.re * (3 : Real) ^ (-u)) := by ring
      _ = (Real.log 4 + 5) * (3 : Real) ^ (z.re + (-u)) := by
        rw [Real.rpow_add (by norm_num : (0 : Real) < 3)]
      _ = (Real.log 4 + 5) * (3 : Real) ^ (z.re - u) := by
        congr 2
      _ <= (Real.log 4 + 5) *
          (3 : Real) ^ (-u + (3 / 4 : Real)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith
  unfold Q3
  change norm (Q1 s1 -
      (3 : Complex) ^ z * Q1 s0) <= _
  calc
    norm (Q1 s1 -
        (3 : Complex) ^ z * Q1 s0) <=
        norm (Q1 s1) +
          norm ((3 : Complex) ^ z *
            Q1 s0) := norm_sub_le _ _
    _ <= 4 * (Real.log 4 + 5) *
          (3 : Real) ^ (-u + (3 / 4 : Real)) +
        (Real.log 4 + 5) *
          (3 : Real) ^ (-u + (3 / 4 : Real)) :=
      add_le_add hShift hPowerProduct
    _ = 5 * (Real.log 4 + 5) *
        (3 : Real) ^ (-u + (3 / 4 : Real)) := by ring
theorem Q30
    {u : Real} (hu : 1 < u) :
    DifferentiableOn Complex (Q3 u)
      (Metric.ball (0 : Complex) (3 / 4 : Real)) := by
  intro z hz
  have hzNorm : norm z < (3 / 4 : Real) := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hzRe : z.re < (3 / 4 : Real) :=
    (Complex.re_le_norm z).trans_lt hzNorm
  let s0 : Complex := ((u + 1 : Real) : Complex)
  let s1 : Complex := s0 - z
  have hs1 : 1 < s1.re := by
    dsimp [s1, s0]
    linarith
  have hTail : AnalyticAt Complex
      Q1 s1 :=
    Qj hs1
  have hAffine : AnalyticAt Complex (fun w : Complex => s0 - w) z :=
    analyticAt_const.sub analyticAt_id
  have hShift : AnalyticAt Complex (fun w : Complex =>
      Q1 (s0 - w)) z := by
    have hComp := hTail.comp_of_eq hAffine (by dsimp [s1])
    apply hComp.congr
    exact Eventually.of_forall (fun _ => rfl)
  have hPowerDifferentiable : Differentiable Complex
      (fun w : Complex => (3 : Complex) ^ w) := by
    intro w
    exact DifferentiableAt.const_cpow differentiableAt_id
      (Or.inl (by norm_num))
  have hPower : AnalyticAt Complex
      (fun w : Complex => (3 : Complex) ^ w) z :=
    hPowerDifferentiable.analyticAt z
  have hTailConst : AnalyticAt Complex (fun _ : Complex =>
      Q1 s0) z := analyticAt_const
  unfold Q3
  change DifferentiableWithinAt Complex (fun w : Complex =>
      Q1 (s0 - w) -
        (3 : Complex) ^ w *
          Q1 s0)
    (Metric.ball (0 : Complex) (3 / 4 : Real)) z
  exact (hShift.sub (hPower.mul hTailConst)).differentiableAt.differentiableWithinAt
theorem Q20
    {u : Real} (hu : 1 < u) {z : Complex}
    (hz : Membership.mem (Metric.ball (0 : Complex) (3 / 4 : Real)) z) :
    norm (Q0 z u) <=
      (20 / 3 : Real) * (Real.log 4 + 5) * (u + 1) *
        (3 : Real) ^ (-u + (3 / 4 : Real)) := by
  let R : Real := 3 / 4
  let M : Real := 5 * (Real.log 4 + 5) *
    (3 : Real) ^ (-u + (3 / 4 : Real))
  have hMaps : MapsTo (Q3 u)
      (Metric.ball (0 : Complex) R)
      (Metric.closedBall (Q3 u 0) M) := by
    intro w hw
    rw [Q1j]
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Q7v hu
      (Metric.ball_subset_closedBall hw)
  have hDslope := Complex.norm_dslope_le_div_of_mapsTo_ball
    (Q30 hu)
    hMaps hz
  have huOnePos : 0 < u + 1 := by linarith
  unfold Q0
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos huOnePos]
  calc
    (u + 1) * norm (dslope (Q3 u) 0 z) <=
        (u + 1) * (M / R) :=
      mul_le_mul_of_nonneg_left hDslope huOnePos.le
    _ = (20 / 3 : Real) * (Real.log 4 + 5) * (u + 1) *
        (3 : Real) ^ (-u + (3 / 4 : Real)) := by
      dsimp [M, R]
      ring
def Q1p (u : Real) : Real :=
  (20 / 3 : Real) * (Real.log 4 + 5) * (u + 1) *
    (3 : Real) ^ (-u + (3 / 4 : Real))
theorem Q3o :
    IntegrableOn Q1p (Ioi (1 : Real)) := by
  have hLog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hExp : IntegrableOn
      (fun u : Real => Real.exp (-(Real.log 3) * u))
      (Ioi (1 : Real)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1 : Real)) (s := (0 : Real)) (b := Real.log 3)
      (by norm_num) (by norm_num) hLog
    have hSubset : Ioi (1 : Real) <= Ioi (0 : Real) := by
      intro u hu
      exact zero_lt_one.trans (mem_Ioi.mp hu)
    apply (h.mono_set hSubset).congr_fun _ measurableSet_Ioi
    intro u hu
    simp
  have hUExp : IntegrableOn
      (fun u : Real => u * Real.exp (-(Real.log 3) * u))
      (Ioi (1 : Real)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1 : Real)) (s := (1 : Real)) (b := Real.log 3)
      (by norm_num) (by norm_num) hLog
    have hSubset : Ioi (1 : Real) <= Ioi (0 : Real) := by
      intro u hu
      exact zero_lt_one.trans (mem_Ioi.mp hu)
    apply (h.mono_set hSubset).congr_fun _ measurableSet_Ioi
    intro u hu
    simp
  have hLinear : IntegrableOn
      (fun u : Real => (u + 1) * Real.exp (-(Real.log 3) * u))
      (Ioi (1 : Real)) := by
    apply (hUExp.add hExp).congr_fun _ measurableSet_Ioi
    intro u hu
    change u * Real.exp (-(Real.log 3) * u) +
      Real.exp (-(Real.log 3) * u) =
        (u + 1) * Real.exp (-(Real.log 3) * u)
    ring
  have hScaled : IntegrableOn
      (fun u : Real =>
        ((20 / 3 : Real) * (Real.log 4 + 5) *
            Real.exp (3 * Real.log 3 / 4)) *
          ((u + 1) * Real.exp (-(Real.log 3) * u)))
      (Ioi (1 : Real)) :=
    hLinear.const_mul
      ((20 / 3 : Real) * (Real.log 4 + 5) *
        Real.exp (3 * Real.log 3 / 4))
  apply hScaled.congr_fun _ measurableSet_Ioi
  intro u hu
  unfold Q1p
  rw [Real.rpow_def_of_pos (by norm_num : (0 : Real) < 3)]
  rw [show Real.log 3 * (-u + (3 / 4 : Real)) =
      3 * Real.log 3 / 4 + (-(Real.log 3) * u) by ring]
  rw [Real.exp_add]
  ring
theorem Q1l
    {u : Real} (hu : 1 < u) :
    DifferentiableOn Complex
      (fun z : Complex => Q0 z u)
      (Metric.ball (0 : Complex) (3 / 4 : Real)) := by
  intro z hz
  by_cases hzZero : z = 0
  case pos =>
    subst z
    exact (Q19
      (by linarith)).differentiableAt.differentiableWithinAt
  case neg =>
    have hNumeratorAt : DifferentiableAt Complex
        (Q3 u) z :=
      (Q30
        hu z hz).differentiableAt
        (Metric.isOpen_ball.mem_nhds hz)
    have hDslopeAt : DifferentiableAt Complex
        (dslope (Q3 u) 0) z :=
      (differentiableAt_dslope_of_ne hzZero).2 hNumeratorAt
    unfold Q0
    exact (analyticAt_const.differentiableAt.mul hDslopeAt).differentiableWithinAt
theorem Q72
    {u : Real} (hu : 1 < u) {z : Complex}
    (hz : Membership.mem (Metric.ball (0 : Complex) (1 / 2 : Real)) z) :
    norm (deriv (fun w : Complex =>
      Q0 w u) z) <=
      8 * Q1p u := by
  let f : Complex -> Complex := fun w : Complex =>
    Q0 w u
  let R : Real := 1 / 4
  let M : Real := Q1p u
  have hSmallSubset : Metric.ball z R <=
      Metric.ball (0 : Complex) (3 / 4 : Real) := by
    intro w hw
    rw [Metric.mem_ball] at hw hz
    rw [Metric.mem_ball]
    calc
      dist w 0 <= dist w z + dist z 0 := dist_triangle w z 0
      _ < (1 / 4 : Real) + (1 / 2 : Real) := add_lt_add hw hz
      _ = (3 / 4 : Real) := by norm_num
  have hzOuter : Membership.mem
      (Metric.ball (0 : Complex) (3 / 4 : Real)) z := by
    apply hSmallSubset
    exact Metric.mem_ball_self (by norm_num)
  have hDiff : DifferentiableOn Complex f (Metric.ball z R) :=
    (Q1l hu).mono
      hSmallSubset
  have hMaps : MapsTo f (Metric.ball z R)
      (Metric.closedBall (f z) (2 * M)) := by
    intro w hw
    have hwOuter := hSmallSubset hw
    have hwBound : norm (f w) <= M := by
      dsimp [f, M]
      simpa [Q1p] using
        Q20 hu hwOuter
    have hzBound : norm (f z) <= M := by
      dsimp [f, M]
      simpa [Q1p] using
        Q20 hu hzOuter
    rw [Metric.mem_closedBall]
    calc
      dist (f w) (f z) <= norm (f w) + norm (f z) := by
        simpa [dist_eq_norm] using norm_sub_le (f w) (f z)
      _ <= M + M := add_le_add hwBound hzBound
      _ = 2 * M := by ring
  have hCauchy := Complex.norm_deriv_le_div_of_mapsTo_ball
    hDiff hMaps (by norm_num : 0 < R)
  change norm (deriv f z) <= 8 * M
  calc
    norm (deriv f z) <= (2 * M) / R := hCauchy
    _ = 8 * M := by
      dsimp [R]
      ring
def Q26 (u : Real) : Real :=
  8 * Q1p u
theorem Q86 :
    IntegrableOn Q26 (Ioi (1 : Real)) := by
  unfold Q26
  exact Q3o.const_mul 8
theorem Q34
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) (3 / 4 : Real)) z) :
    ContinuousOn (fun u : Real => Q3 u z)
      (Ioi (1 : Real)) := by
  let s0 : Real -> Complex := fun u : Real => ((u + 1 : Real) : Complex)
  let s1 : Real -> Complex := fun u : Real => s0 u - z
  have hS0 : Continuous s0 := by
    dsimp [s0]
    fun_prop
  have hS1 : Continuous s1 := by
    dsimp [s1]
    exact hS0.sub continuous_const
  intro u hu
  have huOne : 1 < u := mem_Ioi.mp hu
  have hzNorm : norm z < (3 / 4 : Real) := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hzRe : z.re < (3 / 4 : Real) :=
    (Complex.re_le_norm z).trans_lt hzNorm
  have hs0 : 1 < (s0 u).re := by
    dsimp [s0]
    linarith
  have hs1 : 1 < (s1 u).re := by
    dsimp [s1, s0]
    linarith
  have hTail0 : ContinuousAt (fun v : Real =>
      Q1 (s0 v)) u :=
    (Qj hs0).continuousAt.comp
      hS0.continuousAt
  have hTail1 : ContinuousAt (fun v : Real =>
      Q1 (s1 v)) u :=
    (Qj hs1).continuousAt.comp
      hS1.continuousAt
  unfold Q3
  change ContinuousWithinAt (fun v : Real =>
    Q1 (s1 v) -
      (3 : Complex) ^ z *
        Q1 (s0 v))
    (Ioi (1 : Real)) u
  exact (hTail1.sub (continuousAt_const.mul hTail0)).continuousWithinAt
theorem Q2a
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) (3 / 4 : Real)) z)
    (hzZero : Not (z = 0)) :
    ContinuousOn (fun u : Real =>
      Q0 z u) (Ioi (1 : Real)) := by
  have hNumeratorZ :=
    Q34 hz
  have hZeroMem : Membership.mem
      (Metric.ball (0 : Complex) (3 / 4 : Real)) (0 : Complex) :=
    Metric.mem_ball_self (by norm_num)
  have hNumeratorZero :=
    Q34 hZeroMem
  have hU : Continuous (fun u : Real => ((u + 1 : Real) : Complex)) := by
    fun_prop
  have hInv : Continuous (fun _ : Real => Inv.inv (z - 0)) :=
    continuous_const
  have hEq : (fun u : Real => Q0 z u) =
      (fun u : Real => ((u + 1 : Real) : Complex) *
        Inv.inv (z - 0) *
          (Q3 u z -
            Q3 u 0)) := by
    funext u
    unfold Q0
    rw [dslope_of_ne _ hzZero]
    unfold slope
    simp only [smul_eq_mul, vsub_eq_sub]
    ring
  rw [hEq]
  exact (hU.continuousOn.mul hInv.continuousOn).mul
    (hNumeratorZ.sub hNumeratorZero)
theorem Q2v
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) (1 / 2 : Real)) z) :
    AEStronglyMeasurable (fun u : Real =>
      Q0 z u)
      (volume.restrict (Ioi (1 : Real))) := by
  by_cases hzZero : z = 0
  case pos =>
    subst z
    exact Q1r
  case neg =>
    have hzOuter : Membership.mem
        (Metric.ball (0 : Complex) (3 / 4 : Real)) z := by
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    exact
      (Q2a
        hzOuter hzZero).aestronglyMeasurable measurableSet_Ioi
theorem Q29
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) (3 / 4 : Real)) z) :
    AEStronglyMeasurable (fun u : Real =>
      Q0 z u)
      (volume.restrict (Ioi (1 : Real))) := by
  by_cases hzZero : z = 0
  case pos =>
    subst z
    exact Q1r
  case neg =>
    exact
      (Q2a
        hz hzZero).aestronglyMeasurable measurableSet_Ioi
theorem Q32
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) (1 / 2 : Real)) z) :
    IntegrableOn (fun u : Real =>
      Q0 z u) (Ioi (1 : Real)) := by
  have hzOuter : Membership.mem
      (Metric.ball (0 : Complex) (3 / 4 : Real)) z := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  apply Integrable.mono' Q3o
    (Q2v hz)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  simpa [Q1p] using
    Q20
      (mem_Ioi.mp hu) hzOuter
theorem Q4m
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) (1 / 2 : Real)) z) :
    AEStronglyMeasurable (fun u : Real =>
      deriv (fun w : Complex =>
        Q0 w u) z)
      (volume.restrict (Ioi (1 : Real))) := by
  let slopeSeq : Nat -> Real -> Complex := fun n : Nat => fun u : Real =>
    slope (fun w : Complex => Q0 w u)
      z (z + Qh n)
  have hzNorm : norm z < (1 / 2 : Real) := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hzOuter : Membership.mem
      (Metric.ball (0 : Complex) (3 / 4 : Real)) z := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hShiftOuter : forall n : Nat, Membership.mem
      (Metric.ball (0 : Complex) (3 / 4 : Real))
      (z + Qh n) := by
    intro n
    rw [Metric.mem_ball, dist_zero_right]
    calc
      norm (z + Qh n) <=
          norm z + norm (Qh n) := norm_add_le _ _
      _ < (1 / 2 : Real) + (1 / 8 : Real) :=
        add_lt_add_of_lt_of_le hzNorm (Q5h n)
      _ < (3 / 4 : Real) := by norm_num
  have hMeas : forall n : Nat, AEMeasurable (slopeSeq n)
      (volume.restrict (Ioi (1 : Real))) := by
    intro n
    have hShift :=
      Q29
        (hShiftOuter n)
    have hBase :=
      Q29
        hzOuter
    have hEq : slopeSeq n = fun u : Real =>
        Inv.inv ((z + Qh n) - z) *
          (Q0
              (z + Qh n) u -
            Q0 z u) := by
      funext u
      dsimp [slopeSeq]
      unfold slope
      simp only [smul_eq_mul, vsub_eq_sub]
    rw [hEq]
    exact ((hShift.sub hBase).const_mul
      (Inv.inv ((z + Qh n) - z))).aemeasurable
  have hStepWithin : Tendsto Qh atTop
      (nhdsWithin (0 : Complex) (Set.compl {(0 : Complex)})) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact And.intro Q41
      (Eventually.of_forall (fun n : Nat =>
        Set.mem_compl_singleton_iff.mpr
          (Q5l n)))
  have hTendsto : Filter.Eventually
      (fun u : Real => Tendsto (fun n : Nat => slopeSeq n u) atTop
        (nhds (deriv (fun w : Complex =>
          Q0 w u) z)))
      (ae (volume.restrict (Ioi (1 : Real)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have huOne : 1 < u := mem_Ioi.mp hu
    have hDiffAt : DifferentiableAt Complex
        (fun w : Complex => Q0 w u) z :=
      (Q1l
        huOne z hzOuter).differentiableAt
          (Metric.isOpen_ball.mem_nhds hzOuter)
    have hSlope := hDiffAt.hasDerivAt.tendsto_slope_zero.comp hStepWithin
    change Tendsto (fun n : Nat =>
      Inv.inv (Qh n) *
        (Q0
            (z + Qh n) u -
          Q0 z u))
      atTop (nhds (deriv (fun w : Complex =>
        Q0 w u) z)) at hSlope
    dsimp [slopeSeq]
    unfold slope
    simp only [smul_eq_mul, vsub_eq_sub, add_sub_cancel_left]
    exact hSlope
  exact
    (aemeasurable_of_tendsto_metrizable_ae' hMeas hTendsto).aestronglyMeasurable
theorem Q57
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (0 : Complex) (1 / 2 : Real)) z) :
    HasDerivAt Q9
      (integral (volume.restrict (Ioi (1 : Real))) (fun u : Real =>
        deriv (fun w : Complex =>
          Q0 w u) z)) z := by
  let s : Set Complex := Metric.ball (0 : Complex) (1 / 2 : Real)
  let F : Complex -> Real -> Complex := fun w : Complex => fun u : Real =>
    Q0 w u
  let F' : Complex -> Real -> Complex := fun w : Complex => fun u : Real =>
    deriv (fun v : Complex => Q0 v u) w
  have hsNhd : Membership.mem (nhds z) s := by
    dsimp [s]
    exact Metric.isOpen_ball.mem_nhds hz
  have hFMeas : Filter.Eventually
      (fun w : Complex => AEStronglyMeasurable (F w)
        (volume.restrict (Ioi (1 : Real)))) (nhds z) := by
    filter_upwards [hsNhd] with w hw
    exact Q2v hw
  have hFInt : Integrable (F z)
      (volume.restrict (Ioi (1 : Real))) := by
    exact Q32 hz
  have hF'Meas : AEStronglyMeasurable (F' z)
      (volume.restrict (Ioi (1 : Real))) := by
    exact Q4m hz
  have hBound : Filter.Eventually
      (fun u : Real => forall w : Complex, Membership.mem s w ->
        norm (F' w u) <= Q26 u)
      (ae (volume.restrict (Ioi (1 : Real)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro w hw
    dsimp [F', s]
    unfold Q26
    exact Q72
      (mem_Ioi.mp hu) hw
  have hDiff : Filter.Eventually
      (fun u : Real => forall w : Complex, Membership.mem s w ->
        HasDerivAt (fun v : Complex => F v u) (F' w u) w)
      (ae (volume.restrict (Ioi (1 : Real)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro w hw
    have hwOuter : Membership.mem
        (Metric.ball (0 : Complex) (3 / 4 : Real)) w := by
      dsimp [s] at hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hAt : DifferentiableAt Complex
        (fun v : Complex => Q0 v u) w :=
      (Q1l
        (mem_Ioi.mp hu) w hwOuter).differentiableAt
          (Metric.isOpen_ball.mem_nhds hwOuter)
    dsimp [F, F']
    exact hAt.hasDerivAt
  have hMain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F')
    (bound := Q26)
    hsNhd hFMeas hFInt hF'Meas hBound
    Q86 hDiff
  unfold Q9
  simpa [F, F'] using hMain.2
theorem Q4j :
    DifferentiableOn Complex Q9
      (Metric.ball (0 : Complex) (1 / 2 : Real)) := by
  intro z hz
  exact (Q57
    hz).differentiableAt.differentiableWithinAt
theorem Q4o
    {sigma : Real} (hSigmaPos : 0 < sigma) (hSigma : sigma < 1 / 2) :
    AnalyticAt Complex Q9
      (sigma : Complex) := by
  apply
    Q4j.analyticAt
  apply Metric.isOpen_ball.mem_nhds
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hSigmaPos]
  exact hSigma
end
end Robin1984
end
section
namespace Robin1984
noncomputable section
def Q44 (n : Nat) : Real :=
  n.factorization.sum (fun p _ => Qs p 0)
def Qw (n : Nat) : Real :=
  n.factorization.sum (fun p k => Qs p k)
theorem Q6a
    {n : Nat} (hn : n ≠ 0) :
    Q44 n =
      Real.log (Q4e n) + Qw n := by
  have hAbundancy :=
    Q67 (n := n) hn
  unfold Q44 Qw
  rw [← hAbundancy]
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  ring
theorem Qaz
    {p k : Nat} (hpPrime : Nat.Prime p) :
    0 ≤ Qs p k := by
  have hpReal : 1 < (p : Real) := by
    exact_mod_cast hpPrime.one_lt
  have hArgPos :
      0 < 1 - (p : Real) ^ (-(k + 1 : Int)) :=
    Q7d (p := p) hpReal
      (j := k + 1) (Nat.succ_pos k)
  have hPowNonneg :
      0 ≤ (p : Real) ^ (-(k + 1 : Int)) :=
    zpow_nonneg (by exact_mod_cast hpPrime.pos.le) _
  unfold Qs
  exact neg_nonneg.mpr
    (Real.log_nonpos (le_of_lt hArgPos) (sub_le_self 1 hPowNonneg))
theorem Qaj (n : Nat) :
    0 ≤ Qw n := by
  unfold Qw
  apply Finsupp.sum_nonneg
  intro p hp
  have hpPrime : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (by
      simpa [Nat.support_factorization] using hp)
  exact Qaz hpPrime
end
end Robin1984
end
section
public section
namespace Nat
theorem Qb4 (n : ℕ) :
    (lcmUpto n).factorization.support = primesLE n := by
  rw [support_factorization, primeFactors_lcmUpto]
end Nat
end
end
section
namespace Robin1984
noncomputable section
theorem Q1f (P : Nat) :
    (Nat.lcmUpto P).factorization.support = Robin1984.Q5x P := by
  rw [Nat.Qb4]
  ext p
  simp [Robin1984.Q5x, Nat.mem_primesLE]
end
end Robin1984
end
section
namespace Robin1984
open Asymptotics Filter
noncomputable section
theorem Q7q
    {P : Nat} (hP : 0 < P) (hSqrt : 0 < Nat.sqrt P) :
    Qw (Nat.lcmUpto P) <=
      (((Nat.sqrt P + 1 : Nat) : Real) * (2 / (P : Real)) +
        2 * (1 / (Nat.sqrt P : Real))) := by
  classical
  let d := (Nat.lcmUpto P).factorization.support
  let deep := d.filter (fun p => 2 <= (Nat.lcmUpto P).factorization p)
  let shallow := d.filter (fun p =>
    Not (2 <= (Nat.lcmUpto P).factorization p))
  let term := fun p => Qs p
    ((Nat.lcmUpto P).factorization p)
  have hReserve :
      Qw (Nat.lcmUpto P) = d.sum term := by
    unfold Qw
    rw [Finsupp.sum]
  have hSplit : d.sum term = deep.sum term + shallow.sum term := by
    dsimp [deep, shallow]
    simpa only using
      (Finset.sum_filter_add_sum_filter_not d
        (fun p => 2 <= (Nat.lcmUpto P).factorization p) term).symm
  have hDeepPoint : forall p, Membership.mem deep p ->
      term p <= 2 / (P : Real) := by
    intro p hpDeep
    have hpSupport : Membership.mem d p := (Finset.mem_filter.mp hpDeep).1
    have hpPrime : Nat.Prime p := by
      have hpSet : Membership.mem (Robin1984.Q5x P) p := by
        rw [<- Q1f P]
        exact hpSupport
      exact (Finset.mem_filter.mp hpSet).2
    exact Q89 hP hpPrime
  have hDeepRaw : deep.sum term <=
      (deep.card : Real) * (2 / (P : Real)) := by
    calc
      deep.sum term <= deep.sum (fun _p => 2 / (P : Real)) :=
        Finset.sum_le_sum hDeepPoint
      _ = (deep.card : Real) * (2 / (P : Real)) := by simp
  have hDeepSubset : forall p, Membership.mem deep p ->
      Membership.mem (Finset.range (Nat.sqrt P + 1)) p := by
    intro p hpDeep
    have hpSupport : Membership.mem d p := (Finset.mem_filter.mp hpDeep).1
    have hpDepth : 2 <= (Nat.lcmUpto P).factorization p :=
      (Finset.mem_filter.mp hpDeep).2
    have hpPrime : Nat.Prime p := by
      have hpSet : Membership.mem (Robin1984.Q5x P) p := by
        rw [<- Q1f P]
        exact hpSupport
      exact (Finset.mem_filter.mp hpSet).2
    have hpSq : p * p <= P := by
      apply Nat.not_lt.mp
      intro hPSq
      have hpOne := (Q6e hpPrime).2
        (by simpa [pow_two] using hPSq)
      omega
    have hpRoot : p <= Nat.sqrt P := (Nat.le_sqrt).2 hpSq
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hpRoot)
  have hDeepCard : deep.card <= Nat.sqrt P + 1 := by
    simpa using Finset.card_le_card hDeepSubset
  have hDeep : deep.sum term <=
      (((Nat.sqrt P + 1 : Nat) : Real) * (2 / (P : Real))) := by
    have hCardReal : (deep.card : Real) <=
        ((Nat.sqrt P + 1 : Nat) : Real) := by
      exact_mod_cast hDeepCard
    exact hDeepRaw.trans
      (mul_le_mul_of_nonneg_right hCardReal (by positivity))
  have hShallowPoint : forall p, Membership.mem shallow p ->
      term p <= 2 * (1 / (p : Real)) ^ 2 := by
    intro p hpShallow
    have hpSupport : Membership.mem d p := (Finset.mem_filter.mp hpShallow).1
    have hpNotDeep := (Finset.mem_filter.mp hpShallow).2
    have hpPrime : Nat.Prime p := by
      have hpSet : Membership.mem (Robin1984.Q5x P) p := by
        rw [<- Q1f P]
        exact hpSupport
      exact (Finset.mem_filter.mp hpSet).2
    have hpNonzero : Not ((Nat.lcmUpto P).factorization p = 0) :=
      Finsupp.mem_support_iff.mp hpSupport
    have hpOne : (Nat.lcmUpto P).factorization p = 1 := by omega
    dsimp [term]
    rw [hpOne]
    simpa [one_div] using
      (Q4r (p := p) (k := 1) hpPrime)
  have hShallowSubset : forall p, Membership.mem shallow p ->
      Membership.mem (Finset.Ioc (Nat.sqrt P) P) p := by
    intro p hpShallow
    have hpSupport : Membership.mem d p := (Finset.mem_filter.mp hpShallow).1
    have hpNotDeep := (Finset.mem_filter.mp hpShallow).2
    have hpSet : Membership.mem (Robin1984.Q5x P) p := by
      rw [<- Q1f P]
      exact hpSupport
    have hpPrime : Nat.Prime p := (Finset.mem_filter.mp hpSet).2
    have hpLeP : p <= P := by
      have hpRange := (Finset.mem_filter.mp hpSet).1
      exact Nat.le_of_lt_succ (by simpa using hpRange)
    have hpOne : (Nat.lcmUpto P).factorization p <= 1 := by omega
    have hPSq : P < p ^ 2 :=
      (Q6e hpPrime).1 hpOne
    have hpRootLt : Nat.sqrt P < p := by
      by_contra hNot
      have hpLeRoot : p <= Nat.sqrt P := Nat.le_of_not_gt hNot
      have hpSqLe : p ^ 2 <= (Nat.sqrt P) ^ 2 :=
        pow_le_pow_left' hpLeRoot 2
      exact (not_lt_of_ge (hpSqLe.trans (Nat.sqrt_le' P))) hPSq
    exact Finset.mem_Ioc.mpr (And.intro hpRootLt hpLeP)
  have hShallowRaw : shallow.sum term <=
      2 * (Finset.Ioc (Nat.sqrt P) P).sum
        (fun p => 1 / ((p : Real) ^ 2)) := by
    calc
      shallow.sum term <= shallow.sum (fun p => 2 * (1 / (p : Real)) ^ 2) :=
        Finset.sum_le_sum hShallowPoint
      _ = 2 * shallow.sum (fun p => 1 / ((p : Real) ^ 2)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _hp
        simp only [one_div, inv_pow]
      _ <= 2 * (Finset.Ioc (Nat.sqrt P) P).sum
          (fun p => 1 / ((p : Real) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum_of_subset_of_nonneg hShallowSubset
          (by intro p _hp _hNot; positivity)
  have hRootLeP : Nat.sqrt P <= P := by
    exact (Nat.sqrt_le_self P)
  have hSquareTail :
      (Finset.Ioc (Nat.sqrt P) P).sum
          (fun p => 1 / ((p : Real) ^ 2)) <=
        1 / (Nat.sqrt P : Real) - 1 / (P : Real) :=
    by
      have hRaw :
          (Finset.Ioc (Nat.sqrt P) P).sum
              (fun p => Inv.inv ((p : Real) ^ 2)) <=
            Inv.inv (Nat.sqrt P : Real) - Inv.inv (P : Real) :=
        sum_Ioc_inv_sq_le_sub hSqrt.ne' hRootLeP
      simpa only [one_div] using hRaw
  have hShallow : shallow.sum term <=
      2 * (1 / (Nat.sqrt P : Real)) := by
    calc
      shallow.sum term <=
          2 * (1 / (Nat.sqrt P : Real) - 1 / (P : Real)) :=
        hShallowRaw.trans
          (mul_le_mul_of_nonneg_left hSquareTail (by norm_num))
      _ <= 2 * (1 / (Nat.sqrt P : Real)) := by
        have hPInvNonneg : 0 <= 1 / (P : Real) := by positivity
        linarith
  rw [hReserve, hSplit]
  exact add_le_add hDeep hShallow
theorem Q7g
    {P : Nat} (hP : 4 <= P) :
    Qw (Nat.lcmUpto P) <=
      8 * (P : Real) ^ (-(1 / 2 : Real)) := by
  have hPPos : 0 < P := by omega
  have hRootPosNat : 0 < Nat.sqrt P := Nat.sqrt_pos.2 (by omega)
  have hSplit := Q7q
    hPPos hRootPosNat
  let c : Real := (Nat.sqrt P : Real)
  let s : Real := Real.sqrt (P : Real)
  have hcPos : 0 < c := by
    dsimp [c]
    exact_mod_cast hRootPosNat
  have hcOne : 1 <= c := by
    dsimp [c]
    exact_mod_cast hRootPosNat
  have hPRealPos : 0 < (P : Real) := by exact_mod_cast hPPos
  have hsPos : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.2 hPRealPos
  have hcLeS : c <= s := by
    apply Real.le_sqrt_of_sq_le
    dsimp [c]
    exact_mod_cast Nat.sqrt_le' P
  have hsLtCOne : s < c + 1 := by
    apply (Real.sqrt_lt' (by positivity : 0 < c + 1)).2
    dsimp [c, s]
    exact_mod_cast Nat.lt_succ_sqrt' P
  have hcOneLeTwoS : c + 1 <= 2 * s := by
    nlinarith
  have hsLeTwoC : s <= 2 * c := by
    nlinarith
  have hPEq : (P : Real) = s ^ 2 := by
    dsimp [s]
    exact (Real.sq_sqrt hPRealPos.le).symm
  have hFirst :
      (((Nat.sqrt P + 1 : Nat) : Real) * (2 / (P : Real))) <=
        4 / s := by
    have hCast : ((Nat.sqrt P + 1 : Nat) : Real) = c + 1 := by
      simp [c]
    rw [hCast]
    calc
      (c + 1) * (2 / (P : Real)) = (2 * (c + 1)) / (P : Real) := by ring
      _ <= 4 / s := by
        have hMul := mul_le_mul_of_nonneg_right hcOneLeTwoS hsPos.le
        have hCross : 2 * (c + 1) * s <= 4 * (P : Real) := by
          rw [hPEq]
          nlinarith
        have hDenPos : 0 < (P : Real) * s := mul_pos hPRealPos hsPos
        calc
          (2 * (c + 1)) / (P : Real) =
              (2 * (c + 1) * s) / ((P : Real) * s) := by
            field_simp [ne_of_gt hPRealPos, ne_of_gt hsPos]
          _ <= (4 * (P : Real)) / ((P : Real) * s) :=
            (div_le_div_iff_of_pos_right hDenPos).2 hCross
          _ = 4 / s := by
            field_simp [ne_of_gt hPRealPos, ne_of_gt hsPos]
  have hSecond : 2 * (1 / (Nat.sqrt P : Real)) <= 4 / s := by
    change 2 * (1 / c) <= 4 / s
    have hTwoDiv : 2 * (1 / c) = 2 / c := by ring
    rw [hTwoDiv]
    have hCross : 2 * s <= 4 * c := by nlinarith
    have hDenPos : 0 < c * s := mul_pos hcPos hsPos
    calc
      2 / c = (2 * s) / (c * s) := by
        field_simp [ne_of_gt hcPos, ne_of_gt hsPos]
      _ <= (4 * c) / (c * s) :=
        (div_le_div_iff_of_pos_right hDenPos).2 hCross
      _ = 4 / s := by
        field_simp [ne_of_gt hcPos, ne_of_gt hsPos]
  have hEightSqrt : Qw (Nat.lcmUpto P) <= 8 / s := by
    calc
      Qw (Nat.lcmUpto P) <=
          (((Nat.sqrt P + 1 : Nat) : Real) * (2 / (P : Real)) +
            2 * (1 / (Nat.sqrt P : Real))) := hSplit
      _ <= 4 / s + 4 / s := add_le_add hFirst hSecond
      _ = 8 / s := by ring
  have hScale : 8 / s = 8 * (P : Real) ^ (-(1 / 2 : Real)) := by
    dsimp [s]
    rw [Real.sqrt_eq_rpow]
    rw [Real.rpow_neg hPRealPos.le]
    simp only [div_eq_mul_inv]
  rw [hScale] at hEightSqrt
  exact hEightSqrt
theorem Q6f :
    Asymptotics.IsBigO (Filter.atTop : Filter Nat)
      (fun P : Nat => Qw (Nat.lcmUpto P))
      (fun P : Nat => (P : Real) ^ (-(1 / 2 : Real))) := by
  apply Asymptotics.IsBigO.of_bound 8
  filter_upwards [Filter.eventually_atTop.2 (Exists.intro 4 (fun _ h => h))]
    with P hP
  have hBound := Q7g hP
  have hReserveNonneg := Qaj (Nat.lcmUpto P)
  have hPPos : 0 < P := by omega
  have hScalePos : 0 < (P : Real) ^ (-(1 / 2 : Real)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hPPos) _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hReserveNonneg,
    abs_of_pos hScalePos] using hBound
theorem Q3i :
    Filter.Eventually
      (fun P : Nat =>
        (Real.log 2 / 2) * (P : Real) <= Chebyshev.theta (P : Real))
      Filter.atTop := by
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hEpsPos : 0 < Real.log 2 / 8 := div_pos hLogTwoPos (by norm_num)
  have hLogLinear := Real.isLittleO_log_id_atTop.natCast_atTop.bound hEpsPos
  have hLogSqrt :=
    (isLittleO_log_rpow_atTop
      (by norm_num : (0 : Real) < 1 / 2)).natCast_atTop.bound hEpsPos
  filter_upwards [hLogLinear, hLogSqrt,
    Filter.eventually_atTop.2 (Exists.intro 8 (fun _ h => h))]
      with P hLinear hSqrt hPEight
  have hPPos : 0 < P := by omega
  have hPRealPos : 0 < (P : Real) := by exact_mod_cast hPPos
  have hPOne : (1 : Real) <= (P : Real) := by exact_mod_cast hPPos
  have hLogPNonneg : 0 <= Real.log (P : Real) := Real.log_nonneg hPOne
  have hSqrtPPos : 0 < Real.sqrt (P : Real) := Real.sqrt_pos.2 hPRealPos
  have hLinear' :
      Real.log (P : Real) <= (Real.log 2 / 8) * (P : Real) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hLogPNonneg,
      abs_of_pos hPRealPos, id_eq] using hLinear
  have hSqrt' :
      Real.log (P : Real) <=
        (Real.log 2 / 8) * Real.sqrt (P : Real) := by
    have hRpowPos : 0 < (P : Real) ^ (1 / 2 : Real) :=
      Real.rpow_pos_of_pos hPRealPos _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hLogPNonneg,
      abs_of_pos hRpowPos, Real.sqrt_eq_rpow] using hSqrt
  have hPPlusLe : ((P + 1 : Nat) : Real) <= 2 * (P : Real) := by
    exact_mod_cast (by omega : P + 1 <= 2 * P)
  have hLogPPlus :
      Real.log ((P + 1 : Nat) : Real) <=
        Real.log 2 + Real.log (P : Real) := by
    calc
      Real.log ((P + 1 : Nat) : Real) <= Real.log (2 * (P : Real)) :=
        Real.log_le_log (by positivity) hPPlusLe
      _ = Real.log 2 + Real.log (P : Real) := by
        rw [Real.log_mul (by norm_num : Not ((2 : Real) = 0)) hPRealPos.ne']
  have hConst : Real.log 2 <= (Real.log 2 / 8) * (P : Real) := by
    have hEightReal : (8 : Real) <= (P : Real) := by exact_mod_cast hPEight
    nlinarith
  have hLogPPlusQuarter :
      Real.log ((P + 1 : Nat) : Real) <=
        (Real.log 2 / 4) * (P : Real) := by
    linarith
  have hSqrtLogQuarter :
      2 * Real.sqrt (P : Real) * Real.log (P : Real) <=
        (Real.log 2 / 4) * (P : Real) := by
    have hMul := mul_le_mul_of_nonneg_left hSqrt'
      (mul_nonneg (by norm_num : (0 : Real) <= 2) hSqrtPPos.le)
    have hSq : (Real.sqrt (P : Real)) ^ 2 = (P : Real) :=
      Real.sq_sqrt hPRealPos.le
    nlinarith
  have hTheta := Chebyshev.theta_ge P
  rw [Nat.cast_add, Nat.cast_one] at hLogPPlusQuarter
  nlinarith
def Q2s (P : Nat) : Real :=
  Real.log (Real.log (Chebyshev.psi (P : Real))) -
    Real.log (Real.log (Chebyshev.theta (P : Real)))
theorem Q7h :
    Filter.Eventually
      (fun P : Nat =>
        0 <= Q2s P /\
          Q2s P <=
            (4 / Real.log 2) * Real.log (P : Real) *
              (P : Real) ^ (-(1 / 2 : Real)))
      Filter.atTop := by
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCoeffPos : 0 < Real.log 2 / 2 := div_pos hLogTwoPos (by norm_num)
  have hLinearTendsto : Filter.Tendsto
      (fun P : Nat => (Real.log 2 / 2) * (P : Real))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hCoeffPos
  have hAboveExp : Filter.Eventually
      (fun P : Nat => Real.exp 1 < (Real.log 2 / 2) * (P : Real))
      Filter.atTop := hLinearTendsto.eventually_gt_atTop (Real.exp 1)
  filter_upwards [Q3i,
    hAboveExp, Filter.eventually_atTop.2 (Exists.intro 1 (fun _ h => h))]
      with P hThetaLinear hCoeffAbove hPOne
  let th : Real := Chebyshev.theta (P : Real)
  let ps : Real := Chebyshev.psi (P : Real)
  have hPRealOne : (1 : Real) <= (P : Real) := by exact_mod_cast hPOne
  have hPRealPos : 0 < (P : Real) := lt_of_lt_of_le zero_lt_one hPRealOne
  have hLogPNonneg : 0 <= Real.log (P : Real) := Real.log_nonneg hPRealOne
  have hThetaLower : (Real.log 2 / 2) * (P : Real) <= th := by
    exact hThetaLinear
  have hThetaExp : Real.exp 1 < th := lt_of_lt_of_le hCoeffAbove hThetaLower
  have hThetaPos : 0 < th := lt_trans (Real.exp_pos 1) hThetaExp
  have hLogThetaOne : 1 < Real.log th :=
    (Real.lt_log_iff_exp_lt hThetaPos).2 hThetaExp
  have hLogThetaPos : 0 < Real.log th := lt_trans zero_lt_one hLogThetaOne
  have hThetaPsi : th <= ps := by
    exact Chebyshev.theta_le_psi (P : Real)
  have hPsiPos : 0 < ps := lt_of_lt_of_le hThetaPos hThetaPsi
  have hLogThetaPsi : Real.log th <= Real.log ps :=
    Real.log_le_log hThetaPos hThetaPsi
  have hLogPsiPos : 0 < Real.log ps := lt_of_lt_of_le hLogThetaPos hLogThetaPsi
  have hHeightNonneg : 0 <= Q2s P := by
    unfold Q2s
    exact sub_nonneg.mpr (Real.log_le_log hLogThetaPos hLogThetaPsi)
  have hOuterRatioPos : 0 < Real.log ps / Real.log th :=
    div_pos hLogPsiPos hLogThetaPos
  have hOuter := Real.log_le_sub_one_of_pos hOuterRatioPos
  have hOuterLogEq :
      Real.log (Real.log ps / Real.log th) = Q2s P := by
    rw [Real.log_div hLogPsiPos.ne' hLogThetaPos.ne']
    rfl
  have hOuterSubEq :
      Real.log ps / Real.log th - 1 =
        (Real.log ps - Real.log th) / Real.log th := by
    field_simp [hLogThetaPos.ne']
  rw [hOuterLogEq, hOuterSubEq] at hOuter
  have hLogDiffNonneg : 0 <= Real.log ps - Real.log th :=
    sub_nonneg.mpr hLogThetaPsi
  have hHeightLeLogDiff :
      Q2s P <= Real.log ps - Real.log th :=
    hOuter.trans (div_le_self hLogDiffNonneg hLogThetaOne.le)
  have hInnerRatioPos : 0 < ps / th := div_pos hPsiPos hThetaPos
  have hInner := Real.log_le_sub_one_of_pos hInnerRatioPos
  have hInnerLogEq : Real.log (ps / th) = Real.log ps - Real.log th := by
    rw [Real.log_div hPsiPos.ne' hThetaPos.ne']
  have hInnerSubEq : ps / th - 1 = (ps - th) / th := by
    field_simp [hThetaPos.ne']
  rw [hInnerLogEq, hInnerSubEq] at hInner
  have hHeightLeGap : Q2s P <= (ps - th) / th :=
    hHeightLeLogDiff.trans hInner
  have hPsiThetaBound : ps - th <=
      2 * Real.sqrt (P : Real) * Real.log (P : Real) := by
    exact Chebyshev.psi_sub_theta_le hPRealOne
  have hGapNumerator : 0 <= ps - th := sub_nonneg.mpr hThetaPsi
  have hKernelNumerator :
      0 <= 2 * Real.sqrt (P : Real) * Real.log (P : Real) := by positivity
  have hNumeratorStep : (ps - th) / th <=
      (2 * Real.sqrt (P : Real) * Real.log (P : Real)) / th :=
    div_le_div_of_nonneg_right hPsiThetaBound hThetaPos.le
  have hDenominatorStep :
      (2 * Real.sqrt (P : Real) * Real.log (P : Real)) / th <=
        (2 * Real.sqrt (P : Real) * Real.log (P : Real)) /
          ((Real.log 2 / 2) * (P : Real)) := by
    have hLowerDenPos : 0 < (Real.log 2 / 2) * (P : Real) :=
      mul_pos hCoeffPos hPRealPos
    exact div_le_div_of_nonneg_left hKernelNumerator hLowerDenPos hThetaLower
  have hSqrtPos : 0 < Real.sqrt (P : Real) := Real.sqrt_pos.2 hPRealPos
  have hKernelEq :
      (2 * Real.sqrt (P : Real) * Real.log (P : Real)) /
          ((Real.log 2 / 2) * (P : Real)) =
        (4 / Real.log 2) * Real.log (P : Real) *
          (P : Real) ^ (-(1 / 2 : Real)) := by
    rw [Real.rpow_neg hPRealPos.le, <- Real.sqrt_eq_rpow]
    have hSq : (Real.sqrt (P : Real)) ^ 2 = (P : Real) :=
      Real.sq_sqrt hPRealPos.le
    field_simp [hLogTwoPos.ne', hPRealPos.ne', hSqrtPos.ne']
    nlinarith
  refine And.intro hHeightNonneg ?_
  calc
    Q2s P <= (ps - th) / th := hHeightLeGap
    _ <= (2 * Real.sqrt (P : Real) * Real.log (P : Real)) / th :=
      hNumeratorStep
    _ <= (2 * Real.sqrt (P : Real) * Real.log (P : Real)) /
        ((Real.log 2 / 2) * (P : Real)) := hDenominatorStep
    _ = (4 / Real.log 2) * Real.log (P : Real) *
        (P : Real) ^ (-(1 / 2 : Real)) := hKernelEq
theorem Q90
    {b : Real} (hb : b < 1 / 2) :
    Asymptotics.IsLittleO (Filter.atTop : Filter Nat)
      (fun P : Nat =>
        Real.log (P : Real) * (P : Real) ^ (-(1 / 2 : Real)))
      (fun P : Nat => (P : Real) ^ (-b)) := by
  let d : Real := 1 / 2 - b
  have hd : 0 < d := by dsimp [d]; linarith
  have hLog : Asymptotics.IsLittleO (Filter.atTop : Filter Nat)
      (fun P : Nat => Real.log (P : Real))
      (fun P : Nat => (P : Real) ^ d) :=
    (isLittleO_log_rpow_atTop hd).natCast_atTop
  have hProduct : Asymptotics.IsLittleO (Filter.atTop : Filter Nat)
      (fun P : Nat =>
        Real.log (P : Real) * (P : Real) ^ (-(1 / 2 : Real)))
      (fun P : Nat =>
        (P : Real) ^ d * (P : Real) ^ (-(1 / 2 : Real))) := by
    exact hLog.mul_isBigO
      (isBigO_refl (fun P : Nat =>
        (P : Real) ^ (-(1 / 2 : Real))) Filter.atTop)
  have hRightEq : Filter.Eventually
      (fun P : Nat =>
        (P : Real) ^ d * (P : Real) ^ (-(1 / 2 : Real)) =
          (P : Real) ^ (-b)) Filter.atTop := by
    filter_upwards [Filter.eventually_atTop.2
      (Exists.intro 1 (fun _ h => h))] with P hPOne
    have hPPos : 0 < (P : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hPOne)
    rw [<- Real.rpow_add hPPos]
    congr 1
    dsimp [d]
    ring
  exact hProduct.congr' (Filter.Eventually.of_forall (fun _ => rfl)) hRightEq
theorem Qal
    {b : Real} (hb : b < 1 / 2) :
    Asymptotics.IsLittleO (Filter.atTop : Filter Nat)
      Q2s (fun P : Nat => (P : Real) ^ (-b)) := by
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCoeffPos : 0 < 4 / Real.log 2 := div_pos (by norm_num) hLogTwoPos
  have hBigO : Asymptotics.IsBigO (Filter.atTop : Filter Nat)
      Q2s
      (fun P : Nat =>
        Real.log (P : Real) * (P : Real) ^ (-(1 / 2 : Real))) := by
    apply Asymptotics.IsBigO.of_bound (4 / Real.log 2)
    filter_upwards [Q7h,
      Filter.eventually_atTop.2 (Exists.intro 1 (fun _ h => h))]
        with P hHeight hPOne
    have hPRealOne : (1 : Real) <= (P : Real) := by exact_mod_cast hPOne
    have hPRealPos : 0 < (P : Real) := lt_of_lt_of_le zero_lt_one hPRealOne
    have hLogPNonneg : 0 <= Real.log (P : Real) := Real.log_nonneg hPRealOne
    have hRpowPos : 0 < (P : Real) ^ (-(1 / 2 : Real)) :=
      Real.rpow_pos_of_pos hPRealPos _
    have hKernelNonneg :
        0 <= Real.log (P : Real) * (P : Real) ^ (-(1 / 2 : Real)) :=
      mul_nonneg hLogPNonneg hRpowPos.le
    simpa only [Real.norm_eq_abs, abs_of_nonneg hHeight.1,
      abs_of_nonneg hKernelNonneg, mul_assoc] using hHeight.2
  exact hBigO.trans_isLittleO
    (Q90 hb)
theorem Qbs (P : Nat) :
    Robin1984.Q5x P = Nat.primesLE P := by
  ext p
  simp [Robin1984.Q5x, Nat.mem_primesLE]
theorem Qac (P : Nat) :
    0 < Q17 (P : Real) := by
  unfold Q17 Chebyshev.Q4y
  simp only [Nat.floor_natCast]
  apply Finset.prod_pos
  intro p hp
  have hpPrime : Nat.Prime p := Nat.prime_of_mem_primesLE hp
  have hpRealPos : 0 < (p : Real) := by exact_mod_cast hpPrime.pos
  have hpRealOne : (1 : Real) < (p : Real) := by exact_mod_cast hpPrime.one_lt
  exact sub_pos.mpr ((div_lt_one hpRealPos).2 hpRealOne)
theorem Q45
    (P : Nat) :
    Q44 (Nat.lcmUpto P) =
      -Real.log (Q17 (P : Real)) := by
  classical
  have hFactorNonzero : forall p, Membership.mem (Nat.primesLE P) p ->
      Not ((1 - 1 / (p : Real)) = 0) := by
    intro p hp
    have hpPrime : Nat.Prime p := Nat.prime_of_mem_primesLE hp
    have hpRealPos : 0 < (p : Real) := by exact_mod_cast hpPrime.pos
    have hpRealOne : (1 : Real) < (p : Real) := by exact_mod_cast hpPrime.one_lt
    exact (sub_pos.mpr ((div_lt_one hpRealPos).2 hpRealOne)).ne'
  unfold Q44
  rw [Finsupp.sum, Q1f,
    Qbs]
  unfold Q17 Chebyshev.Q4y
  simp only [Nat.floor_natCast]
  rw [Real.log_prod hFactorNonzero]
  unfold Qs
  rw [Finset.sum_neg_distrib]
  apply congrArg (fun z : Real => -z)
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Nat.cast_zero, zero_add, zpow_neg, zpow_one, one_div]
theorem Q81
    (P : Nat) (hTheta : 1 < Chebyshev.theta (P : Real)) :
    Qo (P : Real) =
      Real.eulerMascheroniConstant +
        Real.log (Real.log (Chebyshev.theta (P : Real))) +
          Real.log (Q17 (P : Real)) := by
  have hLogThetaPos : 0 < Real.log (Chebyshev.theta (P : Real)) :=
    Real.log_pos hTheta
  have hProductPos := Qac P
  unfold Qo Q78
  rw [Real.log_mul
    (mul_ne_zero (Real.exp_ne_zero _) hLogThetaPos.ne') hProductPos.ne']
  rw [Real.log_mul (Real.exp_ne_zero _) hLogThetaPos.ne']
  rw [Real.log_exp]
def Q5r (P : Nat) : Real :=
  Real.log (Q4e (Nat.lcmUpto P)) - Real.eulerMascheroniConstant -
    Real.log (Real.log (Real.log (Nat.lcmUpto P : Real)))
theorem Q6k
    (P : Nat) (hTheta : 1 < Chebyshev.theta (P : Real)) :
    Q5r P =
      -Qo (P : Real) - Q2s P -
        Qw (Nat.lcmUpto P) := by
  have hDecomp := Q6a
    (Nat.lcmUpto_ne_zero P)
  have hSaturation :=
    Q45 P
  rw [hSaturation] at hDecomp
  have hLogAbundancy :
      Real.log (Q4e (Nat.lcmUpto P)) =
        -Real.log (Q17 (P : Real)) -
          Qw (Nat.lcmUpto P) := by
    linarith
  have hNicolas :=
    Q81 P hTheta
  unfold Q5r Q2s
  rw [hLogAbundancy, hNicolas]
  rw [<- Chebyshev.psi_eq_log_lcmUpto P]
  ring
def Q77 (P : Nat) : Real :=
  Q2s P + Qw (Nat.lcmUpto P)
theorem Qa6
    {b : Real} (hb : b < 1 / 2) :
    Asymptotics.IsLittleO (Filter.atTop : Filter Nat)
      Q77 (fun P : Nat => (P : Real) ^ (-b)) := by
  have hTowerScale : Asymptotics.IsLittleO (Filter.atTop : Filter Nat)
      (fun P : Nat => (P : Real) ^ (-(1 / 2 : Real)))
      (fun P : Nat => (P : Real) ^ (-b)) :=
    (Q42 hb).natCast_atTop
  have hTower : Asymptotics.IsLittleO (Filter.atTop : Filter Nat)
      (fun P : Nat => Qw (Nat.lcmUpto P))
      (fun P : Nat => (P : Real) ^ (-b)) :=
    Q6f.trans_isLittleO
      hTowerScale
  unfold Q77
  exact (Qal hb).add hTower
def Q4n (x : Real) : Real :=
  Q5r (Nat.floor x)
theorem Q92
    {b : Real} (hb : b < 1 / 2) :
    Asymptotics.IsLittleO Filter.atTop
      (fun x : Real => Q77 (Nat.floor x))
      (fun x : Real => x ^ (-b)) := by
  have hComposed : Asymptotics.IsLittleO Filter.atTop
      (fun x : Real => Q77 (Nat.floor x))
      (fun x : Real => (Nat.floor x : Real) ^ (-b)) :=
    (Qa6 (b := b) hb).comp_tendsto
      tendsto_nat_floor_atTop
  have hFloorNonneg : Filter.Eventually
      (fun x : Real => 0 <= (Nat.floor x : Real)) Filter.atTop :=
    Filter.Eventually.of_forall (fun _ => by positivity)
  have hRealNonneg : Filter.Eventually (fun x : Real => 0 <= x) Filter.atTop :=
    Filter.eventually_ge_atTop 0
  have hScaleTheta : Asymptotics.IsTheta Filter.atTop
      (fun x : Real => (Nat.floor x : Real) ^ (-b))
      (fun x : Real => x ^ (-b)) :=
    Asymptotics.isEquivalent_nat_floor.isTheta.rpow hFloorNonneg hRealNonneg
  exact hComposed.trans_isBigO hScaleTheta.1
theorem Q2e.Qd0
    {g1 g2 h : Real -> Real}
    (hg : Q2e g1 h)
    (hEq : Filter.Eventually (fun x => g1 x = g2 x) Filter.atTop) :
    Q2e g2 h := by
  choose c hc hLarge using hg
  refine Exists.intro c (And.intro hc ?_)
  intro X
  choose Y hY using Filter.eventually_atTop.mp hEq
  choose x hx hMain using hLarge (max X Y)
  refine Exists.intro x (And.intro (le_trans (le_max_left X Y) hx) ?_)
  have hxY : Y <= x := le_trans (le_max_right X Y) hx
  rw [<- hY x hxY]
  exact hMain
theorem Q5c :
    Filter.Eventually
      (fun x : Real =>
        Q4n x =
          -Qo x - Q77 (Nat.floor x))
      Filter.atTop := by
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCoeffPos : 0 < Real.log 2 / 2 := div_pos hLogTwoPos (by norm_num)
  have hLinearTendsto : Filter.Tendsto
      (fun P : Nat => (Real.log 2 / 2) * (P : Real))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hCoeffPos
  have hCoeffAboveOne : Filter.Eventually
      (fun P : Nat => 1 < (Real.log 2 / 2) * (P : Real)) Filter.atTop :=
    hLinearTendsto.eventually_gt_atTop 1
  have hThetaNat : Filter.Eventually
      (fun P : Nat => 1 < Chebyshev.theta (P : Real)) Filter.atTop := by
    filter_upwards [Q3i,
      hCoeffAboveOne] with P hTheta hCoeff
    exact lt_of_lt_of_le hCoeff hTheta
  have hThetaFloor : Filter.Eventually
      (fun x : Real => 1 < Chebyshev.theta (Nat.floor x : Real)) Filter.atTop :=
    tendsto_nat_floor_atTop.eventually hThetaNat
  filter_upwards [hThetaFloor] with x hTheta
  have hIdentity :=
    Q6k
      (Nat.floor x) hTheta
  unfold Q4n Q77
  rw [hIdentity, Q9s]
  ring
theorem Q63
    {b : Real} (hb : b < 1 / 2)
    (hOmega : Qn Qo
      (fun x : Real => x ^ (-b))) :
    Q2e Q4n
      (fun x : Real => x ^ (-b)) := by
  unfold Qn Asymptotics.Qn at hOmega
  have hScalePos : Filter.Eventually
      (fun x : Real => 0 < x ^ (-b)) Filter.atTop := by
    filter_upwards [Filter.eventually_gt_atTop (0 : Real)] with x hx
    exact Real.rpow_pos_of_pos hx _
  have hLoss := Q92 (b := b) hb
  have hCombined := hOmega.add_isLittleO hScalePos hLoss.neg_left
  apply Q2e.Qd0 hCombined
  filter_upwards [Q5c]
    with x hIdentity
  rw [hIdentity]
  ring
theorem Q5n
    {b : Real}
    (hOmega : Q2e Q4n
      (fun x : Real => x ^ (-b))) :
    forall N : Nat, Exists fun P : Nat =>
      N <= P /\ 0 < Q5r P := by
  choose c hc hLarge using hOmega
  intro N
  choose x hx hExcursion using hLarge (max (N : Real) 1)
  have hxN : (N : Real) <= x := le_trans (le_max_left _ _) hx
  have hxOne : (1 : Real) <= x := le_trans (le_max_right _ _) hx
  have hxPos : 0 < x := lt_of_lt_of_le zero_lt_one hxOne
  let P := Nat.floor x
  have hNP : N <= P := (Nat.le_floor_iff hxPos.le).2 hxN
  have hScalePos : 0 < x ^ (-b) := Real.rpow_pos_of_pos hxPos _
  have hMarginFloor : 0 < Q4n x :=
    lt_of_lt_of_le (mul_pos hc hScalePos) hExcursion
  refine Exists.intro P (And.intro hNP ?_)
  exact hMarginFloor
theorem Qcn {P : Nat} (hP : 1 <= P) :
    P <= Nat.lcmUpto P := by
  apply Nat.le_of_dvd (Nat.lcmUpto_pos P)
  unfold Nat.lcmUpto
  simpa only [id_eq] using
    (Finset.dvd_lcm (s := Finset.Icc 1 P) (f := id)
      (Finset.mem_Icc.mpr (And.intro hP le_rfl)))
theorem Q7m
    {P : Nat} (hCut : 5040 < Nat.lcmUpto P)
    (hMargin : 0 < Q5r P) :
    Not (Robin1984.Core.Q4z (Nat.lcmUpto P)) := by
  let n := Nat.lcmUpto P
  have hnPos : 0 < n := Nat.lcmUpto_pos P
  have hBoundPos : 0 < Q2w n := Qb3 hCut
  have hAbundancyPos : 0 < Q4e n := Qdb hnPos
  have hLogBound := Qan hCut
  have hLogLt : Real.log (Q2w n) < Real.log (Q4e n) := by
    unfold Q5r at hMargin
    dsimp [n] at hBoundPos hAbundancyPos hLogBound
    rw [hLogBound]
    linarith
  have hExpLt := Real.exp_lt_exp.mpr hLogLt
  have hBoundLt : Q2w n < Q4e n := by
    rw [Real.exp_log hBoundPos, Real.exp_log hAbundancyPos] at hExpLt
    exact hExpLt
  intro hRobin
  have hRobinRatio :=
    (Q8t hnPos).mp hRobin
  exact (not_lt_of_ge hBoundLt.le) hRobinRatio
theorem Q4p
    {b : Real} (hb : b < 1 / 2)
    (hOmega : Qn Qo
      (fun x : Real => x ^ (-b))) :
    forall N : Nat, Exists fun P : Nat =>
      N <= P /\ 5040 < Nat.lcmUpto P /\
        Not (Robin1984.Core.Q4z (Nat.lcmUpto P)) := by
  have hMarginOmega :=
    Q63 hb hOmega
  intro N
  choose P hNP hMargin using
    Q5n hMarginOmega
      (max N 5041)
  have hNLe : N <= P := le_trans (le_max_left N 5041) hNP
  have hPMin : 5041 <= P := le_trans (le_max_right N 5041) hNP
  have hPPositive : 1 <= P := by omega
  have hPLcm : P <= Nat.lcmUpto P := Qcn hPPositive
  have hCut : 5040 < Nat.lcmUpto P := by omega
  exact Exists.intro P (And.intro hNLe (And.intro hCut
    (Q7m hCut hMargin)))
theorem Q7x
    {b : Real} (hb : b < 1 / 2)
    (hOmega : Qn Qo
      (fun x : Real => x ^ (-b))) :
    Not Robin1984.Core.Q7z := by
  intro hAll
  choose P _hP hCut hNot using
    Q4p
      hb hOmega 0
  exact hNot (hAll (Nat.lcmUpto P) hCut)
end
end Robin1984
end
section
namespace Robin1984
alias Q27 :=
  ProbabilityTheory.Q27
end Robin1984
end
section
namespace Robin1984
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
noncomputable section
theorem Q1n
    {Omega : Type*} [MeasurableSpace Omega]
    {X : Omega -> Real} {mu : Measure Omega}
    {l a r : Real}
    (hl : Membership.mem (integrableExpSet X mu) l)
    (hr : Membership.mem (integrableExpSet X mu) r)
    (hla : l < a) (har : a < r) :
    Membership.mem (interior (integrableExpSet X mu)) a :=
  ProbabilityTheory.Q1n
    hl hr hla har
theorem Q5p
    {Omega : Type*} [MeasurableSpace Omega]
    {X : Omega -> Real} {mu : Measure Omega}
    {b : Real} {H : Real -> Real}
    (hX : Filter.Eventually (fun w => 0 <= X w) (ae mu))
    (hNeg : forall a : Real, a < 0 ->
      Membership.mem (interior (integrableExpSet X mu)) a)
    (hH : forall sigma : Real, sigma < b -> AnalyticAt Real H sigma)
    (hEqNeg : forall a : Real, a < 0 -> mgf X mu a = H a) :
    Iio b <= interior (integrableExpSet X mu) := by
  intro sigma hSigma
  let E : Set Real := integrableExpSet X mu
  let A : Set Real := Set.inter E (Iic sigma)
  let l0 : Real := min (-1) (sigma - 1)
  have hl0Neg : l0 < 0 := by
    dsimp [l0]
    exact lt_of_le_of_lt (min_le_left (-1 : Real) (sigma - 1)) (by norm_num)
  have hl0Sigma : l0 <= sigma := by
    dsimp [l0]
    have hLe := min_le_right (-1 : Real) (sigma - 1)
    linarith
  have hl0E : Membership.mem E l0 := by
    exact interior_subset (hNeg l0 hl0Neg)
  have hANonempty : A.Nonempty :=
    Exists.intro l0 (And.intro hl0E hl0Sigma)
  have hABdd : BddAbove A := by
    exact Exists.intro sigma (fun y hy => hy.2)
  let c : Real := sSup A
  have hcSigma : c <= sigma := by
    dsimp [c]
    exact csSup_le hANonempty (fun y hy => hy.2)
  have hcB : c < b := lt_of_le_of_lt hcSigma hSigma
  have hBelow : forall a : Real, a < c ->
      Membership.mem (interior E) a := by
    intro a ha
    choose r hrA har using (lt_csSup_iff hABdd hANonempty).1 ha
    let l : Real := min (a - 1) (-1)
    have hlNeg : l < 0 := by
      dsimp [l]
      exact lt_of_le_of_lt (min_le_right (a - 1) (-1 : Real)) (by norm_num)
    have hla : l < a := by
      dsimp [l]
      have hLe := min_le_left (a - 1) (-1 : Real)
      linarith
    have hlE : Membership.mem E l := interior_subset (hNeg l hlNeg)
    exact Q1n
      hlE hrA.1 hla har
  have hMgfAnalytic : AnalyticOnNhd Real (mgf X mu) (Iio c) := by
    intro a ha
    exact analyticAt_mgf (hBelow a ha)
  have hContinuationAnalytic : AnalyticOnNhd Real H (Iio c) := by
    intro a ha
    exact hH a (lt_trans ha hcB)
  let z0 : Real := min (-1) (c - 1)
  have hz0Neg : z0 < 0 := by
    dsimp [z0]
    exact lt_of_le_of_lt (min_le_left (-1 : Real) (c - 1)) (by norm_num)
  have hz0C : z0 < c := by
    dsimp [z0]
    have hLe := min_le_right (-1 : Real) (c - 1)
    linarith
  have hEqNhd : Filter.EventuallyEq (nhds z0) (mgf X mu) H := by
    filter_upwards [Iio_mem_nhds hz0Neg] with a ha
    exact hEqNeg a ha
  have hEqOn : EqOn (mgf X mu) H (Iio c) :=
    hMgfAnalytic.eqOn_of_preconnected_of_eventuallyEq
      hContinuationAnalytic (convex_Iio c).isPreconnected hz0C hEqNhd
  have hEqBelow : forall a : Real, a < c -> mgf X mu a = H a := by
    intro a ha
    exact hEqOn ha
  choose t hct htE using
    Q27
      hX hBelow (hH c hcB) hEqBelow
  by_cases hSigmaT : sigma < t
  . let l : Real := min (sigma - 1) (-1)
    have hlNeg : l < 0 := by
      dsimp [l]
      exact lt_of_le_of_lt
        (min_le_right (sigma - 1) (-1 : Real)) (by norm_num)
    have hlSigma : l < sigma := by
      dsimp [l]
      have hLe := min_le_left (sigma - 1) (-1 : Real)
      linarith
    have hlE : Membership.mem E l := interior_subset (hNeg l hlNeg)
    exact Q1n
      hlE htE hlSigma hSigmaT
  . have htSigma : t <= sigma := le_of_not_gt hSigmaT
    have htA : Membership.mem A t := And.intro htE htSigma
    have htc : t <= c := by
      dsimp [c]
      exact le_csSup hABdd htA
    exact (not_lt_of_ge htc hct).elim
end
end Robin1984
end
section
namespace Robin1984
open Filter MeasureTheory ProbabilityTheory Set
noncomputable section
theorem Q1x
    {s : Complex} (hsZero : Not (s = 0))
    (hFactor : Not (Q6 s = 0)) :
    AnalyticAt Complex Q1 s := by
  unfold Q1
  exact (Q2u hsZero hFactor).sub
    (Q2b s)
theorem Q6o
    {sigma : Real} (hSigmaPos : 0 < sigma) (hSigma : sigma < 1 / 2) :
    Filter.Eventually (fun z : Complex => forall u : Real,
      Membership.mem (Icc (0 : Real) 1) u ->
        Not (Q6
          (((u + 1 : Real) : Complex) - z) = 0))
      (nhds (sigma : Complex)) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro u hu
  have hCenterPos : 0 < u + 1 - sigma := by
    linarith [hu.1]
  have hCenter : Not (Q6
      ((((u + 1 - sigma : Real) : Complex))) = 0) :=
    nicolasZetaPoleFactor_ne_zero_of_pos_real hCenterPos
  let G : Prod Complex Real -> Complex := fun p =>
    Q6 (((p.2 + 1 : Real) : Complex) - p.1)
  have hGContinuous : Continuous G := by
    dsimp [G]
    exact Qx.continuous.comp (by fun_prop)
  have hGCenter : Not (G ((sigma : Complex), u) = 0) := by
    dsimp [G]
    simpa using hCenter
  exact hGContinuous.continuousAt.eventually_ne hGCenter
theorem Qp
    {u : Real} (hu : 0 <= u) {z : Complex}
    (hzZero : Not (z = 0))
    (hShiftZero : Not ((((u + 1 : Real) : Complex) - z) = 0))
    (hFactor : Not (Q6
      (((u + 1 : Real) : Complex) - z) = 0)) :
    ContinuousAt (fun p : Prod Real Complex =>
      Q0 p.2 p.1) (u, z) := by
  let s0 : Complex := ((u + 1 : Real) : Complex)
  let s1 : Complex := s0 - z
  have hs0Pos : 0 < u + 1 := by linarith
  have hTail0 : AnalyticAt Complex
      Q1 s0 := by
    simpa [s0] using
      Q31 hs0Pos
  have hTail1 : AnalyticAt Complex
      Q1 s1 := by
    exact
      Q1x
        (by simpa [s1, s0] using hShiftZero)
        (by simpa [s1, s0] using hFactor)
  let S0 : Prod Real Complex -> Complex := fun p =>
    ((p.1 + 1 : Real) : Complex)
  let S1 : Prod Real Complex -> Complex := fun p => S0 p - p.2
  have hS0 : Continuous S0 := by
    dsimp [S0]
    fun_prop
  have hS1 : Continuous S1 := by
    dsimp [S1]
    exact hS0.sub continuous_snd
  have hTail0Comp : ContinuousAt (fun p : Prod Real Complex =>
      Q1 (S0 p)) (u, z) := by
    have hAt : ContinuousAt Q1
        (S0 (u, z)) := by
      simpa [S0, s0] using hTail0.continuousAt
    exact hAt.comp' hS0.continuousAt
  have hTail1Comp : ContinuousAt (fun p : Prod Real Complex =>
      Q1 (S1 p)) (u, z) := by
    have hAt : ContinuousAt Q1
        (S1 (u, z)) := by
      simpa [S1, S0, s1, s0] using hTail1.continuousAt
    exact hAt.comp' hS1.continuousAt
  have hPower : Continuous (fun p : Prod Real Complex =>
      (3 : Complex) ^ p.2) := by
    fun_prop
  let raw : Prod Real Complex -> Complex := fun p =>
    ((p.1 + 1 : Real) : Complex) * Inv.inv (p.2 - 0) *
      (Q3 p.1 p.2 -
        Q3 p.1 0)
  have hNumerator : ContinuousAt (fun p : Prod Real Complex =>
      Q3 p.1 p.2) (u, z) := by
    unfold Q3
    change ContinuousAt (fun p : Prod Real Complex =>
      Q1 (S1 p) -
        (3 : Complex) ^ p.2 *
          Q1 (S0 p)) (u, z)
    exact hTail1Comp.sub (hPower.continuousAt.mul hTail0Comp)
  have hNumeratorZero : ContinuousAt (fun p : Prod Real Complex =>
      Q3 p.1 0) (u, z) := by
    have hEq : (fun p : Prod Real Complex =>
        Q3 p.1 0) = fun _ => 0 := by
      funext p
      exact Q1j p.1
    rw [hEq]
    exact continuousAt_const
  have hRaw : ContinuousAt raw (u, z) := by
    dsimp [raw]
    have hInv : ContinuousAt (fun p : Prod Real Complex =>
        Inv.inv (p.2 - 0)) (u, z) := by
      have hDen : ContinuousAt (fun p : Prod Real Complex => p.2 - 0)
          (u, z) := continuousAt_snd.sub continuousAt_const
      have hDiv : ContinuousAt (fun p : Prod Real Complex =>
          (1 : Complex) / (p.2 - 0)) (u, z) :=
        continuousAt_const.div hDen (by simpa using hzZero)
      simpa [one_div] using hDiv
    have hU : Continuous (fun p : Prod Real Complex =>
        ((p.1 + 1 : Real) : Complex)) := by
      fun_prop
    exact (hU.continuousAt.mul hInv).mul
      (hNumerator.sub hNumeratorZero)
  have hSecondNe : Filter.Eventually
      (fun p : Prod Real Complex => Not (p.2 = 0)) (nhds (u, z)) := by
    have hSecondContinuous : ContinuousAt
        (fun p : Prod Real Complex => p.2) (u, z) := continuousAt_snd
    exact hSecondContinuous.eventually_ne hzZero
  have hEq : Filter.EventuallyEq (nhds (u, z))
      (fun p : Prod Real Complex =>
        Q0 p.2 p.1) raw := by
    filter_upwards [hSecondNe] with p hp
    unfold Q0 raw
    rw [dslope_of_ne _ hp]
    unfold slope
    simp only [smul_eq_mul, vsub_eq_sub]
    ring
  exact hRaw.congr_of_eventuallyEq hEq
theorem Q1a
    {u : Real} (hu : 0 <= u) {z : Complex}
    (hzZero : Not (z = 0))
    (hShiftZero : Not ((((u + 1 : Real) : Complex) - z) = 0))
    (hFactor : Not (Q6
      (((u + 1 : Real) : Complex) - z) = 0)) :
    AnalyticAt Complex (fun w : Complex =>
      Q0 w u) z := by
  let s0 : Complex := ((u + 1 : Real) : Complex)
  let s1 : Complex := s0 - z
  have hs0Pos : 0 < u + 1 := by linarith
  have hTail0 : AnalyticAt Complex
      Q1 s0 := by
    simpa [s0] using
      Q31 hs0Pos
  have hTail1 : AnalyticAt Complex
      Q1 s1 :=
    Q1x
      (by simpa [s1, s0] using hShiftZero)
      (by simpa [s1, s0] using hFactor)
  have hAffine : AnalyticAt Complex (fun w : Complex => s0 - w) z :=
    analyticAt_const.sub analyticAt_id
  have hShift : AnalyticAt Complex (fun w : Complex =>
      Q1 (s0 - w)) z := by
    have hComp := hTail1.comp_of_eq hAffine (by simp [s1])
    exact hComp.congr (Eventually.of_forall (fun _ => rfl))
  have hPower : AnalyticAt Complex (fun w : Complex =>
      (3 : Complex) ^ w) z := by
    have hDiff : Differentiable Complex (fun w : Complex =>
        (3 : Complex) ^ w) := by
      intro w
      exact DifferentiableAt.const_cpow differentiableAt_id
        (Or.inl (by norm_num))
    exact hDiff.analyticAt z
  have hNumerator : AnalyticAt Complex
      (Q3 u) z := by
    unfold Q3
    exact hShift.sub (hPower.mul analyticAt_const)
  let raw : Complex -> Complex := fun w =>
    ((u + 1 : Real) : Complex) *
      slope (Q3 u) 0 w
  have hRaw : AnalyticAt Complex raw z := by
    have hDifference : AnalyticAt Complex (fun w : Complex =>
        Q3 u w -
          Q3 u 0) z :=
      hNumerator.sub analyticAt_const
    have hDenominator : AnalyticAt Complex (fun w : Complex => w - 0) z :=
      analyticAt_id.sub analyticAt_const
    have hQuotient := hDifference.div hDenominator
      (sub_ne_zero.mpr hzZero)
    have hDiv : AnalyticAt Complex (fun w : Complex =>
        ((u + 1 : Real) : Complex) *
          ((Q3 u w -
            Q3 u 0) / (w - 0))) z :=
      analyticAt_const.mul hQuotient
    have hRawEq : Filter.EventuallyEq (nhds z) raw
        (fun w : Complex => ((u + 1 : Real) : Complex) *
          ((Q3 u w -
            Q3 u 0) / (w - 0))) :=
      Eventually.of_forall (fun w => by
        unfold raw slope
        simp only [smul_eq_mul, vsub_eq_sub, div_eq_mul_inv]
        ring)
    exact (analyticAt_congr hRawEq).mpr hDiv
  have hEq : Filter.EventuallyEq (nhds z)
      (fun w : Complex => Q0 w u) raw := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hzZero] with w hw
    unfold Q0 raw
    rw [dslope_of_ne _ hw]
  exact (analyticAt_congr hEq).mpr hRaw
theorem Q5y
    {sigma : Real} (hSigmaPos : 0 < sigma) (hSigma : sigma < 1 / 2) :
    Exists fun R : Real => And (0 < R)
      (forall z : Complex,
        Membership.mem (Metric.ball (sigma : Complex) R) z ->
          And (Not (z = 0))
            (And (dist z (sigma : Complex) < 1 / 4)
              (forall u : Real, Membership.mem (Icc (0 : Real) 1) u ->
                Not (Q6
                  (((u + 1 : Real) : Complex) - z) = 0)))) := by
  have hTube := Q6o
    hSigmaPos hSigma
  have hSigmaNe : Not ((sigma : Complex) = 0) :=
    Complex.ofReal_ne_zero.mpr hSigmaPos.ne'
  have hZero : Filter.Eventually (fun z : Complex => Not (z = 0))
      (nhds (sigma : Complex)) :=
    continuousAt_id.eventually_ne hSigmaNe
  have hNear : Filter.Eventually (fun z : Complex =>
      dist z (sigma : Complex) < 1 / 4) (nhds (sigma : Complex)) := by
    exact Metric.ball_mem_nhds (sigma : Complex) (by norm_num)
  have hAll := (hTube.and hZero).and hNear
  choose R hRPos hR using Metric.mem_nhds_iff.1 hAll
  refine Exists.intro R (And.intro hRPos ?_)
  intro z hz
  have hAt := hR hz
  exact And.intro hAt.1.2 (And.intro hAt.2 hAt.1.1)
theorem Q9i
    {sigma : Real} (hSigmaPos : 0 < sigma) (hSigma : sigma < 1 / 2) :
    Exists fun R : Real => Exists fun M : Real =>
      And (0 < R) (And (0 <= M)
        (And
          (forall z : Complex,
            Membership.mem (Metric.ball (sigma : Complex) R) z ->
              And (Not (z = 0))
                (And (dist z (sigma : Complex) < 1 / 4)
                  (forall u : Real,
                    Membership.mem (Icc (0 : Real) 1) u ->
                      Not (Q6
                        (((u + 1 : Real) : Complex) - z) = 0))))
          (forall u : Real, Membership.mem (Icc (0 : Real) 1) u ->
            forall z : Complex,
              Membership.mem
                (Metric.closedBall (sigma : Complex) (R / 2)) z ->
                norm (Q0 z u) <= M))) := by
  choose R hRPos hR using
    Q5y hSigmaPos hSigma
  let K : Set (Prod Real Complex) := fun p =>
    And (Membership.mem (Icc (0 : Real) 1) p.1)
      (Membership.mem
        (Metric.closedBall (sigma : Complex) (R / 2)) p.2)
  let F : Prod Real Complex -> Complex := fun p =>
    Q0 p.2 p.1
  have hKCompact : IsCompact K := by
    dsimp [K]
    exact (isCompact_Icc : IsCompact (Icc (0 : Real) 1)).prod
      (isCompact_closedBall (sigma : Complex) (R / 2))
  have hKNonempty : K.Nonempty := by
    refine Exists.intro ((0 : Real), (sigma : Complex)) ?_
    dsimp [K]
    exact And.intro (And.intro le_rfl zero_le_one)
      (Metric.mem_closedBall_self (by linarith))
  have hContinuous : ContinuousOn F K := by
    apply continuousOn_of_forall_continuousAt
    intro p hp
    have hpU : Membership.mem (Icc (0 : Real) 1) p.1 := hp.1
    have hpZClosed : Membership.mem
        (Metric.closedBall (sigma : Complex) (R / 2)) p.2 := hp.2
    have hpZBall : Membership.mem
        (Metric.ball (sigma : Complex) R) p.2 := by
      rw [Metric.mem_closedBall] at hpZClosed
      rw [Metric.mem_ball]
      linarith
    have hpGood := hR p.2 hpZBall
    have hReDiff : abs (p.2.re - sigma) <=
        dist p.2 (sigma : Complex) := by
      rw [dist_eq_norm]
      simpa using Complex.abs_re_le_norm (p.2 - (sigma : Complex))
    have hpZRe : p.2.re < sigma + 1 / 4 := by
      have hAbs : abs (p.2.re - sigma) < 1 / 4 :=
        lt_of_le_of_lt hReDiff hpGood.2.1
      have hUpper : p.2.re - sigma < 1 / 4 :=
        lt_of_le_of_lt (le_abs_self _) hAbs
      linarith
    have hShiftZero : Not
        ((((p.1 + 1 : Real) : Complex) - p.2) = 0) := by
      intro hZero
      have hReZero := congrArg Complex.re hZero
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hReZero
      linarith [hpU.1]
    exact Qp
      hpU.1 hpGood.1 hShiftZero (hpGood.2.2 p.1 hpU)
  choose p hpK hpMax using hKCompact.exists_isMaxOn hKNonempty hContinuous.norm
  let M : Real := norm (F p)
  refine Exists.intro R (Exists.intro M
    (And.intro hRPos (And.intro (norm_nonneg _) (And.intro hR ?_))))
  intro u hu z hz
  have hPair : K (u, z) := by
    dsimp [K]
    exact And.intro hu hz
  have hBound := hpMax hPair
  simpa [M, F] using hBound
theorem Q11
    {sigma R : Real} (hSigma : sigma < 1 / 2) (hRPos : 0 < R)
    (hGood : forall z : Complex,
      Membership.mem (Metric.ball (sigma : Complex) R) z ->
        And (Not (z = 0))
          (And (dist z (sigma : Complex) < 1 / 4)
            (forall u : Real, Membership.mem (Icc (0 : Real) 1) u ->
              Not (Q6
                (((u + 1 : Real) : Complex) - z) = 0))))
    {z : Complex}
    (hz : Membership.mem
      (Metric.closedBall (sigma : Complex) (R / 2)) z) :
    ContinuousOn (fun u : Real =>
      Q0 z u) (Icc (0 : Real) 1) := by
  have hzBall : Membership.mem
      (Metric.ball (sigma : Complex) R) z := by
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    linarith
  have hzGood := hGood z hzBall
  have hReDiff : abs (z.re - sigma) <= dist z (sigma : Complex) := by
    rw [dist_eq_norm]
    simpa using Complex.abs_re_le_norm (z - (sigma : Complex))
  have hzRe : z.re < sigma + 1 / 4 := by
    have hAbs : abs (z.re - sigma) < 1 / 4 :=
      lt_of_le_of_lt hReDiff hzGood.2.1
    have hUpper : z.re - sigma < 1 / 4 :=
      lt_of_le_of_lt (le_abs_self _) hAbs
    linarith
  intro u hu
  have hShiftZero : Not ((((u + 1 : Real) : Complex) - z) = 0) := by
    intro hZero
    have hReZero := congrArg Complex.re hZero
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hReZero
    linarith [hu.1]
  have hJoint := Qp
    hu.1 hzGood.1 hShiftZero (hzGood.2.2 u hu)
  have hEmbed : ContinuousAt (fun v : Real => (v, z)) u := by
    fun_prop
  have hComp := hJoint.comp_of_eq hEmbed (by rfl)
  have hAt : ContinuousAt (fun v : Real =>
      Q0 z v) u := by
    simpa [Function.comp_def] using hComp
  exact hAt.continuousWithinAt
def Q4 (R : Real) (n : Nat) : Complex :=
  (R : Complex) * Qh n
theorem Q38
    {R : Real} (hRPos : 0 < R) (n : Nat) :
    Not (Q4 R n = 0) := by
  unfold Q4
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hRPos.ne')
    (Q5l n)
theorem Q37
    {R : Real} (hRPos : 0 < R) (n : Nat) :
    norm (Q4 R n) <= R / 8 := by
  unfold Q4
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRPos]
  calc
    R * norm (Qh n) <= R * (1 / 8 : Real) :=
      mul_le_mul_of_nonneg_left (Q5h n) hRPos.le
    _ = R / 8 := by ring
theorem Q2q
    (R : Real) :
    Tendsto (Q4 R) atTop
      (nhds (0 : Complex)) := by
  have hConst : Tendsto (fun _ : Nat => (R : Complex)) atTop
      (nhds (R : Complex)) := tendsto_const_nhds
  have h := hConst.mul Q41
  unfold Q4
  simpa using h
theorem Q1s
    {sigma R : Real} (hSigma : sigma < 1 / 2) (hRPos : 0 < R)
    (hGood : forall z : Complex,
      Membership.mem (Metric.ball (sigma : Complex) R) z ->
        And (Not (z = 0))
          (And (dist z (sigma : Complex) < 1 / 4)
            (forall u : Real, Membership.mem (Icc (0 : Real) 1) u ->
              Not (Q6
                (((u + 1 : Real) : Complex) - z) = 0))))
    {u : Real} (hu : Membership.mem (Icc (0 : Real) 1) u)
    {z : Complex}
    (hz : Membership.mem
      (Metric.closedBall (sigma : Complex) (R / 2)) z) :
    AnalyticAt Complex (fun w : Complex =>
      Q0 w u) z := by
  have hzBall : Membership.mem
      (Metric.ball (sigma : Complex) R) z := by
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    linarith
  have hzGood := hGood z hzBall
  have hReDiff : abs (z.re - sigma) <= dist z (sigma : Complex) := by
    rw [dist_eq_norm]
    simpa using Complex.abs_re_le_norm (z - (sigma : Complex))
  have hzRe : z.re < sigma + 1 / 4 := by
    have hAbs : abs (z.re - sigma) < 1 / 4 :=
      lt_of_le_of_lt hReDiff hzGood.2.1
    have hUpper : z.re - sigma < 1 / 4 :=
      lt_of_le_of_lt (le_abs_self _) hAbs
    linarith
  have hShiftZero : Not ((((u + 1 : Real) : Complex) - z) = 0) := by
    intro hZero
    have hReZero := congrArg Complex.re hZero
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hReZero
    linarith [hu.1]
  exact
    Q1a
      hu.1 hzGood.1 hShiftZero (hzGood.2.2 u hu)
theorem Q3v
    {sigma R : Real} (hSigma : sigma < 1 / 2) (hRPos : 0 < R)
    (hGood : forall z : Complex,
      Membership.mem (Metric.ball (sigma : Complex) R) z ->
        And (Not (z = 0))
          (And (dist z (sigma : Complex) < 1 / 4)
            (forall u : Real, Membership.mem (Icc (0 : Real) 1) u ->
              Not (Q6
                (((u + 1 : Real) : Complex) - z) = 0))))
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (sigma : Complex) (R / 4)) z) :
    AEStronglyMeasurable (fun u : Real =>
      deriv (fun w : Complex =>
        Q0 w u) z)
      (volume.restrict (Ioc (0 : Real) 1)) := by
  let slopeSeq : Nat -> Real -> Complex := fun n : Nat => fun u : Real =>
    slope (fun w : Complex => Q0 w u)
      z (z + Q4 R n)
  have hzDist : dist z (sigma : Complex) < R / 4 := by
    simpa [Metric.mem_ball] using hz
  have hzClosed : Membership.mem
      (Metric.closedBall (sigma : Complex) (R / 2)) z := by
    rw [Metric.mem_closedBall]
    linarith
  have hShiftClosed : forall n : Nat, Membership.mem
      (Metric.closedBall (sigma : Complex) (R / 2))
      (z + Q4 R n) := by
    intro n
    rw [Metric.mem_closedBall]
    calc
      dist (z + Q4 R n) (sigma : Complex) <=
          dist (z + Q4 R n) z +
            dist z (sigma : Complex) :=
        dist_triangle _ z _
      _ = norm (Q4 R n) +
            dist z (sigma : Complex) := by
        rw [dist_eq_norm]
        simp
      _ <= R / 8 + R / 4 :=
        (add_lt_add_of_le_of_lt
          (Q37 hRPos n) hzDist).le
      _ <= R / 2 := by linarith
  have hMeas : forall n : Nat, AEMeasurable (slopeSeq n)
      (volume.restrict (Ioc (0 : Real) 1)) := by
    intro n
    have hShift :=
      (Q11
        hSigma hRPos hGood (hShiftClosed n)).mono Ioc_subset_Icc_self
    have hBase :=
      (Q11
        hSigma hRPos hGood hzClosed).mono Ioc_subset_Icc_self
    have hShiftMeas : AEStronglyMeasurable
        (fun u : Real => Q0
          (z + Q4 R n) u)
        (volume.restrict (Ioc (0 : Real) 1)) :=
      hShift.aestronglyMeasurable measurableSet_Ioc
    have hBaseMeas : AEStronglyMeasurable
        (fun u : Real => Q0 z u)
        (volume.restrict (Ioc (0 : Real) 1)) :=
      hBase.aestronglyMeasurable measurableSet_Ioc
    have hEq : slopeSeq n = fun u : Real =>
        Inv.inv ((z + Q4 R n) - z) *
          (Q0
              (z + Q4 R n) u -
            Q0 z u) := by
      funext u
      dsimp [slopeSeq]
      unfold slope
      simp only [smul_eq_mul, vsub_eq_sub]
    rw [hEq]
    exact ((hShiftMeas.sub hBaseMeas).const_mul
      (Inv.inv ((z + Q4 R n) - z))).aemeasurable
  have hStepWithin : Tendsto (Q4 R) atTop
      (nhdsWithin (0 : Complex) (Set.compl {(0 : Complex)})) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact And.intro (Q2q R)
      (Eventually.of_forall (fun n : Nat =>
        Set.mem_compl_singleton_iff.mpr
          (Q38 hRPos n)))
  have hTendsto : Filter.Eventually
      (fun u : Real => Tendsto (fun n : Nat => slopeSeq n u) atTop
        (nhds (deriv (fun w : Complex =>
          Q0 w u) z)))
      (ae (volume.restrict (Ioc (0 : Real) 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have huIcc : Membership.mem (Icc (0 : Real) 1) u :=
      Ioc_subset_Icc_self hu
    have hDiffAt : DifferentiableAt Complex
        (fun w : Complex => Q0 w u) z :=
      (Q1s
        hSigma hRPos hGood huIcc hzClosed).differentiableAt
    have hSlope := hDiffAt.hasDerivAt.tendsto_slope_zero.comp hStepWithin
    change Tendsto (fun n : Nat =>
      Inv.inv (Q4 R n) *
        (Q0
            (z + Q4 R n) u -
          Q0 z u))
      atTop (nhds (deriv (fun w : Complex =>
        Q0 w u) z)) at hSlope
    dsimp [slopeSeq]
    unfold slope
    simp only [smul_eq_mul, vsub_eq_sub, add_sub_cancel_left]
    exact hSlope
  exact
    (aemeasurable_of_tendsto_metrizable_ae' hMeas hTendsto).aestronglyMeasurable
theorem Q5e
    {sigma R M : Real} (hSigma : sigma < 1 / 2) (hRPos : 0 < R)
    (hMNonneg : 0 <= M)
    (hGood : forall z : Complex,
      Membership.mem (Metric.ball (sigma : Complex) R) z ->
        And (Not (z = 0))
          (And (dist z (sigma : Complex) < 1 / 4)
            (forall u : Real, Membership.mem (Icc (0 : Real) 1) u ->
              Not (Q6
                (((u + 1 : Real) : Complex) - z) = 0))))
    (hKernelBound : forall u : Real,
      Membership.mem (Icc (0 : Real) 1) u ->
        forall z : Complex,
          Membership.mem
            (Metric.closedBall (sigma : Complex) (R / 2)) z ->
            norm (Q0 z u) <= M)
    {u : Real} (hu : Membership.mem (Icc (0 : Real) 1) u)
    {z : Complex}
    (hz : Membership.mem
      (Metric.ball (sigma : Complex) (R / 4)) z) :
    norm (deriv (fun w : Complex =>
      Q0 w u) z) <= 8 * M / R := by
  let f : Complex -> Complex := fun w =>
    Q0 w u
  let r : Real := R / 4
  have hzDist : dist z (sigma : Complex) < R / 4 := by
    simpa [Metric.mem_ball] using hz
  have hSmallSubset : Metric.ball z r <=
      Metric.closedBall (sigma : Complex) (R / 2) := by
    intro w hw
    rw [Metric.mem_ball] at hw
    rw [Metric.mem_closedBall]
    calc
      dist w (sigma : Complex) <= dist w z + dist z (sigma : Complex) :=
        dist_triangle _ z _
      _ <= R / 4 + R / 4 := by
        dsimp [r] at hw
        exact (add_lt_add hw hzDist).le
      _ <= R / 2 := by linarith
  have hzClosed : Membership.mem
      (Metric.closedBall (sigma : Complex) (R / 2)) z := by
    apply hSmallSubset
    exact Metric.mem_ball_self (by dsimp [r]; linarith)
  have hDiff : DifferentiableOn Complex f (Metric.ball z r) := by
    intro w hw
    exact
      (Q1s
        hSigma hRPos hGood hu (hSmallSubset hw)).differentiableAt.differentiableWithinAt
  have hMaps : MapsTo f (Metric.ball z r)
      (Metric.closedBall (f z) (2 * M)) := by
    intro w hw
    have hwBound : norm (f w) <= M := by
      dsimp [f]
      exact hKernelBound u hu w (hSmallSubset hw)
    have hzBound : norm (f z) <= M := by
      dsimp [f]
      exact hKernelBound u hu z hzClosed
    rw [Metric.mem_closedBall]
    calc
      dist (f w) (f z) <= norm (f w) + norm (f z) := by
        simpa [dist_eq_norm] using norm_sub_le (f w) (f z)
      _ <= M + M := add_le_add hwBound hzBound
      _ = 2 * M := by ring
  have hCauchy := Complex.norm_deriv_le_div_of_mapsTo_ball
    hDiff hMaps (by dsimp [r]; linarith)
  change norm (deriv f z) <= 8 * M / R
  calc
    norm (deriv f z) <= (2 * M) / r := hCauchy
    _ = 8 * M / R := by
      dsimp [r]
      field_simp [hRPos.ne']
      ring
theorem Q4g
    {sigma : Real} (hSigmaPos : 0 < sigma) (hSigma : sigma < 1 / 2) :
    AnalyticAt Complex Qa
      (sigma : Complex) := by
  choose R M hRPos hMNonneg hGood hKernelBound using
    Q9i hSigmaPos hSigma
  let s : Set Complex := Metric.ball (sigma : Complex) (R / 4)
  have hHasDeriv : forall z : Complex, Membership.mem s z ->
      HasDerivAt Qa
        (integral (volume.restrict (Ioc (0 : Real) 1)) (fun u : Real =>
          deriv (fun w : Complex =>
            Q0 w u) z)) z := by
    intro z hz
    let F : Complex -> Real -> Complex := fun w => fun u =>
      Q0 w u
    let F' : Complex -> Real -> Complex := fun w => fun u =>
      deriv (fun v : Complex => Q0 v u) w
    have hsNhd : Membership.mem (nhds z) s := by
      dsimp [s] at hz
      exact Metric.isOpen_ball.mem_nhds hz
    have hFMeas : Filter.Eventually
        (fun w : Complex => AEStronglyMeasurable (F w)
          (volume.restrict (Ioc (0 : Real) 1))) (nhds z) := by
      filter_upwards [hsNhd] with w hw
      have hwDist : dist w (sigma : Complex) < R / 4 := by
        simpa [s, Metric.mem_ball] using hw
      have hwClosed : Membership.mem
          (Metric.closedBall (sigma : Complex) (R / 2)) w := by
        rw [Metric.mem_closedBall]
        linarith
      have hCont :=
        (Q11
          hSigma hRPos hGood hwClosed).mono Ioc_subset_Icc_self
      dsimp [F]
      exact hCont.aestronglyMeasurable measurableSet_Ioc
    have hzDist : dist z (sigma : Complex) < R / 4 := by
      simpa [s, Metric.mem_ball] using hz
    have hzClosed : Membership.mem
        (Metric.closedBall (sigma : Complex) (R / 2)) z := by
      rw [Metric.mem_closedBall]
      linarith
    have hFInt : Integrable (F z)
        (volume.restrict (Ioc (0 : Real) 1)) := by
      have hCont :=
        Q11
          hSigma hRPos hGood hzClosed
      have hInt : IntegrableOn (fun u : Real =>
          Q0 z u) (Icc (0 : Real) 1) :=
        by
          apply ContinuousOn.integrableOn_compact isCompact_Icc
          exact hCont
      exact (hInt.mono_set Ioc_subset_Icc_self)
    have hF'Meas : AEStronglyMeasurable (F' z)
        (volume.restrict (Ioc (0 : Real) 1)) := by
      dsimp [F']
      exact
        Q3v
          hSigma hRPos hGood (by simpa [s] using hz)
    have hBound : Filter.Eventually
        (fun u : Real => forall w : Complex, Membership.mem s w ->
          norm (F' w u) <= 8 * M / R)
        (ae (volume.restrict (Ioc (0 : Real) 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      intro w hw
      have huIcc : Membership.mem (Icc (0 : Real) 1) u :=
        Ioc_subset_Icc_self hu
      dsimp [F']
      exact Q5e
        hSigma hRPos hMNonneg hGood hKernelBound huIcc
          (by simpa [s] using hw)
    have hBoundInt : IntegrableOn (fun _ : Real => 8 * M / R)
        (Ioc (0 : Real) 1) := by
      have hInt : IntegrableOn (fun _ : Real => 8 * M / R)
          (Icc (0 : Real) 1) := by
        apply ContinuousOn.integrableOn_compact isCompact_Icc
        exact continuousOn_const
      exact hInt.mono_set Ioc_subset_Icc_self
    have hDiff : Filter.Eventually
        (fun u : Real => forall w : Complex, Membership.mem s w ->
          HasDerivAt (fun v : Complex => F v u) (F' w u) w)
        (ae (volume.restrict (Ioc (0 : Real) 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      intro w hw
      have huIcc : Membership.mem (Icc (0 : Real) 1) u :=
        Ioc_subset_Icc_self hu
      have hwDist : dist w (sigma : Complex) < R / 4 := by
        simpa [s, Metric.mem_ball] using hw
      have hwClosed : Membership.mem
          (Metric.closedBall (sigma : Complex) (R / 2)) w := by
        rw [Metric.mem_closedBall]
        linarith
      have hAt :=
        Q1s
          hSigma hRPos hGood huIcc hwClosed
      dsimp [F, F']
      exact hAt.differentiableAt.hasDerivAt
    have hMain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := fun _ : Real => 8 * M / R)
      hsNhd hFMeas hFInt hF'Meas hBound hBoundInt hDiff
    unfold Qa
    simpa [F, F'] using hMain.2
  have hDiffOn : DifferentiableOn Complex
      Qa s := by
    intro z hz
    exact (hHasDeriv z hz).differentiableAt.differentiableWithinAt
  apply hDiffOn.analyticAt
  dsimp [s]
  exact Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self (by linarith : 0 < R / 4))
theorem Q3r
    {sigma : Real} (hSigmaPos : 0 < sigma) (hSigma : sigma < 1 / 2) :
    Filter.Eventually (fun z : Complex =>
      IntegrableOn (fun u : Real =>
        Q0 z u) (Ioc (0 : Real) 1))
      (nhds (sigma : Complex)) := by
  choose R hRPos hGood using
    Q5y hSigmaPos hSigma
  have hBall : Membership.mem (nhds (sigma : Complex))
      (Metric.ball (sigma : Complex) (R / 2)) :=
    Metric.ball_mem_nhds _ (by linarith)
  filter_upwards [hBall] with z hz
  have hzClosed : Membership.mem
      (Metric.closedBall (sigma : Complex) (R / 2)) z :=
    Metric.ball_subset_closedBall hz
  have hCont :=
    Q11
      hSigma hRPos hGood hzClosed
  have hInt : IntegrableOn (fun u : Real =>
      Q0 z u) (Icc (0 : Real) 1) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact hCont
  exact hInt.mono_set Ioc_subset_Icc_self
theorem Q3w
    {sigma : Real} (hSigmaPos : 0 < sigma) (hSigma : sigma < 1 / 2) :
    Filter.EventuallyEq (nhds (sigma : Complex))
      Qd
      (fun z : Complex =>
        Qa z +
          Q9 z) := by
  have hCompact :=
    Q3r
      hSigmaPos hSigma
  have hSigmaHalf : Membership.mem
      (Metric.ball (0 : Complex) (1 / 2 : Real)) (sigma : Complex) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hSigmaPos]
    exact hSigma
  have hHalf : Membership.mem (nhds (sigma : Complex))
      (Metric.ball (0 : Complex) (1 / 2 : Real)) :=
    Metric.isOpen_ball.mem_nhds hSigmaHalf
  filter_upwards [hCompact, hHalf] with z hCompactInt hzHalf
  have hLargeInt :=
    Q32 hzHalf
  unfold Qd
    Qa
    Q9
  rw [<- Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : Real) <= 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
  . exact hCompactInt
  . exact hLargeInt
theorem Q5g
    {sigma : Real} (hSigmaPos : 0 < sigma) (hSigma : sigma < 1 / 2) :
    AnalyticAt Complex Qd
      (sigma : Complex) := by
  have hCompact :=
    Q4g
      hSigmaPos hSigma
  have hLarge :=
    Q4o
      hSigmaPos hSigma
  have hSum : AnalyticAt Complex (fun z : Complex =>
      Qa z +
        Q9 z) (sigma : Complex) :=
    hCompact.add hLarge
  have hEq :=
    Q3w
      hSigmaPos hSigma
  exact (analyticAt_congr hEq).mpr hSum
theorem Q7a
    {sigma : Real} (hSigmaPos : 0 < sigma) (hSigma : sigma < 1 / 2) :
    AnalyticAt Real Q14 sigma := by
  unfold Q14
  exact Q23
    (Q5g
      hSigmaPos hSigma)
variable [RS_prime.pntFact] in
theorem Q5f
    {X b sigma : Real} (hX : 3 <= X) (hSigmaPos : 0 < sigma)
    (hSigmaHalf : sigma < 1 / 2) (hSigmaB : sigma < b) :
    AnalyticAt Real (Qi X b)
      sigma := by
  have hShift : AnalyticAt Real Q14 sigma :=
    Q7a
      hSigmaPos hSigmaHalf
  have hStartup : AnalyticAt Real
      (fun a : Real =>
        Complex.re (Qr X (a : Complex))) sigma :=
    Q23
      (Q2f hX (sigma : Complex))
  have hRpow : AnalyticAt Real
      (Q10 X b) sigma :=
    Q48
      (lt_of_lt_of_le (by norm_num) hX) hSigmaB
  unfold Qi
  exact (hShift.sub hStartup).add hRpow
variable [RS_prime.pntFact] in
theorem Q5d
    {X b sigma : Real} (hX : 3 <= X) (hb : 0 < b)
    (hPos : forall x : Real, X < x ->
      0 <= Q8 b x)
    (hSigma : sigma < 0) :
    AnalyticAt Real (Qi X b)
      sigma := by
  have hBelow : forall a : Real, a < 0 ->
      IntegrableOn (fun x : Real =>
        x ^ (a - 1) * Q8 b x) (Ioi X) := by
    intro a ha
    exact Q4f hX hb ha
  have hInterior : Membership.mem
      (interior (integrableExpSet (fun x : Real => Real.log x)
        (Qe X b))) sigma :=
    Q3f
      hX hPos hBelow sigma hSigma
  have hMgf : AnalyticAt Real
      (mgf (fun x : Real => Real.log x)
        (Qe X b)) sigma :=
    analyticAt_mgf hInterior
  have hEq : Filter.EventuallyEq (nhds sigma)
      (mgf (fun x : Real => Real.log x)
        (Qe X b))
      (Qi X b) := by
    filter_upwards [Iio_mem_nhds hSigma] with a ha
    rw [Q4a hX hPos]
    calc
      Q2k X b a =
          Q1h X b a :=
        Q3s hX hb ha
      _ = Qi X b a :=
        (Q2x
          hX ha).symm
  exact (analyticAt_congr hEq).mp hMgf
variable [RS_prime.pntFact] in
theorem Q5u
    {X b sigma : Real} (hX : 3 <= X) (hb : 0 < b)
    (hbHalf : b <= 1 / 2)
    (hPos : forall x : Real, X < x ->
      0 <= Q8 b x)
    (hSigma : sigma < b) :
    AnalyticAt Real (Qi X b)
      sigma := by
  rcases lt_trichotomy sigma 0 with hSigmaNeg | hSigmaZero | hSigmaPos
  . exact Q5d
      hX hb hPos hSigmaNeg
  . subst sigma
    exact Q59 hX hb
  . exact Q5f
      hX hSigmaPos (lt_of_lt_of_le hSigma hbHalf) hSigma
variable [RS_prime.pntFact] in
theorem Q54
    {X b : Real} (hX : 3 <= X) (hb : 0 < b) (hbHalf : b <= 1 / 2)
    (hPos : forall x : Real, X < x ->
      0 <= Q8 b x) :
    Iio b <= interior
      (integrableExpSet (fun x : Real => Real.log x)
        (Qe X b)) := by
  have hBelow : forall a : Real, a < 0 ->
      IntegrableOn (fun x : Real =>
        x ^ (a - 1) * Q8 b x) (Ioi X) := by
    intro a ha
    exact Q4f hX hb ha
  have hNeg : forall a : Real, a < 0 -> Membership.mem
      (interior (integrableExpSet (fun x : Real => Real.log x)
        (Qe X b))) a :=
    Q3f
      hX hPos hBelow
  have hAnalytic : forall sigma : Real, sigma < b ->
      AnalyticAt Real (Qi X b)
        sigma := by
    intro sigma hSigma
    exact Q5u
      hX hb hbHalf hPos hSigma
  have hEqNeg : forall a : Real, a < 0 ->
      mgf (fun x : Real => Real.log x)
          (Qe X b) a =
        Qi X b a := by
    intro a ha
    rw [Q4a hX hPos]
    calc
      Q2k X b a =
          Q1h X b a :=
        Q3s hX hb ha
      _ = Qi X b a :=
        (Q2x
          hX ha).symm
  exact Q5p
    (Q9c hX) hNeg hAnalytic hEqNeg
end
end Robin1984
end
section
namespace Robin1984
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
noncomputable section
variable [RS_prime.pntFact] in
theorem Q47
    {X b : Real} (hX : 3 <= X) (hb : 0 < b) (hbHalf : b <= 1 / 2)
    (hPos : forall x : Real, X < x ->
      0 <= Q8 b x)
    {z : Complex} (hz : z.re < b) :
    AnalyticAt Complex
      (complexMGF (fun x : Real => Real.log x)
        (Qe X b)) z := by
  apply analyticAt_complexMGF
  exact Q54
    hX hb hbHalf hPos hz
variable [RS_prime.pntFact] in
theorem Q4i
    {b : Real} (hb : 0 < b) (hbHalf : b <= 1 / 2)
    (hNot : Not (Qn Qf
      (fun x : Real => x ^ (-b)))) :
    Exists fun X : Real => And (3 <= X)
      (And (forall x : Real, X < x ->
        0 <= Q8 b x)
        (forall z : Complex, z.re < b ->
          AnalyticAt Complex
            (complexMGF (fun x : Real => Real.log x)
              (Qe X b)) z)) := by
  choose X hX hPos using Q9m hNot
  exact Exists.intro X (And.intro hX (And.intro hPos (fun z hz =>
    Q47
      hX hb hbHalf hPos hz)))
theorem Qu
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hRePos : 0 < rho.re) (hReLt : rho.re < 1) :
    Not (rho.im = 0) := by
  intro hIm
  have hEq : rho = (rho.re : Complex) := by
    apply Complex.ext
    . simp
    . simpa using hIm
  rw [hEq] at hZero
  exact (riemannZeta_real_ne_zero_of_mem_Ioo_zero_one
    (And.intro hRePos hReLt)) hZero
theorem Q8u
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOne : rho.re < 1) :
    Exists fun rhoMax : Complex =>
      And (riemannZeta rhoMax = 0)
        (And ((1 / 2 : Real) < rhoMax.re)
          (And (rhoMax.re < 1)
            (And (rhoMax.im = rho.im)
              (forall v : Real, 0 < v ->
                Not (riemannZeta (rhoMax + (v : Complex)) = 0))))) := by
  have hIm : Not (rho.im = 0) :=
    Qu hZero
      (lt_trans (by norm_num) hHalf) hOne
  let linePoint : Real -> Complex := fun r : Real =>
    (r : Complex) + (rho.im : Complex) * Complex.I
  let S : Set Real := Set.inter (Icc rho.re 1)
    {r : Real | Q6 (linePoint r) = 0}
  have hLineContinuous : Continuous linePoint := by
    dsimp [linePoint]
    fun_prop
  have hFactorContinuous : Continuous
      (fun r : Real => Q6 (linePoint r)) :=
    Qx.continuous.comp hLineContinuous
  have hZeroClosed : IsClosed
      {r : Real | Q6 (linePoint r) = 0} :=
    isClosed_eq hFactorContinuous continuous_const
  have hCompact : IsCompact S := by
    dsimp [S]
    exact isCompact_Icc.inter_right hZeroClosed
  have hRhoLine : linePoint rho.re = rho := by
    dsimp [linePoint]
    apply Complex.ext
    . simp
    . simp
  have hRhoNeOne : Not (rho = 1) := by
    intro hEq
    rw [hEq] at hOne
    norm_num at hOne
  have hFactorRho : Q6 rho = 0 := by
    have hIdentity := Q16 hRhoNeOne
    rw [hZero] at hIdentity
    have hDen : Not (rho - 1 = 0) := sub_ne_zero.mpr hRhoNeOne
    simpa [hDen] using hIdentity.symm
  have hNonempty : S.Nonempty := by
    refine Exists.intro rho.re ?_
    dsimp [S]
    refine And.intro (And.intro le_rfl hOne.le) ?_
    change Q6 (linePoint rho.re) = 0
    rw [hRhoLine]
    exact hFactorRho
  choose rMax hrMax using hCompact.exists_isGreatest hNonempty
  let rhoMax : Complex := linePoint rMax
  have hrMem : Membership.mem S rMax := hrMax.1
  have hrBounds : Membership.mem (Icc rho.re 1) rMax := by
    exact hrMem.1
  have hrFactor : Q6 rhoMax = 0 := by
    exact hrMem.2
  have hMaxIm : rhoMax.im = rho.im := by
    dsimp [rhoMax, linePoint]
    simp
  have hMaxRe : rhoMax.re = rMax := by
    dsimp [rhoMax, linePoint]
    simp
  have hMaxNeOne : Not (rhoMax = 1) := by
    intro hEq
    have hZeroIm : rhoMax.im = 0 := by rw [hEq]; simp
    exact hIm (hMaxIm.symm.trans hZeroIm)
  have hMaxZero : riemannZeta rhoMax = 0 := by
    rw [Q16 hMaxNeOne, hrFactor,
      zero_div]
  have hMaxHalf : (1 / 2 : Real) < rhoMax.re := by
    rw [hMaxRe]
    exact hHalf.trans_le hrBounds.1
  have hMaxLtOne : rhoMax.re < 1 := by
    rw [hMaxRe]
    apply lt_of_le_of_ne hrBounds.2
    intro hrEq
    have hReOne : (1 : Real) <= rhoMax.re := by rw [hMaxRe, hrEq]
    exact (riemannZeta_ne_zero_of_one_le_re hReOne) hMaxZero
  refine Exists.intro rhoMax (And.intro hMaxZero
    (And.intro hMaxHalf (And.intro hMaxLtOne
      (And.intro hMaxIm ?_))))
  intro v hv
  by_cases hRight : 1 <= (rhoMax + (v : Complex)).re
  . exact riemannZeta_ne_zero_of_one_le_re hRight
  . intro hShiftZero
    have hShiftNeOne : Not (rhoMax + (v : Complex) = 1) := by
      intro hEq
      have hZeroIm : (rhoMax + (v : Complex)).im = 0 := by rw [hEq]; simp
      have hShiftIm : (rhoMax + (v : Complex)).im = rho.im := by
        simp [hMaxIm]
      exact hIm (hShiftIm.symm.trans hZeroIm)
    have hShiftFactor :
        Q6 (rhoMax + (v : Complex)) = 0 := by
      have hIdentity :=
        Q16 hShiftNeOne
      rw [hShiftZero] at hIdentity
      have hDen : Not (rhoMax + (v : Complex) - 1 = 0) :=
        sub_ne_zero.mpr hShiftNeOne
      simpa [hDen] using hIdentity.symm
    have hShiftLine : linePoint (rMax + v) = rhoMax + (v : Complex) := by
      dsimp [linePoint, rhoMax]
      push_cast
      ring
    have hShiftMem : S (rMax + v) := by
      dsimp [S]
      refine And.intro ?_ ?_
      . constructor
        . linarith [hrBounds.1]
        . rw [Complex.add_re, Complex.ofReal_re, hMaxRe] at hRight
          exact (lt_of_not_ge hRight).le
      . change Q6 (linePoint (rMax + v)) = 0
        rw [hShiftLine]
        exact hShiftFactor
    have hMaximal : rMax + v <= rMax := hrMax.2 hShiftMem
    linarith
theorem Q4k
    {center : Complex} {R : Real} (hRPos : 0 < R)
    (hGood : forall z : Complex,
      Membership.mem (Metric.ball center R) z ->
        And (Not (z = 0))
          (forall u : Real, Membership.mem (Icc (0 : Real) 1) u ->
            And (Not ((((u + 1 : Real) : Complex) - z) = 0))
              (Not (Q6
                (((u + 1 : Real) : Complex) - z) = 0)))) :
    AnalyticAt Complex Qa
      center := by
  let K : Set (Prod Real Complex) := fun p =>
    And (Membership.mem (Icc (0 : Real) 1) p.1)
      (Membership.mem (Metric.closedBall center (R / 2)) p.2)
  let F : Prod Real Complex -> Complex := fun p =>
    Q0 p.2 p.1
  have hKCompact : IsCompact K := by
    dsimp [K]
    exact (isCompact_Icc : IsCompact (Icc (0 : Real) 1)).prod
      (isCompact_closedBall center (R / 2))
  have hKNonempty : K.Nonempty := by
    refine Exists.intro ((0 : Real), center) ?_
    dsimp [K]
    exact And.intro (And.intro le_rfl zero_le_one)
      (Metric.mem_closedBall_self (by linarith))
  have hContinuous : ContinuousOn F K := by
    apply continuousOn_of_forall_continuousAt
    intro p hp
    change And (Membership.mem (Icc (0 : Real) 1) p.1)
      (Membership.mem (Metric.closedBall center (R / 2)) p.2) at hp
    have hpBall : Membership.mem (Metric.ball center R) p.2 := by
      rw [Metric.mem_closedBall] at hp
      rw [Metric.mem_ball]
      linarith
    have hpGood := hGood p.2 hpBall
    exact Qp
      hp.1.1 hpGood.1 (hpGood.2 p.1 hp.1).1 (hpGood.2 p.1 hp.1).2
  choose p hpK hpMax using hKCompact.exists_isMaxOn hKNonempty hContinuous.norm
  let M : Real := norm (F p)
  have hMNonneg : 0 <= M := norm_nonneg _
  have hKernelBound : forall u : Real,
      Membership.mem (Icc (0 : Real) 1) u ->
        forall z : Complex,
          Membership.mem (Metric.closedBall center (R / 2)) z ->
            norm (Q0 z u) <= M := by
    intro u hu z hz
    have hPair : K (u, z) := by
      dsimp [K]
      exact And.intro hu hz
    simpa [M, F] using hpMax hPair
  have hContinuousU : forall z : Complex,
      Membership.mem (Metric.closedBall center (R / 2)) z ->
        ContinuousOn (fun u : Real =>
          Q0 z u) (Icc (0 : Real) 1) := by
    intro z hz
    have hzBall : Membership.mem (Metric.ball center R) z := by
      rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      linarith
    have hzGood := hGood z hzBall
    intro u hu
    have hJoint := Qp
      hu.1 hzGood.1 (hzGood.2 u hu).1 (hzGood.2 u hu).2
    have hEmbed : ContinuousAt (fun v : Real => (v, z)) u := by
      fun_prop
    have hComp := hJoint.comp_of_eq hEmbed (by rfl)
    have hAt : ContinuousAt (fun v : Real =>
        Q0 z v) u := by
      simpa [Function.comp_def] using hComp
    exact hAt.continuousWithinAt
  have hAnalytic : forall u : Real,
      Membership.mem (Icc (0 : Real) 1) u ->
        forall z : Complex,
          Membership.mem (Metric.closedBall center (R / 2)) z ->
            AnalyticAt Complex (fun w : Complex =>
              Q0 w u) z := by
    intro u hu z hz
    have hzBall : Membership.mem (Metric.ball center R) z := by
      rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      linarith
    have hzGood := hGood z hzBall
    exact
      Q1a
        hu.1 hzGood.1 (hzGood.2 u hu).1 (hzGood.2 u hu).2
  have hDerivativeMeasurable : forall z : Complex,
      Membership.mem (Metric.ball center (R / 4)) z ->
        AEStronglyMeasurable (fun u : Real =>
          deriv (fun w : Complex =>
            Q0 w u) z)
          (volume.restrict (Ioc (0 : Real) 1)) := by
    intro z hz
    let slopeSeq : Nat -> Real -> Complex := fun n : Nat => fun u : Real =>
      slope (fun w : Complex => Q0 w u)
        z (z + Q4 R n)
    have hzDist : dist z center < R / 4 := by
      simpa [Metric.mem_ball] using hz
    have hzClosed : Membership.mem
        (Metric.closedBall center (R / 2)) z := by
      rw [Metric.mem_closedBall]
      linarith
    have hShiftClosed : forall n : Nat,
        Membership.mem (Metric.closedBall center (R / 2))
          (z + Q4 R n) := by
      intro n
      rw [Metric.mem_closedBall]
      calc
        dist (z + Q4 R n) center <=
            dist (z + Q4 R n) z +
              dist z center := dist_triangle _ z _
        _ = norm (Q4 R n) +
              dist z center := by rw [dist_eq_norm]; simp
        _ <= R / 8 + R / 4 :=
          (add_lt_add_of_le_of_lt
            (Q37 hRPos n) hzDist).le
        _ <= R / 2 := by linarith
    have hMeas : forall n : Nat, AEMeasurable (slopeSeq n)
        (volume.restrict (Ioc (0 : Real) 1)) := by
      intro n
      have hShift := (hContinuousU _ (hShiftClosed n)).mono
        Ioc_subset_Icc_self
      have hBase := (hContinuousU z hzClosed).mono Ioc_subset_Icc_self
      have hShiftMeas : AEStronglyMeasurable
          (fun u : Real => Q0
            (z + Q4 R n) u)
          (volume.restrict (Ioc (0 : Real) 1)) :=
        hShift.aestronglyMeasurable measurableSet_Ioc
      have hBaseMeas : AEStronglyMeasurable
          (fun u : Real => Q0 z u)
          (volume.restrict (Ioc (0 : Real) 1)) :=
        hBase.aestronglyMeasurable measurableSet_Ioc
      have hEq : slopeSeq n = fun u : Real =>
          Inv.inv ((z + Q4 R n) - z) *
            (Q0
                (z + Q4 R n) u -
              Q0 z u) := by
        funext u
        dsimp [slopeSeq]
        unfold slope
        simp only [smul_eq_mul, vsub_eq_sub]
      rw [hEq]
      exact ((hShiftMeas.sub hBaseMeas).const_mul
        (Inv.inv ((z + Q4 R n) - z))).aemeasurable
    have hStepWithin : Tendsto (Q4 R) atTop
        (nhdsWithin (0 : Complex) (Set.compl {(0 : Complex)})) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact And.intro (Q2q R)
        (Eventually.of_forall (fun n : Nat =>
          Set.mem_compl_singleton_iff.mpr
            (Q38 hRPos n)))
    have hTendsto : Filter.Eventually
        (fun u : Real => Tendsto (fun n : Nat => slopeSeq n u) atTop
          (nhds (deriv (fun w : Complex =>
            Q0 w u) z)))
        (ae (volume.restrict (Ioc (0 : Real) 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have huIcc : Membership.mem (Icc (0 : Real) 1) u :=
        Ioc_subset_Icc_self hu
      have hSlope := (hAnalytic u huIcc z hzClosed).differentiableAt.hasDerivAt
        |>.tendsto_slope_zero.comp hStepWithin
      change Tendsto (fun n : Nat =>
        Inv.inv (Q4 R n) *
          (Q0
              (z + Q4 R n) u -
            Q0 z u))
        atTop (nhds (deriv (fun w : Complex =>
          Q0 w u) z)) at hSlope
      dsimp [slopeSeq]
      unfold slope
      simp only [smul_eq_mul, vsub_eq_sub, add_sub_cancel_left]
      exact hSlope
    exact (aemeasurable_of_tendsto_metrizable_ae'
      hMeas hTendsto).aestronglyMeasurable
  have hDerivativeBound : forall u : Real,
      Membership.mem (Icc (0 : Real) 1) u ->
        forall z : Complex,
          Membership.mem (Metric.ball center (R / 4)) z ->
            norm (deriv (fun w : Complex =>
              Q0 w u) z) <= 8 * M / R := by
    intro u hu z hz
    let f : Complex -> Complex := fun w =>
      Q0 w u
    let r : Real := R / 4
    have hzDist : dist z center < R / 4 := by
      simpa [Metric.mem_ball] using hz
    have hSmallSubset : Metric.ball z r <=
        Metric.closedBall center (R / 2) := by
      intro w hw
      rw [Metric.mem_ball] at hw
      rw [Metric.mem_closedBall]
      calc
        dist w center <= dist w z + dist z center := dist_triangle _ z _
        _ <= R / 4 + R / 4 := by
          dsimp [r] at hw
          exact (add_lt_add hw hzDist).le
        _ <= R / 2 := by linarith
    have hzClosed : Membership.mem
        (Metric.closedBall center (R / 2)) z := by
      apply hSmallSubset
      exact Metric.mem_ball_self (by dsimp [r]; linarith)
    have hDiff : DifferentiableOn Complex f (Metric.ball z r) := by
      intro w hw
      exact (hAnalytic u hu w (hSmallSubset hw)).differentiableAt.differentiableWithinAt
    have hMaps : MapsTo f (Metric.ball z r)
        (Metric.closedBall (f z) (2 * M)) := by
      intro w hw
      have hwBound : norm (f w) <= M := hKernelBound u hu w (hSmallSubset hw)
      have hzBound : norm (f z) <= M := hKernelBound u hu z hzClosed
      rw [Metric.mem_closedBall]
      calc
        dist (f w) (f z) <= norm (f w) + norm (f z) := by
          simpa [dist_eq_norm] using norm_sub_le (f w) (f z)
        _ <= M + M := add_le_add hwBound hzBound
        _ = 2 * M := by ring
    have hCauchy := Complex.norm_deriv_le_div_of_mapsTo_ball
      hDiff hMaps (by dsimp [r]; linarith)
    change norm (deriv f z) <= 8 * M / R
    calc
      norm (deriv f z) <= (2 * M) / r := hCauchy
      _ = 8 * M / R := by
        dsimp [r]
        field_simp [hRPos.ne']
        ring
  let s : Set Complex := Metric.ball center (R / 4)
  have hHasDeriv : forall z : Complex, Membership.mem s z ->
      HasDerivAt Qa
        (integral (volume.restrict (Ioc (0 : Real) 1)) (fun u : Real =>
          deriv (fun w : Complex =>
            Q0 w u) z)) z := by
    intro z hz
    let G : Complex -> Real -> Complex := fun w => fun u =>
      Q0 w u
    let G' : Complex -> Real -> Complex := fun w => fun u =>
      deriv (fun v : Complex => Q0 v u) w
    have hsNhd : Membership.mem (nhds z) s :=
      Metric.isOpen_ball.mem_nhds hz
    have hGMeas : Filter.Eventually
        (fun w : Complex => AEStronglyMeasurable (G w)
          (volume.restrict (Ioc (0 : Real) 1))) (nhds z) := by
      filter_upwards [hsNhd] with w hw
      have hwClosed : Membership.mem
          (Metric.closedBall center (R / 2)) w := by
        rw [Metric.mem_closedBall]
        have hwDist : dist w center < R / 4 := by
          simpa [s, Metric.mem_ball] using hw
        linarith
      dsimp [G]
      exact ((hContinuousU w hwClosed).mono Ioc_subset_Icc_self)
        |>.aestronglyMeasurable measurableSet_Ioc
    have hzClosed : Membership.mem
        (Metric.closedBall center (R / 2)) z := by
      rw [Metric.mem_closedBall]
      have hzDist : dist z center < R / 4 := by
        simpa [s, Metric.mem_ball] using hz
      linarith
    have hGInt : Integrable (G z)
        (volume.restrict (Ioc (0 : Real) 1)) := by
      have hInt : IntegrableOn (fun u : Real =>
          Q0 z u) (Icc (0 : Real) 1) := by
        apply ContinuousOn.integrableOn_compact isCompact_Icc
        exact hContinuousU z hzClosed
      exact hInt.mono_set Ioc_subset_Icc_self
    have hG'Meas : AEStronglyMeasurable (G' z)
        (volume.restrict (Ioc (0 : Real) 1)) := by
      dsimp [G']
      exact hDerivativeMeasurable z hz
    have hBound : Filter.Eventually
        (fun u : Real => forall w : Complex, Membership.mem s w ->
          norm (G' w u) <= 8 * M / R)
        (ae (volume.restrict (Ioc (0 : Real) 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      intro w hw
      exact hDerivativeBound u (Ioc_subset_Icc_self hu) w hw
    have hBoundInt : IntegrableOn (fun _ : Real => 8 * M / R)
        (Ioc (0 : Real) 1) := by
      have hInt : IntegrableOn (fun _ : Real => 8 * M / R)
          (Icc (0 : Real) 1) := by
        apply ContinuousOn.integrableOn_compact isCompact_Icc
        exact continuousOn_const
      exact hInt.mono_set Ioc_subset_Icc_self
    have hDiff : Filter.Eventually
        (fun u : Real => forall w : Complex, Membership.mem s w ->
          HasDerivAt (fun v : Complex => G v u) (G' w u) w)
        (ae (volume.restrict (Ioc (0 : Real) 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      intro w hw
      have hwClosed : Membership.mem
          (Metric.closedBall center (R / 2)) w := by
        rw [Metric.mem_closedBall]
        have hwDist : dist w center < R / 4 := by
          simpa [s, Metric.mem_ball] using hw
        linarith
      dsimp [G, G']
      exact (hAnalytic u (Ioc_subset_Icc_self hu) w hwClosed)
        |>.differentiableAt.hasDerivAt
    have hMain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := G) (F' := G') (bound := fun _ : Real => 8 * M / R)
      hsNhd hGMeas hGInt hG'Meas hBound hBoundInt hDiff
    unfold Qa
    simpa [G, G'] using hMain.2
  have hDiffOn : DifferentiableOn Complex
      Qa s := by
    intro z hz
    exact (hHasDeriv z hz).differentiableAt.differentiableWithinAt
  apply hDiffOn.analyticAt
  dsimp [s]
  exact Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self (by linarith : 0 < R / 4))
theorem Q4t
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOne : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0))
    {eps : Real} (hEps : 0 < eps) :
    Exists fun R : Real => And (0 < R)
      (forall z : Complex,
        Membership.mem
          (Metric.ball ((1 - rho) - (eps : Complex)) R) z ->
          And (Not (z = 0))
            (forall u : Real, Membership.mem (Icc (0 : Real) 1) u ->
              And (Not ((((u + 1 : Real) : Complex) - z) = 0))
                (Not (Q6
                  (((u + 1 : Real) : Complex) - z) = 0)))) := by
  let center : Complex := (1 - rho) - (eps : Complex)
  have hIm : Not (rho.im = 0) :=
    Qu hZero
      (lt_trans (by norm_num) hHalf) hOne
  have hCenterIm : center.im = -rho.im := by
    dsimp [center]
    simp
  have hCenterNe : Not (center = 0) := by
    intro hEq
    have hZeroIm : center.im = 0 := by rw [hEq]; simp
    exact hIm (neg_eq_zero.mp (hCenterIm.symm.trans hZeroIm))
  have hZeroNhd : Filter.Eventually (fun z : Complex => Not (z = 0))
      (nhds center) := continuousAt_id.eventually_ne hCenterNe
  have hShiftNhd : Filter.Eventually (fun z : Complex => forall u : Real,
      Membership.mem (Icc (0 : Real) 1) u ->
        Not ((((u + 1 : Real) : Complex) - z) = 0))
      (nhds center) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have hShiftIm :
        ((((u + 1 : Real) : Complex) - center)).im = rho.im := by
      rw [Complex.sub_im, Complex.ofReal_im, hCenterIm]
      ring
    have hShiftNe : Not ((((u + 1 : Real) : Complex) - center) = 0) := by
      intro hEq
      have hZeroIm : ((((u + 1 : Real) : Complex) - center)).im = 0 := by
        rw [hEq]
        simp
      exact hIm (hShiftIm.symm.trans hZeroIm)
    let G : Prod Complex Real -> Complex := fun p =>
      ((p.2 + 1 : Real) : Complex) - p.1
    have hContinuous : Continuous G := by
      dsimp [G]
      fun_prop
    have hAt : Not (G (center, u) = 0) := by
      simpa [G] using hShiftNe
    exact hContinuous.continuousAt.eventually_ne hAt
  have hFactorNhd : Filter.Eventually (fun z : Complex => forall u : Real,
      Membership.mem (Icc (0 : Real) 1) u ->
        Not (Q6
          (((u + 1 : Real) : Complex) - z) = 0))
      (nhds center) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    let s : Complex := rho + ((eps + u : Real) : Complex)
    have hShift : (((u + 1 : Real) : Complex) - center) = s := by
      dsimp [center, s]
      push_cast
      ring
    have hZeta : Not (riemannZeta s = 0) := by
      dsimp [s]
      exact hRay (eps + u) (by linarith [hu.1])
    have hFactor : Not (Q6 s = 0) := by
      by_cases hsOne : s = 1
      . rw [hsOne, Qbu]
        norm_num
      . intro hFactorZero
        have hIdentity := Q16 hsOne
        rw [hFactorZero, zero_div] at hIdentity
        exact hZeta hIdentity
    let G : Prod Complex Real -> Complex := fun p =>
      Q6 (((p.2 + 1 : Real) : Complex) - p.1)
    have hAffine : Continuous (fun p : Prod Complex Real =>
        (((p.2 + 1 : Real) : Complex) - p.1)) := by
      fun_prop
    have hContinuous : Continuous G := by
      dsimp [G]
      exact Qx.continuous.comp hAffine
    have hAt : Not (Q6
        (((u + 1 : Real) : Complex) - center) = 0) := by
      rw [hShift]
      exact hFactor
    have hPairAt : Not (G (center, u) = 0) := by
      simpa [G] using hAt
    exact hContinuous.continuousAt.eventually_ne hPairAt
  have hAll := hZeroNhd.and (hShiftNhd.and hFactorNhd)
  choose R hRPos hR using Metric.mem_nhds_iff.1 hAll
  refine Exists.intro R (And.intro hRPos ?_)
  intro z hz
  have hzGood := hR hz
  exact And.intro hzGood.1 (fun u hu =>
    And.intro (hzGood.2.1 u hu) (hzGood.2.2 u hu))
theorem Q3z
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOne : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0))
    {eps : Real} (hEps : 0 < eps) :
    AnalyticAt Complex Qa
      ((1 - rho) - (eps : Complex)) := by
  choose R hRPos hGood using
    Q4t
      hZero hHalf hOne hRay hEps
  exact Q4k
    hRPos hGood
theorem Q62
    {u : Real} (hu : 1 < u) {z : Complex}
    (hzRe : z.re <= (3 / 4 : Real)) :
    norm (Q3 u z) <=
      5 * (Real.log 4 + 5) *
        (3 : Real) ^ (-u + (3 / 4 : Real)) := by
  let s0 : Complex := ((u + 1 : Real) : Complex)
  let s1 : Complex := s0 - z
  have hs0 : 1 < s0.re := by
    dsimp [s0]
    linarith
  have hs1 : 1 < s1.re := by
    dsimp [s1, s0]
    linarith
  have hDen1 : (1 / 4 : Real) < s1.re - 1 := by
    dsimp [s1, s0]
    linarith
  have hShiftRaw := Q15 hs1
  have hShiftNumerator : (3 : Real) ^ (1 - s1.re) <=
      (3 : Real) ^ (-u + (3 / 4 : Real)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    dsimp [s1, s0]
    linarith
  have hShiftPowerNonneg : 0 <= (3 : Real) ^ (1 - s1.re) :=
    Real.rpow_nonneg (by norm_num) _
  have hShiftFraction : (3 : Real) ^ (1 - s1.re) / (s1.re - 1) <=
      4 * (3 : Real) ^ (-u + (3 / 4 : Real)) := by
    calc
      (3 : Real) ^ (1 - s1.re) / (s1.re - 1) <=
          (3 : Real) ^ (1 - s1.re) / (1 / 4 : Real) :=
        div_le_div_of_nonneg_left hShiftPowerNonneg (by norm_num) hDen1.le
      _ = 4 * (3 : Real) ^ (1 - s1.re) := by ring
      _ <= 4 * (3 : Real) ^ (-u + (3 / 4 : Real)) :=
        mul_le_mul_of_nonneg_left hShiftNumerator (by norm_num)
  have hShift : norm (Q1 s1) <=
      4 * (Real.log 4 + 5) *
        (3 : Real) ^ (-u + (3 / 4 : Real)) := by
    calc
      norm (Q1 s1) <=
          (Real.log 4 + 5) *
            ((3 : Real) ^ (1 - s1.re) / (s1.re - 1)) := hShiftRaw
      _ <= (Real.log 4 + 5) *
          (4 * (3 : Real) ^ (-u + (3 / 4 : Real))) :=
        mul_le_mul_of_nonneg_left hShiftFraction (by positivity)
      _ = 4 * (Real.log 4 + 5) *
          (3 : Real) ^ (-u + (3 / 4 : Real)) := by ring
  have hBaseRaw := Q15 hs0
  have hBase : norm (Q1 s0) <=
      (Real.log 4 + 5) * (3 : Real) ^ (-u) := by
    have hPowNonneg : 0 <= (3 : Real) ^ (-u) :=
      Real.rpow_nonneg (by norm_num) _
    have hS0Exponent : 1 - s0.re = -u := by
      dsimp [s0]
      ring
    have hS0Denominator : s0.re - 1 = u := by
      dsimp [s0]
      ring
    rw [hS0Exponent, hS0Denominator] at hBaseRaw
    calc
      norm (Q1 s0) <=
          (Real.log 4 + 5) * ((3 : Real) ^ (-u) / u) := hBaseRaw
      _ <= (Real.log 4 + 5) * ((3 : Real) ^ (-u) / 1) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hPowNonneg zero_lt_one hu.le)
          (by positivity)
      _ = (Real.log 4 + 5) * (3 : Real) ^ (-u) := by ring
  have hPowerNorm : norm ((3 : Complex) ^ z) =
      (3 : Real) ^ z.re := by
    change norm (((3 : Real) : Complex) ^ z) = (3 : Real) ^ z.re
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  have hPowerProduct : norm ((3 : Complex) ^ z *
      Q1 s0) <=
      (Real.log 4 + 5) *
        (3 : Real) ^ (-u + (3 / 4 : Real)) := by
    rw [norm_mul, hPowerNorm]
    calc
      (3 : Real) ^ z.re *
          norm (Q1 s0) <=
          (3 : Real) ^ z.re *
            ((Real.log 4 + 5) * (3 : Real) ^ (-u)) :=
        mul_le_mul_of_nonneg_left hBase
          (Real.rpow_nonneg (by norm_num) _)
      _ = (Real.log 4 + 5) *
          ((3 : Real) ^ z.re * (3 : Real) ^ (-u)) := by ring
      _ = (Real.log 4 + 5) * (3 : Real) ^ (z.re + (-u)) := by
        rw [Real.rpow_add (by norm_num : (0 : Real) < 3)]
      _ = (Real.log 4 + 5) * (3 : Real) ^ (z.re - u) := by
        congr 2
      _ <= (Real.log 4 + 5) *
          (3 : Real) ^ (-u + (3 / 4 : Real)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith
  unfold Q3
  change norm (Q1 s1 -
      (3 : Complex) ^ z * Q1 s0) <= _
  calc
    norm (Q1 s1 -
        (3 : Complex) ^ z * Q1 s0) <=
        norm (Q1 s1) +
          norm ((3 : Complex) ^ z *
            Q1 s0) := norm_sub_le _ _
    _ <= 4 * (Real.log 4 + 5) *
          (3 : Real) ^ (-u + (3 / 4 : Real)) +
        (Real.log 4 + 5) *
          (3 : Real) ^ (-u + (3 / 4 : Real)) :=
      add_le_add hShift hPowerProduct
    _ = 5 * (Real.log 4 + 5) *
        (3 : Real) ^ (-u + (3 / 4 : Real)) := by ring
def Qm (d u : Real) : Real :=
  (5 / d) * (Real.log 4 + 5) * (u + 1) *
    (3 : Real) ^ (-u + (3 / 4 : Real))
theorem Q2y
    {d : Real} (hd : 0 < d) :
    IntegrableOn (Qm d) (Ioi (1 : Real)) := by
  have hScaled := Q3o.const_mul
    (3 / (4 * d))
  apply hScaled.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  unfold Qm Q1p
  field_simp [hd.ne']
  ring
theorem Q2n
    {d u : Real} (hd : 0 < d) (hu : 1 < u) {z : Complex}
    (hzRe : z.re <= (3 / 4 : Real)) (hzNorm : d <= norm z) :
    norm (Q0 z u) <=
      Qm d u := by
  have hzNe : Not (z = 0) := by
    intro hEq
    rw [hEq, norm_zero] at hzNorm
    linarith
  have hNumerator :=
    Q62 hu hzRe
  have hInv : norm (Inv.inv z) <= 1 / d := by
    rw [norm_inv]
    simpa [one_div] using one_div_le_one_div_of_le hd hzNorm
  have huPos : 0 < u + 1 := by linarith
  unfold Q0
  rw [dslope_of_ne _ hzNe]
  unfold slope
  rw [Q1j]
  simp only [smul_eq_mul, vsub_eq_sub, sub_zero]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos huPos,
    norm_mul]
  calc
    (u + 1) * (norm (Inv.inv z) *
        norm (Q3 u z)) <=
        (u + 1) * ((1 / d) *
          (5 * (Real.log 4 + 5) *
            (3 : Real) ^ (-u + (3 / 4 : Real)))) := by
      apply mul_le_mul_of_nonneg_left _ huPos.le
      exact mul_le_mul hInv hNumerator (norm_nonneg _)
        (by positivity)
    _ = Qm d u := by
      unfold Qm
      field_simp [hd.ne']
theorem Q2i
    {center : Complex} {R d : Real} (hRPos : 0 < R) (hd : 0 < d)
    (hGeometry : forall z : Complex,
      Membership.mem (Metric.ball center R) z ->
        And (z.re <= (3 / 4 : Real)) (d <= norm z)) :
    AnalyticAt Complex Q9
      center := by
  have hPointData : forall u : Real, 1 < u ->
      forall z : Complex,
        Membership.mem (Metric.closedBall center (R / 2)) z ->
          And (Not (z = 0))
            (And (Not ((((u + 1 : Real) : Complex) - z) = 0))
              (Not (Q6
                (((u + 1 : Real) : Complex) - z) = 0))) := by
    intro u hu z hz
    have hzBall : Membership.mem (Metric.ball center R) z := by
      rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      linarith
    have hzGeometry := hGeometry z hzBall
    have hzNe : Not (z = 0) := by
      intro hEq
      rw [hEq, norm_zero] at hzGeometry
      linarith
    have hsRe : 1 < ((((u + 1 : Real) : Complex) - z).re) := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith [hzGeometry.1]
    have hsZero : Not ((((u + 1 : Real) : Complex) - z) = 0) := by
      intro hEq
      rw [hEq] at hsRe
      norm_num at hsRe
    have hsOne : Not ((((u + 1 : Real) : Complex) - z) = 1) := by
      intro hEq
      rw [hEq] at hsRe
      norm_num at hsRe
    have hZeta : Not (riemannZeta
        (((u + 1 : Real) : Complex) - z) = 0) :=
      riemannZeta_ne_zero_of_one_lt_re hsRe
    have hFactor : Not (Q6
        (((u + 1 : Real) : Complex) - z) = 0) :=
      Q1i hsOne hZeta
    exact And.intro hzNe (And.intro hsZero hFactor)
  have hKernelBound : forall u : Real, 1 < u ->
      forall z : Complex,
        Membership.mem (Metric.closedBall center (R / 2)) z ->
          norm (Q0 z u) <=
            Qm d u := by
    intro u hu z hz
    have hzBall : Membership.mem (Metric.ball center R) z := by
      rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      linarith
    have hzGeometry := hGeometry z hzBall
    exact Q2n
      hd hu hzGeometry.1 hzGeometry.2
  have hContinuousU : forall z : Complex,
      Membership.mem (Metric.closedBall center (R / 2)) z ->
        ContinuousOn (fun u : Real =>
          Q0 z u) (Ioi (1 : Real)) := by
    intro z hz u hu
    have hData := hPointData u (mem_Ioi.mp hu) z hz
    have hJoint := Qp
      (by linarith [mem_Ioi.mp hu] : 0 <= u)
      hData.1 hData.2.1 hData.2.2
    have hEmbed : ContinuousAt (fun v : Real => (v, z)) u := by
      fun_prop
    have hComp := hJoint.comp_of_eq hEmbed (by rfl)
    have hAt : ContinuousAt (fun v : Real =>
        Q0 z v) u := by
      simpa [Function.comp_def] using hComp
    exact hAt.continuousWithinAt
  have hAnalytic : forall u : Real, 1 < u ->
      forall z : Complex,
        Membership.mem (Metric.closedBall center (R / 2)) z ->
          AnalyticAt Complex (fun w : Complex =>
            Q0 w u) z := by
    intro u hu z hz
    have hData := hPointData u hu z hz
    exact
      Q1a
        (by linarith [hu] : 0 <= u) hData.1 hData.2.1 hData.2.2
  have hDerivativeMeasurable : forall z : Complex,
      Membership.mem (Metric.ball center (R / 4)) z ->
        AEStronglyMeasurable (fun u : Real =>
          deriv (fun w : Complex =>
            Q0 w u) z)
          (volume.restrict (Ioi (1 : Real))) := by
    intro z hz
    let slopeSeq : Nat -> Real -> Complex := fun n : Nat => fun u : Real =>
      slope (fun w : Complex => Q0 w u)
        z (z + Q4 R n)
    have hzDist : dist z center < R / 4 := by
      simpa [Metric.mem_ball] using hz
    have hzClosed : Membership.mem
        (Metric.closedBall center (R / 2)) z := by
      rw [Metric.mem_closedBall]
      linarith
    have hShiftClosed : forall n : Nat,
        Membership.mem (Metric.closedBall center (R / 2))
          (z + Q4 R n) := by
      intro n
      rw [Metric.mem_closedBall]
      calc
        dist (z + Q4 R n) center <=
            dist (z + Q4 R n) z +
              dist z center := dist_triangle _ z _
        _ = norm (Q4 R n) +
              dist z center := by rw [dist_eq_norm]; simp
        _ <= R / 8 + R / 4 :=
          (add_lt_add_of_le_of_lt
            (Q37 hRPos n) hzDist).le
        _ <= R / 2 := by linarith
    have hMeas : forall n : Nat, AEMeasurable (slopeSeq n)
        (volume.restrict (Ioi (1 : Real))) := by
      intro n
      have hShift := hContinuousU _ (hShiftClosed n)
      have hBase := hContinuousU z hzClosed
      have hShiftMeas : AEStronglyMeasurable
          (fun u : Real => Q0
            (z + Q4 R n) u)
          (volume.restrict (Ioi (1 : Real))) :=
        hShift.aestronglyMeasurable measurableSet_Ioi
      have hBaseMeas : AEStronglyMeasurable
          (fun u : Real => Q0 z u)
          (volume.restrict (Ioi (1 : Real))) :=
        hBase.aestronglyMeasurable measurableSet_Ioi
      have hEq : slopeSeq n = fun u : Real =>
          Inv.inv ((z + Q4 R n) - z) *
            (Q0
                (z + Q4 R n) u -
              Q0 z u) := by
        funext u
        dsimp [slopeSeq]
        unfold slope
        simp only [smul_eq_mul, vsub_eq_sub]
      rw [hEq]
      exact ((hShiftMeas.sub hBaseMeas).const_mul
        (Inv.inv ((z + Q4 R n) - z))).aemeasurable
    have hStepWithin : Tendsto (Q4 R) atTop
        (nhdsWithin (0 : Complex) (Set.compl {(0 : Complex)})) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact And.intro (Q2q R)
        (Eventually.of_forall (fun n : Nat =>
          Set.mem_compl_singleton_iff.mpr
            (Q38 hRPos n)))
    have hTendsto : Filter.Eventually
        (fun u : Real => Tendsto (fun n : Nat => slopeSeq n u) atTop
          (nhds (deriv (fun w : Complex =>
            Q0 w u) z)))
        (ae (volume.restrict (Ioi (1 : Real)))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hSlope := (hAnalytic u hu z hzClosed).differentiableAt.hasDerivAt
        |>.tendsto_slope_zero.comp hStepWithin
      change Tendsto (fun n : Nat =>
        Inv.inv (Q4 R n) *
          (Q0
              (z + Q4 R n) u -
            Q0 z u))
        atTop (nhds (deriv (fun w : Complex =>
          Q0 w u) z)) at hSlope
      dsimp [slopeSeq]
      unfold slope
      simp only [smul_eq_mul, vsub_eq_sub, add_sub_cancel_left]
      exact hSlope
    exact (aemeasurable_of_tendsto_metrizable_ae'
      hMeas hTendsto).aestronglyMeasurable
  have hDerivativeBound : forall u : Real, 1 < u ->
      forall z : Complex,
        Membership.mem (Metric.ball center (R / 4)) z ->
          norm (deriv (fun w : Complex =>
            Q0 w u) z) <=
              (8 / R) * Qm d u := by
    intro u hu z hz
    let f : Complex -> Complex := fun w =>
      Q0 w u
    let r : Real := R / 4
    have hzDist : dist z center < R / 4 := by
      simpa [Metric.mem_ball] using hz
    have hSmallSubset : Metric.ball z r <=
        Metric.closedBall center (R / 2) := by
      intro w hw
      rw [Metric.mem_ball] at hw
      rw [Metric.mem_closedBall]
      calc
        dist w center <= dist w z + dist z center := dist_triangle _ z _
        _ <= R / 4 + R / 4 := by
          dsimp [r] at hw
          exact (add_lt_add hw hzDist).le
        _ <= R / 2 := by linarith
    have hzClosed : Membership.mem
        (Metric.closedBall center (R / 2)) z := by
      apply hSmallSubset
      exact Metric.mem_ball_self (by dsimp [r]; linarith)
    have hDiff : DifferentiableOn Complex f (Metric.ball z r) := by
      intro w hw
      exact (hAnalytic u hu w (hSmallSubset hw)).differentiableAt.differentiableWithinAt
    have hMaps : MapsTo f (Metric.ball z r)
        (Metric.closedBall (f z)
          (2 * Qm d u)) := by
      intro w hw
      have hwBound := hKernelBound u hu w (hSmallSubset hw)
      have hzBound := hKernelBound u hu z hzClosed
      rw [Metric.mem_closedBall]
      calc
        dist (f w) (f z) <= norm (f w) + norm (f z) := by
          simpa [dist_eq_norm] using norm_sub_le (f w) (f z)
        _ <= Qm d u +
            Qm d u :=
          add_le_add hwBound hzBound
        _ = 2 * Qm d u := by ring
    have hCauchy := Complex.norm_deriv_le_div_of_mapsTo_ball
      hDiff hMaps (by dsimp [r]; linarith)
    change norm (deriv f z) <=
      (8 / R) * Qm d u
    calc
      norm (deriv f z) <=
          (2 * Qm d u) / r := hCauchy
      _ = (8 / R) * Qm d u := by
        dsimp [r]
        field_simp [hRPos.ne']
        ring
  let s : Set Complex := Metric.ball center (R / 4)
  have hHasDeriv : forall z : Complex, Membership.mem s z ->
      HasDerivAt Q9
        (integral (volume.restrict (Ioi (1 : Real))) (fun u : Real =>
          deriv (fun w : Complex =>
            Q0 w u) z)) z := by
    intro z hz
    let F : Complex -> Real -> Complex := fun w => fun u =>
      Q0 w u
    let F' : Complex -> Real -> Complex := fun w => fun u =>
      deriv (fun v : Complex => Q0 v u) w
    have hsNhd : Membership.mem (nhds z) s :=
      Metric.isOpen_ball.mem_nhds hz
    have hFMeas : Filter.Eventually
        (fun w : Complex => AEStronglyMeasurable (F w)
          (volume.restrict (Ioi (1 : Real)))) (nhds z) := by
      filter_upwards [hsNhd] with w hw
      have hwClosed : Membership.mem
          (Metric.closedBall center (R / 2)) w := by
        rw [Metric.mem_closedBall]
        have hwDist : dist w center < R / 4 := by
          simpa [s, Metric.mem_ball] using hw
        linarith
      dsimp [F]
      exact (hContinuousU w hwClosed).aestronglyMeasurable measurableSet_Ioi
    have hzClosed : Membership.mem
        (Metric.closedBall center (R / 2)) z := by
      rw [Metric.mem_closedBall]
      have hzDist : dist z center < R / 4 := by
        simpa [s, Metric.mem_ball] using hz
      linarith
    have hFInt : Integrable (F z)
        (volume.restrict (Ioi (1 : Real))) := by
      apply Integrable.mono'
        (Q2y hd)
        ((hContinuousU z hzClosed).aestronglyMeasurable measurableSet_Ioi)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hKernelBound u hu z hzClosed
    have hF'Meas : AEStronglyMeasurable (F' z)
        (volume.restrict (Ioi (1 : Real))) := by
      dsimp [F']
      exact hDerivativeMeasurable z hz
    have hBound : Filter.Eventually
        (fun u : Real => forall w : Complex, Membership.mem s w ->
          norm (F' w u) <=
            (8 / R) * Qm d u)
        (ae (volume.restrict (Ioi (1 : Real)))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      intro w hw
      exact hDerivativeBound u hu w hw
    have hBoundInt : IntegrableOn
        (fun u : Real => (8 / R) * Qm d u)
        (Ioi (1 : Real)) :=
      (Q2y hd).const_mul (8 / R)
    have hDiff : Filter.Eventually
        (fun u : Real => forall w : Complex, Membership.mem s w ->
          HasDerivAt (fun v : Complex => F v u) (F' w u) w)
        (ae (volume.restrict (Ioi (1 : Real)))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      intro w hw
      have hwClosed : Membership.mem
          (Metric.closedBall center (R / 2)) w := by
        rw [Metric.mem_closedBall]
        have hwDist : dist w center < R / 4 := by
          simpa [s, Metric.mem_ball] using hw
        linarith
      dsimp [F, F']
      exact (hAnalytic u hu w hwClosed).differentiableAt.hasDerivAt
    have hMain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F')
      (bound := fun u : Real =>
        (8 / R) * Qm d u)
      hsNhd hFMeas hFInt hF'Meas hBound hBoundInt hDiff
    unfold Q9
    simpa [F, F'] using hMain.2
  have hDiffOn : DifferentiableOn Complex
      Q9 s := by
    intro z hz
    exact (hHasDeriv z hz).differentiableAt.differentiableWithinAt
  apply hDiffOn.analyticAt
  dsimp [s]
  exact Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self (by linarith : 0 < R / 4))
theorem Q4q
    {d : Real} (hd : 0 < d) {z : Complex}
    (hzRe : z.re <= (3 / 4 : Real)) (hzNorm : d <= norm z) :
    IntegrableOn (fun u : Real =>
      Q0 z u) (Ioi (1 : Real)) := by
  have hzNe : Not (z = 0) := by
    intro hEq
    rw [hEq, norm_zero] at hzNorm
    linarith
  have hContinuous : ContinuousOn (fun u : Real =>
      Q0 z u) (Ioi (1 : Real)) := by
    intro u hu
    have hsRe : 1 < ((((u + 1 : Real) : Complex) - z).re) := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith [hzRe, mem_Ioi.mp hu]
    have hsZero : Not ((((u + 1 : Real) : Complex) - z) = 0) := by
      intro hEq
      rw [hEq] at hsRe
      norm_num at hsRe
    have hsOne : Not ((((u + 1 : Real) : Complex) - z) = 1) := by
      intro hEq
      rw [hEq] at hsRe
      norm_num at hsRe
    have hZeta : Not (riemannZeta
        (((u + 1 : Real) : Complex) - z) = 0) :=
      riemannZeta_ne_zero_of_one_lt_re hsRe
    have hFactor : Not (Q6
        (((u + 1 : Real) : Complex) - z) = 0) :=
      Q1i hsOne hZeta
    have hJoint := Qp
      (by linarith [mem_Ioi.mp hu] : 0 <= u) hzNe hsZero hFactor
    have hEmbed : ContinuousAt (fun v : Real => (v, z)) u := by
      fun_prop
    have hComp := hJoint.comp_of_eq hEmbed (by rfl)
    have hAt : ContinuousAt (fun v : Real =>
        Q0 z v) u := by
      simpa [Function.comp_def] using hComp
    exact hAt.continuousWithinAt
  apply Integrable.mono'
    (Q2y hd)
    (hContinuous.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact Q2n
    hd hu hzRe hzNorm
theorem Q60
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOne : rho.re < 1)
    {eps : Real} (hEps : 0 < eps) :
    Exists fun d : Real => Exists fun R : Real =>
      And (0 < d) (And (0 < R)
        (forall z : Complex,
          Membership.mem
            (Metric.ball ((1 - rho) - (eps : Complex)) R) z ->
            And (z.re <= (3 / 4 : Real)) (d <= norm z))) := by
  let center : Complex := (1 - rho) - (eps : Complex)
  have hIm : Not (rho.im = 0) :=
    Qu hZero
      (lt_trans (by norm_num) hHalf) hOne
  have hCenterIm : center.im = -rho.im := by
    dsimp [center]
    simp
  have hCenterNe : Not (center = 0) := by
    intro hEq
    have hZeroIm : center.im = 0 := by rw [hEq]; simp
    exact hIm (neg_eq_zero.mp (hCenterIm.symm.trans hZeroIm))
  have hCenterNorm : 0 < norm center := norm_pos_iff.mpr hCenterNe
  have hCenterRe : center.re = 1 - rho.re - eps := by
    dsimp [center]
  have hReMargin : 0 < (3 / 4 : Real) - center.re := by
    rw [hCenterRe]
    linarith
  let d : Real := norm center / 2
  let R : Real := min (norm center / 2)
    (((3 / 4 : Real) - center.re) / 2)
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hRPos : 0 < R := by
    dsimp [R]
    exact lt_min (by positivity) (by positivity)
  have hGeometry : forall z : Complex,
      Membership.mem (Metric.ball center R) z ->
        And (z.re <= (3 / 4 : Real)) (d <= norm z) := by
    intro z hz
    have hzDist : dist z center < R := by
      simpa [Metric.mem_ball] using hz
    have hDistNorm : dist z center < norm center / 2 :=
      lt_of_lt_of_le hzDist (by
        dsimp [R]
        exact min_le_left _ _)
    have hDistRe : dist z center <
        ((3 / 4 : Real) - center.re) / 2 :=
      lt_of_lt_of_le hzDist (by
        dsimp [R]
        exact min_le_right _ _)
    have hReDiff : z.re - center.re <= dist z center := by
      calc
        z.re - center.re <= abs (z.re - center.re) := le_abs_self _
        _ = abs ((z - center).re) :=
          congrArg abs (Complex.sub_re z center).symm
        _ <= norm (z - center) := Complex.abs_re_le_norm _
        _ = dist z center := by rw [dist_eq_norm]
    have hTriangle : norm center <= dist center z + norm z := by
      have h := dist_triangle center z 0
      simpa [dist_zero_right] using h
    have hNorm : d <= norm z := by
      dsimp [d]
      rw [dist_comm center z] at hTriangle
      linarith
    exact And.intro (by linarith) hNorm
  exact Exists.intro d (Exists.intro R
    (And.intro hd (And.intro hRPos (by simpa [center] using hGeometry))))
theorem Q46
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOne : rho.re < 1)
    {eps : Real} (hEps : 0 < eps) :
    AnalyticAt Complex Q9
      ((1 - rho) - (eps : Complex)) := by
  choose d R hd hRPos hGeometry using
    Q60 hZero hHalf hOne hEps
  exact Q2i
    hRPos hd hGeometry
theorem Q1u
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOne : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0))
    {eps : Real} (hEps : 0 < eps) :
    Filter.Eventually (fun z : Complex =>
      IntegrableOn (fun u : Real =>
        Q0 z u) (Ioc (0 : Real) 1))
      (nhds ((1 - rho) - (eps : Complex))) := by
  let center : Complex := (1 - rho) - (eps : Complex)
  choose R hRPos hGood using
    Q4t
      hZero hHalf hOne hRay hEps
  have hBall : Membership.mem (nhds center)
      (Metric.ball center (R / 2)) :=
    Metric.ball_mem_nhds _ (by linarith)
  filter_upwards [hBall] with z hz
  have hzClosed : Membership.mem
      (Metric.closedBall center (R / 2)) z :=
    Metric.ball_subset_closedBall hz
  have hzBall : Membership.mem (Metric.ball center R) z := by
    rw [Metric.mem_closedBall] at hzClosed
    rw [Metric.mem_ball]
    linarith
  have hzGood := hGood z (by simpa [center] using hzBall)
  have hContinuous : ContinuousOn (fun u : Real =>
      Q0 z u) (Icc (0 : Real) 1) := by
    intro u hu
    have hJoint := Qp
      hu.1 hzGood.1 (hzGood.2 u hu).1 (hzGood.2 u hu).2
    have hEmbed : ContinuousAt (fun v : Real => (v, z)) u := by
      fun_prop
    have hComp := hJoint.comp_of_eq hEmbed (by rfl)
    have hAt : ContinuousAt (fun v : Real =>
        Q0 z v) u := by
      simpa [Function.comp_def] using hComp
    exact hAt.continuousWithinAt
  have hInt : IntegrableOn (fun u : Real =>
      Q0 z u) (Icc (0 : Real) 1) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact hContinuous
  exact hInt.mono_set Ioc_subset_Icc_self
theorem Q3m
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOne : rho.re < 1)
    {eps : Real} (hEps : 0 < eps) :
    Filter.Eventually (fun z : Complex =>
      IntegrableOn (fun u : Real =>
        Q0 z u) (Ioi (1 : Real)))
      (nhds ((1 - rho) - (eps : Complex))) := by
  let center : Complex := (1 - rho) - (eps : Complex)
  choose d R hd hRPos hGeometry using
    Q60 hZero hHalf hOne hEps
  have hBall : Membership.mem (nhds center) (Metric.ball center R) :=
    Metric.ball_mem_nhds _ hRPos
  filter_upwards [hBall] with z hz
  have hzGeometry := hGeometry z (by simpa [center] using hz)
  exact Q4q
    hd hzGeometry.1 hzGeometry.2
theorem Q1m
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOne : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0))
    {eps : Real} (hEps : 0 < eps) :
    Filter.EventuallyEq (nhds ((1 - rho) - (eps : Complex)))
      Qd
      (fun z : Complex =>
        Qa z +
          Q9 z) := by
  have hCompact :=
    Q1u
      hZero hHalf hOne hRay hEps
  have hLarge :=
    Q3m
      hZero hHalf hOne hEps
  filter_upwards [hCompact, hLarge] with z hCompactInt hLargeInt
  unfold Qd
    Qa
    Q9
  rw [<- Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : Real) <= 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
  . exact hCompactInt
  . exact hLargeInt
theorem Q4u
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOne : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0))
    {eps : Real} (hEps : 0 < eps) :
    AnalyticAt Complex Qd
      ((1 - rho) - (eps : Complex)) := by
  have hCompact :=
    Q3z
      hZero hHalf hOne hRay hEps
  have hLarge :=
    Q46
      hZero hHalf hOne hEps
  have hSum : AnalyticAt Complex (fun z : Complex =>
      Qa z +
        Q9 z)
      ((1 - rho) - (eps : Complex)) := hCompact.add hLarge
  have hEq :=
    Q1m
      hZero hHalf hOne hRay hEps
  exact (analyticAt_congr hEq).mpr hSum
end
end Robin1984
end
section
namespace Robin1984
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
noncomputable section
theorem Q5t
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [CompleteSpace E]
    {f : Real -> E} {a b delta : Real} {V : E}
    (hf : IntervalIntegrable f volume a b) (ha : 0 < a) (hb : 0 < b)
    (hDelta : 0 <= delta)
    (hBound : forall x : Real, Membership.mem (uIoc a b) x ->
      norm (f x - V) <= delta) :
    norm (intervalIntegral
        (fun x : Real => HSMul.hSMul (Inv.inv x) (f x)) a b volume -
      HSMul.hSMul (Real.log (b / a)) V) <=
      delta * abs (Real.log (b / a)) := by
  have hSubset : uIcc a b <= Ioi (0 : Real) := by
    simp [uIcc, Icc_subset_Ioi_iff, ha, hb]
  have hInv : ContinuousOn (fun x : Real => Inv.inv x) (uIcc a b) := by
    intro x hx
    exact (NormedField.continuousAt_inv.mpr
      (ne_of_gt (hSubset hx))).continuousWithinAt
  have hWeighted : IntervalIntegrable
      (fun x : Real => HSMul.hSMul (Inv.inv x) (f x)) volume a b :=
    hf.continuousOn_smul hInv
  have hConst : IntervalIntegrable
      (fun x : Real => HSMul.hSMul (Inv.inv x) V) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact hInv.smul continuousOn_const
  have hReal : IntervalIntegrable
      (fun x : Real => Inv.inv x * delta) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact hInv.mul continuousOn_const
  calc
    norm (intervalIntegral
          (fun x : Real => HSMul.hSMul (Inv.inv x) (f x)) a b volume -
        HSMul.hSMul (Real.log (b / a)) V) =
        norm (intervalIntegral
          (fun x : Real => HSMul.hSMul (Inv.inv x) (f x - V))
          a b volume) := by
      congr 1
      have hConstIntegral : HSMul.hSMul (Real.log (b / a)) V =
          intervalIntegral
            (fun x : Real => HSMul.hSMul (Inv.inv x) V) a b volume := by
        rw [intervalIntegral.integral_smul_const,
          integral_inv_of_pos ha hb]
      rw [hConstIntegral, <- intervalIntegral.integral_sub hWeighted hConst]
      congr 1
      funext x
      exact (smul_sub _ _ _).symm
    _ <= abs (intervalIntegral
        (fun x : Real => Inv.inv x * delta) a b volume) := by
      apply intervalIntegral.norm_integral_le_abs_of_norm_le
      . filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
        have hxPos : 0 < x :=
          lt_of_lt_of_le (lt_min ha hb) (uIoc_subset_uIcc hx).1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxPos)]
        exact mul_le_mul_of_nonneg_left (hBound x hx)
          (inv_nonneg.mpr hxPos.le)
      . exact hReal
    _ = delta * abs (Real.log (b / a)) := by
      simp_rw [mul_comm]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb]
      rw [abs_mul, abs_of_nonneg hDelta]
def Q12
    (X b : Real) (z : Complex) : Complex :=
  (X : Complex) ^ (z - (b : Complex)) / ((b : Complex) - z)
def Qg
    (X b : Real) (z : Complex) : Complex :=
  Qd z -
    Qr X z +
      Q12 X b z
def Q33
    (X b : Real) (z : Complex) : Complex :=
  integral (volume.restrict (Ioi X)) (fun x : Real =>
    (x : Complex) ^ (z - 1) *
      (Q8 b x : Complex))
variable [RS_prime.pntFact] in
theorem Q5i
    {X b : Real} (hX : 3 <= X)
    (hPos : forall x : Real, X < x ->
      0 <= Q8 b x) {z : Complex} :
    complexMGF (fun x : Real => Real.log x)
        (Qe X b) z =
      Q33 X b z := by
  have hDensity := Q3a
    (X := X) (b := b) hX
  let measurableDensity : Real -> ENNReal :=
    hDensity.mk (Qq b)
  have hDensityEq : Filter.Eventually
      (fun x : Real => Qq b x =
        measurableDensity x)
      (ae (volume.restrict (Ioi X))) := hDensity.ae_eq_mk
  have hDensityTop : Filter.Eventually
      (fun x : Real => measurableDensity x < Top.top)
      (ae (volume.restrict (Ioi X))) := by
    filter_upwards [hDensityEq] with x hx
    rw [<- hx]
    exact ENNReal.ofReal_lt_top
  have hMeasureEq :
      (volume.restrict (Ioi X)).withDensity
          (Qq b) =
        (volume.restrict (Ioi X)).withDensity measurableDensity :=
    withDensity_congr_ae hDensityEq
  unfold complexMGF Qe
  rw [hMeasureEq, integral_withDensity_eq_integral_toReal_smul
    hDensity.measurable_mk hDensityTop]
  unfold Q33
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hDensityEq] with x hx hdx
  have hxPos : 0 < x := lt_of_lt_of_le (by norm_num) (hX.trans hx.le)
  have hxNe : Not ((x : Complex) = 0) :=
    Complex.ofReal_ne_zero.mpr hxPos.ne'
  have hTail : 0 <= Q8 b x := hPos x hx
  have hWeighted : 0 <= x ^ (-1 : Real) *
      Q8 b x :=
    mul_nonneg (Real.rpow_nonneg hxPos.le _) hTail
  have hExp : Complex.exp (z * (Real.log x : Complex)) =
      (x : Complex) ^ z := by
    rw [Complex.cpow_def_of_ne_zero hxNe, <- Complex.ofReal_log hxPos.le]
    congr 1
    ring
  change SMul.smul (measurableDensity x).toReal
      (Complex.exp (z * (Real.log x : Complex))) =
    (x : Complex) ^ (z - 1) *
      (Q8 b x : Complex)
  rw [<- hdx]
  unfold Qq
  rw [ENNReal.toReal_ofReal hWeighted]
  change ((x ^ (-1 : Real) * Q8 b x : Real) : Complex) *
      Complex.exp (z * (Real.log x : Complex)) =
    (x : Complex) ^ (z - 1) *
      (Q8 b x : Complex)
  rw [hExp]
  push_cast
  calc
    ((x ^ (-1 : Real) : Real) : Complex) *
          (Q8 b x : Complex) * (x : Complex) ^ z =
        (((x ^ (-1 : Real) : Real) : Complex) * (x : Complex) ^ z) *
          (Q8 b x : Complex) := by ring
    _ = ((x : Complex) ^ ((-1 : Real) : Complex) *
          (x : Complex) ^ z) *
          (Q8 b x : Complex) := by
      rw [Complex.ofReal_cpow hxPos.le]
    _ = (x : Complex) ^ (((-1 : Real) : Complex) + z) *
          (Q8 b x : Complex) := by
      rw [Complex.cpow_add _ _ hxNe]
    _ = (x : Complex) ^ (z - 1) *
          (Q8 b x : Complex) := by
      congr 2
      norm_num [sub_eq_add_neg, add_comm]
theorem Q7o
    {X b : Real} (hX : 0 < X) {z : Complex} (hz : z.re < b) :
    integral (volume.restrict (Ioi X)) (fun x : Real =>
        (x : Complex) ^ (z - 1) * ((x ^ (-b) : Real) : Complex)) =
      Q12 X b z := by
  have hExponent : (z - (b : Complex) - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    linarith
  calc
    integral (volume.restrict (Ioi X)) (fun x : Real =>
        (x : Complex) ^ (z - 1) * ((x ^ (-b) : Real) : Complex)) =
        integral (volume.restrict (Ioi X)) (fun x : Real =>
          (x : Complex) ^ (z - (b : Complex) - 1)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hxPos : 0 < x := hX.trans hx
      have hxNe : Not ((x : Complex) = 0) :=
        Complex.ofReal_ne_zero.mpr hxPos.ne'
      change (x : Complex) ^ (z - 1) *
          ((x ^ (-b) : Real) : Complex) =
        (x : Complex) ^ (z - (b : Complex) - 1)
      rw [Complex.ofReal_cpow hxPos.le]
      rw [<- Complex.cpow_add _ _ hxNe]
      congr 1
      push_cast
      ring
    _ = -(X : Complex) ^ (z - (b : Complex) - 1 + 1) /
          (z - (b : Complex) - 1 + 1) :=
      integral_Ioi_cpow_of_lt hExponent hX
    _ = Q12 X b z := by
      unfold Q12
      have hDen : Not (z - (b : Complex) = 0) := by
        intro hEq
        have hRe := congrArg Complex.re hEq
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hRe
        linarith
      have hDen' : Not ((b : Complex) - z = 0) := by
        exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hDen))
      field_simp [hDen, hDen']
      ring
theorem Q40
    {X b : Real} (hX : 0 < X) {z : Complex}
    (hz : Not (z = (b : Complex))) :
    AnalyticAt Complex (Q12 X b) z := by
  have hXNe : Not ((X : Complex) = 0) :=
    Complex.ofReal_ne_zero.mpr hX.ne'
  have hNumerator : AnalyticAt Complex (fun w : Complex =>
      (X : Complex) ^ (w - (b : Complex))) z := by
    have hDiff : Differentiable Complex (fun w : Complex =>
        (X : Complex) ^ (w - (b : Complex))) := by
      intro w
      exact (differentiableAt_id.sub_const (b : Complex)).const_cpow
        (Or.inl hXNe)
    exact hDiff.analyticAt z
  have hDenominator : AnalyticAt Complex
      (fun w : Complex => (b : Complex) - w) z := by
    fun_prop
  unfold Q12
  exact hNumerator.div hDenominator (sub_ne_zero.mpr (Ne.symm hz))
variable [RS_prime.pntFact] in
theorem Q4d
    {z : Complex} (hz : z.re < 0) :
    IntegrableOn (fun x : Real =>
      (x : Complex) ^ (z - 1) * (Qf x : Complex))
      (Ioi (3 : Real)) := by
  have hTriple := Q3j hz
  have hOuter := hTriple.integral_prod_left
  apply hOuter.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact Q65 hx.le
variable [RS_prime.pntFact] in
theorem Q5m
    {z : Complex} (hz : z.re < 0) :
    Qd z = Q3k z := by
  unfold Qd
  calc
    integral (volume.restrict (Ioi (0 : Real)))
        (Q0 z) =
        integral (volume.restrict (Ioi (0 : Real)))
          (Q1e z) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      exact Q55 hz hu
    _ = Q3k z :=
      (Q82 hz).symm
variable [RS_prime.pntFact] in
theorem Q8q
    {X : Real} (hX : 3 <= X) {z : Complex} (hz : z.re < 0) :
    Q3k z = Qr X z +
      integral (volume.restrict (Ioi X)) (fun x : Real =>
        (x : Complex) ^ (z - 1) * (Qf x : Complex)) := by
  have hJThree := Q4d hz
  have hJX : IntegrableOn (fun x : Real =>
      (x : Complex) ^ (z - 1) * (Qf x : Complex)) (Ioi X) :=
    hJThree.mono_set (Ioi_subset_Ioi hX)
  have hJStartup : IntegrableOn (fun x : Real =>
      (x : Complex) ^ (z - 1) * (Qf x : Complex)) (Ioc 3 X) :=
    hJThree.mono_set Ioc_subset_Ioi_self
  unfold Q3k Qr
  rw [<- Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
  . exact hJStartup
  . exact hJX
theorem Q87
    {X b : Real} (hX : 0 < X) {z : Complex} (hz : z.re < b) :
    IntegrableOn (fun x : Real =>
      (x : Complex) ^ (z - 1) * ((x ^ (-b) : Real) : Complex))
      (Ioi X) := by
  have hExponent : (z - (b : Complex) - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    linarith
  have hBase := integrableOn_Ioi_cpow_of_lt hExponent hX
  apply hBase.congr_fun
  . intro x hx
    have hxPos : 0 < x := hX.trans hx
    have hxNe : Not ((x : Complex) = 0) :=
      Complex.ofReal_ne_zero.mpr hxPos.ne'
    change (x : Complex) ^ (z - (b : Complex) - 1) =
      (x : Complex) ^ (z - 1) * ((x ^ (-b) : Real) : Complex)
    rw [Complex.ofReal_cpow hxPos.le]
    rw [<- Complex.cpow_add _ _ hxNe]
    congr 1
    push_cast
    ring
  . exact measurableSet_Ioi
variable [RS_prime.pntFact] in
theorem Q5q
    {X b : Real} (hX : 3 <= X) (hb : 0 < b)
    {z : Complex} (hz : z.re < 0) :
    Q33 X b z =
      Qg X b z := by
  have hJThree := Q4d hz
  have hJX : IntegrableOn (fun x : Real =>
      (x : Complex) ^ (z - 1) * (Qf x : Complex)) (Ioi X) :=
    hJThree.mono_set (Ioi_subset_Ioi hX)
  have hXPos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hzB : z.re < b := lt_trans hz hb
  have hRpow := Q87
    hXPos hzB
  have hDecomp : (fun x : Real =>
      (x : Complex) ^ (z - 1) *
        (Q8 b x : Complex)) =
      (fun x : Real =>
        (x : Complex) ^ (z - 1) * (Qf x : Complex)) +
      (fun x : Real =>
        (x : Complex) ^ (z - 1) * ((x ^ (-b) : Real) : Complex)) := by
    funext x
    unfold Q8
    push_cast
    simp only [Pi.add_apply]
    ring
  unfold Q33
    Qg
  rw [hDecomp]
  change integral (volume.restrict (Ioi X)) (fun x : Real =>
      (x : Complex) ^ (z - 1) * (Qf x : Complex) +
        (x : Complex) ^ (z - 1) * ((x ^ (-b) : Real) : Complex)) = _
  rw [integral_add hJX hRpow]
  rw [Q7o hXPos hzB]
  have hSplit := Q8q hX hz
  rw [<- Q5m hz] at hSplit
  rw [hSplit]
  ring
variable [RS_prime.pntFact] in
theorem Q6r
    {X b : Real} (hX : 3 <= X) (hb : 0 < b)
    (hPos : forall x : Real, X < x ->
      0 <= Q8 b x)
    {z : Complex} (hz : z.re < 0) :
    complexMGF (fun x : Real => Real.log x)
        (Qe X b) z =
      Qg X b z := by
  rw [Q5i hX hPos]
  exact Q5q
    hX hb hz
def Q2 (rho : Complex) (eps : Real) : Complex :=
  (1 - rho) - (eps : Complex)
variable [RS_prime.pntFact] in
theorem Q43
    {X b : Real} (hX : 3 <= X) {rho : Complex}
    (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOne : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0))
    {eps : Real} (hEps : 0 < eps) :
    AnalyticAt Complex
      (Qg X b)
      (Q2 rho eps) := by
  have hJ := Q4u
    hZero hHalf hOne hRay hEps
  have hStartup := Q2f hX
    (Q2 rho eps)
  have hIm : Not (rho.im = 0) :=
    Qu hZero
      (lt_trans (by norm_num) hHalf) hOne
  have hPointIm : (Q2 rho eps).im = -rho.im := by
    unfold Q2
    simp
  have hPointNeB : Not (Q2 rho eps = (b : Complex)) := by
    intro hEq
    have hEqIm := congrArg Complex.im hEq
    rw [hPointIm, Complex.ofReal_im] at hEqIm
    exact hIm (neg_eq_zero.mp hEqIm)
  have hRpow := Q40
    (lt_of_lt_of_le (by norm_num) hX) hPointNeB
  unfold Qg
  exact (hJ.sub hStartup).add hRpow
variable [RS_prime.pntFact] in
theorem Q88
    {X b : Real} (hX : 3 <= X) (hb : 0 < b) (hbHalf : b <= 1 / 2)
    (hPos : forall x : Real, X < x ->
      0 <= Q8 b x)
    {rho : Complex} (hHalf : (1 / 2 : Real) < rho.re)
    (hLower : 1 - rho.re < b)
    {eps : Real} (hEps : 0 <= eps) :
    AnalyticAt Complex
      (complexMGF (fun x : Real => Real.log x)
        (Qe X b))
      (Q2 rho eps) := by
  apply Q47
    hX hb hbHalf hPos
  unfold Q2
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  linarith [hLower]
variable [RS_prime.pntFact] in
theorem Q79
    {X b : Real} (hX : 3 <= X) (hb : 0 < b) (hbHalf : b <= 1 / 2)
    (hPos : forall x : Real, X < x ->
      0 <= Q8 b x)
    {rho : Complex} (hHalf : (1 / 2 : Real) < rho.re)
    (hLower : 1 - rho.re < b)
    {eps : Real} (hEps : 0 <= eps) :
    AnalyticAt Real (fun e : Real =>
      complexMGF (fun x : Real => Real.log x)
        (Qe X b)
        (Q2 rho e)) eps := by
  have hOuterComplex := Q88
    hX hb hbHalf hPos hHalf hLower hEps
  have hOuterReal : AnalyticAt Real
      (complexMGF (fun x : Real => Real.log x)
        (Qe X b))
      (Q2 rho eps) := hOuterComplex.restrictScalars
  have hInner : AnalyticAt Real (Q2 rho) eps := by
    unfold Q2
    exact analyticAt_const.sub (Complex.ofRealCLM.analyticAt eps)
  exact hOuterReal.comp_of_eq hInner rfl
variable [RS_prime.pntFact] in
theorem Q3t
    {X b : Real} (hX : 3 <= X) {rho : Complex}
    (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOne : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0))
    {eps : Real} (hEps : 0 < eps) :
    AnalyticAt Real (fun e : Real =>
      Qg X b
        (Q2 rho e)) eps := by
  have hOuterComplex :=
    Q43
      (b := b) hX hZero hHalf hOne hRay hEps
  have hOuterReal : AnalyticAt Real
      (Qg X b)
      (Q2 rho eps) := hOuterComplex.restrictScalars
  have hInner : AnalyticAt Real (Q2 rho) eps := by
    unfold Q2
    exact analyticAt_const.sub (Complex.ofRealCLM.analyticAt eps)
  exact hOuterReal.comp_of_eq hInner rfl
variable [RS_prime.pntFact] in
theorem Q64
    {X b : Real} (hX : 3 <= X) (hb : 0 < b) (hbHalf : b <= 1 / 2)
    (hPos : forall x : Real, X < x ->
      0 <= Q8 b x)
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOne : rho.re < 1)
    (hLower : 1 - rho.re < b)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0))
    {eps : Real} (hEps : 0 < eps) :
    complexMGF (fun x : Real => Real.log x)
        (Qe X b)
        (Q2 rho eps) =
      Qg X b
        (Q2 rho eps) := by
  let F : Real -> Complex := fun e : Real =>
    complexMGF (fun x : Real => Real.log x)
      (Qe X b)
      (Q2 rho e)
  let G : Real -> Complex := fun e : Real =>
    Qg X b
      (Q2 rho e)
  have hF : AnalyticOnNhd Real F (Ioi (0 : Real)) := by
    intro e he
    dsimp [F]
    exact Q79
      hX hb hbHalf hPos hHalf hLower (mem_Ioi.mp he).le
  have hG : AnalyticOnNhd Real G (Ioi (0 : Real)) := by
    intro e he
    dsimp [G]
    exact
      Q3t
        hX hZero hHalf hOne hRay (mem_Ioi.mp he)
  have hEqNhd : Filter.EventuallyEq (nhds (2 : Real)) F G := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 : Real) < 2)] with e he
    dsimp [F, G]
    apply Q6r
      hX hb hPos
    unfold Q2
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    linarith [mem_Ioi.mp he]
  have hEqOn : EqOn F G (Ioi (0 : Real)) :=
    hF.eqOn_of_preconnected_of_eventuallyEq hG
      (convex_Ioi (0 : Real)).isPreconnected (by norm_num) hEqNhd
  exact hEqOn hEps
def Q1b
    (rho : Complex) (eps v : Real) : Complex :=
  (v : Complex) * Q1e
    (Q2 rho eps) (v - eps)
theorem Q6x
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOneRe : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0))
    {eps u : Real} (hEps : 0 < eps) (hU : 0 < u) :
    Q0
        (Q2 rho eps) u =
      Q1e
        (Q2 rho eps) u := by
  have hIm : Not (rho.im = 0) :=
    Qu hZero
      (lt_trans (by norm_num) hHalf) hOneRe
  have hzZero : Not (Q2 rho eps = 0) := by
    intro hEq
    have hEqIm := congrArg Complex.im hEq
    unfold Q2 at hEqIm
    simp only [Complex.sub_im, Complex.one_im, Complex.ofReal_im,
      Complex.zero_im] at hEqIm
    apply hIm
    linarith
  let s : Complex := rho + ((eps + u : Real) : Complex)
  have hShift :
      (((u + 1 : Real) : Complex) -
          Q2 rho eps) = s := by
    dsimp [s, Q2]
    push_cast
    ring
  have hsIm : s.im = rho.im := by
    dsimp [s]
    simp
  have hsZero : Not (s = 0) := by
    intro hEq
    have hEqIm := congrArg Complex.im hEq
    rw [hsIm, Complex.zero_im] at hEqIm
    exact hIm hEqIm
  have hsOne : Not (s = 1) := by
    intro hEq
    have hEqIm := congrArg Complex.im hEq
    rw [hsIm, Complex.one_im] at hEqIm
    exact hIm hEqIm
  have hZeta : Not (riemannZeta s = 0) := by
    dsimp [s]
    exact hRay (eps + u) (by linarith)
  have hBaseRe : 1 < (((u + 1 : Real) : Complex)).re := by
    simp
    linarith
  have hBaseEq :=
    Q1c hBaseRe
  have hShiftEq :=
    Q4c hsZero hsOne hZeta
  unfold Q0
  rw [dslope_of_ne _ hzZero]
  unfold slope
  rw [Q1j]
  unfold Q3 Q1e
  rw [hBaseEq, hShift, hShiftEq]
  simp only [sub_zero, smul_eq_mul, vsub_eq_sub]
  field_simp [hzZero]
def Qk
    (rho : Complex) (eps v : Real) : Complex :=
  (v : Complex) * Q0
    (Q2 rho eps) (v - eps)
theorem Q6q
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOneRe : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0))
    {eps v : Real} (hEps : 0 < eps) (hEpsV : eps < v) :
    Qk rho eps v =
      Q1b rho eps v := by
  unfold Qk
    Q1b
  rw [Q6x
    hZero hHalf hOneRe hRay hEps (by linarith)]
theorem Q7n
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOneRe : rho.re < 1) :
    Exists fun d : Complex => And (Not (d = 0))
      (Tendsto (fun p : Prod Real Real =>
          Q1b rho p.1 p.2)
        (nhdsWithin ((0 : Real), (0 : Real))
          {p : Prod Real Real | And (0 < p.1) (p.1 < p.2)})
        (nhds d)) := by
  have hRhoZero : Not (rho = 0) := by
    intro hEq
    rw [hEq] at hHalf
    norm_num at hHalf
  have hRhoOne : Not (rho = 1) := by
    intro hEq
    rw [hEq] at hOneRe
    norm_num at hOneRe
  choose c hc hPole using
    Q69
      hZero hRhoZero hRhoOne
  let D : Set (Prod Real Real) :=
    {p : Prod Real Real | And (0 < p.1) (p.1 < p.2)}
  let l : Filter (Prod Real Real) :=
    nhdsWithin ((0 : Real), (0 : Real)) D
  let u : Prod Real Real -> Real := fun p => p.2 - p.1
  let z : Prod Real Real -> Complex := fun p =>
    Q2 rho p.1
  let z0 : Complex := 1 - rho
  have hFst : Tendsto (fun p : Prod Real Real => p.1) l (nhds 0) := by
    exact continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
  have hSnd : Tendsto (fun p : Prod Real Real => p.2) l (nhds 0) := by
    exact continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds
  have hU : Tendsto u l (nhds 0) := by
    dsimp [u]
    simpa using hSnd.sub hFst
  have hSndPos : Filter.Eventually
      (fun p : Prod Real Real => 0 < p.2) l := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact hp.1.trans hp.2
  have hUPos : Filter.Eventually (fun p : Prod Real Real => 0 < u p) l := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    dsimp [u]
    linarith [hp.2]
  have hSndWithin : Tendsto (fun p : Prod Real Real => p.2) l
      (nhdsWithin 0 (Ioi (0 : Real))) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact And.intro hSnd hSndPos
  have hUWithin : Tendsto u l (nhdsWithin 0 (Ioi (0 : Real))) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact And.intro hU hUPos
  have hPoleComp : Tendsto (fun p : Prod Real Real =>
      (p.2 : Complex) *
        Qb 3 (rho + (p.2 : Complex)))
      l (nhds c) := hPole.comp hSndWithin
  have hBaseArg : Tendsto (fun p : Prod Real Real =>
      (((u p + 1 : Real) : Complex))) l
      (nhdsWithin 1 (Set.compl {(1 : Complex)})) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    . have hCast : Tendsto (fun p : Prod Real Real => (u p : Complex))
          l (nhds 0) := Complex.continuous_ofReal.continuousAt.tendsto.comp hU
      simpa using hCast.add tendsto_const_nhds
    . filter_upwards [hUPos] with p hp
      apply Set.mem_compl_singleton_iff.mpr
      intro hEq
      have hRe := congrArg Complex.re hEq
      simp only [Complex.ofReal_re, Complex.one_re] at hRe
      linarith
  have hBaseTail : Tendsto (fun p : Prod Real Real =>
      Qb 3
        (((u p + 1 : Real) : Complex))) l
      (nhds (-(logDeriv Q6 1 + 1) -
        Qz 3 1)) :=
    Q7l.comp hBaseArg
  have hSndCast : Tendsto (fun p : Prod Real Real => (p.2 : Complex))
      l (nhds 0) := Complex.continuous_ofReal.continuousAt.tendsto.comp hSnd
  have hScaledBase : Tendsto (fun p : Prod Real Real =>
      (p.2 : Complex) * Qb 3
        (((u p + 1 : Real) : Complex))) l (nhds 0) := by
    simpa using hSndCast.mul hBaseTail
  have hZ : Tendsto z l (nhds z0) := by
    have hFstCast : Tendsto (fun p : Prod Real Real => (p.1 : Complex))
        l (nhds 0) := Complex.continuous_ofReal.continuousAt.tendsto.comp hFst
    dsimp [z, z0, Q2]
    simpa using (tendsto_const_nhds.sub hFstCast)
  have hz0Ne : Not (z0 = 0) := by
    dsimp [z0]
    exact sub_ne_zero.mpr (Ne.symm hRhoOne)
  have hNumerator : Tendsto (fun p : Prod Real Real =>
      (((u p + 1 : Real) : Complex))) l (nhds 1) := by
    have hCast : Tendsto (fun p : Prod Real Real => (u p : Complex))
        l (nhds 0) := Complex.continuous_ofReal.continuousAt.tendsto.comp hU
    simpa using hCast.add tendsto_const_nhds
  have hPrefactor : Tendsto (fun p : Prod Real Real =>
      (((u p + 1 : Real) : Complex)) / z p) l (nhds (1 / z0)) :=
    hNumerator.div hZ hz0Ne
  have hPowerAt : Tendsto (fun p : Prod Real Real =>
      (3 : Complex) ^ (z p)) l (nhds ((3 : Complex) ^ z0)) := by
    have hContinuous : ContinuousAt (fun w : Complex =>
        (3 : Complex) ^ w) z0 := by
      fun_prop
    exact hContinuous.tendsto.comp hZ
  have hDifference : Tendsto (fun p : Prod Real Real =>
      (p.2 : Complex) *
          Qb 3 (rho + (p.2 : Complex)) -
        (3 : Complex) ^ (z p) *
          ((p.2 : Complex) * Qb 3
            (((u p + 1 : Real) : Complex)))) l (nhds c) := by
    simpa using hPoleComp.sub (hPowerAt.mul hScaledBase)
  let d : Complex := c / z0
  have hd : Not (d = 0) := div_ne_zero hc hz0Ne
  refine Exists.intro d (And.intro hd ?_)
  have hProduct := hPrefactor.mul hDifference
  convert hProduct using 1
  . funext p
    have hShift :
        ((((p.2 - p.1 + 1 : Real) : Complex) -
            Q2 rho p.1)) =
          rho + (p.2 : Complex) := by
      unfold Q2
      push_cast
      ring
    unfold Q1b
      Q1e
    rw [hShift]
    dsimp [u, z, Q2]
    ring
  . dsimp [d]
    ring
theorem Q8j
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOneRe : rho.re < 1) :
    Exists fun d : Complex => Exists fun r : Real =>
      And (Not (d = 0))
        (And (0 < r) (And (r < 1 / 2)
          (forall eps v : Real, 0 < eps -> eps < v -> v <= r ->
            norm (Q1b rho eps v - d) <=
              norm d / 4))) := by
  choose d hd hLimit using
    Q7n hZero hHalf hOneRe
  have hdNorm : 0 < norm d := norm_pos_iff.mpr hd
  have hClose : Filter.Eventually
      (fun p : Prod Real Real =>
        norm (Q1b rho p.1 p.2 - d) <
          norm d / 4)
      (nhdsWithin ((0 : Real), (0 : Real))
        {p : Prod Real Real | And (0 < p.1) (p.1 < p.2)}) := by
    have hBall := hLimit.eventually
      (Metric.ball_mem_nhds d (by positivity : 0 < norm d / 4))
    simpa [Metric.mem_ball, dist_eq_norm] using hBall
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hClose
  choose eta hEta hCloseEta using hClose
  let r : Real := min (eta / 2) (1 / 4)
  have hrPos : 0 < r := by
    dsimp [r]
    exact lt_min (by positivity) (by norm_num)
  have hrHalf : r < 1 / 2 := by
    dsimp [r]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hrEta : r < eta := by
    dsimp [r]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine Exists.intro d (Exists.intro r
    (And.intro hd (And.intro hrPos (And.intro hrHalf ?_))))
  intro eps v hEps hEpsV hVr
  have hVPos : 0 < v := hEps.trans hEpsV
  have hDist : dist (eps, v) ((0 : Real), (0 : Real)) < eta := by
    change max (dist eps 0) (dist v 0) < eta
    rw [max_lt_iff]
    constructor
    . rw [Real.dist_eq, sub_zero, abs_of_pos hEps]
      exact hEpsV.trans_le hVr |>.trans hrEta
    . rw [Real.dist_eq, sub_zero, abs_of_pos hVPos]
      exact hVr.trans_lt hrEta
  exact (hCloseEta hDist (And.intro hEps hEpsV)).le
theorem Q4h
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOneRe : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0))
    {eps r : Real} (hEps : 0 < eps) (hEpsR : eps < r)
    (hWidth : r - eps <= 1) :
    IntervalIntegrable
      (Qk rho eps)
      volume eps r := by
  have hIm : Not (rho.im = 0) :=
    Qu hZero
      (lt_trans (by norm_num) hHalf) hOneRe
  have hzZero : Not (Q2 rho eps = 0) := by
    intro hEq
    have hEqIm := congrArg Complex.im hEq
    unfold Q2 at hEqIm
    simp only [Complex.sub_im, Complex.one_im, Complex.ofReal_im,
      Complex.zero_im] at hEqIm
    apply hIm
    linarith
  apply ContinuousOn.intervalIntegrable
  intro v hv
  have hvIcc : Membership.mem (Icc eps r) v := by
    simpa [uIcc, min_eq_left hEpsR.le, max_eq_right hEpsR.le] using hv
  have hU : 0 <= v - eps := by linarith [hvIcc.1]
  have hULe : v - eps <= 1 := by linarith [hvIcc.2]
  let s : Complex := rho + (v : Complex)
  have hsIm : s.im = rho.im := by
    dsimp [s]
    simp
  have hsZero : Not (s = 0) := by
    intro hEq
    have hEqIm := congrArg Complex.im hEq
    rw [hsIm, Complex.zero_im] at hEqIm
    exact hIm hEqIm
  have hsOne : Not (s = 1) := by
    intro hEq
    have hEqIm := congrArg Complex.im hEq
    rw [hsIm, Complex.one_im] at hEqIm
    exact hIm hEqIm
  have hVPos : 0 < v := hEps.trans_le hvIcc.1
  have hZeta : Not (riemannZeta s = 0) := by
    dsimp [s]
    exact hRay v hVPos
  have hFactor : Not (Q6 s = 0) :=
    Q1i hsOne hZeta
  have hShift :
      ((((v - eps + 1 : Real) : Complex) -
          Q2 rho eps)) = s := by
    dsimp [s, Q2]
    push_cast
    ring
  have hShiftZero : Not
      ((((v - eps + 1 : Real) : Complex) -
          Q2 rho eps) = 0) := by
    rw [hShift]
    exact hsZero
  have hShiftFactor : Not
      (Q6
        (((v - eps + 1 : Real) : Complex) -
          Q2 rho eps) = 0) := by
    rw [hShift]
    exact hFactor
  have hJoint := Qp
    (u := v - eps) (z := Q2 rho eps)
    hU hzZero hShiftZero hShiftFactor
  have hEmbed : ContinuousAt (fun w : Real =>
      (w - eps, Q2 rho eps)) v := by
    fun_prop
  have hTail : ContinuousAt (fun w : Real =>
      Q0
        (Q2 rho eps) (w - eps)) v := by
    have hComp := hJoint.comp_of_eq hEmbed (by rfl)
    simpa [Function.comp_def] using hComp
  have hCast : ContinuousAt (fun w : Real => (w : Complex)) v := by
    fun_prop
  unfold Qk
  exact (hCast.mul hTail).continuousWithinAt
theorem Q7b
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOneRe : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0)) :
    Exists fun d : Complex => Exists fun r : Real =>
      And (Not (d = 0))
        (And (0 < r) (And (r < 1 / 2)
          (forall eps v : Real, 0 < eps -> eps < v -> v <= r ->
            norm
              (Qk rho eps v - d) <=
              norm d / 4))) := by
  choose d r hd hrPos hrHalf hUniform using
    Q8j hZero hHalf hOneRe
  refine Exists.intro d (Exists.intro r
    (And.intro hd (And.intro hrPos (And.intro hrHalf ?_))))
  intro eps v hEps hEpsV hVr
  rw [Q6q
    hZero hHalf hOneRe hRay hEps hEpsV]
  exact hUniform eps v hEps hEpsV hVr
theorem Q5k
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOneRe : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0)) :
    Exists fun d : Complex => Exists fun r : Real =>
      And (Not (d = 0))
        (And (0 < r) (And (r < 1 / 2)
          (forall eps : Real, 0 < eps -> eps < r ->
            norm (intervalIntegral (fun v : Real =>
                HSMul.hSMul (Inv.inv v)
                  (Qk rho eps v))
                eps r volume -
              HSMul.hSMul (Real.log (r / eps)) d) <=
              (norm d / 4) * abs (Real.log (r / eps))))) := by
  choose d r hd hrPos hrHalf hUniform using
    Q7b
      hZero hHalf hOneRe hRay
  refine Exists.intro d (Exists.intro r
    (And.intro hd (And.intro hrPos (And.intro hrHalf ?_))))
  intro eps hEps hEpsR
  have hInt :=
    Q4h
      hZero hHalf hOneRe hRay hEps hEpsR (by linarith)
  apply Q5t
    hInt hEps hrPos (by positivity)
  intro v hv
  have hvIoc : Membership.mem (Ioc eps r) v := by
    simpa [uIoc, min_eq_left hEpsR.le, max_eq_right hEpsR.le] using hv
  exact hUniform eps v hEps hvIoc.1 hvIoc.2
theorem Q5v
    {rho : Complex} {eps r : Real} (hEps : 0 < eps) (hEpsR : eps < r) :
    intervalIntegral (fun v : Real =>
        HSMul.hSMul (Inv.inv v)
          (Qk rho eps v))
        eps r volume =
      intervalIntegral
        (Q0
          (Q2 rho eps))
        0 (r - eps) volume := by
  calc
    intervalIntegral (fun v : Real =>
        HSMul.hSMul (Inv.inv v)
          (Qk rho eps v))
        eps r volume =
        intervalIntegral (fun v : Real =>
          Q0
            (Q2 rho eps) (v - eps))
          eps r volume := by
      apply intervalIntegral.integral_congr
      intro v hv
      have hvIcc : Membership.mem (Icc eps r) v := by
        simpa [uIcc, min_eq_left hEpsR.le,
          max_eq_right hEpsR.le] using hv
      have hvPos : 0 < v := hEps.trans_le hvIcc.1
      unfold Qk
      change ((Inv.inv v : Real) : Complex) *
          ((v : Complex) *
            Q0
              (Q2 rho eps) (v - eps)) =
        Q0
          (Q2 rho eps) (v - eps)
      rw [Complex.ofReal_inv]
      field_simp [Complex.ofReal_ne_zero.mpr hvPos.ne']
    _ = intervalIntegral
        (Q0
          (Q2 rho eps))
        (eps - eps) (r - eps) volume := by
      exact intervalIntegral.integral_comp_sub_right
        (Q0
          (Q2 rho eps)) eps
    _ = intervalIntegral
        (Q0
          (Q2 rho eps))
        0 (r - eps) volume := by ring_nf
theorem Q5j
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOneRe : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0)) :
    Exists fun d : Complex => Exists fun r : Real =>
      And (Not (d = 0))
        (And (0 < r) (And (r < 1 / 2)
          (forall eps : Real, 0 < eps -> eps < r ->
            (3 / 4 : Real) * norm d * Real.log (r / eps) <=
              norm (intervalIntegral
                (Q0
                  (Q2 rho eps))
                0 (r - eps) volume)))) := by
  choose d r hd hrPos hrHalf hEstimate using
    Q5k
      hZero hHalf hOneRe hRay
  refine Exists.intro d (Exists.intro r
    (And.intro hd (And.intro hrPos (And.intro hrHalf ?_))))
  intro eps hEps hEpsR
  let I : Complex := intervalIntegral (fun v : Real =>
      HSMul.hSMul (Inv.inv v)
        (Qk rho eps v))
      eps r volume
  let A : Complex := HSMul.hSMul (Real.log (r / eps)) d
  have hRatio : 1 < r / eps := (one_lt_div hEps).mpr hEpsR
  have hLogPos : 0 < Real.log (r / eps) := Real.log_pos hRatio
  have hErr : norm (I - A) <=
      (norm d / 4) * Real.log (r / eps) := by
    dsimp [I, A]
    simpa [abs_of_pos hLogPos] using hEstimate eps hEps hEpsR
  have hReverse : norm A - norm I <= norm (I - A) := by
    have hBasic := (le_abs_self (norm A - norm I)).trans
      (abs_norm_sub_norm_le A I)
    simpa [norm_sub_rev] using hBasic
  have hANorm : norm A = Real.log (r / eps) * norm d := by
    dsimp [A]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hLogPos]
  have hLowerI : (3 / 4 : Real) * norm d * Real.log (r / eps) <=
      norm I := by
    rw [hANorm] at hReverse
    have hdNorm : 0 <= norm d := norm_nonneg d
    nlinarith [hReverse.trans hErr]
  dsimp [I] at hLowerI
  have hIntegralEq :
      intervalIntegral (fun v : Real =>
          ((Inv.inv v : Real) : Complex) *
            Qk rho eps v)
          eps r volume =
        intervalIntegral
          (Q0
            (Q2 rho eps))
          0 (r - eps) volume := by
    simpa [smul_eq_mul] using
      (Q5v
        (rho := rho) hEps hEpsR)
  rw [hIntegralEq] at hLowerI
  exact hLowerI
theorem Q7w
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOneRe : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0))
    {r : Real} (hrPos : 0 < r) (hrHalf : r < 1 / 2) :
    Exists fun M : Real => And (0 <= M)
      (forall eps u : Real,
        Membership.mem (Icc (0 : Real) (r / 2)) eps ->
        Membership.mem (Icc (r / 2) (1 : Real)) u ->
        norm (Q0
          (Q2 rho eps) u) <= M) := by
  let K : Set (Prod Real Real) := fun p =>
    And (Membership.mem (Icc (0 : Real) (r / 2)) p.1)
      (Membership.mem (Icc (r / 2) (1 : Real)) p.2)
  let F : Prod Real Real -> Complex := fun p =>
    Q0
      (Q2 rho p.1) p.2
  have hKCompact : IsCompact K := by
    dsimp [K]
    exact (isCompact_Icc : IsCompact (Icc (0 : Real) (r / 2))).prod
      (isCompact_Icc : IsCompact (Icc (r / 2) (1 : Real)))
  have hKNonempty : K.Nonempty := by
    refine Exists.intro ((0 : Real), r / 2) ?_
    dsimp [K]
    exact And.intro (And.intro le_rfl (by positivity))
      (And.intro le_rfl (by linarith))
  have hIm : Not (rho.im = 0) :=
    Qu hZero
      (lt_trans (by norm_num) hHalf) hOneRe
  have hContinuous : ContinuousOn F K := by
    apply continuousOn_of_forall_continuousAt
    intro p hp
    change And (Membership.mem (Icc (0 : Real) (r / 2)) p.1)
      (Membership.mem (Icc (r / 2) (1 : Real)) p.2) at hp
    have hzZero : Not (Q2 rho p.1 = 0) := by
      intro hEq
      have hEqIm := congrArg Complex.im hEq
      unfold Q2 at hEqIm
      simp only [Complex.sub_im, Complex.one_im, Complex.ofReal_im,
        Complex.zero_im] at hEqIm
      apply hIm
      linarith
    let s : Complex := rho + ((p.1 + p.2 : Real) : Complex)
    have hsIm : s.im = rho.im := by
      dsimp [s]
      simp
    have hsZero : Not (s = 0) := by
      intro hEq
      have hEqIm := congrArg Complex.im hEq
      rw [hsIm, Complex.zero_im] at hEqIm
      exact hIm hEqIm
    have hsOne : Not (s = 1) := by
      intro hEq
      have hEqIm := congrArg Complex.im hEq
      rw [hsIm, Complex.one_im] at hEqIm
      exact hIm hEqIm
    have hSumPos : 0 < p.1 + p.2 := by
      linarith [hp.1.1, hp.2.1, hrPos]
    have hZeta : Not (riemannZeta s = 0) := by
      dsimp [s]
      exact hRay (p.1 + p.2) hSumPos
    have hFactor : Not (Q6 s = 0) :=
      Q1i hsOne hZeta
    have hShift :
        ((((p.2 + 1 : Real) : Complex) -
            Q2 rho p.1)) = s := by
      dsimp [s, Q2]
      push_cast
      ring
    have hShiftZero : Not
        ((((p.2 + 1 : Real) : Complex) -
            Q2 rho p.1) = 0) := by
      rw [hShift]
      exact hsZero
    have hShiftFactor : Not
        (Q6
          (((p.2 + 1 : Real) : Complex) -
            Q2 rho p.1) = 0) := by
      rw [hShift]
      exact hFactor
    have hJoint := Qp
      (u := p.2) (z := Q2 rho p.1)
      (by linarith [hp.2.1, hrPos]) hzZero hShiftZero hShiftFactor
    have hEmbed : ContinuousAt (fun q : Prod Real Real =>
        (q.2, Q2 rho q.1)) p := by
      unfold Q2
      fun_prop
    have hComp := hJoint.comp_of_eq hEmbed (by rfl)
    simpa [F, Function.comp_def] using hComp
  choose p hpK hpMax using
    hKCompact.exists_isMaxOn hKNonempty hContinuous.norm
  let M : Real := norm (F p)
  refine Exists.intro M (And.intro (norm_nonneg _) ?_)
  intro eps u hEps hU
  have hPair : K (eps, u) := by
    dsimp [K]
    exact And.intro hEps hU
  simpa [M, F] using hpMax hPair
theorem Q7f
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOneRe : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0))
    {r : Real} (hrPos : 0 < r) (hrHalf : r < 1 / 2) :
    Exists fun M : Real => And (0 <= M)
      (forall eps : Real, 0 <= eps -> eps <= r / 2 ->
        norm (intervalIntegral
          (Q0
            (Q2 rho eps))
          (r - eps) 1 volume) <= M) := by
  choose M hMNonneg hKernel using
    Q7w
      hZero hHalf hOneRe hRay hrPos hrHalf
  refine Exists.intro M (And.intro hMNonneg ?_)
  intro eps hEps hEpsLe
  have hLowerNonneg : 0 <= r - eps := by linarith
  have hLowerOne : r - eps <= 1 := by linarith
  have hPointwise : forall u : Real,
      Membership.mem (uIoc (r - eps) (1 : Real)) u ->
      norm (Q0
        (Q2 rho eps) u) <= M := by
    intro u hu
    have huIoc : Membership.mem (Ioc (r - eps) (1 : Real)) u := by
      simpa [uIoc, min_eq_left hLowerOne,
        max_eq_right hLowerOne] using hu
    apply hKernel eps u
    . exact And.intro hEps hEpsLe
    . exact And.intro (by linarith [huIoc.1]) huIoc.2
  have hNorm := intervalIntegral.norm_integral_le_of_norm_le_const hPointwise
  rw [abs_of_nonneg (by linarith : 0 <= (1 : Real) - (r - eps))] at hNorm
  nlinarith
theorem Q6i
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOneRe : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0)) :
    Exists fun d : Complex => Exists fun r : Real => Exists fun M : Real =>
      And (Not (d = 0))
        (And (0 < r) (And (r < 1 / 2) (And (0 <= M)
          (forall eps : Real, 0 < eps -> eps <= r / 2 ->
            (3 / 4 : Real) * norm d * Real.log (r / eps) - M <=
              norm (intervalIntegral
                (Q0
                  (Q2 rho eps))
                0 1 volume))))) := by
  choose d r hd hrPos hrHalf hSingular using
    Q5j
      hZero hHalf hOneRe hRay
  choose M hMNonneg hAway using
    Q7f
      hZero hHalf hOneRe hRay hrPos hrHalf
  refine Exists.intro d (Exists.intro r (Exists.intro M
    (And.intro hd (And.intro hrPos (And.intro hrHalf
      (And.intro hMNonneg ?_))))))
  intro eps hEps hEpsLe
  have hEpsR : eps < r := by linarith [hrPos]
  have hLowerNonneg : 0 <= r - eps := by linarith [hEpsLe, hrPos]
  have hLowerOne : r - eps <= 1 := by linarith [hrHalf]
  let f : Real -> Complex :=
    Q0
      (Q2 rho eps)
  have hIntegrableOn : IntegrableOn f (Ioc (0 : Real) 1) := by
    have hEventually :=
      Q1u
        hZero hHalf hOneRe hRay hEps
    have hAt := hEventually.self_of_nhds
    simpa [f, Q2] using hAt
  have hFullIntegrable : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff]
    simpa [uIoc, min_eq_left zero_le_one,
      max_eq_right zero_le_one] using hIntegrableOn
  have hLeftIntegrable : IntervalIntegrable f volume 0 (r - eps) := by
    apply hFullIntegrable.mono_set
    intro u hu
    have huSmall : Membership.mem (Icc (0 : Real) (r - eps)) u := by
      simpa [uIcc, min_eq_left hLowerNonneg,
        max_eq_right hLowerNonneg] using hu
    have huFull : Membership.mem (Icc (0 : Real) 1) u :=
      And.intro huSmall.1 (huSmall.2.trans hLowerOne)
    simpa [uIcc, min_eq_left zero_le_one,
      max_eq_right zero_le_one] using huFull
  have hRightIntegrable : IntervalIntegrable f volume (r - eps) 1 := by
    apply hFullIntegrable.mono_set
    intro u hu
    have huSmall : Membership.mem (Icc (r - eps) (1 : Real)) u := by
      simpa [uIcc, min_eq_left hLowerOne,
        max_eq_right hLowerOne] using hu
    have huFull : Membership.mem (Icc (0 : Real) 1) u :=
      And.intro (hLowerNonneg.trans huSmall.1) huSmall.2
    simpa [uIcc, min_eq_left zero_le_one,
      max_eq_right zero_le_one] using huFull
  let L : Complex := intervalIntegral f 0 (r - eps) volume
  let R : Complex := intervalIntegral f (r - eps) 1 volume
  let T : Complex := intervalIntegral f 0 1 volume
  have hDecomp : L + R = T := by
    dsimp [L, R, T]
    exact intervalIntegral.integral_add_adjacent_intervals
      hLeftIntegrable hRightIntegrable
  have hTriangle : norm L <= norm T + norm R := by
    calc
      norm L = norm ((L + R) - R) := by ring_nf
      _ <= norm (L + R) + norm R := norm_sub_le _ _
      _ = norm T + norm R := by rw [hDecomp]
  have hSing : (3 / 4 : Real) * norm d * Real.log (r / eps) <=
      norm L := by
    dsimp [L, f]
    exact hSingular eps hEps hEpsR
  have hAwayBound : norm R <= M := by
    dsimp [R, f]
    exact hAway eps hEps.le hEpsLe
  have hFinal : (3 / 4 : Real) * norm d * Real.log (r / eps) - M <=
      norm T := by
    linarith
  simpa [T, f] using hFinal
theorem Q71
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOneRe : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0)) :
    Tendsto (fun eps : Real =>
        norm (intervalIntegral
          (Q0
            (Q2 rho eps))
          0 1 volume))
      (nhdsWithin 0 (Ioi (0 : Real))) atTop := by
  choose d r M hd hrPos hrHalf hMNonneg hLower using
    Q6i
      hZero hHalf hOneRe hRay
  have hInv : Tendsto (fun eps : Real => Inv.inv eps)
      (nhdsWithin 0 (Ioi (0 : Real))) atTop := by
    simpa using (tendsto_inv_nhdsGT_zero :
      Tendsto (fun eps : Real => Inv.inv eps)
        (nhdsWithin 0 (Ioi (0 : Real))) atTop)
  have hRatio : Tendsto (fun eps : Real => r / eps)
      (nhdsWithin 0 (Ioi (0 : Real))) atTop := by
    have hMul := Tendsto.const_mul_atTop hrPos hInv
    simpa [div_eq_mul_inv] using hMul
  have hLog : Tendsto (fun eps : Real => Real.log (r / eps))
      (nhdsWithin 0 (Ioi (0 : Real))) atTop :=
    Real.tendsto_log_atTop.comp hRatio
  have hCoefficient : 0 < (3 / 4 : Real) * norm d :=
    mul_pos (by norm_num) (norm_pos_iff.mpr hd)
  have hScaled : Tendsto (fun eps : Real =>
      ((3 / 4 : Real) * norm d) * Real.log (r / eps))
      (nhdsWithin 0 (Ioi (0 : Real))) atTop :=
    Tendsto.const_mul_atTop hCoefficient hLog
  have hLowerTendsto : Tendsto (fun eps : Real =>
      (3 / 4 : Real) * norm d * Real.log (r / eps) - M)
      (nhdsWithin 0 (Ioi (0 : Real))) atTop := by
    simpa [mul_assoc, sub_eq_add_neg] using
      (tendsto_atTop_add_const_right
        (nhdsWithin 0 (Ioi (0 : Real))) (-M) hScaled)
  have hSmall : Filter.Eventually (fun eps : Real => eps <= r / 2)
      (nhdsWithin 0 (Ioi (0 : Real))) := by
    have hNhd : Membership.mem (nhds (0 : Real)) (Iio (r / 2)) :=
      Iio_mem_nhds (by positivity)
    have hNhdWithin : Filter.Eventually (fun eps : Real => eps < r / 2)
        (nhdsWithin 0 (Ioi (0 : Real))) :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hNhd
    filter_upwards [hNhdWithin] with eps hEps
    exact hEps.le
  have hEventualLower : Filter.Eventually (fun eps : Real =>
      (3 / 4 : Real) * norm d * Real.log (r / eps) - M <=
        norm (intervalIntegral
          (Q0
            (Q2 rho eps))
          0 1 volume))
      (nhdsWithin 0 (Ioi (0 : Real))) := by
    filter_upwards [self_mem_nhdsWithin, hSmall] with eps hEps hEpsLe
    exact hLower eps (mem_Ioi.mp hEps) hEpsLe
  exact tendsto_atTop_mono'
    (nhdsWithin 0 (Ioi (0 : Real))) hEventualLower hLowerTendsto
theorem Q3l
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOneRe : rho.re < 1) :
    AnalyticAt Complex Q9
      (Q2 rho 0) := by
  let center : Complex := Q2 rho 0
  have hIm : Not (rho.im = 0) :=
    Qu hZero
      (lt_trans (by norm_num) hHalf) hOneRe
  have hCenterIm : center.im = -rho.im := by
    dsimp [center, Q2]
    simp
  have hCenterNe : Not (center = 0) := by
    intro hEq
    have hZeroIm : center.im = 0 := by rw [hEq]; simp
    apply hIm
    linarith [hCenterIm, hZeroIm]
  have hCenterNorm : 0 < norm center := norm_pos_iff.mpr hCenterNe
  have hCenterRe : center.re = 1 - rho.re := by
    dsimp [center, Q2]
    simp
  have hReMargin : 0 < (3 / 4 : Real) - center.re := by
    rw [hCenterRe]
    linarith
  let d : Real := norm center / 2
  let R : Real := min (norm center / 2)
    (((3 / 4 : Real) - center.re) / 2)
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hRPos : 0 < R := by
    dsimp [R]
    exact lt_min (by positivity) (by positivity)
  have hGeometry : forall z : Complex,
      Membership.mem (Metric.ball center R) z ->
        And (z.re <= (3 / 4 : Real)) (d <= norm z) := by
    intro z hz
    have hzDist : dist z center < R := by
      simpa [Metric.mem_ball] using hz
    have hDistNorm : dist z center < norm center / 2 :=
      lt_of_lt_of_le hzDist (by
        dsimp [R]
        exact min_le_left _ _)
    have hDistRe : dist z center <
        ((3 / 4 : Real) - center.re) / 2 :=
      lt_of_lt_of_le hzDist (by
        dsimp [R]
        exact min_le_right _ _)
    have hReDiff : z.re - center.re <= dist z center := by
      calc
        z.re - center.re <= abs (z.re - center.re) := le_abs_self _
        _ = abs ((z - center).re) :=
          congrArg abs (Complex.sub_re z center).symm
        _ <= norm (z - center) := Complex.abs_re_le_norm _
        _ = dist z center := by rw [dist_eq_norm]
    have hTriangle : norm center <= dist center z + norm z := by
      have h := dist_triangle center z 0
      simpa [dist_zero_right] using h
    have hNorm : d <= norm z := by
      dsimp [d]
      rw [dist_comm center z] at hTriangle
      linarith
    exact And.intro (by linarith) hNorm
  apply Q2i
    hRPos hd
  intro z hz
  exact hGeometry z (by simpa [center] using hz)
theorem Q4l
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOneRe : rho.re < 1) :
    Tendsto (fun eps : Real =>
        Q9
          (Q2 rho eps))
      (nhdsWithin 0 (Ioi (0 : Real)))
      (nhds (Q9
        (Q2 rho 0))) := by
  have hOuter :=
    (Q3l
      hZero hHalf hOneRe).continuousAt.tendsto
  have hInner : Tendsto (Q2 rho)
      (nhdsWithin 0 (Ioi (0 : Real)))
      (nhds (Q2 rho 0)) := by
    have hContinuous : ContinuousAt (Q2 rho) 0 := by
      unfold Q2
      fun_prop
    exact hContinuous.tendsto.mono_left nhdsWithin_le_nhds
  exact hOuter.comp hInner
theorem Q3x
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOneRe : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0)) :
    Tendsto (fun eps : Real =>
        norm (Qd
          (Q2 rho eps)))
      (nhdsWithin 0 (Ioi (0 : Real))) atTop := by
  let l : Filter Real := nhdsWithin 0 (Ioi (0 : Real))
  let C : Real -> Complex := fun eps =>
    Qa
      (Q2 rho eps)
  let G : Real -> Complex := fun eps =>
    Q9
      (Q2 rho eps)
  let H : Real -> Complex := fun eps =>
    Qd
      (Q2 rho eps)
  have hCompact : Tendsto (fun eps : Real => norm (C eps)) l atTop := by
    have hBase := Q71
      hZero hHalf hOneRe hRay
    simpa [l, C, Qa,
      intervalIntegral.integral_of_le zero_le_one] using hBase
  let G0 : Complex := Q9
    (Q2 rho 0)
  have hLarge : Tendsto G l (nhds G0) := by
    simpa [l, G, G0] using
      Q4l
        hZero hHalf hOneRe
  have hLargeBound : Filter.Eventually (fun eps : Real =>
      norm (G eps) <= norm G0 + 1) l := by
    have hBall := hLarge.eventually
      (Metric.ball_mem_nhds G0 (by norm_num : (0 : Real) < 1))
    filter_upwards [hBall] with eps hEps
    have hDist : norm (G eps - G0) < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hEps
    calc
      norm (G eps) = norm ((G eps - G0) + G0) := by ring_nf
      _ <= norm (G eps - G0) + norm G0 := norm_add_le _ _
      _ <= norm G0 + 1 := by linarith
  have hEq : Filter.Eventually (fun eps : Real => H eps = C eps + G eps) l := by
    filter_upwards [self_mem_nhdsWithin] with eps hEps
    have hAt :=
      (Q1m
        hZero hHalf hOneRe hRay (mem_Ioi.mp hEps)).self_of_nhds
    simpa [H, C, G, Q2] using hAt
  have hLowerTendsto : Tendsto (fun eps : Real =>
      norm (C eps) - (norm G0 + 1)) l atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right l (-(norm G0 + 1)) hCompact)
  have hEventualLower : Filter.Eventually (fun eps : Real =>
      norm (C eps) - (norm G0 + 1) <= norm (H eps)) l := by
    filter_upwards [hLargeBound, hEq] with eps hGBound hAt
    have hTriangle : norm (C eps) <= norm (H eps) + norm (G eps) := by
      calc
        norm (C eps) = norm ((C eps + G eps) - G eps) := by ring_nf
        _ = norm (H eps - G eps) := by rw [hAt]
        _ <= norm (H eps) + norm (G eps) := norm_sub_le _ _
    linarith
  exact tendsto_atTop_mono' l hEventualLower hLowerTendsto
variable [RS_prime.pntFact] in
theorem Q3g
    {X b : Real} (hX : 3 <= X)
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOneRe : rho.re < 1)
    (hRay : forall v : Real, 0 < v ->
      Not (riemannZeta (rho + (v : Complex)) = 0)) :
    Tendsto (fun eps : Real =>
        norm (Qg X b
          (Q2 rho eps)))
      (nhdsWithin 0 (Ioi (0 : Real))) atTop := by
  let l : Filter Real := nhdsWithin 0 (Ioi (0 : Real))
  let J : Real -> Complex := fun eps =>
    Qd
      (Q2 rho eps)
  let D : Real -> Complex := fun eps =>
    -Qr X (Q2 rho eps) +
      Q12 X b
        (Q2 rho eps)
  let P : Real -> Complex := fun eps =>
    Qg X b
      (Q2 rho eps)
  have hJ : Tendsto (fun eps : Real => norm (J eps)) l atTop := by
    simpa [l, J] using
      Q3x
        hZero hHalf hOneRe hRay
  have hIm : Not (rho.im = 0) :=
    Qu hZero
      (lt_trans (by norm_num) hHalf) hOneRe
  have hPointNeB : Not (Q2 rho 0 = (b : Complex)) := by
    intro hEq
    have hEqIm := congrArg Complex.im hEq
    unfold Q2 at hEqIm
    simp only [Complex.sub_im, Complex.one_im, Complex.ofReal_im] at hEqIm
    apply hIm
    linarith
  have hCorrectionAnalytic : AnalyticAt Complex (fun z : Complex =>
      -Qr X z +
        Q12 X b z)
      (Q2 rho 0) := by
    exact (Q2f hX _).neg.add
      (Q40
        (lt_of_lt_of_le (by norm_num) hX) hPointNeB)
  let D0 : Complex :=
    -Qr X (Q2 rho 0) +
      Q12 X b
        (Q2 rho 0)
  have hInner : Tendsto (Q2 rho) l
      (nhds (Q2 rho 0)) := by
    have hContinuous : ContinuousAt (Q2 rho) 0 := by
      unfold Q2
      fun_prop
    exact hContinuous.tendsto.mono_left nhdsWithin_le_nhds
  have hD : Tendsto D l (nhds D0) := by
    have hComp := hCorrectionAnalytic.continuousAt.tendsto.comp hInner
    simpa [D, D0, Function.comp_def] using hComp
  have hDBound : Filter.Eventually (fun eps : Real =>
      norm (D eps) <= norm D0 + 1) l := by
    have hBall := hD.eventually
      (Metric.ball_mem_nhds D0 (by norm_num : (0 : Real) < 1))
    filter_upwards [hBall] with eps hEps
    have hDist : norm (D eps - D0) < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hEps
    calc
      norm (D eps) = norm ((D eps - D0) + D0) := by ring_nf
      _ <= norm (D eps - D0) + norm D0 := norm_add_le _ _
      _ <= norm D0 + 1 := by linarith
  have hEq : forall eps : Real, P eps = J eps + D eps := by
    intro eps
    unfold P J D Qg
    ring
  have hLowerTendsto : Tendsto (fun eps : Real =>
      norm (J eps) - (norm D0 + 1)) l atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right l (-(norm D0 + 1)) hJ)
  have hEventualLower : Filter.Eventually (fun eps : Real =>
      norm (J eps) - (norm D0 + 1) <= norm (P eps)) l := by
    filter_upwards [hDBound] with eps hBound
    have hTriangle : norm (J eps) <= norm (P eps) + norm (D eps) := by
      calc
        norm (J eps) = norm ((J eps + D eps) - D eps) := by ring_nf
        _ = norm (P eps - D eps) := by rw [hEq]
        _ <= norm (P eps) + norm (D eps) := norm_sub_le _ _
    linarith
  exact tendsto_atTop_mono' l hEventualLower hLowerTendsto
variable [RS_prime.pntFact] in
theorem Q6b
    {rho : Complex} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : Real) < rho.re) (hOneRe : rho.re < 1) :
    Exists fun b : Real => And (0 < b) (And (b < 1 / 2)
      (Qn Qf (fun x : Real => x ^ (-b)))) := by
  choose rhoMax hMaxZero hMaxHalf hMaxOne hMaxIm hRay using
    Q8u
      hZero hHalf hOneRe
  let b : Real := ((1 - rhoMax.re) + 1 / 2) / 2
  have hbPos : 0 < b := by
    dsimp [b]
    linarith
  have hbLower : 1 - rhoMax.re < b := by
    dsimp [b]
    linarith
  have hbHalf : b < 1 / 2 := by
    dsimp [b]
    linarith
  refine Exists.intro b (And.intro hbPos (And.intro hbHalf ?_))
  by_contra hNot
  choose X hX hPos hAnalytic using
    Q4i
      hbPos hbHalf.le hNot
  let l : Filter Real := nhdsWithin 0 (Ioi (0 : Real))
  let MGF : Real -> Complex := fun eps =>
    complexMGF (fun x : Real => Real.log x)
      (Qe X b)
      (Q2 rhoMax eps)
  let P : Real -> Complex := fun eps =>
    Qg X b
      (Q2 rhoMax eps)
  have hPointRe : (Q2 rhoMax 0).re =
      1 - rhoMax.re := by
    unfold Q2
    simp
  have hMGFAnalytic : AnalyticAt Complex
      (complexMGF (fun x : Real => Real.log x)
        (Qe X b))
      (Q2 rhoMax 0) := by
    apply hAnalytic
    rw [hPointRe]
    exact hbLower
  let MGF0 : Complex := complexMGF (fun x : Real => Real.log x)
    (Qe X b)
    (Q2 rhoMax 0)
  have hInner : Tendsto (Q2 rhoMax) l
      (nhds (Q2 rhoMax 0)) := by
    have hContinuous : ContinuousAt (Q2 rhoMax) 0 := by
      unfold Q2
      fun_prop
    exact hContinuous.tendsto.mono_left nhdsWithin_le_nhds
  have hMGF : Tendsto MGF l (nhds MGF0) := by
    have hComp := hMGFAnalytic.continuousAt.tendsto.comp hInner
    simpa [MGF, MGF0, Function.comp_def] using hComp
  have hEq : Filter.Eventually (fun eps : Real => MGF eps = P eps) l := by
    filter_upwards [self_mem_nhdsWithin] with eps hEps
    dsimp [MGF, P]
    exact Q64
      hX hbPos hbHalf.le hPos hMaxZero hMaxHalf hMaxOne hbLower hRay
      (mem_Ioi.mp hEps)
  have hPNormFinite : Tendsto (fun eps : Real => norm (P eps)) l
      (nhds (norm MGF0)) := by
    have hMGFNorm := hMGF.norm
    apply hMGFNorm.congr'
    filter_upwards [hEq] with eps hAt
    rw [hAt]
  have hPNormTop : Tendsto (fun eps : Real => norm (P eps)) l atTop := by
    simpa [l, P] using
      Q3g
        hX hMaxZero hMaxHalf hMaxOne hRay
  exact not_tendsto_nhds_of_tendsto_atTop hPNormTop (norm MGF0) hPNormFinite
variable [RS_prime.pntFact] in
theorem Q7e
    (hNotRH : Not RiemannHypothesis) :
    Exists fun b : Real => And (0 < b) (And (b < 1 / 2)
      (Qn Qf (fun x : Real => x ^ (-b)))) := by
  choose rho hZero hHalf hOneRe using
    Q5s hNotRH
  exact Q6b
    hZero hHalf hOneRe
end
end Robin1984
end
section
namespace Robin1984
noncomputable section
variable [RS_prime.pntFact] in
theorem Q74
    (hNotRH : Not RiemannHypothesis) :
    Not Robin1984.Core.Q7z := by
  choose b _hbPos hbHalf hJ using
    Q7e hNotRH
  have hbOne : b < 1 := lt_trans hbHalf (by norm_num)
  exact Q7x hbHalf
    (Q6c hbOne hJ)
variable [RS_prime.pntFact] in
theorem riemannHypothesis_of_nativeRobinInequalityAll
    (hRobin : Robin1984.Core.Q7z) :
    RiemannHypothesis := by
  by_contra hNotRH
  exact Q74 hNotRH hRobin
end
end Robin1984
end

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H2_R1.H2 := by
  intro hpnt hRobin
  have : RS_prime.pntFact := ⟨hpnt⟩
  exact Robin1984.riemannHypothesis_of_nativeRobinInequalityAll fun n hn => hRobin n hn
