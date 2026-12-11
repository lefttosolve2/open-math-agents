import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_109_R1
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Gaussian Perron reduction for the pure cubic term

The first hypothesis is a pointwise critical-line bound with exponent 4/25. The
second is a local critical-line mean-square bound. The Gaussian approximation
and its displaced Perron envelope are proved on the entire height rectangle.

The proof keeps the moving integer cutoff in the squared-integral estimate. The
two vertical sides are controlled by integrating the minimum of the pointwise
bound and the short-interval bound divided by the displacement. Their power
contribution has exponent 99/100. The horizontal edge and the smoothing error
give a bound of order X times log to the sixth power on each dyadic block.

Classical sources for the first two inputs:
- https://arxiv.org/abs/1408.5794
- https://arxiv.org/pdf/2105.06821#page=3
-/
-- Credit: @zainhash

open Complex MeasureTheory Set Filter Topology

namespace CubicContour

theorem rectangle_bound {F : ℂ → ℂ} {a b h M L R : ℝ}
    (hab : a ≤ b) (hh : 0 ≤ h)
    (hF : DifferentiableOn ℂ F (Icc a b ×ℂ Icc 0 h))
    (htop : ∀ t ∈ Icc a b, ‖F (t + h * I)‖ ≤ M)
    (hleft : (∫ y : ℝ in 0..h, ‖F (a + y * I)‖) ≤ L)
    (hright : (∫ y : ℝ in 0..h, ‖F (b + y * I)‖) ≤ R) :
    ‖∫ t : ℝ in a..b, F t‖ ≤ (b - a) * M + L + R := by
  let z : ℂ := ⟨a, 0⟩
  let w : ℂ := ⟨b, h⟩
  have hbox : DifferentiableOn ℂ F (uIcc z.re w.re ×ℂ uIcc z.im w.im) := by
    simpa [z, w, uIcc_of_le hab, uIcc_of_le hh] using hF
  have hct := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w hbox
  let Low := ∫ t : ℝ in a..b, F t
  let High := ∫ t : ℝ in a..b, F (t + h * I)
  let Left := ∫ t : ℝ in 0..h, F (a + t * I)
  let Right := ∫ t : ℝ in 0..h, F (b + t * I)
  have hbal : Low - High + I • Right - I • Left = 0 := by
    simpa [z, w, Low, High, Left, Right] using hct
  have hsplit : Low = High + I • Left - I • Right := by
    calc
      Low = (Low - High + I • Right - I • Left) + (High + I • Left - I • Right) := by abel
      _ = _ := by rw [hbal, zero_add]
  have hnormTop : ‖High‖ ≤ (b - a) * M := by
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => F (t + h * I)) (a := a) (b := b) (C := M)
      (fun t ht => htop t (Ioc_subset_Icc_self (by simpa [uIoc_of_le hab] using ht)))
    simpa [High, abs_of_nonneg (sub_nonneg.mpr hab), mul_comm M] using hbnd
  have hnormLeft : ‖Left‖ ≤ L :=
    (intervalIntegral.norm_integral_le_integral_norm hh).trans hleft
  have hnormRight : ‖Right‖ ≤ R :=
    (intervalIntegral.norm_integral_le_integral_norm hh).trans hright
  calc
    ‖Low‖ = ‖High + I • Left - I • Right‖ := congrArg norm hsplit
    _ ≤ ‖High + I • Left‖ + ‖I • Right‖ := norm_sub_le _ _
    _ ≤ (‖High‖ + ‖Left‖) + ‖Right‖ := by
      simpa [norm_smul, norm_I] using add_le_add (norm_add_le High (I • Left)) (le_refl ‖Right‖)
    _ ≤ _ := by gcongr

theorem cube_difference {z w : ℂ} {d : ℝ} (h : ‖z - w‖ ≤ d) :
    ‖z ^ 3 - w ^ 3‖ ≤ (3 / 2 : ℝ) * d * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  have hd : 0 ≤ d := (norm_nonneg _).trans h
  have hf : z ^ 3 - w ^ 3 = (z - w) * (z ^ 2 + z * w + w ^ 2) := by ring
  have hq : ‖z ^ 2 + z * w + w ^ 2‖ ≤ (3 / 2 : ℝ) * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
    have hb := (norm_add_le (z ^ 2 + z * w) (w ^ 2)).trans
      (add_le_add (norm_add_le (z ^ 2) (z * w)) (le_refl ‖w ^ 2‖))
    rw [norm_pow, norm_pow, norm_mul] at hb
    exact hb.trans (by nlinarith [sq_nonneg (‖z‖ - ‖w‖)])
  rw [hf, norm_mul]
  simpa [mul_left_comm, mul_comm, mul_assoc] using
    mul_le_mul h hq (norm_nonneg _) hd

theorem cubic_integral_smoothing {z w : ℝ → ℂ} {a b d : ℝ} (hab : a ≤ b)
    (hz : IntervalIntegrable (fun t => z t ^ 3) volume a b)
    (hw : IntervalIntegrable (fun t => w t ^ 3) volume a b)
    (hz₂ : IntervalIntegrable (fun t => ‖z t‖ ^ 2) volume a b)
    (hw₂ : IntervalIntegrable (fun t => ‖w t‖ ^ 2) volume a b)
    (hd : ∀ t ∈ Icc a b, ‖z t - w t‖ ≤ d) :
    ‖(∫ t in a..b, z t ^ 3) - (∫ t in a..b, w t ^ 3)‖ ≤
      ((3 / 2 : ℝ) * d) * ((∫ t in a..b, ‖z t‖ ^ 2) + (∫ t in a..b, ‖w t‖ ^ 2)) := by
  rw [← intervalIntegral.integral_sub hz hw, ← intervalIntegral.integral_add hz₂ hw₂,
    ← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans
    (intervalIntegral.integral_mono_on hab (hz.sub hw).norm
      ((hz₂.add hw₂).const_mul _) (fun t ht => cube_difference (hd t ht)))

end CubicContour

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace CubicCutoff

theorem integral_cutoff {f : ℝ → ℂ} (hf : Continuous f) {a b r : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, (Ici r).indicator f t) = ∫ t in max a (min b r)..b, f t := by
  rcases le_or_gt r b with hr | hr
  · rw [min_eq_right hr]
    have h₁ : a ≤ max a r := le_max_left _ _
    have h₂ : max a r ≤ b := max_le hab hr
    have hInt (u v : ℝ) (huv : u ≤ v) :
        IntervalIntegrable ((Ici r).indicator f) volume u v := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).1
        (hf.intervalIntegrable u v)).indicator measurableSet_Ici
    rw [← intervalIntegral.integral_add_adjacent_intervals (hInt a _ h₁) (hInt _ b h₂)]
    have hl : (∫ t in a..max a r, (Ici r).indicator f t) = 0 := by
      apply (intervalIntegral.integral_congr_Ioo_of_le h₁ (g := fun _ => 0) ?_).trans
        intervalIntegral.integral_zero
      intro t ht
      have hrt : t < r := by
        by_contra hn
        exact (not_lt_of_ge (max_le ht.1.le (le_of_not_gt hn))) ht.2
      exact Set.indicator_of_notMem (show t ∉ Ici r from not_le.mpr hrt) _
    have hu : (∫ t in max a r..b, (Ici r).indicator f t) = ∫ t in max a r..b, f t := by
      apply intervalIntegral.integral_congr_Ioo_of_le h₂
      intro t ht
      exact Set.indicator_of_mem (show t ∈ Ici r from (le_max_right _ _).trans ht.1.le) _
    rw [hl, zero_add, hu]
  · rw [min_eq_left hr.le, max_eq_right hab, intervalIntegral.integral_same]
    apply (intervalIntegral.integral_congr_Ioo_of_le hab (g := fun _ => 0) ?_).trans
      intervalIntegral.integral_zero
    intro t ht
    exact Set.indicator_of_notMem (show t ∉ Ici r from not_le.mpr (ht.2.trans hr)) _

theorem oscillatory_integral_bound (d a b : ℝ) (hd : d ≠ 0) :
    ‖∫ t : ℝ in a..b, Complex.exp ((d * I) * t)‖ ≤ 2 / |d| := by
  have hdI : (d : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hd) I_ne_zero
  rw [integral_exp_mul_complex hdI, norm_div, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  have hnorm (t : ℝ) : ‖Complex.exp ((d * I) * t)‖ = 1 := by
    rw [show (d : ℂ) * I * t = (((d * t : ℝ) : ℂ) * I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  simpa [hnorm, one_add_one_eq_two] using
    norm_sub_le (Complex.exp ((d * I) * b)) (Complex.exp ((d * I) * a))

theorem log_spacing {n m N : ℕ} (hn : n < N) (hm : m < N) :
    |((n : ℝ) - m)| / N ≤ |Real.log (n + 1 : ℝ) - Real.log (m + 1 : ℝ)| := by
  wlog hnm : m ≤ n generalizing m n
  · simpa only [abs_sub_comm (n : ℝ), abs_sub_comm (Real.log (n + 1 : ℝ))]
      using this hm hn (Nat.le_of_lt (Nat.lt_of_not_ge hnm))
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hnm
  have hnN : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hm1 : 0 < (m : ℝ) + 1 := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hn1 hm1)
  rw [Real.log_div hn1.ne' hm1.ne', inv_div] at hlog
  rw [abs_of_nonneg (sub_nonneg.mpr hmn),
    abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm1 (by linarith)))]
  calc
    ((n : ℝ) - m) / N ≤ ((n : ℝ) - m) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hmn) hn1 hnN
    _ = 1 - ((m : ℝ) + 1) / ((n : ℝ) + 1) := by field_simp; ring
    _ ≤ _ := hlog

theorem moving_energy {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (c : ι → ℂ) (freq cut : ι → ℝ) (a b : ℝ) (hab : a ≤ b)
    (K : ι → ι → ℝ) (B : ℝ) (hK₀ : ∀ i j, 0 ≤ K i j)
    (hKsymm : ∀ i j, K i j = K j i)
    (hdiag : ∀ i ∈ S, b - a ≤ K i i)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → freq i ≠ freq j ∧ 2 / |freq i - freq j| ≤ K i j)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, K i j ≤ B) :
    (∫ t in a..b, ‖∑ i ∈ S, (Ici (cut i)).indicator
      (fun u : ℝ => c i * Complex.exp ((freq i * I) * u)) t‖ ^ 2) ≤
      B * ∑ i ∈ S, ‖c i‖ ^ 2 := by
  let P (t : ℝ) := ∑ i ∈ S, (Ici (cut i)).indicator
    (fun u : ℝ => c i * Complex.exp ((freq i * I) * u)) t
  let E (i j : ι) (t : ℝ) := Complex.exp ((((freq i - freq j : ℝ) : ℂ) * I) * t)
  let A (i j : ι) := c i * conj (c j)
  let Q (i j : ι) (t : ℝ) := (Ici (max (cut i) (cut j))).indicator (fun u => A i j * E i j u) t
  have hpoint (t : ℝ) : ((‖P t‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ S, ∑ j ∈ S, Q i j t := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]
    simp only [P, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : cut i ≤ t <;> by_cases hj : cut j ≤ t
    · have hw : max (cut i) (cut j) ≤ t := max_le hi hj
      simp only [Q, A, E, Set.indicator_of_mem (show t ∈ Ici (cut i) from hi),
        Set.indicator_of_mem (show t ∈ Ici (cut j) from hj),
        Set.indicator_of_mem (show t ∈ Ici _ from hw), map_mul, ← Complex.exp_conj]
      rw [mul_mul_mul_comm, ← Complex.exp_add]
      congr 2
      simp only [Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    · have hw : t ∉ Ici (max (cut i) (cut j)) := fun ht => hj ((le_max_right _ _).trans ht)
      simp [Q, hw, Set.indicator_of_notMem (show t ∉ Ici (cut j) from hj)]
    · have hw : t ∉ Ici (max (cut i) (cut j)) := fun ht => hi ((le_max_left _ _).trans ht)
      simp [Q, hw, Set.indicator_of_notMem (show t ∉ Ici (cut i) from hi)]
    · have hw : t ∉ Ici (max (cut i) (cut j)) := fun ht => hi ((le_max_left _ _).trans ht)
      simp [Q, hw, Set.indicator_of_notMem (show t ∉ Ici (cut i) from hi)]
  have hcont (i j : ι) : Continuous fun u : ℝ => A i j * E i j u := by
    dsimp only [E]
    fun_prop
  have hQ (i j : ι) : IntervalIntegrable (Q i j) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      ((hcont i j).intervalIntegrable a b)).indicator measurableSet_Ici
  have hp := IntervalIntegrable.sum S (fun i _ => IntervalIntegrable.sum S (fun j _ => hQ i j))
  have hp' : IntervalIntegrable (fun t => ((‖P t‖ ^ 2 : ℝ) : ℂ)) volume a b := by
    have hfun : (fun t => ((‖P t‖ ^ 2 : ℝ) : ℂ)) = ∑ i ∈ S, ∑ j ∈ S, Q i j := by
      funext t
      simpa only [Finset.sum_apply] using hpoint t
    rw [hfun]
    exact hp
  have hreal : IntervalIntegrable (fun t => ‖P t‖ ^ 2) volume a b := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖P _‖)] using hp'.norm
  have hpair (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      ‖∫ t in a..b, Q i j t‖ ≤ (‖c i‖ * ‖c j‖) * K i j := by
    let u := max a (min b (max (cut i) (cut j)))
    have hu₁ : a ≤ u := le_max_left _ _
    have hu₂ : u ≤ b := max_le hab (min_le_left ..)
    change ‖∫ t in a..b, (Set.Ici (max (cut i) (cut j))).indicator
      (fun v => A i j * E i j v) t‖ ≤ _
    rw [integral_cutoff (hcont i j) hab, intervalIntegral.integral_const_mul, norm_mul]
    have hA : ‖A i j‖ = ‖c i‖ * ‖c j‖ := by simp [A]
    rw [hA]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hij : i = j
    · subst j
      have he : ∫ t in u..b, E i i t = (b - u : ℝ) := by
        simp [E, intervalIntegral.integral_const]
      change ‖∫ t in u..b, E i i t‖ ≤ _
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu₂)]
      exact (sub_le_sub_left hu₁ _).trans (hdiag i hi)
    · exact (oscillatory_integral_bound _ _ _ (sub_ne_zero.mpr (hoff i hi j hj hij).1)).trans
        (hoff i hi j hj hij).2
  change (∫ t in a..b, ‖P t‖ ^ 2) ≤ _
  have hintegral : ((∫ t in a..b, ‖P t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, ∫ t in a..b, Q i j t := by
    change Complex.ofRealCLM (∫ t in a..b, ‖P t‖ ^ 2) = _
    rw [← Complex.ofRealCLM.intervalIntegral_comp_comm hreal]
    simp only [Complex.ofRealCLM_apply, hpoint]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl (fun i _ => intervalIntegral.integral_finsetSum (fun j _ => hQ i j))
    · intro i _
      have he : (fun t => ∑ j ∈ S, Q i j t) = ∑ j ∈ S, Q i j := by
        funext t
        rw [Finset.sum_apply]
      rw [he]
      exact IntervalIntegrable.sum S (fun j _ => hQ i j)
  have hnon : 0 ≤ ∫ t in a..b, ‖P t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
  have hquad (i j : ι) : ‖c i‖ * ‖c j‖ ≤ (‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖c i‖ - ‖c j‖)]
  have hsym : (∑ i ∈ S, ∑ j ∈ S, (‖c j‖ ^ 2) * K i j) =
      ∑ i ∈ S, ∑ j ∈ S, (‖c i‖ ^ 2) * K i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hKsymm j i]
  calc
    (∫ t in a..b, ‖P t‖ ^ 2) = ‖((∫ t in a..b, ‖P t‖ ^ 2 : ℝ) : ℂ)‖ := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon]
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ‖∫ t in a..b, Q i j t‖ := by
      rw [hintegral]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ((‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2) * K i j :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        (hpair i hi j hj).trans (mul_le_mul_of_nonneg_right (hquad i j) (hK₀ i j))
    _ = ∑ i ∈ S, ‖c i‖ ^ 2 * (∑ j ∈ S, K i j) := by
      simp_rw [div_eq_mul_inv, mul_right_comm _ ((2 : ℝ)⁻¹), add_mul, Finset.sum_add_distrib,
        ← Finset.sum_mul, hsym, ← Finset.mul_sum, ← add_mul]
      ring
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => by
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)

theorem reciprocal_row {n N : ℕ} (hn : n < N) :
    (∑ j ∈ Finset.range N, |(n : ℝ) - j|⁻¹) ≤ 2 * (1 + Real.log N) := by
  let S := Finset.range N
  let L := S.filter fun j => j < n
  let R := S.filter fun j => n < j
  let A := Finset.Icc 1 N
  let g (k : ℕ) : ℝ := (k : ℝ)⁻¹
  let f (j : ℕ) : ℝ := |(n : ℝ) - j|⁻¹
  have hpart : L ∪ R = S.erase n := by
    ext j
    by_cases hj : j ∈ S
    · simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, hj, true_and, and_true]
      omega
    · simp [L, R, hj]
  have hdis : Disjoint L R := Finset.disjoint_left.mpr fun j hj hj' =>
    (Nat.not_lt_of_ge (Finset.mem_filter.mp hj').2.le) (Finset.mem_filter.mp hj).2
  have ha {F : Finset ℕ} (e : ℕ → ℕ) (he : Set.InjOn e ↑F) (heA : F.image e ⊆ A) :
      (∑ j ∈ F, g (e j)) ≤ ∑ j ∈ A, g j := by
    rw [← Finset.sum_image he]
    exact Finset.sum_le_sum_of_subset_of_nonneg heA fun _ _ _ => by dsimp [g]; positivity
  have hl : (∑ j ∈ L, f j) ≤ ∑ j ∈ A, g j := by
    have he (j : ℕ) (hj : j ∈ L) : f j = g (n - j) := by
      have hjn := (Finset.mem_filter.mp hj).2.le
      have hc : (j : ℝ) ≤ n := by exact_mod_cast hjn
      simp [f, g, Nat.cast_sub hjn, abs_of_nonneg (sub_nonneg.mpr hc)]
    rw [Finset.sum_congr rfl he]
    apply ha (fun j => n - j)
    · intro i hi j hj heq
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      change n - i = n - j at heq
      omega
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have hi' := (Finset.mem_filter.mp hi).2
      exact Finset.mem_Icc.mpr (by omega)
  have hr : (∑ j ∈ R, f j) ≤ ∑ j ∈ A, g j := by
    have he (j : ℕ) (hj : j ∈ R) : f j = g (j - n) := by
      have hnj := (Finset.mem_filter.mp hj).2.le
      have hc : (n : ℝ) ≤ j := by exact_mod_cast hnj
      rw [show f j = |(n : ℝ) - j|⁻¹ by rfl, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hc)]
      simp [g, Nat.cast_sub hnj]
    rw [Finset.sum_congr rfl he]
    apply ha (fun j => j - n)
    · intro i hi j hj heq
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      change i - n = j - n at heq
      omega
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have hi' := Finset.mem_filter.mp hi
      have hiN := Finset.mem_range.mp hi'.1
      exact Finset.mem_Icc.mpr (by omega)
  have hsum : (∑ j ∈ S, f j) = (∑ j ∈ L, f j) + ∑ j ∈ R, f j := by
    rw [← Finset.sum_union hdis, hpart, ← Finset.sum_erase_add S f (Finset.mem_range.mpr hn)]
    simp [f]
  have hh : (∑ j ∈ A, g j) ≤ 1 + Real.log N := by
    simpa [A, g, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log N
  change (∑ j ∈ S, f j) ≤ _
  rw [hsum]
  linarith

theorem log_frequency_energy (N : ℕ) (c : ℕ → ℂ) (cut : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, ‖∑ i ∈ Finset.range N, (Ici (cut i)).indicator
      (fun u : ℝ => c i * Complex.exp (((-Real.log (i + 1 : ℝ) : ℝ) : ℂ) * I * u)) t‖ ^ 2) ≤
      (b - a + 4 * N * (1 + Real.log N)) * ∑ i ∈ Finset.range N, ‖c i‖ ^ 2 := by
  let g (i j : ℕ) : ℝ := |(i : ℝ) - j|⁻¹
  let K (i j : ℕ) : ℝ := (if i = j then b - a else 0) + 2 * N * g i j
  refine moving_energy (Finset.range N) c (fun i => -Real.log (i + 1 : ℝ)) cut a b hab K
    (b - a + 4 * N * (1 + Real.log N)) ?_ ?_ ?_ ?_ ?_
  · intro i j
    have h : 0 ≤ if i = j then b - a else (0 : ℝ) := by split <;> linarith
    dsimp only [K, g]
    positivity
  · intro i j
    simp [K, g, eq_comm (a := i), abs_sub_comm (i : ℝ)]
  · intro i _
    simp [K, g]
  · intro i hi j hj hij
    have hiN := Finset.mem_range.mp hi
    have hjN := Finset.mem_range.mp hj
    have hN : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hiN)
    have hijr : (i : ℝ) ≠ j := by exact_mod_cast hij
    have hd : 0 < |(i : ℝ) - j| := abs_pos.mpr (sub_ne_zero.mpr hijr)
    have hlog := log_spacing hiN hjN
    have hsep : 0 < |Real.log (i + 1 : ℝ) - Real.log (j + 1 : ℝ)| := (div_pos hd hN).trans_le hlog
    have hne : -Real.log (i + 1 : ℝ) ≠ -Real.log (j + 1 : ℝ) := by
      intro he
      have hz : Real.log (i + 1 : ℝ) = Real.log (j + 1 : ℝ) := by linarith
      simp [hz] at hsep
    refine ⟨hne, ?_⟩
    rw [show -Real.log (i + 1 : ℝ) - -Real.log (j + 1 : ℝ) =
      -(Real.log (i + 1 : ℝ) - Real.log (j + 1 : ℝ)) by ring, abs_neg]
    calc
      2 / |Real.log (i + 1 : ℝ) - Real.log (j + 1 : ℝ)| ≤ 2 / (|(i : ℝ) - j| / N) :=
        div_le_div_of_nonneg_left (by norm_num) (div_pos hd hN) hlog
      _ = K i j := by simp [K, g, hij, div_eq_mul_inv, mul_assoc]
  · intro i hi
    have hiN := Finset.mem_range.mp hi
    have hh := reciprocal_row hiN
    have he : (∑ j ∈ Finset.range N, if i = j then b - a else (0 : ℝ)) = b - a := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · exact fun h => (h hi).elim
    dsimp only [K]
    rw [Finset.sum_add_distrib, he, ← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ (2 : ℝ) * N by positivity)
    dsimp [g]
    linarith only [h]

end CubicCutoff

open ArithmeticFunction

namespace CubicDivisors

theorem prime_power_conv (p e : ℕ) (hp : p.Prime) :
    (sigma 0 (p ^ e)) ^ 2 ≤ (sigma 0 * sigma 0) (p ^ e) := by
  rw [sigma_zero_apply_prime_pow hp, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b => sigma 0 a * sigma 0 b),
    Nat.sum_divisors_prime_pow hp]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (e + 1)) :
      e + 1 ≤ sigma 0 (p ^ j) * sigma 0 (p ^ e / p ^ j) := by
    have hje : j ≤ e := by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpv : p ^ e / p ^ j = p ^ (e - j) := by
      have he : p ^ e = p ^ (e - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hje]
      rw [he, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
    rw [hpv, sigma_zero_apply_prime_pow hp, sigma_zero_apply_prime_pow hp]
    have he := Nat.sub_add_cancel hje
    nlinarith [Nat.zero_le (j * (e - j))]
  calc
    (e + 1) ^ 2 = ∑ _ ∈ Finset.range (e + 1), (e + 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_two]
      norm_cast
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_comm]
      exact hterm j hj

theorem divisor_square_conv (n : ℕ) :
    n.divisors.card ^ 2 ≤ (sigma 0 * sigma 0) n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [← sigma_zero_apply, ← ppow_apply (by decide : 0 < 2),
    IsMultiplicative.multiplicative_factorization ((sigma 0).ppow 2) isMultiplicative_sigma.ppow hn,
    IsMultiplicative.multiplicative_factorization (sigma 0 * sigma 0)
      (isMultiplicative_sigma.mul isMultiplicative_sigma) hn]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  change ((sigma 0).ppow 2) (p ^ n.factorization p) ≤ (sigma 0 * sigma 0) (p ^ n.factorization p)
  rw [ppow_apply (by decide : 0 < 2)]
  exact prime_power_conv p _ (Nat.prime_of_mem_primeFactors hp)

theorem weighted_conv_bound (f g : ArithmeticFunction ℕ) (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, ((f * g) n : ℝ) / n) ≤
      (∑ n ∈ Finset.Icc 1 M, (f n : ℝ) / n) * (∑ n ∈ Finset.Icc 1 M, (g n : ℝ) / n) := by
  let S := Finset.Icc 1 M
  let T (n : ℕ) := n.divisorsAntidiagonal
  let b (d : ℕ × ℕ) : ℝ := ((f d.1 : ℝ) / d.1) * ((g d.2 : ℝ) / d.2)
  have ht (n : ℕ) (d : ℕ × ℕ) (hd : d ∈ T n) : d.1 * d.2 = n :=
    (Nat.mem_divisorsAntidiagonal.mp hd).1
  have hdisj : Set.PairwiseDisjoint (↑S : Set ℕ) T := by
    intro n _ m _ hnm
    exact Finset.disjoint_left.mpr fun d hd he => hnm ((ht n d hd).symm.trans (ht m d he))
  have hsub : S.biUnion T ⊆ S ×ˢ S := by
    intro d hd
    obtain ⟨n, hn, hd⟩ := Finset.mem_biUnion.mp hd
    have h1 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hd
    have h2 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hd
    have hnm := (Finset.mem_Icc.mp hn).2
    have hn₀ : 0 < n := (Finset.mem_Icc.mp hn).1
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h1, ?_⟩,
      Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h2, ?_⟩⟩
    · exact (Nat.le_of_dvd hn₀
        ⟨d.2, (ht n d hd).symm⟩).trans hnm
    · exact (Nat.le_of_dvd hn₀
        ⟨d.1, by rw [mul_comm]; exact (ht n d hd).symm⟩).trans hnm
  calc
    (∑ n ∈ S, ((f * g) n : ℝ) / n) = ∑ n ∈ S, ∑ d ∈ T n, b d := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ArithmeticFunction.mul_apply, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [b, div_mul_div_comm, ← Nat.cast_mul, ht n d hd]
    _ = ∑ d ∈ S.biUnion T, b d := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ d ∈ S ×ˢ S, b d := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
      dsimp [b]
      positivity
    _ = _ := by
      rw [Finset.sum_product]
      simp [b, ← Finset.mul_sum, ← Finset.sum_mul, S]

theorem weighted_divisor_square (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 2 / n) ≤
      (∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹) ^ 4 := by
  let S := Finset.Icc 1 M
  let s := ∑ n ∈ S, (n : ℝ)⁻¹
  let d := ∑ n ∈ S, (sigma 0 n : ℝ) / n
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => by positivity
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ => by positivity
  have hds : d ≤ s ^ 2 := by
    dsimp only [d]
    rw [← zeta_mul_pow_eq_sigma, pow_zero_eq_zeta]
    have hz (n : ℕ) (hn : n ∈ S) : ((ArithmeticFunction.zeta n : ℕ) : ℝ) / n = (n : ℝ)⁻¹ := by
      have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
      simp [zeta_apply_ne hn0, one_div]
    have hb := weighted_conv_bound ArithmeticFunction.zeta ArithmeticFunction.zeta M
    have he : (∑ n ∈ S, ((ArithmeticFunction.zeta n : ℕ) : ℝ) / n) = s := Finset.sum_congr rfl hz
    change (∑ n ∈ S, ((ArithmeticFunction.zeta * ArithmeticFunction.zeta) n : ℝ) / n) ≤ s ^ 2
    rw [← he, pow_two]
    exact hb
  change (∑ n ∈ S, (n.divisors.card : ℝ) ^ 2 / n) ≤ s ^ 4
  calc
    (∑ n ∈ S, (n.divisors.card : ℝ) ^ 2 / n) ≤ ∑ n ∈ S, ((sigma 0 * sigma 0) n : ℝ) / n :=
      Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right
        (by exact_mod_cast divisor_square_conv n) (by positivity)
    _ ≤ d * d := weighted_conv_bound (sigma 0) (sigma 0) M
    _ ≤ s ^ 4 := by
      rw [show s ^ 4 = s ^ 2 * s ^ 2 by ring]
      exact mul_le_mul hds hds hd (sq_nonneg s)

theorem short_divisor_interval (m h : ℕ) :
    (∑ n ∈ Finset.Ioc m (m + h), (n.divisors.card : ℝ)) ≤
      2 * ((h : ℝ) * (1 + Real.log ((m + h).sqrt : ℝ)) + (m + h).sqrt) := by
  let Q := m + h
  let R := Q.sqrt
  let S := Finset.Ioc m Q
  let A := Finset.Icc 1 R
  let pairAt (d : ℕ) : ℕ ↪ ℕ × ℕ := ⟨fun j => (d, j), fun _ _ e => congrArg Prod.snd e⟩
  let V (d : ℕ) := (Finset.Ioc (m / d) (Q / d)).map (pairAt d)
  let P := A.biUnion V
  let W := S.biUnion Nat.divisorsAntidiagonal
  let swap : (ℕ × ℕ) ↪ (ℕ × ℕ) := ⟨Prod.swap, Prod.swap_injective⟩
  have hP (d j : ℕ) (hd : d ∈ A) (hm : m < d*j) (hn : d*j ≤ Q) : (d,j) ∈ P := by
    have hd₀ : 0 < d := (Finset.mem_Icc.mp hd).1
    apply Finset.mem_biUnion.mpr
    refine ⟨d, hd, Finset.mem_map.mpr ⟨j, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩⟩
    · exact (Nat.div_lt_iff_lt_mul hd₀).mpr (by simpa [mul_comm] using hm)
    · exact (Nat.le_div_iff_mul_le hd₀).mpr (by simpa [mul_comm] using hn)
  have hsub : W ⊆ P ∪ P.map swap := by
    rintro ⟨d,j⟩ hp
    obtain ⟨n, hn, hp⟩ := Finset.mem_biUnion.mp hp
    have hn' := Finset.mem_Ioc.mp hn
    have hprod : d*j = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hd : 0 < d := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
    have hj : 0 < j := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
    by_cases h : d ≤ R
    · exact Finset.mem_union_left _ (hP d j (Finset.mem_Icc.mpr ⟨hd,h⟩)
        (by simpa only [hprod] using hn'.1) (by simpa only [hprod] using hn'.2))
    · have hjR : j ≤ R := by
        by_contra! hjR
        have h₁ : R + 1 ≤ d := by omega
        have h₂ : R + 1 ≤ j := by omega
        have hmul := Nat.mul_le_mul h₁ h₂
        have hx := Nat.lt_succ_sqrt Q
        exact (not_lt_of_ge ((hmul.trans_eq hprod).trans hn'.2)) hx
      apply Finset.mem_union_right
      refine Finset.mem_map.mpr ⟨(j,d), hP j d (Finset.mem_Icc.mpr ⟨hj,hjR⟩) ?_ ?_, rfl⟩
      · simpa [Nat.mul_comm j d, hprod] using hn'.1
      · simpa [Nat.mul_comm j d, hprod] using hn'.2
  have hdisjW : Set.PairwiseDisjoint (↑S : Set ℕ) Nat.divisorsAntidiagonal := by
    intro n _ n' _ h
    exact Finset.disjoint_left.mpr fun j hj hj' => h
      ((Nat.mem_divisorsAntidiagonal.mp hj).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hj').1)
  have hdisjP : Set.PairwiseDisjoint (↑A : Set ℕ) V := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hv
    obtain ⟨k', _, hk'⟩ := Finset.mem_map.mp hv'
    exact hij (congrArg Prod.fst (hk.trans hk'.symm))
  have hcW : W.card = ∑ n ∈ S, n.divisors.card := by
    rw [Finset.card_biUnion hdisjW]
    refine Finset.sum_congr rfl fun n _ => ?_
    simpa using Nat.sum_divisorsAntidiagonal' (n := n) (fun _ _ => (1 : ℕ))
  have hcP : P.card = ∑ d ∈ A, (Q / d - m / d) := by
    rw [Finset.card_biUnion hdisjP]
    simp [V, Nat.card_Ioc]
  have hcard : W.card ≤ 2 * P.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans_eq (by simp; omega))
  have hgap (d : ℕ) (hd : d ∈ A) : ((Q / d - m / d : ℕ) : ℝ) ≤ h / (d : ℝ) + 1 := by
    have hd₀ : 0 < d := (Finset.mem_Icc.mp hd).1
    have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd₀
    have hmq : m / d ≤ Q / d := Nat.div_le_div_right (Nat.le_add_right m h)
    have hq : ((Q / d : ℕ) : ℝ) ≤ Q / (d : ℝ) := Nat.cast_div_le
    have hmod : ((m % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt m hd₀
    have hdm : (d : ℝ) * ((m / d : ℕ) : ℝ) + ((m % d : ℕ) : ℝ) = m := by
      exact_mod_cast Nat.div_add_mod m d
    have hm₁ : (m : ℝ) / d ≤ ((m / d : ℕ) : ℝ) + 1 := (div_le_iff₀ hdR).2 (by nlinarith)
    rw [Nat.cast_sub hmq]
    have he : (Q : ℝ) / d = m / (d : ℝ) + h / (d : ℝ) := by simp [Q, Nat.cast_add, add_div]
    linarith only [hq, hm₁, he]
  have hsumP : (P.card : ℝ) ≤ (h : ℝ) * (1 + Real.log R) + R := by
    rw [hcP, Nat.cast_sum]
    have hb := Finset.sum_le_sum hgap
    have hharm : (∑ d ∈ A, (d : ℝ)⁻¹) ≤ 1 + Real.log R := by
      simpa [A, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log R
    simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, mul_one, A, Nat.card_Icc, Nat.add_sub_cancel] at hb
    have hhh := mul_le_mul_of_nonneg_left hharm (show 0 ≤ (h : ℝ) by positivity)
    linarith
  have hw : (W.card : ℝ) ≤ 2 * (P.card : ℝ) := by exact_mod_cast hcard
  rw [hcW, Nat.cast_sum] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left hsumP (by norm_num))

end CubicDivisors

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace CubicSharp

-- The continuity argument uses the same finite-polynomial setup as the merged parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/RiemannZetaMoments.moment_isEquiv-109.R1.lean

theorem truncation_continuous (n : ℕ) : Continuous ((fun (N : ℕ) (t : ℝ) =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range N, ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) n) := by
  have hs : Continuous (fun t : ℝ => (1 / 2 : ℂ) + I * t) := by fun_prop
  have hΓ (t : ℝ) : Gammaℝ ((fun t : ℝ => (1 / 2 : ℂ) + I * t) t) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hG : Continuous (fun t => Gammaℝ ((fun t : ℝ => (1 / 2 : ℂ) + I * t) t)) := by
    have hi := differentiable_Gammaℝ_inv.continuous.comp hs
    have hh := hi.inv₀ (fun t => inv_ne_zero (hΓ t))
    change Continuous (fun t => ((Gammaℝ ((fun t : ℝ => (1 / 2 : ℂ) + I * t) t))⁻¹)⁻¹) at hh
    simpa only [inv_inv] using hh
  dsimp only
  apply (hG.div (continuous_conj.comp hG) (fun t => by simpa using hΓ t)).mul
  apply continuous_finsetSum
  intro i _
  apply continuous_const.mul
  exact hs.neg.const_cpow (Or.inl (by exact_mod_cast Nat.succ_ne_zero i))

theorem integrable_composition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℂ → E} (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun t => g ((fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t)) volume a b := by
  let n := fun t : ℝ => ⌊t / (2 * Real.pi)⌋₊
  let N := n (max a b)
  let S := Finset.range (N + 1)
  let P (j : ℕ) := {t : ℝ | n t = j}.indicator (fun t => g ((fun (N : ℕ) (t : ℝ) =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range N, ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) j t))
  have hn : Measurable n := by dsimp [n]; fun_prop
  have hi (j : ℕ) : IntervalIntegrable (P j) volume a b := by
    rw [intervalIntegrable_iff]
    exact ((intervalIntegrable_iff.mp ((hg.comp (truncation_continuous j)).intervalIntegrable a b))).indicator
      (measurableSet_eq_fun hn measurable_const)
  apply (IntervalIntegrable.sum S (fun j _ => hi j)).congr
  intro t ht
  have ht' : t ≤ max a b := ht.2
  have hle := Nat.floor_mono (div_le_div_of_nonneg_right ht' (by positivity : 0 ≤ 2 * Real.pi))
  have hm : n t ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  rw [Finset.sum_apply, Finset.sum_eq_single (n t)]
  · simp [P, n]
  · intro j _ hj
    simp [P, Ne.symm hj]
  · exact fun h => (h hm).elim

theorem line_power (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (n : ℂ) ^ (-(fun t : ℝ => (1 / 2 : ℂ) + I * t) t) = (n : ℂ) ^ (-(1 / 2 : ℂ)) *
      Complex.exp (((-Real.log (n : ℝ) : ℝ) : ℂ) * I * t) := by
  have hn₀ : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnR : 0 ≤ (n : ℝ) := by positivity
  rw [neg_add, Complex.cpow_add _ _ hn₀]
  congr 1
  rw [Complex.cpow_def_of_ne_zero hn₀, ← Complex.ofReal_natCast, ← Complex.ofReal_log hnR]
  congr 1
  push_cast
  ring

theorem coefficient_sq (n : ℕ) (hn : 0 < n) :
    ‖(n.divisors.card : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ^ 2 =
      (n.divisors.card : ℝ) ^ 2 / n := by
  have hr : (0 : ℝ) ≤ n := by positivity
  rw [norm_mul, norm_natCast, Complex.norm_natCast_cpow_of_pos hn, mul_pow]
  rw [show (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) by norm_num]
  have hpow : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_mul_natCast hr, show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  rw [hpow, div_eq_mul_inv]

theorem energy {X B : ℝ} (hX : 1 ≤ Real.log X) (hX₀ : 0 < X) (hXB : X ≤ B) (hB : B ≤ 2 * X) :
    (∫ t in X..B, ‖(fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t‖ ^ 2) ≤ 144 * X * Real.log X ^ 5 := by
  let N := ⌊B / (2 * Real.pi)⌋₊
  let c (i : ℕ) := ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-(1 / 2 : ℂ))
  let cut (i : ℕ) : ℝ := 2 * Real.pi * (i + 1 : ℕ)
  let P (t : ℝ) := ∑ i ∈ Finset.range N, (Ici (cut i)).indicator
    (fun u : ℝ => c i * Complex.exp (((-Real.log (i + 1 : ℝ) : ℝ) : ℂ) * I * u)) t
  have hπ : 0 < 2 * Real.pi := by positivity
  have hW (t : ℝ) (ht : t ∈ Icc X B) : ‖(fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t‖ = ‖P t‖ := by
    let m := ⌊t / (2 * Real.pi)⌋₊
    have hmN : m ≤ N := Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hπ.le)
    have ht₀ : 0 ≤ t := hX₀.le.trans ht.1
    have hcut (i : ℕ) : t ∈ Ici (cut i) ↔ i < m := by
      change 2 * Real.pi * ((i + 1 : ℕ) : ℝ) ≤ t ↔ i < m
      rw [mul_comm, ← le_div_iff₀ hπ, ← Nat.le_floor_iff (div_nonneg ht₀ hπ.le), Nat.succ_le_iff]
    have hphase : ‖Gammaℝ (1 / 2 + I * t) / conj (Gammaℝ (1 / 2 + I * t))‖ = 1 := by
      have hnz : Gammaℝ ((2 : ℂ)⁻¹ + I * t) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num)
      simp [one_div, hnz]
    dsimp only
    rw [norm_mul, hphase, one_mul]
    congr 1
    change (∑ i ∈ Finset.range m, _) = P t
    have hsum : (∑ i ∈ Finset.range m, c i * Complex.exp (((-Real.log (i + 1 : ℝ) : ℝ) : ℂ) * I * t)) = P t := by
      let p (i : ℕ) (u : ℝ) := c i * Complex.exp (((-Real.log (i + 1 : ℝ) : ℝ) : ℂ) * I * u)
      calc
        (∑ i ∈ Finset.range m, p i t) = ∑ i ∈ Finset.range m, (Ici (cut i)).indicator (p i) t := by
          exact Finset.sum_congr rfl fun i hi =>
            (Set.indicator_of_mem ((hcut i).2 (Finset.mem_range.mp hi)) _).symm
        _ = P t := Finset.sum_subset (Finset.range_mono hmN) fun i _ hi =>
          Set.indicator_of_notMem (fun h => hi (Finset.mem_range.mpr ((hcut i).1 h))) _
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [line_power _ (Nat.succ_pos i), ← mul_assoc]
    simp [c]
  have heq : (∫ t in X..B, ‖(fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t‖ ^ 2) = ∫ t in X..B, ‖P t‖ ^ 2 := by
    apply intervalIntegral.integral_congr_Ioo_of_le hXB
    intro t ht
    change ‖(fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t‖ ^ 2 = ‖P t‖ ^ 2
    rw [hW t ⟨ht.1.le, ht.2.le⟩]
  have hnX : (N : ℝ) ≤ X := by
    have hfl := Nat.floor_le (div_nonneg (hX₀.le.trans hXB) hπ.le)
    have hπ1 := Real.pi_gt_three
    exact hfl.trans ((div_le_iff₀ hπ).mpr (by nlinarith))
  have hlog : Real.log N ≤ Real.log X := by
    by_cases hn : N = 0
    · simp [hn, show 0 ≤ Real.log X by linarith]
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) hnX
  have hsum : (∑ i ∈ Finset.range N, ‖c i‖ ^ 2) =
      ∑ i ∈ Finset.Icc 1 N, (i.divisors.card : ℝ) ^ 2 / i := by
    simp_rw [c, coefficient_sq _ (Nat.succ_pos _), Finset.range_eq_Ico]
    rw [Finset.sum_Ico_add' (fun i : ℕ => (i.divisors.card : ℝ) ^ 2 / i) 0 N (c := 1),
      zero_add, Finset.Ico_add_one_right_eq_Icc]
  have hharmonic : (∑ i ∈ Finset.Icc 1 N, (i : ℝ)⁻¹) ≤ 1 + Real.log N := by
    simpa [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log N
  have hm : (∑ i ∈ Finset.range N, ‖c i‖ ^ 2) ≤ (2 * Real.log X) ^ 4 := by
    rw [hsum]
    exact (CubicDivisors.weighted_divisor_square N).trans <| pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ => by positivity) (by linarith) _
  have hbnd : B - X + 4 * N * (1 + Real.log N) ≤ 9 * X * Real.log X := by
    have hh₀ : 0 ≤ 1 + Real.log N := (Finset.sum_nonneg fun _ _ => by positivity).trans hharmonic
    have ht := mul_le_mul hnX (show 1 + Real.log N ≤ 2 * Real.log X by linarith) hh₀ hX₀.le
    nlinarith [mul_le_mul_of_nonneg_left hX hX₀.le]
  rw [heq]
  refine (CubicCutoff.log_frequency_energy N c cut hXB).trans ?_
  calc
    (B - X + 4 * N * (1 + Real.log N)) * ∑ i ∈ Finset.range N, ‖c i‖ ^ 2 ≤
        (9 * X * Real.log X) * (2 * Real.log X) ^ 4 :=
      mul_le_mul hbnd hm (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

end CubicSharp

open Set MeasureTheory Filter Topology

namespace CubicGrowth

theorem cube_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ 3 ≤ 4 * (u ^ 3 + v ^ 3) := by
  have h : 0 ≤ 3 * (u + v) * (u - v) ^ 2 := by positivity
  linarith only [show 4 * (u ^ 3 + v ^ 3) - (u + v) ^ 3 = 3 * (u + v) * (u - v) ^ 2 by ring, h]

theorem inverse_cube_integral {q h : ℝ} (hq : 0 < q) (hqh : q ≤ h) :
    (∫ y in q..h, (y⁻¹ : ℝ) ^ 3) = 1 / (2 * q ^ 2) - 1 / (2 * h ^ 2) := by
  let F : ℝ → ℝ := fun y => -(1 / (2 * y ^ 2))
  have hD (t : ℝ) (ht : t ∈ Icc q h) : HasDerivAt F (t⁻¹ ^ 3) t := by
    have ht₀ : t ≠ 0 := (hq.trans_le ht.1).ne'
    have hd : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (2 * (2 * t)) t := by
      simpa [id] using ((hasDerivAt_id t).pow 2).const_mul (2 : ℝ)
    have hh := (hd.inv (mul_ne_zero (by norm_num) (pow_ne_zero _ ht₀))).neg
    have hval : - (-(2 * (2 * t)) / (2 * t ^ 2) ^ 2) = t⁻¹ ^ 3 := by
      field_simp
    rw [hval] at hh
    simpa [F, one_div, Pi.neg_def] using hh
  have hint : IntervalIntegrable (fun y : ℝ => (y⁻¹)^3) volume q h := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hqh]
    exact (continuousOn_id.inv₀ fun t ht => (hq.trans_le ht.1).ne').pow 3
  calc
    (∫ y in q..h, (y⁻¹ : ℝ) ^ 3) = F h - F q :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (by simpa [uIcc_of_le hqh] using hD) hint
    _ = _ := by dsimp [F]; ring

theorem side_cube {f : ℝ → ℂ} {h L M A : ℝ}
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hM : 0 < M) (hA : 0 < A)
    (hf : ContinuousOn f (Icc 0 h))
    (hF : ∀ y ∈ Ioo 0 h, ‖f y‖ ≤ L + min M (A / y)) :
    (∫ y in 0..h, ‖f y‖ ^ 3) ≤ 4 * h * L ^ 3 + 6 * A * M ^ 2 := by
  let q := A / M
  have hq : 0 < q := div_pos hA hM
  have hqM : q * M = A := div_mul_cancel₀ A hM.ne'
  have hint (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ h) :
      IntervalIntegrable (fun y => ‖f y‖ ^ 3) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (hf.mono fun _ hy => ⟨ha.trans hy.1, hy.2.trans hb⟩).norm.pow 3
  have hinit (b : ℝ) (hb₀ : 0 ≤ b) (hb : b ≤ h) (hbq : b ≤ q) :
      (∫ y in 0..b, ‖f y‖ ^ 3) ≤ 4 * b * L ^ 3 + 4 * A * M ^ 2 := by
    have hh' := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hb₀
      (hint 0 b le_rfl hb₀ hb) (intervalIntegrable_const (c := 4 * (L ^ 3 + M ^ 3)))
      (fun y hy => by
        have hfy := (hF y ⟨hy.1, hy.2.trans_le hb⟩).trans
          (add_le_add (le_refl L) (min_le_left M (A / y)))
        exact (pow_le_pow_left₀ (norm_nonneg _) hfy 3).trans (cube_add_le hL hM.le))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hh'
    have hbM : b * M ≤ A := hqM ▸ mul_le_mul_of_nonneg_right hbq hM.le
    nlinarith only [hh', mul_le_mul_of_nonneg_right hbM (sq_nonneg M)]
  by_cases hcase : h ≤ q
  · linarith only [hinit h hh le_rfl hcase, show 0 ≤ 2 * A * M ^ 2 by positivity]
  · have hqh : q ≤ h := (lt_of_not_ge hcase).le
    have hs (y : ℝ) (hy : y ∈ Ioo q h) : ‖f y‖ ^ 3 ≤ 4 * L ^ 3 + 4 * A ^ 3 * y⁻¹ ^ 3 := by
      have hy₀ := hq.trans hy.1
      have hlim := (hF y ⟨hy₀, hy.2⟩).trans (add_le_add (le_refl L) (min_le_right M (A / y)))
      have := (pow_le_pow_left₀ (norm_nonneg _) hlim 3).trans (cube_add_le hL (div_nonneg hA.le hy₀.le))
      simpa [div_eq_mul_inv, mul_pow, mul_add, mul_assoc] using this
    have hc : IntervalIntegrable (fun y : ℝ => y⁻¹ ^ 3) volume q h := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hqh]
      exact (continuousOn_id.inv₀ fun y hy => (hq.trans_le hy.1).ne').pow 3
    have htail := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hqh
      (hint q h hq.le hqh le_rfl) (intervalIntegrable_const.add (hc.const_mul (4 * A ^ 3))) hs
    rw [intervalIntegral.integral_add intervalIntegrable_const (hc.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
      inverse_cube_integral hq hqh] at htail
    have hqA : 4 * A ^ 3 * (1 / (2 * q ^ 2)) = 2 * A * M ^ 2 := by
      rw [← hqM]
      field_simp
      ring
    have hdrop : 0 ≤ 4 * A ^ 3 * (1 / (2 * h ^ 2)) := by positivity
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 q le_rfl hq.le hqh) (hint q h hq.le hqh le_rfl)
    have hstart := hinit q hq.le hqh le_rfl
    rw [← hsplit]
    nlinarith only [hstart, htail, hqA, hdrop]

end CubicGrowth

open Set MeasureTheory
open scoped Interval

namespace CubicKernel

theorem inverse_integrals {y R : ℝ} (hy : 0 < y) (hR : 0 ≤ R) :
    (∫ u in 0..R, (y + u)⁻¹) = Real.log ((y + R) / y) ∧
    (∫ u in 0..R, ((y + u) ^ 2)⁻¹) = y⁻¹ - (y + R)⁻¹ := by
  have hyR : 0 < y + R := by positivity
  constructor
  · simp_rw [add_comm y]
    rw [intervalIntegral.integral_comp_add_right, zero_add, integral_inv_of_pos hy (by positivity)]
  · let F : ℝ → ℝ := fun u => -(y + u)⁻¹
    have hF (u : ℝ) (hu : u ∈ [[(0 : ℝ), R]]) : HasDerivAt F (((y + u) ^ 2)⁻¹) u := by
      have hu₀ : 0 ≤ u := (by simpa only [uIcc_of_le hR] using hu : u ∈ Icc 0 R).1
      have huv : y + u ≠ 0 := (by positivity : 0 < y + u).ne'
      have hlin : HasDerivAt (fun u : ℝ => y + u) 1 u := by simpa [id] using (hasDerivAt_id u).const_add y
      simpa [F, neg_div, Pi.neg_def, one_div] using (hlin.inv huv).neg
    have hi : IntervalIntegrable (fun u : ℝ => ((y + u) ^ 2)⁻¹) volume 0 R := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hR]
      apply ((by fun_prop : Continuous fun u : ℝ => (y + u) ^ 2).continuousOn).inv₀
      intro u hu
      exact pow_ne_zero _ (by positivity [hu.1] : 0 < y + u).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hi]
    dsimp [F]
    ring

theorem one_sided_bound {f : ℝ → ℝ} (hf : Continuous f) {y R A B : ℝ}
    (hy : 0 < y) (hR : 0 ≤ R) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hmean : ∀ v ∈ Icc 0 R, (∫ u in 0..v, f u) ≤ A + B * v) :
    (∫ u in 0..R, f u / (y + u)) ≤ A / y + B * (1 + Real.log ((y + R) / y)) := by
  let Z (u : ℝ) := ∫ v in 0..u, f v
  let W (u : ℝ) := (y + u)⁻¹
  let W' (u : ℝ) := -((y + u) ^ 2)⁻¹
  have hZd (u : ℝ) : HasDerivAt Z (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 u)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hW (u : ℝ) (hu : 0 ≤ u) : HasDerivAt W (W' u) u := by
    have hd : HasDerivAt (fun v : ℝ => y + v) 1 u := by
      simpa [id] using (hasDerivAt_id u).const_add y
    have hv := hd.inv (by positivity : 0 < y + u).ne'
    change HasDerivAt W (-1 / (y + u) ^ 2) u at hv
    simpa [W', neg_div, one_div] using hv
  have hcZ : Continuous Z := continuous_iff_continuousAt.mpr fun u => (hZd u).continuousAt
  have hcW : ContinuousOn W [[(0 : ℝ), R]] := by
    rw [uIcc_of_le hR]
    exact (by fun_prop : Continuous fun u : ℝ => y + u).continuousOn.inv₀
      fun u hu => (by positivity [hu.1] : 0 < y + u).ne'
  have hcv : ContinuousOn (fun u : ℝ => ((y + u) ^ 2)⁻¹) [[(0 : ℝ), R]] := by
    rw [uIcc_of_le hR]
    exact (by fun_prop : Continuous fun u : ℝ => (y + u) ^ 2).continuousOn.inv₀
      fun u hu => pow_ne_zero _ (by positivity [hu.1] : 0 < y + u).ne'
  have hiW' : IntervalIntegrable W' volume 0 R := hcv.neg.intervalIntegrable
  have hp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt hcZ.continuousOn hcW
    (fun u _ => hZd u) (fun u hu => hW u (by simpa [min_eq_left hR] using hu.1.le))
    (hf.intervalIntegrable _ _) hiW'
  have hInt₁ : IntervalIntegrable (fun u => f u * W u) volume 0 R :=
    (hf.continuousOn.mul hcW).intervalIntegrable
  have hInt₂ : IntervalIntegrable (fun u => Z u * W' u) volume 0 R :=
    (hcZ.continuousOn.mul hcv.neg).intervalIntegrable
  rw [intervalIntegral.integral_add hInt₁ hInt₂] at hp
  have hform : (∫ u in 0..R, f u / (y + u)) = Z R * W R + ∫ u in 0..R, Z u * ((y + u) ^ 2)⁻¹ := by
    have h0 : Z 0 = 0 := intervalIntegral.integral_same
    have he (u : ℝ) : Z u * W' u = -(Z u * ((y + u) ^ 2)⁻¹) := by simp [W']
    simp_rw [he, intervalIntegral.integral_neg, h0, zero_mul, sub_zero] at hp
    simp_rw [div_eq_mul_inv]
    exact (sub_eq_iff_eq_add.mp hp)
  have hEnd : Z R * W R ≤ A * (y + R)⁻¹ + B := by
    have hZ := hmean R ⟨hR, le_rfl⟩
    have hpos : 0 < y + R := by positivity
    calc
      Z R * W R ≤ (A + B * R) * (y + R)⁻¹ := mul_le_mul_of_nonneg_right hZ (inv_nonneg.mpr hpos.le)
      _ ≤ _ := by
        rw [add_mul, mul_assoc]
        have hR₁ : R * (y + R)⁻¹ ≤ 1 := (div_le_one hpos).mpr (by linarith)
        simpa using add_le_add (le_refl (A * (y + R)⁻¹)) (mul_le_mul_of_nonneg_left hR₁ hB)
  have hMono := intervalIntegral.integral_mono_on (μ := volume) hR
    (hcZ.continuousOn.mul hcv).intervalIntegrable
    ((hcv.const_mul A).add (hcW.const_mul B)).intervalIntegrable
    (fun u (hu : u ∈ Icc 0 R) => by
      have hyu : 0 < y + u := by positivity [hu.1]
      have h1 := mul_le_mul_of_nonneg_right (hmean u hu) (inv_nonneg.mpr (sq_nonneg (y + u)))
      calc
        Z u * ((y + u) ^ 2)⁻¹ ≤ (A + B * u) * ((y + u) ^ 2)⁻¹ := h1
        _ = A * ((y + u) ^ 2)⁻¹ + B * (u * ((y + u) ^ 2)⁻¹) := by ring
        _ ≤ A * ((y + u) ^ 2)⁻¹ + B * W u := by
          gcongr
          dsimp [W]
          calc
            u * ((y + u) ^ 2)⁻¹ ≤ (y + u) * ((y + u) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (sq_nonneg _))
            _ = (y + u)⁻¹ := by field_simp)
  change (∫ u in 0..R, Z u * ((y + u) ^ 2)⁻¹) ≤
    ∫ u in 0..R, A * ((y + u) ^ 2)⁻¹ + B * W u at hMono
  rw [intervalIntegral.integral_add (hcv.const_mul A).intervalIntegrable (hcW.const_mul B).intervalIntegrable,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hMono
  change (∫ u in 0..R, Z u * ((y + u) ^ 2)⁻¹) ≤ A * _ + B * (∫ u in 0..R, (y + u)⁻¹) at hMono
  rw [(inverse_integrals hy hR).1, (inverse_integrals hy hR).2] at hMono
  rw [hform, div_eq_mul_inv]
  linarith only [hEnd, hMono]

theorem symmetric_mass_bound {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ u, 0 ≤ f u)
    {y R A B : ℝ} (hy : 0 < y) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hmean : ∀ v ∈ Icc 0 R, (∫ u in -v..v, f u) ≤ A + B * v) :
    (∫ u in -R..R, f u / (y + |u|)) ≤ 2 * (A / y + B * (1 + Real.log ((y + R) / y))) := by
  let k : ℝ → ℝ := fun u => f u / (y + |u|)
  have hc : Continuous k := hf.div (by fun_prop) (fun u => by positivity)
  have hright (v : ℝ) (hv : v ∈ Icc 0 R) : (∫ u in 0..v, f u) ≤ A + B * v := by
    have hmono := intervalIntegral.integral_mono_interval (μ := volume) (neg_nonpos.mpr hv.1) hv.1 le_rfl
      (Filter.Eventually.of_forall hn) (hf.intervalIntegrable (-v) v)
    exact hmono.trans (hmean v hv)
  have hleft (v : ℝ) (hv : v ∈ Icc 0 R) : (∫ u in 0..v, f (-u)) ≤ A + B * v := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
    exact (intervalIntegral.integral_mono_interval (μ := volume) le_rfl (neg_nonpos.mpr hv.1) hv.1
      (Filter.Eventually.of_forall hn) (hf.intervalIntegrable (-v) v)).trans (hmean v hv)
  have hkr : (∫ u in 0..R, k u) = ∫ u in 0..R, f u / (y + u) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hR
    intro u hu
    simp [k, abs_of_nonneg hu.1.le]
  have hkl : (∫ u in -R..0, k u) = ∫ u in 0..R, f (-u) / (y + u) := by
    have hneg : (∫ u in 0..R, k (-u)) = ∫ u in -R..0, k u := by
      rw [intervalIntegral.integral_comp_neg, neg_zero]
    rw [← hneg]
    apply intervalIntegral.integral_congr_Ioo_of_le hR
    intro u hu
    simp [k, abs_of_nonneg hu.1.le]
  change (∫ u in -R..R, k u) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-R) 0)
    (hc.intervalIntegrable 0 R), hkl, hkr]
  have hl := one_sided_bound (f := fun u => f (-u)) (hf.comp continuous_neg) hy hR hA hB hleft
  linarith only [one_sided_bound hf hy hR hA hB hright, hl]

end CubicKernel

open Complex MeasureTheory Set
open scoped Interval

namespace CubicLocal

theorem approximate_cube {X B P : ℝ} (hX : 0 < X) (hL : 1 ≤ Real.log X)
    (hXB : X ≤ B) (hB : B ≤ 2 * X) (hP : 0 ≤ P) {F : ℝ → ℂ}
    (hF : ContinuousOn F (Icc X B))
    (hclose : ∀ t ∈ Icc X B, ‖(fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t - F t‖ ≤ P * Real.log X) :
    ‖(∫ t in X..B, (fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t ^ 3) - (∫ t in X..B, F t ^ 3)‖ ≤
      (P * (648 + 3 * P ^ 2)) * X * Real.log X ^ 6 := by
  let L := Real.log X
  let W := (fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s))
  let d := P * L
  have hF' : ContinuousOn F [[X, B]] := by simpa [uIcc_of_le hXB] using hF
  have hiF : IntervalIntegrable (fun t => (F t)^3) volume X B := hF'.pow 3 |>.intervalIntegrable
  have hiW : IntervalIntegrable (fun t => (W t)^3) volume X B :=
    CubicSharp.integrable_composition (by fun_prop : Continuous fun z : ℂ => z^3) X B
  have hiF₂ : IntervalIntegrable (fun t => ‖F t‖^2) volume X B :=
    hF'.norm.pow 2 |>.intervalIntegrable
  have hiW₂ : IntervalIntegrable (fun t => ‖W t‖^2) volume X B :=
    CubicSharp.integrable_composition (by fun_prop : Continuous fun z : ℂ => ‖z‖^2) X B
  have he := CubicSharp.energy hL hX hXB hB
  have hd : 0 ≤ d := by dsimp [d,L]; positivity
  have heF : (∫ t in X..B, ‖F t‖^2) ≤ (288 + 2 * P^2) * X * L^5 := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hXB hiF₂
      ((hiW₂.const_mul 2).add (intervalIntegrable_const (c := 2 * d^2))) (fun t ht => by
        have hb₀ : ‖F t‖ ≤ ‖W t‖ + d := calc
          ‖F t‖ = ‖W t - (W t - F t)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖W t‖ + ‖W t - F t‖ := norm_sub_le _ _
          _ ≤ _ := add_le_add le_rfl (hclose t ht)
        have hb := pow_le_pow_left₀ (norm_nonneg _) hb₀ 2
        nlinarith only [hb, sq_nonneg (‖W t‖ - d)])
    rw [intervalIntegral.integral_add (hiW₂.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hBW : B - X ≤ X := by linarith
    have hpow : L ^ 2 ≤ L ^ 5 := pow_le_pow_right₀ hL (by norm_num)
    have hb := mul_le_mul hBW hpow (sq_nonneg L) hX.le
    have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ (2 : ℝ) * P ^ 2 by positivity)
    change (∫ t in X..B, ‖W t‖^2) ≤ 144 * X * L^5 at he
    dsimp [d] at hmono
    nlinarith only [hmono, he, hb']
  have hs := CubicContour.cubic_integral_smoothing hXB hiW hiF hiW₂ hiF₂ hclose
  change ‖(∫ t in X..B, W t ^ 3) - (∫ t in X..B, F t ^ 3)‖ ≤ _
  refine hs.trans ?_
  have hh := mul_le_mul_of_nonneg_left (add_le_add he heF) (show 0 ≤ (3/2 : ℝ) * d by positivity)
  change (3 / 2 : ℝ) * d * ((∫ t in X..B, ‖W t‖^2) + (∫ t in X..B, ‖F t‖^2)) ≤ _
  dsimp only [d] at hh
  dsimp [d, L] at hh ⊢
  nlinarith only [hh]

theorem contour_cube {X B D U : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ Real.log X)
    (hXB : X ≤ B) (hB : B ≤ 2 * X) (hD : 0 ≤ D) (hU : 0 < U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Icc X B ×ℂ Icc 0 (Real.sqrt X)))
    (hedge : ∀ t ∈ Icc X B, ∀ y ∈ Ioc 0 (Real.sqrt X),
      ‖F (t + y * I)‖ ≤ D * Real.log X ^ 2 +
        min (U * X ^ (13 / 40 : ℝ)) (U * X ^ (17 / 50 : ℝ) / y)) :
    ‖∫ t : ℝ in X..B, F t ^ 3‖ ≤
      ((D + U)^3 + 8 * D^3 + 12 * U^3) * X * Real.log X ^ 6 := by
  let H := Real.sqrt X
  let L := Real.log X
  let M := U * X ^ (13 / 40 : ℝ)
  let A := U * X ^ (17 / 50 : ℝ)
  have hX₀ : 0 < X := by linarith
  have hH : 0 < H := by dsimp [H]; positivity
  have hH_X : H ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hX)
  have hM : 0 < M := by dsimp [M]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hpowH : A / H ≤ U := by
    have hp : X ^ (17 / 50 : ℝ) ≤ H := by
      dsimp [H]
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    exact (div_le_iff₀ hH).2 (mul_le_mul_of_nonneg_left hp hU.le)
  have hpowA : A * M ^ 2 ≤ U ^ 3 * X := by
    have hp : X ^ (99 / 100 : ℝ) ≤ X :=
      (Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (99 / 100 : ℝ) ≤ 1)).trans_eq (Real.rpow_one X)
    calc
      A * M ^ 2 = U ^ 3 * (X ^ (17 / 50 : ℝ) * (X ^ (13 / 40 : ℝ)) ^ 2) := by dsimp [A, M]; ring
      _ = U ^ 3 * X ^ (99 / 100 : ℝ) := by
        rw [← Real.rpow_mul_natCast hX₀.le, ← Real.rpow_add hX₀]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have htop (t : ℝ) (ht : t ∈ Icc X B) :
      ‖F (t + H * I) ^ 3‖ ≤ (D + U)^3 * L^6 := by
    have h := (hedge t ht H ⟨hH, le_rfl⟩).trans (add_le_add le_rfl (min_le_right _ _))
    have hu := mul_le_mul_of_nonneg_left (one_le_pow₀ hL : 1 ≤ L ^ 2) hU.le
    have hh : ‖F (t + H * I)‖ ≤ (D + U) * L^2 := by
      change ‖F (t + H * I)‖ ≤ D * L ^ 2 + A / H at h
      nlinarith only [h, hpowH, hu]
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 3).trans_eq (by ring)
  have hside (t : ℝ) (ht : t ∈ Icc X B) :
      (∫ y : ℝ in 0..H, ‖F (t + y * I) ^ 3‖) ≤ (4 * D^3 + 6 * U^3) * X * L^6 := by
    have hcont : ContinuousOn (fun y : ℝ => F (t + y * I)) (Icc 0 H) := by
      apply hF.continuousOn.comp (by fun_prop)
      intro y hy
      simpa [Complex.mem_reProdIm, Complex.mul_re, Complex.mul_im] using And.intro ht hy
    have hb := CubicGrowth.side_cube hH.le (show 0 ≤ D * L^2 by positivity) hM hA hcont
      (fun y hy => hedge t ht y ⟨hy.1, hy.2.le⟩)
    simp_rw [norm_pow]
    refine hb.trans ?_
    have hs₁ := mul_le_mul_of_nonneg_right hH_X (show 0 ≤ (D * L ^ 2) ^ 3 by positivity)
    have hs₂ := mul_le_mul_of_nonneg_left (one_le_pow₀ hL : 1 ≤ L ^ 6) (show 0 ≤ U^3 * X by positivity)
    nlinarith only [hs₁, hs₂, hpowA]
  have hc := CubicContour.rectangle_bound hXB hH.le (hF.pow 3) htop
    (hside X ⟨le_rfl, hXB⟩) (hside B ⟨hXB, le_rfl⟩)
  refine hc.trans ?_
  have hh := mul_le_mul_of_nonneg_right (show B - X ≤ X by linarith)
    (show 0 ≤ (D + U) ^ 3 * L ^ 6 by positivity)
  nlinarith only [hh]

end CubicLocal

open Complex MeasureTheory Set

namespace CubicEdges

theorem zeta_square_continuous (σ t : ℝ) (hσ : σ < 1) :
    Continuous (fun u : ℝ => ‖riemannZeta ((σ : ℂ) + I * (t + u : ℝ))‖ ^ 2) := by
  have hcont : Continuous fun u : ℝ => (σ : ℂ) + I * (t + u : ℝ) := by fun_prop
  have hc : Continuous fun u : ℝ => riemannZeta ((σ : ℂ) + I * (t + u : ℝ)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have hne : (σ : ℂ) + I * (t + u : ℝ) ≠ 1 := by
      intro h
      have he := congrArg Complex.re h
      simp at he
      linarith
    exact ((differentiableAt_riemannZeta hne).continuousAt).comp (f := fun u : ℝ => (σ : ℂ) + I * (t + u : ℝ))
      hcont.continuousAt
  exact hc.norm.pow 2

theorem log_kernel {X r : ℝ} (hX : 2 ≤ X) (hL : 0 < Real.log X)
    (hr : (Real.log X)⁻¹ ≤ r) : Real.log ((r + X / 2) / r) ≤ 2 * Real.log X := by
  have hr₀ : 0 < r := (inv_pos.mpr hL).trans_le hr
  have hlogX : Real.log X ≤ X := (Real.log_le_sub_one_of_pos (by linarith : 0 < X)).trans (by linarith)
  have hrL : 1 ≤ r * Real.log X := by
    rw [← inv_mul_cancel₀ hL.ne']
    exact mul_le_mul_of_nonneg_right hr hL.le
  have hb : X / 2 / r ≤ (X / 2) * Real.log X := by
    apply (div_le_iff₀ hr₀).mpr
    have hh := mul_le_mul_of_nonneg_left hrL (show 0 ≤ X / 2 by linarith)
    nlinarith only [hh]
  have hs : (r + X / 2) / r ≤ X ^ 2 := by
    rw [add_div, div_self hr₀.ne']
    nlinarith only [hb, mul_le_mul_of_nonneg_left hlogX (show 0 ≤ X / 2 by linarith), sq_nonneg (X - 2), hX]
  have hs₀ : 0 < (r + X / 2) / r := by positivity
  have h := Real.log_le_log hs₀ hs
  simpa [Real.log_pow] using h

theorem critical_kernel_bounds {X t y C₁ C₂ : ℝ} (hX : 2 ≤ X) (hL : 4 ≤ Real.log X)
    (ht : t ∈ Icc X (2 * X)) (hy : 0 ≤ y)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hpoint : ∀ c ∈ Icc 0 (Real.log X)⁻¹, ∀ v ∈ Icc (X / 2) (5 * X / 2),
      ‖riemannZeta (1 / 2 + (c : ℂ) + I * v)‖ ^ 2 * Real.log X ≤ C₁ * X ^ (13 / 40 : ℝ))
    (hmean : ∀ U ∈ Icc 0 (X / 2),
      (∫ u in -U..U, ‖riemannZeta (1 / 2 + I * (t + u : ℝ))‖ ^ 2) ≤
        C₂ * (X ^ (17 / 50 : ℝ) + Real.log X * U)) :
    let c := if y ≤ 1 then (Real.log X)⁻¹ else 0
    let J := ∫ u in -(X / 2)..(X / 2),
      ‖riemannZeta (1 / 2 + (c : ℂ) + I * (t + u : ℝ))‖ ^ 2 / (y + c + |u|)
    J ≤ 12 * C₁ * X ^ (13 / 40 : ℝ) ∧
      (1 < y → J ≤ 2 * C₂ * X ^ (17 / 50 : ℝ) / y + 6 * C₂ * Real.log X ^ 2) := by
  dsimp only
  let c := if y ≤ 1 then (Real.log X)⁻¹ else 0
  let r := y + c
  let R := X / 2
  let f (u : ℝ) := ‖riemannZeta (1 / 2 + (c : ℂ) + I * (t + u : ℝ))‖ ^ 2
  let s (u : ℝ) := ‖riemannZeta (1 / 2 + I * (t + u : ℝ))‖ ^ 2
  let M := C₁ * X ^ (13 / 40 : ℝ) / Real.log X
  have hL₀ : 0 < Real.log X := by linarith
  have hL₁ : 1 ≤ Real.log X := by linarith
  have hinv₀ : 0 ≤ (Real.log X)⁻¹ := inv_nonneg.mpr hL₀.le
  have hinv : (Real.log X)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL₁
  have hc : c ∈ Icc 0 (Real.log X)⁻¹ := by dsimp [c]; split <;> simp [hinv₀]
  have hr : (Real.log X)⁻¹ ≤ r := by
    dsimp [r, c]
    split <;> linarith
  have hr₀ : 0 < r := (inv_pos.mpr hL₀).trans_le hr
  have hR : 0 ≤ R := by dsimp [R]; linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hf : Continuous f := by
    have hinv' : (Real.log X)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hL
    have h4 : (4 : ℝ)⁻¹ = 1 / 4 := by norm_num
    have hlt : 1 / 2 + c < 1 := by linarith [hc.2, hinv', h4]
    have he : ((1 / 2 + c : ℝ) : ℂ) = 1 / 2 + (c : ℂ) := by push_cast; ring
    simpa only [f, he] using zeta_square_continuous (1 / 2 + c) t hlt
  have hp (v : ℝ) (hv : v ∈ Icc 0 R) : (∫ u in -v..v, f u) ≤ 0 + (2 * M) * v := by
    have hv' : -v ≤ v := by linarith [hv.1]
    have hb := intervalIntegral.integral_mono_on (μ := volume) hv' (hf.intervalIntegrable _ _)
      (intervalIntegrable_const (c := M)) (fun u hu => by
        have hu' : t + u ∈ Icc (X / 2) (5 * X / 2) := by
          have hvX : v ≤ X / 2 := hv.2
          constructor <;> linarith [ht.1, ht.2, hu.1, hu.2, hvX]
        exact (le_div_iff₀ hL₀).2 (hpoint c hc (t + u) hu'))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hb
    linarith only [hb]
  have hj := CubicKernel.symmetric_mass_bound hf (fun _ => sq_nonneg _) hr₀ hR le_rfl
    (mul_nonneg (by norm_num) hM) hp
  have hlog := log_kernel hX hL₀ hr
  change (∫ u in -R..R, f u / (r + |u|)) ≤ _ ∧ (1 < y → (∫ u in -R..R, f u / (r + |u|)) ≤ _)
  constructor
  · have hpoly : (1 + Real.log ((r + R) / r)) ≤ 3 * Real.log X := by linarith
    have hprod := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ 2 * M by positivity)
    have hMval : M * Real.log X = C₁ * X ^ (13 / 40 : ℝ) := div_mul_cancel₀ _ hL₀.ne'
    nlinarith only [hj, hprod, hMval, show 0 / r = 0 by simp]
  · intro hy₁
    have hcy : c = 0 := if_neg (not_le.mpr hy₁)
    have hswap : f = s := by funext u; simp [f, s, hcy]
    have hry : r = y := by simp [r, hcy]
    have hs : Continuous s := by
      have he : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
      simpa only [s, he] using zeta_square_continuous (1 / 2) t (by norm_num)
    have hz := CubicKernel.symmetric_mass_bound hs
      (fun _ => sq_nonneg _) (show 0 < y by linarith) hR
      (show 0 ≤ C₂ * X ^ (17 / 50 : ℝ) by positivity) (mul_nonneg hC₂ hL₀.le)
      (fun U hU => by simpa only [s, mul_add, mul_assoc] using hmean U hU)
    change (∫ u in -R..R, s u / (y + |u|)) ≤ _ at hz
    rw [hswap, hry]
    have hp : 1 + Real.log ((y + R) / y) ≤ 3 * Real.log X := by rw [hry] at hlog; linarith
    simp only [div_eq_mul_inv] at hz hp ⊢
    nlinarith only [hz, mul_le_mul_of_nonneg_left hp (show 0 ≤ C₂ * Real.log X by positivity)]

end CubicEdges

open MeasureTheory Set Filter Topology

namespace CubicAsymptotic

theorem dyadic_cutoff_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {A C : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hi : ∀ a b, IntervalIntegrable f volume a b)
    (hloc : ∀ a b, A ≤ a → a ≤ b → b ≤ 2 * a →
      ‖∫ t in a..b, f t‖ ≤ C * a * Real.log a ^ 6) :
    ∀ T ≥ A, ‖∫ t in A..T, f t‖ ≤ C * (2 * T - A) * Real.log T ^ 6 := by
  let D (n : ℕ) : ℝ := A * 2 ^ n
  have hD₀ : D 0 = A := by simp [D]
  have hDpos (n : ℕ) : 0 < D n := by dsimp [D]; positivity
  have hDs (n : ℕ) : D (n + 1) = 2 * D n := by simp [D, pow_succ]; ring
  have hDstep (n : ℕ) : D n ≤ D (n + 1) := by linarith [hDs n, hDpos n]
  have hDA (n : ℕ) : A ≤ D n := by
    induction n with
    | zero => rw [hD₀]
    | succ n ih => exact ih.trans (hDstep n)
  have hlogMono {s t : ℝ} (hAs : A ≤ s) (hst : s ≤ t) : Real.log s ^ 6 ≤ Real.log t ^ 6 :=
    pow_le_pow_left₀ (Real.log_nonneg (hA.trans hAs)) (Real.log_le_log (by linarith) hst) 6
  have hdyadic (n : ℕ) : ‖∫ t in A..D n, f t‖ ≤ C * (D n - A) * Real.log (D n) ^ 6 := by
    induction n with
    | zero => simp [hD₀]
    | succ n ih =>
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi A (D n)) (hi (D n) (D (n + 1)))]
      have hc₁ : 0 ≤ C * (D n - A) := mul_nonneg hC (sub_nonneg.mpr (hDA n))
      have hc₂ : 0 ≤ C * D n := mul_nonneg hC (hDpos n).le
      have hlog := hlogMono (hDA n) (hDstep n)
      calc
        ‖(∫ t in A..D n, f t) + ∫ t in D n..D (n + 1), f t‖ ≤
            ‖∫ t in A..D n, f t‖ + ‖∫ t in D n..D (n + 1), f t‖ := norm_add_le _ _
        _ ≤ C * (D n - A) * Real.log (D (n + 1)) ^ 6 +
            C * D n * Real.log (D (n + 1)) ^ 6 :=
          add_le_add (ih.trans (mul_le_mul_of_nonneg_left hlog hc₁))
            ((hloc (D n) (D (n + 1)) (hDA n) (hDstep n) (hDs n).le).trans
              (mul_le_mul_of_nonneg_left hlog hc₂))
        _ = _ := by rw [hDs]; ring
  have hpartial (n : ℕ) (T : ℝ) (hAT : A ≤ T) (hTD : T ≤ D n) :
      ‖∫ t in A..T, f t‖ ≤ C * (2 * T - A) * Real.log T ^ 6 := by
    induction n with
    | zero =>
      rw [hD₀] at hTD
      have hTA := le_antisymm hTD hAT
      rw [hTA, intervalIntegral.integral_same, norm_zero]
      exact mul_nonneg (mul_nonneg hC (by linarith)) (by positivity)
    | succ n ih =>
      by_cases hcase : T ≤ D n
      · exact ih hcase
      have hDnT := (lt_of_not_ge hcase).le
      have hlog := hlogMono (hDA n) hDnT
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi A (D n)) (hi (D n) T)]
      calc
        ‖(∫ t in A..D n, f t) + ∫ t in D n..T, f t‖ ≤
            ‖∫ t in A..D n, f t‖ + ‖∫ t in D n..T, f t‖ := norm_add_le _ _
        _ ≤ C * (D n - A) * Real.log T ^ 6 + C * D n * Real.log T ^ 6 :=
          add_le_add ((hdyadic n).trans (mul_le_mul_of_nonneg_left hlog (by positivity [hDA n])))
            ((hloc _ _ (hDA n) hDnT (hTD.trans_eq (hDs n))).trans
              (mul_le_mul_of_nonneg_left hlog (by positivity [hDpos n])))
        _ = C * (2 * D n - A) * Real.log T ^ 6 := by ring
        _ ≤ _ := by gcongr
  intro T hT
  have hDlim : Tendsto D atTop atTop := by
    exact (tendsto_const_mul_atTop_of_pos (show 0 < A by linarith)).mpr
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n, hn⟩ := (hDlim.eventually_ge_atTop T).exists
  exact hpartial n T hT hn

theorem normalized_integral_tendsto_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {A C : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hi : ∀ a b, IntervalIntegrable f volume a b)
    (hloc : ∀ a b, A ≤ a → a ≤ b → b ≤ 2 * a →
      ‖∫ t in a..b, f t‖ ≤ C * a * Real.log a ^ 6) :
    Tendsto (fun T : ℝ => (T * Real.log T ^ 9)⁻¹ • (∫ t in 0..T, f t)) atTop (𝓝 0) := by
  let K : ℝ := ‖∫ t in 0..A, f t‖
  have hK : 0 ≤ K := norm_nonneg _
  have hev : ∀ᶠ T : ℝ in atTop,
      ‖(T * Real.log T ^ 9)⁻¹ • (∫ t in 0..T, f t)‖ ≤ (K + 2 * C) * (Real.log T)⁻¹ ^ 3 := by
    filter_upwards [eventually_ge_atTop (max A 1), Real.tendsto_log_atTop.eventually_ge_atTop 1]
      with T hT hL
    have hTA : A ≤ T := (le_max_left ..).trans hT
    have hT1 : 1 ≤ T := (le_max_right ..).trans hT
    have hden : 0 < T * Real.log T ^ 9 := by positivity
    have hscale : 1 ≤ T * Real.log T ^ 6 := one_le_mul_of_one_le_of_one_le hT1 (one_le_pow₀ hL)
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hi 0 A) (hi A T)
    have hnum : ‖∫ t in 0..T, f t‖ ≤ (K + 2 * C) * T * Real.log T ^ 6 := by
      rw [← hadd]
      have hb := (norm_add_le (∫ t in 0..A, f t) (∫ t in A..T, f t)).trans
        (add_le_add le_rfl (dyadic_cutoff_bound hA hC hi hloc T hTA))
      have hK' := mul_le_mul_of_nonneg_left hscale hK
      have hC' : C * (2 * T - A) * Real.log T ^ 6 ≤ C * (2 * T) * Real.log T ^ 6 := by
        gcongr
        linarith
      change ‖(∫ t in 0..A, f t) + (∫ t in A..T, f t)‖ ≤ _
      linarith only [hb, hK', hC']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden)]
    calc
      (T * Real.log T ^ 9)⁻¹ * ‖∫ t in 0..T, f t‖ ≤
          (T * Real.log T ^ 9)⁻¹ * ((K + 2 * C) * T * Real.log T ^ 6) :=
        mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hden.le)
      _ = _ := by field_simp
  apply squeeze_zero_norm' hev
  simpa using ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).pow 3).const_mul (K + 2 * C)

end CubicAsymptotic

section
open Complex MeasureTheory Set
section
open Complex MeasureTheory Set Filter Topology

namespace CubicGamma

theorem unit_quadrature {g d w : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (d x) x)
    (hd : Continuous d) (hw : Continuous w) (h : ∀ x, |d x| ≤ w x) (x : ℝ) :
    g x ≤ (∫ v in x..x + 1, g v) + ∫ v in x..x + 1, w v := by
  have hxy : x ≤ x + 1 := by linarith
  have hgcont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hn (t : ℝ) : 0 ≤ w t := (abs_nonneg _).trans (h t)
  have hpoint (t : ℝ) (ht : t ∈ Icc x (x + 1)) :
      g x ≤ g t + ∫ v in x..x + 1, w v := by
    have hft : (∫ v in x..t, d v) = g t - g x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hg u) (hd.intervalIntegrable _ _)
    have hm := intervalIntegral.integral_mono_on (μ := volume) ht.1 ((hd.neg).intervalIntegrable _ _)
      (hw.intervalIntegrable _ _) (fun v _ => (neg_le_abs _).trans (h v))
    change (∫ v in x..t, -d v) ≤ ∫ v in x..t, w v at hm
    rw [intervalIntegral.integral_neg, hft] at hm
    have hmono := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall hn) (hw.intervalIntegrable (μ := volume) x (x + 1))
    linarith
  have hcmp := intervalIntegral.integral_mono_on (μ := volume) hxy intervalIntegrable_const
    (hgcont.intervalIntegrable _ _ |>.add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_add (hgcont.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    show x + 1 - x = 1 by ring, one_smul, one_smul] at hcmp
  exact hcmp

theorem sum_quadrature {g d w : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (d x) x)
    (hd : Continuous d) (hw : Continuous w) (h : ∀ x, |d x| ≤ w x) (x : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, g (x + k)) ≤
      (∫ v in x..x + n, g v) + ∫ v in x..x + n, w v := by
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc,
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable x (x + n))
        (hc.intervalIntegrable (x + n) (x + n + 1)),
      ← intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable x (x + n))
        (hw.intervalIntegrable (x + n) (x + n + 1))]
    linarith only [ih, unit_quadrature hg hd hw h (x + n)]

theorem rational_log_quadrature {b : ℝ} (hb : 0 < b) (x : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (x + k) / ((x + k) ^ 2 + b ^ 2)) ≤
      (Real.log ((x + n)^2 + b^2) - Real.log (x^2 + b^2)) / 2 + Real.pi / b := by
  let g : ℝ → ℝ := fun t => t / (t ^ 2 + b ^ 2)
  let d : ℝ → ℝ := fun t => (b ^ 2 - t ^ 2) / (t ^ 2 + b ^ 2) ^ 2
  let w : ℝ → ℝ := fun t => (t ^ 2 + b ^ 2)⁻¹
  have hp (t : ℝ) : 0 < t ^ 2 + b ^ 2 := by positivity
  have hg (t : ℝ) : HasDerivAt g (d t) t := by
    have ht := (hasDerivAt_id t).div
      (((hasDerivAt_id t).pow 2).add_const (b ^ 2)) (hp t).ne'
    have hv : HasDerivAt (fun v : ℝ => v / (v ^ 2 + b ^ 2))
        (((t ^ 2 + b ^ 2) - t * (2 * t)) / (t ^ 2 + b ^ 2) ^ 2) t := by
      simpa [Pi.div_def, id] using ht
    have he : t ^ 2 + b ^ 2 - t * (2 * t) = b ^ 2 - t ^ 2 := by ring
    rwa [he] at hv
  have hd : Continuous d := by
    dsimp only [d]
    exact (by fun_prop : Continuous fun t : ℝ => b ^ 2 - t ^ 2).div
      (by fun_prop) (fun t => pow_ne_zero _ (hp t).ne')
  have hw : Continuous w := (by fun_prop : Continuous fun t : ℝ => t ^ 2 + b ^ 2).inv₀
    fun t => (hp t).ne'
  have hdom (t : ℝ) : |d t| ≤ w t := by
    dsimp only [d, w]
    rw [abs_div, abs_of_pos (by positivity : 0 < (t ^ 2 + b ^ 2) ^ 2)]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      |b ^ 2 - t ^ 2| ≤ t ^ 2 + b ^ 2 := by
        have h := abs_sub (b ^ 2) (t ^ 2)
        rw [abs_of_nonneg (sq_nonneg b), abs_of_nonneg (sq_nonneg t), add_comm] at h
        exact h
      _ = (t ^ 2 + b ^ 2)⁻¹ * (t ^ 2 + b ^ 2) ^ 2 := by
        field_simp
  have hgInt : (∫ v in x..x + n, g v) =
      (Real.log ((x + n) ^ 2 + b ^ 2) - Real.log (x ^ 2 + b ^ 2)) / 2 := by
    let F : ℝ → ℝ := fun v => Real.log (v ^ 2 + b ^ 2) / 2
    have hF (v : ℝ) : HasDerivAt F (g v) v := by
      have hv := (((hasDerivAt_id v).pow 2).add_const (b ^ 2)).log (hp v).ne'
      have he : (2 * v / (v ^ 2 + b ^ 2)) / 2 = g v := by
        dsimp [g]
        ring
      rw [← he]
      simpa [F, id] using hv.div_const 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hF v)
      ((continuous_iff_continuousAt.mpr fun v => (hg v).continuousAt).intervalIntegrable _ _)]
    dsimp [F]
    ring
  have hwInt : (∫ v in x..x + n, w v) =
      (Real.arctan ((x + n) / b) - Real.arctan (x / b)) / b := by
    let F : ℝ → ℝ := fun v => Real.arctan (v / b) / b
    have hF (v : ℝ) : HasDerivAt F (w v) v := by
      have hv := (Real.hasDerivAt_arctan (v / b)).comp v ((hasDerivAt_id v).div_const b)
      have ht : 0 < 1 + (v / b) ^ 2 := by positivity
      have he : ((1 + (v / b) ^ 2)⁻¹ * (1 / b)) / b = w v := by
        dsimp [w]
        field_simp
        ring
      rw [← he]
      simpa [F, id, Function.comp_def, one_div] using hv.div_const b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hF v) (hw.intervalIntegrable _ _)]
    dsimp [F]
    ring
  have hbnd : (∫ v in x..x + n, w v) ≤ Real.pi / b := by
    rw [hwInt]
    apply div_le_div_of_nonneg_right _ hb.le
    linarith only [Real.arctan_lt_pi_div_two ((x + n) / b), Real.neg_pi_div_two_lt_arctan (x / b)]
  exact (sum_quadrature hg hd hw hdom x n).trans (by rw [hgInt]; gcongr)

theorem euler_log_norm {z : ℂ} {n : ℕ} (hz : z.im ≠ 0) (hn : 0 < n) :
    Real.log ‖GammaSeq z n‖ =
      z.re * Real.log n + Real.log n.factorial -
        ∑ k ∈ Finset.range (n + 1), Real.log ‖z + k‖ := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hk (k : ℕ) : ‖z + k‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro he
    have hi := congrArg Complex.im he
    simpa using hz (by simpa using hi)
  have hp : (∏ k ∈ Finset.range (n + 1), ‖z + k‖) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => hk k
  have hnP : ((n : ℝ) ^ z.re) ≠ 0 := (Real.rpow_pos_of_pos hn₀ _).ne'
  rw [GammaSeq, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hn, norm_natCast, Complex.norm_prod,
    Real.log_div (mul_ne_zero hnP hfac) hp, Real.log_mul hnP hfac,
    Real.log_rpow hn₀, Real.log_prod (fun k _ => hk k)]

theorem log_norm_vertical (v b : ℝ) : Real.log ‖(⟨v, b⟩ : ℂ)‖ = Real.log (v ^ 2 + b ^ 2) / 2 := by
  have h := Real.log_pow ‖(⟨v, b⟩ : ℂ)‖ 2
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  change Real.log (v * v + b * b) = (2 : ℝ) * Real.log ‖(⟨v, b⟩ : ℂ)‖ at h
  simpa [pow_two] using (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr (by linarith only [h] :
    Real.log ‖(⟨v, b⟩ : ℂ)‖ * 2 = Real.log (v * v + b * b))

theorem lognorm_secant {a c b : ℝ} (hb : 0 < b) (k : ℕ) :
    Real.log ‖(⟨c, b⟩ : ℂ) + k‖ - Real.log ‖(⟨a, b⟩ : ℂ) + k‖ =
      ∫ v in a..c, (v + k) / ((v + k) ^ 2 + b ^ 2) := by
  let F : ℝ → ℝ := fun v => Real.log ((v + k) ^ 2 + b ^ 2) / 2
  have hF (v : ℝ) : HasDerivAt F ((v + k) / ((v + k)^2 + b^2)) v := by
    have hl : HasDerivAt (fun t : ℝ => t + k) 1 v := by
      simpa [id] using (hasDerivAt_id v).add_const (k : ℝ)
    have hp : (v + k : ℝ) ^ 2 + b ^ 2 ≠ 0 := (by positivity : 0 < (v + k : ℝ) ^ 2 + b ^ 2).ne'
    have hl' := (((hl.pow 2).add_const (b ^ 2)).log hp).div_const 2
    have he : (2 * (v + k) / ((v + k)^2 + b^2)) / 2 = (v + k) / ((v + k)^2 + b^2) := by ring
    rw [← he]
    simpa [F] using hl'
  have hf : Continuous (fun v : ℝ => (v + k) / ((v + k)^2 + b^2)) :=
    (by fun_prop : Continuous fun v : ℝ => v + k).div (by fun_prop) (fun v => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hF v) (hf.intervalIntegrable _ _)]
  have hm (v : ℝ) : (⟨v, b⟩ : ℂ) + k = ⟨v + k, b⟩ := by
    apply Complex.ext <;> simp
  simp_rw [hm, log_norm_vertical, F]

theorem log_gamma_ratio_bound {a u b : ℝ} (hu : 0 ≤ u) (hb : 0 < b) :
    Real.log ‖Gamma (⟨a - u, b⟩ : ℂ)‖ - Real.log ‖Gamma (⟨a + u, b⟩ : ℂ)‖ ≤
      -2 * u * Real.log b + 2 * u * (Real.pi / b) := by
  let L : ℂ := ⟨a - u, b⟩
  let R : ℂ := ⟨a + u, b⟩
  let K : ℝ := 1 + |a| + u + b
  let G (n : ℕ) := Real.log ‖GammaSeq L n‖ - Real.log ‖GammaSeq R n‖
  let U (n : ℕ) := -2 * u * Real.log b + 2 * u * (Real.pi / b) + 2 * u * Real.log (((n : ℝ) + K) / n)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hs₀ (z : ℂ) (hz : z.im = b) : Gamma z ≠ 0 := by
    apply Gamma_ne_zero
    intro n he
    have h := congrArg Complex.im he
    rw [hz] at h
    simp at h
    linarith
  have hseq (z : ℂ) (hz : z.im = b) :
      Tendsto (fun n => Real.log ‖GammaSeq z n‖) atTop (𝓝 (Real.log ‖Gamma z‖)) :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr (hs₀ z hz))).tendsto.comp (GammaSeq_tendsto_Gamma z).norm
  have hG : Tendsto G atTop (𝓝 (Real.log ‖Gamma L‖ - Real.log ‖Gamma R‖)) :=
    (hseq L rfl).sub (hseq R rfl)
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + K) / n) atTop (𝓝 1) := by
    have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hn := tendsto_inv_atTop_zero.comp hcast
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).add (hn.const_mul K)
    apply (show Tendsto (fun n : ℕ => 1 + K * (n : ℝ)⁻¹) atTop (𝓝 1) by simpa using ht).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
    field_simp
  have hU : Tendsto U atTop (𝓝 (-2 * u * Real.log b + 2 * u * (Real.pi / b))) := by
    have hh := ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).const_mul (2 * u)
    simpa [U] using (tendsto_const_nhds (x := -2 * u * Real.log b + 2 * u * (Real.pi / b))).add hh
  apply le_of_tendsto_of_tendsto hG hU
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnorm : G n = -2 * u * Real.log n +
      ∑ k ∈ Finset.range (n + 1), (Real.log ‖R + k‖ - Real.log ‖L + k‖) := by
    dsimp only [G]
    rw [euler_log_norm (by simpa [L] using hb.ne') hn,
      euler_log_norm (by simpa [R] using hb.ne') hn, Finset.sum_sub_distrib]
    change _ = _
    dsimp [L, R]
    ring
  have haux : (∑ k ∈ Finset.range (n + 1), (Real.log ‖R + k‖ - Real.log ‖L + k‖)) ≤
      (2 * u) * (Real.log ((n : ℝ) + K) - Real.log b + Real.pi / b) := by
    have hab : a - u ≤ a + u := by linarith
    let f (k : ℕ) (v : ℝ) := (v + k) / ((v + k) ^ 2 + b ^ 2)
    have hf (k : ℕ) : Continuous (f k) :=
      (by fun_prop : Continuous fun v : ℝ => v + k).div
        (by fun_prop) (fun v => by positivity)
    simp_rw [L, R, lognorm_secant hb]
    change (∑ k ∈ Finset.range (n + 1), ∫ v in a - u..a + u, f k v) ≤ _
    rw [← intervalIntegral.integral_finsetSum (fun k _ => (hf k).intervalIntegrable (a - u) (a + u))]
    have hi : IntervalIntegrable (fun v => ∑ k ∈ Finset.range (n + 1), f k v) volume (a-u) (a+u) := by
      have he : (fun v => ∑ k ∈ Finset.range (n + 1), f k v) = ∑ k ∈ Finset.range (n + 1), f k := by
        funext v
        rw [Finset.sum_apply]
      rw [he]
      exact IntervalIntegrable.sum _ (fun k _ => (hf k).intervalIntegrable _ _)
    have hh := intervalIntegral.integral_mono_on (μ := volume) hab hi
      (intervalIntegrable_const (c := Real.log ((n : ℝ) + K) - Real.log b + Real.pi / b))
      (fun v hv => by
        have hvb : |v + (n + 1 : ℕ)| ≤ (n : ℝ) + 1 + |a| + u := by
          have hv' : |v| ≤ |a| + u := by
            rw [abs_le]
            constructor <;> linarith [hv.1, hv.2, le_abs_self a, neg_abs_le a]
          exact (abs_add_le _ _).trans (by
            rw [abs_of_nonneg (by positivity : 0 ≤ ((n+1 : ℕ) : ℝ))]
            push_cast
            linarith)
        have hsq : (v + (n + 1 : ℕ)) ^ 2 + b ^ 2 ≤ ((n : ℝ) + K) ^ 2 := by
          have hcore := pow_le_pow_left₀ (abs_nonneg _) hvb 2
          rw [sq_abs] at hcore
          dsimp [K]
          nlinarith only [hcore, mul_nonneg hb.le (show 0 ≤ (n : ℝ) + 1 + |a| + u by positivity)]
        have hlog₁ := Real.log_le_log (show 0 < (v + (n + 1 : ℕ)) ^ 2 + b ^ 2 by positivity) hsq
        have hlog₂ := Real.log_le_log (sq_pos_of_pos hb) (show b ^ 2 ≤ v ^ 2 + b ^ 2 by nlinarith [sq_nonneg v])
        rw [Real.log_pow] at hlog₁ hlog₂
        norm_num only [Nat.cast_ofNat] at hlog₁ hlog₂
        have hquad := rational_log_quadrature hb v (n + 1)
        change (∑ k ∈ Finset.range (n + 1), f k v) ≤ _
        dsimp [f]
        linarith only [hquad, hlog₁, hlog₂])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hh
    have hEq : a + u - (a - u) = 2 * u := by ring
    rw [hEq] at hh
    exact hh
  rw [hnorm]
  dsimp [U]
  rw [Real.log_div (by positivity : (n : ℝ) + K ≠ 0) hn₀.ne']
  linarith only [haux]

theorem gamma_ratio_bound {a u b : ℝ} (hu : 0 ≤ u) (hb : 0 < b) :
    ‖Gamma (⟨a - u, b⟩ : ℂ) / Gamma (⟨a + u, b⟩ : ℂ)‖ ≤
      b ^ (-2 * u) * Real.exp (2 * u * (Real.pi / b)) := by
  have hnz (v : ℝ) : Gamma (⟨v, b⟩ : ℂ) ≠ 0 := by
    apply Gamma_ne_zero
    intro n h
    have hh := congrArg Complex.im h
    simp at hh
    linarith
  rw [norm_div]
  apply (Real.log_le_log_iff (by positivity [norm_pos_iff.mpr (hnz (a - u)), norm_pos_iff.mpr (hnz (a + u))])
      (by positivity)).mp
  rw [Real.log_div (norm_ne_zero_iff.mpr (hnz (a - u))) (norm_ne_zero_iff.mpr (hnz (a + u))),
    Real.log_mul (Real.rpow_pos_of_pos hb _).ne' (Real.exp_pos _).ne', Real.log_rpow hb, Real.log_exp]
  exact log_gamma_ratio_bound hu hb

end CubicGamma
end

section
open Complex MeasureTheory Set

namespace CubicGaussian

theorem shifted_gaussian {X : ℝ} (hX : 0 < X) (C q : ℝ) :
    (∫ u : ℝ, Complex.exp ((((C : ℂ) + I * u) ^ 2) / X + ((C : ℂ) + I * u) * q)) =
      (Real.sqrt (Real.pi * X) : ℂ) * Complex.exp ((-X * q ^ 2 / 4 : ℝ) : ℂ) := by
  let b : ℂ := -1 / (X : ℂ)
  let c : ℂ := I * (2 * C / X + q)
  let d : ℂ := (C : ℂ) ^ 2 / X + C * q
  have hX₀ : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hbr : b.re < 0 := by
    change ((-1 / (X : ℂ)) : ℂ).re < 0
    rw [div_ofReal_re]
    exact div_neg_of_neg_of_pos (by norm_num) hX
  have he (u : ℝ) : (((C : ℂ) + I * u) ^ 2) / X + ((C : ℂ) + I * u) * q =
      b * (u : ℂ) ^ 2 + c * u + d := by
    dsimp [b, c, d]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [he]
  rw [integral_cexp_quadratic hbr c d]
  have hfac : (Real.pi : ℂ) / -b = (Real.pi * X : ℝ) := by
    dsimp [b]
    push_cast
    field_simp
  have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  have hcast := Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi * X) (1 / 2 : ℝ)
  rw [hhalf, ← Real.sqrt_eq_rpow] at hcast
  rw [hfac, ← hcast]
  have hd : d - c ^ 2 / (4 * b) = ((-X * q ^ 2 / 4 : ℝ) : ℂ) := by
    dsimp [b, c, d]
    push_cast
    have hI : I ^ 2 = -1 := I_sq
    field_simp
    ring_nf
    rw [hI]
    ring
  rw [hd]

theorem gaussian_perron {X C : ℝ} (hX : 0 < X) (hC : 0 < C) (q : ℝ) :
    (∫ u : ℝ, Complex.exp ((((C : ℂ) + I * u) ^ 2) / X + ((C : ℂ) + I * u) * q) /
      ((C : ℂ) + I * u)) =
    (Real.sqrt (Real.pi * X) : ℂ) *
      (∫ v : ℝ in Ioi 0, Complex.exp ((-X * (q - v) ^ 2 / 4 : ℝ) : ℂ)) := by
  let w (u : ℝ) : ℂ := C + I * u
  let g (u v : ℝ) := Complex.exp (w u ^ 2 / X + w u * q) * Complex.exp (-w u * v)
  let ν := volume.restrict (Ioi (0 : ℝ))
  let k := Real.exp (C ^ 2 / X + C * q)
  let G (u v : ℝ) := k * Real.exp (-u ^ 2 / X) * Real.exp (-C * v)
  have hw (u : ℝ) : (w u).re = C := by simp [w, mul_re]
  have hwim (u : ℝ) : (w u).im = u := by simp [w, mul_im]
  have hn (u v : ℝ) : ‖g u v‖ = G u v := by
    dsimp only [g]
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.add_re, Complex.div_ofReal_re]
    have he : ((w u)^2).re = C^2 - u^2 := by simp [pow_two, mul_re, hw, hwim]
    rw [he]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_re, hw]
    dsimp [G, k]
    simp_rw [← Real.exp_add]
    congr 1
    ring
  have hG₁ : Integrable (fun u : ℝ => k * Real.exp (-u ^ 2 / X)) := by
    have hh := (integrable_exp_neg_mul_sq (b := X⁻¹) (inv_pos.mpr hX)).const_mul k
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hh
  have hG₂ : Integrable (fun v : ℝ => Real.exp (-C * v)) ν :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hC) 0
  have hg : Integrable (Function.uncurry g) (volume.prod ν) := by
    have hmaj := hG₁.mul_prod hG₂
    apply hmaj.mono'
    · exact (by unfold Function.uncurry g w; fun_prop : Continuous (Function.uncurry g)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun p => (hn p.1 p.2).le
  have hLap (u : ℝ) : (∫ v : ℝ in Ioi 0, Complex.exp (-w u * v)) = (w u)⁻¹ := by
    have hwu : (-w u).re < 0 := by simpa [hw] using hC
    have he := integral_exp_mul_complex_Ioi hwu 0
    simpa [one_div] using he
  change (∫ u : ℝ, Complex.exp (w u ^ 2 / X + w u * q) / w u) = _
  calc
    _ = ∫ u : ℝ, ∫ v : ℝ, g u v ∂ν := by
      apply integral_congr_ae
      filter_upwards with u
      dsimp [g, ν]
      rw [MeasureTheory.integral_const_mul, hLap, div_eq_mul_inv]
    _ = ∫ v : ℝ, (∫ u : ℝ, g u v) ∂ν := integral_integral_swap hg
    _ = _ := by
      have hen (u v : ℝ) : g u v = Complex.exp (w u ^ 2 / X + w u * (q - v)) := by
        dsimp [g]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hshift (v : ℝ) : (∫ u : ℝ, g u v) =
          (Real.sqrt (Real.pi * X) : ℂ) * Complex.exp ((-X * (q - v) ^ 2 / 4 : ℝ) : ℂ) := by
        simp_rw [hen]
        simpa only [Complex.ofReal_sub, w] using shifted_gaussian hX C (q - v)
      simp_rw [hshift]
      rw [MeasureTheory.integral_const_mul]

theorem smoothing_error {a : ℝ} (ha : 0 < a) (q : ℝ) :
    |Real.sqrt (a / Real.pi) * (∫ v : ℝ in Ioi 0, Real.exp (-a * (q - v) ^ 2)) -
      (if 0 ≤ q then 1 else 0)| ≤ Real.exp (-a * q ^ 2) / 2 := by
  let f (q v : ℝ) := Real.exp (-a * (q - v) ^ 2)
  let c := Real.sqrt (a / Real.pi)
  let G (q : ℝ) := c * ∫ v : ℝ in Ioi 0, f q v
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hf (q : ℝ) : Integrable (f q) := by
    let e := Real.exp (a * q ^ 2)
    have hi := (integrable_exp_neg_mul_sq (b := a / 2) (by positivity)).const_mul e
    apply hi.mono' (by dsimp [f]; fun_prop)
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    dsimp [f, e]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg ha.le (sq_nonneg (v - 2*q))]
  have hpos (q : ℝ) : 0 ≤ G q := by
    apply mul_nonneg hc
    exact MeasureTheory.integral_nonneg (fun _ => Real.exp_nonneg _)
  have hnorm : c * Real.sqrt (Real.pi / a) = 1 := by
    dsimp [c]
    rw [← Real.sqrt_mul (by positivity : 0 ≤ a / Real.pi)]
    have he : (a / Real.pi) * (Real.pi / a) = 1 := by
      rw [div_mul_div_comm, mul_comm Real.pi a, div_self (mul_ne_zero ha.ne' Real.pi_pos.ne')]
    rw [he, Real.sqrt_one]
  have htot (q : ℝ) : G q + G (-q) = 1 := by
    have hcI : (∫ v : ℝ in Iic 0, f q v) = ∫ v : ℝ in Ioi 0, f (-q) v := by
      have he := integral_comp_neg_Ioi (0 : ℝ) (f q)
      rw [neg_zero] at he
      rw [← he]
      apply integral_congr_ae
      filter_upwards with v
      dsimp [f]
      congr 1
      ring
    have hfull (q : ℝ) : (∫ v : ℝ, f q v) = Real.sqrt (Real.pi / a) := by
      have he (v : ℝ) : f q v = Real.exp (-a * (v + (-q)) ^ 2) := by
        dsimp [f]
        congr 1
        ring
      simp_rw [he]
      rw [integral_add_right_eq_self (fun v : ℝ => Real.exp (-a * v ^ 2)) (-q)]
      exact integral_gaussian a
    change c * (∫ v : ℝ in Ioi 0, f q v) + c * (∫ v : ℝ in Ioi 0, f (-q) v) = 1
    rw [← hcI, ← mul_add, ← compl_Ioi, integral_add_compl measurableSet_Ioi (hf q), hfull, hnorm]
  have hneg (q : ℝ) (hq : q ≤ 0) : G q ≤ Real.exp (-a * q ^ 2) / 2 := by
    have hg : (∫ v : ℝ in Ioi 0, f q v) ≤ ∫ v : ℝ in Ioi 0, Real.exp (-a * q ^ 2) * f 0 v := by
      apply setIntegral_mono_on (hf q).integrableOn ((hf 0).const_mul _).integrableOn measurableSet_Ioi
      intro v hv
      have hv₀ : 0 ≤ v := hv.le
      dsimp [f]
      rw [zero_sub, neg_sq, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonpos_of_nonneg_of_nonpos ha.le (mul_nonpos_of_nonpos_of_nonneg hq hv₀)])
    have hf0 (v : ℝ) : f 0 v = Real.exp (-a * v^2) := by simp [f]
    simp_rw [hf0] at hg
    rw [MeasureTheory.integral_const_mul, integral_gaussian_Ioi] at hg
    calc
      G q ≤ c * (Real.exp (-a * q ^ 2) * (Real.sqrt (Real.pi / a) / 2)) := mul_le_mul_of_nonneg_left hg hc
      _ = _ := by
        calc
          _ = Real.exp (-a * q ^ 2) * (c * Real.sqrt (Real.pi / a)) / 2 := by ring
          _ = _ := by rw [hnorm, mul_one]
  change |G q - (if 0 ≤ q then 1 else 0)| ≤ _
  by_cases hq : 0 ≤ q
  · rw [if_pos hq]
    have hh : G q - 1 = -G (-q) := by linarith only [htot q]
    rw [hh, abs_neg, abs_of_nonneg (hpos (-q))]
    simpa only [neg_sq] using hneg (-q) (neg_nonpos.mpr hq)
  · rw [if_neg hq, sub_zero, abs_of_nonneg (hpos q)]
    exact hneg q (le_of_not_ge hq)

end CubicGaussian
end

section
open Set MeasureTheory Topology Filter Metric

namespace CubicParameterIntegral

theorem differentiableOn_interval {V : Set ℂ} (hV : IsOpen V) {a b : ℝ} (hab : a ≤ b)
    {f d : ℂ → ℝ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (V ×ˢ Icc a b))
    (hd : ContinuousOn (Function.uncurry d) (V ×ˢ Icc a b))
    (hderiv : ∀ z ∈ V, ∀ u ∈ Icc a b, HasDerivAt (fun z => f z u) (d z u) z) :
    DifferentiableOn ℂ (fun z => ∫ u in a..b, f z u) V := by
  intro z hz
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV z hz
  let K := closedBall z (r / 2) ×ˢ Icc a b
  have hK : K ⊆ V ×ˢ Icc a b := by
    intro p hp
    exact ⟨hrV ((closedBall_subset_ball (by linarith : r / 2 < r)) hp.1), hp.2⟩
  have hcp : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcp.exists_bound_of_continuousOn (hd.mono hK)
  let μ := volume.restrict (Ioc a b)
  have hu : ∀ᵐ u ∂μ, u ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
  have hcontf (z : ℂ) (hz : z ∈ V) : ContinuousOn (f z) (Icc a b) := by
    have hk : ContinuousOn (fun u : ℝ => (z, u)) (Icc a b) := by fun_prop
    exact hf.comp hk (fun _ hu => ⟨hz, hu⟩)
  have hcontd (z : ℂ) (hz : z ∈ V) : ContinuousOn (d z) (Icc a b) := by
    have hk : ContinuousOn (fun u : ℝ => (z, u)) (Icc a b) := by fun_prop
    exact hd.comp hk (fun _ hu => ⟨hz, hu⟩)
  have hmeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (f w) μ :=
    (show ∀ᶠ w in 𝓝 z, w ∈ V from hV.mem_nhds hz).mono fun z hz =>
      ((hcontf z hz).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hi : Integrable (f z) μ := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le hab] using hcontf z hz
  have hdm : AEStronglyMeasurable (d z) μ :=
    ((hcontd z hz).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ u ∂μ, ∀ w ∈ closedBall z (r / 2), ‖d w u‖ ≤ (fun _ : ℝ => M) u :=
    hu.mono fun u hu w hw => hM (w, u) ⟨hw, Ioc_subset_Icc_self hu⟩
  have hdiff : ∀ᵐ u ∂μ, ∀ w ∈ closedBall z (r / 2), HasDerivAt (f · u) (d w u) w :=
    hu.mono fun u hu w hw => hderiv w (hK (show (w,u) ∈ K from ⟨hw, Ioc_subset_Icc_self hu⟩)).1
      u (Ioc_subset_Icc_self hu)
  have hmi : Integrable (fun _ : ℝ => M) μ := integrableOn_const (measure_Ioc_lt_top (a := a) (b := b)).ne
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (closedBall_mem_nhds z (by linarith : 0 < r / 2))
    hmeas hi hdm hbound hmi hdiff
  simpa only [intervalIntegral.integral_of_le hab, μ] using hh.2.differentiableAt.differentiableWithinAt

end CubicParameterIntegral
end

section
open Complex Set MeasureTheory

namespace CubicPerronAnalytic







theorem perronIntegral_holomorphic {X C R : ℝ} (hC : 0 < C) (hR : 0 ≤ R) :
    DifferentiableOn ℂ ((fun (X C R : ℝ) (z : ℂ) => (((∫ u : ℝ in -R..R, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (C + I * u)) / (2 * Real.pi)) : ℂ)) X C R) {z : ℂ | 0 < z.re ∧ z.im < C - 1 / 2} := by
  let V := {z : ℂ | 0 < z.re ∧ z.im < C - 1 / 2}
  let E := V ×ˢ Icc (-R) R
  let S := {s : ℂ | 1 < s.re}
  let p0 : ℂ := ((2 * Real.pi : ℝ) : ℂ)
  let w (u : ℝ) : ℂ := C + I * u
  let Xz (z : ℂ) : ℂ := z / p0
  let Z (p : ℂ × ℝ) := (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) p.1 + w p.2
  let A (z : ℂ) (u : ℝ) := riemannZeta (Z (z,u))
  let B (z : ℂ) (u : ℝ) := Complex.exp (w u * Complex.log (Xz z))
  let P (u : ℝ) := Complex.exp ((w u)^2 / X) / w u
  let f (z : ℂ) (u : ℝ) := A z u ^ 2 * B z u * P u
  let d (z : ℂ) (u : ℝ) :=
    ((2 * A z u * (deriv riemannZeta (Z (z,u)) * I)) * B z u +
      A z u ^ 2 * (B z u * (w u * ((Xz z)⁻¹ * p0⁻¹)))) * P u
  have hV : IsOpen V :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_im continuous_const)
  have hS : IsOpen S := isOpen_lt continuous_const continuous_re
  have hp : 0 < 2 * Real.pi := by positivity
  have hw (u : ℝ) : w u ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp [w, Complex.mul_re] at hr
    linarith
  have hXZ (z : ℂ) (hz : z ∈ V) : 0 < (Xz z).re := by
    change 0 < (z / ((2 * Real.pi : ℝ) : ℂ)).re
    rw [Complex.div_ofReal_re]
    exact div_pos hz.1 hp
  have hLog (z : ℂ) (hz : z ∈ V) : Xz z ∈ Complex.slitPlane := Or.inl (hXZ z hz)
  have hXne (z : ℂ) (hz : z ∈ V) : Xz z ≠ 0 := by
    intro he
    have hp := hXZ z hz
    rw [he, Complex.zero_re] at hp
    exact (lt_irrefl _ hp)
  have hmap (p : ℂ × ℝ) (hp' : p ∈ E) : Z p ∈ S := by
    have hz := hp'.1.2
    change 1 < ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) p.1 + (C + I * p.2)).re
    simp [ Complex.mul_re]
    linarith
  have hZd : DifferentiableOn ℂ riemannZeta S := by
    intro z hz
    have hne : z ≠ 1 := by
      intro he
      have hp : 1 < z.re := hz
      rw [he, Complex.one_re] at hp
      exact lt_irrefl _ hp
    exact (differentiableAt_riemannZeta hne).differentiableWithinAt
  have hZc : Continuous Z := by dsimp [Z, w]; fun_prop
  have hZderiv : ContinuousOn (deriv riemannZeta) S := (hZd.analyticOnNhd hS).deriv.continuousOn
  have hAc : ContinuousOn (Function.uncurry A) E := hZd.continuousOn.comp hZc.continuousOn hmap
  have hZdc : ContinuousOn (fun p : ℂ × ℝ => deriv riemannZeta (Z p)) E :=
    hZderiv.comp hZc.continuousOn hmap
  have hwc : Continuous w := by dsimp [w]; fun_prop
  have hxc : Continuous fun p : ℂ × ℝ => Xz p.1 := by dsimp [Xz]; fun_prop
  have hXinv : ContinuousOn (fun p : ℂ × ℝ => (Xz p.1)⁻¹) E :=
    hxc.continuousOn.inv₀ (fun p hp => hXne p.1 hp.1)
  have hP : Continuous P := by
    unfold P
    exact (by fun_prop : Continuous fun u : ℝ => Complex.exp ((w u)^2 / X)).div hwc hw
  have hPc : ContinuousOn (fun p : ℂ × ℝ => P p.2) E := (hP.comp continuous_snd).continuousOn
  have hLogc : ContinuousOn Complex.log Complex.slitPlane := fun z hz =>
    (Complex.differentiableAt_log hz).continuousAt.continuousWithinAt
  have hLc : ContinuousOn (fun p : ℂ × ℝ => Complex.log (Xz p.1)) E :=
    hLogc.comp hxc.continuousOn fun p hp => hLog p.1 hp.1
  have hwc' : ContinuousOn (fun p : ℂ × ℝ => w p.2) E := (hwc.comp continuous_snd).continuousOn
  have hBc : ContinuousOn (Function.uncurry B) E := Complex.continuous_exp.comp_continuousOn (hwc'.mul hLc)
  have hfc : ContinuousOn (Function.uncurry f) E := ((hAc.pow 2).mul hBc).mul hPc
  have hdc : ContinuousOn (Function.uncurry d) E :=
    ((((continuousOn_const.mul hAc).mul (hZdc.mul continuousOn_const)).mul hBc).add
      ((hAc.pow 2).mul (hBc.mul (hwc'.mul (hXinv.mul continuousOn_const))))).mul hPc
  have hdiff (z : ℂ) (hz : z ∈ V) (u : ℝ) (hu : u ∈ Icc (-R) R) :
      HasDerivAt (f · u) (d z u) z := by
    have hSn : 1 < (Z (z,u)).re := hmap (z,u) ⟨hz,hu⟩
    have hne : Z (z,u) ≠ 1 := by
      intro he
      rw [he, Complex.one_re] at hSn
      exact lt_irrefl _ hSn
    have hZ : HasDerivAt (fun z => Z (z,u)) I z := by
      simpa [Z, id] using (((hasDerivAt_id z).const_mul I).const_add (1 / 2 : ℂ)).add_const (w u)
    have hAd : HasDerivAt (A · u) (deriv riemannZeta (Z (z,u)) * I) z :=
      (differentiableAt_riemannZeta hne).hasDerivAt.comp z hZ
    have hxd : HasDerivAt Xz p0⁻¹ z := by simpa [Xz, id, one_div] using (hasDerivAt_id z).div_const p0
    have hLd := (Complex.hasDerivAt_log (hLog z hz)).comp z hxd
    have hBd : HasDerivAt (B · u) (B z u * (w u * ((Xz z)⁻¹ * p0⁻¹))) z :=
      (hLd.const_mul (w u)).cexp
    simpa [d, f, pow_one, Nat.cast_ofNat] using (((hAd.pow 2).mul hBd).mul_const (P u))
  exact (CubicParameterIntegral.differentiableOn_interval hV (by linarith : -R ≤ R) hfc hdc hdiff).div_const _

end CubicPerronAnalytic
end

section
open Complex MeasureTheory Set
open scoped Interval

namespace CubicPerronShift

theorem vertical_integrals_difference {F : ℂ → ℂ} {a b yl yu : ℝ}
    (hab : a ≤ b) (hy : yl ≤ yu) (hF : DifferentiableOn ℂ F (Icc a b ×ℂ Icc yl yu)) :
    ‖(∫ y : ℝ in yl..yu, F (b + y * I)) - (∫ y : ℝ in yl..yu, F (a + y * I))‖ ≤
      (∫ x : ℝ in a..b, ‖F (x + yl * I)‖) + (∫ x : ℝ in a..b, ‖F (x + yu * I)‖) := by
  let z : ℂ := ⟨a, yl⟩
  let w : ℂ := ⟨b, yu⟩
  have hbox : DifferentiableOn ℂ F (uIcc z.re w.re ×ℂ uIcc z.im w.im) := by
    simpa [z, w, uIcc_of_le hab, uIcc_of_le hy] using hF
  have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w hbox
  let L := ∫ y : ℝ in yl..yu, F (a + y * I)
  let R := ∫ y : ℝ in yl..yu, F (b + y * I)
  let Lo := ∫ x : ℝ in a..b, F (x + yl * I)
  let Hi := ∫ x : ℝ in a..b, F (x + yu * I)
  have hbal : Lo - Hi + I • R - I • L = 0 := by simpa [z, w, L, R, Lo, Hi] using hh
  have hmove : I • (R - L) = Hi - Lo := by
    rw [smul_sub]
    calc
      I • R - I • L = (Lo - Hi + I • R - I • L) + (Hi - Lo) := by abel
      _ = _ := by rw [hbal, zero_add]
  calc
    ‖R - L‖ = ‖I • (R - L)‖ := by simp [norm_smul]
    _ = ‖Hi - Lo‖ := congrArg norm hmove
    _ ≤ ‖Hi‖ + ‖Lo‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [add_comm]
      exact add_le_add (intervalIntegral.norm_integral_le_integral_norm hab)
        (intervalIntegral.norm_integral_le_integral_norm hab)

theorem perronWeight_holomorphic {X a b R : ℝ} {z : ℂ} (ha : 0 < a) (ht : R < z.re) :
    DifferentiableOn ℂ ((fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z) (Icc a b ×ℂ Icc (-R) R) := by
  intro w hw
  have hw₁ : 0 < w.re := ha.trans_le hw.1.1
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h, zero_re] at hw₁
    exact (lt_irrefl _ hw₁)
  have hne : (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w ≠ 1 := by
    intro h
    have hi := congrArg Complex.im h
    have hwim : -R ≤ w.im := hw.2.1
    simp [ Complex.mul_im, div_im] at hi
    linarith
  have hZ : DifferentiableAt ℂ (fun w => riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w)) w :=
    (differentiableAt_riemannZeta hne).comp (x := w) (by fun_prop)
  have hG : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w^2 / X) / w) w :=
    (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w^2 / X)) w).div differentiableAt_id hw₀
  exact (((hZ.pow 2).mul (by fun_prop)).mul hG).differentiableWithinAt

end CubicPerronShift
end

section
open Complex
open scoped ComplexConjugate

namespace CubicPerronPhase

theorem gamma_ratio_deformed {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    let s : ℂ := ⟨1 / 2 - y, t⟩
    ‖Gammaℝ s / Gammaℝ (1-s)‖ ≤
      (t / (2 * Real.pi)) ^ (-y) * Real.exp (2 * Real.pi * y / t) := by
  let s : ℂ := ⟨1 / 2 - y, t⟩
  let L : ℂ := ⟨1 / 4 - y / 2, t / 2⟩
  let R : ℂ := ⟨1 / 4 + y / 2, t / 2⟩
  let a : ℝ := -(1 / 2 - y) / 2
  let b : ℝ := -(1 / 2 + y) / 2
  have hL : s / 2 = L := by
    apply Complex.ext <;> simp [s, L] <;> ring
  have hR : (1-s) / 2 = conj R := by
    apply Complex.ext <;> simp [s, R] <;> ring
  have ha : (-s / 2).re = a := by simp [a, s]
  have hb : (-(1-s) / 2).re = b := by simp [b, s] <;> ring
  have hp : a - b = y := by dsimp [a, b]; ring
  have hΓ : ‖Gamma L‖ / ‖Gamma R‖ ≤ (t / 2) ^ (-y) * Real.exp (2 * Real.pi * y / t) := by
    have h := CubicGamma.gamma_ratio_bound (a := 1 / 4) (u := y / 2) (b := t / 2)
      (by positivity) (by positivity)
    have h1 : -2 * (y / 2) = -y := by ring
    have h2 : 2 * (y / 2) * (Real.pi / (t / 2)) = 2 * Real.pi * y / t := by ring
    rw [norm_div, h1, h2] at h
    exact h
  have hx : (Real.pi : ℝ) > 0 := Real.pi_pos
  change ‖Gammaℝ s / Gammaℝ (1-s)‖ ≤ _
  simp only [Gammaℝ, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    ha, hb, hL, hR, Complex.Gamma_conj, Complex.norm_conj]
  calc
    Real.pi ^ a * ‖Gamma L‖ / (Real.pi ^ b * ‖Gamma R‖) =
        (Real.pi ^ a / Real.pi ^ b) * (‖Gamma L‖ / ‖Gamma R‖) := by rw [div_mul_div_comm]
    _ = Real.pi ^ y * (‖Gamma L‖ / ‖Gamma R‖) := by rw [← Real.rpow_sub hx, hp]
    _ ≤ Real.pi ^ y * ((t / 2) ^ (-y) * Real.exp (2 * Real.pi * y / t)) := by gcongr
    _ = (t / (2 * Real.pi)) ^ (-y) * Real.exp (2 * Real.pi * y / t) := by
      rw [show t / (2 * Real.pi) = (t / 2) / Real.pi by ring,
        Real.div_rpow (by positivity : 0 ≤ t / 2) hx.le,
        Real.rpow_neg hx.le, div_inv_eq_mul]
      ring

theorem complex_norm_at_height {t y : ℝ} (ht : 0 < t) :
    ‖(⟨t,y⟩ : ℂ) / (2 * Real.pi : ℝ)‖ = (t / (2 * Real.pi)) * Real.sqrt (1 + (y/t)^2) := by
  have ht₀ : t ≠ 0 := ht.ne'
  have hπ : 0 < 2 * Real.pi := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
  have hnorm : ‖(⟨t,y⟩ : ℂ)‖ = t * Real.sqrt (1 + (y/t)^2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (t*t + y*y) = _
    have he : t*t + y*y = t^2 * (1 + (y/t)^2) := by field_simp
    rw [he, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  rw [hnorm]
  ring

theorem arctan_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  let f (z : ℝ) := z - Real.arctan z
  have hd (z : ℝ) : HasDerivAt f (1 - (1 + z ^ 2)⁻¹) z := by
    simpa [f, Pi.sub_def, id, one_div] using (hasDerivAt_id z).sub (Real.hasDerivAt_arctan z)
  have hm := monotone_of_deriv_nonneg (fun z => (hd z).differentiableAt) (fun z => by
    rw [(hd z).deriv]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg z])))
  have h := hm hx
  simpa [f, Real.arctan_zero] using h

theorem arg_le_ratio {z : ℂ} (hre : 0 < z.re) (him : 0 ≤ z.im) :
    0 ≤ z.arg ∧ z.arg ≤ z.im / z.re := by
  have h₁ := Complex.arg_nonneg_iff.mpr him
  have h₂ := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have ha := Real.arctan_tan (show -(Real.pi/2) < z.arg by linarith [Real.pi_pos]) h₂
  rw [Complex.tan_arg] at ha
  exact ⟨h₁, ha ▸ arctan_le_of_nonneg (div_nonneg him hre.le)⟩

theorem gaussian_weight_deformed {X t y r u : ℝ}
    (hX : 1 ≤ X) (ht : X ≤ t) (htX : t ≤ 2 * X)
    (hy : 0 ≤ y) (hyX : y ≤ Real.sqrt X) (hr : 0 < r) (hyr : y ≤ r)
    (hrX : r ≤ Real.sqrt X + 1) :
    let s : ℂ := ⟨1 / 2 - y, t⟩
    let x : ℂ := (⟨t,y⟩ : ℂ) / ((2 * Real.pi : ℝ) : ℂ)
    let w : ℂ := ⟨r,u⟩
    ‖(Gammaℝ s / Gammaℝ (1-s)) * Complex.exp (w ^ 2 / X + w * Complex.log x) / w‖ ≤
      2 * Real.exp (2 * Real.pi + 6 + (r-y) * Real.log X - u^2 / (2*X)) / (r + |u|) := by
  let H := Real.sqrt X
  let s : ℂ := ⟨1 / 2 - y, t⟩
  let x : ℂ := (⟨t,y⟩ : ℂ) / ((2 * Real.pi : ℝ) : ℂ)
  let w : ℂ := ⟨r,u⟩
  let m := t / (2 * Real.pi)
  let Q := Gammaℝ s / Gammaℝ (1-s)
  have hX₀ : 0 < X := by linarith
  have ht₀ : 0 < t := hX₀.trans_le ht
  have hH : 0 < H := Real.sqrt_pos_of_pos hX₀
  have hH₁ : 1 ≤ H := Real.one_le_sqrt.mpr hX
  have hH₂ : H ^ 2 = X := Real.sq_sqrt hX₀.le
  have hHX : H ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hX)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hm : 0 < m := div_pos ht₀ hπ
  have hmX : m ≤ X := (div_le_iff₀ hπ).mpr (by nlinarith [Real.pi_gt_three])
  have hQ := gamma_ratio_deformed ht₀ hy
  change ‖Q‖ ≤ m ^ (-y) * Real.exp (2 * Real.pi * y / t) at hQ
  have hxre : x.re = m := by dsimp [x, m]; rw [Complex.div_ofReal_re]
  have hxim : x.im = y / (2 * Real.pi) := by dsimp [x]; rw [Complex.div_ofReal_im]
  have ha := arg_le_ratio (show 0 < x.re from hxre ▸ hm) (by rw [hxim]; positivity)
  rw [hxre, hxim, show y / (2 * Real.pi) / m = y / t by dsimp [m]; field_simp] at ha
  have hratio : y / t ≤ H⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_right hyX hH.le
    rw [← pow_two, hH₂] at h1
    have h2 : y * H ≤ t := h1.trans ht
    apply (div_le_iff₀ ht₀).mpr
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hH).2 h2
  have hratio₂ : (y / t)^2 ≤ X⁻¹ := by
    have h := pow_le_pow_left₀ (div_nonneg hy ht₀.le) hratio 2
    rw [inv_pow, hH₂] at h
    exact h
  have hLog : Real.log ‖x‖ = Real.log m + Real.log (1 + (y/t)^2) / 2 := by
    change Real.log ‖(⟨t,y⟩ : ℂ) / ((2 * Real.pi : ℝ) : ℂ)‖ = _
    rw [complex_norm_at_height ht₀, Real.log_mul hm.ne' (by positivity : Real.sqrt (1+(y/t)^2) ≠ 0),
      Real.log_sqrt (by positivity)]
  have hgeom : r * Real.log ‖x‖ - y * Real.log m ≤ (r - y) * Real.log X + 1 := by
    have hlog₁ := Real.log_le_sub_one_of_pos (show 0 < 1 + (y/t)^2 by positivity)
    have hlog₂ := Real.log_le_log hm hmX
    have hb := mul_le_mul_of_nonneg_left hlog₂ (sub_nonneg.mpr hyr)
    have h1 : r ≤ 2 * X := by linarith
    have h2 := mul_le_mul h1 hratio₂ (sq_nonneg _) (by positivity : 0 ≤ 2 * X)
    rw [mul_inv_cancel_right₀ hX₀.ne' 2] at h2
    have h3 := mul_le_mul_of_nonneg_left hlog₁ hr.le
    rw [hLog]
    nlinarith only [hb, h2, h3, mul_one r]
  have hreal : (w ^ 2 / X + w * Complex.log x).re = (r ^ 2 - u ^ 2) / X +
      r * Real.log ‖x‖ - u * x.arg := by
    rw [Complex.add_re, Complex.div_ofReal_re, Complex.mul_re, Complex.log_re, Complex.log_im]
    dsimp [w]
    rw [pow_two, Complex.mul_re]
    ring
  have hrr : r ^ 2 / X ≤ 4 := by
    have hrH : r ≤ 2 * H := by linarith
    have h := pow_le_pow_left₀ hr.le hrH 2
    have hEq : (2 * H)^2 = 4 * X := by nlinarith only [hH₂]
    exact (div_le_iff₀ hX₀).2 (h.trans_eq hEq)
  have hyqt : 2 * Real.pi * y / t ≤ 2 * Real.pi := by
    apply (div_le_iff₀ ht₀).2
    exact mul_le_mul_of_nonneg_left (hyX.trans (hHX.trans ht)) hπ.le
  have huA : -(u * x.arg) ≤ |u| / H := calc
    -(u * x.arg) ≤ |u| * x.arg := by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) ha.1
    _ ≤ |u| * H⁻¹ := mul_le_mul_of_nonneg_left (ha.2.trans hratio) (abs_nonneg _)
    _ = _ := (div_eq_mul_inv _ _).symm
  have hquad : -u ^ 2 / X + |u| / H ≤ -u ^ 2 / (2 * X) + 1 / 2 := by
    have hsq : (|u| / H)^2 = u^2 / X := by rw [div_pow, sq_abs, hH₂]
    have hb : 0 ≤ (|u| / H)^2 - 2 * (|u| / H) + 1 := by nlinarith only [sq_nonneg (|u| / H - 1)]
    rw [hsq] at hb
    simp only [neg_div]
    rw [show u^2 / (2*X) = u^2 / X / 2 by ring]
    linarith only [hb]
  have hE : -y * Real.log m + 2 * Real.pi * y / t + (w ^ 2 / X + w * Complex.log x).re ≤
      2 * Real.pi + 6 + (r-y) * Real.log X - u^2 / (2*X) := by
    rw [hreal, sub_div]
    simp only [neg_div] at hquad ⊢
    nlinarith only [hgeom, hrr, hyqt, huA, hquad]
  have hw : 0 < ‖w‖ := by
    have h := Complex.abs_re_le_norm w
    change |r| ≤ ‖w‖ at h
    rw [abs_of_pos hr] at h
    exact hr.trans_le h
  have hwlen : r + |u| ≤ 2 * ‖w‖ := by
    have h₁ := Complex.abs_re_le_norm w
    have h₂ := Complex.abs_im_le_norm w
    change |r| ≤ ‖w‖ at h₁
    change |u| ≤ ‖w‖ at h₂
    rw [abs_of_pos hr] at h₁
    linarith
  change ‖Q * Complex.exp (w ^ 2 / X + w * Complex.log x) / w‖ ≤ _
  rw [norm_div, norm_mul, Complex.norm_exp]
  calc
    _ ≤ (m ^ (-y) * Real.exp (2 * Real.pi * y / t) * Real.exp (w ^ 2 / X + w * Complex.log x).re) / ‖w‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hQ (Real.exp_nonneg _)) hw.le
    _ = Real.exp (-y * Real.log m + 2 * Real.pi * y / t + (w ^ 2 / X + w * Complex.log x).re) / ‖w‖ := by
      rw [Real.rpow_def_of_pos hm]; simp [← Real.exp_add, mul_comm, add_comm, add_left_comm]
    _ ≤ Real.exp (2 * Real.pi + 6 + (r-y) * Real.log X - u^2 / (2*X)) / ‖w‖ :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hE) hw.le
    _ ≤ _ := by
      have he : 0 < Real.exp (2 * Real.pi + 6 + (r-y) * Real.log X - u^2 / (2*X)) := Real.exp_pos _
      exact (div_le_div_iff₀ hw (by positivity : 0 < r + |u|)).2 (by nlinarith only [mul_le_mul_of_nonneg_left hwlen he.le])

end CubicPerronPhase
end

section
open Filter

namespace CubicGaussianShells

theorem summable_shell_majorant : Summable (fun k : ℕ =>
    Real.exp (-(k : ℝ)^2 / 4 + ((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)^2) := by
  have hh : Summable (fun k : ℕ => Real.exp (-(k : ℝ))) := by
    simpa [mul_neg_one] using Real.summable_exp_nat_mul_iff.mpr (show (-1 : ℝ) < 0 by norm_num)
  apply hh.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (16 : ℕ)] with k hk
  have hkR : 16 ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow : -(k : ℝ)^2 / 4 + ((k : ℝ) + 1) / 2 + 2*k ≤ -(k : ℝ) := by
    nlinarith only [hkR, sq_nonneg ((k : ℝ)-16)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ Real.exp (-(k : ℝ)^2 / 4 + ((k : ℝ) + 1) / 2) * (Real.exp k)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)]) 2)
        (Real.exp_nonneg _)
    _ = _ := by
      rw [pow_two (Real.exp k), ← Real.exp_add, ← Real.exp_add, ← two_mul]
    _ ≤ _ := Real.exp_le_exp.mpr hpow

/-- Each shell carries a local weighted mass bound. The Gaussian makes their sum finite. -/
theorem sum_of_shell_bounds {w c : ℕ → ℝ} {M : ℝ}
    (hw : ∀ n, 0 ≤ w n) (hc : ∀ n, 0 ≤ c n) (hM : 0 ≤ M)
    (hMass : ∀ k : ℕ, ∀ S : Finset ℕ, (∀ n ∈ S, ⌊c n⌋₊ = k) →
      (∑ n ∈ S, w n) ≤ M * Real.exp (((k : ℝ) + 1)/2) * ((k : ℝ)+1)^2) :
    Summable (fun n => w n * Real.exp (-(c n)^2/4)) ∧
    (∑' n, w n * Real.exp (-(c n)^2/4)) ≤
      M * ∑' k : ℕ, Real.exp (-(k : ℝ)^2 / 4 + ((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)^2 := by
  let W (n : ℕ) := w n * Real.exp (-(c n)^2/4)
  let f (k : ℕ) := Real.exp (-(k : ℝ)^2 / 4 + ((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)^2
  let g (n : ℕ) := ⌊c n⌋₊
  have hf : Summable f := summable_shell_majorant
  have hn (n : ℕ) : 0 ≤ W n := mul_nonneg (hw n) (Real.exp_nonneg _)
  have hsum (N : ℕ) : (∑ n ∈ Finset.range N, W n) ≤ M * ∑' k : ℕ, f k := by
    let S := Finset.range N
    let A := S.image g
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := A) (g := g)
      (fun n hn => Finset.mem_image_of_mem g hn) W]
    have hle (k : ℕ) (hk : k ∈ A) : (∑ n ∈ S.filter (fun n => g n = k), W n) ≤ M * f k := by
      let F := S.filter (fun n => g n = k)
      have hc' (n : ℕ) (hn : n ∈ F) : (k : ℝ) ≤ c n := by
        rw [← (Finset.mem_filter.mp hn).2]
        exact Nat.floor_le (hc n)
      have hh := hMass k F (fun n hn => (Finset.mem_filter.mp hn).2)
      calc
        (∑ n ∈ F, W n) ≤ ∑ n ∈ F, w n * Real.exp (-(k : ℝ)^2/4) := by
          refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hw n)
          have h := pow_le_pow_left₀ (show 0 ≤ (k : ℝ) by positivity) (hc' n hn) 2
          linarith
        _ = (∑ n ∈ F, w n) * Real.exp (-(k : ℝ)^2/4) := (Finset.sum_mul ..).symm
        _ ≤ (M * Real.exp (((k : ℝ)+1)/2) * ((k : ℝ)+1)^2) * Real.exp (-(k : ℝ)^2/4) :=
          mul_le_mul_of_nonneg_right hh (Real.exp_nonneg _)
        _ = _ := by
          dsimp [f]
          rw [Real.exp_add]
          ring
    refine (Finset.sum_le_sum hle).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum A (fun _ _ => by dsimp [f]; positivity)) hM
  have hsum' := summable_of_sum_range_le hn hsum
  exact ⟨hsum', hsum'.tsum_le_of_sum_range_le hsum⟩

end CubicGaussianShells
end

section
namespace CubicRealDivisors

theorem weighted_short {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) (S : Finset ℕ)
    (hS : ∀ n ∈ S, l ≤ (n : ℝ) ∧ (n : ℝ) ≤ u) :
    (∑ n ∈ S, (n.divisors.card : ℝ) / Real.sqrt n) ≤
      (2 / Real.sqrt l) * ((u-l+2) * (1 + Real.log (max 1 u)) + Real.sqrt u) := by
  let m := ⌊l⌋₊ - 1
  let M := ⌊u⌋₊
  let R := M.sqrt
  have hu : 0 ≤ u := hl.le.trans hlu
  have hM : (M : ℝ) ≤ u := Nat.floor_le hu
  have hmM : m ≤ M := (Nat.sub_le _ _).trans (Nat.floor_mono hlu)
  have hm : l - 2 ≤ (m : ℝ) := by
    have hfl := Nat.lt_floor_add_one l
    by_cases h : ⌊l⌋₊ = 0
    · norm_num [m, h] at hfl ⊢
      linarith
    · have h' : 1 ≤ ⌊l⌋₊ := Nat.one_le_iff_ne_zero.mpr h
      dsimp only [m]
      rw [Nat.cast_sub h', Nat.cast_one]
      linarith
  have hsubset : S ⊆ Finset.Ioc m M := by
    intro n hn
    obtain ⟨hln, hnu⟩ := hS n hn
    have hfl : ⌊l⌋₊ ≤ n := Nat.floor_le_of_le hln
    have hn₀ : 0 < n := by exact_mod_cast hl.trans_le hln
    have hlt : m < n := by dsimp [m]; omega
    exact Finset.mem_Ioc.mpr ⟨hlt, (Nat.le_floor_iff hu).2 hnu⟩
  have hR : (R : ℝ) ≤ Real.sqrt u := by
    have hr := (Nat.sqrt_le' M)
    have hR' : (R : ℝ)^2 ≤ M := by exact_mod_cast hr
    exact (Real.le_sqrt (by positivity) hu).mpr (hR'.trans hM)
  have hRlog : Real.log R ≤ Real.log (max 1 u) := by
    by_cases hr : R = 0
    · rw [hr, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (le_max_left ..)
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hr)
        ((by exact_mod_cast Nat.sqrt_le_self M : (R : ℝ) ≤ M).trans (hM.trans (le_max_right ..)))
  have hRlog₀ : 0 ≤ 1 + Real.log R := by
    by_cases hr : R = 0
    · simp [hr]
    · have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hr)
      linarith [Real.log_nonneg hR₁]
  have hw : (M - m : ℕ) + m = M := Nat.sub_add_cancel hmM
  have hw' : ((M-m : ℕ) : ℝ) ≤ u - l + 2 := by
    rw [Nat.cast_sub hmM]
    linarith
  have hsum := CubicDivisors.short_divisor_interval m (M-m)
  rw [Nat.add_comm m (M-m), hw] at hsum
  change (∑ n ∈ Finset.Ioc m M, (n.divisors.card : ℝ)) ≤
    2 * (((M-m : ℕ) : ℝ) * (1 + Real.log R) + R) at hsum
  calc
    (∑ n ∈ S, (n.divisors.card : ℝ) / Real.sqrt n) ≤
        ∑ n ∈ S, (n.divisors.card : ℝ) / Real.sqrt l := by
      refine Finset.sum_le_sum fun n hn => div_le_div_of_nonneg_left (by positivity)
        (Real.sqrt_pos_of_pos hl) (Real.sqrt_le_sqrt (hS n hn).1)
    _ ≤ ∑ n ∈ Finset.Ioc m M, (n.divisors.card : ℝ) / Real.sqrt l :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
    _ ≤ (2 * (((M-m : ℕ) : ℝ) * (1 + Real.log R) + R)) / Real.sqrt l := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hsum (by positivity)
    _ ≤ (2 * ((u-l+2) * (1 + Real.log (max 1 u)) + Real.sqrt u)) / Real.sqrt l := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num : 0 ≤ (2:ℝ))) (by positivity)
      exact add_le_add (mul_le_mul hw' (add_le_add le_rfl hRlog) hRlog₀ (by linarith)) hR
    _ = _ := by ring

end CubicRealDivisors
end

section
open Set

namespace CubicCutoffSmoothing

theorem weighted_log_shell {X x : ℝ} (hX : 9 ≤ X) (hL : 1 ≤ Real.log X)
    (hx : 1 ≤ x) (hxX : x ≤ X)
    (k : ℕ) (S : Finset ℕ)
    (hs : ∀ n ∈ S, 0 < n ∧ ⌊Real.sqrt X * |Real.log (x / n)|⌋₊ = k) :
    (∑ n ∈ S, (n.divisors.card : ℝ) / Real.sqrt n) ≤
      50 * Real.log X * Real.exp (((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)^2 := by
  let H := Real.sqrt X
  let p := ((k : ℝ) + 1) / H
  let l := x * Real.exp (-p)
  let u := x * Real.exp p
  let L := Real.log X
  let J := 1 + Real.log u
  have hX₀ : 0 < X := by linarith
  have hx₀ : 0 < x := by linarith
  have hH : 0 < H := by dsimp [H]; positivity
  have hH₃ : 3 ≤ H := (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 3) hX₀.le).mpr (by norm_num; exact hX)
  have hH₁ : 1 ≤ H := by linarith
  have hp : 0 < p := by dsimp [p]; positivity
  have hl : 0 < l := by dsimp [l]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hlu : l ≤ u := by
    dsimp [l,u]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx₀.le
  have hu1 : 1 ≤ u := one_le_mul_of_one_le_of_one_le hx (Real.one_le_exp hp.le)
  have hs' (n : ℕ) (hn : n ∈ S) : l ≤ (n : ℝ) ∧ (n : ℝ) ≤ u := by
    obtain ⟨hnpos, hfloor⟩ := hs n hn
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hnpos
    have hlt := Nat.lt_floor_add_one (H * |Real.log (x / n)|)
    rw [hfloor] at hlt
    have ha : |Real.log (x / n)| ≤ p := (le_div_iff₀ hH).2 (by linarith [hlt])
    have hb : |Real.log ((n : ℝ) / x)| ≤ p := by
      rw [Real.log_div hn₀.ne' hx₀.ne', abs_sub_comm, ← Real.log_div hx₀.ne' hn₀.ne']
      exact ha
    obtain ⟨hneg, hpos⟩ := abs_le.mp hb
    exact ⟨by simpa [l, mul_comm] using (le_div_iff₀ hx₀).mp ((Real.le_log_iff_exp_le (div_pos hn₀ hx₀)).1 hneg),
      by simpa [u, mul_comm] using (div_le_iff₀ hx₀).mp ((Real.log_le_iff_le_exp (div_pos hn₀ hx₀)).1 hpos)⟩
  have hL₀ : 0 ≤ L := by linarith
  have hJ : J ≤ 3 * ((k : ℝ) + 1) * L := by
    have hp' : p ≤ (k : ℝ) + 1 := (div_le_self (by positivity) hH₁)
    have hlog := Real.log_le_log hx₀ hxX
    dsimp only [J,u]
    rw [Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp]
    nlinarith only [hlog, hp', hL, mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (show 0 ≤ L-1 by linarith)]
  have hJ₀ : 0 ≤ J := by dsimp [J]; linarith [Real.log_nonneg hu1]
  have hxS : 0 < Real.sqrt x := Real.sqrt_pos_of_pos hx₀
  have hS₁ : Real.sqrt x ≤ H := Real.sqrt_le_sqrt hxX
  have hS₃ : 1 / Real.sqrt x ≤ 3 := by
    have he := Real.one_le_sqrt.mpr hx
    have hx' := inv_le_one_of_one_le₀ he
    linarith [show 1 / Real.sqrt x = (Real.sqrt x)⁻¹ from one_div _]
  have hSl : Real.sqrt l = Real.sqrt x * Real.exp (-p/2) := by
    dsimp only [l]
    rw [Real.sqrt_mul hx₀.le]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have hSu : Real.sqrt u = Real.sqrt x * Real.exp (p/2) := by
    dsimp only [u]
    rw [Real.sqrt_mul hx₀.le]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have hExp : (Real.exp (-p/2))⁻¹ = Real.exp (p/2) := by
    rw [show -p / 2 = -(p/2) by ring, Real.exp_neg, inv_inv]
  have hUp : (u-l) / Real.sqrt l ≤ 2 * ((k:ℝ)+1) * Real.exp (3*p/2) := by
    have he : u-l = u*(1-Real.exp (-2*p)) := by
      dsimp [u,l]
      rw [mul_sub, mul_one, mul_assoc, ← Real.exp_add, show p + -2*p = -p by ring]
    have hb := Real.add_one_le_exp (-2*p)
    have hWidth : u-l ≤ u*(2*p) := by
      rw [he]
      exact mul_le_mul_of_nonneg_left (by linarith) hu.le
    calc
      _ ≤ u * (2*p) / Real.sqrt l := div_le_div_of_nonneg_right hWidth (by positivity)
      _ = 2 * ((k:ℝ)+1) * (Real.sqrt x/H) * Real.exp (3*p/2) := by
        rw [hSl, div_eq_mul_inv, mul_inv, hExp]
        dsimp [u]
        have hq : x = (Real.sqrt x)^2 := (Real.sq_sqrt hx₀.le).symm
        nth_rw 1 [hq]
        have hExp' : Real.exp p * Real.exp (p/2) = Real.exp (3*p/2) := by rw [← Real.exp_add]; congr 1 <;> ring
        rw [← hExp']
        dsimp only [p]
        field_simp
      _ ≤ _ := by
        have h := (div_le_one hH).mpr hS₁
        calc
          _ ≤ (2 * ((k:ℝ)+1) * 1) * Real.exp (3*p/2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (Real.exp_nonneg _)
          _ = _ := by ring
  have hInv : 2 / Real.sqrt l ≤ 6 * Real.exp (3*p/2) := by
    rw [hSl, div_eq_mul_inv, mul_inv, hExp]
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show (Real.sqrt x)⁻¹ ≤ 3 from by simpa [one_div] using hS₃)
        (by norm_num : 0 ≤ (2:ℝ))) (Real.exp_nonneg (p/2))
    calc
      _ ≤ 6 * Real.exp (p/2) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hRoot : Real.sqrt u / Real.sqrt l ≤ Real.exp (3*p/2) := by
    rw [hSu, hSl, mul_div_mul_left _ _ hxS.ne', div_eq_mul_inv, hExp, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hExpK : Real.exp (3*p/2) ≤ Real.exp (((k : ℝ)+1)/2) := by
    apply Real.exp_le_exp.mpr
    dsimp [p]
    have ht : ((k : ℝ)+1) / H ≤ ((k : ℝ)+1) / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hH₃
    linarith
  have hA : (u - l + 2) / Real.sqrt l ≤ (8 * ((k:ℝ)+1)) * Real.exp (3*p/2) := by
    rw [add_div]
    nlinarith only [hUp, hInv, mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (Real.exp_nonneg (3*p/2))]
  have hA₀ : 0 ≤ (u - l + 2) / Real.sqrt l := by positivity [sub_nonneg.mpr hlu]
  have hv := CubicRealDivisors.weighted_short hl hlu S hs'
  rw [max_eq_right hu1] at hv
  calc
    _ ≤ (2 / Real.sqrt l) * ((u-l+2)*J+Real.sqrt u) := hv
    _ = 2 * (((u-l+2)/Real.sqrt l)*J + Real.sqrt u/Real.sqrt l) := by ring
    _ ≤ 2 * (((8*((k:ℝ)+1))*Real.exp (3*p/2)) * (3*((k:ℝ)+1)*L) + Real.exp (3*p/2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hA hJ hJ₀ (by positivity)) hRoot) (by norm_num)
    _ ≤ 50 * L * Real.exp (3*p/2) * ((k:ℝ)+1)^2 := by
      have h₁ : 1 ≤ ((k:ℝ)+1)^2 := by nlinarith [show 0 ≤ (k:ℝ) by positivity]
      have h₂ : 1 ≤ L * ((k:ℝ)+1)^2 := one_le_mul_of_one_le_of_one_le hL h₁
      have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.exp_nonneg (3*p/2))
      nlinarith only [h₃]
    _ ≤ _ := by gcongr

theorem weighted_gaussian_sum {X x : ℝ} (hX : 9 ≤ X) (hL : 1 ≤ Real.log X)
    (hx : 1 ≤ x) (hxX : x ≤ X) :
    let d (n : ℕ) := ((n+1).divisors.card : ℝ) / Real.sqrt ((n+1 : ℕ) : ℝ)
    let q (n : ℕ) := Real.log (x / (n+1 : ℕ))
    Summable (fun n => d n * Real.exp (-(X/4) * (q n)^2)) ∧
      (∑' n, d n * Real.exp (-(X/4) * (q n)^2)) ≤ 50 * Real.log X *
        ∑' k : ℕ, Real.exp (-(k : ℝ)^2 / 4 + ((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)^2 := by
  let d (n : ℕ) := ((n+1).divisors.card : ℝ) / Real.sqrt ((n+1 : ℕ) : ℝ)
  let q (n : ℕ) := Real.log (x / (n+1 : ℕ))
  let a (n : ℕ) := Real.sqrt X * |q n|
  have h (n : ℕ) : -(a n)^2/4 = -(X/4) * (q n)^2 := by
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ X), sq_abs]
    ring
  have hh := CubicGaussianShells.sum_of_shell_bounds (w := d) (c := a) (M := 50 * Real.log X)
    (fun _ => by dsimp [d]; positivity) (fun _ => by dsimp [a]; positivity)
    (by linarith) (by
      intro k S hs
      let E := S.image Nat.succ
      have he (n : ℕ) (hn : n ∈ E) : 0 < n ∧ ⌊Real.sqrt X * |Real.log (x / n)|⌋₊ = k := by
        obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hn
        exact ⟨Nat.succ_pos m, hs m hm⟩
      have hf := weighted_log_shell hX hL hx hxX k E he
      rw [Finset.sum_image (fun _ _ _ _ heq => Nat.succ.inj heq)] at hf
      exact hf)
  simpa only [d,q,h] using hh

end CubicCutoffSmoothing
end

section
open Complex ArithmeticFunction
open scoped zeta

namespace CubicZetaSeries

theorem zeta_sq_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => ((n + 1).divisors.card : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s))
      (riemannZeta s ^ 2) := by
  have hz := ArithmeticFunction.LSeriesHasSum_zeta hs
  have hm := ArithmeticFunction.LSeriesHasSum_mul (f := ζ) (g := ζ) hz hz
  have he : ((ζ : ArithmeticFunction ℂ) * ζ) = ↑(sigma 0 : ArithmeticFunction ℕ) := by
    have hd : (ζ : ArithmeticFunction ℕ) * ζ = sigma 0 := by
      simpa only [pow_zero_eq_zeta] using zeta_mul_pow_eq_sigma (k := 0)
    rw [← natCoe_mul, hd]
  rw [he] at hm
  unfold LSeriesHasSum at hm
  rw [pow_two]
  have hp := (hasSum_nat_add_iff' 1).mpr hm
  simp only [Finset.sum_range_one, LSeries.term_zero, sub_zero] at hp
  refine hp.congr_fun fun n => ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.sigma_zero_apply, cpow_neg, div_eq_mul_inv]

theorem coeff_majorant_summable {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  have h := (zeta_sq_hasSum (s := (σ : ℂ)) (by simpa)).summable
  have hn (n : ℕ) : ‖((n + 1).divisors.card : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(σ : ℂ))‖ =
      ((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
    rw [norm_mul, norm_natCast, norm_natCast_cpow_of_pos (Nat.succ_pos n), neg_re, ofReal_re]
  have h' : Summable (fun n : ℕ => ‖((n + 1).divisors.card : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(σ : ℂ))‖) := by
    have he (n : ℕ) : ((n + 1).divisors.card : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) =
        ((((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      push_cast
      rw [Complex.ofReal_cpow (by positivity)]
      push_cast
      rfl
    simp_rw [he] at h ⊢
    have ht := Complex.summable_ofReal.mp h
    have hp (n : ℕ) : 0 ≤ ((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-σ) := by positivity
    simpa only [norm_real, Real.norm_eq_abs, abs_of_nonneg (hp _)] using ht
  simpa only [hn] using h'

end CubicZetaSeries
end

section
open Complex MeasureTheory Set
open CubicPerronAnalytic

namespace CubicPerronSeries





theorem perron_full_series {X C t : ℝ} (hX : 0 < X) (hC : 1/2 < C) (ht : 0 < t) :
    (∫ u : ℝ, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X t (C + I*u)) / (2 * Real.pi) =
    ∑' n : ℕ, (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) t) n *
      (((fun (X q : ℝ) => ((Real.sqrt ((X/4) / Real.pi) * ∫ v : ℝ in Ioi 0, Real.exp (-(X/4) * (q-v)^2)) : ℝ)) X (Real.log ((t/(2*Real.pi)) / (n+1 : ℕ))) : ℝ) : ℂ) := by
  let x := t / (2 * Real.pi)
  let s := (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) (t : ℂ)
  let w (u : ℝ) : ℂ := C + I*u
  let K (u : ℝ) : ℂ := Complex.exp (w u * (Real.log x : ℂ)) * (Complex.exp (w u ^ 2 / X) / w u)
  let A (n : ℕ) := ((n+1).divisors.card : ℝ) * ((n+1 : ℕ) : ℝ) ^ (-(1/2+C))
  let k := Real.exp (C ^ 2 / X + C * Real.log x) / C
  let g (u : ℝ) := k * Real.exp (-(u ^ 2) / X)
  let F (n : ℕ) (u : ℝ) := (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) (s + w u) n * K u
  have hx : 0 < x := by dsimp [x]; positivity
  have hC₀ : 0 < C := by linarith
  have hw (u : ℝ) : (w u).re = C := by simp [w, mul_re]
  have hwi (u : ℝ) : (w u).im = u := by simp [w, mul_im]
  have hwn (u : ℝ) : w u ≠ 0 := by
    intro he
    have hr := hw u
    rw [he, zero_re] at hr
    linarith
  have hs (u : ℝ) : (s+w u).re = 1/2+C := by simp [s, hw, mul_re]
  have hσ : 1 < (1/2 : ℝ)+C := by linarith
  have hA : Summable A := CubicZetaSeries.coeff_majorant_summable hσ
  have hg : Integrable g := by
    have hh := (integrable_exp_neg_mul_sq (b := X⁻¹) (inv_pos.mpr hX)).const_mul k
    simpa [g, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hh
  have hA₀ (n : ℕ) : 0 ≤ A n := by dsimp [A]; positivity
  have hnorm (n : ℕ) (u : ℝ) : ‖F n u‖ ≤ A n * g u := by
    have hcoef : ‖(fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) (s+w u) n‖ = A n := by
      dsimp [ A]
      rw [norm_mul, norm_natCast, norm_natCast_cpow_of_pos (Nat.succ_pos n),
        neg_re, hs]
    have hw₂ : ((w u)^2).re = C^2-u^2 := by simp [pow_two, mul_re, hw, hwi]
    have hK : ‖K u‖ ≤ g u := by
      dsimp [K,g,k]
      rw [norm_mul, norm_exp, norm_div, norm_exp, div_ofReal_re, hw₂]
      simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, hw]
      calc
        _ ≤ Real.exp (C * Real.log x) * (Real.exp ((C^2-u^2)/X) / C) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Real.exp_nonneg _) hC₀ (hw u ▸ re_le_norm (w u)))
            (Real.exp_nonneg _)
        _ = _ := by
          rw [← mul_div_assoc, ← Real.exp_add, div_mul_eq_mul_div, ← Real.exp_add]
          congr 2
          ring
    rw [show F n u = (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) (s+w u) n * K u from rfl, norm_mul, hcoef]
    exact mul_le_mul_of_nonneg_left hK (hA₀ n)
  have hi (n : ℕ) : Integrable (F n) := by
    have hn : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply (hg.const_mul (A n)).mono'
    · have hc : Continuous (F n) := by
        dsimp only [F, K]
        simp_rw [cpow_def_of_ne_zero hn]
        have hit : Continuous w := by dsimp [w]; fun_prop
        have hp : Continuous fun u => Complex.exp (w u ^ 2 / X) / w u :=
          (by fun_prop : Continuous fun u => Complex.exp (w u ^ 2 / X)).div hit hwn
        exact (by fun_prop : Continuous fun u => ((n+1).divisors.card : ℂ) *
          Complex.exp (Complex.log ((n+1 : ℕ) : ℂ) * (-(s+w u)))).mul
            ((by fun_prop : Continuous fun u => Complex.exp (w u * (Real.log x : ℂ))).mul hp)
      exact hc.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (hnorm n)
  have hsum : Summable (fun n => ∫ u, ‖F n u‖) := by
    apply (hA.mul_right (∫ u : ℝ, g u)).of_nonneg_of_le
    · exact fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _
    · intro n
      rw [← MeasureTheory.integral_const_mul]
      exact integral_mono (hi n).norm (hg.const_mul (A n)) (hnorm n)
  have hpoint (u : ℝ) : (∑' n, F n u) = (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X t (w u) := by
    have hz := CubicZetaSeries.zeta_sq_hasSum (by rwa [hs] : 1 < (s+w u).re)
    change HasSum ((fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) (s+w u)) (riemannZeta (s+w u)^2) at hz
    rw [show (fun n => F n u) = fun n => (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) (s+w u) n * K u from rfl,
      tsum_mul_right, hz.tsum_eq]
    have hlog : Complex.log ((t : ℂ) / ((2*Real.pi : ℝ) : ℂ)) = (Real.log x : ℂ) := by
      rw [← Complex.ofReal_div, ← Complex.ofReal_log hx.le]
    try dsimp only
    rw [hlog]
    dsimp [s,K]
    ring
  have hInt : (∫ u : ℝ, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X t (w u)) = ∑' n, (∫ u, F n u) := by
    rw [integral_tsum_of_summable_integral_norm hi hsum]
    congr 1
    funext u
    exact (hpoint u).symm
  have hnint (n : ℕ) : (∫ u : ℝ, F n u) / (2*Real.pi) =
      (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n * (((fun (X q : ℝ) => ((Real.sqrt ((X/4) / Real.pi) * ∫ v : ℝ in Ioi 0, Real.exp (-(X/4) * (q-v)^2)) : ℝ)) X (Real.log (x / (n+1 : ℕ))) : ℝ) : ℂ) := by
    let N := ((n+1 : ℕ) : ℝ)
    let q := Real.log (x/N)
    have hN : 0 < N := by dsimp [N]; positivity
    have hN₀ : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hNlog : Complex.log ((n+1 : ℕ) : ℂ) = (Real.log N : ℂ) := by
      rw [Complex.ofReal_log hN.le]
      simp [N]
    have hEq (u : ℝ) : F n u = (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n *
        (Complex.exp (w u ^ 2 / X + w u * q) / w u) := by
      dsimp only [F, K, q]
      rw [Real.log_div hx.ne' hN.ne', Complex.ofReal_sub, cpow_def_of_ne_zero hN₀,
        cpow_def_of_ne_zero hN₀, hNlog]
      have he : (Real.log N : ℂ) * (-(s+w u)) =
          (Real.log N : ℂ)*(-s) + ((Real.log N : ℂ)*(-w u)) := by ring
      have he' : w u ^ 2 / (X : ℂ) + w u * (↑(Real.log x) - ↑(Real.log N)) =
          (Real.log N : ℂ) * (-w u) + w u * (Real.log x : ℂ) + w u ^ 2 / X := by ring
      rw [he, he']
      simp only [Complex.exp_add]
      ring
    simp_rw [hEq]
    rw [MeasureTheory.integral_const_mul, CubicGaussian.gaussian_perron hX hC₀ q]
    have he (v : ℝ) : Complex.exp ((-X*(q-v)^2/4 : ℝ) : ℂ) =
        (Real.exp (-(X/4)*(q-v)^2) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    simp_rw [he]
    rw [integral_complex_ofReal (μ := volume.restrict (Ioi (0:ℝ)))
      (f := fun v => Real.exp (-(X/4)*(q-v)^2))]
    have hnorm₀ : Real.sqrt (Real.pi * X) / (2*Real.pi) = Real.sqrt (X/4/Real.pi) := by
      have hprod : Real.pi * X = (2*Real.pi)^2 * (X/4/Real.pi) := by
        field_simp [Real.pi_pos.ne']
        ring
      rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      field_simp [Real.pi_pos.ne']
    have hcast := congrArg (fun r : ℝ => (r : ℂ)) hnorm₀
    push_cast at hcast
    try dsimp only
    push_cast
    rw [← hcast]
    have hq : Real.log (x/((n:ℝ)+1)) = q := by simp [q,N]
    rw [hq]
    ring
  rw [hInt, div_eq_mul_inv, ← tsum_mul_right]
  exact tsum_congr fun n => by
    rw [← div_eq_mul_inv]
    exact hnint n

end CubicPerronSeries
end

section
open Filter MeasureTheory Set

namespace CubicPerronTail

/-- The Gaussian contour loss absorbs powers and the cost of the original Perron line. -/
theorem gaussian_dominates_polynomial (k : ℝ) (hk : 0 ≤ k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : ℝ, 1 ≤ X →
      Real.exp ((Real.sqrt X + 1 + k) * Real.log X - X/8) ≤ M := by
  have he : ∀ᶠ X : ℝ in atTop, ‖Real.log X‖ ≤
      (1/(8*(2+k))) * ‖X ^ (1/2 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/2:ℝ))).bound (by positivity)
  obtain ⟨a,ha⟩ := Filter.eventually_atTop.mp he
  let B := max a 1
  let M := Real.exp ((Real.sqrt B + 1 + k) * Real.log B)
  have hB : 1 ≤ B := le_max_right _ _
  refine ⟨M, Real.exp_nonneg _, fun X hX => ?_⟩
  have hx : 0 ≤ X := by linarith
  have hs : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX
  have hl := Real.log_nonneg hX
  apply Real.exp_le_exp.mpr
  change (Real.sqrt X + 1 + k) * Real.log X - X/8 ≤
    (Real.sqrt B + 1 + k) * Real.log B
  by_cases h : B ≤ X
  · have h₁ := ha X (le_max_left a 1 |>.trans h)
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity)] at h₁
    have h₂ : Real.sqrt X + 1 + k ≤ (2+k) * Real.sqrt X := by
      nlinarith only [mul_nonneg (show 0 ≤ 1+k by linarith) (show 0 ≤ Real.sqrt X-1 by linarith)]
    have h₃ := mul_le_mul h₂ h₁ hl (by positivity : 0 ≤ (2+k) * Real.sqrt X)
    have h₄ : ((2+k) * Real.sqrt X) * (1 / (8*(2+k)) * Real.sqrt X) = X/8 := by
      have hn : 2+k ≠ 0 := by linarith
      calc
        _ = (Real.sqrt X)^2 / 8 := by field_simp [hn]
        _ = _ := by rw [Real.sq_sqrt hx]
    rw [h₄] at h₃
    linarith only [h₃, show 0 ≤ (Real.sqrt B + 1 + k) * Real.log B from
      mul_nonneg (by positivity) (Real.log_nonneg hB)]
  · have hBX := le_of_not_ge h
    have h₁ := Real.log_le_log (show 0 < X by linarith) hBX
    have h₂ : Real.sqrt X+1+k ≤ Real.sqrt B+1+k := by
      linarith only [Real.sqrt_le_sqrt hBX]
    have h₃ := mul_le_mul h₂ h₁ hl (by positivity : 0 ≤ Real.sqrt B+1+k)
    linarith only [h₃,hx]

theorem gaussian_tail {X : ℝ} (hX : 0 < X) :
    (∫ u : ℝ in {u | X/2 ≤ |u|}, Real.exp (-u^2/X)) ≤
      Real.exp (-X/8) * Real.sqrt (Real.pi * (2*X)) := by
  let S := {u : ℝ | X/2 ≤ |u|}
  let f (u : ℝ) := Real.exp (-u^2/X)
  let g (u : ℝ) := Real.exp (-u^2/(2*X))
  have hm : MeasurableSet S := isClosed_le continuous_const continuous_abs |>.measurableSet
  have hf : Integrable f := by
    simpa [f, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (integrable_exp_neg_mul_sq (b := X⁻¹) (inv_pos.mpr hX))
  have h₂ : 0 < 2*X := by positivity
  have hg : Integrable g := by
    simpa [g, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (integrable_exp_neg_mul_sq (b := (2*X)⁻¹) (inv_pos.mpr h₂))
  calc
    _ ≤ ∫ u : ℝ in S, Real.exp (-X/8) * g u := by
      apply setIntegral_mono_on hf.integrableOn (hg.const_mul _).integrableOn hm
      intro u hu
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ X/2) (show X/2 ≤ |u| from hu) 2
      rw [sq_abs] at hsq
      have he : X/8 ≤ u^2/(2*X) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
      dsimp [f,g]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [show -u ^ 2 / X = 2 * (-u ^ 2 / (2*X)) by ring]
      simp only [neg_div]
      linarith only [he]
    _ ≤ ∫ u : ℝ, Real.exp (-X/8) * g u := by
      apply setIntegral_le_integral (hg.const_mul _)
      exact ae_of_all _ fun u => by dsimp [g]; positivity
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      have he : (∫ u : ℝ, g u) = Real.sqrt (Real.pi / (2*X)⁻¹) := by
        simpa [g, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using integral_gaussian ((2*X)⁻¹)
      rw [he, div_inv_eq_mul]

end CubicPerronTail
end

section
open CubicPerronSeries Complex Set

namespace CubicSmoothingComparison

theorem smoothing_comparison {X x : ℝ} {s : ℂ} (hX : 9 ≤ X) (hL : 1 ≤ Real.log X)
    (hx : 1 ≤ x) (hxX : x ≤ X) (hs : s.re = 1/2) :
    ‖(∑ n ∈ Finset.range ⌊x⌋₊, (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n) -
      (∑' n : ℕ, (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n * ((fun (X q : ℝ) => ((Real.sqrt ((X/4) / Real.pi) * ∫ v : ℝ in Ioi 0, Real.exp (-(X/4) * (q-v)^2)) : ℝ)) X (Real.log (x / (n+1 : ℕ))) : ℂ))‖ ≤
      25 * Real.log X *
        ∑' k : ℕ, Real.exp (-(k : ℝ)^2 / 4 + ((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)^2 := by
  let q (n : ℕ) := Real.log (x / (n+1 : ℕ))
  let a (n : ℕ) := if n < ⌊x⌋₊ then (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n else 0
  let b (n : ℕ) := (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n * ((fun (X q : ℝ) => ((Real.sqrt ((X/4) / Real.pi) * ∫ v : ℝ in Ioi 0, Real.exp (-(X/4) * (q-v)^2)) : ℝ)) X (q n) : ℂ)
  let d (n : ℕ) := ((n+1).divisors.card : ℝ) / Real.sqrt ((n+1 : ℕ) : ℝ)
  let E (n : ℕ) := d n * Real.exp (-(X/4) * (q n)^2)
  have ha (n : ℕ) : (0 ≤ q n) ↔ n < ⌊x⌋₊ := by
    have hN : 0 < ((n+1 : ℕ) : ℝ) := by positivity
    dsimp [q]
    rw [Real.log_nonneg_iff (div_pos (by linarith) hN), one_le_div hN]
    exact (Nat.le_floor_iff (show 0 ≤ x by linarith)).symm.trans Nat.succ_le_iff
  have hn (n : ℕ) : ‖(fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n‖ = d n := by
    dsimp [d]
    rw [norm_mul,norm_natCast,norm_natCast_cpow_of_pos (Nat.succ_pos n),neg_re,hs, Real.sqrt_eq_rpow,
      show -((1:ℝ)/2) = -(1/2:ℝ) by ring, Real.rpow_neg (by positivity), div_eq_mul_inv]
    rfl
  have hpoint (n : ℕ) : ‖a n - b n‖ ≤ E n / 2 := by
    have hh := CubicGaussian.smoothing_error (show 0 < X/4 by linarith) (q n)
    have he : a n = (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n * (↑(if 0 ≤ q n then (1:ℝ) else 0) : ℂ) := by
      by_cases h : 0 ≤ q n
      · simp [a,h,(ha n).mp h]
      · have hn := mt (ha n).mpr h
        simp [a,h,hn]
    rw [he, show b n = (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n * ((fun (X q : ℝ) => ((Real.sqrt ((X/4) / Real.pi) * ∫ v : ℝ in Ioi 0, Real.exp (-(X/4) * (q-v)^2)) : ℝ)) X (q n) : ℂ) by rfl, ← mul_sub,
      norm_mul, hn, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have hd : 0 ≤ d n := by dsimp [d]; positivity
    have h := mul_le_mul_of_nonneg_left hh hd
    simpa only [ E, mul_div_assoc] using h
  have ha₀ : ∀ n ∉ Finset.range ⌊x⌋₊, a n = 0 := by
    intro n hn
    simp [a, Finset.mem_range.not.mp hn]
  have hsa : Summable a := summable_of_ne_finset_zero ha₀
  have hsumA : (∑' n, a n) = ∑ n ∈ Finset.range ⌊x⌋₊, (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n := by
    rw [tsum_eq_sum ha₀]
    exact Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_range.mp hn)
  obtain ⟨hE,hEbound⟩ := CubicCutoffSmoothing.weighted_gaussian_sum hX hL hx hxX
  change Summable E at hE
  have hcont : Summable (fun n => ‖a n - b n‖) :=
    (hE.div_const 2).of_nonneg_of_le (fun n => norm_nonneg _) hpoint
  have hdif : Summable (fun n => a n - b n) := hcont.of_norm
  have hsb : Summable b := by
    have h := hsa.sub hdif
    simpa only [sub_sub_cancel] using h
  change ‖(∑ n ∈ Finset.range ⌊x⌋₊, (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n) - ∑' n, b n‖ ≤ _
  rw [← hsumA, ← hsa.tsum_sub hsb]
  refine (norm_tsum_le_tsum_norm hcont).trans ?_
  have he := hcont.tsum_le_tsum hpoint (hE.div_const 2)
  rw [tsum_div_const] at he
  refine he.trans ?_
  have hb := div_le_div_of_nonneg_right hEbound (show 0 ≤ (2:ℝ) by norm_num)
  exact hb.trans_eq (by ring)

end CubicSmoothingComparison
end

section
open Complex MeasureTheory Set
open CubicPerronAnalytic

namespace CubicPerronTruncation

theorem right_zetasq_norm_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, 3/2 ≤ s.re → ‖riemannZeta s‖^2 ≤ M := by
  let b (n : ℕ) := ((n+1).divisors.card : ℝ) * ((n+1 : ℕ) : ℝ) ^ (-(3/2 : ℝ))
  have hB : Summable b := CubicZetaSeries.coeff_majorant_summable (by norm_num)
  have hpos (n : ℕ) : 0 ≤ b n := by dsimp [b]; positivity
  refine ⟨∑' n, b n, tsum_nonneg hpos, fun s hs => ?_⟩
  have hζ := CubicZetaSeries.zeta_sq_hasSum (show 1 < s.re by linarith)
  let a := (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s
  change HasSum a (riemannZeta s ^ 2) at hζ
  have hab (n : ℕ) : ‖a n‖ ≤ b n := by
    dsimp [a,b]
    rw [norm_mul,norm_natCast,norm_natCast_cpow_of_pos (Nat.succ_pos n),neg_re]
    have hN : (1 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) (Nat.cast_nonneg _)
  have hA : Summable (fun n => ‖a n‖) := hB.of_nonneg_of_le (fun _ => norm_nonneg _) hab
  rw [← norm_pow, ← hζ.tsum_eq]
  exact (norm_tsum_le_tsum_norm hA).trans (hA.tsum_le_tsum hab hB)

theorem perronWeight_norm_real {X C t : ℝ} (hC : 0 < C) (ht : 0 < t) (u : ℝ) :
    ‖(fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X t (C + I*u)‖ ≤
      ‖riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) t + (C + I*u))‖^2 *
        (Real.exp (C^2/X+C*Real.log (t/(2*Real.pi))) / C) * Real.exp (-u^2/X) := by
  let w : ℂ := C + I*u
  let x := t/(2*Real.pi)
  have hx : 0 < x := by dsimp [x]; positivity
  have hr : w.re = C := by simp [w,mul_re]
  have hi : w.im = u := by simp [w,mul_im]
  have hsq : (w^2).re = C^2-u^2 := by simp [pow_two,mul_re,hr,hi]
  have hlog : Complex.log ((t : ℂ) / ((2*Real.pi : ℝ) : ℂ)) = (Real.log x : ℂ) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_log hx.le]
  try dsimp only
  rw [hlog]
  change ‖riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) t + w)^2 * Complex.exp (w * ↑(Real.log x)) *
      (Complex.exp (w^2/X)/w)‖ ≤ _
  rw [norm_mul,norm_mul,norm_pow,norm_exp,norm_div,norm_exp,div_ofReal_re,hsq]
  simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,hr]
  have hw : C ≤ ‖w‖ := hr ▸ re_le_norm w
  have h := div_le_div_of_nonneg_left (Real.exp_nonneg ((C^2-u^2)/X)) hC hw
  calc
    _ ≤ ‖riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) t + w)‖^2 * Real.exp (C * Real.log x) *
        (Real.exp ((C^2-u^2)/X)/C) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [← mul_div_assoc, mul_assoc (‖riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) t + w)‖^2), ← Real.exp_add]
      rw [show C * Real.log x + (C^2-u^2)/X = (C^2/X+C*Real.log x) + (-u^2/X) by ring,
        Real.exp_add]
      ring

theorem perron_truncation_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X t : ℝ, 1 ≤ X → X ≤ t → t ≤ 2*X →
      let C := Real.sqrt X+1
      ‖(∫ u : ℝ, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X t (C + I*u)) / ((2*Real.pi : ℝ) : ℂ) -
        (fun (X C R : ℝ) (z : ℂ) => (((∫ u : ℝ in -R..R, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (C + I * u)) / (2 * Real.pi)) : ℂ)) X C (X/2) t‖ ≤ M := by
  obtain ⟨A,hA,hζ⟩ := right_zetasq_norm_bound
  obtain ⟨B,hB,hGauss⟩ := CubicPerronTail.gaussian_dominates_polynomial 0 (by norm_num)
  let M := A * Real.exp 4 * B * Real.sqrt (2*Real.pi)
  refine ⟨M, by dsimp [M]; positivity, fun X t hX ht htx => ?_⟩
  let C := Real.sqrt X+1
  let R := X/2
  let Cx := A * Real.exp (4+C*Real.log X) / C
  let f (u : ℝ) := (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X t (C + I*u)
  let g (u : ℝ) := Real.exp (-u^2/X)
  have hX₀ : 0 < X := by linarith
  have ht₀ : 0 < t := hX₀.trans_le ht
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : 1 ≤ C := by dsimp [C]; linarith [Real.sqrt_nonneg X]
  have hCA : C^2/X ≤ 4 := by
    have hH : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX
    have h := pow_le_pow_left₀ hC.le (show C ≤ 2*Real.sqrt X by dsimp [C]; linarith) 2
    apply (div_le_iff₀ hX₀).2
    calc
      _ ≤ (2*Real.sqrt X)^2 := h
      _ = _ := by rw [mul_pow, Real.sq_sqrt hX₀.le]; norm_num
  have hx : 0 < t/(2*Real.pi) := by positivity
  have hxX : t/(2*Real.pi) ≤ X :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_gt_three])
  have hfg (u : ℝ) : ‖f u‖ ≤ Cx * g u := by
    have hs : 3/2 ≤ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) (t : ℂ) + ((C : ℂ)+I*u)).re := by
      simp [mul_re]
      linarith
    have h1 := perronWeight_norm_real (X := X) hC ht₀ u
    have h2 := Real.exp_le_exp.mpr
      (add_le_add hCA (mul_le_mul_of_nonneg_left (Real.log_le_log hx hxX) hC.le))
    calc
      _ ≤ A * (Real.exp (4+C*Real.log X) / C) * g u :=
        h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul (hζ _ hs) (div_le_div_of_nonneg_right h2 hC.le) (by positivity) hA)
          (by positivity))
      _ = _ := by ring
  have hg : Integrable g := by
    simpa [g, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (integrable_exp_neg_mul_sq (b := X⁻¹) (inv_pos.mpr hX₀))
  have hf : Integrable f := by
    have hc : Continuous f := by
      have hw : Continuous fun u : ℝ => (C:ℂ) + I*u := by fun_prop
      have hw₀ (u : ℝ) : (C:ℂ) + I*u ≠ 0 := by
        intro he
        have hr := congrArg Complex.re he
        simp [Complex.mul_re] at hr
        linarith
      have hz (u : ℝ) : (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) (t:ℂ) + ((C:ℂ)+I*u) ≠ 1 := by
        intro he
        have hr := congrArg Complex.re he
        simp [Complex.mul_re] at hr
        linarith
      have hz' : Continuous (fun u : ℝ => riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) t + ((C:ℂ)+I*u))) := by
        rw [continuous_iff_continuousAt]
        intro u
        exact (differentiableAt_riemannZeta (hz u)).continuousAt.comp (g := riemannZeta) (x := u)
          (by fun_prop : Continuous fun u : ℝ => (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) (t:ℂ)+((C:ℂ)+I*u)).continuousAt
      have hp : Continuous fun u : ℝ => Complex.exp (((C:ℂ)+I*u)^2/X)/((C:ℂ)+I*u) :=
        (by fun_prop : Continuous fun u : ℝ => Complex.exp (((C:ℂ)+I*u)^2/X)).div hw hw₀
      dsimp [f]
      exact ((hz'.pow 2).mul (by fun_prop)).mul hp
    exact (hg.const_mul Cx).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hfg)
  have hcomp : (Ioc (-R) R)ᶜ ⊆ {u : ℝ | R ≤ |u|} := by
    intro u hu
    simp only [mem_compl_iff,mem_Ioc,not_and_or,not_lt,not_le] at hu
    simp only [mem_setOf_eq]
    rcases hu with hu | hu
    · exact (show R ≤ -u by linarith).trans (neg_le_abs _)
    · exact hu.le.trans (le_abs_self _)
  have hs : (∫ u : ℝ in (Ioc (-R) R)ᶜ, g u) ≤ Real.exp (-X/8) * Real.sqrt (Real.pi*(2*X)) := by
    refine (setIntegral_mono_set hg.integrableOn (Filter.Eventually.of_forall fun u => ?_)
      (Filter.Eventually.of_forall hcomp)).trans ?_
    · dsimp [g]; positivity
    · exact CubicPerronTail.gaussian_tail hX₀
  have he : (∫ u : ℝ, f u) - (∫ u in -R..R, f u) = ∫ u in (Ioc (-R) R)ᶜ, f u := by
    rw [intervalIntegral.integral_of_le (by dsimp [R]; linarith)]
    have hh := integral_add_compl measurableSet_Ioc hf (s := Ioc (-R) R)
    rw [← hh]
    abel
  change ‖(∫ u : ℝ, f u) / ((2*Real.pi : ℝ) : ℂ) -
    (∫ u : ℝ in -R..R, f u) / (2*Real.pi)‖ ≤ _
  rw [show (((2*Real.pi : ℝ) : ℂ)) = (2*Real.pi : ℂ) by push_cast <;> rfl]
  rw [← sub_div, he, norm_div]
  have hπ : 1 ≤ ‖(2*Real.pi : ℂ)‖ := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    linarith [Real.pi_gt_three]
  refine (div_le_self (norm_nonneg _) hπ).trans ?_
  refine (norm_integral_le_integral_norm _).trans ?_
  have hcs : (∫ u : ℝ in (Ioc (-R) R)ᶜ, ‖f u‖) ≤
      Cx * Real.exp (-X/8) * Real.sqrt (Real.pi*(2*X)) := by
    have h := integral_mono (hf.norm.integrableOn (s := (Ioc (-R) R)ᶜ))
      ((hg.const_mul Cx).integrableOn) hfg
    rw [integral_const_mul] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hs (by dsimp [Cx]; positivity)).trans_eq (by ring))
  refine hcs.trans ?_
  have hRoot : Real.sqrt (Real.pi*(2*X)) / C ≤ Real.sqrt (2*Real.pi) := by
    rw [show Real.pi*(2*X) = (2*Real.pi)*X by ring, Real.sqrt_mul (by positivity), mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hC).mpr (by dsimp [C]; linarith))
  have hExp : Real.exp (C*Real.log X-X/8) ≤ B := by simpa [C] using hGauss X hX
  calc
    _ = A * Real.exp 4 * Real.exp (C*Real.log X-X/8) * (Real.sqrt (Real.pi*(2*X))/C) := by
      dsimp [Cx]
      rw [Real.exp_add, show -X/8 = -(X/8) by ring, Real.exp_neg, Real.exp_sub]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hExp (by positivity)) hRoot (by positivity) (by positivity)

end CubicPerronTruncation
end

section
/-
Ported from an existing public Lean proof; the mathematics and the Lean proof are the original author's.
Original: https://github.com/ChironTheCentaur/rh-lab-zeta-second-moment/blob/02173eb934a76c5ca607a03fbc2eadef816b78fe/ZetaMomentsFC/Main.lean  (theorem RiemannZetaMoments.moment_isEquiv₁)
Original author: Sky (GitHub: ChironTheCentaur)   Licence: Apache-2.0 (LICENSE; Zeta23 parts: LICENSE.zeta23)
Submitted to lefttosolve.com by @senamakel; ported to Lean v4.33.1 / formal-conjectures 9097e2f.
Changes: the import closure of ZetaMomentsFC/Main.lean flattened into one file (each module in its own section) and
pruned to the declarations the result depends on; the copy of formal-conjectures' moment dropped in favour of the
imported one; local notations (ζ, ζ', ζ₀, Λ) expanded, the fun_prop attribute and two set_option lines removed
(one fun_prop call replaced by the explicit lemma), and API drift between Mathlib 56a00585 and the pin fixed
(Real.arctan made explicit in three lemmas, two RectangleIntegral rewrites closed with smul_add and abel).

NOTICE of the original package, retained as Apache-2.0 requires:

  ZetaSecondMoment (standalone package)
  Copyright 2026 Sky (GitHub: ChironTheCentaur)

  The original work in this package (ZetaMomentsFC/, LeanClassics/, ZetaSecondMoment.lean, check.py,
  AxiomAudit.lean, PlantedSorry.lean, controls/) is licensed under the Apache License, Version 2.0 (see LICENSE).

  The definition moment and the statement of moment_isEquiv₁ in ZetaMomentsFC/Main.lean are copied verbatim
  from google-deepmind/formal-conjectures (FormalConjectures/Paper/RiemannZetaMoments.lean, commit ea8e3e19),
  Copyright The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.

  Zeta23/ is a subset of zeta-23-lean, Copyright 2026 Anthropic, PBC, licensed under the Apache License,
  Version 2.0 (LICENSE.zeta23, NOTICE.zeta23), as ported to Lean v4.35.0 / Mathlib 56a005855ea1.

NOTICE.zeta23 of the original package:

  Zeta23 - a Lean 4 formalization of critical-line zero-proportion theorems
  Copyright 2026 Anthropic, PBC

  This product is licensed under the Apache License, Version 2.0 (see LICENSE).

  This product includes software derived from PrimeNumberTheoremAnd
  (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd),
  Copyright the PrimeNumberTheoremAnd contributors, licensed under the Apache License, Version 2.0.
  The derived files are the ones under Zeta23/FromPNTPlus/; each carries its upstream notice
  (source file, upstream commit, original copyright line) and a description of the local modifications.
  Some of those files in turn derive from mathlib (https://github.com/leanprover-community/mathlib4),
  Copyright the mathlib contributors, Apache License, Version 2.0; their original headers are preserved.
-/

-- Extracted from the merged proof of RiemannZetaMoments.moment_isEquiv-77.
-- The original notices above apply to Euler–Maclaurin and continuation.
-- This file places the extract in its own namespace and adds the connector bound.

namespace CubicZetaGrowth

-- ===== Zeta23.FromPNTPlus.Auxiliary =====
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Auxiliary.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none besides this header (upstream has no blueprint annotations
or intra-project imports in this file).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/

/-!
### Auxiliary lemmas
-/


lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt

end
-- ===== Zeta23.FromPNTPlus.EulerMaclaurin =====
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/EulerMaclaurin.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none (verbatim copy).
New in the v4.32.2 port set: upstream split this file's content (the first-order
Euler–Maclaurin section: (fun (x : ℝ) => ((x - ⌊x⌋₊ - 1 / 2) : ℝ)) ... sum_eq_integral_add_integral_deriv) out of
PrimeNumberTheoremAnd/Mertens.lean, where our original v4.29.0 port carried it
inside Zeta23/FromPNTPlus/Mertens.lean; that file now imports this one instead.
Added when the project moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/


/-! We prove the 1st order Euler-Maclaurin formula by specialising Abel summation and manipulating integrals. -/


open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

/-- The 1st Bernoulli function. -/


lemma aestronglyMeasurable_B1 : AEStronglyMeasurable (fun (x : ℝ) => ((x - ⌊x⌋₊ - 1 / 2) : ℝ)) := by
  try dsimp only
  fun_prop

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |(fun (x : ℝ) => ((x - ⌊x⌋₊ - 1 / 2) : ℝ)) x| ≤ 1 / 2 := by
  try dsimp only
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * (fun (x : ℝ) => ((x - ⌊x⌋₊ - 1 / 2) : ℝ)) t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp)
    (RCLike.continuous_ofReal.comp_aestronglyMeasurable aestronglyMeasurable_B1) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * (fun (x : ℝ) => ((x - ⌊x⌋₊ - 1 / 2) : ℝ)) t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * (fun (x : ℝ) => ((x - ⌊x⌋₊ - 1 / 2) : ℝ)) t) := by
    congr
    ext
    simp
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * (fun (x : ℝ) => ((x - ⌊x⌋₊ - 1 / 2) : ℝ)) t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * (fun (x : ℝ) => ((x - ⌊x⌋₊ - 1 / 2) : ℝ)) a - f b * (fun (x : ℝ) => ((x - ⌊x⌋₊ - 1 / 2) : ℝ)) b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * (fun (x : ℝ) => ((x - ⌊x⌋₊ - 1 / 2) : ℝ)) t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  try dsimp only
  push_cast
  ring
end

-- ===== Zeta23.FromPNTPlus.ZetaBounds =====
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ZetaBounds.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes), redirected intra-project
imports to Zeta23.FromPNTPlus.*, and added a (name := ...) tag to the local notation.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/


open Complex Topology Filter Interval Set Asymptotics

lemma div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]


-- Main theorem: if functions agree on a punctured set, their derivatives agree there too
/- New two theorems to be proven -/

-- Alternative cleaner proof using more direct approach
/- The set should be open so that f'(p) = O(1) for all p ∈ U -/



/-- We use `ζ` to denote the Rieman zeta function and `ζ₀` to denote the alternative Rieman zeta
function. -/

lemma riemannZeta0_apply (N : ℕ) (s : ℂ) : (fun (N : ℕ) (s : ℂ) => (((∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) + (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2 + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)) : ℂ)) N s =
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [ div_cpow_eq_cpow_neg]; ring

-- move near `Real.differentiableAt_rpow_const_of_ne`
lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])

lemma Complex.one_div_cpow_eq {s : ℂ} {x : ℝ} (x_ne : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne, neg_add_cancel, cpow_zero]

lemma sum_eq_int_deriv {φ : ℝ → ℂ} {a b : ℝ} (apos : 0 ≤ a) (a_lt_b : a < b)
    (φDiff : ∀ x ∈ [[a, b]], HasDerivAt φ (deriv φ x) x)
    (derivφCont : ContinuousOn (deriv φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * deriv φ x := by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  convert sum_eq_integral_add_integral_deriv apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
  try dsimp only
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t : ℝ) in a..b, deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring_nf!
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le a_lt_b.le, mem_Icc] at hx
  rw [← Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring

lemma xpos_of_uIcc {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (x_in : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]

lemma ZetaSum_aux1₁ {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ Complex.one_div_cpow_eq ?_
    exact (xpos_of_uIcc ha hx).ne'
  · norm_cast; ring_nf
  · right; refine ⟨(by grind), ?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1φDiff {s : ℂ} {x : ℝ} (xpos : 0 < x) :
    HasDerivAt (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff, xpos.ne'])

lemma ZetaSum_aux1φderiv {s : ℂ} (s_ne_zero : s ≠ 0) {x : ℝ} (xpos : 0 < x) :
    deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have r_add1_ne_zero : r + 1 ≠ 0 := fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero, r] at hr
  have r_ne_neg1 : r ≠ -1 := fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv := hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have := hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  · ext y
    by_cases y_zero : (y : ℂ) = 0
    · simp only [y_zero, ne_eq, s_ne_zero, not_false_eq_true, zero_cpow, div_zero,
      r_add1_ne_zero, zero_div, mul_zero]
    · have : (y : ℂ) ^ s ≠ 0 := fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div, sub_add_cancel, cpow_neg, neg_mul, r]
      field_simp
  · simp only [r]
    ring_nf

lemma ZetaSum_aux1derivφCont {s : ℂ} (s_ne_zero : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (fun (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero <| xpos_of_uIcc ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1 {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (s_ne_zero : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := fun (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have xpos : ∀ x ∈ [[(a : ℝ), b]], 0 < x := fun x hx ↦ xpos_of_uIcc ha hx
  have φDiff : ∀ x ∈ [[(a : ℝ), b]], HasDerivAt φ (deriv φ x) x :=
    fun x hx ↦ ZetaSum_aux1φDiff (xpos x hx)
  have φderiv : ∀ x ∈ [[(a : ℝ), b]], deriv φ x = φ' x := by
    exact fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero (xpos x hx)
  have derivφCont : ContinuousOn (deriv φ) [[a, b]] := ZetaSum_aux1derivφCont s_ne_zero ha
  convert sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  · congr <;> simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← intervalIntegral.integral_const_mul]
    simp_rw [mul_div, ← mul_div, φ, ZetaSum_aux1₁ s_ne_one ha]
    conv => rhs; rw [sub_eq_add_neg]
    congr; any_goals norm_cast; simp only [one_div, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr]
    simp only [φ, one_div] at φderiv
    intro x hx; simp_rw [φderiv x hx, φ']; ring_nf

lemma ZetaSum_aux1_3 (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]), (by linarith [Int.floor_le x])⟩

lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

lemma finsetSum_tendsto_tsum {N : ℕ} {f : ℕ → ℂ} (hf : Summable f) :
    Tendsto (fun (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat hf (m := ∑' (n : ℕ), f n) |>.mp hf.hasSum
  have const := tendsto_const_nhds (α := ℕ) (x := ∑ i ∈ Finset.range N, f i) (f := atTop)
  have := Filter.Tendsto.sub this const
  rw [← hf.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N + 1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith

lemma Complex.cpow_tendsto {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have one_sub_s_re_ne : (1 - s).re ≠ 0 := by simp only [sub_re, one_re]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re, one_re, neg_sub] : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [s_re_gt]

lemma Complex.cpow_inv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop

lemma ZetaSum_aux2a : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ZetaSum_aux1_3

lemma ZetaSum_aux3 {N : ℕ} {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := fun (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have hf := summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert finsetSum_tendsto_tsum (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp only [one_div, Nat.cast_add, Nat.cast_one, f]
  · rwa [summable_nat_add_iff (k := 1)]

lemma integrableOn_of_Zeta0_fun {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert hc; simp only [← Complex.norm_real]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

lemma ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have s_ne_zero : s ≠ 0 := fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one : s ≠ 1 := fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X := ℂ) (Y := ℕ) (l := atTop)
    (f := fun k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Filter.Tendsto.congr'
      (f₁ := fun (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply Filter.eventually_atTop.mpr
      use N + 1
      intro k hk
      exact ZetaSum_aux1 (a := N) (b := k) s_ne_one s_ne_zero ⟨N_pos, hk⟩
    · exact ZetaSum_aux3 s_re_gt
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply Complex.cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| Complex.cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (fun (n : ℕ) ↦ (n : ℝ)))
        (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop

lemma isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g := fun (z : ℂ) ↦ z.re) (by continuity) (by continuity)

open MeasureTheory in
lemma integrable_log_over_pow {r : ℝ} (rneg : r < 0) {N : ℕ} (Npos : 0 < N) :
    IntegrableOn (fun (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Set.Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx; left; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx; simp only [id_eq]; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually, Filter.eventually_atTop] at this
    obtain ⟨C, hC⟩ := this
    have hh := hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have := Filter.eventually_atTop.mp hh
    obtain ⟨x₀, hx₀ ⟩ := this
    filter_upwards [hh, Filter.mem_atTop x₀, Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul, Real.norm_eq_abs, _root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos : 0 < y := by linarith
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← Real.rpow_add y_pos]; ring_nf
    rw [this, abs_mul]
    have y_gt : y ≥ x₀ := by linarith
    have := hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1

open MeasureTheory in
lemma integrableOn_of_Zeta0_fun_log {N : ℕ} (Npos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
    volume := by
  simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane]; linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp only [id_eq]; linarith [mem_Ioi.mp hx]
    · simp only [norm_mul, norm_real]
      have := integrable_log_over_pow (r := -s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff, norm_eq_zero, Real.log_eq_zero]
      left
      have xpos : 0 < x := by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos, Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert hc with _ x; simp only [← Complex.norm_real]; simp

open MeasureTheory in
lemma hasDerivAt_Zeta0Integral {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by
  simp only [mem_setOf_eq] at hs
  set f : ℝ → ℂ := fun x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * (- Real.log x) * f x
  set ε := s.re / 2
  have ε_pos : 0 < ε := by aesop
  set bound : ℝ → ℝ := fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have hF_meas : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, fun ⦃a⦄ a ↦ a, isOpen_lt continuous_const Complex.continuous_re, hs⟩
    filter_upwards [this] with z hz
    convert! integrableOn_of_Zeta0_fun Npos hz |>.aestronglyMeasurable using 1
    simp only [F, f]; ext x; ring_nf
  have hF_int : Integrable (F s) μ := by
    convert! integrableOn_of_Zeta0_fun Npos hs |>.integrable using 1
    simp only [F, f]; ext x; ring_nf
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    convert! integrableOn_of_Zeta0_fun_log Npos hs |>.aestronglyMeasurable using 1
    simp only [F', f]; ext x; ring_nf
  have IoiSubIoi1 : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp hx
  have measSetIoi1 : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have h_bound1 :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, one_div, neg_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              Complex.norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp only [Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re, neg_re, one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball, ε, Complex.dist_eq] at hz
      apply le_trans (b := 1 * |x ^ (-z.re - 1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
      · simp_rw [one_mul, Real.abs_rpow_of_nonneg (by linarith : 0 ≤ x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left; exact hx.le)
        have := abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re, neg_le_sub_iff_le_add, tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable : Integrable bound μ := by
    simp only [bound]
    convert! integrable_log_over_pow (r := -s.re / 2) (by linarith) Npos using 0
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1, self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c := fun (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -Real.log x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := fun w ↦ -w-1) (h' := -1) (h₂ := fun w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * Real.log x) (x := z) ?_ ?_ using 0
    · simp only [mul_neg, mul_one]; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one, mul_eq_mul_left_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball, ε, Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have := (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re, neg_re, one_re, neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  · ext a; simp only [one_div, F, f]; ring_nf
  · simp only [one_div, mul_neg, neg_mul, neg_inj, F', f]; ring_nf



lemma HasDerivAt_neg_cpow_over2 {N : ℕ} (Npos : 0 < N) (s : ℂ) :
    HasDerivAt (fun x : ℂ ↦ -(N : ℂ) ^ (-x) / 2) (-((- Real.log N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]

lemma HasDerivAt_cpow_over_var (N : ℕ) {z : ℂ} (z_ne_zero : z ≠ 0) :
    HasDerivAt (fun z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z := by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c := fun z ↦ - (N : ℂ) ^ z) (d := fun z ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * Real.log N)
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log, neg_mul, mul_neg, neg_neg]
    ring_nf
  · simp only [natCast_log, neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq, mul_one]
  · exact hasDerivAt_inv z_ne_zero

lemma HasDerivAtZeta0 {N : ℕ} (Npos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    HasDerivAt ((fun (N : ℕ) (s : ℂ) => (((∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) + (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2 + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)) : ℂ)) N) ((fun (N : ℕ) (s : ℂ) => ((∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n + (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) + Real.log N * N ^ (-s) / 2 + (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x))) : ℂ)) N s) s := by
  try dsimp only
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring_nf; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring_nf
    · exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero]; exact s_ne_one.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp
  · convert! HasDerivAt_neg_cpow_over2 Npos s using 1; simp only [natCast_log, neg_mul, neg_neg]
  · simp_rw [div_cpow_eq_cpow_neg, neg_add, ← sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| hasDerivAt_Zeta0Integral Npos reS_pos using 1

lemma HolomorphicOn_riemannZeta0 {N : ℕ} (N_pos : 0 < N) :
    DifferentiableOn ℂ ((fun (N : ℕ) (s : ℂ) => (((∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) + (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2 + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)) : ℂ)) N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt

-- MOVE TO MATHLIB near `differentiableAt_riemannZeta`
lemma HolomorphicOn_riemannZeta :
    DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} := by
  intro z hz
  simp only [mem_setOf_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt

lemma isPathConnected_aux : IsPathConnected {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  use (2 : ℂ)
  constructor
  · simp
  intro w hw; simp only [ne_eq, mem_setOf_eq] at hw
  by_cases w_im : w.im = 0
  · apply JoinedIn.trans (y := 1 + I)
    · let f : ℝ → ℂ := fun t ↦ (1 + I) * t + 2 * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re, one_re,
        I_re, add_zero, ofReal_re, one_mul, add_im, one_im, I_im, zero_add, ofReal_im, mul_zero,
        sub_zero, re_ofNat, sub_re, im_ofNat, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      refine ⟨?_, by linarith⟩
      intro h
      rw [Complex.ext_iff] at h; simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · let f : ℝ → ℂ := fun t ↦ w * t + (1 + I) * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re,
        ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, I_re, add_zero, sub_re, one_mul, add_im,
        one_im, I_im, zero_add, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      simp only [mem_setOf_eq]
      constructor
      · intro h
        refine hw.1 ?_
        rw [Complex.ext_iff] at h
        have : x = 1 := by linarith [(by apply And.right; simpa [w_im] using h : 1 - x = 0)]
        rw [Complex.ext_iff, one_re, one_im]; exact ⟨by simpa [this, w_im] using h, w_im⟩
      · by_cases hxx : x = 0
        · simp only [hxx]; linarith
        · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
          have : 0 ≤ 1 - x := by linarith
          have := hw.2
          positivity
  · let f : ℝ → ℂ := fun t ↦ w * t + 2 * (1 - t)
    have cont : Continuous f := by continuity
    apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
    simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero, re_ofNat, sub_re, one_re, im_ofNat, sub_im, one_im, sub_self,
      f]
    intro x hx; simp only [mem_Icc] at hx
    constructor
    · intro h
      rw [Complex.ext_iff] at h;
      simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · by_cases hxx : x = 0
      · simp only [hxx]; linarith
      · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
        have : 0 ≤ 1 - x := by linarith
        have := hw.2
        positivity

lemma Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    (fun (N : ℕ) (s : ℂ) => (((∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) + (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2 + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)) : ℂ)) N s = riemannZeta s := by
  let f := riemannZeta
  let g := (fun (N : ℕ) (s : ℂ) => (((∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) + (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2 + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)) : ℂ)) N
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have f_an : AnalyticOnNhd ℂ f U := by
    apply (HolomorphicOn_riemannZeta.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq, setOf_subset_setOf, and_imp, U]
    exact fun a ha _ ↦ ha
  have g_an : AnalyticOnNhd ℂ g U := (HolomorphicOn_riemannZeta0 N_pos).analyticOnNhd isOpen_aux
  have preconU : IsPreconnected U := by
    apply IsConnected.isPreconnected
    apply (IsOpen.isConnected_iff_isPathConnected isOpen_aux).mpr isPathConnected_aux
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have s_mem : s ∈ U := by simp [U, reS_pos, s_ne_one]
  convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := by
    apply mem_nhds_iff.mpr
    use {z : ℂ | 1 < z.re}
    simp only [setOf_subset_setOf, imp_self, forall_const, mem_setOf_eq, re_ofNat,
      Nat.one_lt_ofNat, and_true, true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g, zeta_eq_tsum_one_div_nat_cpow hz, riemannZeta0_apply]
  nth_rewrite 2 [neg_div]
  rw [← sub_eq_add_neg, ← ZetaSum_aux2 N_pos hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
  norm_cast

end

end CubicZetaGrowth


open Complex MeasureTheory Set

namespace CubicZetaGrowth

theorem norm_zeta_le_of_half_le {s : ℂ} (hs : 1/2 ≤ s.re) (ht : 1 ≤ s.im) :
    ‖riemannZeta s‖ ≤ 2 + ‖s‖ := by
  have hs₀ : 0 < s.re := by linarith
  have hne : s ≠ 1 := by
    intro h
    rw [h, one_im] at ht
    norm_num at ht
  rw [← Zeta0EqZeta (N := 1) (by decide) hs₀ hne, riemannZeta0_apply]
  have hn₀ : (0 : ℂ) ≠ s := by
    intro h
    rw [← h, zero_re] at hs
    norm_num at hs
  have hbase : (∑ n ∈ Finset.range (1+1), 1 / (n : ℂ)^s) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [Complex.zero_cpow hn₀.symm]
  let f (x : ℝ) : ℂ := (⌊x⌋ + 1/2 - x) * (x : ℂ) ^ (-(s+1))
  let g (x : ℝ) := (1/2 : ℝ) * x ^ (-s.re-1)
  have hdiff : ‖(1:ℂ)-s‖ ≥ 1 := by
    have h := Complex.abs_im_le_norm (1-s)
    rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, abs_of_nonneg (by linarith : 0 ≤ s.im)] at h
    exact ht.trans h
  have hdiv : ‖(-(1:ℂ)) / (1-s)‖ ≤ 1 := by
    rw [norm_div, norm_neg, norm_one]
    simpa [one_div] using inv_le_one_of_one_le₀ hdiff
  have hg : IntegrableOn g (Ioi (1:ℝ)) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1)
      (by norm_num : 0 < (1 : ℝ))).const_mul (1/2 : ℝ))
  have hf : IntegrableOn f (Ioi (1:ℝ)) := by
    simpa [f] using integrableOn_of_Zeta0_fun (N := 1) (by decide) hs₀
  have hfg : (∫ x : ℝ in Ioi 1, ‖f x‖) ≤ ∫ x : ℝ in Ioi 1, g x := by
    apply setIntegral_mono_on hf.norm hg measurableSet_Ioi
    intro x hx
    have hx₀ : 0 < x := by linarith [show 1 < x from hx]
    dsimp [f,g]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx₀, Complex.neg_re, Complex.add_re, Complex.one_re,
      show -(s.re + 1) = -s.re - 1 by ring]
    have h := ZetaSum_aux1_3 x
    rw [← Complex.norm_real] at h
    push_cast at h
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have hgi : (∫ x : ℝ in Ioi 1, g x) ≤ 1 := by
    dsimp [g]
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1)
      (by norm_num : 0 < (1:ℝ))]
    rw [Real.one_rpow]
    have he : (-s.re-1+1) = -s.re := by ring
    simp only [he, div_neg, neg_div, neg_neg, mul_one_div]
    exact (div_le_iff₀ hs₀).mpr (by nlinarith)
  rw [hbase, Nat.cast_one, Complex.one_cpow, Complex.one_cpow]
  simp only [Nat.cast_one]
  change ‖1+(-1/(1-s) + -1/2 + s * ∫ x : ℝ in Ioi 1, f x)‖ ≤ _
  have hi : ‖∫ x : ℝ in Ioi 1, f x‖ ≤ 1 := (norm_integral_le_integral_norm _).trans (hfg.trans hgi)
  calc
    _ = ‖(1/2:ℂ) + ((-1)/(1-s) + s * ∫ x : ℝ in Ioi 1, f x)‖ := by congr 1 <;> ring
    _ ≤ ‖(1/2:ℂ)‖ + (‖(-1:ℂ)/(1-s)‖ + ‖s * ∫ x : ℝ in Ioi 1, f x‖) :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ _ := by
      rw [norm_mul, norm_div, norm_one]
      norm_num
      have h := mul_le_mul_of_nonneg_left hi (norm_nonneg s)
      rw [mul_one] at h
      have hinv : ‖1-s‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hdiff
      linarith only [h,hinv]

end CubicZetaGrowth
end

section
open Complex MeasureTheory Set
open scoped Interval
open CubicPerronAnalytic

namespace CubicPerronEnvelope





theorem spectral_at_height (t y : ℝ) :
    (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) (t + y*I) = ⟨1/2-y,t⟩ := by
  apply Complex.ext <;> simp [mul_re,mul_im,sub_eq_add_neg]

theorem rotated_holomorphic {X : ℝ} (hX : 0 < X) :
    DifferentiableOn ℂ ((fun (X : ℝ) (z : ℂ) => (((fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X C R : ℝ) (z : ℂ) => (((∫ u : ℝ in -R..R, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (C + I * u)) / (2 * Real.pi)) : ℂ)) X (Real.sqrt X+1) (X/2) z) : ℂ)) X) (Icc X (2*X) ×ℂ Icc 0 (Real.sqrt X)) := by
  let C := Real.sqrt X+1
  try dsimp only
  apply DifferentiableOn.mul
  · intro z hz
    have hi : ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z).im = z.re := by simp [ mul_im]
    have hp : 0 < z.re := hX.trans_le hz.1.1
    have hd : DifferentiableAt ℂ (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z := by
      change DifferentiableAt ℂ (fun w : ℂ => (1/2:ℂ)+I*w) z
      fun_prop
    have hsz (n : ℕ) : (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z ≠ -2*n := by
      intro h
      have he := congrArg Complex.im h
      simp [hi,Complex.mul_im] at he
      linarith
    have hzz (n : ℕ) : 1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z ≠ -2*n := by
      intro h
      have he := congrArg Complex.im h
      simp [hi,Complex.mul_im] at he
      linarith
    have hpos₁ : Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) ≠ 0 := by
      rw [ne_eq, Gammaℝ_eq_zero_iff]
      rintro ⟨n,hn⟩
      exact hsz n (by simpa [neg_mul] using hn)
    have hpos₂ : Gammaℝ (1-(fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) ≠ 0 := by
      rw [ne_eq, Gammaℝ_eq_zero_iff]
      rintro ⟨n,hn⟩
      exact hzz n (by simpa [neg_mul] using hn)
    have hΓ (s : ℂ) (hs : Gammaℝ s ≠ 0) : DifferentiableAt ℂ Gammaℝ s := by
      simpa only [Pi.inv_def, inv_inv] using (differentiable_Gammaℝ_inv s).inv (inv_ne_zero hs)
    have hd₁ := (hΓ _ hpos₁).comp z hd
    have hd' : DifferentiableAt ℂ (fun w => 1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) w) z := by
      change DifferentiableAt ℂ (fun w : ℂ => 1-((1/2:ℂ)+I*w)) z
      fun_prop
    have hd₂ := (hΓ _ hpos₂).comp z hd'
    exact (hd₁.div hd₂ hpos₂).differentiableWithinAt
  · refine (perronIntegral_holomorphic (X := X) (C := C) (R := X/2)
      (by dsimp [C]; positivity) (by positivity)).mono ?_
    intro z hz
    exact ⟨hX.trans_le hz.1.1, by dsimp [C]; linarith [hz.2.2]⟩

theorem weighted_integrand {X t y r u : ℝ} (hX : 1 ≤ X) (ht : X ≤ t) (htX : t ≤ 2*X)
    (hy : 0 ≤ y) (hyX : y ≤ Real.sqrt X) (hr : 0 < r) (hyr : y ≤ r)
    (hrX : r ≤ Real.sqrt X+1) :
    let z : ℂ := t + y*I
    ‖(fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (r + u*I)‖ ≤
      ‖riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + (r + u*I))‖^2 *
        (2 * Real.exp (2*Real.pi+6+(r-y)*Real.log X-u^2/(2*X)) / (r + |u|)) := by
  let z : ℂ := t+y*I
  let w : ℂ := r+u*I
  let x : ℂ := z / ((2*Real.pi : ℝ) : ℂ)
  have heZ : z = ⟨t,y⟩ := by apply Complex.ext <;> simp [z,mul_re,mul_im]
  have heW : w = ⟨r,u⟩ := by apply Complex.ext <;> simp [w,mul_re,mul_im]
  have heS : (1/2:ℂ)+I*z = ⟨1/2-y,t⟩ := spectral_at_height t y
  have hh := CubicPerronPhase.gaussian_weight_deformed (u := u) hX ht htX hy hyX hr hyr hrX
  have hb : ‖(fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * Complex.exp (w^2/X + w*Complex.log x) / w‖ ≤
      2 * Real.exp (2*Real.pi+6+(r-y)*Real.log X-u^2/(2*X)) / (r + |u|) := by
    try dsimp only
    rw [heS,heW]
    dsimp only [x]
    rw [heZ]
    exact hh
  change ‖(fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z w‖ ≤ ‖riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z+w)‖^2 * _
  have hp : (fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z w =
      riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z+w)^2 *
        ((fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * Complex.exp (w^2/X + w*Complex.log x) / w) := by
    rw [ Complex.exp_add]
    dsimp only [x]
    ring
  rw [hp,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem connectors_uniform :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X t y a : ℝ, 2 ≤ X → X ≤ t → t ≤ 2*X →
      0 ≤ y → y ≤ Real.sqrt X → 0 < a → y ≤ a → a ≤ Real.sqrt X+1 →
      ∀ u : ℝ, |u| = X/2 →
      (∫ r in a..(Real.sqrt X+1), ‖(fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) (t+y*I) *
        (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X (t+y*I) (r+u*I)‖) ≤ M := by
  obtain ⟨B,hB,hG⟩ := CubicPerronTail.gaussian_dominates_polynomial 2 (by norm_num)
  let K := 144 * Real.exp (2*Real.pi+6)
  let M := 2*K*B
  refine ⟨M, by dsimp [M,K]; positivity, fun X t y a hX ht htX hy hyX ha hya haC u hu => ?_⟩
  let C := Real.sqrt X+1
  let z : ℂ := t+y*I
  let f (r : ℝ) := (fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (r+u*I)
  have hX₁ : 1 ≤ X := by linarith
  have hX₀ : 0 < X := by linarith
  have hCX : C ≤ 2*X := by
    dsimp [C]
    linarith only [(Real.sqrt_le_self_iff.mpr (Or.inr hX₁)), hX₁]
  have hu₁ : -(X/2) ≤ u := (abs_le.mp hu.le).1
  have hu₂ : u ≤ X/2 := (abs_le.mp hu.le).2
  have hs (r : ℝ) : (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + (r+u*I) = ⟨1/2-y+r,t+u⟩ := by
    rw [show (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z = ⟨1/2-y,t⟩ from spectral_at_height t y]
    apply Complex.ext <;> simp [mul_re,mul_im]
  have hbound (r : ℝ) (hr : r ∈ Icc a C) : ‖f r‖ ≤
      K * X * Real.exp (C*Real.log X-X/8) := by
    have hyR : y ≤ r := hya.trans hr.1
    have hr₀ := ha.trans_le hr.1
    have hRe : 1/2 ≤ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + (r+u*I)).re := by
      rw [hs]; change (1/2:ℝ) ≤ 1/2-y+r
      linarith
    have hIm : 1 ≤ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + (r+u*I)).im := by
      rw [hs]; change (1:ℝ) ≤ t+u
      linarith
    have hζ := CubicZetaGrowth.norm_zeta_le_of_half_le hRe hIm
    have hsn := Complex.norm_le_abs_re_add_abs_im ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + (r+u*I))
    rw [hs] at hsn
    change ‖(⟨1/2-y+r,t+u⟩:ℂ)‖ ≤ |1/2-y+r|+|t+u| at hsn
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hsn
    rw [hs] at hζ
    have hζX : ‖riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + (r+u*I))‖ ≤ 6*X := by
      rw [hs]
      linarith [hr.2]
    have hζ₂ := pow_le_pow_left₀ (norm_nonneg _) hζX 2
    have hd₀ : 0 < r + |u| := by positivity
    have heU : u^2 / (2*X) = X/8 := by
      rw [← sq_abs u, hu]
      field_simp <;> norm_num
    have heE : 2*Real.pi+6+(r-y)*Real.log X-u^2/(2*X) ≤
        2*Real.pi+6+(C*Real.log X-X/8) := by
      rw [heU]
      have h' := mul_le_mul_of_nonneg_right (show r-y ≤ C by linarith [hr.2]) (Real.log_nonneg hX₁)
      linarith only [h']
    have hw := weighted_integrand (u := u) hX₁ ht htX hy hyX hr₀ hyR hr.2
    change ‖f r‖ ≤ _ at hw
    calc
      _ ≤ (6*X)^2 * (2*Real.exp (2*Real.pi+6+(C*Real.log X-X/8))/(X/2)) := by
        refine hw.trans (mul_le_mul hζ₂ ?_ (by positivity) (by positivity))
        refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
        · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr heE) (by norm_num)
        · rw [hu]
          linarith
      _ = _ := by
        dsimp [K]
        rw [Real.exp_add (2*Real.pi+6)]
        field_simp
        ring
  have hlength : |C-a| ≤ 2*X := by rw [abs_of_nonneg (sub_nonneg.mpr haC)]; linarith
  have hf : IntervalIntegrable (fun r => ‖f r‖) volume a C := by
    have hz' : z.re = t := by simp [z,mul_re]
    have hR' : X/2 < z.re := by rw [hz']; linarith
    have hD := (CubicPerronShift.perronWeight_holomorphic (X := X) (b := C) ha hR').const_mul ((fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z)
    have he : MapsTo (fun r : ℝ => (r:ℂ)+u*I) (Icc a C) (Icc a C ×ℂ Icc (-(X/2)) (X/2)) := by
      intro r hr
      exact ⟨by simpa [add_re,mul_re] using hr, by simpa [add_im,mul_im] using And.intro hu₁ hu₂⟩
    have hh := (hD.continuousOn.comp
      (by fun_prop : Continuous fun r : ℝ => (r:ℂ)+u*I).continuousOn he).norm
    rw [← uIcc_of_le haC] at hh
    exact hh.intervalIntegrable
  have hI := intervalIntegral.integral_mono_on haC hf
    (intervalIntegrable_const (c := K*X*Real.exp (C*Real.log X-X/8))) hbound
  rw [intervalIntegral.integral_const, smul_eq_mul] at hI
  have hGB : Real.exp ((C+2)*Real.log X-X/8) ≤ B := hG X hX₁
  change (∫ r in a..C, ‖f r‖) ≤ _
  calc
    _ ≤ K*X*Real.exp (C*Real.log X-X/8) * |C-a| := by
      rw [abs_of_nonneg (sub_nonneg.mpr haC), mul_comm]
      exact hI
    _ ≤ K*X*Real.exp (C*Real.log X-X/8) * (2*X) :=
      mul_le_mul_of_nonneg_left hlength (by positivity)
    _ = 2*K*Real.exp ((C+2)*Real.log X-X/8) := by
      rw [show (C+2)*Real.log X-X/8 = (C*Real.log X-X/8) + (Real.log X+Real.log X) by ring,
        Real.exp_add, Real.exp_add (Real.log X), Real.exp_log hX₀]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hGB (by positivity)

theorem displaced_envelope :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X t y : ℝ, Real.exp 4 ≤ X → t ∈ Icc X (2*X) →
      y ∈ Icc 0 (Real.sqrt X) →
      let c := if y ≤ 1 then (Real.log X)⁻¹ else 0
      ‖(fun (X : ℝ) (z : ℂ) => (((fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X C R : ℝ) (z : ℂ) => (((∫ u : ℝ in -R..R, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (C + I * u)) / (2 * Real.pi)) : ℂ)) X (Real.sqrt X+1) (X/2) z) : ℂ)) X (t+y*I)‖ ≤ M*(1+∫ u in -(X/2)..X/2,
        ‖riemannZeta ((1/2:ℂ)+(c:ℂ)+I*(t+u : ℝ))‖^2/(y+c+|u|)) := by
  obtain ⟨B,hB,hCnn⟩ := connectors_uniform
  let A := 2*Real.exp (2*Real.pi+7)
  let M := A+2*B
  refine ⟨M, by dsimp [M,A]; positivity, fun X t y hX ht hy => ?_⟩
  let C := Real.sqrt X+1
  let R := X/2
  let z : ℂ := t+y*I
  let c := if y ≤ 1 then (Real.log X)⁻¹ else 0
  let a := y+c
  let G (w : ℂ) := (fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z w
  have hX₂ : 2 ≤ X := by linarith [Real.add_one_le_exp (4:ℝ)]
  have hX₁ : 1 ≤ X := by linarith
  have hX₀ : 0 < X := by linarith
  have hL₄ := (Real.le_log_iff_exp_le hX₀).2 hX
  have hL : 0 < Real.log X := by linarith
  have hc₀ : 0 ≤ c := by dsimp [c]; split_ifs <;> positivity
  have hc₁ : c ≤ 1 := by
    dsimp [c]
    split_ifs
    · exact inv_le_one_of_one_le₀ (by linarith)
    · norm_num
  have hcL : c * Real.log X ≤ 1 := by
    dsimp [c]
    split_ifs
    · rw [inv_mul_cancel₀ hL.ne']
    · simp
  have ha : 0 < a := by
    by_cases hh : y ≤ 1
    · have hc : 0 < c := by dsimp [c]; rw [if_pos hh]; positivity
      exact add_pos_of_nonneg_of_pos hy.1 hc
    · dsimp [a]
      linarith
  have hya : y ≤ a := by dsimp [a]; linarith
  have haC : a ≤ C := add_le_add hy.2 hc₁
  have hz : z.re = t := by simp [z,mul_re]
  have htR : R < z.re := by dsimp [R]; rw [hz]; linarith [ht.1]
  have hR : -R ≤ R := by dsimp [R]; linarith
  have hD : DifferentiableOn ℂ G (Icc a C ×ℂ Icc (-R) R) :=
    (CubicPerronShift.perronWeight_holomorphic ha htR).const_mul _
  have hmove := CubicPerronShift.vertical_integrals_difference haC hR hD
  have hHi (u : ℝ) (hu : |u| = R) :
      (∫ r in a..C, ‖G (r+u*I)‖) ≤ B :=
    hCnn X t y a hX₂ ht.1 ht.2 hy.1 hy.2 ha hya haC u hu
  let right := ∫ u : ℝ in -R..R, G (C+u*I)
  let left := ∫ u : ℝ in -R..R, G (a+u*I)
  have hdiff : ‖right-left‖ ≤ 2*B :=
    hmove.trans ((add_le_add (hHi (-R) (by rw [abs_neg,abs_of_nonneg (by dsimp [R]; positivity)]))
      (hHi R (abs_of_nonneg (by dsimp [R]; positivity)))).trans_eq (by ring))
  let J (u : ℝ) := ‖riemannZeta ((1/2:ℂ)+(c:ℂ)+I*(t+u : ℝ))‖^2/(a+|u|)
  have hp (u : ℝ) : (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + (a+u*I) = (1/2:ℂ)+(c:ℂ)+I*(t+u : ℝ) := by
    rw [show (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z = ⟨1/2-y,t⟩ from spectral_at_height t y]
    apply Complex.ext <;> simp [a, mul_re, mul_im] <;> ring
  have hpoint (u : ℝ) : ‖G (a+u*I)‖ ≤ A * J u := by
    have h := weighted_integrand (u := u) hX₁ ht.1 ht.2 hy.1 hy.2 ha hya haC
    have hb : 2*Real.pi+6+(a-y)*Real.log X-u^2/(2*X) ≤ 2*Real.pi+7 := by
      rw [show a-y = c by dsimp [a]; ring]
      linarith only [hcL, div_nonneg (sq_nonneg u) (show 0 ≤ 2*X by positivity)]
    change ‖G (a+u*I)‖ ≤ _ at h
    rw [hp] at h
    calc
      _ ≤ ‖riemannZeta ((1/2:ℂ)+(c:ℂ)+I*(t+u : ℝ))‖^2 * (A/(a+|u|)) :=
        h.trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb)
            (by norm_num)) (by positivity)) (by positivity))
      _ = _ := by dsimp [J]; ring
  have hJ (u : ℝ) : 0 ≤ J u := by dsimp [J]; positivity
  have hJint : IntervalIntegrable J volume (-R) R := by
    have hcont : ContinuousOn (fun u : ℝ => riemannZeta ((1/2:ℂ)+(c:ℂ)+I*(t+u : ℝ))) (Icc (-R) R) := by
      intro u hu
      have hne : (1/2:ℂ)+(c:ℂ)+I*(t+u : ℝ) ≠ 1 := by
        intro he
        have him := congrArg Complex.im he
        simp [mul_im] at him
        linarith [hu.1]
      exact ((differentiableAt_riemannZeta hne).continuousAt.comp (g := riemannZeta) (x := u)
        (by fun_prop : Continuous fun u : ℝ => (1/2:ℂ)+(c:ℂ)+I*(t+u : ℝ)).continuousAt).continuousWithinAt
    have hh : ContinuousOn J (Icc (-R) R) := by
      dsimp [J]
      exact (hcont.norm.pow 2).div (by fun_prop) (fun u _ => by positivity)
    rw [← uIcc_of_le hR] at hh
    exact hh.intervalIntegrable
  have hleft : ‖left‖ ≤ A*(∫ u in -R..R, J u) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le hR
      (Filter.Eventually.of_forall (fun u _ => hpoint u)) (hJint.const_mul A)
    rw [intervalIntegral.integral_const_mul A J] at h
    exact h
  have hJ₀ : 0 ≤ ∫ u in -R..R, J u := intervalIntegral.integral_nonneg hR (fun u _ => hJ u)
  have hπ : 1 ≤ ‖(2*Real.pi : ℂ)‖ := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hRight : (fun (X : ℝ) (z : ℂ) => (((fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X C R : ℝ) (z : ℂ) => (((∫ u : ℝ in -R..R, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (C + I * u)) / (2 * Real.pi)) : ℂ)) X (Real.sqrt X+1) (X/2) z) : ℂ)) X z = right / (2*Real.pi) := by
    try dsimp only
    dsimp [right,G]
    rw [intervalIntegral.integral_const_mul, mul_div_assoc]
    simp_rw [mul_comm I]
    rfl
  change ‖(fun (X : ℝ) (z : ℂ) => (((fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X C R : ℝ) (z : ℂ) => (((∫ u : ℝ in -R..R, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (C + I * u)) / (2 * Real.pi)) : ℂ)) X (Real.sqrt X+1) (X/2) z) : ℂ)) X z‖ ≤ M*(1+∫ u in -R..R, J u)
  rw [hRight,norm_div]
  calc
    _ ≤ ‖right‖ := div_le_self (norm_nonneg _) hπ
    _ ≤ ‖right-left‖+‖left‖ := by
      calc ‖right‖ = ‖right-left+left‖ := by rw [sub_add_cancel]
           _ ≤ _ := norm_add_le _ _
    _ ≤ 2*B+A*(∫ u in -R..R, J u) := add_le_add hdiff hleft
    _ ≤ _ := by dsimp [M]; nlinarith only [show 0 ≤ A by dsimp [A]; positivity, hB, hJ₀, mul_nonneg hB hJ₀]

end CubicPerronEnvelope
end

section
open Complex MeasureTheory Set
open scoped ComplexConjugate
open CubicPerronAnalytic CubicPerronSeries CubicPerronEnvelope

namespace CubicPerronBottom

theorem phaseRatio_real (t : ℝ) :
    (fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) t = Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) t) / conj (Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) t)) := by
  let s := (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) (t : ℂ)
  have hs : 1-s = conj s := by
    apply Complex.ext <;> simp [s,mul_re,mul_im] <;> norm_num
  have hΓ (z : ℂ) : Gammaℝ (conj z) = conj (Gammaℝ z) := by
    rw [Gammaℝ_def,Gammaℝ_def,map_mul]
    have ha : ((Real.pi:ℂ).arg) ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
      exact Real.pi_pos.ne
    rw [show (conj z)/2 = conj (z/2) by simp only [map_div₀, map_ofNat],
      show -(conj z)/2 = conj (-z/2) by simp only [map_div₀, map_neg, map_ofNat],
      Complex.Gamma_conj, Complex.cpow_conj _ _ ha, Complex.conj_ofReal]
  change Gammaℝ s / Gammaℝ (1-s) = _
  rw [hs,hΓ]

theorem phaseRatio_norm_real (t : ℝ) : ‖(fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) t‖ = 1 := by
  have hr : 0 < ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) (t : ℂ)).re := by
    simp [mul_re]
  have hf := Gammaℝ_ne_zero_of_re_pos hr
  rw [phaseRatio_real,norm_div,norm_conj,div_self (norm_ne_zero_iff.mpr hf)]

theorem bottom_comparison :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X t : ℝ, Real.exp 4 ≤ X → t ∈ Icc X (2*X) →
      ‖(fun v : ℝ =>
          let s : ℂ := 1/2+I*v
          Gammaℝ s / conj (Gammaℝ s) *
            ∑ n ∈ Finset.range ⌊v/(2*Real.pi)⌋₊,
              ((n+1).divisors.card : ℂ) * ((n+1:ℕ):ℂ) ^ (-s)) t -
        (fun (X : ℝ) (z : ℂ) => (((fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X C R : ℝ) (z : ℂ) => (((∫ u : ℝ in -R..R, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (C + I * u)) / (2 * Real.pi)) : ℂ)) X (Real.sqrt X+1) (X/2) z) : ℂ)) X t‖ ≤ M*Real.log X := by
  obtain ⟨A,hA,hA'⟩ := CubicPerronTruncation.perron_truncation_bound
  let B := 25 * ∑' k : ℕ, Real.exp (-(k : ℝ)^2 / 4 + ((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)^2
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
  refine ⟨A+B, by positivity, fun X t hX ht => ?_⟩
  have hexp₉ : 9 ≤ Real.exp 4 := by
    have h := Real.add_one_le_exp (2:ℝ)
    rw [show (4:ℝ) = 2+2 by norm_num, Real.exp_add]
    nlinarith only [h, sq_nonneg (Real.exp 2 - 3)]
  have hX₉ := hexp₉.trans hX
  have hX₁ : 1 ≤ X := by linarith
  have hX₀ : 0 < X := by linarith
  have hL : 1 ≤ Real.log X := by
    linarith [(Real.le_log_iff_exp_le hX₀).2 hX]
  have ht₀ := hX₀.trans_le ht.1
  let C := Real.sqrt X+1
  let R := X/2
  let x := t/(2*Real.pi)
  let s := (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) (t : ℂ)
  let W := ∑ n ∈ Finset.range ⌊x⌋₊, (fun (s : ℂ) (n : ℕ) => ((((n+1).divisors.card : ℂ) * ((n+1 : ℕ) : ℂ) ^ (-s)) : ℂ)) s n
  let F := (∫ u : ℝ, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X t (C+I*u)) / (2*Real.pi)
  let P := (fun (X C R : ℝ) (z : ℂ) => (((∫ u : ℝ in -R..R, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (C + I * u)) / (2 * Real.pi)) : ℂ)) X C R t
  have hCx : (1/2:ℝ) < C := by dsimp [C]; linarith [Real.sqrt_nonneg X]
  have hs : s.re = 1/2 := by simp [s,mul_re]
  have hx₁ : 1 ≤ x := by
    dsimp [x]
    apply (one_le_div (by positivity)).mpr
    linarith [Real.pi_lt_four,ht.1]
  have hxX : x ≤ X := by
    dsimp [x]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [ht.2,Real.pi_gt_three,mul_nonneg hX₀.le (show 0 ≤ Real.pi-3 by linarith [Real.pi_gt_three])]
  have htDiff : ‖F-P‖ ≤ A := by
    let J := ∫ u : ℝ, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X t (C+I*u)
    have h := hA' X t hX₁ ht.1 ht.2
    change ‖J / ((2*Real.pi : ℝ) : ℂ)-P‖ ≤ A at h
    rw [show J / ((2*Real.pi : ℝ) : ℂ) = F by
      change J / ((2*Real.pi : ℝ) : ℂ) = J / (2*Real.pi)
      push_cast <;> rfl] at h
    exact h
  have hsm := CubicSmoothingComparison.smoothing_comparison hX₉ hL hx₁ hxX hs
  have hsum := perron_full_series hX₀ hCx ht₀
  change F = _ at hsum
  have hWF : ‖W-F‖ ≤ B*Real.log X := by
    rw [hsum]
    exact hsm.trans_eq (by dsimp [B]; ring)
  have hlA : A ≤ A*Real.log X := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hA
  have hW : (fun v : ℝ =>
      let s : ℂ := 1/2+I*v
      Gammaℝ s / conj (Gammaℝ s) *
        ∑ n ∈ Finset.range ⌊v/(2*Real.pi)⌋₊,
          ((n+1).divisors.card : ℂ) * ((n+1:ℕ):ℂ) ^ (-s)) t = (fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) t * W := by
    rw [phaseRatio_real] <;> rfl
  rw [hW]
  change ‖(fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) t * W - (fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) t * P‖ ≤ _
  rw [← mul_sub,norm_mul,phaseRatio_norm_real,one_mul,
    show W-P = (W-F)+(F-P) by ring]
  exact (norm_add_le _ _).trans ((add_le_add hWF (htDiff.trans hlA)).trans_eq (by ring))

end CubicPerronBottom
end

section
open Complex Set
open scoped ComplexConjugate
open CubicPerronEnvelope

namespace CubicGaussianApproximation

theorem gaussian_approximation :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : ℝ, Real.exp 4 ≤ X →
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Icc X (2 * X) ×ℂ Icc 0 (Real.sqrt X)) ∧
      (∀ t ∈ Icc X (2 * X), ‖(fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t - F t‖ ≤ M * Real.log X) ∧
      (∀ t ∈ Icc X (2 * X), ∀ y ∈ Icc 0 (Real.sqrt X),
        let c := if y ≤ 1 then (Real.log X)⁻¹ else 0
        ‖F (t + y * I)‖ ≤ M * (1 + ∫ u in -(X / 2)..(X / 2),
          ‖riemannZeta (1 / 2 + (c : ℂ) + I * (t + u : ℝ))‖ ^ 2 / (y + c + |u|))) := by
  obtain ⟨A,hA,hbot⟩ := CubicPerronBottom.bottom_comparison
  obtain ⟨B,hB,henv⟩ := displaced_envelope
  refine ⟨A+B, by positivity, fun X hX => ⟨(fun (X : ℝ) (z : ℂ) => (((fun (z : ℂ) => ((Gammaℝ ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z) / Gammaℝ (1 - (fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z)) : ℂ)) z * (fun (X C R : ℝ) (z : ℂ) => (((∫ u : ℝ in -R..R, (fun (X : ℝ) (z w : ℂ) => ((riemannZeta ((fun (z : ℂ) => ((1 / 2 + I * z) : ℂ)) z + w) ^ 2 * Complex.exp (w * Complex.log (z / ((2 * Real.pi : ℝ) : ℂ))) * (Complex.exp (w ^ 2 / X) / w)) : ℂ)) X z (C + I * u)) / (2 * Real.pi)) : ℂ)) X (Real.sqrt X+1) (X/2) z) : ℂ)) X, ?_, ?_, ?_⟩⟩
  · exact rotated_holomorphic ((Real.exp_pos _).trans_le hX)
  · intro t ht
    have hL : 0 ≤ Real.log X := Real.log_nonneg (by linarith [Real.add_one_le_exp (4:ℝ)])
    exact (hbot X t hX ht).trans (mul_le_mul_of_nonneg_right (by linarith) hL)
  · intro t ht y hy c
    let J (u : ℝ) := ‖riemannZeta (1 / 2 + (c : ℂ) + I * (t + u : ℝ))‖ ^ 2 / (y+c+|u|)
    have hX₀ : 0 < X := (Real.exp_pos _).trans_le hX
    have hc : 0 ≤ c := by
      dsimp [c]
      split_ifs
      · have hL := (Real.le_log_iff_exp_le hX₀).2 hX
        exact inv_nonneg.mpr (by linarith)
      · exact le_rfl
    have hj (u : ℝ) : 0 ≤ J u := by dsimp [J]; positivity [hy.1]
    have hI := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
      (show -(X/2) ≤ X/2 by linarith) (fun u _ => hj u)
    exact (henv X t y hX ht hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

end CubicGaussianApproximation
end

section
open Complex MeasureTheory Set
open scoped Interval

namespace CubicClassicalInputs

theorem log_le_power_slack {X : ℝ} (hX : 0 < X) :
    Real.log X ≤ 200 * X ^ (1 / 200 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX (1 / 200 : ℝ))
  rw [Real.log_rpow hX] at h
  linarith

theorem point_box_of_strip {K : ℝ} (hK : 0 ≤ K)
    (hstrip : ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ ≤ 3 / 4 → ∀ t ≥ (1 : ℝ),
      ‖riemannZeta ((σ : ℂ) + I * t)‖ ^ 2 ≤ K * t ^ (8 / 25 : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, Real.exp 4 ≤ X →
      ∀ c ∈ Icc 0 (Real.log X)⁻¹, ∀ v ∈ Icc (X / 2) (5 * X / 2),
        ‖riemannZeta (1 / 2 + (c : ℂ) + I * v)‖ ^ 2 * Real.log X ≤
          C * X ^ (13 / 40 : ℝ) := by
  refine ⟨500 * K, by positivity, ?_⟩
  intro X hX c hc v hv
  have hx₂ : 2 ≤ X := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hx : 0 < X := by linarith
  have hL := (Real.le_log_iff_exp_le hx).2 hX
  have hc' : c ≤ 1 / 4 := hc.2.trans (by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hL)
  have hσ₁ : (1 / 2 : ℝ) ≤ 1 / 2 + c := by linarith [hc.1]
  have hσ₂ : (1 / 2 : ℝ) + c ≤ 3 / 4 := by linarith
  have hv₁ : 1 ≤ v := by linarith [hv.1]
  have h := hstrip (1 / 2 + c) hσ₁ hσ₂ v hv₁
  have hcCast : ((1 / 2 + c : ℝ) : ℂ) = 1 / 2 + (c : ℂ) := by push_cast; ring
  rw [hcCast] at h
  have hvp : v ^ (8 / 25 : ℝ) ≤ (5 / 2 : ℝ) * X ^ (8 / 25 : ℝ) := calc
    v ^ (8 / 25 : ℝ) ≤ (5 / 2 * X) ^ (8 / 25 : ℝ) :=
      Real.rpow_le_rpow (by linarith : 0 ≤ v) (by linarith [hv.2]) (by norm_num)
    _ = (5 / 2 : ℝ) ^ (8 / 25 : ℝ) * X ^ (8 / 25 : ℝ) :=
      Real.mul_rpow (by norm_num : 0 ≤ (5 / 2 : ℝ)) hx.le
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5 / 2)
        (by norm_num : (8 / 25 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) (by positivity)
  calc
    ‖riemannZeta (1 / 2 + (c : ℂ) + I * v)‖ ^ 2 * Real.log X ≤
        (K * ((5 / 2) * X ^ (8 / 25 : ℝ))) * (200 * X ^ (1 / 200 : ℝ)) :=
      mul_le_mul (h.trans (mul_le_mul_of_nonneg_left hvp hK)) (log_le_power_slack hx)
        (by linarith) (by positivity)
    _ = _ := by
      calc
        _ = 500 * K * (X ^ (8 / 25 : ℝ) * X ^ (1 / 200 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hx]; norm_num

end CubicClassicalInputs
end

section
open Complex MeasureTheory Set Filter Asymptotics
open scoped ComplexConjugate

namespace CubicZetaStrip





theorem poleClearedZeta_eq {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1) :
    (fun (s : ℂ) => ((1+(s-1)*(1/2+s*(fun (s : ℂ) => ((∫ x : ℝ in Ioi 1, (⌊x⌋ + 1/2 - x) * (x : ℂ) ^ (-s-1)) : ℂ)) s)) : ℂ)) s = (s-1)*riemannZeta s := by
  rw [← CubicZetaGrowth.Zeta0EqZeta (N := 1) (by decide) hs hne, CubicZetaGrowth.riemannZeta0_apply]
  have hs₀ : s ≠ 0 := by intro h; rw [h,zero_re] at hs; exact (lt_irrefl _) hs
  have hbase : (∑ n ∈ Finset.range (1+1), 1 / (n : ℂ)^s) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [Complex.zero_cpow hs₀]
  simp only [hbase, Nat.cast_one, Complex.one_cpow]
  have hI : (∫ x : ℝ in Ioi 1, (⌊x⌋ + 1/2 - x) * (x:ℂ)^(-(s+1))) = (fun (s : ℂ) => ((∫ x : ℝ in Ioi 1, (⌊x⌋ + 1/2 - x) * (x : ℂ) ^ (-s-1)) : ℂ)) s := by
    rw [neg_add, ← sub_eq_add_neg] <;> rfl
  rw [hI]
  try dsimp only
  have h1 : (1:ℂ)-s ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp
  ring

theorem poleClearedZeta_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun (s : ℂ) => ((1+(s-1)*(1/2+s*(fun (s : ℂ) => ((∫ x : ℝ in Ioi 1, (⌊x⌋ + 1/2 - x) * (x : ℂ) ^ (-s-1)) : ℂ)) s)) : ℂ)) s := by
  have h := CubicZetaGrowth.hasDerivAt_Zeta0Integral (N := 1) (by decide) hs
  have hr : DifferentiableAt ℂ (fun (s : ℂ) => ((∫ x : ℝ in Ioi 1, (⌊x⌋ + 1/2 - x) * (x : ℂ) ^ (-s-1)) : ℂ)) s := by
    try dsimp only
    simpa only [Nat.cast_one] using h.differentiableAt
  try dsimp only
  fun_prop

theorem remainder_conj (s : ℂ) : (fun (s : ℂ) => ((∫ x : ℝ in Ioi 1, (⌊x⌋ + 1/2 - x) * (x : ℂ) ^ (-s-1)) : ℂ)) (conj s) = conj ((fun (s : ℂ) => ((∫ x : ℝ in Ioi 1, (⌊x⌋ + 1/2 - x) * (x : ℂ) ^ (-s-1)) : ℂ)) s) := by
  try dsimp only
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  have hx₀ : 0 ≤ x := by linarith [show 1 < x from hx]
  have ha : ((x:ℂ).arg) ≠ Real.pi := by rw [Complex.arg_ofReal_of_nonneg hx₀]; exact Real.pi_pos.ne
  rw [show -(conj s)-1 = conj (-s-1) by simp,
    Complex.cpow_conj _ _ ha, Complex.conj_ofReal, map_mul]
  have he : conj ((⌊x⌋ : ℂ)+1/2-(x:ℂ)) = ((⌊x⌋ : ℂ)+1/2-(x:ℂ)) := by
    simp only [map_sub,map_add,map_intCast,map_div₀,map_one,map_ofNat,Complex.conj_ofReal]
  rw [he]

theorem riemannZeta_conj_of_pos {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1) :
    riemannZeta (conj s) = conj (riemannZeta s) := by
  have hne' : conj s ≠ 1 := by
    intro h
    apply hne
    simpa using congrArg (starRingEnd ℂ) h
  have h1 := poleClearedZeta_eq (s := conj s) (by simpa) hne'
  have h2 := congrArg (starRingEnd ℂ) (poleClearedZeta_eq hs hne)
  simp only [ remainder_conj, map_add, map_mul, map_sub, map_one,
    map_div₀, map_ofNat] at h1 h2
  exact mul_left_cancel₀ (sub_ne_zero.mpr hne') (h1.symm.trans h2)

theorem norm_zeta_le_of_half_le_abs {s : ℂ} (hs : 1/2 ≤ s.re) (ht : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 2+‖s‖ := by
  by_cases h : 0 ≤ s.im
  · rw [abs_of_nonneg h] at ht
    exact CubicZetaGrowth.norm_zeta_le_of_half_le hs ht
  · rw [abs_of_neg (lt_of_not_ge h)] at ht
    have hs₁ : 0 < s.re := by linarith
    have hn : s ≠ 1 := by intro he; rw [he,one_im] at ht; norm_num at ht
    have hζ := CubicZetaGrowth.norm_zeta_le_of_half_le (s := conj s)
      (show 1/2 ≤ (conj s).re from hs) (by simpa using ht)
    simpa [riemannZeta_conj_of_pos hs₁ hn] using hζ

end CubicZetaStrip


namespace CubicZetaStrip

/-- Polynomial growth and the Euler series propagate a critical-line power bound into the strip. -/
theorem strip_of_critical_power {θ K : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hK : 0 ≤ K)
    (hcrit : ∀ t : ℝ, ‖riemannZeta (1/2+I*(t:ℝ))‖ ≤ K*(1+|t|)^θ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ σ ∈ Icc (1/2:ℝ) (3/4), ∀ t ≥ (1:ℝ),
      ‖riemannZeta ((σ:ℂ)+I*(t:ℝ))‖ ≤ M*t^θ := by
  obtain ⟨D,hD,hD'⟩ := CubicPerronTruncation.right_zetasq_norm_bound
  let B := 2*K+1+D
  let f (z : ℂ) := (fun (s : ℂ) => ((1+(s-1)*(1/2+s*(fun (s : ℂ) => ((∫ x : ℝ in Ioi 1, (⌊x⌋ + 1/2 - x) * (x : ℂ) ^ (-s-1)) : ℂ)) s)) : ℂ)) z / (z+1)^((1+θ : ℝ) : ℂ)
  let S := Complex.re ⁻¹' Ioo (1/2:ℝ) (3/2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR (z : ℂ) (hz : 0 ≤ z.re) : 1 ≤ ‖z+1‖ := by
    have h := Complex.re_le_norm (z+1)
    simp only [add_re,one_re] at h
    linarith
  have hDom (z : ℂ) (hz : 0 ≤ z.re) : ‖z-1‖ ≤ ‖z+1‖ := by
    rw [norm_eq_sqrt_sq_add_sq,norm_eq_sqrt_sq_add_sq]
    apply Real.sqrt_le_sqrt
    simp only [add_re,add_im,sub_re,sub_im,one_re,one_im,add_zero,sub_zero]
    nlinarith
  have hIm (z : ℂ) : |z.im| ≤ ‖z+1‖ := by simpa using Complex.abs_im_le_norm (z+1)
  have hfNorm (z : ℂ) (hz : 0 < z.re) (hne : z ≠ 1) :
      ‖f z‖ = (‖z-1‖/‖z+1‖)*(‖riemannZeta z‖/‖z+1‖^θ) := by
    have hreg := poleClearedZeta_eq hz hne
    try dsimp only at hreg
    dsimp [f]
    rw [norm_div,hreg,norm_mul,Complex.norm_cpow_real,
      Real.rpow_add (show 0 < ‖z+1‖ from zero_lt_one.trans_le (hR z hz.le)), Real.rpow_one,
      div_mul_div_comm]
  have hNorm (z : ℂ) (hz : 0 < z.re) (hne : z ≠ 1) : ‖f z‖ ≤ ‖riemannZeta z‖ := by
    rw [hfNorm z hz hne]
    have h1 : ‖z-1‖/‖z+1‖ ≤ 1 :=
      (div_le_one (zero_lt_one.trans_le (hR z hz.le))).2 (hDom z hz.le)
    have h2 : ‖riemannZeta z‖/‖z+1‖^θ ≤ ‖riemannZeta z‖ :=
      div_le_self (norm_nonneg _) (Real.one_le_rpow (hR z hz.le) hθ)
    exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans_eq (one_mul _)
  have hfDiff (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ f z := by
    have hbase : z+1 ∈ Complex.slitPlane := Or.inl (by simp; linarith)
    have hne : z+1 ≠ 0 := by
      intro he
      have h := hR z hz.le
      rw [he, norm_zero] at h
      norm_num at h
    unfold f
    apply (poleClearedZeta_differentiableAt hz).div
    · exact (differentiableAt_id.add_const (1:ℂ)).cpow_const hbase
    · exact cpow_ne_zero_iff.mpr (Or.inl hne)
  have hfCl : DiffContOnCl ℂ f S := by
    constructor
    · intro z hz
      exact (hfDiff z (by have hr : 1/2 < z.re := hz.1; linarith)).differentiableWithinAt
    · intro z hz
      have hcl : closure S ⊆ Complex.re ⁻¹' Ici (1/2:ℝ) :=
        closure_minimal (fun _ hz => hz.1.le) (isClosed_Ici.preimage continuous_re)
      have h := hcl hz
      exact (hfDiff z (by change 1/2 ≤ z.re at h; linarith)).continuousAt.continuousWithinAt
  have hleft (z : ℂ) (hz : z.re = 1/2) : ‖f z‖ ≤ B := by
    have hz₀ : 0 < z.re := by rw [hz]; norm_num
    have hne : z ≠ 1 := by intro he; rw [he,one_re] at hz; norm_num at hz
    have he : z = (1/2:ℂ)+I*(z.im : ℝ) := by apply Complex.ext <;> simp [hz,mul_re,mul_im]
    have hζ := hcrit z.im
    rw [← he] at hζ
    have hpow : (1+|z.im|)^θ ≤ 2*‖z+1‖^θ := by
      calc
        _ ≤ (2*‖z+1‖)^θ := Real.rpow_le_rpow (by positivity)
          (by linarith only [hIm z,hR z hz₀.le]) hθ
        _ = (2:ℝ)^θ*‖z+1‖^θ := Real.mul_rpow (by norm_num) (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ₁).trans_eq (Real.rpow_one _))
          (by positivity)
    rw [hfNorm z hz₀ hne]
    have h1 : ‖z-1‖/‖z+1‖ ≤ 1 := (div_le_one (zero_lt_one.trans_le (hR z hz₀.le))).2 (hDom z hz₀.le)
    have h2 : ‖riemannZeta z‖/‖z+1‖^θ ≤ 2*K := by
      apply (div_le_iff₀ (by have h := hR z hz₀.le; positivity)).2
      exact hζ.trans ((mul_le_mul_of_nonneg_left hpow hK).trans_eq (by ring))
    calc
      _ ≤ 1*(2*K) := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ ≤ _ := by dsimp [B]; linarith
  have hright (z : ℂ) (hz : z.re = 3/2) : ‖f z‖ ≤ B := by
    have hz₀ : 0 < z.re := by rw [hz]; norm_num
    have hne : z ≠ 1 := by intro he; rw [he,one_re] at hz; norm_num at hz
    have hh := hD' z hz.ge
    exact (hNorm z hz₀ hne).trans (by dsimp [B]; nlinarith [sq_nonneg (‖riemannZeta z‖ - 1/2)])
  have hG : ∃ c < Real.pi / (3/2-1/2), ∃ B₀,
      f =O[comap (abs ∘ Complex.im) atTop ⊓ 𝓟 S]
        (fun z => Real.exp (B₀ * Real.exp (c*|z.im|))) := by
    refine ⟨1, by norm_num; linarith [Real.pi_gt_three], 1, ?_⟩
    apply Asymptotics.IsBigO.of_bound 4
    have h₁ : ∀ᶠ z in comap (abs ∘ Complex.im) atTop ⊓ 𝓟 S, 1 ≤ |z.im| := by
      have he : ∀ᶠ z in comap (abs ∘ Complex.im) atTop, 1 ≤ (abs ∘ Complex.im) z :=
        tendsto_comap.eventually (eventually_ge_atTop (1:ℝ))
      exact he.filter_mono inf_le_left
    have h₂ : ∀ᶠ z in comap (abs ∘ Complex.im) atTop ⊓ 𝓟 S, z ∈ S :=
      (eventually_mem_principal (s := S)).filter_mono inf_le_right
    filter_upwards [h₁,h₂] with z ht hz
    have hr₁ : 1/2 < z.re := hz.1
    have hr₂ : z.re < 3/2 := hz.2
    have hne : z ≠ 1 := by intro h; rw [h,one_im,abs_zero] at ht; norm_num at ht
    have hnorm := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos (by linarith)] at hnorm
    have hexp : |z.im|+1 ≤ Real.exp (Real.exp |z.im|) := by
      linarith [Real.add_one_le_exp |z.im|, Real.add_one_le_exp (Real.exp |z.im|)]
    simp only [one_mul,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (hNorm z (by linarith) hne).trans
      ((norm_zeta_le_of_half_le_abs hr₁.le ht).trans (by linarith))
  have hStrip (z : ℂ) (hz₁ : 1/2 ≤ z.re) (hz₂ : z.re ≤ 3/2) : ‖f z‖ ≤ B :=
    PhragmenLindelof.vertical_strip hfCl hG hleft hright hz₁ hz₂
  refine ⟨9*B, by positivity, fun σ hσ t ht => ?_⟩
  let z : ℂ := (σ:ℂ)+I*(t:ℝ)
  have hzR : z.re = σ := by simp [z,mul_re]
  have hzI : z.im = t := by simp [z,mul_im]
  have hz₀ : 0 < z.re := by rw [hzR]; linarith [hσ.1]
  have hz₁ : 1/2 ≤ z.re := hzR ▸ hσ.1
  have hz₂ : z.re ≤ 3/2 := hzR ▸ hσ.2.trans (by norm_num)
  have hne : z ≠ 1 := by intro h; rw [h,one_im] at hzI; linarith
  have hfind := hStrip z hz₁ hz₂
  have hreg := poleClearedZeta_eq hz₀ hne
  try dsimp only at hreg
  dsimp [f] at hfind
  rw [norm_div,hreg,norm_mul,Complex.norm_cpow_real] at hfind
  have hplus : ‖z+1‖ ≤ 3*t := by
    have h := Complex.norm_le_abs_re_add_abs_im (z+1)
    simp only [add_re,add_im,one_re,one_im,add_zero,hzR,hzI] at h
    rw [abs_of_nonneg (by linarith [hσ.1]), abs_of_nonneg (by linarith)] at h
    linarith [hσ.2]
  have hminus : t ≤ ‖z-1‖ := by
    have h := Complex.abs_im_le_norm (z-1)
    simpa [hzI,abs_of_nonneg (show 0 ≤ t by linarith)] using h
  have hpow : ‖z+1‖^(1+θ) ≤ 9*t^(1+θ) := by
    calc
      _ ≤ (3*t)^(1+θ) := Real.rpow_le_rpow (norm_nonneg _) hplus (by linarith)
      _ = (3:ℝ)^(1+θ)*t^(1+θ) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (show 1+θ ≤ (2:ℝ) by linarith)).trans_eq
          (by norm_num)) (by positivity)
  have hmul : ‖riemannZeta z‖*t ≤ B*(9*t^(1+θ)) := by
    calc
      _ ≤ ‖z-1‖*‖riemannZeta z‖ := by
        rw [mul_comm ‖riemannZeta z‖ t]
        exact mul_le_mul_of_nonneg_right hminus (norm_nonneg _)
      _ ≤ _ := ((div_le_iff₀ (by have h := hR z hz₀.le; positivity)).1 hfind).trans
        (mul_le_mul_of_nonneg_left hpow hB)
  have hl := (le_div_iff₀ (show 0 < t by linarith)).2 hmul
  rw [Real.rpow_add (by linarith : 0 < t), Real.rpow_one] at hl
  exact hl.trans_eq (by
    have ht₀ : t ≠ 0 := by linarith
    field_simp <;> ring)

theorem critical_bound_extension {θ K : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K)
    (hcrit : ∀ t ≥ (1:ℝ), ‖riemannZeta (1/2+I*(t:ℝ))‖ ≤ K*t^θ) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ t : ℝ, ‖riemannZeta (1/2+I*(t:ℝ))‖ ≤ K'*(1+|t|)^θ := by
  let z (t : ℝ) : ℂ := 1/2+I*(t:ℝ)
  let f (t : ℝ) := ‖riemannZeta (z t)‖
  have hz₀ (t : ℝ) : 0 < (z t).re := by simp [z,mul_re]
  have hne (t : ℝ) : z t ≠ 1 := by
    intro he
    have hr := congrArg Complex.re he
    norm_num [z,mul_re] at hr
  have hfc : Continuous f := by
    have hc : Continuous (fun t : ℝ => riemannZeta (z t)) := by
      rw [continuous_iff_continuousAt]
      intro t
      exact (differentiableAt_riemannZeta (hne t)).continuousAt.comp (g := riemannZeta)
        (x := t) (by unfold z; fun_prop : Continuous z).continuousAt
    exact hc.norm
  obtain ⟨A,hA⟩ : BddAbove (f '' Icc (-1:ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hfc.continuousOn).bddAbove
  let M := max K (max A 0)
  have hM : 0 ≤ M := hK.trans (le_max_left _ _)
  refine ⟨M,hM,fun t => ?_⟩
  change f t ≤ M*(1+|t|)^θ
  by_cases ht : 1 ≤ |t|
  · have hf : f t ≤ K*|t|^θ := by
      by_cases ht₀ : 0 ≤ t
      · rw [abs_of_nonneg ht₀] at ht ⊢
        exact hcrit t ht
      · rw [abs_of_neg (lt_of_not_ge ht₀)] at ht ⊢
        have he : z t = conj (z (-t)) := by apply Complex.ext <;> simp [z,mul_re,mul_im]
        dsimp only [f]
        rw [he,riemannZeta_conj_of_pos (hz₀ (-t)) (hne (-t)),norm_conj]
        exact hcrit (-t) ht
    exact hf.trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow (abs_nonneg _) (by linarith) hθ) (by positivity) hM)
  · have ht' : t ∈ Icc (-1:ℝ) 1 := abs_le.mp (le_of_not_ge ht)
    have hf : f t ≤ A := hA (mem_image_of_mem f ht')
    have hpow : 1 ≤ (1+|t|)^θ := Real.one_le_rpow (by linarith [abs_nonneg t]) hθ
    exact hf.trans ((le_max_left A 0).trans ((le_max_right K _).trans
      ((mul_one M).symm.trans_le (mul_le_mul_of_nonneg_left hpow hM))))

theorem point_box_of_critical_power {K : ℝ} (hK : 0 ≤ K)
    (hcrit : ∀ t ≥ (1:ℝ), ‖riemannZeta (1/2+I*(t:ℝ))‖ ≤ K*t^(4/25:ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, Real.exp 4 ≤ X →
      ∀ c ∈ Icc 0 (Real.log X)⁻¹, ∀ v ∈ Icc (X / 2) (5 * X / 2),
        ‖riemannZeta (1 / 2 + (c : ℂ) + I * v)‖ ^ 2 * Real.log X ≤ C * X ^ (13 / 40 : ℝ) := by
  obtain ⟨K',hK',hc⟩ := critical_bound_extension (by norm_num) hK hcrit
  obtain ⟨M,hM,h⟩ := strip_of_critical_power (by norm_num) (by norm_num) hK' hc
  apply CubicClassicalInputs.point_box_of_strip (K := M^2) (sq_nonneg _)
  intro σ hσ₀ hσ₁ t ht
  have hb := pow_le_pow_left₀ (norm_nonneg _) (h σ ⟨hσ₀,hσ₁⟩ t ht) 2
  refine hb.trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (t^(4/25:ℝ)) 2, ← Real.rpow_mul (by linarith : 0 ≤ t)]
  norm_num

end CubicZetaStrip
end

end

open Complex MeasureTheory Set Filter Topology

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H2_R2

/-- A critical-line subconvexity bound with slack over the exponent 13/84. -/
def H1 : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≥ (1 : ℝ),
    ‖riemannZeta (1/2 + I * (t : ℝ))‖ ≤ K * t ^ (4/25 : ℝ)

/-- The local second moment bound from the critical-line mean-square error formula. -/
def H2 : Prop :=
  ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ X : ℝ, Real.exp 4 ≤ X →
    ∀ t ∈ Icc X (2 * X), ∀ U ∈ Icc 0 (X / 2),
      (∫ u in -U..U, ‖riemannZeta (1 / 2 + I * (t + u : ℝ))‖ ^ 2) ≤
        C₂ * (X ^ (17 / 50 : ℝ) + Real.log X * U)

theorem conditional_cubic (h₁ : H1) (h₂ : H2) :
    Tendsto (fun T => (∫ t : ℝ in (0 : ℝ)..T, (((fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t) ^ 3).re) /
      (T * Real.log T ^ 9)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hcrit⟩ := h₁
  obtain ⟨C₁, hC₁, h₁⟩ := CubicZetaStrip.point_box_of_critical_power hK hcrit
  obtain ⟨C₂, hC₂, h₂⟩ := h₂
  obtain ⟨C₃, hC₃, h₃⟩ := CubicGaussianApproximation.gaussian_approximation
  let D := C₃ * (1 + 6 * C₂)
  let U := 1 + C₃ * (1 + 12 * C₁ + 2 * C₂)
  let C := C₃ * (648 + 3 * C₃ ^ 2) + ((D + U)^3 + 8 * D^3 + 12 * U^3)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hexp : 2 ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hi {g : ℂ → ℝ} (hg : Continuous g) (a b : ℝ) :
      IntervalIntegrable (fun t => g ((fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t)) volume a b := CubicSharp.integrable_composition hg a b
  have hloc (X B : ℝ) (hX : Real.exp 4 ≤ X) (hXB : X ≤ B) (hB : B ≤ 2 * X) :
      ‖∫ t in X..B, (fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t ^ 3‖ ≤ C * X * Real.log X ^ 6 := by
    have hX₂ := hexp.trans hX
    have hX₁ : 1 ≤ X := by linarith
    have hX₀ : 0 < X := by linarith
    have hL := (Real.le_log_iff_exp_le hX₀).2 hX
    have hL₁ : 1 ≤ Real.log X := by linarith
    obtain ⟨F, hF, hclose, henv⟩ := h₃ X hX
    have hSub : Icc X B ⊆ Icc X (2*X) := fun t ht => ⟨ht.1, ht.2.trans hB⟩
    have hF' : DifferentiableOn ℂ F (Icc X B ×ℂ Icc 0 (Real.sqrt X)) :=
      hF.mono (fun z hz => ⟨hSub hz.1, hz.2⟩)
    have hcont : ContinuousOn (fun t : ℝ => F t) (Icc X B) := by
      apply hF'.continuousOn.comp Complex.continuous_ofReal.continuousOn
      intro t ht
      exact ⟨by simpa using ht, by simp⟩
    have hU₁ : C₃ * (1 + 12 * C₁) ≤ U := by dsimp [U]; nlinarith [mul_nonneg hC₃ hC₂]
    have hU₂ : C₃ * (2 * C₂) ≤ U := by
      dsimp [U]
      nlinarith [mul_nonneg hC₃ hC₁]
    have hpow₁ : 1 ≤ X ^ (13 / 40 : ℝ) := Real.one_le_rpow hX₁ (by norm_num)
    have hpow₂ : X ^ (13 / 40 : ℝ) ≤ X ^ (17 / 50 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num)
    have hedges (t : ℝ) (ht : t ∈ Icc X B) (y : ℝ) (hy : y ∈ Ioc 0 (Real.sqrt X)) :
        ‖F (t + y * I)‖ ≤ D * Real.log X ^ 2 +
          min (U * X ^ (13 / 40 : ℝ)) (U * X ^ (17 / 50 : ℝ) / y) := by
      let d := if y ≤ 1 then (Real.log X)⁻¹ else 0
      let J := ∫ u in -(X / 2)..(X / 2),
        ‖riemannZeta (1 / 2 + (d : ℂ) + I * (t + u : ℝ))‖ ^ 2 / (y + d + |u|)
      have he := henv t (hSub ht) y ⟨hy.1.le, hy.2⟩
      change ‖F (t + y * I)‖ ≤ C₃ * (1 + J) at he
      have hj := CubicEdges.critical_kernel_bounds hX₂ hL (hSub ht) hy.1.le hC₁ hC₂
        (h₁ X hX) (h₂ X hX t (hSub ht))
      change J ≤ _ ∧ (1 < y → J ≤ _) at hj
      have hM : ‖F (t + y * I)‖ ≤ U * X ^ (13 / 40 : ℝ) := by
        calc
          _ ≤ C₃ * (1 + 12 * C₁ * X ^ (13 / 40 : ℝ)) :=
            he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hj.1) hC₃)
          _ ≤ (C₃ * (1 + 12 * C₁)) * X ^ (13 / 40 : ℝ) := by nlinarith only [mul_le_mul_of_nonneg_left hpow₁ hC₃]
          _ ≤ _ := mul_le_mul_of_nonneg_right hU₁ (by positivity)
      have hA : ‖F (t + y * I)‖ ≤ D * Real.log X ^ 2 + U * X ^ (17 / 50 : ℝ) / y := by
        by_cases hy₁ : y ≤ 1
        · have h1 : U * X ^ (17 / 50 : ℝ) ≤ U * X ^ (17 / 50 : ℝ) / y :=
            (le_div_iff₀ hy.1).2 ((mul_le_mul_of_nonneg_left hy₁ (by positivity)).trans_eq (mul_one _))
          have h2 := hM.trans (mul_le_mul_of_nonneg_left hpow₂ hU.le) |>.trans h1
          linarith only [h2, show 0 ≤ D * Real.log X ^ 2 by positivity]
        · have hb := hj.2 (lt_of_not_ge hy₁)
          calc
            _ ≤ C₃ * (1 + (2 * C₂ * X ^ (17 / 50 : ℝ) / y + 6 * C₂ * Real.log X ^ 2)) :=
              he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) hC₃)
            _ = C₃ * (1 + 6 * C₂ * Real.log X ^ 2) + (C₃ * (2 * C₂)) * X ^ (17 / 50 : ℝ) / y := by ring
            _ ≤ _ := add_le_add
              (by
                dsimp [D]
                nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ hL₁ : 1 ≤ Real.log X ^ 2) hC₃])
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hU₂ (by positivity)) hy.1.le)
      have hm : ‖F (t + y * I)‖ - D * Real.log X ^ 2 ≤
          min (U * X ^ (13 / 40 : ℝ)) (U * X ^ (17 / 50 : ℝ) / y) :=
        le_min (by linarith [show 0 ≤ D * Real.log X ^ 2 by positivity]) (by linarith)
      linarith only [hm]
    have hs := CubicLocal.approximate_cube hX₀ hL₁ hXB hB hC₃ hcont
      (fun t ht => hclose t (hSub ht))
    have he := CubicLocal.contour_cube hX₁ hL₁ hXB hB hD hU hF' hedges
    let a := ∫ t in X..B, (fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t ^ 3
    let b := ∫ t : ℝ in X..B, F t ^ 3
    change ‖a‖ ≤ _
    calc
      ‖a‖ = ‖a - b + b‖ := by rw [sub_add_cancel]
      _ ≤ ‖a - b‖ + ‖b‖ := norm_add_le _ _
      _ ≤ _ := by dsimp [C]; nlinarith only [hs, he]
  have hiRe (a b : ℝ) : IntervalIntegrable (fun t => (((fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t)^3).re) volume a b :=
    hi (g := fun v : ℂ => (v ^ 3).re) (by fun_prop) a b
  have hlocRe (a b : ℝ) (ha : Real.exp 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a) :
      ‖∫ t in a..b, (((fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t)^3).re‖ ≤ C * a * Real.log a ^ 6 := by
    have hi₀ : IntervalIntegrable (fun t => ((fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t)^3) volume a b :=
      CubicSharp.integrable_composition (g := fun v : ℂ => v ^ 3) (by fun_prop) a b
    have hRe := Complex.reCLM.intervalIntegral_comp_comm hi₀
    change (∫ t in a..b, (((fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t)^3).re) = (∫ t in a..b, ((fun t : ℝ =>
    let s : ℂ := 1 / 2 + I * t
    Gammaℝ s / conj (Gammaℝ s) *
      ∑ i ∈ Finset.range ⌊t / (2 * Real.pi)⌋₊,
        ((i + 1).divisors.card : ℂ) * ((i + 1 : ℕ) : ℂ) ^ (-s)) t)^3).re at hRe
    rw [hRe, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hloc a b ha hab hb)
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
    CubicAsymptotic.normalized_integral_tendsto_zero (by linarith : 1 ≤ Real.exp 4) hC hiRe hlocRe

theorem main : H1 → H2 → OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1.H2 :=
  conditional_cubic

end OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H2_R2
