import OMAStatements.S_mo_79879
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# MathOverflow 79879

Choose a small set of distinct interval primes whose subset products cover a subgroup.
A bound on that subgroup's index gives a correction to the desired residue class
using a dyadic prime power. The total logarithmic cost of the deleted factors
is sublinear. The prime number theorem gives the weight of the interval primes.

The Chebyshev limit below uses a backport of the Wiener–Ikehara proof from
Mathlib commit 99fb99cb24fb9e339255260a2090c4770563fa43. The source and author
notices identify the imported arguments and the compatibility adaptations.
-/

section

open Filter Set MeasureTheory Real Finset Function
open scoped Topology ContDiff
open intervalIntegral

-- Adapted from Mathlib, Mathlib/Analysis/Calculus/ContDiff/Basic.lean.
-- Copyright (c) 2019 Sébastien Gouëzel. Released under the Apache 2.0 license.
-- Authors: Sébastien Gouëzel, Floris van Doorn.
private lemma HasCompactSupport.exists_bound_iteratedFDeriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : HasCompactSupport f) (hf' : ContDiff ℝ ∞ f) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ m, ∀ y, ‖_root_.iteratedFDeriv ℝ i f y‖ ≤ C := by
  have key i : ∃ C, ∀ y, ‖_root_.iteratedFDeriv ℝ i f y‖ ≤ C :=
    (hf'.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (hf.iteratedFDeriv i)
  choose A hA using key
  refine ⟨max 0 ((Finset.range (m + 1)).sup' ⟨0, by simp⟩ A), le_max_left _ _,
    fun i hi y ↦ (hA i y).trans ((Finset.le_sup' A ?_).trans (le_max_right _ _))⟩
  exact Finset.mem_range.mpr (by omega)

-- Adapted from Mathlib, Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean.
-- Copyright (c) 2021 Anatole Dedecker. Released under the Apache 2.0 license.
-- Authors: Anatole Dedecker, Bhavik Mehta.
private lemma integrable_comp_exp_port (g : ℝ → ℝ) :
    Integrable (fun x ↦ exp x • g (exp x)) ↔ IntegrableOn g (Ioi 0) := by
  rw [← integrableOn_univ, ← range_exp, ← image_univ]
  symm
  simpa using integrableOn_image_iff_integrableOn_abs_deriv_smul
    .univ (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g

private lemma integrableOn_comp_log_Ioi_zero (g : ℝ → ℝ) :
    IntegrableOn (fun x ↦ x⁻¹ • g (log x)) (Ioi 0) ↔ Integrable g := by
  simpa using (integrable_comp_exp_port (fun x ↦ x⁻¹ • g (log x))).symm

-- Adapted from Mathlib, Mathlib/Analysis/SumIntegralComparisons.lean.
-- Copyright (c) 2022 Kevin H. Wilson. Released under the Apache 2.0 license.
-- Authors: Kevin H. Wilson, Alastair Irving.
private theorem AntitoneOn.sum_le_integral_of_integrableOn {x₀ : ℝ} {a : ℕ}
    {f : ℝ → ℝ} (hf : AntitoneOn f (Ioc x₀ (x₀ + a)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + a))) :
    ∑ i ∈ .range a, f (x₀ + ↑(i + 1)) ≤ ∫ x in x₀..x₀ + a, f x := by
  have hii (i : ℕ) (hi : i + 1 ≤ a) : IntervalIntegrable f volume (x₀ + i) (x₀ + ↑(i + 1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by simp)).2 <|
      hfi.mono_set (Icc_subset_Icc (le_add_of_nonneg_right (Nat.cast_nonneg i))
        (add_le_add (le_refl x₀) (by exact_mod_cast hi)))
  calc
    _ = ∑ i ∈ .range a, ∫ _ in x₀ + i..x₀ + ↑(i + 1), f (x₀ + ↑(i + 1)) := by simp
    _ ≤ ∑ i ∈ .range a, ∫ x in x₀ + i..x₀ + ↑(i + 1), f x := by
      gcongr with i hi
      rw [Finset.mem_range, ← Nat.add_one_le_iff] at hi
      have hInterval := hii _ hi
      rify at hi hInterval ⊢
      exact integral_mono_on_of_le_Ioo (by simp) (by simp) hInterval
        (fun _ _ ↦ by apply hf <;> grind)
    _ = _ := by
      convert sum_integral_adjacent_intervals hii
      simp [-Nat.cast_add]

-- Adapted from Mathlib, Mathlib/Algebra/Order/Chebyshev.lean.
-- Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. Released under the Apache 2.0 license.
private theorem Finset.sum_mul_le_sum_mul_of_sum_range_le {f c g : ℕ → ℝ} {n : ℕ}
    (hfc : ∀ k ≤ n, ∑ i ∈ range k, f i ≤ ∑ i ∈ range k, c i) (hg₀ : 0 ≤ g)
    (hg : AntitoneOn g (Iio n)) :
    ∑ i ∈ range n, f i * g i ≤ ∑ i ∈ range n, c i * g i := by
  have hD (k : ℕ) (hk : k ≤ n) : 0 ≤ ∑ i ∈ range k, (c i - f i) := by
    simpa [sub_nonneg] using hfc k hk
  rw [← sub_nonneg, ← sum_sub_distrib]
  simp_rw [← sub_mul, mul_comm _ (g _), ← smul_eq_mul,
    Finset.sum_range_by_parts g (fun i ↦ c i - f i) n, smul_eq_mul]
  rw [sub_nonneg]
  refine (sum_nonpos fun i hi ↦ ?_).trans (mul_nonneg (hg₀ (n - 1)) (hD n le_rfl))
  have hi' : i < n - 1 := mem_range.1 hi
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 (hg (mem_Iio.2 (by omega)) (mem_Iio.2 (by omega)) (Nat.le_succ i)))
    (hD (i + 1) (by omega))

-- Adapted from Mathlib, Mathlib/Geometry/Manifold/PartitionOfUnity.lean.
-- Copyright (c) 2021 Yury Kudryashov. Released under the Apache 2.0 license.
private theorem exists_contDiff_support_eq_eq_one_iff {s t : Set ℝ}
    (hs : IsOpen s) (ht : IsClosed t) (h : t ⊆ s) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ range f ⊆ Icc 0 1 ∧ support f = s ∧
      ∀ x, x ∈ t ↔ f x = 1 := by
  obtain ⟨f, hf_s, hf_diff, hf_range⟩ := hs.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨g, hg_s, hg_diff, hg_range⟩ := ht.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hf₀ (x : ℝ) : 0 ≤ f x := (hf_range (mem_range_self x)).1
  have hg₀ (x : ℝ) : 0 ≤ g x := (hg_range (mem_range_self x)).1
  have hpos (x : ℝ) : 0 < f x + g x := by
    by_cases hx : x ∈ t
    · have hfx : f x ≠ 0 := by rw [← mem_support, hf_s]; exact h hx
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hf₀ x) hfx.symm) (hg₀ x)
    · have hgx : g x ≠ 0 := by rwa [← mem_support, hg_s, mem_compl_iff]
      exact add_pos_of_nonneg_of_pos (hf₀ x) (lt_of_le_of_ne (hg₀ x) hgx.symm)
  refine ⟨fun x ↦ f x / (f x + g x), hf_diff.div (hf_diff.add hg_diff) (fun x ↦ (hpos x).ne'),
    ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨div_nonneg (hf₀ x) (hpos x).le,
      (div_le_one (hpos x)).2 (le_add_of_nonneg_right (hg₀ x))⟩
  · ext x
    rw [mem_support, div_ne_zero_iff]
    simp [(hpos x).ne', ← mem_support, hf_s]
  · intro x
    rw [div_eq_one_iff_eq (hpos x).ne', left_eq_add, ← notMem_support, hg_s, notMem_compl_iff]

end

section

open Real MeasureTheory Set

-- Mathlib, Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean.
-- Copyright (c) 2023 David Loeffler. Released under the Apache 2.0 license.
private lemma integral_cexp_neg_mul_Ioi_neg_log {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (-log x), Complex.exp (-s * u) = (x : ℂ) ^ s / s := by
  rw [integral_exp_mul_complex_Ioi (by simpa using hs), neg_div_neg_eq,
    Complex.cpow_def_of_ne_zero (mod_cast hx.ne'), Complex.ofReal_neg, neg_mul_neg,
    Complex.ofReal_log hx.le, mul_comm s]


end

section

-- Backported from Mathlib 99fb99cb24fb9e339255260a2090c4770563fa43
-- Mathlib/Analysis/Distribution/SchwartzSpace/CompactSupport.lean

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/



/-!
# Compactly supported functions are dense in Schwartz space

This file shows that the compactly supported Schwartz functions are dense in `𝓢(E, F)`, by
multiplying a Schwartz function by a rescaled smooth cutoff.

## Main statements

* `SchwartzMap.tendsto_smulLeftCLM_comp_smul`: if `φ` is smooth, compactly supported, and equal
  to `1` near the origin, then `(fun x ↦ φ (ε • x)) • f → f` in the Schwartz topology as `ε → 0`.
* `SchwartzMap.dense_hasCompactSupport`: compactly supported Schwartz functions are dense.
-/

noncomputable section

open scoped Topology ContDiff
open Filter Metric Real Finset Function

namespace SchwartzMap

variable {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφ1 : φ =ᶠ[𝓝 0] 1)
  (f : 𝓢(E, F))

include hφ hφc hφ1 in
/-- Multiplying a Schwartz function `f` by the rescaled cutoff `fun x ↦ φ (ε • x)` converges to
`f` in each Schwartz seminorm as `ε → 0`, when `φ` is smooth, compactly supported, and equal to
`1` near the origin. -/
lemma tendsto_seminorm_smulLeftCLM_comp_smul_sub (k n : ℕ) :
    Tendsto
      (fun ε : ℝ ↦ (smulLeftCLM F (fun x ↦ φ (ε • x)) f - f).seminorm ℝ k n) (𝓝 0) (𝓝 0) := by
  obtain ⟨r, hr, hφr⟩ := eventually_nhds_iff_ball.mp hφ1
  obtain ⟨A, hA0, hA⟩ := hφc.exists_bound_iteratedFDeriv hφ n
  have hψ : ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i (fun z ↦ φ z - 1) y‖ ≤ A + 1 := by
    rintro (- | i) hi y
    · grind [norm_iteratedFDeriv_zero, norm_sub_le, norm_one, hA 0 hi y]
    · rw [fun_iteratedFDeriv_sub_apply (hφ.contDiffAt.of_le (mod_cast le_top)) contDiffAt_const,
        iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero]
      linarith [hA _ hi y]
  refine squeeze_zero' (g := fun ε ↦
      ‖ε‖ * (∑ i ∈ range (n + 1), n.choose i * (A + 1) * f.seminorm ℝ (k + 1) (n - i)) / r)
    (.of_forall fun _ ↦ apply_nonneg _ _) ?_
    (by simpa only [zero_mul, zero_div] using (tendsto_norm_zero.mul_const _).div_const r)
  filter_upwards [closedBall_mem_nhds (0 : ℝ) one_pos] with ε hε
  have hg : ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ φ (ε • y) - 1) x‖ ≤ A + 1 := by
    intro i hi x
    rw [iteratedFDeriv_comp_const_smul (f := fun z ↦ φ z - 1) _
      ((hφ.sub contDiff_const).of_le (mod_cast le_top)), norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hε))).trans (hψ i hi _)
  have hsmul : ⇑(smulLeftCLM F (fun x ↦ φ (ε • x)) f - f) = fun x ↦ (φ (ε • x) - 1) • f x := by
    ext x
    simp [show (fun x ↦ φ (ε • x)).HasTemperateGrowth by fun_prop, sub_smul]
  refine seminorm_le_bound ℝ k n _ (by positivity) fun x ↦ ?_
  rw [hsmul, le_div_iff₀ hr]
  rcases lt_or_ge ‖ε • x‖ r with hx | hx
  · have : (fun y ↦ (φ (ε • y) - 1) • f y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_ball.preimage (continuous_const_smul ε)).mem_nhds
        (mem_ball_zero_iff.mpr hx)] with y hy
      simp [hφr (ε • y) hy]
    calc
      _ = (0 : ℝ) := by simp [(this.iteratedFDeriv ℝ n).eq_of_nhds]
      _ ≤ _ := by positivity
  · rw [norm_smul] at hx
    calc
      _ ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ (φ (ε • y) - 1) • f y) x‖ * (‖ε‖ * ‖x‖) := by
          gcongr
      _ ≤ ‖ε‖ * ∑ i ∈ range (n + 1), n.choose i *
            ‖iteratedFDeriv ℝ i (fun y ↦ φ (ε • y) - 1) x‖ *
            (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) f x‖) := by
          grw [norm_iteratedFDeriv_smul_le (by fun_prop) (f.smooth ⊤) x (mod_cast le_top)]
          simp only [mul_sum, sum_mul]
          exact (sum_congr rfl fun _ _ ↦ by ring).le
      _ ≤ _ := by
          gcongr with i hi
          · exact hg i (by grind) x
          · exact le_seminorm ℝ _ _ f x

include hφ hφc hφ1 in
/-- As `ε → 0`, multiplying `f` by the rescaled cutoff `fun x ↦ φ (ε • x)` converges to `f` in
the Schwartz topology, for any smooth, compactly supported `φ` equal to `1` near the origin. -/
theorem tendsto_smulLeftCLM_comp_smul :
    Tendsto (fun ε : ℝ ↦ smulLeftCLM F (fun x ↦ φ (ε • x)) f) (𝓝 0) (𝓝 f) := by
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k, n⟩ δ hδ
  simpa using (tendsto_seminorm_smulLeftCLM_comp_smul_sub hφ hφc hφ1 f k n).eventually
    (isOpen_Iio.mem_nhds hδ)

/-- Compactly supported Schwartz functions are dense in `𝓢(E, F)`. -/
theorem dense_hasCompactSupport [FiniteDimensional ℝ E] :
    Dense {f : 𝓢(E, F) | HasCompactSupport (f : E → F)} := by
  intro f
  set b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩ with hb
  refine mem_closure_of_tendsto ((tendsto_smulLeftCLM_comp_smul b.contDiff b.hasCompactSupport
    b.eventuallyEq_one f).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hcs : HasCompactSupport (fun x ↦ b (ε • x)) := b.hasCompactSupport.comp_smul hε
  rw [smulLeftCLM_apply <| hcs.hasTemperateGrowth <| b.contDiff.comp <| contDiff_const_smul _]
  exact hcs.smul_right

end SchwartzMap

end

section

-- Backported from Mathlib 99fb99cb24fb9e339255260a2090c4770563fa43
-- Mathlib/NumberTheory/LSeries/WienerIkehara.lean

/-
Copyright (c) 2026 The PrimeNumberTheoremAnd contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jose Francisco Antonio Balderas, Vincent Beffara, Alex Kontorovich, Terence Tao,
  Ruben Van de Velde, Arend Mellendijk, Alastair Irving
-/



/-!
# The Wiener-Ikehara Tauberian theorem

Let `f : ℕ → ℝ` be non-negative with `∑ n ≤ x, f n ≪ x`, whose `L`-series `F` extends
continuously to `Re s ≥ 1` after subtracting `A / (s - 1)`.  Then
`∑ n < N, f n = A * N + o(N)`.

The classical theorem does not need the bound `∑ n ≤ x, f n ≪ x`, only the convergence of `F(s)`
for `Re s > 1` (which the bound implies); it is assumed here because it simplifies the proof.

## Main results

* `WienerIkehara.tendsto_sum_div`, `WienerIkehara.tendsto_sum_range_div`: the Wiener-Ikehara
Tauberian theorem, summing over reals `n ≤ x` and over naturals `n < N` respectively.
* `WienerIkehara.tendsto_sum_div_smooth`, `WienerIkehara.tendsto_sum_div_smooth_real`: versions
for smooth cutoffs.

## Proof outline

Writing `ψ̂` for the Fourier transform, the proof studies `S f A σ ψ̂ x`, the difference
between `∑' n, term f σ n * ψ̂ (log (n / x) / (2 * π))` and its polar counterpart.  Rewriting both
halves as Fourier integrals (`sum_term_mul_fourier_eq`, `integral_exp_mul_fourier_eq`) cancels the
pole and expresses `S` through `G` (`sum_term_mul_sub_mul_integral_eq`); letting `σ → 1`
and applying the Riemann-Lebesgue lemma gives `S f A 1 ψ̂ x → 0`, first for compactly supported
test functions (`tendsto_S_one_fourier_of_hasCompactSupport`) and then for all Schwartz
functions (`tendsto_S_one_fourier`).
Surjectivity of the Fourier transform on Schwartz space upgrades this to a smoothed form of the
theorem (`tendsto_sum_div_smooth_real`), and non-negativity of `f` together with a smooth Urysohn
lemma (`exists_cutoff`) replaces the smooth cutoff by the indicator of
an interval, whence the theorem (`tendsto_sum_div`).

This file is adapted from the `PrimeNumberTheoremAnd` project.
-/

noncomputable section

open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform LSeries Asymptotics SchwartzMap
  Function
open scoped Topology ContDiff ComplexConjugate

namespace SchwartzMap

variable (ψ : 𝓢(ℝ, ℂ)) (u : ℝ)

/-- In the arguments of this file, it is convenient to isolate a bespoke seminorm for
Schwartz functions that controls the decay of their Fourier transform. -/
private def Q : ℝ := (𝓕 ψ).seminorm ℝ 0 0 + (𝓕 ψ).seminorm ℝ 2 0

private lemma Q_nonneg : 0 ≤ ψ.Q := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)

private lemma continuous_Q : Continuous Q :=
  (((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (0, 0)).comp (by fun_prop)).add
    (((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (2, 0)).comp (by fun_prop))

private lemma norm_fourier_le_Q_mul : ‖𝓕 ψ u‖ ≤ ψ.Q * (1 + u ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2), Q]
  have h := norm_pow_mul_le_seminorm ℝ (𝓕 ψ) 2 u
  rw [Real.norm_eq_abs, sq_abs] at h
  linarith [norm_le_seminorm ℝ (𝓕 ψ) u]

end SchwartzMap

namespace WienerIkehara

variable (f : ℕ → ℝ) (A : ℝ) (σ : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ)

private abbrev c₀ := π⁻¹ * 2⁻¹

private def S₁ : ℂ := ∑' n, term (fun n : ℕ ↦ (f n : ℂ)) σ n * φ (c₀ * log (n / x))

private def S₂ : ℂ := A * ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x), rexp (-u * (σ - 1)) * φ (c₀ * u)

/-- A key statistic in the Wiener--Ikehara analysis involving an exponent `σ`, a test
function `φ`, and a scale parameter `x`. -/
private def S : ℂ := S₁ f σ φ x - S₂ A σ φ x

private lemma S₂_one : S₂ A 1 φ x = A * ∫ u in Ici (-log x), φ (c₀ * u) := by
  simp [S₂]

/- The data and hypotheses for the Wiener-Ikehara theorem, supplied as individual hypotheses:
a nonnegative function `f` (`hpos`) obeying a Chebyshev-type bound with constant `C` (`bound`),
an asymptotic constant `A`, and a continuous extension `G` of `s ↦ LSeries f s - A / (s - 1)`
to `re s ≥ 1` (`hG`, `hG'`). -/
variable {f : ℕ → ℝ} {C A : ℝ} {G : ℂ → ℂ} (bound : ∀ n, ∑ i ∈ .range n, f i ≤ C * n)
  (hG : ContinuousOn G {s | 1 ≤ s.re})
  (hG' : EqOn G (fun s ↦ LSeries (fun n : ℕ ↦ (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re}) (hpos : 0 ≤ f)

include bound hpos in
private lemma C_nonneg : 0 ≤ C := (hpos 0).trans (by simpa using bound 1)

section FourierIdentities

variable {x σ : ℝ} (ψ : 𝓢(ℝ, ℂ)) (hx : 0 < x) (hσ : 1 < σ)

include hpos bound hσ in
private lemma lSeriesSummable : LSeriesSummable (fun n : ℕ ↦ (f n : ℂ)) (σ : ℂ) := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) ?_ hpos zero_le_one (by simpa)
  refine isBigO_of_le' (c := 2 * C) _ fun n ↦ ?_
  rw [norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hpos k), rpow_one, Real.norm_natCast]
  calc
    _ ≤ ∑ k ∈ .range (2 * n), f k :=
      Finset.sum_le_sum_of_subset_of_nonneg (by grind) fun k _ _ ↦ hpos k
    _ ≤ _ := (bound (2 * n)).trans_eq (by push_cast; ring)

include hx in
private lemma fourierChar_neg_mul_log_div {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    (𝐞 (-(c₀ * log (n / x) * t)) : ℂ) = x ^ (t * I) / n ^ (t * I) := by
  simp [fourierChar_apply, cpow_def_of_ne_zero, hx.ne', hn, ← Complex.exp_sub, log_div,
    ofReal_log, hx.le]
  congr
  field

include bound hpos hx hσ in
private lemma sum_term_mul_fourier_eq :
    S₁ f σ (𝓕 ψ) x = ∫ t : ℝ, LSeries (fun n : ℕ ↦ (f n : ℂ)) (σ + t * I) * ψ t * x ^ (t * I) :=
  calc
    _ = ∑' n, ∫ t, term (fun n : ℕ ↦ (f n : ℂ)) σ n * 𝐞 (-(c₀ * log (n / x) * t)) • ψ t := by
      simp [S₁, fourier_coe, fourier_eq, integral_const_mul]
    _ = ∫ t, ∑' n, _ := by
      refine integral_tsum_of_summable_integral_norm (fun n ↦ ?_) ?_
      · exact (ψ.integrable.norm.const_mul ‖term (fun n : ℕ ↦ (f n : ℂ)) σ n‖).mono' (by fun_prop)
          (.of_forall fun t ↦ by simp)
      · simpa [integral_const_mul] using
          (lSeriesSummable bound hpos hσ).norm.mul_right (∫ t, ‖ψ t‖)
    _ = _ := by
      congr with t
      rw [LSeries, mul_assoc, ← tsum_mul_right]
      congr with n
      by_cases hn : n = 0
      · simp [*]
      rw [Circle.smul_def, fourierChar_neg_mul_log_div hx hn]
      simp [cpow_add, field, *]

include hx hσ in
private lemma mul_integral_exp_mul_fourierChar_eq (t : ℝ) :
    ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * 𝐞 (-(t * (c₀ * u))) =
      x ^ (t * I) / (σ + t * I - 1) := by
  have : ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * 𝐞 (-(t * (c₀ * u))) =
      ∫ u in Ioi (-log x), cexp (-(σ - 1 + t * I) * u) := by
    rw [integral_Ici_eq_integral_Ioi]
    congr with u
    push_cast [fourierChar_apply, ← Complex.exp_add]
    congr 1
    field
  rw [this, integral_cexp_neg_mul_Ioi_neg_log hx (by simpa using hσ), ofReal_cpow hx.le,
    mul_div_assoc', ← cpow_add _ _ (mod_cast hx.ne')]
  push_cast
  ring_nf

include hx hσ in
private lemma integral_exp_mul_fourier_eq :
    S₂ A σ (𝓕 ψ) x = A * ∫ t, (1 / (σ + t * I - 1)) * ψ t * x ^ (t * I) := by
  have hint : IntegrableOn (fun u ↦ rexp (-u * (σ - 1))) (Ici (-log x)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa only [mul_neg, neg_mul, mul_comm] using exp_neg_integrableOn_Ioi (-log x) (sub_pos.mpr hσ)
  rw [S₂, mul_assoc]; congr 1
  calc
  _ = ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x),
      ∫ t, (rexp (-u * (σ - 1)) : ℂ) • 𝐞 (-(t * (c₀ * u))) • ψ t := by
    simp_rw [fourier_coe, fourier_real_eq, ← smul_eq_mul, ← integral_smul]
  _ = ↑(x ^ (1 - σ)) * ∫ t, ∫ u in Ici (-log x), _ :=
    congr(_ * $(integral_integral_swap ((Integrable.mul_prod hint ψ.integrable.norm).mono'
      (by fun_prop) (.of_forall fun ⟨u, t⟩ ↦ by simp [Complex.norm_exp]))))
  _ = _ := by
    rw [← integral_const_mul]
    congr with t
    simp_rw [Circle.smul_def, smul_smul, smul_eq_mul, integral_mul_const]
    rw [← mul_assoc, mul_integral_exp_mul_fourierChar_eq hx hσ]
    ring

include hx in
private lemma continuous_cpow_mul_I : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
  continuous_const.cpow (by fun_prop) (by simp [hx])

include bound hpos hG hG' hx in
/-- The main result of this section: an initial Fourier identity expressing a sum of
`f` as an error term of Fourier integral type. -/
private lemma sum_term_mul_sub_mul_integral_eq {ψ : 𝓢(ℝ, ℂ)} (hψ : HasCompactSupport ψ)
    {σ : ℝ} (hσ : 1 < σ) : S f A σ (𝓕 ψ) x = ∫ t : ℝ, G (σ + t * I) * ψ t * x ^ (t * I) := by
  have hσt (t : ℝ) : 1 < (σ + t * I).re := by simpa using hσ
  have (t : ℝ) : (σ : ℂ) + t * I - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using hσ)
  have hcpow := continuous_cpow_mul_I hx
  have hGc : Continuous fun t : ℝ ↦ G (σ + t * I) :=
    hG.comp_continuous (by fun_prop) fun t ↦ (hσt t).le
  have hint₁ : Integrable fun t : ℝ ↦ G (σ + t * I) * ψ t * x ^ (t * I) :=
    ((hGc.mul ψ.continuous).mul hcpow).integrable_of_hasCompactSupport hψ.mul_left.mul_right
  have hint₂ : Integrable fun t : ℝ ↦ A * (1 / (σ + t * I - 1) * ψ t * x ^ (t * I)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hψ.mul_left.mul_right.mul_left
  rw [S, sum_term_mul_fourier_eq bound hpos ψ hx hσ, integral_exp_mul_fourier_eq ψ hx hσ,
    sub_eq_iff_eq_add, ← integral_const_mul, ← integral_add hint₁ hint₂]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [hG' (hσt t)]
  ring

end FourierIdentities

section Weight

variable {a c t x : ℝ} {n : ℕ}

/-- A weight function appearing in the analysis. -/
private def w (t : ℝ) : ℝ := (t * (1 + (c₀ * log t) ^ 2))⁻¹

private lemma w_nonneg (ht : 0 ≤ t) : 0 ≤ w t := by rw [w]; positivity

private lemma hasDerivAt_w (ht : t ≠ 0) : HasDerivAt w
    (- (c₀ ^ 2 * (log t + 1) ^ 2 + (1 - c₀) * (1 + c₀)) * w t ^ 2) t := by
  have hq := (((hasDerivAt_log ht).const_mul c₀).pow 2).const_add 1
  have hg : HasDerivAt (fun t ↦ t * (1 + (c₀ * log t) ^ 2))
      (1 + 2 * c₀ ^ 2 * log t + (c₀ * log t) ^ 2) t := by
    apply ((hasDerivAt_id' t).mul hq).congr_deriv
    change 1 * (1 + (c₀ * log t) ^ 2) + t * (2 * (c₀ * log t) ^ (2 - 1 : ℕ) * (c₀ * t⁻¹)) = _
    simp only [Nat.reduceSub, pow_one]
    field_simp [ht]
    ring
  have hne : t * (1 + (c₀ * log t) ^ 2) ≠ 0 :=
    mul_ne_zero ht (by positivity)
  apply (hg.inv hne).congr_deriv
  simp only [w, div_eq_mul_inv, inv_pow]
  ring

private lemma antitoneOn_w : AntitoneOn w (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun _ _ ↦ (hasDerivAt_w (by grind)).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (hasDerivAt_w (fun _ ↦ by simp_all)).hasDerivWithinAt)
    fun x _ ↦ ?_
  have : 0 < c₀ ^ 2 * (log x + 1) ^ 2 + (1 - c₀) * (1 + c₀) := by
    have : π⁻¹ ≤ 2⁻¹ := by simp [field, two_le_pi]
    positivity [(by nlinarith : 0 < 1 - π⁻¹ * 2⁻¹)]
  simp only [neg_mul, Left.neg_nonpos_iff]
  positivity

-- Mathlib, Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean.
-- Copyright (c) 2023 David Loeffler. Released under the Apache 2.0 license.
private lemma integrable_inv_one_add_mul_sq {b : ℝ} (hb : b ≠ 0) :
    Integrable fun x ↦ (1 + (b * x) ^ 2)⁻¹ :=
  integrable_inv_one_add_sq.comp_mul_left' hb

private lemma integrableOn_mul_w_div (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * w (t / c)) (Ici 0) := by
  have (t) (ht : 0 < t) : t⁻¹ • (a * c * (1 + (c₀ * (log t - log c)) ^ 2)⁻¹) = a * w (t / c)
      := by
    have : 0 < 1 + (c₀ * (log t - log c)) ^ 2 := by positivity
    simp [w, log_div ht.ne' hc.ne', field]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact ((integrableOn_comp_log_Ioi_zero _).2
    (((integrable_inv_one_add_mul_sq (by positivity)).comp_sub_right _).const_mul _)).congr_fun
    (fun t ht ↦ this t ht) measurableSet_Ioi

private lemma antitoneOn_inv_mul_w_div (hx : 0 < x) :
    AntitoneOn (fun t ↦ x⁻¹ * w (t / x)) (Ioc 0 n) := by
  intro u ⟨_, _⟩ v ⟨_, _⟩ huv
  apply mul_le_mul le_rfl ?_ (w_nonneg (by positivity)) (by positivity)
  exact antitoneOn_w (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity) (by grw [huv])

private lemma integrableOn_inv_mul_w_div (hx : 0 < x) :
    IntegrableOn (fun t ↦ x⁻¹ * w (t / x)) (Icc 0 n) :=
  .mono_set (integrableOn_mul_w_div (by positivity)) Icc_subset_Ici_self

private lemma inv_mul_w_div (hx : x ≠ 0) (t : ℝ) :
    x⁻¹ * w (t / x) = (t * (1 + (c₀ * log (t / x)) ^ 2))⁻¹ := by
  rw [w, ← mul_inv, ← mul_assoc, mul_div_cancel₀ t hx]

private lemma inv_mul_w_div_le_one (hx : x ≠ 0) (ht : 1 ≤ t) : x⁻¹ * w (t / x) ≤ 1 := by
  rw [inv_mul_w_div hx]
  exact inv_le_one_of_one_le₀ <| one_le_mul_of_one_le_of_one_le ht <|
    le_add_of_nonneg_right (sq_nonneg _)

private lemma antitone_ite_w (hx : 0 < x) :
    Antitone fun i : ℕ ↦ if i = 0 then (1 : ℝ) else x⁻¹ * w (i / x) := by
  intro i j hij
  rcases eq_or_ne j 0 with rfl | hj
  · simp [Nat.le_zero.mp hij]
  simp only [hj, ↓reduceIte]
  split_ifs with hi
  · exact inv_mul_w_div_le_one hx.ne' (mod_cast Nat.one_le_iff_ne_zero.mpr hj)
  · gcongr
    exact antitoneOn_w (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity) (by gcongr)

end Weight

section LimitingFourierIdentity

private lemma tendsto_integral_mul_cpow_mul_I {ψ : ℝ → ℂ} :
    Tendsto (fun x : ℝ ↦ ∫ t, ψ t * x ^ (t * I)) atTop (𝓝 0) := by
  have : ∀ᶠ x : ℝ in atTop, ∫ t, ψ t * x ^ (t * I) = ∫ t, ψ t * exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx'
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
    simp [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx', mul_assoc]
  simp_rw [tendsto_congr' this]
  convert_to Tendsto (fun x ↦ 𝓕 ψ (-c₀ * log x)) atTop (𝓝 0)
  · ext; congr with _
    simp only [← ofReal_mul, mul_comm (ψ _), fourierChar, Circle.exp,
      innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, AddChar.coe_mk, mul_neg]
    congr; field
  exact (zero_at_infty_fourier ψ).comp <| Tendsto.mono_right
    (tendsto_log_atTop.const_mul_atTop_of_neg (by simp [pi_pos])) atBot_le_cocompact

private abbrev C₀ := 1 + ∫ t in Ioi 0, w t

private lemma C₀_nonneg : 0 ≤ C₀ :=
  add_nonneg zero_le_one (setIntegral_nonneg measurableSet_Ioi (by grind [w_nonneg]))

variable {x : ℝ} (Ψ : 𝓢(ℝ, ℂ)) (hΨ : HasCompactSupport Ψ) (hx : 1 ≤ x) (n : ℕ)

include hx in
private lemma sum_range_ite_w_le :
    ∑ i ∈ .range n, (if i = 0 then 1 else x⁻¹ * w (i / x)) ≤ 1 + ∫ t in Ioi 0, w t := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  rcases n with _ | m
  · simpa using C₀_nonneg
  simp only [Finset.sum_range_succ', Nat.add_one_ne_zero, ↓reduceIte]
  rw [add_comm _ (1 : ℝ)]
  gcongr
  calc
    _ ≤ ∫ t in 0..m, x⁻¹ * w (t / x) := by
      simpa using @AntitoneOn.sum_le_integral_of_integrableOn 0 m (fun t ↦ x⁻¹ * w (t / x))
        (by simpa using antitoneOn_inv_mul_w_div hx₀)
        (by simpa using integrableOn_inv_mul_w_div hx₀)
    _ = ∫ t in 0..m / x, w t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div w hx₀.ne',
        zero_div, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hx₀.ne', one_mul]
    _ ≤ ∫ t in Ioi 0, w t := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      exact setIntegral_mono_set
        (by simpa using (integrableOn_mul_w_div (a := 1) zero_lt_one).mono_set Ioi_subset_Ici_self)
        (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t ht ↦ w_nonneg ht.le)
        Ioc_subset_Ioi_self.eventuallyLE

include bound hpos hx in
private lemma bound_sum_log_range :
    ∑ i ∈ .range n, ‖f i‖ / i * (1 + (c₀ * log (i / x)) ^ 2)⁻¹ ≤ C * C₀ := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have := C_nonneg bound hpos
  calc
    _ ≤ ∑ i ∈ .range n, ‖f i‖ * (if i = 0 then 1 else x⁻¹ * w (i / x)) := by
      gcongr 1 with i
      by_cases i = 0 <;> simp [*, w, field]
    _ ≤ ∑ i ∈ .range n, C * (if i = 0 then 1 else x⁻¹ * w (i / x)) :=
      Finset.sum_mul_le_sum_mul_of_sum_range_le
        (fun k _ ↦ by simpa [mul_comm, Real.norm_of_nonneg (hpos _)] using bound k)
        (fun i ↦ by
          simp only [Pi.zero_apply]
          split_ifs
          exacts [zero_le_one, mul_nonneg (by positivity) (w_nonneg (by positivity))])
        ((antitone_ite_w hx₀).antitoneOn _)
    _ ≤ C * C₀ := by
      rw [← Finset.mul_sum]
      gcongr
      exact sum_range_ite_w_le hx n

include bound hpos hx in
private lemma summable_sum_log_range :
    Summable fun n ↦ ‖f n‖ / n * (1 + (c₀ * log (n / x)) ^ 2)⁻¹ := summable_of_sum_range_le
  (fun _ ↦ by positivity) (fun n ↦ by simpa using bound_sum_log_range bound hpos hx n)

private lemma norm_term_mul_le (x : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    ‖(term f 1 n) * 𝓕 Ψ (c₀ * log (n / x))‖ ≤
    Ψ.Q * (‖f n‖ / n * (1 + (c₀ * log (n / x)) ^ 2)⁻¹) := by
  rw [norm_mul, term_of_ne_zero' one_ne_zero, cpow_one, norm_div, Complex.norm_natCast]
  calc
    _ ≤ ‖f n‖ / (n : ℝ) * (Ψ.Q * (1 + (c₀ * log (n / x)) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (Ψ.norm_fourier_le_Q_mul _) (by positivity)
    _ = _ := by ring

include bound hpos hx in
private theorem tendsto_S₁ : Tendsto (S₁ f · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (S₁ f 1 (𝓕 Ψ) x)) := by
  simp only [S₁]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_sum_log_range bound hpos hx).mul_left Ψ.Q) (fun n ↦ ?_) ?_
  · refine (Continuous.tendsto ?_ 1).mono_left nhdsWithin_le_nhds
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [term] using continuous_const
    · rw [show (fun σ : ℝ ↦ term (fun n : ℕ ↦ (f n : ℂ)) (σ : ℂ) n * 𝓕 Ψ (c₀ * log (n / x))) =
          fun σ : ℝ ↦ (f n : ℂ) / (n : ℂ) ^ (σ : ℂ) * 𝓕 Ψ (c₀ * log (n / x)) by
          funext σ
          rw [term_of_ne_zero hn]]
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      let _ : NeZero (n : ℂ) := ⟨hn'⟩
      exact (continuous_const.div ((continuous_const_cpow (n : ℂ)).comp continuous_ofReal)
        (fun σ ↦ cpow_ne_zero_iff.mpr (Or.inl hn'))).mul continuous_const
  · refine eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) n ↦ ?_
    refine le_trans ?_ ((norm_term_mul_le Ψ x (fun n : ℕ ↦ (f n : ℂ)) n).trans_eq (by simp))
    simp only [norm_mul]
    gcongr
    exact norm_term_le_of_re_le_re _ (by simpa using hσ.le) n

include hx in
private theorem tendsto_S₂ : Tendsto (S₂ A · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (S₂ A 1 (𝓕 Ψ) x)) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  apply Tendsto.mul
  · exact (Continuous.tendsto (by fun_prop (disch := simp [hx₀.ne'])) 1).mono_left
      nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ x * ‖𝓕 Ψ (c₀ * t)‖)
    (.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) ?_
    (((𝓕 Ψ).integrable.comp_mul_left' (by positivity)).norm.const_mul x).restrict
    (.of_forall fun t ↦ (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT one_lt_two] with σ ⟨hσ₁, hσ₂⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : -log x ≤ t)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_nonneg _)]
  gcongr
  calc
    rexp (-t * (σ - 1)) ≤ rexp (log x) := exp_le_exp.mpr (by nlinarith [log_nonneg hx])
    _ = x := exp_log hx₀

include hG hΨ hx in
private theorem tendsto_integral_G_mul :
    Tendsto (fun σ : ℝ ↦ ∫ t : ℝ, G (σ + t * I) * Ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * Ψ t * x ^ (t * I))) := by
  have hcpow := continuous_cpow_mul_I (zero_lt_one.trans_le hx)
  have hGc : Continuous fun p : ℝ × ℝ ↦ G (max p.1 1 + p.2 * I) :=
    hG.comp_continuous (by fun_prop) fun p ↦ by simp
  have hF : Continuous (uncurry fun σ t : ℝ ↦ G (max σ 1 + t * I) * Ψ t * x ^ (t * I)) :=
    (hGc.mul (Ψ.continuous.comp continuous_snd)).mul (hcpow.comp continuous_snd)
  have hI (σ : ℝ) : ∫ (t : ℝ) in tsupport Ψ, G (max σ 1 + t * I) * Ψ t * x ^ (t * I) =
      ∫ t : ℝ, G (max σ 1 + t * I) * Ψ t * x ^ (t * I) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      simp [image_eq_zero_of_notMem_tsupport ht]
  have := (continuous_parametric_integral_of_continuous (μ := volume) hF hΨ).tendsto 1
  simp only [hI] at this
  simp only [max_self, ofReal_one] at this
  refine (this.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
  simp only [max_eq_left hσ.le]

include bound hG hG' hpos hΨ in
private lemma tendsto_S_one_fourier_of_hasCompactSupport :
    Tendsto (S f A 1 (𝓕 Ψ)) atTop (𝓝 0) := by
  apply (tendsto_integral_mul_cpow_mul_I (ψ := fun t ↦ G (1 + t * I) * (Ψ t))).congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [S]
  apply (tendsto_nhds_unique_of_eventuallyEq ((tendsto_S₁ bound hpos Ψ hx).sub (tendsto_S₂ Ψ hx))
    (tendsto_integral_G_mul hG Ψ hΨ hx) _).symm
  exact (eventuallyEq_nhdsWithin_iff.mpr (.of_forall fun σ hσ ↦
    sum_term_mul_sub_mul_integral_eq bound hG hG' hpos (by linarith) hΨ hσ))

end LimitingFourierIdentity

section LimitingFourierIdentitySchwartz

variable (Ψ φ φ' : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 1 ≤ x)

private lemma norm_setIntegral_fourier_le (x : ℝ) :
    ‖∫ u in Ici (-log x), 𝓕 Ψ (c₀ * u)‖ ≤ Ψ.Q * ∫ u, (1 + (c₀ * u) ^ 2)⁻¹ := by
  have hint : Integrable fun u : ℝ ↦ Ψ.Q * (1 + (c₀ * u) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' (by positivity)).const_mul _
  rw [← integral_const_mul]
  exact (norm_integral_le_of_norm_le hint.integrableOn
    (.of_forall fun u ↦ Ψ.norm_fourier_le_Q_mul _)).trans
    (setIntegral_le_integral hint (.of_forall fun _ ↦ mul_nonneg Ψ.Q_nonneg (by positivity)))

include bound hpos hx in
private lemma summable_term_mul : Summable fun n ↦ ‖(term (fun n : ℕ ↦ (f n : ℂ)) 1 n) * 𝓕 Ψ (c₀ * log (n / x))‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_term_mul_le Ψ x (fun n : ℕ ↦ (f n : ℂ)))
    (by simpa using (summable_sum_log_range bound hpos hx).const_smul Ψ.Q)

include bound hpos hx in
/-- The map `φ ↦ S f A 1 (𝓕 φ) x` is linear in the test function. -/
private lemma S_one_sub : S f A 1 (𝓕 (φ - φ')) x = S f A 1 (𝓕 φ) x - S f A 1 (𝓕 φ') x := by
  have hs (ψ : 𝓢(ℝ, ℂ)) := (summable_term_mul bound hpos ψ hx).of_norm
  have hi (ψ : 𝓢(ℝ, ℂ)) : IntegrableOn (fun u ↦ 𝓕 ψ (c₀ * u)) (Ici (-log x)) :=
    ((𝓕 ψ).integrable.comp_mul_left' (by positivity)).integrableOn
  have hFourier : 𝓕 (φ - φ') = 𝓕 φ - 𝓕 φ' :=
    (fourierTransformCLM ℂ).map_sub φ φ'
  simp only [S, S₁, S₂_one, hFourier, sub_apply, mul_sub, ofReal_one]
  rw [Summable.tsum_sub (hs φ) (hs φ'), integral_sub (hi φ) (hi φ')]
  ring

include bound hpos in
/-- `φ ↦ S f A 1 (𝓕 φ) x` is bounded by a multiple of the seminorm `φ.Q`, uniformly in `x ≥ 1`. -/
private lemma exists_norm_S_one_le :
    ∃ K, ∀ (φ : 𝓢(ℝ, ℂ)) {x : ℝ}, 1 ≤ x → ‖S f A 1 (𝓕 φ) x‖ ≤ φ.Q * K := by
  refine ⟨C * C₀ + |A| * ∫ u, (1 + (c₀ * u) ^ 2)⁻¹, fun φ x hx ↦ ?_⟩
  have h₁ : ‖S₁ f 1 (𝓕 φ) x‖ ≤ φ.Q * (C * C₀) := by
    rw [S₁, ofReal_one]
    refine (norm_tsum_le_tsum_norm (summable_term_mul bound hpos φ hx)).trans ?_
    calc
      _ ≤ ∑' n, φ.Q * (‖f n‖ / n * (1 + (c₀ * log (n / x)) ^ 2)⁻¹) :=
        (summable_term_mul bound hpos φ hx).tsum_mono
          ((summable_sum_log_range bound hpos hx).mul_left _)
          fun n ↦ (norm_term_mul_le φ x (fun n : ℕ ↦ (f n : ℂ)) n).trans_eq (by simp)
      _ ≤ _ := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_le_of_sum_range_le (fun _ ↦ by positivity)
          (bound_sum_log_range bound hpos hx)) φ.Q_nonneg
  have h₂ : ‖S₂ A 1 (𝓕 φ) x‖ ≤ φ.Q * (|A| * ∫ u, (1 + (c₀ * u) ^ 2)⁻¹) := by
    simp only [S₂_one, norm_mul, norm_real, norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_setIntegral_fourier_le φ x) (abs_nonneg A)).trans_eq
      (by ring)
  rw [S]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (mul_add ..).symm)

include bound hG hG' hpos in
private lemma tendsto_S_one_fourier : Tendsto (S f A 1 (𝓕 Ψ)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_norm_S_one_le (A := A) bound hpos
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨φ, hφQ : _ < ε / 2, hφcs⟩ := SchwartzMap.dense_hasCompactSupport.inter_open_nonempty
    {φ | (Ψ - φ).Q * K < ε / 2}
    (isOpen_lt ((SchwartzMap.continuous_Q.comp (by fun_prop)).mul continuous_const)
      continuous_const)
    ⟨Ψ, by simpa [Q] using half_pos hε⟩
  filter_upwards [eventually_ge_atTop 1, Metric.tendsto_nhds.mp
    (tendsto_S_one_fourier_of_hasCompactSupport bound hG hG' hpos φ hφcs) (ε / 2)
    (half_pos hε)] with x hx hφ
  rw [dist_zero_right] at hφ ⊢
  calc
    _ = ‖S f A 1 (𝓕 (Ψ - φ)) x + S f A 1 (𝓕 φ) x‖ := by
      rw [S_one_sub bound hpos Ψ φ hx, sub_add_cancel]
    _ < _ := by grw [norm_add_le, hφ, hK (Ψ - φ) hx, hφQ]; grind

end LimitingFourierIdentitySchwartz

section Smooth

variable {ψ : ℝ → ℂ} (hsmooth : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hplus : tsupport ψ ⊆ Ioi 0)

include hplus in
private lemma eventually_eq_zero_of_tsupport_subset : ∀ᶠ x in 𝓝 0, ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ lt_irrefl 0 <| mem_Ioi.mp (hplus h))

include hsupp hplus in
private theorem hasCompactSupport_comp_exp : HasCompactSupport (ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp ⊢
  exact ⟨tendsto_exp_atBot <| eventually_eq_zero_of_tsupport_subset hplus,
    tendsto_exp_atTop hsupp.2⟩

/-- If `ψ` vanishes near `0`, then eventually `∫ y in Ioi x⁻¹, ψ y = ∫ y in Ioi 0, ψ y`. -/
private lemma eventually_setIntegral_Ioi_inv_eq (hψ : ∀ᶠ x in 𝓝 0, ψ x = 0) :
    ∀ᶠ x : ℝ in atTop, ∫ y in Ioi x⁻¹, ψ y = ∫ y in Ioi 0, ψ y := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hψ
  filter_upwards [eventually_gt_atTop ε⁻¹] with x hx
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi (inv_pos.mpr ((inv_pos.mpr hε).trans hx)).le) fun y ⟨hy, hy'⟩ ↦ h ?_).symm
  rw [Real.dist_eq, sub_zero, abs_of_pos hy]
  exact (le_of_not_gt hy').trans_lt (inv_lt_of_inv_lt₀ hε hx)

include hsmooth hsupp hplus in
/-- `y ↦ y * ψ y`, written in the variable `c₀ * log y`, is a Fourier transform. -/
private lemma exists_fourier_eq : ∃ g : 𝓢(ℝ, ℂ), ∀ y > 0, 𝓕 g (c₀ * log y) = y * ψ y := by
  let h x := rexp (2 * π * x) * ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ fun x ↦ rexp (2 * π * x) := (contDiff_const.mul contDiff_id).exp
    exact (ofRealCLM.contDiff.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    simpa using! (hasCompactSupport_comp_exp hsupp hplus).comp_smul two_pi_pos.ne' |>.mul_left
  refine ⟨𝓕⁻ (h2.toSchwartzMap h1), fun y hy ↦ ?_⟩
  simp only [fourier_fourierInv_eq, HasCompactSupport.toSchwartzMap_toFun, h]
  field_simp
  rw [exp_log hy]

include bound hG hG' hpos hsmooth hsupp hplus in
/-- A smoothed *Wiener-Ikehara Tauberian Theorem*: If `f` is a nonnegative arithmetic
function with `∑ i < n, f i ≤ C * n` whose L-series has a simple pole at `s = 1` with residue `A`
and otherwise extends continuously to the closed half-plane `re s ≥ 1`, then `f` behaves like `A`
asymptotically with respect to smooth weights with compact support in `(0, ∞)`. -/
lemma tendsto_sum_div_smooth : Tendsto (fun x ↦ (∑' n, f n * ψ (n / x)) / x)
    atTop (𝓝 (A * ∫ y in Ioi 0, ψ y)) := by
  obtain ⟨g, hg⟩ := exists_fourier_eq hsmooth hsupp hplus
  have h3 : ∀ᶠ x in atTop,
      S f A 1 (𝓕 g) x = ∑' n, f n * ψ (n / x) / x - A * ∫ y in Ioi 0, ψ y := by
    filter_upwards [eventually_gt_atTop 0, eventually_setIntegral_Ioi_inv_eq
      (eventually_eq_zero_of_tsupport_subset hplus)] with x hx hint
    simp only [S, S₁, S₂_one, ← hint, ofReal_one]
    congr 1
    · refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [(eventually_eq_zero_of_tsupport_subset hplus).self_of_nhds]
      rw [hg _ (by positivity)]
      simp [term, hn, field]
    · rw [integral_Ici_eq_integral_Ioi, show x⁻¹ = rexp (-log x) by rw [Real.exp_neg, exp_log hx],
        ← integral_comp_exp_Ioi]
      exact congr(_ * $(setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [real_smul, ← hg _ (exp_pos u), Real.log_exp]))
  simpa [tendsto_sub_nhds_zero_iff, tsum_div_const] using
    (tendsto_S_one_fourier bound hG hG' hpos g).congr' h3

include bound hG hG' hpos in
/-- A version of smoothed Wiener-Ikehara for real-valued cutoffs. -/
lemma tendsto_sum_div_smooth_real {Ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ Ψ)
    (hsupp : HasCompactSupport Ψ) (hplus : tsupport Ψ ⊆ Ioi 0) :
    Tendsto (fun x ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (𝓝 (A * ∫ y in Ioi 0, Ψ y)) := by
  have := (continuous_re.tendsto _).comp (tendsto_sum_div_smooth bound hG hG' hpos
      (ofRealCLM.contDiff.comp hsmooth) (hsupp.comp_left rfl)
      (by rwa [tsupport, support_comp_eq]; simp))
  simp at this; norm_cast at this

end Smooth

/-- A smooth Urysohn lemma for cutoffs supported away from the
origin, additionally controlling the integral of the cutoff from above and below by the lengths of
`Ioo a d` and `Icc b c` respectively. -/
private lemma exists_cutoff {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    ∃ ψ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioi 0 ∧
      indicator (Icc b c) 1 ≤ ψ ∧ ψ ≤ indicator (Ioo a d) 1 ∧
      c - b ≤ ∫ y in Ioi 0, ψ y ∧ ∫ y in Ioi 0, ψ y ≤ d - a := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_contDiff_support_eq_eq_one_iff
    isOpen_Ioo isClosed_Icc (Icc_subset_Ioo hab hcd)
  have h5 := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (h3 ▸ Ioo_subset_Icc_self)
  have h6 := indicator_le' (fun x hx ↦ ((h4 x).mp hx).ge) fun x _ ↦ (h2 (mem_range_self x)).1
  have h7 : ψ ≤ indicator (Ioo a d) 1 := fun x ↦ le_indicator_apply
    (fun _ ↦ (h2 (mem_range_self x)).2)
    (fun hx ↦ (notMem_support.mp (by simpa only [h3] using hx)).le)
  have h8 : tsupport ψ ⊆ Ioi 0 := by grind [tsupport, closure_Ioo]
  have h9 : Integrable ψ := h1.continuous.integrable_of_hasCompactSupport h5
  have h10 : ∫ y in Ioi 0, ψ y = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      notMem_support.1 fun h ↦ hx (h8 (subset_tsupport _ h))
  have h11 {s} (hs : MeasurableSet s) (hs' : volume s ≠ ⊤) : Integrable (indicator s (1 : ℝ → ℝ))
    := (integrable_indicator_iff hs).2 (integrableOn_const hs' (by simp))
  refine ⟨ψ, h1, h5, h8, h6, h7, ?_, ?_⟩
  · rw [h10, ← volume_real_Icc_of_le hbc, ← integral_indicator_one measurableSet_Icc]
    exact integral_mono (h11 measurableSet_Icc (by simp)) h9 h6
  · rw [h10, ← volume_real_Ioo_of_le (by order), ← integral_indicator_one measurableSet_Ioo]
    exact integral_mono h9 (h11 measurableSet_Ioo (by simp)) h7

include hpos bound hG hG' in
private lemma A_nonneg : 0 ≤ A := by
  obtain ⟨ψ, h1, h2, h3, h4, -, h6, -⟩ :=
    exists_cutoff one_pos one_lt_two (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 4)
  have hψ (y : ℝ) : 0 ≤ ψ y := (indicator_nonneg (fun _ _ ↦ zero_le_one) y).trans (h4 y)
  refine nonneg_of_mul_nonneg_left (ge_of_tendsto
    (tendsto_sum_div_smooth_real bound hG hG' hpos h1 h2 h3) ?_) (by linarith)
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact div_nonneg (tsum_nonneg fun n ↦ mul_nonneg (hpos n) (hψ _)) hx

private lemma summable_mul {x : ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable fun n ↦ f n * g (n / x) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  simp only [HasFiniteSupport, support_mul]
  apply Finite.inter_of_right
  rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi ↦ by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

private lemma hasCompactSupport_indicator_Ico (u v : ℝ) :
    HasCompactSupport (indicator (Ico u v) (1 : ℝ → ℝ)) :=
  .of_support_subset_isCompact isCompact_Icc (support_indicator_subset.trans Ico_subset_Icc_self)

private lemma tsum_mul_indicator_Ico {N : ℕ} (hN : (0 : ℝ) < N) (u : ℝ) :
    ∑' n, f n * (indicator (Ico u 1) 1 (n / N)) = ∑ i ∈ .Ico ⌈u * N⌉₊ N, f i := by
  rw [tsum_eq_sum (s := .Ico ⌈u * N⌉₊ N)]
  · apply Finset.sum_congr rfl
    simp +contextual [Nat.ceil_le, le_div_iff₀, div_lt_iff₀, hN]
  · simp +contextual [Nat.ceil_le, le_div_iff₀, div_lt_iff₀, hN]

include bound hG hG' hpos in
private lemma eventually_lt_sum_range_div {c : ℝ} (hc : c < A) :
    ∀ᶠ N : ℕ in atTop, c < (∑ i ∈ .range N, f i) / N := by
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c < _ := (by fun_prop : ContinuousWithinAt
      (fun ε ↦ A * (1 - 3 * ε)) (Ioi 0) 0) (Ioi_mem_nhds (by grind))
  obtain ⟨ε, _, hε, _⟩ := (hg.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/3))).exists
  obtain ⟨ψ, h1, h2, h3, -, h5, _, -⟩ := exists_cutoff hε (by linarith : ε < 2 * ε)
    (by linarith) (by linarith : 1 - ε < 1)
  filter_upwards [(tendsto_sum_div_smooth_real bound hG hG' hpos h1 h2 h3).comp
    tendsto_natCast_atTop_atTop (Ioi_mem_nhds (by nlinarith [A_nonneg bound hG hG' hpos])
    (a := c)), eventually_gt_atTop 0] with N hN1 _
  have : (0 : ℝ) < N := by norm_cast
  refine hN1.trans_le ?_
  simp only [comp_apply]
  grw [(h5.trans (indicator_le_indicator_of_subset (by grind : Ioo ε 1 ⊆ Ico 0 1) (by simp))) _,
    tsum_mul_indicator_Ico this, zero_mul, Nat.ceil_zero, Nat.Ico_zero_eq_range]
  exacts [hpos _, summable_mul h2 this, summable_mul (hasCompactSupport_indicator_Ico 0 1) this]

include bound hG hG' hpos in
private lemma eventually_sum_range_div_lt {c : ℝ} (hc : A < c) :
    ∀ᶠ N : ℕ in atTop, (∑ i ∈ .range N, f i) / N < c := by
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), _ < c := (by fun_prop : ContinuousWithinAt
      (fun ε ↦ A + 2 * C * ε + ε) (Ioi 0) 0) (Iio_mem_nhds (by grind))
  obtain ⟨ε, _, hε, _⟩ := (hg.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  obtain ⟨ψ, h1, h2, h3, h4, -, -, _⟩ := exists_cutoff hε (by linarith : ε < 2 * ε)
    (by linarith) (by linarith : 1 < 1 + ε)
  have hcψ : A * ∫ y in Ioi 0, ψ y < c - 2 * C * ε - ε := by
    nlinarith [A_nonneg bound hG hG' hpos]
  filter_upwards [(tendsto_sum_div_smooth_real bound hG hG' hpos h1 h2 h3).comp
    tendsto_natCast_atTop_atTop (Iio_mem_nhds hcψ), eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)] with N hN1 _ hN3
  have hN : (0 : ℝ) < N := by norm_cast
  grw [← Finset.sum_range_add_sum_Ico _ (by rw [Nat.ceil_le]; nlinarith : ⌈2 * ε * N⌉₊ ≤ N),
    add_div, ← tsum_mul_indicator_Ico hN, ((indicator_le_indicator_of_subset Ico_subset_Icc_self
    (by simp)).trans h4) _, (by exact hN1 : (∑' n, f n * ψ (n / N)) / N < _),
    bound, Nat.ceil_lt_add_one, mul_add, add_div, mul_one, hN3]
  · field_simp; grind
  · exact C_nonneg bound hpos
  · positivity
  exacts [hpos _, summable_mul (hasCompactSupport_indicator_Ico _ _) hN, summable_mul h2 hN]

include bound hG hG' hpos in
/-- The *Wiener-Ikehara Tauberian Theorem*, summing over naturals `n < N`; see
`WienerIkehara.tendsto_sum_div` for the version summing over reals `n ≤ x`. -/
theorem tendsto_sum_range_div : Tendsto (fun N ↦ (∑ i ∈ .range N, f i) / N) atTop (𝓝 A) :=
  tendsto_order.mpr ⟨fun _ ↦ eventually_lt_sum_range_div bound hG hG' hpos,
    fun _ ↦ eventually_sum_range_div_lt bound hG hG' hpos⟩

include bound hG hG' hpos in
/-- The *Wiener-Ikehara Tauberian Theorem*, summing over naturals `n ≤ x` for real `x`; see
`WienerIkehara.tendsto_sum_range_div` for the version summing over naturals `n < N`. -/
theorem tendsto_sum_div : Tendsto (fun x ↦ (∑ n ∈ .Icc 0 ⌊x⌋₊, f n) / x) atTop (𝓝 A) := by
  have : Tendsto (fun x ↦ (∑ i ∈ .range (⌊x⌋₊ + 1), f i) / (⌊x⌋₊ + 1) * ((⌊x⌋₊ + 1) / x)) atTop
      (𝓝 A) := by
    rw [← mul_one A]
    apply Tendsto.mul
    · simpa [Function.comp_def] using (tendsto_sum_range_div bound hG hG' hpos).comp
        ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)
    · convert (tendsto_nat_floor_div_atTop (R := ℝ)).add tendsto_inv_atTop_zero <;> grind
  apply this.congr'
  filter_upwards [eventually_gt_atTop 0] with x
  have : (⌊x⌋₊ : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.range_eq_Icc_zero_sub_one _ (by lia)]
  simp [field]

end WienerIkehara

end

section

-- Backported from Mathlib 99fb99cb24fb9e339255260a2090c4770563fa43
-- Mathlib/NumberTheory/LSeries/WeakPNT.lean

/-
Copyright (c) 2026 The PrimeNumberTheoremAnd contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jose Francisco Antonio Balderas, Vincent Beffara, Alex Kontorovich, Terence Tao,
  Ruben Van de Velde, Arend Mellendijk, Alastair Irving
-/


/-!
# The weak prime number theorem

We deduce the prime number theorem, and its version for primes in arithmetic progressions, from
the Wiener–Ikehara Tauberian theorem `WienerIkehara.tendsto_sum_div`.

Here `ψ x = ∑ n ≤ x, Λ n` and `θ x = ∑ p ≤ x, log p` (the sum running over primes) are the
Chebyshev functions `Chebyshev.psi` and `Chebyshev.theta`.

## Main results

* `ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop`: the von Mangoldt form of the
  prime number theorem in arithmetic progressions: for `a` coprime to `q`,
  `∑ n ≤ x, n ≡ a [MOD q], Λ n = x / φ q + o(x)`.
* `Chebyshev.isEquivalent_psi_id`: the `ψ`-form of the prime number theorem, `ψ x ~ x`
  (equivalently `Chebyshev.tendsto_psi_div_atTop`, `ψ x / x → 1`); this is the `q = 1` case of
  the previous result.
* `Chebyshev.isEquivalent_theta_id`: the `θ`-form, `θ x ~ x`.
* `Nat.isEquivalent_primeCounting`: **the prime number theorem** `π x ~ x / log x`, deduced
  from the `θ`-form by Abel summation (`Chebyshev.isLittleO_primeCounting_mul_log_sub_theta`).
* `Nat.isEquivalent_card_prime_modEq`: **the prime number theorem in arithmetic progressions**:
  for `a` coprime to `q`, the number of primes `p ≤ x` with `p ≡ a [MOD q]` is asymptotic to
  `x / (φ q * log x)`.
* `Nat.eventually_exists_prime_mem_Ioc`: for every `ε > 0` and every sufficiently large `x`, there
  is a prime in `(x, (1 + ε) * x]`; `Nat.eventually_exists_prime_mem_Ioc_sub` gives one in
  `((1 - ε) * x, x]`.
* `Nat.isEquivalent_nth_prime_succ`: consecutive primes are asymptotically equal, `pₙ₊₁ ~ pₙ`.
* `Nat.isEquivalent_log_primorial_id`: `log (primorial n) ~ n`.
* `Nat.isEquivalent_log_lcmUpto_id`: `log (Nat.lcmUpto n) ~ n`.

## Future directions

* Versions of `Nat.eventually_exists_prime_mem_Ioc` and `Nat.eventually_exists_prime_mem_Ioc_sub`
for arithmetic progressions
* Showing that the nth prime is asymptotic to `n * log n`

Note though that all the results here could eventually be superseded by other approaches to the
prime number theorem with stronger error terms.

-/


open Nat hiding log
open ArithmeticFunction.vonMangoldt Filter LSeries Chebyshev Real Finset ZMod Asymptotics
open scoped Topology

-- Adapted from Mathlib, Mathlib/NumberTheory/Chebyshev.lean.
-- Copyright (c) 2025 Alastair Irving. Released under the Apache 2.0 license.
-- Authors: Alastair Irving, Terry Tao, Ruben Van de Velde.
private theorem sum_range_vonMangoldt_le (N : ℕ) : ∑ i ∈ range N, Λ i ≤ (log 4 + 4) * N := by
  rcases eq_or_ne N 0 with rfl | h
  · simp
  grw [range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊), ← psi_eq_sum_Icc,
    psi_le_const_mul_self <| sub_nonneg_of_le <| one_le_cast_iff_ne_zero.mpr h,
    (by linarith : (N : ℝ) - 1 ≤ N)]

private theorem isLittleO_psi_sub_theta_id : (ψ - θ) =o[atTop] id := by
  refine isBigO_psi_sub_theta_sqrt.trans_isLittleO ?_
  apply isLittleO_of_tendsto' (Eventually.of_forall fun x ↦ by
    change x = 0 → √x = 0
    rintro rfl
    exact Real.sqrt_zero)
  refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_sqrt_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change 1 / √x = √x / x
  field_simp [hx.ne', (Real.sqrt_pos.2 hx).ne']
  nlinarith [Real.sq_sqrt hx.le]

/-- **The prime number theorem in arithmetic progressions**, von Mangoldt form, stated for a unit
`a` of `ZMod q`: the average of `residueClass a` over `[0, x]` tends to `(φ q)⁻¹`. -/
theorem ArithmeticFunction.vonMangoldt.tendsto_sum_residueClass_div_atTop {q : ℕ} [NeZero q]
    {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊, residueClass a n) / x) atTop (𝓝 (φ q)⁻¹) :=
  WienerIkehara.tendsto_sum_div (C := log 4 + 4) (G := LFunctionResidueClassAux a)
    (fun N ↦ (sum_le_sum fun i _ ↦ residueClass_le a i).trans (sum_range_vonMangoldt_le N))
    (continuousOn_LFunctionResidueClassAux a)
    (fun s hs ↦ by rw [eqOn_LFunctionResidueClassAux ha hs]; push_cast; ring)
    (residueClass_nonneg a)

/-- **The prime number theorem in arithmetic progressions**, von Mangoldt form.  For `a` coprime
to `q`, the von Mangoldt function summed over `n ≤ x` with `n ≡ a [MOD q]` grows like
`x / φ q`. -/
theorem ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop {q a : ℕ} [NeZero q]
    (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊ with n ≡ a [MOD q], Λ n) / x) atTop (𝓝 (φ q)⁻¹) := by
  apply (tendsto_sum_residueClass_div_atTop ((isUnit_iff_coprime a q).mpr ha)).congr
  simp [residueClass, Set.indicator_apply, sum_filter, natCast_eq_natCast_iff]

namespace Chebyshev

/-- **The prime number theorem, `ψ` form**: `ψ x / x → 1` as `x → ∞`, where
`ψ x = ∑ n ≤ x, Λ n` is the Chebyshev function `Chebyshev.psi`. -/
theorem tendsto_psi_div_atTop : Tendsto (fun x ↦ ψ x / x) atTop (𝓝 1) := by
  simpa [Nat.modEq_one, totient_one, psi_eq_sum_Icc] using
    tendsto_sum_modEq_div_atTop (q := 1) (a := 0) (by simp)

/-- **The prime number theorem, `ψ` form**: `ψ x ∼ x`, where `ψ x = ∑ n ≤ x, Λ n` is the
Chebyshev function `Chebyshev.psi`. -/
theorem isEquivalent_psi_id : ψ ~[atTop] id := by
  rw [isEquivalent_iff_tendsto_one (by exact eventually_ne_atTop 0)]
  exact tendsto_psi_div_atTop.congr (by simp)

/-- **The prime number theorem, `θ` form**: `θ x / x → 1` as `x → ∞`, where
`θ x = ∑ p ≤ x, log p` (over primes `p`) is the Chebyshev function `Chebyshev.theta`. -/
theorem tendsto_theta_div_atTop : Tendsto (fun x ↦ θ x / x) atTop (𝓝 1) := by
  simpa using (tendsto_psi_div_atTop.sub isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero).congr
    fun x ↦ by simp only [Pi.sub_apply, id_eq]; ring

end Chebyshev

end

/-!
MathOverflow 79879, reduced to the prime number theorem. The finite-group argument uses
subset products of distinct elements.
-/

namespace Mo79879

variable {G : Type*} [CommGroup G]

/-- All products of subsets of a finite set. -/
def subsetProducts (s : Finset G) : Set G :=
  {x | ∃ t : Finset G, t ⊆ s ∧ (∏ g ∈ t, g) = x}

/-- The subgroup of translations preserving all subset products. -/
def productStabilizer (s : Finset G) : Subgroup G where
  carrier := {g | ∀ x : G, x ∈ subsetProducts s ↔ g * x ∈ subsetProducts s}
  one_mem' := by
    intro x
    rw [one_mul]
  mul_mem' := by
    intro a b ha hb x
    simpa only [mul_assoc] using (hb x).trans (ha (b * x))
  inv_mem' := by
    intro a ha x
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using (ha (a⁻¹ * x)).symm

theorem productStabilizer_le_subsetProducts (s : Finset G) :
    (productStabilizer s : Set G) ⊆ subsetProducts s := by
  intro g hg
  have h₁ : (1 : G) ∈ subsetProducts s := ⟨∅, by simp, by simp⟩
  simpa only [mul_one] using (hg 1).mp h₁

theorem mem_subsetProducts_union [DecidableEq G] {s t : Finset G}
    (hd : Disjoint s t) {x : G} :
    x ∈ subsetProducts (s ∪ t) ↔
      ∃ a ∈ subsetProducts s, ∃ b ∈ subsetProducts t, a * b = x := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hsplit : (u ∩ s) ∪ (u ∩ t) = u := by
      ext y
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
      · intro hy
        rcases Finset.mem_union.mp (hu hy) with hs | ht
        · exact Or.inl ⟨hy, hs⟩
        · exact Or.inr ⟨hy, ht⟩
    have hdisj : Disjoint (u ∩ s) (u ∩ t) :=
      hd.mono Finset.inter_subset_right Finset.inter_subset_right
    refine ⟨_, ⟨u ∩ s, Finset.inter_subset_right, rfl⟩,
      _, ⟨u ∩ t, Finset.inter_subset_right, rfl⟩, ?_⟩
    rw [← Finset.prod_union hdisj, hsplit]
  · rintro ⟨a, ⟨u, hu, rfl⟩, b, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u ∪ v, Finset.union_subset_union hu hv, Finset.prod_union (hd.mono hu hv)⟩

theorem productStabilizer_mono {s t : Finset G} (hst : s ⊆ t) :
    productStabilizer s ≤ productStabilizer t := by
  classical
  intro g hg x
  have hd : Disjoint s (t \ s) := by
    rw [Finset.disjoint_left]
    intro y hys hyt
    exact (Finset.mem_sdiff.mp hyt).2 hys
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, mem_subsetProducts_union hd, mem_subsetProducts_union hd]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨g * a, (hg a).mp ha, b, hb, mul_assoc g a b⟩
  · rintro ⟨a, ha, b, hb, he⟩
    refine ⟨g⁻¹ * a, (hg (g⁻¹ * a)).mpr ?_, b, hb, ?_⟩
    · simpa only [← mul_assoc, mul_inv_cancel, one_mul] using ha
    · calc
        (g⁻¹ * a) * b = g⁻¹ * (a * b) := mul_assoc _ _ _
        _ = x := by rw [he, ← mul_assoc, inv_mul_cancel, one_mul]

/-- A subgroup-covered subset product corrects the residue of a fixed product. -/
theorem exists_correcting_product {s : Finset G} {c r : G} {k : ℕ}
    (hc : c ^ (k + 1) ∈ productStabilizer s)
    (hr : r ∈ productStabilizer s) :
    ∃ w : Finset G, w ⊆ s ∧ (c ^ (k + 1)) * r * (∏ g ∈ w, g) = 1 := by
  have hmem : ((c ^ (k + 1)) * r)⁻¹ ∈ productStabilizer s :=
    (productStabilizer s).inv_mem ((productStabilizer s).mul_mem hc hr)
  obtain ⟨w, hw, hprod⟩ := productStabilizer_le_subsetProducts s hmem
  exact ⟨w, hw, by rw [hprod, mul_inv_cancel]⟩

/-- A quotient of index at most `a + 1` permits correction using an exponent at most `a`. -/
theorem exists_bounded_correcting_product [Finite G] {s : Finset G} {c r : G}
    {a : ℕ} (hi : (productStabilizer s).index ≤ a + 1)
    (hr : r ∈ productStabilizer s) :
    ∃ k ≤ a, ∃ w : Finset G, w ⊆ s ∧ c ^ (k + 1) * r * (∏ g ∈ w, g) = 1 := by
  have hn : (productStabilizer s).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨n, hnpos, hnbound, hpow⟩ :=
    (productStabilizer s).exists_pow_mem_of_index_ne_zero hn c
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
  exact ⟨k, Nat.le_of_succ_le_succ (hnbound.trans hi), exists_correcting_product hpow hr⟩

/-- Elements of a finite set outside a subgroup. -/
noncomputable def elementsOutside (s : Finset G) (H : Subgroup G) : Finset G := by
  classical
  exact s.filter (fun x => x ∉ H)

/-- The largest dyadic power at most `p` is in the problem's interval. -/
theorem dyadicPower_in_interval {p : ℕ} (hp : 2 ≤ p) :
    0 < Nat.log 2 p ∧ (p + 1) / 2 ≤ 2 ^ Nat.log 2 p ∧ 2 ^ Nat.log 2 p ≤ p := by
  have hlo := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  rw [Nat.succ_eq_add_one, pow_succ] at hhi
  exact ⟨Nat.log_pos (by decide) hp, by omega, hlo⟩

/-- Pick a single minimizing witness from each nonempty finite candidate set.
This lets an eventual witness for each tolerance yield one function for all tolerances. -/
theorem exists_minimizing_selector {ι β Γ : Type*} [LinearOrder Γ]
    (C : ι → Finset β) (err : ι → β → Γ) (fallback : β) :
    ∃ d : ι → β, ∀ p, (C p).Nonempty →
      d p ∈ C p ∧ ∀ x ∈ C p, err p (d p) ≤ err p x := by
  classical
  let d (p : ι) : β := if h : (C p).Nonempty then
    Classical.choose (Finset.exists_min_image (C p) (err p) h) else fallback
  refine ⟨d, ?_⟩
  intro p hp
  simpa only [d, dif_pos hp] using
    Classical.choose_spec (Finset.exists_min_image (C p) (err p) hp)

section Interval

variable {p : ℕ} [NeZero p]

/-- The natural representative of an invertible residue. -/
def residueValue (u : (ZMod p)ˣ) : ℕ := (u : ZMod p).val

theorem residueValue_injective : Function.Injective (residueValue (p := p)) := by
  intro a b h
  exact Units.ext (ZMod.val_injective p h)

/-- The residues of the primes in the half interval, excluding the modulus. -/
noncomputable def intervalPrimeUnits (p : ℕ) [NeZero p] : Finset (ZMod p)ˣ := by
  classical
  exact Finset.univ.filter fun u =>
    (p + 1) / 2 ≤ residueValue u ∧ (residueValue u).Prime

theorem intervalPrimeUnits_spec {u : (ZMod p)ˣ} (hu : u ∈ intervalPrimeUnits p) :
    (p + 1) / 2 ≤ residueValue u ∧ residueValue u < p ∧ (residueValue u).Prime := by
  classical
  have h := (Finset.mem_filter.mp hu).2
  exact ⟨h.1, ZMod.val_lt _, h.2⟩

/-- The prime powers occurring in the product in the question. -/
noncomputable def intervalPrimePowers (p : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc ((p + 1) / 2) p).filter IsPrimePow

noncomputable def intervalPrimePowerProduct (p : ℕ) : ℕ :=
  (intervalPrimePowers p).prod id

omit [NeZero p] in
private theorem dyadic_not_prime (hp : 5 ≤ p) :
    ¬ Nat.Prime (2 ^ Nat.log 2 p) := by
  intro h
  have h₂ : 2 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have he := (h.pow_eq_iff (a := 2) (k := Nat.log 2 p)).mp rfl
  omega

/-- The chosen residue representatives together with a factor of the dyadic power
produce a divisor of the interval prime-power product. -/
theorem divisor_from_interval_units (hp₅ : 5 ≤ p) {k : ℕ}
    (hk : k ≤ Nat.log 2 p) {s : Finset (ZMod p)ˣ} (hs : s ⊆ intervalPrimeUnits p) :
    2 ^ k * (∏ u ∈ s, residueValue u) ∣ intervalPrimePowerProduct p := by
  classical
  let b := 2 ^ Nat.log 2 p
  let t := s.image residueValue
  have hb : b ∈ intervalPrimePowers p := by
    obtain ⟨hpos, hlo, hhi⟩ := dyadicPower_in_interval (by omega : 2 ≤ p)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩,
      (isPrimePow_nat_iff _).mpr ⟨2, Nat.log 2 p, Nat.prime_two, hpos, rfl⟩⟩
  have ht : ∀ x ∈ t, x.Prime ∧ x ∈ intervalPrimePowers p := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h₁, h₂, h₃⟩ := intervalPrimeUnits_spec (hs hu)
    exact ⟨h₃, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨h₁, h₂.le⟩, h₃.isPrimePow⟩⟩
  have hn : b ∉ t := fun h => dyadic_not_prime hp₅ (ht b h).1
  have hsub : insert b t ⊆ intervalPrimePowers p := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    · exact (ht x hx).2
  have hprod : (∏ x ∈ t, x) = ∏ u ∈ s, residueValue u :=
    Finset.prod_image (fun a _ c _ h => residueValue_injective h)
  have hbig := Finset.prod_dvd_prod_of_subset _ _ id hsub
  rw [Finset.prod_insert hn] at hbig
  change b * (∏ x ∈ t, x) ∣ intervalPrimePowerProduct p at hbig
  rw [hprod] at hbig
  have hd : 2 ^ k * (∏ u ∈ s, residueValue u) ∣ b * (∏ u ∈ s, residueValue u) :=
    mul_dvd_mul (pow_dvd_pow (2 : ℕ) hk) (dvd_refl _)
  exact hd.trans hbig

private theorem cast_residueProduct (s : Finset (ZMod p)ˣ) :
    ((∏ u ∈ s, residueValue u : ℕ) : ZMod p) = (↑(∏ u ∈ s, u) : ZMod p) := by
  rw [Nat.cast_prod]
  change (∏ u ∈ s, (residueValue u : ZMod p)) = Units.coeHom (ZMod p) (∏ u ∈ s, u)
  rw [map_prod]
  exact Finset.prod_congr rfl (fun u _ => ZMod.natCast_zmod_val _)

omit [NeZero p] in
private theorem modEq_half_of_two_mul {d : ℕ} (hodd : p % 2 = 1)
    (hcop : Nat.Coprime 2 p) (h : Nat.ModEq p (2 * d) 1) :
    Nat.ModEq p d ((p + 1) / 2) := by
  have ht : 2 * ((p + 1) / 2) = p + 1 := by omega
  have h₁ : Nat.ModEq p 1 (2 * ((p + 1) / 2)) := by
    rw [ht, Nat.ModEq, Nat.add_mod]
    simp
  exact Nat.ModEq.cancel_left_of_coprime hcop.symm (h.trans h₁)

/-- The interval residue construction. Its cost is bounded by the size of the
reserve and the number of interval primes outside the stabilizer. -/
theorem exists_interval_divisor (hp : Nat.Prime p) (hp₅ : 5 ≤ p)
    {U : Finset (ZMod p)ˣ} (hU : U ⊆ intervalPrimeUnits p)
    (hi : (productStabilizer U).index ≤ Nat.log 2 p + 1) :
    ∃ (k : ℕ) (s : Finset (ZMod p)ˣ), k ≤ Nat.log 2 p ∧ s ⊆ intervalPrimeUnits p ∧
      (intervalPrimeUnits p \ s).card ≤
        U.card + (elementsOutside (intervalPrimeUnits p) (productStabilizer U)).card ∧
      let d := 2 ^ k * (∏ u ∈ s, residueValue u)
      0 < d ∧ d ∣ intervalPrimePowerProduct p ∧ Nat.ModEq p d ((p + 1) / 2) := by
  classical
  let A := intervalPrimeUnits p
  let H := productStabilizer U
  let R := (A \ U).filter fun u => u ∈ H
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  let c : (ZMod p)ˣ := ZMod.unitOfCoprime 2 hcop
  have hR : (∏ u ∈ R, u) ∈ H :=
    H.prod_mem fun u hu => (Finset.mem_filter.mp hu).2
  obtain ⟨k, hk, W, hW, hcorr⟩ :=
    exists_bounded_correcting_product (c := c) hi hR
  have hRA : R ⊆ A := fun _ hx => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
  have hRW : Disjoint R W := Finset.disjoint_left.mpr fun _ hr hw =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).2 (hW hw)
  let s := R ∪ W
  have hs : s ⊆ A := Finset.union_subset hRA (hW.trans hU)
  have hout : A \ s ⊆ U ∪ elementsOutside A H := by
    intro g hg
    obtain ⟨hgA, hgS⟩ := Finset.mem_sdiff.mp hg
    by_cases hgU : g ∈ U
    · exact Finset.mem_union_left _ hgU
    · have hgH : g ∉ H := by
        intro hgH
        exact hgS (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hgA, hgU⟩, hgH⟩ : g ∈ R))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hgA, hgH⟩)
  refine ⟨k, s, hk, hs, (Finset.card_le_card hout).trans (Finset.card_union_le _ _), ?_⟩
  let d := 2 ^ k * (∏ u ∈ s, residueValue u)
  change 0 < d ∧ d ∣ intervalPrimePowerProduct p ∧ Nat.ModEq p d ((p + 1) / 2)
  have hpos : 0 < d := Nat.mul_pos (pow_pos (by decide) _)
    (Finset.prod_pos fun u hu => (intervalPrimeUnits_spec (hs hu)).2.2.pos)
  have hcorr' :
      ((2 : ℕ) : ZMod p) ^ (k + 1) * (↑(∏ u ∈ R, u) : ZMod p) *
        (↑(∏ u ∈ W, u) : ZMod p) = 1 := by
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one, c,
      ZMod.coe_unitOfCoprime] using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hcorr
  have hc : ((2 * d : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simpa only [d, s, Finset.prod_union hRW, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
      cast_residueProduct, pow_succ', mul_assoc] using hcorr'
  exact ⟨hpos, divisor_from_interval_units hp₅ hk hs,
    modEq_half_of_two_mul hodd hcop ((ZMod.natCast_eq_natCast_iff _ _ _).mp hc)⟩

/-- The logarithmic weight of all the interval primes below the modulus. -/
noncomputable def intervalLogWeight (p : ℕ) [NeZero p] : ℝ :=
  ∑ u ∈ intervalPrimeUnits p, Real.log (residueValue u : ℝ)

/-- Removing one prime loses at most log p in weight, and the dyadic factor
adds at most log p. -/
theorem interval_log_error (hp₅ : 5 ≤ p) {k : ℕ} (hk : k ≤ Nat.log 2 p)
    {s : Finset (ZMod p)ˣ} (hs : s ⊆ intervalPrimeUnits p) :
    |Real.log ((2 ^ k * (∏ u ∈ s, residueValue u) : ℕ) : ℝ) -
      intervalLogWeight p| ≤
      ((intervalPrimeUnits p \ s).card + 1 : ℝ) * Real.log (p : ℝ) := by
  classical
  let A := intervalPrimeUnits p
  let f (u : (ZMod p)ˣ) := Real.log (residueValue u : ℝ)
  let b : ℕ := 2 ^ k
  have hb : 0 < (b : ℝ) := by exact_mod_cast (pow_pos (by decide : 0 < (2 : ℕ)) k)
  have hb' : b ≤ p :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hbnonneg : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by
    exact_mod_cast (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) k)))
  have hblog : Real.log (b : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log hb (by exact_mod_cast hb')
  have hpnonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have hpr (u : (ZMod p)ˣ) (hu : u ∈ A) : 1 ≤ (residueValue u : ℝ) := by
    exact_mod_cast (intervalPrimeUnits_spec hu).2.2.one_lt.le
  have hcast (u : (ZMod p)ˣ) (hu : u ∈ s) : (residueValue u : ℝ) ≠ 0 :=
    ne_of_gt ((by norm_num : (0 : ℝ) < 1).trans_le (hpr u (hs hu)))
  have hprod : (∏ u ∈ s, (residueValue u : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hcast
  have hlog :
      Real.log ((2 ^ k * (∏ u ∈ s, residueValue u) : ℕ) : ℝ) =
        Real.log (b : ℝ) + ∑ u ∈ s, f u := by
    change Real.log ((b * (∏ u ∈ s, residueValue u) : ℕ) : ℝ) = _
    rw [Nat.cast_mul, Nat.cast_prod, Real.log_mul hb.ne' hprod, Real.log_prod hcast]
  have hsplit : (∑ u ∈ A \ s, f u) + ∑ u ∈ s, f u = intervalLogWeight p :=
    Finset.sum_sdiff hs
  have hloss : 0 ≤ ∑ u ∈ A \ s, f u :=
    Finset.sum_nonneg fun u hu => Real.log_nonneg (hpr u (Finset.mem_sdiff.mp hu).1)
  have hloss' : ∑ u ∈ A \ s, f u ≤ ((A \ s).card : ℝ) * Real.log (p : ℝ) := by
    calc
      ∑ u ∈ A \ s, f u ≤ ∑ _u ∈ A \ s, Real.log (p : ℝ) := by
        apply Finset.sum_le_sum
        intro u hu
        have h₁ := intervalPrimeUnits_spec (Finset.mem_sdiff.mp hu).1
        exact Real.log_le_log (by exact_mod_cast h₁.2.2.pos) (by exact_mod_cast h₁.2.1.le)
      _ = _ := by simp
  rw [hlog, ← hsplit, abs_le]
  change -((((A \ s).card : ℝ) + 1) * Real.log (p : ℝ)) ≤ _ ∧ _ ≤ _
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg ((A \ s).card)) hpnonneg]

/-- A small reserve and a suitable index bound verify all the finite requirements
and bound the relative error by the prime log-weight error plus the reserve cost. -/
theorem exists_interval_divisor_with_error (hp : Nat.Prime p) (hp₅ : 5 ≤ p)
    {U : Finset (ZMod p)ˣ} (hU : U ⊆ intervalPrimeUnits p)
    (hi : (productStabilizer U).index ≤ Nat.log 2 p + 1) :
    ∃ d : ℕ, 0 < d ∧ d ∣ intervalPrimePowerProduct p ∧ Nat.ModEq p d ((p + 1) / 2) ∧
      |Real.log (d : ℝ) / ((p : ℝ) / 2) - 1| ≤
        |intervalLogWeight p / ((p : ℝ) / 2) - 1| +
          ((U.card + (elementsOutside (intervalPrimeUnits p)
            (productStabilizer U)).card : ℕ) + 1 : ℝ) * Real.log (p : ℝ) / ((p : ℝ) / 2) := by
  classical
  obtain ⟨k, s, hk, hs, hsCost, hd, hdvd, hmod⟩ := exists_interval_divisor hp hp₅ hU hi
  let d : ℕ := 2 ^ k * (∏ u ∈ s, residueValue u)
  refine ⟨d, hd, hdvd, hmod, ?_⟩
  let q : ℝ := (p : ℝ) / 2
  let lost : ℕ := U.card + (elementsOutside (intervalPrimeUnits p) (productStabilizer U)).card
  have hq : 0 < q := div_pos (by exact_mod_cast hp.pos) (by norm_num)
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hbound :
      |Real.log (d : ℝ) - intervalLogWeight p| ≤ ((lost : ℝ) + 1) * Real.log (p : ℝ) := by
    apply (interval_log_error hp₅ hk hs).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hsCost 1) hlog
  change |Real.log (d : ℝ) / q - 1| ≤
    |intervalLogWeight p / q - 1| + ((lost : ℝ) + 1) * Real.log (p : ℝ) / q
  calc
    |Real.log (d : ℝ) / q - 1| =
        |(intervalLogWeight p / q - 1) + (Real.log (d : ℝ) - intervalLogWeight p) / q| := by
          rw [sub_div]
          congr 1
          ring
    _ ≤ |intervalLogWeight p / q - 1| + |(Real.log (d : ℝ) - intervalLogWeight p) / q| :=
      abs_add_le _ _
    _ ≤ _ := by
      rw [abs_div, abs_of_pos hq]
      exact add_le_add (le_refl _) (div_le_div_of_nonneg_right hbound hq.le)

/-- The prime representatives are exactly the primes in the interval below p. -/
theorem image_intervalPrimeUnits (hp : Nat.Prime p) :
    (intervalPrimeUnits p).image residueValue =
      (Finset.Ico ((p + 1) / 2) p).filter Nat.Prime := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hlo, hhi, hpr⟩ := intervalPrimeUnits_spec hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, hpr⟩
  · intro hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    have hpr := (Finset.mem_filter.mp hn).2
    have hcop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr
      (fun hd => (not_le_of_gt hhi) (Nat.le_of_dvd hpr.pos hd))).symm
    let u := ZMod.unitOfCoprime n hcop
    have hval : residueValue u = n := by
      simp only [residueValue, u, ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt hhi]
    refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hval⟩
    simpa only [hval] using And.intro hlo hpr

/-- Express the prime log-weight through the Chebyshev function. -/
theorem intervalLogWeight_eq_theta (hp : Nat.Prime p) (hp₅ : 5 ≤ p) :
    intervalLogWeight p =
      Chebyshev.theta (p : ℝ) - Chebyshev.theta ((p : ℝ) / 2) - Real.log (p : ℝ) := by
  classical
  let t := (Finset.Ico ((p + 1) / 2) p).filter Nat.Prime
  let lo := (Finset.Ioc 0 (p / 2)).filter Nat.Prime
  let hi := (Finset.Ioc 0 p).filter Nat.Prime
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have htl : insert p t = hi \ lo := by
    ext n
    simp only [t, lo, hi, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_Ico, Finset.mem_Ioc, Finset.mem_sdiff]
    constructor
    · rintro (rfl | ⟨⟨h₁, h₂⟩, hn⟩)
      · refine ⟨⟨⟨hp.pos, le_rfl⟩, hp⟩, ?_⟩
        rintro ⟨⟨_, hle⟩, _⟩
        omega
      · refine ⟨⟨⟨hn.pos, h₂.le⟩, hn⟩, ?_⟩
        rintro ⟨⟨_, hle⟩, _⟩
        omega
    · rintro ⟨⟨⟨hpos, hle⟩, hpr⟩, hnot⟩
      have hlow : (p + 1) / 2 ≤ n := by
        by_contra! hh
        exact hnot ⟨⟨hpos, by omega⟩, hpr⟩
      rcases hle.lt_or_eq with hlt | heq
      · exact Or.inr ⟨⟨hlow, hlt⟩, hpr⟩
      · exact Or.inl heq
  have hlohi : lo ⊆ hi := by
    intro n hn
    obtain ⟨hr, h₃⟩ := Finset.mem_filter.mp hn
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h₁, by omega⟩, h₃⟩
  have hnt : p ∉ t := fun h => (lt_irrefl p) (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).2
  have hweight :
      intervalLogWeight p = ∑ n ∈ t, Real.log (n : ℝ) := by
    change intervalLogWeight p = ∑ n ∈ (Finset.Ico ((p + 1) / 2) p).filter Nat.Prime,
      Real.log (n : ℝ)
    rw [← image_intervalPrimeUnits hp]
    unfold intervalLogWeight
    rw [Finset.sum_image]
    exact fun _ _ _ _ h => residueValue_injective h
  have hsum :
      (∑ n ∈ insert p t, Real.log (n : ℝ)) + ∑ n ∈ lo, Real.log (n : ℝ) =
        ∑ n ∈ hi, Real.log (n : ℝ) := by
    rw [htl]
    exact Finset.sum_sdiff hlohi
  rw [Finset.sum_insert hnt, ← hweight] at hsum
  have hhi : Chebyshev.theta (p : ℝ) = ∑ n ∈ hi, Real.log (n : ℝ) := by
    simp [Chebyshev.theta, hi]
  have hlo : Chebyshev.theta ((p : ℝ) / 2) = ∑ n ∈ lo, Real.log (n : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_div_ofNat, Nat.floor_natCast]
  rw [hhi, hlo]
  linarith

end Interval

section Asymptotic

open Filter Topology

/-- Reduce the prime log-weight limit to the prime number theorem for theta. -/
theorem tendsto_theta_interval_ratio
    (hpnt : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => (Chebyshev.theta x - Chebyshev.theta (x / 2) - Real.log x) /
      (x / 2)) atTop (𝓝 1) := by
  have hhalf : Tendsto (fun x : ℝ => x / 2) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num) tendsto_id
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hs := ((hpnt.const_mul 2).sub (hpnt.comp hhalf)).sub (hlog.const_mul 2)
  have ht : Tendsto (fun x : ℝ => 2 * (Chebyshev.theta x / x) -
      Chebyshev.theta (x / 2) / (x / 2) - 2 * (Real.log x / x)) atTop (𝓝 1) := by
    convert hs using 1 <;> norm_num
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  field_simp [hx.ne']

/-- The original existence statement follows from prime asymptotics and the existence
of reserves whose normalized cost tends to zero. -/
theorem exists_interval_divisor_of_prime_asymptotic_and_reserves
    (hpnt : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1))
    (hreserve : ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → M ≤ p →
      ∃ U : Finset (ZMod p)ˣ, U ⊆ intervalPrimeUnits p ∧
        (productStabilizer U).index ≤ Nat.log 2 p + 1 ∧
        ((U.card + (elementsOutside (intervalPrimeUnits p)
          (productStabilizer U)).card : ℕ) + 1 : ℝ) * Real.log (p : ℝ) / ((p : ℝ) / 2) < δ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : ℕ, Nat.Prime p → N ≤ p →
      ∃ d : ℕ, 0 < d ∧ d ∣ intervalPrimePowerProduct p ∧ Nat.ModEq p d ((p + 1) / 2) ∧
        |Real.log (d : ℝ) / ((p : ℝ) / 2) - 1| < ε := by
  intro ε hε
  have he : 0 < ε / 2 := by positivity
  have ht := (tendsto_theta_interval_ratio hpnt).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht _ he)
  obtain ⟨N₂, hN₂⟩ := hreserve (ε / 2) he
  refine ⟨max 5 (max N₁ N₂), ?_⟩
  intro p hp hNp
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have h5 : 5 ≤ p := (le_max_left _ _).trans hNp
  have hNp₁ : N₁ ≤ p := ((le_max_left _ _).trans (le_max_right 5 _)).trans hNp
  have hNp₂ : N₂ ≤ p := ((le_max_right _ _).trans (le_max_right 5 _)).trans hNp
  have hweight : |intervalLogWeight p / ((p : ℝ) / 2) - 1| < ε / 2 := by
    rw [intervalLogWeight_eq_theta hp h5]
    simpa only [Function.comp_apply, Real.dist_eq] using hN₁ p hNp₁
  obtain ⟨U, hU, hi, hcost⟩ := hN₂ p hp hNp₂
  obtain ⟨d, hd, hdiv, hmod, heval⟩ := exists_interval_divisor_with_error hp h5 hU hi
  exact ⟨d, hd, hdiv, hmod, by linarith⟩

/-- Finite set of positive divisors in the required congruence class. -/
noncomputable def feasibleIntervalDivisors (p : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (intervalPrimePowerProduct p)).filter
    (fun d => d ∣ intervalPrimePowerProduct p ∧ Nat.ModEq p d ((p + 1) / 2))

theorem mem_feasibleIntervalDivisors {p d : ℕ} :
    d ∈ feasibleIntervalDivisors p ↔
      0 < d ∧ d ∣ intervalPrimePowerProduct p ∧ Nat.ModEq p d ((p + 1) / 2) := by
  classical
  constructor
  · intro h
    obtain ⟨hr, hdiv, hmod⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_Icc.mp hr).1, hdiv, hmod⟩
  · rintro ⟨hd, hdiv, hmod⟩
    have hp : 0 < intervalPrimePowerProduct p := by
      apply Finset.prod_pos
      intro x hx
      have hpow := (Finset.mem_filter.mp hx).2
      change 0 < x
      exact Nat.pos_of_ne_zero (fun he => not_isPrimePow_zero (he ▸ hpow))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd, Nat.le_of_dvd hp hdiv⟩, hdiv, hmod⟩

/-- The pointwise epsilon statement is sufficient to choose one divisor function
that satisfies every tolerance. -/
theorem interval_divisor_function_of_pointwise
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : ℕ, Nat.Prime p → N ≤ p →
      ∃ d : ℕ, 0 < d ∧ d ∣ intervalPrimePowerProduct p ∧ Nat.ModEq p d ((p + 1) / 2) ∧
        |Real.log (d : ℝ) / ((p : ℝ) / 2) - 1| < ε) :
    ∃ D : ℕ → ℕ,
      (∃ N : ℕ, ∀ p : ℕ, Nat.Prime p → N ≤ p →
        0 < D p ∧ D p ∣ intervalPrimePowerProduct p ∧ Nat.ModEq p (D p) ((p + 1) / 2)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : ℕ, Nat.Prime p → N ≤ p →
        |Real.log (D p : ℝ) / ((p : ℝ) / 2) - 1| < ε) := by
  let err (p d : ℕ) := |Real.log (d : ℝ) / ((p : ℝ) / 2) - 1|
  obtain ⟨D, hD⟩ := exists_minimizing_selector feasibleIntervalDivisors err 1
  refine ⟨D, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := h 1 zero_lt_one
    refine ⟨N, fun p hp hNp => ?_⟩
    obtain ⟨d, hd, hdiv, hmod, _⟩ := hN p hp hNp
    have hmem := mem_feasibleIntervalDivisors.mpr ⟨hd, hdiv, hmod⟩
    exact mem_feasibleIntervalDivisors.mp (hD p ⟨d, hmem⟩).1
  · intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun p hp hNp => ?_⟩
    obtain ⟨d, hd, hdiv, hmod, herr⟩ := hN p hp hNp
    have hmem := mem_feasibleIntervalDivisors.mpr ⟨hd, hdiv, hmod⟩
    exact ((hD p ⟨d, hmem⟩).2 d hmem).trans_lt herr

end Asymptotic

open Complex
open scoped BigOperators ComplexConjugate

noncomputable local instance {p : ℕ} [NeZero p] (H : Subgroup (ZMod p)ˣ) : Fintype H :=
  Fintype.ofFinite H

section SubgroupSums

variable {p : ℕ} [NeZero p]

private def subgroupResidue {H : Subgroup (ZMod p)ˣ} (u : H) : ZMod p :=
  ((u : (ZMod p)ˣ) : ZMod p)

omit [NeZero p] in
private theorem subgroupResidue_injective {H : Subgroup (ZMod p)ˣ} :
    Function.Injective (subgroupResidue (H := H)) :=
  fun _ _ h => Subtype.ext (Units.ext h)

noncomputable def subgroupExponentialSum (H : Subgroup (ZMod p)ˣ)
    (t : ZMod p) : ℂ := by
  classical
  exact ∑ u : H, ZMod.stdAddChar (t * subgroupResidue u)

private theorem stdAddChar_norm (z : ZMod p) : ‖ZMod.stdAddChar z‖ = 1 := by
  exact Circle.norm_coe (ZMod.toCircle z)

private theorem stdAddChar_conj (z : ZMod p) :
    conj (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  have hz : ZMod.stdAddChar z ≠ 0 := by
    have hnorm := stdAddChar_norm z
    intro he
    rw [he, norm_zero] at hnorm
    norm_num at hnorm
  apply mul_left_cancel₀ hz
  calc
    ZMod.stdAddChar z * conj (ZMod.stdAddChar z) = 1 := by
      rw [Complex.mul_conj', stdAddChar_norm]
      norm_num
    _ = ZMod.stdAddChar z * ZMod.stdAddChar (-z) := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private theorem stdAddChar_sum_mul (a : ZMod p) :
    (∑ t : ZMod p, ZMod.stdAddChar (a * t)) = if a = 0 then (p : ℂ) else 0 := by
  classical
  split_ifs with ha
  · simp [ha, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p ha)

theorem subgroupExponentialSum_moment (H : Subgroup (ZMod p)ˣ) :
    (∑ t : ZMod p, ‖subgroupExponentialSum H t‖ ^ 2) = (p : ℝ) * Fintype.card H := by
  classical
  let M (t : ZMod p) (u v : H) :=
    ZMod.stdAddChar ((subgroupResidue u - subgroupResidue v) * t)
  have hprod (t : ZMod p) :
      ((‖subgroupExponentialSum H t‖ ^ 2 : ℝ) : ℂ) = ∑ u : H, ∑ v : H, M t u v := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', subgroupExponentialSum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [stdAddChar_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  apply Complex.ofReal_injective
  push_cast
  calc
    ∑ t : ZMod p, ((‖subgroupExponentialSum H t‖ : ℝ) : ℂ) ^ 2 =
        ∑ t : ZMod p, ∑ u : H, ∑ v : H, M t u v := by
      exact Finset.sum_congr rfl fun t _ => by simpa only [ofReal_pow] using hprod t
    _ = ∑ u : H, ∑ v : H, ∑ t : ZMod p, M t u v := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = (p : ℂ) * Fintype.card H := by
      simp only [M, stdAddChar_sum_mul, sub_eq_zero, subgroupResidue_injective.eq_iff]
      simp [mul_comm]

private theorem subgroupExponentialSum_mul (H : Subgroup (ZMod p)ˣ) (t : ZMod p) (u : H) :
    subgroupExponentialSum H (t * subgroupResidue u) = subgroupExponentialSum H t := by
  classical
  unfold subgroupExponentialSum
  apply Fintype.sum_equiv (Equiv.mulLeft u)
  intro v
  change ZMod.stdAddChar ((t * subgroupResidue u) * subgroupResidue v) =
    ZMod.stdAddChar (t * subgroupResidue (u * v))
  simp only [subgroupResidue, Subgroup.coe_mul, Units.val_mul, mul_assoc]

/-- Multiplicative subgroups have additive Fourier coefficients at nonzero frequencies
of absolute value at most the square root of the prime modulus. -/
theorem subgroupExponentialSum_norm_le [Fact (Nat.Prime p)]
    (H : Subgroup (ZMod p)ˣ) {t : ZMod p} (ht : t ≠ 0) :
    ‖subgroupExponentialSum H t‖ ≤ Real.sqrt p := by
  classical
  let g (u : H) := t * subgroupResidue u
  have hg : Function.Injective g := fun _ _ he =>
    subgroupResidue_injective (mul_left_cancel₀ ht he)
  have hcard : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have hbound :
      (Fintype.card H : ℝ) * ‖subgroupExponentialSum H t‖ ^ 2 ≤
        (p : ℝ) * Fintype.card H := by
    rw [← subgroupExponentialSum_moment H]
    have hsum :
        ∑ u : H, ‖subgroupExponentialSum H (g u)‖ ^ 2 =
          (Fintype.card H : ℝ) * ‖subgroupExponentialSum H t‖ ^ 2 := by
      simp [g, subgroupExponentialSum_mul]
    rw [← hsum]
    rw [← Finset.sum_image (s := Finset.univ) (g := g)
      (f := fun v => ‖subgroupExponentialSum H v‖ ^ 2) hg.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hs : ‖subgroupExponentialSum H t‖ ^ 2 ≤ (p : ℝ) :=
    (mul_le_mul_iff_right₀ hcard).mp (by simpa [mul_comm] using hbound)
  rw [← Real.sqrt_sq (norm_nonneg (subgroupExponentialSum H t))]
  exact Real.sqrt_le_sqrt hs

end SubgroupSums

section IntervalMajorant

/-- Trigonometric majorant of the upper half of the residue interval. -/
noncomputable def upperHalfPolynomial (y : ℝ) : ℝ :=
  1 + (3 / 4) * y - y ^ 2 - y ^ 3 / 4 + y ^ 4 / 2

theorem one_le_upperHalfPolynomial {y : ℝ} (hy : 0 ≤ y) :
    1 ≤ upperHalfPolynomial y := by
  rw [show upperHalfPolynomial y = 1 + y * (1 - y)^2 * (2*y + 3) / 4 by
    unfold upperHalfPolynomial
    ring]
  exact le_add_of_nonneg_right (by positivity)

theorem upperHalfPolynomial_nonneg (y : ℝ) : 0 ≤ upperHalfPolynomial y := by
  by_cases hy : 0 ≤ y
  · exact zero_le_one.trans (one_le_upperHalfPolynomial hy)
  · rw [show upperHalfPolynomial y = (1 + y)^2 * (2*y^2 - 5*y + 4) / 4 by
      unfold upperHalfPolynomial
      ring]
    have hx : 0 ≤ 2*y^2 - 5*y + 4 := by nlinarith [sq_nonneg y]
    positivity

theorem upperHalfPolynomial_sin (x : ℝ) :
    upperHalfPolynomial (-Real.sin x) =
      11 / 16 - (9 / 16) * Real.sin x + Real.cos (2 * x) / 4 -
        Real.sin (3 * x) / 16 + Real.cos (4 * x) / 16 := by
  have h₃ : Real.sin (3 * x) = 3 * Real.sin x - 4 * Real.sin x ^ 3 := by
    rw [show 3*x = 2*x + x by ring, Real.sin_add, Real.sin_two_mul,
      Real.cos_two_mul_eq_one_sub]
    nlinarith [congrArg (fun z : ℝ => 2 * Real.sin x * z) (Real.sin_sq_add_cos_sq x)]
  have h₄ : Real.cos (4 * x) = 1 - 8 * Real.sin x ^ 2 + 8 * Real.sin x ^ 4 := by
    rw [show 4*x = 2*(2*x) by ring, Real.cos_two_mul, Real.cos_two_mul_eq_one_sub]
    ring
  rw [h₃, h₄, Real.cos_two_mul_eq_one_sub]
  unfold upperHalfPolynomial
  ring

end IntervalMajorant
section IntervalCounting

variable {p : ℕ} [NeZero p]

private noncomputable def residueAngle (z : ZMod p) : ℝ :=
  2 * Real.pi * (z.val : ℝ) / (p : ℝ)

private theorem stdAddChar_nat_mul_angle (n : ℕ) (z : ZMod p) :
    ZMod.stdAddChar ((n : ZMod p) * z) =
      Complex.exp ((((n : ℝ) * residueAngle z : ℝ) : ℂ) * Complex.I) := by
  rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, ZMod.stdAddChar_apply, ZMod.toCircle_apply,
    ← Complex.exp_nat_mul]
  congr 1
  unfold residueAngle
  push_cast
  ring

private theorem residueAngle_sin_nonpos {z : ZMod p}
    (hz : (p + 1) / 2 ≤ z.val) :
    Real.sin (residueAngle z) ≤ 0 := by
  have hpp : 0 < (p : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne p))
  have hv₁ : (p : ℝ) ≤ 2 * z.val := by exact_mod_cast (show p ≤ 2 * z.val by omega)
  have hv₂ : (z.val : ℝ) ≤ p := by exact_mod_cast (ZMod.val_lt z).le
  have hπ : 0 ≤ Real.pi := Real.pi_pos.le
  have hleft : Real.pi ≤ residueAngle z := by
    apply (le_div_iff₀ hpp).mpr
    nlinarith [mul_le_mul_of_nonneg_left hv₁ hπ]
  have hright : residueAngle z ≤ 2 * Real.pi := by
    apply (div_le_iff₀ hpp).mpr
    exact mul_le_mul_of_nonneg_left hv₂ (by positivity)
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hleft)
    (show residueAngle z - Real.pi ≤ Real.pi by linarith)
  rw [Real.sin_sub_pi] at h
  linarith

/-- An upper-half count using only four additive Fourier coefficients. -/
theorem subgroup_upper_half_card_le [Fact (Nat.Prime p)] (hp₅ : 5 ≤ p)
    (H : Subgroup (ZMod p)ˣ) (T : Finset H)
    (hT : ∀ u ∈ T, (p + 1) / 2 ≤ (subgroupResidue u).val) :
    (T.card : ℝ) ≤ (11 / 16) * Fintype.card H + (15 / 16) * Real.sqrt p := by
  classical
  let ang (u : H) := residueAngle (subgroupResidue u)
  have hre (n : ℕ) :
      ∑ u : H, Real.cos ((n : ℝ) * ang u) =
        (subgroupExponentialSum H (n : ZMod p)).re := by
    unfold subgroupExponentialSum
    simp [ang, Complex.re_sum, stdAddChar_nat_mul_angle, Complex.exp_re]
  have him (n : ℕ) :
      ∑ u : H, Real.sin ((n : ℝ) * ang u) =
        (subgroupExponentialSum H (n : ZMod p)).im := by
    unfold subgroupExponentialSum
    simp [ang, Complex.im_sum, stdAddChar_nat_mul_angle, Complex.exp_im]
  have hn (n : ℕ) (hn₁ : 0 < n) (hn₂ : n < p) : (n : ZMod p) ≠ 0 := by
    intro hn₀
    rw [← ZMod.val_cast_of_lt hn₂, hn₀, ZMod.val_zero] at hn₁
    exact (lt_irrefl 0) hn₁
  have hnorm (n : ℕ) (hn₁ : 0 < n) (hn₂ : n < p) :
      ‖subgroupExponentialSum H (n : ZMod p)‖ ≤ Real.sqrt p :=
    subgroupExponentialSum_norm_le H (hn n hn₁ hn₂)
  have h₁ : -(subgroupExponentialSum H (1 : ℕ)).im ≤ Real.sqrt p :=
    (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (hnorm 1 (by decide) (by omega)))
  have h₂ : (subgroupExponentialSum H (2 : ℕ)).re ≤ Real.sqrt p :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hnorm 2 (by decide) (by omega)))
  have h₃ : -(subgroupExponentialSum H (3 : ℕ)).im ≤ Real.sqrt p :=
    (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (hnorm 3 (by decide) (by omega)))
  have h₄ : (subgroupExponentialSum H (4 : ℕ)).re ≤ Real.sqrt p :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hnorm 4 (by decide) (by omega)))
  have hh₁ : -(∑ u : H, Real.sin (ang u)) ≤ Real.sqrt p := by
    have he : ∑ u : H, Real.sin (ang u) = (subgroupExponentialSum H (1 : ℕ)).im := by
      simpa only [Nat.cast_one, one_mul] using him 1
    rwa [he]
  have hh₂ : ∑ u : H, Real.cos (2 * ang u) ≤ Real.sqrt p := by
    simpa only [Nat.cast_ofNat] using ((hre 2).symm ▸ h₂)
  have hh₃ : -(∑ u : H, Real.sin (3 * ang u)) ≤ Real.sqrt p := by
    simpa only [Nat.cast_ofNat] using ((him 3).symm ▸ h₃)
  have hh₄ : ∑ u : H, Real.cos (4 * ang u) ≤ Real.sqrt p := by
    simpa only [Nat.cast_ofNat] using ((hre 4).symm ▸ h₄)
  calc
    (T.card : ℝ) = ∑ _u ∈ T, (1 : ℝ) := by simp
    _ ≤ ∑ u ∈ T, upperHalfPolynomial (-Real.sin (ang u)) := by
      apply Finset.sum_le_sum
      intro u hu
      exact one_le_upperHalfPolynomial (neg_nonneg.mpr (residueAngle_sin_nonpos (hT u hu)))
    _ ≤ ∑ u : H, upperHalfPolynomial (-Real.sin (ang u)) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => upperHalfPolynomial_nonneg _)
    _ ≤ _ := by
      simp only [upperHalfPolynomial_sin, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith

end IntervalCounting

section IntervalIndex

variable {p : ℕ} [NeZero p]

/-- Lower prime weight and the four-frequency upper-half count force the subgroup
index below the number of available dyadic exponents. -/
theorem index_le_log_of_interval_weight (hp : Nat.Prime p) (hp₅ : 5 ≤ p)
    (H : Subgroup (ZMod p)ˣ)
    (hweight : (99 / 200) * (p : ℝ) ≤ intervalLogWeight p)
    (hout : ((elementsOutside (intervalPrimeUnits p) H).card : ℝ) *
      Real.log (p : ℝ) ≤ (p : ℝ) / 200)
    (hsqrt : 200 * Real.sqrt (p : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ)) :
    H.index ≤ Nat.log 2 p := by
  classical
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let A := intervalPrimeUnits p
  let B := A.filter fun u => u ∈ H
  let T : Finset H := A.subtype fun u => u ∈ H
  let f (u : (ZMod p)ˣ) := Real.log (residueValue u : ℝ)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hsum (s : Finset (ZMod p)ˣ) (hs : s ⊆ A) :
      ∑ u ∈ s, f u ≤ (s.card : ℝ) * Real.log (p : ℝ) := by
    calc
      ∑ u ∈ s, f u ≤ ∑ _u ∈ s, Real.log (p : ℝ) := by
        apply Finset.sum_le_sum
        intro u hu
        have h := intervalPrimeUnits_spec (hs hu)
        exact Real.log_le_log (by exact_mod_cast h.2.2.pos) (by exact_mod_cast h.2.1.le)
      _ = _ := by simp
  have hsplit : (∑ u ∈ B, f u) + ∑ u ∈ elementsOutside A H, f u = intervalLogWeight p :=
    Finset.sum_filter_add_sum_filter_not A (fun u => u ∈ H) f
  have hsumB := hsum B (Finset.filter_subset _ _)
  have hsumO := hsum (elementsOutside A H) (Finset.filter_subset _ _)
  have hlow : (49 / 100) * (p : ℝ) ≤ (B.card : ℝ) * Real.log (p : ℝ) := by
    change ((elementsOutside A H).card : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) / 200 at hout
    linarith
  have hTcard : T.card = B.card := Finset.card_subtype _ _
  have hBcard : B.card ≤ Nat.card H := by
    rw [← hTcard, Nat.card_eq_fintype_card]
    exact T.card_le_univ
  have hsqrtH : 80 * Real.sqrt (p : ℝ) ≤ (Nat.card H : ℝ) := by
    apply (mul_le_mul_iff_right₀ hlog).mp
    have h := mul_le_mul_of_nonneg_right (by exact_mod_cast hBcard :
      (B.card : ℝ) ≤ (Nat.card H : ℝ)) hlog.le
    linarith
  have hTweight : (T.card : ℝ) ≤ (11 / 16) * (Nat.card H : ℝ) +
      (15 / 16) * Real.sqrt (p : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    apply subgroup_upper_half_card_le hp₅ H T
    intro u hu
    have huA : (u : (ZMod p)ˣ) ∈ intervalPrimeUnits p :=
      Finset.mem_subtype.mp hu
    exact (intervalPrimeUnits_spec huA).1
  have hupper : (B.card : ℝ) ≤ (7 / 10) * (Nat.card H : ℝ) := by
    rw [← hTcard]
    linarith [Real.sqrt_nonneg (p : ℝ)]
  have hgap : (49 / 100) * (p : ℝ) ≤
      (7 / 10) * (Nat.card H : ℝ) * Real.log (p : ℝ) :=
    hlow.trans (mul_le_mul_of_nonneg_right hupper hlog.le)
  have hcard : H.index * Nat.card H = p - 1 := by
    rw [H.index_mul_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp]
  have hprod : (H.index : ℝ) * (Nat.card H : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (hcard ▸ Nat.sub_le p 1)
  have hidx : (49 / 100) * (H.index : ℝ) ≤ (7 / 10) * Real.log (p : ℝ) := by
    apply (mul_le_mul_iff_right₀ hp').mp
    calc
      (p : ℝ) * ((49 / 100) * (H.index : ℝ)) =
          ((49 / 100) * (p : ℝ)) * (H.index : ℝ) := by ring
      _ ≤ ((7 / 10) * (Nat.card H : ℝ) * Real.log (p : ℝ)) * (H.index : ℝ) :=
        mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg _)
      _ = ((7 / 10) * Real.log (p : ℝ)) * ((H.index : ℝ) * (Nat.card H : ℝ)) := by ring
      _ ≤ ((7 / 10) * Real.log (p : ℝ)) * (p : ℝ) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by ring
  have hl₂ : Real.log 2 ≤ 7 / 10 := Real.log_two_lt_d9.le.trans (by norm_num)
  have he : (H.index : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
    calc
      _ ≤ (H.index : ℝ) * (7 / 10) := mul_le_mul_of_nonneg_left hl₂ (Nat.cast_nonneg _)
      _ ≤ _ := by linarith
  have hpow : (2 : ℝ) ^ H.index ≤ p :=
    (Real.log_le_log_iff (by positivity) hp').mp (by rwa [Real.log_pow])
  exact Nat.le_log_of_pow_le (by decide) (by exact_mod_cast hpow)

end IntervalIndex
section RemainingInputs

open Filter Topology

private theorem eventually_small_sqrt_log :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p →
      200 * Real.sqrt (p : ℝ) * Real.log (p : ℝ) ≤ p := by
  have ht : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
  have hs := Metric.tendsto_nhds.mp (ht.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
    (1 / 200) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs
  refine ⟨max 1 N, ?_⟩
  intro p hp
  have hpp : 0 < (p : ℝ) := by exact_mod_cast ((le_max_left 1 N).trans hp)
  have he : |Real.log (p : ℝ) / Real.sqrt (p : ℝ)| < 1 / 200 := by
    simpa only [Function.comp_apply, Real.dist_eq, sub_zero] using hN p ((le_max_right 1 N).trans hp)
  have hlog := (div_lt_iff₀ (Real.sqrt_pos.2 hpp)).mp ((le_abs_self _).trans_lt he)
  have hmul := mul_le_mul_of_nonneg_left hlog.le (Real.sqrt_nonneg (p : ℝ))
  nlinarith [Real.sq_sqrt hpp.le]

/-- The pointwise statement, with only the prime number theorem and a small-reserve
theorem as inputs. The upper-half estimate supplies the missing index bound. -/
theorem exists_interval_divisor_of_prime_asymptotic_and_small_reserves
    (hpnt : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1))
    (hsmall : ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → M ≤ p →
      ∃ U : Finset (ZMod p)ˣ, U ⊆ intervalPrimeUnits p ∧
        ((U.card + (elementsOutside (intervalPrimeUnits p)
          (productStabilizer U)).card : ℕ) + 1 : ℝ) * Real.log (p : ℝ) / ((p : ℝ) / 2) < δ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : ℕ, Nat.Prime p → N ≤ p →
      ∃ d : ℕ, 0 < d ∧ d ∣ intervalPrimePowerProduct p ∧ Nat.ModEq p d ((p + 1) / 2) ∧
        |Real.log (d : ℝ) / ((p : ℝ) / 2) - 1| < ε := by
  apply exists_interval_divisor_of_prime_asymptotic_and_reserves hpnt
  intro δ hδ
  let η : ℝ := min δ (1 / 100)
  have hη : 0 < η := lt_min hδ (by norm_num)
  obtain ⟨N₁, hN₁⟩ := hsmall η hη
  have ht := (tendsto_theta_interval_ratio hpnt).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht (1 / 100) (by norm_num))
  obtain ⟨N₃, hN₃⟩ := eventually_small_sqrt_log
  refine ⟨max (max 5 N₁) (max N₂ N₃), ?_⟩
  intro p inst hp hNp
  have h5 : 5 ≤ p := by omega
  obtain ⟨U, hU, hcost⟩ := hN₁ p hp (by omega)
  have hP : 0 < (p : ℝ) / 2 := div_pos (by exact_mod_cast hp.pos) (by norm_num)
  have hθ : |intervalLogWeight p / ((p : ℝ) / 2) - 1| < 1 / 100 := by
    rw [intervalLogWeight_eq_theta hp h5]
    simpa only [Function.comp_apply, Real.dist_eq] using hN₂ p (by omega)
  have hweight : (99 / 200) * (p : ℝ) ≤ intervalLogWeight p := by
    have he := (abs_lt.mp hθ).1
    have hq : 99 / 100 < intervalLogWeight p / ((p : ℝ) / 2) := by linarith
    linarith [(lt_div_iff₀ hP).mp hq]
  let o := (elementsOutside (intervalPrimeUnits p) (productStabilizer U)).card
  have ho : (o : ℝ) ≤ ((U.card + o : ℕ) + 1 : ℝ) := by
    exact_mod_cast (show o ≤ U.card + o + 1 by omega)
  have hout : (o : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) / 200 := by
    calc
      _ ≤ ((U.card + o : ℕ) + 1 : ℝ) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right ho (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
      _ ≤ η * ((p : ℝ) / 2) := (div_lt_iff₀ hP).mp hcost |>.le
      _ ≤ _ := by
        have he : η ≤ 1 / 100 := min_le_right _ _
        linarith [mul_le_mul_of_nonneg_right he hP.le]
  have hi := index_le_log_of_interval_weight hp h5 (productStabilizer U)
    hweight hout (hN₃ p (by omega))
  exact ⟨U, hU, hi.trans (Nat.le_succ _), hcost.trans_le (min_le_left _ _)⟩

end RemainingInputs


open scoped Pointwise

section WordPowers

variable {G : Type*} [Group G] [DecidableEq G] [Fintype G]

private theorem pow_eq_univ_of_eq_succ {B : Finset G} (h₁ : 1 ∈ B)
    (hgen : ∀ x : G, ∃ n : ℕ, x ∈ B ^ n) {n : ℕ}
    (he : B ^ n = B ^ (n + 1)) : B ^ n = Finset.univ := by
  have h (k : ℕ) : B ^ (n + k) = B ^ n := by
    induction k with
    | zero => rfl
    | succ k hi =>
      rw [Nat.add_succ, pow_succ, hi, ← pow_succ, ← he]
  apply Finset.eq_univ_of_forall
  intro x
  obtain ⟨k, hk⟩ := hgen x
  rw [← h k]
  exact Finset.pow_subset_pow_right h₁ (by omega : k ≤ n + k) hk

omit [Fintype G] in
private theorem card_add_le_card_pow_three {B : Finset G} (h₁ : 1 ∈ B)
    (hinv : ∀ b ∈ B, b⁻¹ ∈ B) {n : ℕ}
    (hg : ∃ g ∈ B ^ (n + 2), g ∉ B ^ (n + 1)) :
    (B ^ n).card + B.card ≤ (B ^ (n + 3)).card := by
  obtain ⟨g, hg, hng⟩ := hg
  let C := B.image (fun b => g * b)
  have hC : C ⊆ B ^ (n + 3) := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]
    exact Finset.mul_mem_mul hg hb
  have hd : Disjoint (B ^ n) C := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx'
    have hm := Finset.mul_mem_mul hx (hinv b hb)
    apply hng
    rw [pow_succ]
    simpa only [mul_inv_cancel_right] using hm
  have hc := Finset.card_le_card (Finset.union_subset
    (Finset.pow_subset_pow_right h₁ (by omega : n ≤ n + 3)) hC)
  have hcc : C.card = B.card :=
    Finset.card_image_of_injective B (fun _ _ h => mul_left_cancel h)
  rw [Finset.card_union_of_disjoint hd, hcc] at hc
  exact hc

/-- A symmetric generating set of size k in a finite group of size N
covers the group by words of length at most three times the ceiling of N/k. -/
theorem pow_eq_univ_of_mul_card_le {B : Finset G} (h₁ : 1 ∈ B)
    (hinv : ∀ b ∈ B, b⁻¹ ∈ B) (hgen : ∀ x : G, ∃ n : ℕ, x ∈ B ^ n)
    {d : ℕ} (hd : Fintype.card G ≤ d * B.card) :
    B ^ (3 * d) = Finset.univ := by
  by_contra hb
  have hsep (j : ℕ) (hj : j < d) :
      ∃ g ∈ B ^ (3 * j + 2), g ∉ B ^ (3 * j + 1) := by
    by_contra! hall
    have hle : B ^ (3 * j + 2) ⊆ B ^ (3 * j + 1) := hall
    have he : B ^ (3 * j + 1) = B ^ (3 * j + 2) :=
      Finset.Subset.antisymm (Finset.pow_subset_pow_right h₁ (by omega)) hle
    have hu := pow_eq_univ_of_eq_succ h₁ hgen he
    apply hb
    apply Finset.eq_univ_of_forall
    intro x
    apply Finset.pow_subset_pow_right h₁ (by omega : 3 * j + 1 ≤ 3 * d)
    simp [hu]
  have hcard (j : ℕ) (hjd : j ≤ d) : 1 + j * B.card ≤ (B ^ (3 * j)).card := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj : j < d := by omega
      have hg := card_add_le_card_pow_three h₁ hinv (hsep j hj)
      calc
        1 + (j + 1) * B.card = 1 + j * B.card + B.card := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        _ ≤ (B ^ (3 * j)).card + B.card := Nat.add_le_add_right (ih (by omega)) _
        _ ≤ (B ^ (3 * (j + 1))).card := by
          simpa only [Nat.mul_add, Nat.mul_one] using hg
  have hmax := (B ^ (3 * d)).card_le_univ
  have htot := hcard d le_rfl
  omega

end WordPowers
section TranslationGain

variable {G : Type*} [Group G] [DecidableEq G]

private def leftTranslate (g : G) (s : Finset G) : Finset G := s.image (fun x => g * x)

private theorem mem_leftTranslate {g x : G} {s : Finset G} :
    x ∈ leftTranslate g s ↔ g⁻¹ * x ∈ s := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa only [inv_mul_cancel_left] using hy
  · intro hx
    exact Finset.mem_image.mpr ⟨g⁻¹ * x, hx, by simp⟩

private theorem leftTranslate_card (g : G) (s : Finset G) :
    (leftTranslate g s).card = s.card :=
  Finset.card_image_of_injective s (fun _ _ h => mul_left_cancel h)

private theorem leftTranslate_sdiff (g : G) (s t : Finset G) :
    leftTranslate g (s \ t) = leftTranslate g s \ leftTranslate g t := by
  ext x
  simp only [mem_leftTranslate, Finset.mem_sdiff]

private theorem leftTranslate_mul (a b : G) (s : Finset G) :
    leftTranslate a (leftTranslate b s) = leftTranslate (a * b) s := by
  ext x
  simp only [mem_leftTranslate, mul_inv_rev, mul_assoc]

private theorem leftTranslate_one (s : Finset G) : leftTranslate 1 s = s := by
  ext x
  simp only [mem_leftTranslate, inv_one, one_mul]

/-- Number of points newly covered by a left translation of a set. -/
def translationGain (s : Finset G) (a : G) : ℕ := (leftTranslate a s \ s).card

@[simp] theorem translationGain_one (s : Finset G) : translationGain s 1 = 0 := by
  simp [translationGain, leftTranslate_one]

theorem translationGain_inv (s : Finset G) (a : G) :
    translationGain s a⁻¹ = translationGain s a := by
  unfold translationGain
  rw [← leftTranslate_card a (leftTranslate a⁻¹ s \ s), leftTranslate_sdiff,
    leftTranslate_mul, mul_inv_cancel, leftTranslate_one]
  exact Finset.card_sdiff_eq_card_sdiff_iff.mpr (leftTranslate_card a s).symm

/-- The size of the new part of a translate is subadditive under composition. -/
theorem translationGain_mul_le (s : Finset G) (a b : G) :
    translationGain s (a * b) ≤ translationGain s a + translationGain s b := by
  let X := leftTranslate (a * b) s
  let Y := leftTranslate a s
  have hs : X \ s ⊆ (Y \ s) ∪ (X \ Y) := by
    intro x hx
    obtain ⟨hxX, hxS⟩ := Finset.mem_sdiff.mp hx
    by_cases hxY : x ∈ Y
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxY, hxS⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxX, hxY⟩)
  have he : (X \ Y).card = translationGain s b := by
    change (leftTranslate (a * b) s \ leftTranslate a s).card = (leftTranslate b s \ s).card
    rw [← leftTranslate_mul, ← leftTranslate_sdiff, leftTranslate_card]
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans_eq (by rw [he]; rfl))

private theorem translationGain_eq_sum (s : Finset G) (a : G) :
    translationGain s a = ∑ x ∈ s, if a * x ∈ s then 0 else 1 := by
  have h : leftTranslate a (s.filter fun x => a * x ∉ s) = leftTranslate a s \ s := by
    ext x
    simp only [mem_leftTranslate, Finset.mem_sdiff, Finset.mem_filter, mul_inv_cancel_left]
  unfold translationGain
  rw [← h, leftTranslate_card, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun x _ => by by_cases hx : a * x ∈ s <;> simp [hx])

theorem sum_translationGain [Fintype G] (s : Finset G) :
    (∑ a : G, translationGain s a) = s.card * (Fintype.card G - s.card) := by
  have hinner (x : G) : (∑ a : G, if a * x ∈ s then 0 else 1) =
      Fintype.card G - s.card := by
    let f (y : G) : ℕ := if y ∈ s then 0 else 1
    change (∑ a : G, f (a * x)) = _
    have he : (∑ a : G, f (a * x)) = ∑ a : G, f a :=
      Fintype.sum_equiv (Equiv.mulRight x) _ _ (fun _ => rfl)
    rw [he]
    have hs : Finset.univ \ s = (Finset.univ : Finset G).filter (fun a => a ∉ s) := by
      ext a
      simp
    rw [← Finset.card_univ, ← Finset.card_sdiff_of_subset (Finset.subset_univ s),
      hs, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun a _ => by by_cases ha : a ∈ s <;> simp [f, ha])
  simp_rw [translationGain_eq_sum]
  rw [Finset.sum_comm]
  simp_rw [hinner]
  simp

/-- A translation from a symmetric short-word generating set has large gain
unless the set being translated is nearly empty or nearly full. -/
theorem exists_translationGain_of_short_words [Fintype G]
    (s R : Finset G) (hR : R.Nonempty) {d : ℕ}
    (hwords : (insert 1 (R ∪ R⁻¹)) ^ (3 * d) = (Finset.univ : Finset G)) :
    ∃ a ∈ R, min s.card (Fintype.card G - s.card) ≤ 6 * d * translationGain s a := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image R (translationGain s) hR
  refine ⟨a, ha, ?_⟩
  let B := insert 1 (R ∪ R⁻¹)
  let m := translationGain s a
  have hb (b : G) (hb : b ∈ B) : translationGain s b ≤ m := by
    rcases Finset.mem_insert.mp hb with rfl | hb
    · simp
    · rcases Finset.mem_union.mp hb with hr | hr
      · exact hmax b hr
      · have hi : b⁻¹ ∈ R := Finset.mem_inv'.mp hr
        exact (translationGain_inv s b).symm.le.trans (hmax b⁻¹ hi)
  have hpow (n : ℕ) (g : G) (hg : g ∈ B ^ n) : translationGain s g ≤ n * m := by
    induction n generalizing g with
    | zero =>
      have hg₁ : g = 1 := by simpa using hg
      simp [hg₁]
    | succ n ih =>
      rw [pow_succ] at hg
      obtain ⟨x, hx, b, hb', rfl⟩ := Finset.mem_mul.mp hg
      exact (translationGain_mul_le s x b).trans
        (by simpa only [Nat.succ_mul] using Nat.add_le_add (ih x hx) (hb b hb'))
  have hsum : s.card * (Fintype.card G - s.card) ≤ Fintype.card G * (3 * d * m) := by
    rw [← sum_translationGain]
    calc
      _ ≤ ∑ _x : G, (3 * d * m) := Finset.sum_le_sum (fun g _ =>
        hpow (3 * d) g (by rw [show B ^ (3 * d) = Finset.univ from hwords]; simp))
      _ = _ := by simp
  let N := Fintype.card G
  let k := s.card
  have hk : k ≤ N := s.card_le_univ
  have hN : 0 < N := Fintype.card_pos
  have hmin : N * min k (N - k) ≤ 2 * (k * (N - k)) := by
    by_cases hs : k ≤ N - k
    · rw [min_eq_left hs]
      calc
        N * k ≤ (2 * (N - k)) * k := Nat.mul_le_mul_right k (by omega)
        _ = _ := by ac_rfl
    · rw [min_eq_right (by omega : N - k ≤ k)]
      calc
        N * (N - k) ≤ (2 * k) * (N - k) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := Nat.mul_assoc _ _ _
  have hh : N * min k (N - k) ≤ N * (6 * d * m) := calc
    N * min k (N - k) ≤ 2 * (k * (N - k)) := hmin
    _ ≤ 2 * (N * (3 * d * m)) := Nat.mul_le_mul_left 2 hsum
    _ = N * (6 * d * m) := by ring
  exact Nat.le_of_mul_le_mul_left hh hN

end TranslationGain


section CoveringProducts

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- Finite set of products of subsets, with each factor used at most once. -/
def subsetProductFinset (s : Finset G) : Finset G :=
  s.powerset.image (fun t => ∏ g ∈ t, g)

theorem mem_subsetProductFinset {s : Finset G} {g : G} :
    g ∈ subsetProductFinset s ↔ ∃ t ⊆ s, (∏ x ∈ t, x) = g := by
  simp only [subsetProductFinset, Finset.mem_image, Finset.mem_powerset]

private theorem one_mem_subsetProductFinset (s : Finset G) : 1 ∈ subsetProductFinset s :=
  mem_subsetProductFinset.mpr ⟨∅, Finset.empty_subset _, by simp⟩

private theorem subsetProductFinset_insert {s : Finset G} {a : G} (ha : a ∉ s) :
    subsetProductFinset (insert a s) =
      subsetProductFinset s ∪ leftTranslate a (subsetProductFinset s) := by
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, rfl⟩ := mem_subsetProductFinset.mp hx
    by_cases hta : a ∈ t
    · apply Finset.mem_union_right
      have he : t.erase a ⊆ s := by
        intro z hz
        obtain ⟨hne, hzt⟩ := Finset.mem_erase.mp hz
        exact (Finset.mem_insert.mp (ht hzt)).resolve_left hne
      exact Finset.mem_image.mpr ⟨∏ z ∈ t.erase a, z, mem_subsetProductFinset.mpr ⟨_, he, rfl⟩,
        Finset.mul_prod_erase t id hta⟩
    · apply Finset.mem_union_left
      refine mem_subsetProductFinset.mpr ⟨t, ?_, rfl⟩
      intro z hz
      rcases Finset.mem_insert.mp (ht hz) with rfl | hzs
      · exact (hta hz).elim
      · exact hzs
  · intro hx
    rcases Finset.mem_union.mp hx with hs | ht
    · obtain ⟨t, hts, rfl⟩ := mem_subsetProductFinset.mp hs
      exact mem_subsetProductFinset.mpr ⟨t, hts.trans (Finset.subset_insert _ _), rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨t, hts, rfl⟩ := mem_subsetProductFinset.mp hy
      exact mem_subsetProductFinset.mpr
        ⟨insert a t, Finset.insert_subset_insert a hts, Finset.prod_insert (fun ht => ha (hts ht))⟩

private theorem card_subsetProductFinset_insert {s : Finset G} {a : G} (ha : a ∉ s) :
    (subsetProductFinset (insert a s)).card =
      (subsetProductFinset s).card + translationGain (subsetProductFinset s) a := by
  rw [subsetProductFinset_insert ha, translationGain, Nat.add_comm, Finset.card_sdiff_add_card,
    Finset.union_comm]

private def coverScore (N d t s : ℕ) : ℕ :=
  min t s + (s * (6 * d)) / t + (s + t - N)

private theorem coverScore_bound {N d t s : ℕ} (ht : 0 < t) (hN : N ≤ t * t)
    (hs : s ≤ N) : coverScore N d t s ≤ (6 * d + 2) * t := by
  have hmul : s * (6 * d) ≤ t * (6 * d * t) := calc
    _ ≤ (t * t) * (6 * d) := Nat.mul_le_mul_right _ (hs.trans hN)
    _ = _ := by ac_rfl
  have hd := Nat.div_le_div_right (c := t) hmul
  rw [Nat.mul_div_cancel_left _ ht] at hd
  have hn : s + t - N ≤ t := by omega
  have hm : min t s ≤ t := min_le_left _ _
  unfold coverScore
  rw [Nat.add_mul]
  omega

private theorem coverScore_grows {N d t s Δ : ℕ}
    (ht : 0 < t) (hs : s < N) (hΔ : 0 < Δ) (hg : min s (N - s) ≤ 6 * d * Δ) :
    coverScore N d t s + 1 ≤ coverScore N d t (s + Δ) := by
  have hm := min_le_min_left t (Nat.le_add_right s Δ)
  have h₁ := Nat.div_le_div_right (c := t) (Nat.mul_le_mul_right (6 * d) (Nat.le_add_right s Δ))
  have h₂ := Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.le_add_right s Δ) t) N
  unfold coverScore
  by_cases hsmall : s < t
  · have : min t s + 1 ≤ min t (s + Δ) := by omega
    omega
  by_cases hlarge : N - s < t
  · have : s + t - N + 1 ≤ s + Δ + t - N := by omega
    omega
  have hscale : t ≤ (6 * d) * Δ := (le_min (by omega) (by omega)).trans hg
  have hq : (s * (6 * d)) / t + 1 ≤ ((s + Δ) * (6 * d)) / t := calc
    _ = (s * (6 * d) + t * 1) / t := (Nat.add_mul_div_left _ _ ht).symm
    _ ≤ _ := by
      apply Nat.div_le_div_right
      rw [Nat.mul_one, Nat.add_mul]
      exact Nat.add_le_add_left (by simpa only [Nat.mul_comm Δ] using hscale) _
  omega

/-- If every sufficiently large complement generates and is dense enough,
a bounded number of distinct factors suffices to realize every product. -/
theorem exists_covering_subset_from_dense_complements [Fintype G]
    (A : Finset G) {d t : ℕ} (ht : 0 < t) (hN : Fintype.card G ≤ t * t)
    (hR : ∀ U ⊆ A, U.card ≤ (6 * d + 2) * t →
      Fintype.card G ≤ d * (A \ U).card ∧
        ∀ x : G, ∃ n : ℕ, x ∈ (insert 1 ((A \ U) ∪ (A \ U)⁻¹)) ^ n) :
    ∃ U ⊆ A, U.card ≤ (6 * d + 2) * t ∧ subsetProductFinset U = Finset.univ := by
  let N := Fintype.card G
  let sz (U : Finset G) := (subsetProductFinset U).card
  let P := A.powerset.filter (fun U => U.card ≤ coverScore N d t (sz U))
  have hP : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image P sz hP
  have huP := Finset.mem_filter.mp hU
  have hu := Finset.mem_powerset.mp huP.1
  have hsz := (subsetProductFinset U).card_le_univ
  have hcardU := huP.2.trans (coverScore_bound ht hN hsz)
  refine ⟨U, hu, hcardU, ?_⟩
  by_contra hnot
  have hszlt : sz U < N := lt_of_le_of_ne hsz (fun he =>
    hnot ((subsetProductFinset U).card_eq_iff_eq_univ.mp he))
  have hszpos : 0 < sz U := Finset.card_pos.mpr ⟨1, one_mem_subsetProductFinset U⟩
  obtain ⟨hRU, hgen⟩ := hR U hu hcardU
  let R := A \ U
  let B := insert 1 (R ∪ R⁻¹)
  have hrN : R.Nonempty := by
    by_contra hn
    have hr0 : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hnorm : 0 < N := Fintype.card_pos
    change N ≤ d * R.card at hRU
    simp [hr0] at hRU
    omega
  have hb : ∀ b ∈ B, b⁻¹ ∈ B := by
    intro b hb'
    rcases Finset.mem_insert.mp hb' with rfl | h
    · simp [B]
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.inv_mem_inv h))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_inv'.mp h))
  have hBR : R ⊆ B := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  have hwords : B ^ (3 * d) = Finset.univ :=
    pow_eq_univ_of_mul_card_le (Finset.mem_insert_self _ _) hb hgen
      (hRU.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hBR)))
  obtain ⟨a, ha, hg⟩ := exists_translationGain_of_short_words (subsetProductFinset U) R hrN hwords
  let Δ := translationGain (subsetProductFinset U) a
  have hΔ : 0 < Δ := by
    have hm : 0 < min (sz U) (N - sz U) := lt_min hszpos (Nat.sub_pos_of_lt hszlt)
    change min (sz U) (N - sz U) ≤ 6 * d * Δ at hg
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hg
    omega
  obtain ⟨haA, haU⟩ := Finset.mem_sdiff.mp ha
  have hnew : sz (insert a U) = sz U + Δ := card_subsetProductFinset_insert haU
  have hnewP : insert a U ∈ P := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset haA hu), ?_⟩
    rw [Finset.card_insert_of_notMem haU, hnew]
    exact (Nat.add_le_add_right huP.2 1).trans (coverScore_grows ht hszlt hΔ hg)
  have hcontra := hmax (insert a U) hnewP
  omega

end CoveringProducts


section DenseSets

variable {G : Type*} [CommGroup G] [DecidableEq G]

private theorem inv_mem_pow_of_symmetric {B : Finset G}
    (hinv : ∀ b ∈ B, b⁻¹ ∈ B) {n : ℕ} {x : G} (hx : x ∈ B ^ n) :
    x⁻¹ ∈ B ^ n := by
  induction n generalizing x with
  | zero =>
    have he : x = 1 := by simpa using hx
    simp [he]
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
    rw [mul_inv_rev, pow_succ']
    exact Finset.mul_mem_mul (hinv b hb) (ih ha)

private def wordSubgroup (B : Finset G) (h : ∀ b ∈ B, b⁻¹ ∈ B) : Subgroup G where
  carrier := {x | ∃ n : ℕ, x ∈ B ^ n}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨n + m, by rw [pow_add]; exact Finset.mul_mem_mul hn hm⟩
  inv_mem' := fun ⟨n, hn⟩ => ⟨n, inv_mem_pow_of_symmetric h hn⟩

omit [DecidableEq G] in
private theorem log_index_increases [Fintype G] {K H : Subgroup G} (h : K < H) :
    Nat.log 2 H.index + 1 ≤ Nat.log 2 K.index := by
  have h₀ : K.relIndex H ≠ 0 := by
    change (K.subgroupOf H).index ≠ 0
    exact Subgroup.index_ne_zero_of_finite
  have h₁ : K.relIndex H ≠ 1 := fun he => (not_le_of_gt h) (Subgroup.relIndex_eq_one.mp he)
  have h₂ : 2 ≤ K.relIndex H := by omega
  have hm : H.index * 2 ≤ K.index := by
    rw [Nat.mul_comm, ← Subgroup.relIndex_mul_index h.le]
    exact Nat.mul_le_mul_right _ h₂
  have hH : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  simpa only [Nat.log_mul_base (by decide : 1 < (2 : ℕ)) hH] using Nat.log_mono_right (b := 2) hm

/-- A sufficiently dense set in a finite commutative group contains a small
subset that covers a subgroup containing almost all of the dense set. -/
theorem exists_small_cover_of_density [Fintype G]
    (A : Finset G) {d t : ℕ} (ht : 0 < t) (hN : Fintype.card G ≤ t * t)
    (hdense : Fintype.card G ≤ d *
      (A.card - ((6 * d + 2) * t) * (Nat.log 2 (Fintype.card G) + 1))) :
    ∃ U ⊆ A, U.card ≤ (6 * d + 2) * t ∧
      (elementsOutside A (productStabilizer U)).card ≤
        ((6 * d + 2) * t) * Nat.log 2 (Fintype.card G) := by
  classical
  let N := Fintype.card G
  let L := (6 * d + 2) * t
  let P : Finset (Subgroup G) := Finset.univ.filter fun H =>
    (elementsOutside A H).card ≤ L * Nat.log 2 H.index
  have hp : P.Nonempty := by
    have he : elementsOutside A (⊤ : Subgroup G) = ∅ := by
      ext x
      simp [elementsOutside]
    exact ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [he]⟩⟩
  obtain ⟨H, hH, hmax⟩ := Finset.exists_max_image P Subgroup.index hp
  have hAH : (elementsOutside A H).card ≤ L * Nat.log 2 H.index := (Finset.mem_filter.mp hH).2
  have hidx : H.index ≤ N := by
    have hcard : H.index ∣ N := by simpa only [N, Nat.card_eq_fintype_card] using H.index_dvd_card
    exact Nat.le_of_dvd Fintype.card_pos hcard
  have hout : (elementsOutside A H).card ≤ L * Nat.log 2 N :=
    hAH.trans (Nat.mul_le_mul_left _ (Nat.log_mono_right hidx))
  let C : Finset H := A.subtype fun g => g ∈ H
  let ι : H ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  let _ : Fintype H := Fintype.ofFinite H
  have hHN : Fintype.card H ≤ N := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hgen (U : Finset H) (hUC : U ⊆ C) (hU : U.card ≤ L) :
      Fintype.card H ≤ d * (C \ U).card ∧
        ∀ x : H, ∃ n : ℕ, x ∈ (insert 1 ((C \ U) ∪ (C \ U)⁻¹)) ^ n := by
    let R := C \ U
    have hc : C.card + (elementsOutside A H).card = A.card := by
      rw [Finset.card_subtype]
      exact Finset.card_filter_add_card_filter_not (s := A) (fun x => x ∈ H)
    have hr : R.card = C.card - U.card := Finset.card_sdiff_of_subset hUC
    have hrDense : A.card - L * (Nat.log 2 N + 1) ≤ R.card := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    refine ⟨hHN.trans (hdense.trans (Nat.mul_le_mul_left _ hrDense)), ?_⟩
    let K := Subgroup.closure ((R.map ι : Finset G) : Set G)
    have hKH : K ≤ H := (Subgroup.closure_le H).mpr (by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.property)
    have hK : K = H := by
      by_contra hne
      have hdif : elementsOutside A K ⊆ elementsOutside A H ∪ U.map ι := by
        intro x hx
        obtain ⟨hxA, hxK⟩ := Finset.mem_filter.mp hx
        by_cases hxH : x ∈ H
        · apply Finset.mem_union_right
          let y : H := ⟨x, hxH⟩
          have hyC : y ∈ C := Finset.mem_subtype.mpr hxA
          have hyU : y ∈ U := by
            by_contra hyU
            have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hyC, hyU⟩
            exact hxK (Subgroup.subset_closure (Finset.mem_map.mpr ⟨y, hyR, rfl⟩))
          exact Finset.mem_map.mpr ⟨y, hyU, rfl⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxA, hxH⟩)
      have hlt : K < H := lt_of_le_of_ne hKH hne
      have he : (elementsOutside A K).card ≤ L * Nat.log 2 K.index := calc
        _ ≤ (elementsOutside A H).card + U.card := by
          have hcard := Finset.card_union_le (elementsOutside A H) (U.map ι)
          rw [Finset.card_map] at hcard
          exact (Finset.card_le_card hdif).trans hcard
        _ ≤ L * Nat.log 2 H.index + L := Nat.add_le_add hAH hU
        _ = L * (Nat.log 2 H.index + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ _ := Nat.mul_le_mul_left _ (log_index_increases hlt)
      have hkP : K ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      have hi := hmax K hkP
      have him := Nat.log_mono_right (b := 2) hi
      have hil := log_index_increases hlt
      omega
    let B := insert 1 (R ∪ R⁻¹)
    have hB : ∀ b ∈ B, b⁻¹ ∈ B := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · simp [B]
      rcases Finset.mem_union.mp hb' with hbR | hbR
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.inv_mem_inv hbR))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_inv'.mp hbR))
    let W := wordSubgroup B hB
    have hW : K ≤ W.map H.subtype := by
      apply (Subgroup.closure_le (W.map H.subtype)).mpr
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      refine ⟨y, ⟨1, ?_⟩, rfl⟩
      simpa only [pow_one] using (Finset.mem_insert_of_mem (Finset.mem_union_left _ hy) : y ∈ B)
    intro x
    have hxK : (x : G) ∈ K := hK.symm ▸ x.property
    obtain ⟨y, hy, hxy⟩ := hW hxK
    exact (Subtype.ext hxy : y = x) ▸ hy
  obtain ⟨U, hUC, hU, hfull⟩ := exists_covering_subset_from_dense_complements C ht (hHN.trans hN) hgen
  let V := U.map ι
  have hVA : V ⊆ A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_subtype.mp (hUC hy)
  have hcardV : V.card ≤ L := by simpa only [V, Finset.card_map] using hU
  have hVH : ∀ x ∈ V, x ∈ H := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  have hcover (x : G) : x ∈ subsetProducts V ↔ x ∈ H := by
    constructor
    · rintro ⟨t', ht', rfl⟩
      exact H.prod_mem fun y hy => hVH y (ht' hy)
    · intro hx
      let y : H := ⟨x, hx⟩
      have hy : y ∈ subsetProductFinset U := by rw [hfull]; simp
      obtain ⟨t', ht', hprod⟩ := mem_subsetProductFinset.mp hy
      refine ⟨t'.map ι, Finset.map_subset_map.mpr ht', ?_⟩
      rw [Finset.prod_map]
      change (∏ z ∈ t', H.subtype z) = H.subtype y
      rw [← map_prod, hprod]
  have hstab : H ≤ productStabilizer V := by
    intro g hg x
    simp only [hcover]
    exact (H.mul_mem_cancel_left hg).symm
  refine ⟨V, hVA, hcardV, ?_⟩
  apply (Finset.card_le_card ?_).trans hout
  intro x hx
  obtain ⟨hxA, hxH⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxA, fun he => hxH (hstab he)⟩

end DenseSets

section DensePrimeReserves

open Filter Topology

/-- Prime asymptotics make the interval-prime set dense enough for the finite
covering theorem, and the cost of that cover tends to zero. -/
theorem small_reserves_of_prime_asymptotic
    (hpnt : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1)) :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → M ≤ p →
      ∃ U : Finset (ZMod p)ˣ, U ⊆ intervalPrimeUnits p ∧
        ((U.card + (elementsOutside (intervalPrimeUnits p)
          (productStabilizer U)).card : ℕ) + 1 : ℝ) * Real.log (p : ℝ) / ((p : ℝ) / 2) < δ := by
  intro δ hδ
  have hncast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hweightLim := (tendsto_theta_interval_ratio hpnt).comp hncast
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hweightLim (1 / 4) (by norm_num))
  have hLogRoot := (isLittleO_log_rpow_atTop (r := 1 / 8) (by norm_num)).tendsto_div_nhds_zero
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (hLogRoot.comp hncast) (1 / 8) (by norm_num))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp hncast).eventually_ge_atTop 1)
  have hRoot := (tendsto_rpow_atTop (y := 1 / 8) (by norm_num)).comp hncast
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (hRoot.eventually_ge_atTop (max 96 (25 / δ + 1)))
  refine ⟨max (max 5 N₀) (max (max N₁ N₂) N₃), ?_⟩
  intro p inst hp hNp
  classical
  let A := intervalPrimeUnits p
  let N := Fintype.card (ZMod p)ˣ
  let s := (p : ℝ) ^ (1 / 8 : ℝ)
  let b := Real.log (p : ℝ)
  let k := ⌊s⌋₊ + 1
  let t := k ^ 4
  let L := (6 * k + 2) * t
  let j := Nat.log 2 N
  have hp₅ : 5 ≤ p := by omega
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp₂ : 0 < (p : ℝ) / 2 := by positivity
  have hsB : max 96 (25 / δ + 1) ≤ s := hN₃ p (by omega)
  have hs₉₆ : 96 ≤ s := (le_max_left _ _).trans hsB
  have hs₁ : 1 ≤ s := by linarith
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one hs₁
  have hs₈ : s ^ 8 = (p : ℝ) := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpR.le]
    norm_num
  have hsk : s ≤ (k : ℝ) := by
    have hh := (Nat.lt_floor_add_one s).le
    simpa only [k, Nat.cast_add, Nat.cast_one] using hh
  have hks : (k : ℝ) ≤ 2 * s := by
    have hh : ((⌊s⌋₊ : ℕ) : ℝ) ≤ s := Nat.floor_le hs.le
    simp only [k, Nat.cast_add, Nat.cast_one]
    linarith
  have hk : 0 < k := Nat.succ_pos _
  have ht : 0 < t := pow_pos hk _
  have hb₁ : 1 ≤ b := hN₂ p (by omega)
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one hb₁
  have hbs : b ≤ s / 8 := by
    have he : |b / s| < 1 / 8 := by
      simpa only [Function.comp_apply, Real.dist_eq, sub_zero] using hN₁ p (by omega)
    have hh := (div_le_iff₀ hs).mp ((le_abs_self _).trans he.le)
    linarith
  have hN : N = p - 1 := by
    dsimp only [N]
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hNp' : N ≤ p := hN.symm ▸ Nat.sub_le p 1
  have hNpos : N ≠ 0 := Fintype.card_ne_zero
  have hp8 : p ≤ k ^ 8 := by
    have hh : (p : ℝ) ≤ (k : ℝ) ^ 8 := by
      rw [← hs₈]
      exact pow_le_pow_left₀ hs.le hsk 8
    exact_mod_cast hh
  have hNt : N ≤ t * t := calc
    _ ≤ p := hNp'
    _ ≤ k ^ 8 := hp8
    _ = t * t := by
      change k ^ 8 = k ^ 4 * k ^ 4
      rw [← pow_add]
  have hjpow : (2 : ℝ) ^ j ≤ (p : ℝ) := by
    have hh : (2 : ℕ) ^ j ≤ p := (Nat.pow_log_le_self 2 hNpos).trans hNp'
    exact_mod_cast hh
  have hjlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ j) hjpow
  rw [Real.log_pow] at hjlog
  have h₂ : (1 / 2 : ℝ) ≤ Real.log 2 := (by norm_num :
    (1 / 2 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
  have hj : (j : ℝ) + 1 ≤ 3 * b := by
    change (j : ℝ) * Real.log 2 ≤ b at hjlog
    linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg j)]
  have hL : (L : ℝ) ≤ 256 * s ^ 5 := by
    have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
    calc
      (L : ℝ) = (6 * (k : ℝ) + 2) * (k : ℝ) ^ 4 := by simp [L, t]
      _ ≤ (8 * (k : ℝ)) * (k : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 8 * (k : ℝ) ^ 5 := by ring
      _ ≤ 8 * (2 * s) ^ 5 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg k) hks _) (by norm_num)
      _ = 256 * s ^ 5 := by ring
  have hLj : (L : ℝ) * ((j : ℝ) + 1) ≤ 96 * s ^ 6 := by
    calc
      _ ≤ (256 * s ^ 5) * (3 * (s / 8)) := by
        exact mul_le_mul hL (hj.trans (by linarith)) (by positivity) (by positivity)
      _ = _ := by ring
  have hAweight₁ : (3 / 8) * (p : ℝ) ≤ intervalLogWeight p := by
    have he : |intervalLogWeight p / ((p : ℝ) / 2) - 1| < 1 / 4 := by
      rw [intervalLogWeight_eq_theta hp hp₅]
      simpa only [Function.comp_apply, Real.dist_eq] using hN₀ p (by omega)
    have hpw : (3 / 4 : ℝ) < intervalLogWeight p / ((p : ℝ) / 2) := by
      linarith [(abs_lt.mp he).1]
    linarith [(lt_div_iff₀ hp₂).mp hpw]
  have hAweight₂ : intervalLogWeight p ≤ (A.card : ℝ) * b := by
    change (∑ u ∈ A, Real.log (residueValue u : ℝ)) ≤ _
    calc
      _ ≤ ∑ _u ∈ A, b := by
        apply Finset.sum_le_sum
        intro u hu
        have hv := intervalPrimeUnits_spec hu
        exact Real.log_le_log (by exact_mod_cast hv.2.2.pos) (by exact_mod_cast hv.2.1.le)
      _ = _ := by simp
  have hAge : 3 * s ^ 7 ≤ (A.card : ℝ) := by
    have hh := hAweight₁.trans (hAweight₂.trans
      (mul_le_mul_of_nonneg_left hbs (Nat.cast_nonneg A.card)))
    by_contra! he
    nlinarith only [hh, hs₈, mul_lt_mul_of_pos_right he hs]
  have hLsmall : (L * (j + 1) : ℕ) ≤ A.card := by
    have hprod : (L : ℝ) * ((j : ℝ) + 1) ≤ s ^ 7 := by
      apply hLj.trans
      nlinarith only [mul_le_mul_of_nonneg_right hs₉₆ (pow_nonneg hs.le 6)]
    have hle : (L : ℝ) * ((j : ℝ) + 1) ≤ (A.card : ℝ) :=
      hprod.trans (by nlinarith only [hAge, pow_nonneg hs.le 7])
    exact_mod_cast hle
  have hRsmall : s ^ 7 ≤ ((A.card - L * (j + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hLsmall]
    push_cast
    nlinarith only [hLj, hAge, mul_le_mul_of_nonneg_right hs₉₆ (pow_nonneg hs.le 6)]
  have hD : N ≤ k * (A.card - L * (j + 1)) := by
    have hh : (p : ℝ) ≤ (k : ℝ) * ((A.card - L * (j + 1) : ℕ) : ℝ) := calc
      (p : ℝ) = s * s ^ 7 := by rw [← hs₈]; ring
      _ ≤ _ := mul_le_mul hsk hRsmall (pow_nonneg hs.le _) (Nat.cast_nonneg _)
    exact hNp'.trans (by exact_mod_cast hh)
  obtain ⟨U, hUA, hU, hOut⟩ := exists_small_cover_of_density A ht hNt hD
  refine ⟨U, hUA, ?_⟩
  let o := (elementsOutside A (productStabilizer U)).card
  have hc : U.card + o + 1 ≤ L * (j + 1) + 1 := by
    change U.card ≤ L at hU
    change o ≤ L * j at hOut
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hcR : ((U.card + o : ℕ) + 1 : ℝ) ≤ 97 * s ^ 6 := by
    calc
      _ ≤ (L : ℝ) * ((j : ℝ) + 1) + 1 := by exact_mod_cast hc
      _ ≤ _ := by nlinarith only [hLj, one_le_pow₀ hs₁ (n := 6)]
  have hδs : 25 < δ * s := by
    have hh := (le_max_right (96 : ℝ) (25 / δ + 1)).trans hsB
    have he : 25 / δ < s := by linarith
    linarith [(div_lt_iff₀ hδ).mp he]
  apply (div_lt_iff₀ hp₂).mpr
  change ((U.card + o : ℕ) + 1 : ℝ) * b < δ * ((p : ℝ) / 2)
  calc
    _ ≤ (97 * s ^ 6) * (s / 8) := mul_le_mul hcR hbs hb.le (by positivity)
    _ = (97 / 8 : ℝ) * s ^ 7 := by ring
    _ < (δ * s / 2) * s ^ 7 :=
      mul_lt_mul_of_pos_right (by linarith) (pow_pos hs _)
    _ = δ * ((p : ℝ) / 2) := by rw [← hs₈]; ring

/-- The divisor-family statement follows from the prime number theorem. -/
theorem interval_divisor_function_of_pnt
    (hpnt : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1)) :
    ∃ D : ℕ → ℕ,
      (∃ N : ℕ, ∀ p : ℕ, Nat.Prime p → N ≤ p →
        0 < D p ∧ D p ∣ intervalPrimePowerProduct p ∧ Nat.ModEq p (D p) ((p + 1) / 2)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : ℕ, Nat.Prime p → N ≤ p →
        |Real.log (D p : ℝ) / ((p : ℝ) / 2) - 1| < ε) :=
  interval_divisor_function_of_pointwise
    (exists_interval_divisor_of_prime_asymptotic_and_small_reserves hpnt
      (small_reserves_of_prime_asymptotic hpnt))

end DensePrimeReserves
end Mo79879

theorem OMA.solution : type_of% @OMA.S_mo_79879.main := by
  obtain ⟨D, ⟨N, hN⟩, hD⟩ :=
    Mo79879.interval_divisor_function_of_pnt Chebyshev.tendsto_theta_div_atTop
  refine ⟨D, ?_⟩
  intro ε hε
  obtain ⟨M, hM⟩ := hD ε hε
  refine ⟨max N M, ?_⟩
  intro p hp_large hp
  obtain ⟨hpos, hdvd, hmod⟩ := hN p hp ((le_max_left N M).trans hp_large)
  refine ⟨hpos, ?_, hmod, hM p hp ((le_max_right N M).trans hp_large)⟩
  simpa only [OMA.S_mo_79879.primePowerProduct, Mo79879.intervalPrimePowerProduct,
    Mo79879.intervalPrimePowers] using hdvd
