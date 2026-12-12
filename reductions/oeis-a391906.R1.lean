import OMAStatements.S_oeis_a391906
import Mathlib.Analysis.SpecificLimits.FloorPow

/-!
# Exceptional prime-pair blocks and growth between completed rows

Vandehey, J. Number Theory 166 (2016), §3 Eq. (14) and §6, uses the long
finite continued-fraction expansion terminating in one. The registered Euclidean
expansion of p/q ends in a quotient at least two: its last quotient b is
replaced by b−1,1 in the long expansion. Thus the lengths used in H1 differ
from the registered block lengths by precisely one.

H1 can also be derived from the uniform real exponential-moment bound for
Euclidean lengths over all reduced rationals (Lee and Sun, Acta Arith. 188
(2019), Theorem 3.3). The resulting exceptional count is smaller than the
number of prime pairs by a power of log X. The extra terminal digit contributes
one per pair. Normality alone does not give the required estimate.
The spectral input itself is not formalized in the two companion proofs.

H1 concerns how often individual prime-pair blocks are exceptional.
H2 asks how a bound on their proportion controls a finite arithmetic average.
H3 gives sampling and logarithmic-error estimates for the actual numerator stream.
-/

namespace OMA.R_oeis_a391906_R1

open OMA.S_oeis_a391906 Filter
open scoped Topology

/-- The proportion of long prime-pair blocks failing the log-denominator
test at any fixed positive tolerance tends to zero. -/
def H1 : Prop :=
  let g : ℝ := Real.pi^2 / (12*Real.log 2)
  let pairs := fun j : ℕ =>
    ((List.range (Nat.nth Nat.Prime j+1)).filter Nat.Prime).flatMap fun q =>
      ((List.range q).filter Nat.Prime).map (fun p => (q,p))
  let bad := fun (j : ℕ) (δ : ℝ) =>
    (((pairs j).filter fun t => decide (δ ≤ |Real.log (t.1:ℝ) /
      (((quotients t.1 t.2).length:ℝ)+1) - g|)).length:ℝ) / ((pairs j).length:ℝ)
  ∀ δ > 0, Tendsto (fun j => bad j δ) atTop (𝓝 0)

/-- A small exceptional fraction in one sufficiently late completed row forces
its normalized total short length to be close to the reciprocal constant.
The cutoff and tolerance may depend on the requested accuracy. -/
def H2 : Prop :=
  let g : ℝ := Real.pi^2 / (12*Real.log 2)
  let S := fun j : ℕ => (coefficientsThrough (Nat.nth Nat.Prime j)).length
  let pairs := fun j : ℕ =>
    ((List.range (Nat.nth Nat.Prime j+1)).filter Nat.Prime).flatMap fun q =>
      ((List.range q).filter Nat.Prime).map (fun p => (q,p))
  let D := fun j : ℕ => ((pairs j).map fun t => Real.log (t.1:ℝ)).sum
  let bad := fun (j : ℕ) (δ : ℝ) =>
    (((pairs j).filter fun t => decide (δ ≤ |Real.log (t.1:ℝ) /
      (((quotients t.1 t.2).length:ℝ)+1) - g|)).length:ℝ) / ((pairs j).length:ℝ)
  ∀ ε > 0, ∃ δ > 0, ∀ᶠ j in atTop,
    bad j δ < δ → |(S j:ℝ)/D j - 1/g| < ε

/-- Deterministic sampling geometry and numerator calibration. These estimates
depend on the input list, the Euclidean algorithm, and continuants. -/
def H3 : Prop :=
  let S := fun j : ℕ => (coefficientsThrough (Nat.nth Nat.Prime j)).length
  let pairs := fun j : ℕ =>
    ((List.range (Nat.nth Nat.Prime j+1)).filter Nat.Prime).flatMap fun q =>
      ((List.range q).filter Nat.Prime).map (fun p => (q,p))
  let D := fun j : ℕ => ((pairs j).map fun t => Real.log (t.1:ℝ)).sum
  StrictMono S ∧ Monotone (fun n => Real.log (a n:ℝ)) ∧
    (∀ n ≥ 1, 0 < a n) ∧
    Tendsto (fun j => (S (j+1):ℝ)/(S j:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun j => Real.log (a (S j):ℝ)/D j) atTop (𝓝 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a391906.main := by
  intro h₁ h₂ h₃
  let g : ℝ := Real.pi^2 / (12*Real.log 2)
  let S := fun j : ℕ => (coefficientsThrough (Nat.nth Nat.Prime j)).length
  let pairs := fun j : ℕ =>
    ((List.range (Nat.nth Nat.Prime j+1)).filter Nat.Prime).flatMap fun q =>
      ((List.range q).filter Nat.Prime).map (fun p => (q,p))
  let D := fun j : ℕ => ((pairs j).map fun t => Real.log (t.1:ℝ)).sum
  let bad := fun (j : ℕ) (δ : ℝ) =>
    (((pairs j).filter fun t => decide (δ ≤ |Real.log (t.1:ℝ) /
      (((quotients t.1 t.2).length:ℝ)+1) - g|)).length:ℝ) / ((pairs j).length:ℝ)
  change (∀ δ > 0, Tendsto (fun j => bad j δ) atTop (𝓝 0)) at h₁
  change (∀ ε > 0, ∃ δ > 0, ∀ᶠ j in atTop,
    bad j δ < δ → |(S j:ℝ)/D j - 1/g| < ε) at h₂
  change (StrictMono S ∧ Monotone (fun n => Real.log (a n:ℝ)) ∧
    (∀ n ≥ 1, 0 < a n) ∧
    Tendsto (fun j => (S (j+1):ℝ)/(S j:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun j => Real.log (a (S j):ℝ)/D j) atTop (𝓝 1)) at h₃
  obtain ⟨hS,hmono,hpos,hratio,hnum⟩ := h₃
  have hg : 0 < g := by dsimp [g]; positivity
  have hmean : Tendsto (fun j => (S j:ℝ)/D j) atTop (𝓝 (1/g)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨δ,hδ,happrox⟩ := h₂ ε hε
    filter_upwards [happrox, h₁ δ hδ (gt_mem_nhds hδ)] with j hj hbad
    exact (Real.dist_eq ..) ▸ hj hbad
  have hrow : Tendsto (fun j => Real.log (a (S j):ℝ)/(S j:ℝ)) atTop (𝓝 g) := by
    have hh := hnum.div hmean (one_div_ne_zero hg.ne')
    have hcancel : ∀ᶠ j : ℕ in atTop, D j ≠ 0 := by
      filter_upwards [hnum (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with j hj
      intro hzero
      change 0 < Real.log (a (S j):ℝ)/D j at hj
      simp [hzero] at hj
    have H := hh.congr' (hcancel.mono fun j hj => div_div_div_cancel_right₀ hj _ _)
    simpa only [one_div, inv_inv] using H
  have hall : Tendsto (fun n : ℕ => Real.log (a n:ℝ)/(n:ℝ)) atTop (𝓝 g) := by
    apply tendsto_div_of_monotone_of_exists_subseq_tendsto_div _ g hmono
    intro r hr
    refine ⟨S, ?_, hS.tendsto_atTop, hrow⟩
    filter_upwards [hratio (gt_mem_nhds hr), hS.tendsto_atTop (Ioi_mem_atTop 0)] with j h hj
    exact ((div_lt_iff₀ (by exact_mod_cast (show 0 < S j from hj))).1 h).le
  apply (Real.continuous_exp.tendsto _ |>.comp hall).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpositive : 0 < (a n:ℝ) := by exact_mod_cast hpos n hn
  simp [Real.rpow_def_of_pos hpositive, div_eq_mul_inv]

end OMA.R_oeis_a391906_R1
