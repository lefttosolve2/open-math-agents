import OMAReductions.R_Green46_green_46_improve_upper_conjectured_R1
import Mathlib

/-!
# Green 46: fixed-exponent family gives an `o(1)` exponent error

Diagonal construction over monotone thresholds; see the proof comment below.

Credit: the monotone-threshold / diagonal construction follows the merged reduction
`Green46.green_46.improve_upper_conjectured.R1` by @dogaozden, whose documented proof sketch
specifies this strategy; the Lean implementation here is written independently against it.
-/

-- Step Green46.green_46.improve_upper_conjectured.R1.H1 (hypothesis H1 of reduction
-- Green46.green_46.improve_upper_conjectured.R1).
--
-- Proof (diagonal construction, explicit monotone thresholds).  The fixed-exponent family supplies,
-- for each k, a threshold T k such that maxY x ≤ x^(1 + 1/(k+1)) for all x ≥ T k.  Replace the
-- thresholds by the monotone envelope U k = max_{i ≤ k} T i + k; then U k ≥ T k and U k ≥ k, and
-- U is the threshold family we use.  Let K x be the largest k ≤ x with U k ≤ x (0 if there is no
-- such k).  Then K x → ∞, because U k ≤ x and k ≤ x hold for every x ≥ U k.  Set
-- o x = 1/((K x : ℝ) + 1).  Since K x → ∞, o x → 0, i.e. o =o[atTop] 1.  For x ≥ U 0 the maximal
-- K x is admissible (U (K x) ≤ x), hence x ≥ T (K x) and the family gives
-- maxY x ≤ x^(1 + 1/(K x + 1)) = x^(1 + o x); both sides are nonnegative, so the bound
-- maxY =O[atTop] (x ↦ x^(1 + o x)) holds with constant 1.

open OMA.R_Green46_green_46_improve_upper_conjectured_R1
open Filter
open scoped Asymptotics

theorem OMA.solution : OMA.R_Green46_green_46_improve_upper_conjectured_R1.H1 := by
  intro h
  classical
  -- thresholds supplied by the fixed-exponent family
  let T : ℕ → ℕ := fun k => Classical.choose (h k)
  have hT : ∀ k : ℕ, ∀ x : ℕ, T k ≤ x →
      Green46.maxY x ≤ (x : ℝ) ^ (1 + 1 / ((k : ℝ) + 1)) :=
    fun k => Classical.choose_spec (h k)
  -- monotone envelope of the thresholds
  let U : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup T + k
  have hUle : ∀ k : ℕ, k ≤ U k := by
    intro k
    dsimp only [U]
    omega
  have hTU : ∀ k : ℕ, T k ≤ U k := by
    intro k
    have hsup : T k ≤ (Finset.range (k + 1)).sup T :=
      Finset.le_sup (f := T) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    dsimp only [U]
    omega
  -- the diagonal exponent index
  let K : ℕ → ℕ := fun x => Nat.findGreatest (fun k => U k ≤ x) x
  have hKt : Tendsto K atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨U b, fun x hx => ?_⟩
    have hb : b ≤ x := le_trans (hUle b) hx
    show b ≤ Nat.findGreatest (fun k => U k ≤ x) x
    exact Nat.le_findGreatest hb hx
  -- the exponent error
  let o : ℕ → ℝ := fun x => 1 / ((K x : ℝ) + 1)
  refine ⟨o, ?_, ?_⟩
  · -- o → 0, hence o =o[atTop] 1
    rw [Asymptotics.isLittleO_one_iff]
    have hcomp : Tendsto (fun x : ℕ => 1 / ((K x : ℝ) + 1)) atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hKt
    simpa only [o] using hcomp
  · -- maxY is O(x^(1+o(x))) with constant 1
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_atTop.mpr ⟨U 0, fun x hx => hx⟩] with x hx0
    have hP : U (K x) ≤ x := by
      show U (Nat.findGreatest (fun k => U k ≤ x) x) ≤ x
      exact Nat.findGreatest_spec (P := fun k => U k ≤ x) (n := x) (m := 0)
        (Nat.zero_le x) hx0
    have h1 : T (K x) ≤ x := le_trans (hTU (K x)) hP
    have h2 : Green46.maxY x ≤ (x : ℝ) ^ (1 + o x) := by
      have h3 := hT (K x) x h1
      simpa only [o] using h3
    have hm : 0 ≤ Green46.maxY x := by
      show 0 ≤ ((sSup {y : ℕ | Green46.IsCoveredByResidues x y} : ℕ) : ℝ)
      exact Nat.cast_nonneg _
    have hr : 0 ≤ (x : ℝ) ^ (1 + o x) := Real.rpow_nonneg (Nat.cast_nonneg x) _
    rw [Real.norm_eq_abs, abs_of_nonneg hm, Real.norm_eq_abs, abs_of_nonneg hr, one_mul]
    exact h2
