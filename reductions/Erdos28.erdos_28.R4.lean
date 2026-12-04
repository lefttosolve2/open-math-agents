import FormalConjectures.ErdosProblems.«28»
import Mathlib

/-!
# Analytic generating-function reduction for Erdős Problem 28 (Erdős–Turán Conjecture)

Reduces the Erdős–Turán conjecture on additive bases (`(A + A)ᶜ.Finite → limsup sumRep A n = ⊤`)
to the Dirac–Newman generating-function obstruction on `(-1, 1)`:
- `H1`: Exact-basis normalization and Cauchy-product generating-function identity —
  any bounded-representation asymptotic basis `A` extends to an exact basis `B`
  (`1 ≤ sumRep B n ≤ K` for all `n`) whose indicator generating function
  `f_B(x) = ∑' a, 1_B(a) x^a` satisfies `f_B(x)^2 = ∑' n, sumRep B n * x^n` on `(-1, 1)`,
  together with the positive-axis sandwich `(1 - x)⁻¹ ≤ ∑' n, r_B(n) x^n ≤ K (1 - x)⁻¹`
  and Newman's alternating-sign positivity `0 ≤ ∑' n, (-1)^n r_B(n) x^n` on `(0, 1)`.
- `H2`: Open generating-function obstruction core — no bounded exact basis `B` can satisfy
  these simultaneous power-series identities and inequalities on `(-1, 1)`.

Inside `main`, any counterexample with `limsup (sumRep A n : ℕ∞) < ⊤` is bounded
uniformly on all of `ℕ` (combining the eventual tail bound with the finite prefix maximum),
feeding directly into `H1` and `H2`.
-/

namespace OMA.R_Erdos28_erdos_28_R4

open Filter Set AdditiveCombinatorics Finset
open scoped Classical Pointwise

/-- Exact-basis normalization and generating-function Cauchy-product identity on `(-1, 1)`. -/
def H1 : Prop :=
  ∀ (A : Set ℕ) (M : ℕ), (A + A)ᶜ.Finite → (∀ n : ℕ, sumRep A n ≤ M) →
    ∃ (B : Set ℕ) (K : ℕ),
      (∀ n : ℕ, 1 ≤ sumRep B n ∧ sumRep B n ≤ K) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        Summable (fun a : ℕ => if a ∈ B then x ^ a else 0) ∧
        Summable (fun n : ℕ => (sumRep B n : ℝ) * x ^ n) ∧
        (∑' a : ℕ, if a ∈ B then x ^ a else 0) ^ 2 = ∑' n : ℕ, (sumRep B n : ℝ) * x ^ n) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,
        (1 - x)⁻¹ ≤ ∑' n : ℕ, (sumRep B n : ℝ) * x ^ n ∧
        ∑' n : ℕ, (sumRep B n : ℝ) * x ^ n ≤ (K : ℝ) * (1 - x)⁻¹) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,
        0 ≤ ∑' n : ℕ, ((-1 : ℝ) ^ n * (sumRep B n : ℝ)) * x ^ n)

/-- Open generating-function obstruction core for bounded exact additive bases. -/
def H2 : Prop :=
  ¬ ∃ (B : Set ℕ) (K : ℕ),
      (∀ n : ℕ, 1 ≤ sumRep B n ∧ sumRep B n ≤ K) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        Summable (fun a : ℕ => if a ∈ B then x ^ a else 0) ∧
        Summable (fun n : ℕ => (sumRep B n : ℝ) * x ^ n) ∧
        (∑' a : ℕ, if a ∈ B then x ^ a else 0) ^ 2 = ∑' n : ℕ, (sumRep B n : ℝ) * x ^ n) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,
        (1 - x)⁻¹ ≤ ∑' n : ℕ, (sumRep B n : ℝ) * x ^ n ∧
        ∑' n : ℕ, (sumRep B n : ℝ) * x ^ n ≤ (K : ℝ) * (1 - x)⁻¹) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,
        0 ≤ ∑' n : ℕ, ((-1 : ℝ) ^ n * (sumRep B n : ℝ)) * x ^ n)

theorem main : H1 → H2 → type_of% @Erdos28.erdos_28 := by
  intro h1 h2 A hfin
  by_contra hne
  have hlt : limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hlt.ne
  have hlt_succ : limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop < ((m + 1 : ℕ) : ℕ∞) := by
    rw [← hm]; exact_mod_cast Nat.lt_succ_self m
  have hev : ∀ᶠ n : ℕ in atTop, (sumRep A n : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) :=
    eventually_lt_of_limsup_lt hlt_succ
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let M : ℕ := max m ((Finset.range N₀).sup (fun n => sumRep A n))
  have hbdd : ∀ n : ℕ, sumRep A n ≤ M := by
    intro n
    by_cases hn : N₀ ≤ n
    · have h1' : (sumRep A n : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := hN₀ n hn
      have h2' : sumRep A n < m + 1 := by exact_mod_cast h1'
      exact (Nat.le_of_lt_succ h2').trans (le_max_left _ _)
    · push Not at hn
      have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr hn
      exact (Finset.le_sup (f := fun k => sumRep A k) hmem).trans (le_max_right _ _)
  exact h2 (h1 A M hfin hbdd)

end OMA.R_Erdos28_erdos_28_R4
