import FormalConjectures.ErdosProblems.«120»
import Mathlib

/-!
# Super-exponentially decaying normalized sequence reduction for Erdős Problem 120

Reduces the Erdős similarity problem (`Erdos120.erdos_120`) directly — without needing separate
slow-decay or geometric-decay cases — to normalized positive sequences `a : ℕ → ℝ` with `a 0 = 1`
and super-exponential decay `a (n + 1) ≤ a n / 2 ^ (n + 1)`:

* `H1`: Every normalized super-exponentially decaying positive sequence is non-universal
  (`Erdos120For (Set.range a)`).
* `H2`: Every bounded infinite set `A ⊆ ℝ` contains an affine copy `(fun x => c * x + d) '' Set.range a`
  (`c ≠ 0`) of some normalized super-exponentially decaying positive sequence `a`.

Unbounded sets are handled directly inside `main` via `E = [0, 1]`, and affine/monotonicity
invariance lifts `H1` through `H2` to every infinite `A ⊆ ℝ`.
-/

namespace OMA.R_Erdos120_erdos_120_R4

open MeasureTheory Set Erdos120

/-- Open core: normalized super-exponentially decaying positive sequences are not universal. -/
def H1 : Prop :=
  ∀ a : ℕ → ℝ, a 0 = 1 → (∀ n, 0 < a n) → (∀ n, a (n + 1) ≤ a n / 2 ^ (n + 1)) →
    Erdos120For (Set.range a)

/-- Extraction lemma: every bounded infinite subset of `ℝ` contains an affine copy of a
normalized super-exponentially decaying positive sequence. -/
def H2 : Prop :=
  ∀ A : Set ℝ, A.Infinite → Bornology.IsBounded A →
    ∃ (a : ℕ → ℝ) (c d : ℝ), c ≠ 0 ∧ a 0 = 1 ∧ (∀ n, 0 < a n) ∧
      (∀ n, a (n + 1) ≤ a n / 2 ^ (n + 1)) ∧
      (fun x => c * x + d) '' Set.range a ⊆ A

lemma good_mono {A B : Set ℝ} (h : B ⊆ A) (hB : Erdos120For B) : Erdos120For A := by
  obtain ⟨E, hE, hv, hno⟩ := hB
  exact ⟨E, hE, hv, fun a b ha hsub => hno a b ha ((Set.image_mono h).trans hsub)⟩

lemma good_affine {A : Set ℝ} (c d : ℝ) (hc : c ≠ 0) (hA : Erdos120For A) :
    Erdos120For ((fun x => c * x + d) '' A) := by
  obtain ⟨E, hE, hv, hno⟩ := hA
  refine ⟨E, hE, hv, fun a b ha hsub => ?_⟩
  apply hno (a * c) (a * d + b) (mul_ne_zero ha hc)
  have himage : (fun x => (a * c) * x + (a * d + b)) '' A =
      (fun x => a * x + b) '' ((fun x => c * x + d) '' A) := by
    rw [Set.image_image]
    congr 1; funext x; ring
  rw [himage]
  exact hsub

lemma good_unbounded {A : Set ℝ} (hA : ¬ Bornology.IsBounded A) : Erdos120For A := by
  refine ⟨Icc (0 : ℝ) 1, measurableSet_Icc, by simp, fun a b ha hsub => hA ?_⟩
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  refine ⟨(1 + |b|) / |a|, fun x hx => ?_⟩
  have hmem : a * x + b ∈ Icc (0 : ℝ) 1 := hsub ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  have habs_axb : |a * x + b| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]
  have habs_ax : |a| * |x| ≤ 1 + |b| := by
    have h1 : |a * x| = |(a * x + b) - b| := by ring_nf
    have h2 : |(a * x + b) - b| ≤ |a * x + b| + |b| := abs_sub _ _
    rw [← abs_mul]; linarith
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  exact (le_div_iff₀ ha_pos).mpr (by linarith)

theorem main : H1 → H2 → type_of% @Erdos120.erdos_120 := by
  intro h1 h2 A hA
  by_cases hbd : Bornology.IsBounded A
  · obtain ⟨a, c, d, hc, ha0, hapos, hadec, hsub⟩ := h2 A hA hbd
    exact good_mono hsub (good_affine c d hc (h1 a ha0 hapos hadec))
  · exact good_unbounded hbd

end OMA.R_Erdos120_erdos_120_R4
