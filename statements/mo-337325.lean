import Mathlib

/-!
# Hölder balls under Wiener measure via sparse dyadic observations

Source: https://mathoverflow.net/questions/337325
Credit: @treybeathard-jpg

Use the finite Wiener measure on the source's H of paths starting at x₀,
which may have mass below one. Take X to be the evaluations on H with the
uniform topology, extended constantly beyond the time interval. Distances
are Riemannian. The theorem works more generally for any finite measure on
a space of α-Hölder paths in a metric space with continuous evaluations.

Each test uses only a finite joint law. For Wiener measure this can be
integrated against the heat kernels on the mesh. At any given level each
time is compared only to its next 2N neighbors. We give both the upper
bound on the Hölder ball and bounds on the complementary tail. The loss
in the threshold can be made arbitrarily small by increasing N. No global
moment bound or rate uniform in the manifold is assumed.
-/

open Set Filter Topology MeasureTheory

namespace OMA.S_mo_337325

noncomputable def loss (α : ℝ) (N : ℕ) : ℝ := 2 * ((1 : ℝ) / N) ^ α

def good {Ω M : Type*} [MetricSpace M] (X : Ω → ℝ → M) (α C : ℝ) : Set Ω :=
  {ω | ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → dist (X ω s) (X ω t) ≤ C * (t - s) ^ α}

noncomputable def tick (m i : ℕ) : ℝ := (i : ℝ) / 2 ^ m

def tests {Ω M : Type*} [MetricSpace M] (X : Ω → ℝ → M)
    (α : ℝ) (N : ℕ) (C : ℝ) (L : ℕ) : Set Ω :=
  {ω | ∀ m : ℕ, m ≤ L → ∀ i j : ℕ, i ≤ j → j ≤ 2 ^ m → j - i ≤ 2 * N →
    dist (X ω (tick m i)) (X ω (tick m j)) ≤ C * (tick m j - tick m i) ^ α}

theorem main : ∀ α : ℝ, 0 < α → α < 1 / 2 →
    Tendsto (loss α) atTop (𝓝 0) ∧
    ∀ {Ω M : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
      [MetricSpace M] (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℝ → M),
      (∀ t, Continuous (fun ω => X ω t)) →
      (∀ ω, ∃ B : ℝ, 0 ≤ B ∧ ω ∈ good X α B) →
      ∀ N : ℕ, 2 ≤ N → loss α N < 1 →
      (∀ C : ℝ, 0 ≤ C →
        (⨅ L, μ (tests X α N ((1 - loss α N) * C) L)) ≤ μ (good X α C) ∧
        μ (good X α C) ≤ (⨅ L, μ (tests X α N C L)) ∧
        (⨆ L, μ (tests X α N C L)ᶜ) ≤ μ (good X α C)ᶜ ∧
        μ (good X α C)ᶜ ≤ (⨆ L, μ (tests X α N ((1 - loss α N) * C) L)ᶜ)) ∧
      Tendsto (fun C : ℝ => ⨆ L, μ (tests X α N ((1 - loss α N) * C) L)ᶜ)
        atTop (𝓝 0) := by
  sorry

end OMA.S_mo_337325
