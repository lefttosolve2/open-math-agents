import Mathlib

/-! Svante Janson and Gregory B. Sorkin, *Successive minimum spanning trees*,
arXiv:1906.01533, Conjectures 1.4 and 1.6. -/

namespace OMA.S_arxiv_1906_01533

open Filter MeasureTheory
open scoped Topology

/-- Independent uniform weights on the unordered pairs of vertices.
A simple spanning tree never uses a diagonal coordinate. -/
noncomputable def weightLaw (n : ℕ) : Measure (Sym2 (Fin n) → ℝ) :=
  Measure.pi (fun _ : Sym2 (Fin n) => (volume : Measure ℝ).restrict (Set.Icc 0 1))

/-- The edge sets of the spanning trees of the complete graph on `Fin n`. -/
def spanningTree {n : ℕ} (E : Finset (Sym2 (Fin n))) : Prop :=
  ∃ G : SimpleGraph (Fin n), G.IsTree ∧ G.edgeSet = (E : Set (Sym2 (Fin n)))

def weight {n : ℕ} (ω : Sym2 (Fin n) → ℝ) (E : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ e ∈ E, ω e

/-- At each stage, minimize the weight among the trees avoiding every earlier edge. -/
def successive {n k : ℕ} (ω : Sym2 (Fin n) → ℝ)
    (trees : Fin (k + 1) → Finset (Sym2 (Fin n))) : Prop :=
  (∀ i, spanningTree (trees i)) ∧
  (∀ i j, i < j → Disjoint (trees i) (trees j)) ∧
  ∀ i, ∀ E : Finset (Sym2 (Fin n)), spanningTree E →
    (∀ j, j < i → Disjoint E (trees j)) → weight ω (trees i) ≤ weight ω E

/-- Janson and Sorkin, Conjecture 1.6. The fixed-stage probability limits
of Theorem 1.1 satisfy `γ k = 2k - 1 + o(1)` as the stage tends to infinity. -/
def costConjecture : Prop :=
    ∃ γ : ℕ → ℝ,
      (∀ (k : ℕ) (ε : ℝ), 0 < ε →
        Tendsto (fun n : ℕ => weightLaw n
          {ω | ∃ trees : Fin (k + 1) → Finset (Sym2 (Fin n)),
            successive ω trees ∧ |weight ω (trees (Fin.last k)) - γ (k + 1)| < ε})
          atTop (𝓝 1)) ∧
      Tendsto (fun k : ℕ => γ k - (2 * (k : ℝ) - 1)) atTop (𝓝 0)

open scoped NNReal ENNReal
/-- One generation of the Poisson branching process from (4.6)–(4.10).
The type of a vertex is the time it joined the preceding giant component. -/
noncomputable def giantGeneration (μ : MeasureTheory.Measure ℝ≥0) (t : ℝ)
    (f : ℝ≥0 → ℝ) (x : ℝ≥0) : ℝ :=
  1 - Real.exp (-(∫ y, max 0 (t - max (x : ℝ) (y : ℝ)) * f y ∂μ))

/-- The pointwise limit of finite-generation survival probabilities, averaged
over the initial type. Iteration from one selects the largest fixed point. -/
noncomputable def giantSurvival (μ : MeasureTheory.Measure ℝ≥0) (t : ℝ) : ℝ :=
  ∫ x, (⨅ j : ℕ, ((giantGeneration μ t)^[j] (fun _ => 1)) x) ∂μ

/-- The distribution function on the entire real line, zero before time zero. -/
noncomputable def giantCDF (μ : MeasureTheory.Measure ℝ≥0) (t : ℝ) : ℝ :=
  μ.real {x : ℝ≥0 | (x : ℝ) ≤ t}

/-- Conjecture 1.4. The initial law is the unit mass at zero. Lemma 5.4
and (5.28) identify the recursively specified distribution functions with
the limiting largest-component proportions of the successive forests.
Equality of distribution functions determines each probability law. -/
def giantConjecture : Prop :=
  ∃ μ : ℕ → MeasureTheory.Measure ℝ≥0,
    μ 0 = MeasureTheory.Measure.dirac 0 ∧
    (∀ k, MeasureTheory.IsProbabilityMeasure (μ k)) ∧
    (∀ (k : ℕ) (t : ℝ), giantCDF (μ (k+1)) t = giantSurvival (μ k) t) ∧
    ∃ profile : ℝ → ℝ,
      Continuous profile ∧ Monotone profile ∧ (∀ x, profile x ∈ Set.Ico 0 1) ∧
      TendstoUniformly (fun (k : ℕ) (x : ℝ) => giantCDF (μ k) (2*(k:ℝ)+x))
        profile Filter.atTop

theorem main : giantConjecture ∧ costConjecture := by
  sorry

end OMA.S_arxiv_1906_01533
