import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Probability.UniformOn

namespace OMA.S_mo_364121

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

/- Source: https://mathoverflow.net/questions/364121
Question by mahmoud314, with the a.a.s. interpretation explained by David White.
Zubrilina's Theorem 2.1 uses a fixed edge probability p in (0,1). The first
claim makes the deterministic o(1) factor precise by comparison with the usual
fixed-tolerance formulation. We use extended graph distances so the random
variable is also defined for disconnected realizations.

See also Misha Lavrov's analysis at https://math.stackexchange.com/questions/3730969.
For Lemma 2.2 we state the two possible orders of sampling explicitly.
With the graph fixed, the probability concerns the uniform landmark set,
and the union bound applies to the actual number of edge pairs.
With the graph random, first index by potential edges, then condition on
their presence. The joint first-moment argument gives a probability bound
for the random graph, with a fixed-graph inequality on the resulting event.
-/

noncomputable def edgeDistance {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (e : Sym2 (Fin n)) : ℕ∞ :=
  e.toFinset.inf (G.edist v)

def Resolves {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) : Prop :=
  ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f →
    ∃ v ∈ W, edgeDistance G v e ≠ edgeDistance G v f

noncomputable def edim {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ W : Finset (Fin n), W.card = k ∧ Resolves G W}

noncomputable def scale (p : ℝ) (n : ℕ) : ℝ :=
  4 * Real.log n / Real.log (1 / (1 - 2 * p * (1 - p)^2 * (2 - p)))

noncomputable def success (p : unitInterval) (n : ℕ) (t : ℝ) : ℝ :=
  (SimpleGraph.binomialRandom (Fin n) p).real {G | (edim G : ℝ) ≤ (1 + t) * scale p n}

local instance {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤

noncomputable def landmarks (n k : ℕ) : Measure (Finset (Fin n)) :=
  uniformOn {W | W.card = k}

def Misses {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    (e f : Sym2 (Fin n)) : Prop :=
  ∀ v ∈ W, edgeDistance G v e = edgeDistance G v f

noncomputable def trials (n k : ℕ) (p : unitInterval) :
    Measure (SimpleGraph (Fin n) × Finset (Fin n)) :=
  (SimpleGraph.binomialRandom (Fin n) p).prod (landmarks n k)

def present {n : ℕ} (e f : Sym2 (Fin n)) :
    Set (SimpleGraph (Fin n) × Finset (Fin n)) :=
  {x | e ∈ x.1.edgeSet ∧ f ∈ x.1.edgeSet}

def jointMiss {n : ℕ} (e f : Sym2 (Fin n)) :
    Set (SimpleGraph (Fin n) × Finset (Fin n)) :=
  {x | x ∈ present e f ∧ Misses x.1 x.2 e f}

theorem main :
    (∀ {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ),
      edim G ≤ k ↔ ∃ W : Finset (Fin n), W.card ≤ k ∧ Resolves G W) ∧
    (∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
      ((∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
          Tendsto (fun n => success p n (r n)) atTop (𝓝 1)) ↔
        ∀ ε : ℝ, 0 < ε → Tendsto (fun n => success p n ε) atTop (𝓝 1))) ∧
    (∀ {n k : ℕ} (G : SimpleGraph (Fin n)) (p : unitInterval),
      0 < (p : ℝ) → 1 ≤ k → k ≤ n →
      ((G.edgeSet.ncard : ℝ) ^ 2 < (n : ℝ)^4 * (p : ℝ)^2) →
      (∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f →
        landmarks n k {W | Misses G W e f} ≤
          ((n : ℝ≥0∞)^4)⁻¹ * (ENNReal.ofReal p ^ 2)⁻¹) →
      edim G ≤ k) ∧
    (∀ {n k : ℕ} (p : unitInterval), 0 < (p : ℝ) → 1 ≤ k → k ≤ n →
      (∀ e f : Sym2 (Fin n), ¬ e.IsDiag → ¬ f.IsDiag → e ≠ f →
        trials n k p (jointMiss e f) ≤
          trials n k p (present e f) * (((n : ℝ≥0∞)^4)⁻¹ * (ENNReal.ofReal p ^ 2)⁻¹)) →
      (7 / 8 : ℝ≥0∞) ≤ (SimpleGraph.binomialRandom (Fin n) p) {G | edim G ≤ k}) := by
  sorry

end OMA.S_mo_364121
