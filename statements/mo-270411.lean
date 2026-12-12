import Mathlib

/-!
# A probabilistic form of the Stepanov transition for sparse random graphs

Source: https://mathoverflow.net/questions/270411
Credit: @treybeathard-jpg

The question asks how the change at c = 2 becomes visible outside exponentially
rare events. Use the change of measure naturally associated to the generating
function in the question. Keep the graph parameter c/n fixed and multiply the
probability of each graph by q to the number of its connected components,
then normalize. This is the mean-field random-cluster measure. See Bollobás,
Grimmett and Janson (1996), sections 2 and 8, and Puhalskii (2005), Corollary 2.1.

The observables are the fractions given by the component count and the
order of the largest component. Below and at c = 2, any component weight
converging to a finite positive value gives a single limiting pair. Above
two one can calibrate the mean component count to obtain two phases with
equal limiting probabilities. An adjustment on scale 1/n in log weight
changes their relative probabilities. The phase without a giant was
exponentially rare before tilting. This is an interpretation under a new
measure, with the original graph law retained for the rarity assertion.

Only n > c matters in limits, so the finite sums at earlier indices need
no probabilistic interpretation. The vertices are labelled, and a subset
of the increasing pairs specifies each simple graph exactly once.
-/

namespace OMA.S_mo_270411
open Filter Topology
noncomputable section

abbrev Pairs (n : ℕ) := Finset (Fin n × Fin n)

def allEdges (n : ℕ) : Pairs n :=
  Finset.univ.filter fun e => e.1 < e.2

def graph {n : ℕ} (A : Pairs n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e | ∃ a ∈ A, e = s(a.1, a.2)}

def count {n : ℕ} (A : Pairs n) : ℕ := Nat.card (graph A).ConnectedComponent

def largest {n : ℕ} (A : Pairs n) : ℕ :=
  Finset.univ.sup fun v : Fin n => ((graph A).connectedComponentMk v).supp.ncard

def weight (c q : ℝ) {n : ℕ} (A : Pairs n) : ℝ :=
  (c / n) ^ A.card * (1 - c / n) ^ ((allEdges n).card - A.card) * q ^ count A

def average (c q : ℝ) (n : ℕ) (F : ℝ × ℝ → ℝ) : ℝ :=
  (∑ A ∈ (allEdges n).powerset,
    weight c q A * F ((count A : ℝ) / n, (largest A : ℝ) / n)) /
  (∑ A ∈ (allEdges n).powerset, weight c q A)

def SinglePhase (c : ℝ) : Prop :=
  ∀ q : ℝ, 0 < q → ∃ z : ℝ × ℝ, z ∈ Set.Icc (0 : ℝ × ℝ) (1, 1) ∧
    ∀ w : ℕ → ℝ, (∀ n, 0 < w n) → Tendsto w atTop (𝓝 q) →
      ∀ F : ℝ × ℝ → ℝ, Continuous F →
        Tendsto (fun n => average c (w n) n F) atTop (𝓝 (F z))

def Calibrated (c m : ℝ) (w : ℕ → ℝ) : Prop :=
  (∀ n, 0 < w n) ∧ ∀ᶠ n in atTop, average c (w n) n Prod.fst = m

def Coexistence (c : ℝ) : Prop :=
  ∃ q : ℝ, 2 < q ∧ c = 2 * (q - 1) / (q - 2) * Real.log (q - 1) ∧
    let g := (q - 2) / (q - 1)
    let a := (1 - g) - c * (1 - g)^2 / (2 * q)
    let b := 1 - c / (2 * q)
    0 < a ∧ a < b ∧ b < 1 ∧
    (∃ w, Calibrated c ((a + b) / 2) w) ∧
    (∀ w, Calibrated c ((a + b) / 2) w →
      Tendsto w atTop (𝓝 q) ∧
      ∀ (t : ℝ) (F : ℝ × ℝ → ℝ), Continuous F →
        Tendsto (fun n => average c (w n * Real.exp (t / n)) n F) atTop
          (𝓝 ((Real.exp (t * a) * F (a, g) + Real.exp (t * b) * F (b, 0)) /
            (Real.exp (t * a) + Real.exp (t * b))))) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      average c 1 n (fun z => if z.2 ≤ g / 2 then 1 else 0) ≤ Real.exp (-δ * n))

theorem main :
    ∀ c : ℝ, 0 < c → (c ≤ 2 → SinglePhase c) ∧ (2 < c → Coexistence c) := by
  sorry

end
end OMA.S_mo_270411
