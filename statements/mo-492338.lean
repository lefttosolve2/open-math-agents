import Mathlib

/-!
Source: https://mathoverflow.net/questions/492338

The sparse parameters in the question do not imply the proposed probability bound.
For `n = k^3`, `m = k^2`, and `p = k⁻⁵`, the probability of the original
strong nonregularity event together with positive global density is at least `1 - 2/k`.
The two labelled vertex classes are the two summands of `Fin n ⊕ Fin n`.
-/

namespace OMA.S_mo_492338

open MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Sample (n : ℕ) := Edge n → Bool

def graph {n : ℕ} (w : Sample n) : SimpleGraph (Fin n ⊕ Fin n) :=
  SimpleGraph.fromRel fun x y =>
    match x, y with
    | Sum.inl i, Sum.inr j => w (i, j) = true
    | _, _ => False

noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (X Y : Finset (Fin n)) : ℕ := by
  classical
  exact ((X ×ˢ Y).filter fun ij => G.Adj (.inl ij.1) (.inr ij.2)).card

noncomputable def density {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (X Y : Finset (Fin n)) : ℝ :=
  (edgeCount G X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))

def Regular {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) (ε : ℝ)
    (X Y : Finset (Fin n)) : Prop :=
  ∀ α : ℝ, α ∈ Set.Ioo 0 1 → ∀ X₀ ⊆ X, ∀ Y₀ ⊆ Y,
    (X₀.card : ℝ) = α * (X.card : ℝ) →
    (Y₀.card : ℝ) = (1 - α) * (Y.card : ℝ) →
    density G X₀ Y₀ ∈ Set.Ioo ((1 - ε) * density G X Y) ((1 + ε) * density G X Y)

def everywhere {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) (ε : ℝ) (m : ℕ) : Prop :=
  ∀ X Y : Finset (Fin n), m ≤ X.card → X.card = Y.card →
    density G Finset.univ Finset.univ * ((m : ℝ) / (n : ℝ)) ≤ density G X Y →
    ¬ Regular G ε X Y

noncomputable def parameter (k : ℕ) : unitInterval :=
  ⟨((max (k : ℝ) 1) ^ 5)⁻¹, by
    have hm : (1 : ℝ) ≤ max (k : ℝ) 1 := le_max_right _ _
    have hp : (1 : ℝ) ≤ (max (k : ℝ) 1) ^ 5 := one_le_pow₀ hm
    exact ⟨by positivity, inv_le_one_of_one_le₀ hp⟩⟩

noncomputable def law (n : ℕ) (p : unitInterval) : Measure (Sample n) :=
  Measure.pi fun _ : Edge n => bernoulliMeasure true false p

def counterexampleEvent (k : ℕ) (ε : ℝ) : Set (Sample (k ^ 3)) :=
  {w | 0 < density (graph w) Finset.univ Finset.univ ∧
    everywhere (graph w) ε (k ^ 2)}

theorem main : ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 →
    (1 : ℝ≥0∞) - 2 / k ≤ law (k ^ 3) (parameter k) (counterexampleEvent k ε) := by
  sorry

end OMA.S_mo_492338
