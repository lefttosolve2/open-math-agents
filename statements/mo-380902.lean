import Mathlib

/-!
# Closed geodesics and eigenvalues in a non-regular graph

Source: https://mathoverflow.net/questions/380902
Credit: @kent234535

The comments specify that a closed geodesic is a rooted, directed closed
walk with no immediate reversal, including at the seam. The trace of
the directed-edge transition matrix counts these walks. The displayed
bound is a pointwise form of the upper bound obtained by taking the
infimum over (t > max(1,gamma)).
-/

namespace OMA.S_mo_380902

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

abbrev Arc := {p : V × V // G.Adj p.1 p.2}

/-- Two directed edges can be consecutive if they join without reversing. -/
def transition [DecidableEq V] : Matrix (Arc G) (Arc G) ℕ :=
  fun e f => if e.val.2 = f.val.1 ∧ e.val.1 ≠ f.val.2 then 1 else 0

/-- Number of rooted directed closed geodesics of length `r`. -/
def geodesics [DecidableEq V] (r : ℕ) : ℕ :=
  Matrix.trace (transition G ^ r)

/-- The real adjacency matrix of the undirected graph. -/
def adjacency : Matrix V V ℝ :=
  fun i j => if G.Adj i j then 1 else 0

theorem main :
    ∀ {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
      (D : ℕ) (γ : ℝ), 0 ≤ γ → (∀ i, G.degree i ≤ D) →
      (∀ᶠ k : ℕ in Filter.atTop, (geodesics G (2 * k) : ℝ) ≤ γ ^ (2 * k)) →
    ∀ (lam : ℝ) (f : V → ℝ), f ≠ 0 → (adjacency G).mulVec f = lam • f →
      ∀ t : ℝ, max 1 γ < t → |lam| ≤ t + ((D : ℝ) - 1) / t := by
  sorry

end OMA.S_mo_380902
