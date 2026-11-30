import Mathlib

/-!
# Existence of a grow-up point

Yuri Soga, *Concentration phenomena to a chemotaxis system with indirect
signal production*, Lemma 3.1.
https://arxiv.org/abs/2502.13411

For the continuous nonnegative density of a classical solution, the
limsup condition in Definition 1.1(i) is expressed by cofinal time and
height thresholds. The conclusion is nonemptiness of the set of grow-up
points in Definition 1.1(ii). The proof uses compactness of the closed
disk and applies to every classical solution of the system.
-/

open Filter Metric
open scoped Topology

namespace OMA.S_arxiv_2502_13411

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def spatial (g : Plane → ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  fderiv ℝ g x (EuclideanSpace.single i 1)

def SolvesP (R : ℝ) (u v w : Plane → ℝ → ℝ) : Prop :=
  (∀ x ∈ closedBall 0 R, ∀ t > 0, 0 ≤ u x t) ∧
  (∀ t > 0, ContDiffOn ℝ 2 (fun x => u x t) (closedBall 0 R) ∧
    ContDiffOn ℝ 1 (fun x => v x t) (closedBall 0 R) ∧
    ContDiffOn ℝ 2 (fun x => w x t) (closedBall 0 R)) ∧
  (∀ x ∈ ball 0 R, ∀ t > 0,
    DifferentiableAt ℝ (u x) t ∧ DifferentiableAt ℝ (v x) t ∧
    DifferentiableAt ℝ (w x) t ∧
    deriv (u x) t = (∑ i, spatial (spatial (fun y => u y t) i) i x) -
      (∑ i, spatial (fun y => u y t * spatial (fun z => w z t) i y) i x)) ∧
  (∀ x ∈ ball 0 R, ∀ t > 0, deriv (v x) t = -v x t + u x t ∧
    deriv (w x) t = (∑ i, spatial (spatial (fun y => w y t) i) i x) - w x t + v x t) ∧
  (∀ x ∈ sphere 0 R, ∀ t > 0,
    fderivWithin ℝ (fun y => u y t) (closedBall 0 R) x x = 0 ∧
    fderivWithin ℝ (fun y => w y t) (closedBall 0 R) x x = 0)

def growUpPoints (R : ℝ) (u : Plane → ℝ → ℝ) : Set Plane :=
  {x₀ | x₀ ∈ closedBall 0 R ∧
    ∃ (t : ℕ → ℝ) (x : ℕ → Plane),
      (∀ n, 0 < t n) ∧ (∀ n, x n ∈ closedBall 0 R) ∧
      Tendsto t atTop atTop ∧ Tendsto x atTop (𝓝 x₀) ∧
      Tendsto (fun n => u (x n) (t n)) atTop atTop}

theorem main : ∀ (R : ℝ) (u v w : Plane → ℝ → ℝ), 0 < R → SolvesP R u v w →
    (∀ T M : ℝ, ∃ t > max T 0, ∃ x ∈ ball 0 R, M < u x t) →
    (growUpPoints R u).Nonempty := by
  sorry

end OMA.S_arxiv_2502_13411
