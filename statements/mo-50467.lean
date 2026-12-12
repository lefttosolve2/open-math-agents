import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card

/-!
# Randomized SVD tracking in the previous singular frames

Source: https://mathoverflow.net/questions/50467
Credit: @siddsg7. Background: Bekas, Kokiopoulou and Saad,
An estimator for the diagonal of a matrix, 2007.

Pad a real rectangular matrix by zeros to make it square if necessary.
Use the previous orthonormal singular frames U,V as coordinates and
write H = Uᵀ A_new V. In these coordinates the old matrix was diagonal.
Never form H. Independently draw a bucket map h and pairwise orthogonal
random signs s (e.g. independent fair signs). For each of q buckets
apply H once to s restricted to that bucket. For output i read entry i
from bucket h(i), multiplied by s(i), giving d(i). Reuse U,V, absorbing
the signs of d into one frame, and sort by |d|. This uses q matrix-vector
products and frame changes, even for dense full-rank changes.

The expected squared Frobenius loss is exactly the sum of the squared
off-diagonal entries times one plus their respective collision chances.
For independent uniform buckets this is (1+1/q) times the smallest loss
in the fixed frames. It is at most that factor times the squared change.
Using separate buckets for strongly interacting coordinates is allowed.

For EVERY true singular triplet in these coordinates, the mass of its two
unit vectors on indices whose reported values differ from the true value
by ≥g is at most twice the loss divided by g². In particular there is an
estimate within the square root of the loss. The same loss controls all
triplets. Markov gives simultaneous probability bounds from the risk.
Clusters need not have individually stable singular vectors. This method
gives an approximation with a statistical guarantee, with no low-rank
model of the change or entrywise positivity required.
-/
namespace OMA.S_mo_50467
open Finset
noncomputable section
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Fin n → Vec n
variable {n q : ℕ}

def estimate (H : Mat n) (h : Fin n → Fin q) (s : Vec n) (i : Fin n) : ℝ :=
  s i * ∑ j, (if h j = h i then H i j else 0) * s j

def residual (H : Mat n) (d : Vec n) (i j : Fin n) :=
  H i j - if j = i then d i else 0
def loss (H : Mat n) (d : Vec n) := ∑ i, ∑ j, residual H d i j ^ 2
def triplet (H : Mat n) (σ : ℝ) (u v : Vec n) : Prop :=
  0 ≤ σ ∧ (∑ i, u i ^ 2) = 1 ∧ (∑ i, v i ^ 2) = 1 ∧
    (∀ i, ∑ j, H i j * v j = σ * u i) ∧ (∀ i, ∑ j, H j i * u j = σ * v i)

def Claim : Prop :=
  ∀ (n : ℕ) (H : Mat n),
  (∀ (q : ℕ) (B Z : Type) [Fintype B] [Fintype Z]
    (p : B → ℝ) (w : Z → ℝ) (h : B → Fin n → Fin q) (s : Z → Vec n),
    (∀ b, 0 ≤ p b) → (∑ b, p b) = 1 → (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    (∀ z i, s z i ^ 2 = 1) →
    (∀ i j, i ≠ j → (∑ z, w z * (s z i * s z j)) = 0) →
    let coll := fun i j => ∑ b, p b * (if h b j = h b i then (1:ℝ) else 0)
    (∑ b, p b * ∑ z, w z * loss H (estimate H (h b) (s z))) =
      ∑ i, ∑ j ∈ univ.erase i, (1 + coll i j) * (H i j)^2) ∧
  (∀ (d : Vec n) (σ : ℝ) (u v : Vec n), triplet H σ u v →
    (∑ i, (σ - |d i|)^2 * (u i^2 + v i^2)) ≤ 2 * loss H d ∧
    (∃ i, (σ - |d i|)^2 ≤ loss H d) ∧
    ∀ g : ℝ, 0 ≤ g →
    g^2 * (∑ i ∈ univ.filter (fun i => g ≤ abs (σ - |d i|)), (u i^2 + v i^2))
      ≤ 2 * loss H d)
end
theorem main : Claim := by
  sorry
end OMA.S_mo_50467
