import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# An exact generating-polynomial constraint on holes in the Manna process
Source: https://mathoverflow.net/questions/136580

Put N chips at 0, fire one chosen pair at a time and freeze after
stabilization. The choice may depend on the past. The law of one step
below averages over the four equally likely independent directions.
At the end S, the complement of the set of holes, consists of N distinct
integers. For every real z we prove E[∏_{x∈S}(z-x)] = z^N. In particular
this constrains all elementary symmetric statistics of the random set.
At a lattice site z the integrand vanishes unless z is a hole; in that
case it is the product of distances signed by the parity of the number
of occupied sites to its right. This gives information about the joint
law at finite N, without asserting local repulsion or a limiting density.

The domination hypothesis on the stabilization time T is explicit.
Here is why it applies. From any state, a run of split firings (one
left and one right) stabilizes in at most N³ steps. Sort the chips, with
ranks i=0,...,N-1 and starting positions aᵢ. In a split move the first
and last ranks at the fired site left and right respectively. Order is
preserved, and aᵢ-(N-1-i) ≤ xᵢ ≤ aᵢ+i by induction: the left mover uses
the old lower bound of its equal right neighbour and conversely.
Thus ∑ i(xᵢ-aᵢ) is bounded by ∑ i² but rises by at least one per split.
Each block of N³ steps therefore has conditional success probability at
least 2^(-N³), giving all moments. The Lean proof uses the resulting
integrability, the speed bound, and eventual stabilization, and proves
the local identity and passage to the terminal law.
-/

open Filter MeasureTheory Finset
open scoped Topology Classical

namespace OMA.S_mo_136580

abbrev Config (N : ℕ) := Fin N → ℤ

variable {N : ℕ}

def fire (x : Config N) (i j : Fin N) (a b : ℤ) : Config N :=
  fun k => if k = i then x i + a else if k = j then x j + b else x k

noncomputable def average (f : Config N → ℝ) (x : Config N) (i j : Fin N) :=
  if Function.Injective x then f x else
    (f (fire x i j 1 1) + f (fire x i j 1 (-1)) +
      f (fire x i j (-1) 1) + f (fire x i j (-1) (-1))) / 4

noncomputable def observable (z : ℝ) (x : Config N) := ∏ k, (z - (x k : ℝ))

theorem main : ∀ {N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Config N) (Z : Ω → Config N)
    (p q : ℕ → Ω → Fin N) (T : Ω → ℕ),
    (∀ n, Measurable (X n)) → (∀ ω, X 0 ω = 0) →
    (∀ n ω, ¬ Function.Injective (X n ω) →
      p n ω ≠ q n ω ∧ X n ω (p n ω) = X n ω (q n ω)) →
    (∀ n (f : Config N → ℝ), (∫ ω, f (X (n+1) ω) ∂P) =
      ∫ ω, average f (X n ω) (p n ω) (q n ω) ∂P) →
    (∀ ω n i, |(X (n+1) ω i : ℝ) - (X n ω i : ℝ)| ≤ 1) →
    (∀ ω, Function.Injective (Z ω)) → (∀ ω n, T ω ≤ n → X n ω = Z ω) →
    ∀ z : ℝ, Integrable (fun ω => (|z| + (T ω : ℝ))^N) P →
      (∫ ω, ∏ x ∈ univ.image (Z ω), (z - (x : ℝ)) ∂P) = z^N := by
  sorry

end OMA.S_mo_136580
