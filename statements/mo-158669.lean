import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Multiset.Sort

/-!
# Largest consecutive spectral gap from sparse rows

Source: https://mathoverflow.net/questions/158669
Credit: @siddsg7. Background: Newton identities, Vieta's formula,
the real spectral theorem. The comments mention ARPACK for numerical
work. This gives an exact method and a separate enclosure test.

Store the nonzero column indices and weights in each row. For each
coordinate unit vector in turn, apply the sparse operator n times.
After step k add component i of the i-th trajectory to accumulator k.
This uses n² sparse multiplies, two length-n buffers and n accumulators.
Newton's triangular recurrence then gives all coefficients using linear
scalar storage. These are operation and storage counts for this stage,
not bit bounds. Dense matrices occur only in the correctness argument.

Sort the real roots with multiplicity, e.g. by real algebraic root
isolation for rational input. Take differences at eligible adjacent
indices. Use positive endpoints per the body or nonzero endpoints
per the comment, without deleting intervening zero eigenvalues.
Indices are zero-based in the full ascending list. Any ties survive,
and an empty answer means there was no eligible pair. Root isolation
is external. This exact baseline can be slow and poorly conditioned in
floating point. For numerical use the last assertion bounds loss by
4δ and certifies a separated winner for any verified eligible list.
-/

namespace OMA.S_mo_158669
open Finset Matrix Polynomial
noncomputable section
variable {n : ℕ}

structure Rows (n : ℕ) where
  cols : Fin n → Finset (Fin n)
  weight : ∀ i, {j // j ∈ cols i} → ℝ

def dense (s : Rows n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if h : j ∈ s.cols i then s.weight i ⟨j,h⟩ else 0

def step (s : Rows n) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ (s.cols i).attach, s.weight i j * v j

def moments (s : Rows n) (k : ℕ) : ℝ :=
  ∑ i, ((step s)^[k] (Pi.single i 1)) i

def lower (k : ℕ) := (antidiagonal k).filter fun a : ℕ × ℕ => a.1 < k

def elem (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else
    (-1 : ℝ)^(k+1) * (∑ a ∈ (lower k).attach,
      (-1 : ℝ)^a.val.1 * elem p a.val.1 * p a.val.2) / k
termination_by k
decreasing_by exact (Finset.mem_filter.mp a.property).2

def recover (s : Rows n) : ℝ[X] :=
  ∑ i ∈ range (n+1), monomial i ((-1 : ℝ)^(n-i) * elem (moments s) (n-i))

def values (p : ℝ[X]) := p.roots.sort (· ≤ ·)
def val (x : List ℝ) (i : ℕ) := x[i]?.getD 0
def gap (x : List ℝ) (i : ℕ) := val x (i+1) - val x i
def eligible (ok : ℝ → Prop) [DecidablePred ok] (x : List ℝ) : Finset ℕ :=
  (range (x.length-1)).filter fun i => ok (val x i) ∧ ok (val x (i+1))
def winners (I : Finset ℕ) (x : List ℝ) :=
  I.filter fun i => ∀ j ∈ I, gap x j ≤ gap x i

def Claim : Prop :=
  (∀ (n : ℕ) (s : Rows n), (dense s).IsHermitian →
    recover s = (dense s).charpoly ∧
    ∀ (ok : ℝ → Prop) [DecidablePred ok],
      let x := values (recover s)
      let y := values (dense s).charpoly
      let I := eligible ok y
      winners (eligible ok x) x = winners I y ∧
        ((winners I y).Nonempty ↔ I.Nonempty)) ∧
  ∀ (I : Finset ℕ) (x y : List ℝ) (δ : ℝ), (∀ i, |val x i - val y i| ≤ δ) →
    ∀ i ∈ winners I y, (∀ j ∈ I, gap x j ≤ gap x i + 4*δ) ∧
      ((∀ j ∈ I, j ≠ i → gap y j + 4*δ < gap y i) → winners I x = {i})
end
theorem main : Claim := by
  sorry
end OMA.S_mo_158669
