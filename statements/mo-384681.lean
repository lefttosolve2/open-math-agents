import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fast sampling of matroids

Source: Tobias Windisch, https://mathoverflow.net/questions/384681
Credit: @MacChan1203

We sample whole labelled matroids of rank r on n elements, including loops.
Use the finite basis axioms to make exhaustive preprocessing explicit. Each
family of bases occurs once. No quotient by isomorphism is taken.

The question specifies mixing behaviour and no move set or cost model.
We measure speed by total variation from uniform after each number of
steps, for every branching factor d. A step consumes one independent
uniform digit in [0,d). This includes fair bits and allows arbitrary
finite uniform draws. The comparison even permits a different decoder
of the entire random word at each time. Preprocessing time and storage
for the catalogue are separate and may be exponential or worse.
-/

namespace OMA.S_mo_384681

open Finset

/-- Enumerate nonempty families of r-sets satisfying basis exchange. -/
def catalogue (n r : ℕ) : Finset (Finset (Finset (Fin n))) :=
  ((univ : Finset (Fin n)).powersetCard r).powerset.filter fun F =>
    F ≠ ∅ ∧ ∀ A ∈ F, ∀ B ∈ F, ∀ e ∈ A, e ∉ B →
      ∃ f ∈ B, f ∉ A ∧ insert f (A.erase e) ∈ F

/-- A generalized de Bruijn transition on the indices of the catalogue. -/
def step (m d x b : ℕ) : ℕ := (d * x + b) % m

/-- Index after reading a base-d word of length t with numerical value w. -/
def endpoint (m d t x w : ℕ) : ℕ := (d ^ t * x + w) % m

/-- Number of random words giving index y. -/
def hits (L : ℕ) (f : ℕ → ℕ) (y : ℕ) : ℕ :=
  ((range L).filter fun w => f w = y).card

/-- Total variation times m * L. Natural subtraction takes positive parts. -/
def errorMass (m L : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ y ∈ range m, (m * hits L f y - L)

/-- Exact sampling, stationarity, and pointwise fastest mixing.
The uniform draw with d = m is exact in one step. For general d the
sharp error is R * (m - R) / (m * d^t), with R = d^t mod m.
The stationarity count encodes a uniform input and digit as a single w. -/
theorem main :
    ∀ n r : ℕ, r ≤ n →
    let C := catalogue n r
    let m := C.card
    0 < m ∧ Nonempty (Fin m ≃ ↥C) ∧
    (∀ x y : ℕ, y < m → hits m (step m m x) y = 1) ∧
    ∀ d : ℕ, 0 < d →
      (∀ y < m, hits (m * d) (fun w => step m d (w / d) (w % d)) y = d) ∧
      (∀ x < m, endpoint m d 0 x 0 = x) ∧
      (∀ t x w b : ℕ, endpoint m d (t + 1) x (w * d + b) =
        step m d (endpoint m d t x w) b) ∧
      ∀ t x : ℕ, x < m →
        let L := d ^ t
        let R := L % m
        (∀ w < L, endpoint m d t x w < m) ∧
        errorMass m L (endpoint m d t x) = R * (m - R) ∧
        ∀ f : ℕ → ℕ, (∀ w < L, f w < m) →
          R * (m - R) ≤ errorMass m L f := by
  sorry

end OMA.S_mo_384681
