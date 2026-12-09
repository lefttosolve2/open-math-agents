import Mathlib

namespace OMA.S_mo_316102

/-- Odd positive roots of basic classical Lie superalgebras.
Source: https://mathoverflow.net/questions/316102

The general transformation formula holds in the odd root lattice: `P` is the
positive odd root set, and `w` is any additive automorphism preserving the
signed odd roots. The correction is twice the sum of the positive odd roots
whose inverse images are negative. Non-invariance is witnessed by the root
data of osp(1|2): odd roots ±δ, even roots ±2δ, and even Weyl reflection -1,
with δ represented by 1 in its integral root lattice. -/
theorem main :
    (∀ {V : Type} [AddCommGroup V] [DecidableEq V]
      (P : Finset V) (w : V ≃+ V),
      (∀ a ∈ P, -a ∉ P) →
      (∀ a : V, (w a ∈ P ∨ -(w a) ∈ P) ↔ (a ∈ P ∨ -a ∈ P)) →
      w (∑ a ∈ P, a) = (∑ a ∈ P, a) -
        2 • (∑ a ∈ P.filter (fun a => w.symm a ∉ P), a)) ∧
    (∃ a : ℤ, a ∈ ({1} : Finset ℤ) ∧ -a ∉ ({1} : Finset ℤ) ∧
      (∀ x : ℤ, x ∈ ({1} : Finset ℤ) → -x ∈ ({-1} : Finset ℤ)) ∧
      -(∑ x ∈ ({1} : Finset ℤ), x) ≠ ∑ x ∈ ({1} : Finset ℤ), x) := by
  sorry

end OMA.S_mo_316102
