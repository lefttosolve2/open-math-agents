import Mathlib

/-! Source: https://mathoverflow.net/questions/132743 -/

namespace OMA.S_mo_132743
open Classical

def weight {K : Type} [Zero K] [DecidableEq K] {N : ℕ} (x : Fin N → K) : ℕ :=
  (Finset.univ.filter fun j => x j ≠ 0).card

def samples (K : Type) [Field K] [Fintype K] [DecidableEq K] (N m : ℕ) :
    Finset (Fin N → K) :=
  Finset.univ.filter fun x => weight x = m

/-- Conditional on the previous independent vectors, compute the
probability from the weight-m coefficients in their generated code.
The numerator on the right enumerates q^i coefficient tuples. -/
theorem main : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (N i m : ℕ) (hi : i < N) (hm : m ≤ N) (v : Fin i → Fin N → K),
    LinearIndependent K v → (∀ j, weight (v j) = m) →
    let A := samples K N m
    let C := Submodule.span K (Set.range v)
    let good := A.filter fun x => x ∉ C
    let badCoefficients := Finset.univ.filter fun c : Fin i → K =>
      weight (fun j => ∑ k, c k * v k j) = m
    (good.card : ℚ) / A.card =
      1 - (badCoefficients.card : ℚ) / ((N.choose m) * (Fintype.card K - 1)^m : ℕ) := by sorry

end OMA.S_mo_132743
