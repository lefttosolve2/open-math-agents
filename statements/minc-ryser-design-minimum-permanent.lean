import Mathlib

/-!
# Ryser's symmetric-design minimum permanent conjecture

Source: https://yair-lavi.com/mincs-list/conjecture-5/
Credit: @zhoubobby

For integers `0 < λ < k < v`, let `Λ_v^k` be the set of `v × v` matrices with entries in `{0, 1}`
whose every row sum and every column sum equals `k`. A matrix `D ∈ Λ_v^k` is the incidence matrix
of a symmetric `(v, k, λ)`-design if `D Dᵀ = (k - λ) I_v + λ J_v`. The conjecture (Ryser 1960,
Marcus and Minc 1965, Minc's Conjecture 5): whenever `Λ_v^k` contains an incidence matrix of a
symmetric `(v, k, λ)`-design, some such incidence matrix `D ∈ Λ_v^k` satisfies
`per(D) ≤ per(A)` for every `A ∈ Λ_v^k` (attainment of the minimum, not uniqueness).

Matrices are taken over `ℤ` (entries restricted to `0` or `1`), indexed by `Fin v`, so that
`k - λ` is ordinary integer subtraction; `Matrix.permanent` is Mathlib's permanent
`∑ σ, ∏ i, A i (σ i)`. The letter `λ` is reserved in Lean and is written `l` here.
-/

namespace OMA.S_minc_ryser_design_minimum_permanent

/-- `Λ_v^k`: the `v × v` `(0,1)`-matrices with every row sum and every column sum equal to `k`. -/
def Lam (v k : ℕ) : Set (Matrix (Fin v) (Fin v) ℤ) :=
  {A | (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i, ∑ j, A i j = k) ∧ (∀ j, ∑ i, A i j = k)}

/-- `D` is the incidence matrix of a symmetric `(v, k, l)`-design: `D ∈ Λ_v^k` and
`D Dᵀ = (k - l) I_v + l J_v`. -/
def IsDesignIncidence (v k l : ℕ) (D : Matrix (Fin v) (Fin v) ℤ) : Prop :=
  D ∈ Lam v k ∧
    D * D.transpose = ((k : ℤ) - l) • (1 : Matrix (Fin v) (Fin v) ℤ) +
      (l : ℤ) • Matrix.of (fun _ _ => (1 : ℤ))

theorem main :
    ∀ v k l : ℕ, 0 < l → l < k → k < v →
      (∃ D, IsDesignIncidence v k l D) →
        ∃ D, IsDesignIncidence v k l D ∧ ∀ A ∈ Lam v k, D.permanent ≤ A.permanent := by
  sorry

end OMA.S_minc_ryser_design_minimum_permanent
