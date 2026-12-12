import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Is the Flagged Hesse POVM the Most Nonprojective Ququart Measurement?

Formal statement for `physics/statements/flagged-hesse-ququart-projective-simulability.lean`.
Problem: https://lefttosolve.com/physics/p/flagged-hesse-ququart-projective-simulability
-/

open scoped BigOperators Matrix ComplexOrder

namespace OMA.Physics.flagged_hesse_ququart_projective_simulability

/-- Complex `4 × 4` matrices acting on `ℂ⁴`. -/
abbrev QuquartMat : Type := Matrix (Fin 4) (Fin 4) ℂ

/-- An `N`-outcome ququart POVM: positive semidefinite `4 × 4` effects summing to `I₄`. -/
def IsQuquartPOVM {N : ℕ} (E : Fin N → QuquartMat) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ (∑ a, E a) = 1

/-- Depolarized ququart effect `D_v(E)_a = v E_a + (1 - v) (Tr(E_a) / 4) I₄`. -/
noncomputable def depolarizedQuquartEffect (v : ℝ) (Ea : QuquartMat) : QuquartMat :=
  (v : ℂ) • Ea + (((1 - v) : ℂ) * (Matrix.trace Ea / 4)) • (1 : QuquartMat)

/-- An `N`-outcome projective measurement on `ℂ⁴` (zero projectors permitted). -/
def IsProjectiveMeasurement4 {N : ℕ} (P : Fin N → QuquartMat) : Prop :=
  (∀ a, P a = (P a)ᴴ ∧ P a * P a = P a) ∧
  (∀ a b, a ≠ b → P a * P b = 0) ∧
  (∑ a, P a) = 1

/-- Projective simulability of an `N`-outcome measurement `M` on `ℂ⁴` without ancillas. -/
def IsProjectiveSimulable4 {N : ℕ} (M : Fin N → QuquartMat) : Prop :=
  ∃ (L : ℕ), 1 ≤ L ∧
    ∃ (p : Fin L → ℝ) (P : Fin L → Fin N → QuquartMat),
      (∀ j, 0 ≤ p j) ∧
      (∑ j, p j) = 1 ∧
      (∀ j, IsProjectiveMeasurement4 (P j)) ∧
      (∀ a, M a = ∑ j, (p j : ℂ) • P j a)

/-- Standard basis vector `e_m` of `ℂ⁴`. -/
def stdBasis4 (m : Fin 4) : Fin 4 → ℂ :=
  fun i ↦ if i = m then 1 else 0

/-- Outer product `z z†` for `z ∈ ℂ⁴`. -/
def outerProd4 (z : Fin 4 → ℂ) : QuquartMat :=
  Matrix.of fun i j ↦ z i * star (z j)

/-- Cube root of unity `ω = (-1 + i √3) / 2`. -/
noncomputable def hesseOmega : ℂ :=
  (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- Hesse vector `z_{r,k} = e_{(r+1) mod 3} - ω^k e_{(r+2) mod 3}` in `ℂ⁴` for `r, k ∈ {0, 1, 2}`. -/
noncomputable def hesseVec (r k : Fin 3) : Fin 4 → ℂ :=
  let i1 : Fin 4 := ⟨(r.val + 1) % 3, by omega⟩
  let i2 : Fin 4 := ⟨(r.val + 2) % 3, by omega⟩
  fun i ↦ stdBasis4 i1 i - (hesseOmega ^ k.val) * stdBasis4 i2 i

/-- Ten-outcome flagged Hesse POVM `F` on `ℂ⁴`:
outcomes `0..8` are the nine Hesse effects `z_{r,k} z_{r,k}† / 6` (`r = a / 3`, `k = a % 3`),
and outcome `9` is `e₃ e₃†`. -/
noncomputable def flaggedHessePOVM (a : Fin 10) : QuquartMat :=
  if h : a.val < 9 then
    let r : Fin 3 := ⟨a.val / 3, by omega⟩
    let k : Fin 3 := ⟨a.val % 3, by omega⟩
    ((1 / 6 : ℂ)) • outerProd4 (hesseVec r k)
  else
    outerProd4 (stdBasis4 3)

/-- If the depolarized flagged Hesse POVM `D_v(F)` is projective-simulable at visibility
`v ∈ [0, 1]`, then every finite-outcome ququart POVM `E` has `D_v(E)` projective-simulable
at that same visibility `v`. -/
theorem main :
    ∀ (v : ℝ), 0 ≤ v → v ≤ 1 →
      IsProjectiveSimulable4 (fun a ↦ depolarizedQuquartEffect v (flaggedHessePOVM a)) →
        ∀ (N : ℕ), 1 ≤ N →
          ∀ (E : Fin N → QuquartMat), IsQuquartPOVM E →
            IsProjectiveSimulable4 (fun a ↦ depolarizedQuquartEffect v (E a)) := by
  sorry

end OMA.Physics.flagged_hesse_ququart_projective_simulability
