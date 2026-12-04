import Mathlib

/-!
# MathOverflow 449184: Relative position of Borel subgroups for the symplectic group

Source: https://mathoverflow.net/questions/449184
Credit: @YevhenDiachenko0

Conventions (over an arbitrary field `K`). Coordinates `0,1,2,3` of `K^4` stand for the symplectic
basis `(e1, e2, e2', e1')` = `(b1, b2, b3, b4)`; the form is `ω(e1,e1') = ω(e2,e2') = 1`, with Gram
matrix `J` below, and `Sp4 = {g | gᵀ J g = J}`. `B+` = symplectic upper triangular matrices.
`V+_i = span(b1..bi)`, and for `h ∈ Sp4` the flag of `B = h B+ h⁻¹` is `V_j = h V+_j` (`0 ≤ i,j ≤ 3`).
The Weyl group of `Sp4` is represented by the monomial matrices `ẇ ∈ Sp4` (`ẇ` sends each `b_k`
to a nonzero multiple of `b_{σ k}`); their permutations `σ` are exactly the 8 permutations of
`{0,1,2,3}` commuting with `k ↦ 3 - k` (e.g. `w0 = (k ↦ 3 - k)` is lifted by `J`, and the swap
`e1 ↔ e2, e2' ↔ e1'` by the plain permutation matrix). The post's `w` is ambiguous (its matrix
suggests the swap, its flag computation is that of `w0`), so we claim the statement for EVERY
such `ẇ` and every `h ∈ Sp4`: `h ∈ B+ ẇ B+` iff `dim (V+_i ∩ V_j) = |{b1..bi} ∩ {w(b1)..w(bj)}|`
for all `0 ≤ i, j ≤ 3`, where `w(b_k)` is read as the basis vector `b_{σ k}` (signs ignored).
-/

namespace OMA.S_mo_449184

open Module

variable {K : Type*} [Field K]

/-- Gram matrix of the symplectic form in the basis `(e1, e2, e2', e1')`. -/
def J : Matrix (Fin 4) (Fin 4) K := !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]

/-- `g ∈ Sp4`. -/
def IsSymp (g : Matrix (Fin 4) (Fin 4) K) : Prop := g.transpose * J * g = J

/-- `b ∈ B+`: symplectic and upper triangular. -/
def InBplus (b : Matrix (Fin 4) (Fin 4) K) : Prop := IsSymp b ∧ ∀ i j : Fin 4, j < i → b i j = 0

/-- `ẇ` is a monomial matrix in `Sp4` with permutation `σ`: `ẇ b_k ∈ K^× · b_{σ k}`. -/
def IsWeylLift (σ : Equiv.Perm (Fin 4)) (w : Matrix (Fin 4) (Fin 4) K) : Prop :=
  IsSymp w ∧ ∀ i k : Fin 4, w i k ≠ 0 ↔ i = σ k

/-- The standard flag: `V+_i = span (b_1, ..., b_i)`, i.e. the first `i` coordinate vectors. -/
def Vplus (i : Fin 4) : Submodule K (Fin 4 → K) :=
  Submodule.span K ((fun k : Fin 4 => (Pi.single k 1 : Fin 4 → K)) '' {k | k < i})

/-- The flag of `B = h B+ h⁻¹`: `V_j = h V+_j`. -/
def Vflag (h : Matrix (Fin 4) (Fin 4) K) (j : Fin 4) : Submodule K (Fin 4 → K) :=
  (Vplus j).map (Matrix.toLin' h)

/-- `B+` and `h B+ h⁻¹` are in relative position `w`: `h ∈ B+ ẇ B+`. -/
def RelPos (w h : Matrix (Fin 4) (Fin 4) K) : Prop :=
  ∃ b₁ b₂, InBplus b₁ ∧ InBplus b₂ ∧ h = b₁ * w * b₂

/-- `V+ →w V`: `dim (V+_i ∩ V_j) = |{b_1..b_i} ∩ {w b_1 .. w b_j}|` for `0 ≤ i, j ≤ 3`. -/
def FlagPos (σ : Equiv.Perm (Fin 4)) (h : Matrix (Fin 4) (Fin 4) K) : Prop :=
  ∀ i j : Fin 4, finrank K ↥(Vplus i ⊓ Vflag h j) =
    (Finset.univ.filter (fun k : Fin 4 => k < i) ∩
      (Finset.univ.filter (fun k : Fin 4 => k < j)).image σ).card

theorem main : ∀ (K : Type) [Field K] (σ : Equiv.Perm (Fin 4)) (w h : Matrix (Fin 4) (Fin 4) K),
    IsWeylLift σ w → IsSymp h → (RelPos w h ↔ FlagPos σ h) := by
  sorry

end OMA.S_mo_449184
