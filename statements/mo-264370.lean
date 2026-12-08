import Mathlib

/-!
# The two definitions of the orthosymplectic supergroup agree
Source: https://mathoverflow.net/questions/264370

The asker finds two definitions of OSP(2p|n), with form H = diag(Q, I_n) (Q the standard
symplectic matrix on the even block) in the first, and with the odd block replaced by
the split symmetric form [[0, I_m], [I_m, 0]] (n = 2m) or diag([[0, I_m], [I_m, 0]], 1)
(n = 2m + 1) in the second.  The asker suspects that they are not equivalent.

Claim: they are equivalent.  For every supercommutative complex superalgebra A the group of
A-points defined with the identity form on the odd block is carried bijectively onto the group
of A-points defined with the split form by conjugation with a block diagonal matrix
diag(1, R), where R is an invertible complex matrix.  Hence the two definitions give isomorphic
supergroups over the complex numbers.

Conventions follow the question: a supermatrix has even diagonal blocks and odd off diagonal
blocks, the supertranspose is the displayed one, and invertibility of the diagonal blocks
replaces the condition det(X11) != 0, det(X22) != 0.
-/

namespace OMA.S_mo_264370

open Matrix

/-- The supertranspose `[[A, B], [C, D]]^st = [[A^T, -C^T], [B^T, D^T]]`. -/
def stT {A : Type} [Ring A] {E O : Type} [Fintype E] [Fintype O]
    (M : Matrix (E ⊕ O) (E ⊕ O) A) : Matrix (E ⊕ O) (E ⊕ O) A :=
  Matrix.fromBlocks M.toBlocks₁₁ᵀ (-(M.toBlocks₂₁ᵀ)) M.toBlocks₁₂ᵀ M.toBlocks₂₂ᵀ

/-- Parity pattern of a supermatrix: diagonal blocks even, off diagonal blocks odd. -/
def IsSuperMat {A : Type} [Ring A] [Algebra ℂ A] (𝒜 : ZMod 2 → Submodule ℂ A)
    {E O : Type} (M : Matrix (E ⊕ O) (E ⊕ O) A) : Prop :=
  (∀ i j, M (Sum.inl i) (Sum.inl j) ∈ 𝒜 0) ∧ (∀ i j, M (Sum.inl i) (Sum.inr j) ∈ 𝒜 1) ∧
  (∀ i j, M (Sum.inr i) (Sum.inl j) ∈ 𝒜 1) ∧ (∀ i j, M (Sum.inr i) (Sum.inr j) ∈ 𝒜 0)

/-- Supercommutativity of a graded algebra: homogeneous elements commute up to the Koszul sign. -/
def SuperComm {A : Type} [Ring A] [Algebra ℂ A] (𝒜 : ZMod 2 → Submodule ℂ A) : Prop :=
  ∀ (i j : ZMod 2) (a b : A), a ∈ 𝒜 i → b ∈ 𝒜 j →
    a * b = (if i = 1 ∧ j = 1 then -(b * a) else b * a)

/-- The A-points `{M in GL(E|O)(A) : M^st H M = H}` of the supergroup with form `H`. -/
def InOSP {A : Type} [Ring A] [Algebra ℂ A] (𝒜 : ZMod 2 → Submodule ℂ A)
    {E O : Type} [Fintype E] [Fintype O] [DecidableEq E] [DecidableEq O]
    (H : Matrix (E ⊕ O) (E ⊕ O) ℂ) (M : Matrix (E ⊕ O) (E ⊕ O) A) : Prop :=
  IsSuperMat 𝒜 M ∧ IsUnit M.toBlocks₁₁ ∧ IsUnit M.toBlocks₂₂ ∧
    stT M * H.map (algebraMap ℂ A) * M = H.map (algebraMap ℂ A)

/-- The standard symplectic form on `Fin p ⊕ Fin p`. -/
def Qs (p : ℕ) : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ := Matrix.fromBlocks 0 1 (-1) 0

/-- The block diagonal form `diag(Q, S)`. -/
def Hform (p : ℕ) {O : Type} (S : Matrix O O ℂ) :
    Matrix ((Fin p ⊕ Fin p) ⊕ O) ((Fin p ⊕ Fin p) ⊕ O) ℂ :=
  Matrix.fromBlocks (Qs p) 0 0 S

/-- The split symmetric form `[[0, I_m], [I_m, 0]]`. -/
def Jeven (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks 0 1 1 0

/-- The split symmetric form with an extra `1`: `diag([[0, I_m], [I_m, 0]], 1)`. -/
def Jodd (m : ℕ) : Matrix ((Fin m ⊕ Fin m) ⊕ Unit) ((Fin m ⊕ Fin m) ⊕ Unit) ℂ :=
  Matrix.fromBlocks (Jeven m) 0 0 1

/-- The OSP group with odd form `1` is carried onto the one with odd form `S` by conjugation
with `diag(1, R)`, for every supercommutative complex superalgebra. -/
def OSPEquiv (p : ℕ) {O : Type} [Fintype O] [DecidableEq O] (S : Matrix O O ℂ) : Prop :=
  ∃ R R' : Matrix O O ℂ, R' * R = 1 ∧ R * R' = 1 ∧
    ∀ (A : Type) [Ring A] [Algebra ℂ A] (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜],
      SuperComm 𝒜 → ∀ M : Matrix ((Fin p ⊕ Fin p) ⊕ O) ((Fin p ⊕ Fin p) ⊕ O) A,
        InOSP 𝒜 (Hform p (1 : Matrix O O ℂ)) M ↔
          InOSP 𝒜 (Hform p S)
            (Matrix.fromBlocks 1 0 0 (R'.map (algebraMap ℂ A)) * M *
              Matrix.fromBlocks 1 0 0 (R.map (algebraMap ℂ A)))

theorem main : ∀ p m : ℕ, OSPEquiv p (Jeven m) ∧ OSPEquiv p (Jodd m) := by
  sorry

end OMA.S_mo_264370
