import Mathlib

/-!
# On the entry-wise bounds for the Moore-Penrose inverse of scaled matrices

Source: https://mathoverflow.net/questions/510784
Credit: @bufoproover

Let m and n be positive integers with m < n, let A and B be real m-by-n
matrices, and let D be a real n-by-n diagonal matrix with positive diagonal
entries such that A = BD. Suppose that Ax = b has a solution and that the
smallest eigenvalue of BBᵀ is at least r > 0. The Moore-Penrose inverse M⁺
is the unique matrix satisfying MM⁺M = M, M⁺MM⁺ = M⁺, and symmetry of
both MM⁺ and M⁺M. Thus A⁺b is the minimum-Euclidean-norm solution of Ax = b,
while D⁻¹B⁺b is another solution, not necessarily the same one.

When every entry of D⁻¹Bᵀ has absolute value at most a common C > 0, the
question asks for a Euclidean norm bound and entry-wise bounds on the
difference between those solutions. The explicit estimate used here is
C√(nm)‖b‖₂/r for both the norm and the absolute value of every coordinate
of the difference. The one-row family in the second conjunct addresses
dimension-independent coordinate control: for every n > 1, take r = C = 1,
b = (1), every entry of B equal to 1/√n, and the diagonal of D equal to 1
at the first coordinate and 1/√n elsewhere. At the first coordinate,
D⁻¹B⁺b is 1/√n and A⁺b is n√n/(2n − 1), so neither A⁺b nor the
difference has a dimension-independent coordinate bound in this family.

Rows and columns use zero-based Fin indices, so the first coordinate has
index zero. A solution is an exact solution of Ax = b. The eigenvalue
hypothesis is expressed by positive semidefiniteness of BBᵀ − rI. It gives B
full row rank, and the positive diagonal scaling gives A full row rank as
well, so M⁺ is represented by Mᵀ(MMᵀ)⁻¹ for both matrices.
-/

namespace OMA.S_mo_510784

open scoped Matrix

noncomputable def fullRowPseudoinverse {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Mᵀ * (M * Mᵀ)⁻¹

theorem main :
    (∀ (m n : ℕ), 0 < m → m < n →
      ∀ (A B : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ)
        (b : Fin m → ℝ) (r C : ℝ),
        let D := Matrix.diagonal d
        (∀ i : Fin n, 0 < d i) →
        A = B * D →
        (∃ x : Fin n → ℝ, A *ᵥ x = b) →
        0 < r →
        (B * Bᵀ - r • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef →
        0 < C →
        (∀ (i : Fin n) (j : Fin m), |(D⁻¹ * Bᵀ) i j| ≤ C) →
        let e := (fullRowPseudoinverse A *ᵥ b) -
          ((D⁻¹ * fullRowPseudoinverse B) *ᵥ b)
        let bound := C * Real.sqrt ((n : ℝ) * (m : ℝ)) *
          ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin m))‖ / r
        ‖(WithLp.toLp 2 e : EuclideanSpace ℝ (Fin n))‖ ≤ bound ∧
          (∀ i : Fin n, |e i| ≤ bound)) ∧
    (∀ (n : ℕ) (hn : 1 < n),
      let i₀ : Fin n := ⟨0, Nat.lt_trans (Nat.zero_lt_succ 0) hn⟩
      let s := Real.sqrt (n : ℝ)
      let d : Fin n → ℝ := fun i => if i = i₀ then 1 else s⁻¹
      let D := Matrix.diagonal d
      let B : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ _ => s⁻¹
      let A := B * D
      let b : Fin 1 → ℝ := fun _ => 1
      let x := fullRowPseudoinverse A *ᵥ b
      let y := (D⁻¹ * fullRowPseudoinverse B) *ᵥ b
      (∀ i : Fin n, 0 < d i) ∧
      B * Bᵀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (∀ (i : Fin n) (j : Fin 1), |(D⁻¹ * Bᵀ) i j| ≤ 1) ∧
      A *ᵥ y = b ∧
      y i₀ = s⁻¹ ∧
      x i₀ = (n : ℝ) * s / (2 * (n : ℝ) - 1)) := by
  sorry

end OMA.S_mo_510784
