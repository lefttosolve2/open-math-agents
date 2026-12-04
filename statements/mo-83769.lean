import Mathlib

/-!
# What is the pro-algebraic completion of the free semigroup on one generator?

Source: https://mathoverflow.net/questions/83769
Credit: @bufoproover

Let ℕ+ be the positive integers under addition, with generator 1 and without 0.
Is the underlying semigroup of its pro-algebraic completion the disjoint union
of ℕ+ and G, where G is the pro-algebraic completion of the additive group ℤ?
Within each summand use its own addition. For a mixed sum, in either order,
map the positive integer into ℤ and then into G, and add in G. The
identification is a semigroup isomorphism taking the ℕ+ summand to its
canonical image in the completion.

We take the ground field to be algebraically closed, as allowed in the source,
and use the linear pro-algebraic completions on ground-field points. The two
completions are realized by the Zariski closures of the simultaneous powers
of all square matrices, respectively all invertible square matrices, of
finite size. Matrix rows and columns are indexed by `Fin d` in dimension `d`.
The exponents on the semigroup side start at 1; on the group side they range
over all of ℤ. The group coordinates include the entries of inverse matrices
so that they describe the Zariski closure in the general linear groups.
Because each polynomial uses finitely many coordinates, these closures
are the inverse limits of the closures in the finite products. Every
representation into a linear algebraic semigroup or group is accounted for
by the matrix representing its generator. Coordinatewise matrix
multiplication represents addition in the completions.

The source remarks that the analogous statement holds for profinite completion.
-/

namespace OMA.S_mo_83769

variable (k : Type*) [Field k]

abbrev MatrixIndex := Σ d : ℕ, Matrix (Fin d) (Fin d) k

abbrev GLIndex := Σ d : ℕ, Matrix.GeneralLinearGroup (Fin d) k

abbrev MatrixProduct :=
  (a : MatrixIndex k) → Matrix (Fin a.1) (Fin a.1) k

abbrev GLProduct :=
  (a : GLIndex k) → Matrix.GeneralLinearGroup (Fin a.1) k

def polynomiallyClosed {X I : Type*} (coord : X → I → k) (s : Set X) : Prop :=
  ∃ J : Ideal (MvPolynomial I k), s = coord ⁻¹' MvPolynomial.zeroLocus k J

noncomputable def positivePowers (n : ℕ+) : MatrixProduct k :=
  fun a => a.2 ^ (n : ℕ)

noncomputable def integerPowers (z : ℤ) : GLProduct k :=
  fun a => a.2 ^ z

noncomputable def positiveCompletion : Subsemigroup (MatrixProduct k) :=
  sInf {S : Subsemigroup (MatrixProduct k) |
    Set.range (positivePowers k) ⊆ (S : Set (MatrixProduct k)) ∧
      polynomiallyClosed k
        (fun (x : MatrixProduct k) (i : Σ a : MatrixIndex k, Fin a.1 × Fin a.1) =>
          x i.1 i.2.1 i.2.2)
        (S : Set (MatrixProduct k))}

noncomputable def integerCompletion : Subgroup (GLProduct k) :=
  sInf {H : Subgroup (GLProduct k) |
    Set.range (integerPowers k) ⊆ (H : Set (GLProduct k)) ∧
      polynomiallyClosed k
        (fun (x : GLProduct k) (i : Σ a : GLIndex k, Bool × Fin a.1 × Fin a.1) =>
          (Units.val (if i.2.1 then (x i.1)⁻¹ else x i.1)) i.2.2.1 i.2.2.2)
        (H : Set (GLProduct k))}

noncomputable def positivePoint (n : ℕ+) : ↥(positiveCompletion k) := by
  refine ⟨positivePowers k n, ?_⟩
  unfold positiveCompletion
  apply Subsemigroup.mem_sInf.mpr
  intro S hS
  rcases hS with ⟨hS, _⟩
  exact hS (Set.mem_range_self n)

noncomputable def integerPoint (z : ℤ) : ↥(integerCompletion k) := by
  refine ⟨integerPowers k z, ?_⟩
  let a : GLProduct k := fun i => i.2
  have hp (w : ℤ) : a ^ w = integerPowers k w := rfl
  have h : Subgroup.zpowers a ≤ integerCompletion k := by
    unfold integerCompletion
    apply le_sInf
    intro H hH
    rcases hH with ⟨hH, _⟩
    intro x hx
    rcases Subgroup.mem_zpowers_iff.mp hx with ⟨w, rfl⟩
    rw [hp w]
    exact hH (Set.mem_range_self w)
  rw [← hp z]
  exact h (Subgroup.zpow_mem_zpowers a z)

noncomputable def sumAdd (x y : ℕ+ ⊕ ↥(integerCompletion k)) :
    ℕ+ ⊕ ↥(integerCompletion k) :=
  match x, y with
  | .inl n, .inl m => .inl (n + m)
  | .inl n, .inr g => .inr (integerPoint k (Int.ofNat (n : ℕ)) * g)
  | .inr g, .inl n => .inr (g * integerPoint k (Int.ofNat (n : ℕ)))
  | .inr g, .inr h => .inr (g * h)

theorem main :
    IsAlgClosed k →
      ∃ e : (ℕ+ ⊕ ↥(integerCompletion k)) ≃ ↥(positiveCompletion k),
        (∀ n : ℕ+, e (Sum.inl n) = positivePoint k n) ∧
        (∀ x y, e (sumAdd k x y) = e x * e y) := by
  sorry

end OMA.S_mo_83769
