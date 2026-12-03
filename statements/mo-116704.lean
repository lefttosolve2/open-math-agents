import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Algebra of endomorphisms over the diagonal invariants

Source: https://mathoverflow.net/questions/116704

For every characteristic-zero field `k` and every `n`, the endomorphism algebra of
`k[X₁, …, Xₙ, Y₁, …, Yₙ]` over the diagonal symmetric-group invariants has the
skew group algebra presentation. Its underlying left polynomial module has basis
`[g]` indexed by permutations, with multiplication `(a[g])(b[h]) = a (g • b)[gh]`.
The presentation sends `a[g]` to the endomorphism `p ↦ a (g • p)`.
-/

noncomputable section

namespace OMA.S_mo_116704

/-- The Boolean coordinate labels the two blocks of variables. -/
abbrev Polynomials (k : Type*) [CommSemiring k] (n : ℕ) := MvPolynomial (Bool × Fin n) k

abbrev Permutations (n : ℕ) := Equiv.Perm (Fin n)

/-- A permutation acts by the same substitution in both blocks. -/
def diagonal (k : Type*) [Field k] {n : ℕ} (g : Permutations n) :
    Polynomials k n →ₐ[k] Polynomials k n :=
  MvPolynomial.rename fun i ↦ (i.1, g i.2)

instance (k : Type*) [Field k] (n : ℕ) :
    MulSemiringAction (Permutations n) (Polynomials k n) where
  smul g p := diagonal k g p
  one_smul p := by
    change diagonal k 1 p = p
    unfold diagonal
    have hi : (fun i : Bool × Fin n ↦ (i.1, (1 : Permutations n) i.2)) = id := by
      funext i
      cases i
      rfl
    rw [hi, MvPolynomial.rename_id_apply]
  mul_smul g h p := by
    change diagonal k (g * h) p = diagonal k g (diagonal k h p)
    simp only [diagonal, MvPolynomial.rename_rename]; rfl
  smul_zero g := (diagonal k g).map_zero
  smul_add g := (diagonal k g).map_add
  smul_one g := (diagonal k g).map_one
  smul_mul g := (diagonal k g).map_mul

instance (k : Type*) [Field k] (n : ℕ) :
    SMulCommClass (Permutations n) k (Polynomials k n) where
  smul_comm g c p := map_smul (diagonal k g) c p

/-- The subalgebra of elements fixed by the diagonal action. -/
def invariants (k : Type*) [Field k] (n : ℕ) : Subalgebra k (Polynomials k n) where
  carrier := {p | ∀ g : Permutations n, g • p = p}
  zero_mem' g := smul_zero g
  one_mem' g := smul_one g
  add_mem' hp hq g := by rw [smul_add, hp g, hq g]
  mul_mem' hp hq g := by rw [smul_mul', hp g, hq g]
  algebraMap_mem' c g := (diagonal k g).commutes c

/-- The skew group algebra presents all endomorphisms over the diagonal invariants. -/
theorem main :
    ∀ (k : Type*) [Field k] [CharZero k] (n : ℕ),
      ∃ e : SkewMonoidAlgebra (Polynomials k n) (Permutations n) ≃ₐ[k]
          Module.End (invariants k n) (Polynomials k n),
        ∀ (g : Permutations n) (a p : Polynomials k n),
          e (SkewMonoidAlgebra.single g a) p = a * (g • p) := by
  sorry

end OMA.S_mo_116704
