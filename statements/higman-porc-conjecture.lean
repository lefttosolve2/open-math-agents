import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.SetTheory.Cardinal.Finite

namespace OMA.S_higman_porc_conjecture

/-- A group on a labelled carrier of size `n`. -/
structure GroupLaw (n : ℕ) where
  mul : Fin n → Fin n → Fin n
  one : Fin n
  inv : Fin n → Fin n
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  inv_mul_cancel : ∀ x, mul (inv x) x = one

/-- A multiplication-preserving relabelling is a group isomorphism. -/
def Isomorphic {n : ℕ} (G H : GroupLaw n) : Prop :=
  ∃ e : Fin n ≃ Fin n, ∀ x y, e (G.mul x y) = H.mul (e x) (e y)

noncomputable def groupCount (n : ℕ) : ℕ :=
  Nat.card (Quot (@Isomorphic n))

/-- Higman's PORC conjecture, with one rational polynomial for each residue class.
See https://lefttosolve.com/p/higman-porc-conjecture and https://arxiv.org/abs/1808.04145. -/
theorem main :
    ∀ n : ℕ, ∃ (modulus : ℕ) (hmod : 0 < modulus) (P : Fin modulus → Polynomial ℚ),
      ∀ p : ℕ, p.Prime →
        (groupCount (p ^ n) : ℚ) =
          (P ⟨p % modulus, Nat.mod_lt p hmod⟩).eval (p : ℚ) := by
  sorry

end OMA.S_higman_porc_conjecture
