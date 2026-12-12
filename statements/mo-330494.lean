import Mathlib.RepresentationTheory.Character
import Mathlib.Data.Real.Basic

/-!
# An explicit TT spectrum test for every free spherical three-quotient
Source: https://mathoverflow.net/questions/330494
Use the descent criterion at https://mathoverflow.net/a/336576.
Sphere harmonics input: David, Gaberdiel & Gopakumar,
https://arxiv.org/abs/0911.5085 equations (2.16) and (2.17).

Put m=n+2. E n is the real TT mode of degree m upstairs, ρ the
deck action. Lifting identifies the quotient mode with its invariants
since the covering is a local isometry and invariant tensors descend.
Thus the left side in the second assertion is exactly the spectrum
of the quotient, using the given list on S³.

Every element of a free subgroup of O(4) lies in SO(4), since
determinant −1 forces a +1 eigenvalue in even dimension. Lift each
element separately to SU(2)×SU(2) and let x,y be the two fundamental
traces. No homomorphic lift is needed. By the sphere harmonic formula
at spin two, the two highest weight pairs are (n+4,n) and (n,n+4).
The SU(2) characters satisfy the recurrence below by Clebsch-Gordan.
This supplies the single character hypothesis. The summand is
unchanged by negating both traces simultaneously.

We compute the multiplicity and test occurrence using just these
two traces per group element, without constructing invariant tensors.
-/

open Module
namespace OMA.S_mo_330494

noncomputable def χ (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | k+2 => x*χ x (k+1) - χ x k

noncomputable def mult {G : Type} [Fintype G] (x y : G → ℝ) (n : ℕ) :=
  (Nat.card G : ℝ)⁻¹ * ∑ g, (χ (x g) (n+4)*χ (y g) n + χ (x g) n*χ (y g) (n+4))

theorem main : ∀ {G : Type} [Group G] [Fintype G] (E : ℕ → Type)
    [∀ n, AddCommGroup (E n)] [∀ n, Module ℝ (E n)]
    [∀ n, FiniteDimensional ℝ (E n)] (ρ : ∀ n, Representation ℝ G (E n))
    (x y : G → ℝ),
    (∀ n g, (ρ n).character g =
      χ (x g) (n+4)*χ (y g) n + χ (x g) n*χ (y g) (n+4)) →
    (∀ n, mult x y n = (finrank ℝ (ρ n).invariants : ℝ)) ∧
    ∀ lam : ℝ, (∃ n : ℕ, lam = ((n:ℝ)+2)*((n:ℝ)+4)-2 ∧
      ∃ v : E n, v ≠ 0 ∧ ∀ g, ρ n g v = v) ↔
      (∃ n : ℕ, lam = ((n:ℝ)+2)*((n:ℝ)+4)-2 ∧ 0 < mult x y n) := by
  sorry

end OMA.S_mo_330494
