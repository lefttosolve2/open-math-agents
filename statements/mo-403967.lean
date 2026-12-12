import Mathlib

/-!
# Good reduction and a one-dimensional socle in every dimension g ≥ 4

Source: https://mathoverflow.net/questions/403967 (user371522)
Credit: @asternberg

Use the rational p-adic Tate module. We give explicit filtered Frobenius
data in the contravariant good-reduction criterion of Volkov, Theorem 1.2
of https://arxiv.org/abs/2301.05564. Here g=n+1, n≥3. Write

    (X²−X+p)(X^(2n)−p X^n+p^n) =
    (X−a)(X−b)(X^n−c)(X^n−d).

The second line is over ℚ_p. The four blocks have dimensions 1,1,n,n.
The determinant test rules out every proper nonzero invariant subspace
of either large block. Their four slopes are distinct, so submodules
are exactly block selections. Pair the a,c side with its p-twisted dual
b,d by the standard symplectic form. Fil¹ is the graph of a transposition
exchanging the a coordinate with one c coordinate. The other steps are
Fil⁰ = D, Fil² = 0.

The submodule below parametrizes intersections with that graph. Compare
the Hodge and Newton numbers on *all* selections. The equality cases are
exactly 0, a line, a hyperplane and D, nested in that order. In particular
the unique maximal proper admissible subobject has codimension one, giving
a unique simple Tate subrepresentation, of dimension one, by duality.
-/

namespace OMA.S_mo_403967

abbrev Slot (n : ℕ) := Option (Option (Fin (n-1)))

def swap {n : ℕ} : Slot n → Slot n
  | none => some none
  | some none => none
  | some (some k) => some (some k)

structure Blocks where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
deriving DecidableEq

def leftSide {n : ℕ} (S : Blocks) (i : Slot n) := if i.isSome then S.c else S.a
def rightSide {n : ℕ} (S : Blocks) (i : Slot n) := if i.isSome then S.d else S.b

/-- A graph vector (x, x ∘ swap) is supported on the chosen blocks. -/
def inside (K : Type) [Field K] (n : ℕ) (S : Blocks) : Submodule K (Slot n → K) where
  carrier := {x | (∀ i, leftSide S i = false → x i = 0) ∧
    (∀ i, rightSide S i = false → x (swap i) = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hy⟩ ⟨hu,hv⟩
    exact ⟨fun i h => by simp [hx i h, hu i h], fun i h => by simp [hy i h, hv i h]⟩
  smul_mem' := by
    rintro r x ⟨hx,hy⟩
    exact ⟨fun i h => by simp [hx i h], fun i h => by simp [hy i h]⟩

def newton (n : ℕ) (S : Blocks) := S.b.toNat + S.c.toNat + (n-1)*S.d.toNat

def chain (S : Blocks) : Prop :=
  S = ⟨false,false,false,false⟩ ∨ S = ⟨true,false,false,false⟩ ∨
  S = ⟨true,false,true,true⟩ ∨ S = ⟨true,true,true,true⟩

theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 3 ≤ n →
    (∀ z : ℂ, z^2-z+p = 0 ∨ (z^n)^2-p*z^n+(p:ℂ)^n = 0 →
      ‖z‖^2 = (p : ℝ) ∧ z.im ≠ 0) ∧
    (∃ a b c d : ℚ_[p], a+b = 1 ∧ a*b = p ∧ c+d = p ∧ c*d = (p:ℚ_[p])^n ∧
      a.valuation = 0 ∧ b.valuation = 1 ∧ c.valuation = 1 ∧ d.valuation = (n:ℤ)-1 ∧
      ∀ (k : ℕ) (v : ℚ_[p]), k ≤ n → v^n = c^k ∨ v^n = d^k → k = 0 ∨ k = n) ∧
    Fintype.card (Slot n) = n+1 ∧
    (∀ x y : Slot n → ℚ_[p], (∑ i, x i * y (swap i)) = ∑ i, x (swap i) * y i) ∧
    ∀ S : Blocks, Module.finrank ℚ_[p] (inside ℚ_[p] n S) ≤ newton n S ∧
      (Module.finrank ℚ_[p] (inside ℚ_[p] n S) = newton n S ↔ chain S) := by
  sorry

end OMA.S_mo_403967
