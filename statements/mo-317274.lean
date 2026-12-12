import Mathlib

/-!
# A fixed bad-prime set and unboundedly many isogeny classes in degree two

Source: https://mathoverflow.net/questions/317274 (Stanley Yao Xiao)
Credit: @asternberg

Use S = {2} and the real quadratic field ℚ(√D). In every dimension g≥2
take powers E_a^g of y² = x³ − a² x. We exhibit the following certificate
for arbitrarily many pairwise nonisogenous examples.

* The model for a and a second integral model for b are related by
  (x,y) ↦ (u²x,u³y) over ℚ(√D), since u²a=b. Coprime parameters leave
  a nonsingular integral model at every prime away from 2. The c₄ identity
  gives constant integral j=1728, hence potentially good reduction everywhere.
* In invariant-differential coordinates the real period lattice is
  (P/√a)ℤ^g where P is the common period of E₁. A K-isogeny would induce
  a nonsingular K-matrix carrying the first period lattice into the second.
  We prove that even a nonzero such matrix is impossible.

This uses the real identity component only. The certificate works without
a classification of isogenies or an assumption of trivial endomorphisms.
-/

namespace OMA.S_mo_317274

open Real

def quad (D : ℕ) (x : ℝ) : Prop := ∃ u v : ℚ, x = u + v * √D

def twist (a : ℕ) : WeierstrassCurve ℤ := ⟨0,0,0,-(a:ℤ)^2,0⟩

def model (a : ℕ) : Prop :=
  (twist a).Δ = 64*(a:ℤ)^6 ∧ (twist a).Δ ≠ 0 ∧
  (twist a).c₄^3 = 1728*(twist a).Δ

def preserves {g : ℕ} (P : ℝ) (a b : ℕ) (M : Matrix (Fin g) (Fin g) ℝ) : Prop :=
  ∀ x : Fin g → ℤ, ∃ y : Fin g → ℤ,
    M.mulVec (fun i => P / √a * x i) = fun i => P / √b * y i

theorem main : ∀ N : ℕ, ∃ (D : ℕ) (s : Finset ℕ), 0 < D ∧ Irrational (√D) ∧
    N ≤ s.card ∧
    (∀ a ∈ s, 0 < a ∧ model a ∧
       ∃ b : ℕ, 0 < b ∧ a*b = D ∧ a.Coprime b ∧ model b ∧
         ∃ u : ℝ, quad D u ∧ u ≠ 0 ∧ u^2 * a = b) ∧
    ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      ∀ g : ℕ, ∀ P : ℝ, 0 < P → ∀ M : Matrix (Fin g) (Fin g) ℝ,
        (∀ i j, quad D (M i j)) → preserves P a b M → M = 0 := by
  sorry

end OMA.S_mo_317274
