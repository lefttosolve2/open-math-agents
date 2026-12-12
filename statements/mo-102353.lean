import Mathlib

/-!
# A counting law for finite subgroups of SU(N)

Source: https://mathoverflow.net/questions/102353 (Felino)
Credit: @asternberg

Count subgroups up to unitary change of basis at each order m.
This is also special-unitary conjugacy, since a unitary change of basis
can be multiplied by a scalar of modulus one to correct its determinant.

Write N = n+2. We exhibit many distinct cyclic subgroup classes of order m.
For 20N ≤ m we bound the count of nonabelian classes relative to this
cyclic family, uniformly for every list R of abstract types allowed.
R can be taken to consist of one subgroup per abstract isomorphism type.

In particular the penalty per nonabelian type at quadratic order is
at most m³ binom(N,2) (4/5)^n. The second assertion gives the uniform
large-N consequence even with exponentially many types, including
orders throughout the range 20N to N³. The last assertion addresses the author's
follow-up about expansion, uniformly in the choice of generators.
-/

namespace OMA.S_mo_102353
abbrev U (N : ℕ) := Matrix.unitaryGroup (Fin N) ℂ
abbrev Family (N : ℕ) := Finset (Subgroup (U N))

def allowed {N : ℕ} (m : ℕ) (G : Subgroup (U N)) : Prop :=
  Finite G ∧ Nat.card G = m ∧ ∀ g ∈ G, Matrix.det g.val = 1

def same {N : ℕ} (G H : Subgroup (U N)) : Prop :=
  ∃ u : U N, ∀ g : U N, g ∈ G ↔ u*g*u⁻¹ ∈ H

def distinct {N : ℕ} (S : Family N) : Prop :=
  ∀ G ∈ S, ∀ H ∈ S, same G H → G = H

def pool {N : ℕ} (m : ℕ) (R S : Family N) : Prop :=
  distinct S ∧ ∀ G ∈ S,
    allowed m G ∧ ¬ IsMulCommutative G ∧ ∃ H ∈ R, Nonempty (G ≃* H)

def cyclic {N : ℕ} (m : ℕ) (C : Family N) : Prop :=
  distinct C ∧ ∀ G ∈ C, allowed m G ∧ IsCyclic G

/-- The closed out-neighborhood of every set containing at most half of G
has size at least λ times the size of the set. We quantify over all finite
supersets of this neighborhood, equivalently over the neighborhood itself. -/
def expands (G : Type) [Group G] (r : ℕ) (q : ℝ) : Prop :=
  ∃ a : Fin r → G, ∀ B C : Finset G, 2*B.card ≤ Nat.card G →
    B ⊆ C → (∀ i, ∀ x ∈ B, a i*x ∈ C) → q * B.card ≤ (C.card:ℝ)

theorem main :
    (∀ n m : ℕ, 20*(n+2) ≤ m → ∃ C : Family (n+2), cyclic m C ∧
      m.choose n ≤ C.card * m * (n+2).choose 2 ∧
      ∀ R S : Family (n+2), pool m R S →
        S.card ≤ R.card * (3*m/4 + (n+2)).choose (n+2) ∧
        5^n * S.card ≤ 4^n * m^3 * (n+2).choose 2 * R.card * C.card) ∧
    (∀ k : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ, 20*(n+2) ≤ m → m ≤ (n+2)^3 →
      ∃ C : Family (n+2), cyclic m C ∧ C.Nonempty ∧
        ∀ R S : Family (n+2), pool m R S → 8^n * R.card ≤ 9^n →
          k*S.card ≤ C.card) ∧
    ∀ (r : ℕ) (q : ℝ), 1 < q → ∃ m₀ : ℕ, ∀ N m : ℕ, m₀ ≤ m →
      ∀ R S : Family N, distinct S →
      (∀ G ∈ S, allowed m G ∧ expands G r q ∧ ∃ H ∈ R, Nonempty (G ≃* H)) →
      pool m R S := by
  sorry

end OMA.S_mo_102353
