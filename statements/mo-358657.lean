import Mathlib

/-!
# Hypothesis: An injection from polygons into SO(2) x S_n

Source: https://mathoverflow.net/questions/358657
Credit: @thechendev-tech

Let `P_n` be the set of non-self-intersecting planar `n`-gons whose vertices have pairwise
distinct `x`-coordinates, represented as ordered tuples `P : Fin n → ℝ × ℝ`. For any
`P` with pairwise distinct `x`-coordinates, let `σ(P) ∈ S_n` be the permutation ordering
the vertices by ascending `x`-coordinate. Under rotation `τ ∈ SO(2)`, `τ(P)` has pairwise
distinct `x`-coordinates except at finitely many critical rotations `τ_j`. At each such
`τ_j`, for sufficiently small `δ > 0`, define the transition permutation
`σ_j := σ((τ_j + δ)(P)) * σ((τ_j - δ)(P))⁻¹`, and form the representation
`R(P) := {(τ_j, σ_j)} ⊂ SO(2) × S_n`.

The MathOverflow post asks whether `R` is injective on `P_n` modulo polygon similarity
(translation, rotation, reflection, positive scaling, and dihedral relabeling of the
boundary cycle). We state the conjectured affirmative direction in `main`; a refutation
is a proof of `¬ main`.
-/

namespace OMA.S_mo_358657

/-- Next vertex index along the cyclic boundary of an `n`-gon. -/
def nextIdx {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

/-- Previous vertex index along the cyclic boundary of an `n`-gon. -/
def prevIdx {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

/-- Signed twice-area determinant of the triangle `(a, b, c)`. -/
def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Counterclockwise rotation of a planar point by angle `θ ∈ SO(2)`. -/
noncomputable def rot (θ : Real.Angle) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.Angle.cos θ - p.2 * Real.Angle.sin θ,
   p.1 * Real.Angle.sin θ + p.2 * Real.Angle.cos θ)

/-- A strict simple (non-self-intersecting, no three consecutive collinear vertices)
planar `n`-gon with `n ≥ 3`. -/
def IsSimplePolygon {n : ℕ} (P : Fin n → ℝ × ℝ) : Prop :=
  3 ≤ n ∧
  Function.Injective P ∧
  (∀ i : Fin n, orient (P (prevIdx i)) (P i) (P (nextIdx i)) ≠ 0) ∧
  (∀ i j : Fin n, i ≠ j → nextIdx i ≠ j → nextIdx j ≠ i →
    Disjoint (segment ℝ (P i) (P (nextIdx i))) (segment ℝ (P j) (P (nextIdx j))))

/-- The set `P_n`: simple `n`-gons whose vertices have pairwise distinct `x`-coordinates. -/
def InP {n : ℕ} (P : Fin n → ℝ × ℝ) : Prop :=
  IsSimplePolygon P ∧ Function.Injective (fun i => (P i).1)

/-- `σ` is the ascending `x`-order permutation of `P`: `P (σ 0), ..., P (σ (n-1))`
has strictly increasing `x`-coordinates. -/
def IsXOrder {n : ℕ} (P : Fin n → ℝ × ℝ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j → (P (σ i)).1 < (P (σ j)).1

/-- The representation `R(P) ⊂ SO(2) × S_n` consisting of all critical rotations `τ`
(where at least two rotated vertices share an `x`-coordinate) paired with the transition
permutation `σ((τ + δ)(P)) * σ((τ - δ)(P))⁻¹` for all sufficiently small `δ > 0`. -/
def reprSet {n : ℕ} (P : Fin n → ℝ × ℝ) : Set (Real.Angle × Equiv.Perm (Fin n)) :=
  {p | ¬ Function.Injective (fun i => (rot p.1 (P i)).1) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
      ∃ σm σp : Equiv.Perm (Fin n),
        IsXOrder (fun i => rot (p.1 - (δ : Real.Angle)) (P i)) σm ∧
        IsXOrder (fun i => rot (p.1 + (δ : Real.Angle)) (P i)) σp ∧
        p.2 = σp * σm⁻¹}

/-- Two `n`-gons are similar (up to translation, rotation, optional reflection across the
`x`-axis, positive scaling, and cyclic/dihedral relabeling of the polygon boundary). -/
def SimilarPolygons {n : ℕ} (P Q : Fin n → ℝ × ℝ) : Prop :=
  ∃ (c : ℝ) (θ : Real.Angle) (ref : Bool) (t : ℝ × ℝ) (d : Equiv.Perm (Fin n)),
    0 < c ∧
    (∀ i : Fin n, d (nextIdx i) = nextIdx (d i) ∨ d (nextIdx i) = prevIdx (d i)) ∧
    ∀ i : Fin n,
      let p := if ref then ((P i).1, -(P i).2) else P i
      let r := rot θ p
      Q (d i) = (c * r.1 + t.1, c * r.2 + t.2)

/-- Conjecture from MathOverflow 358657: `R` is injective on `P_n` up to polygon similarity. -/
theorem main :
    ∀ (n : ℕ) (P Q : Fin n → ℝ × ℝ),
      InP P → InP Q → reprSet P = reprSet Q → SimilarPolygons P Q := by
  sorry

end OMA.S_mo_358657
