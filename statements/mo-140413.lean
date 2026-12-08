import Mathlib

/-!
# Partitioning the Projective Plane

Source: https://mathoverflow.net/questions/140413
Credit: @bufoproover

The projective plane is the set of all lines through the origin in ℝ³.
A set of lines is octahedral if there is a regular octahedron centered at the
origin and a pair of opposite faces such that every line in the set passes
through both closed faces. A set is weakly octahedral if every three-element
subset is octahedral. Equivalently, for any three distinct lines in the set
and any spanning vectors x, y, and z for those lines, the product of the
three pairwise dot products is nonnegative.

If the projective plane is partitioned into four weakly octahedral sets
S₁, S₂, S₃, and S₄, must each set be octahedral? The statement is affirmative.

Each line is represented by its two antipodal unit vectors. A surjective
coloring that agrees on antipodal vectors encodes a partition into four
nonempty sets. The color indices 0 through 3 correspond to S₁ through S₄.
Two unit vectors represent distinct lines exactly when they are neither
equal nor antipodal. Normalizing the spanning vectors does not change the
sign of the dot-product product, and the dot products may be zero.

For each color class separately, the conclusion asks for an orthonormal
basis indexed by 0 through 2. Each unit vector in that class must have either
all nonnegative or all nonpositive coordinates in that basis. These two
closed octants are the directions of the two closed opposite faces; zero
coordinates are allowed.
-/

namespace OMA.S_mo_140413

abbrev Ambient := EuclideanSpace ℝ (Fin 3)

abbrev UnitSphere : Type := Metric.sphere (0 : Ambient) 1

def DifferentLines (x y : UnitSphere) : Prop :=
  x ≠ y ∧ x ≠ -y

theorem main :
    ∀ c : UnitSphere → Fin 4,
      Function.Surjective c →
      (∀ x : UnitSphere, c (-x) = c x) →
      (∀ (i : Fin 4) (x y z : UnitSphere),
        c x = i → c y = i → c z = i →
        DifferentLines x y → DifferentLines x z → DifferentLines y z →
        0 ≤ inner ℝ x.val y.val * inner ℝ x.val z.val * inner ℝ y.val z.val) →
      ∀ i : Fin 4,
        ∃ b : OrthonormalBasis (𝕜 := ℝ) (ι := Fin 3) (E := Ambient),
          ∀ x : UnitSphere, c x = i →
            (∀ j : Fin 3, 0 ≤ b.repr x.val j) ∨
            (∀ j : Fin 3, b.repr x.val j ≤ 0) := by
  sorry

end OMA.S_mo_140413
