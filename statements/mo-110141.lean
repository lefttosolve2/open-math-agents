import Mathlib

/-!
# Prescribing the outer circles of a primal-dual circle packing

Source: https://mathoverflow.net/questions/110141
Credit: @treybeathard-jpg

The source takes the existence of a primal-dual circle packing as given. The first
question has a negative answer even for the four-rim wheel and even when radii
may vary. Prescribed radii alone also need not be feasible. In every wheel packing,
the two sums of reciprocal radii over opposite pairs are equal. The second question
has a positive answer for an ordered triangular outer face.

We use the oriented spherical disk model. Write coordinates as (t, x, y, z), with
Lorentz product -tt' + xx' + yy' + zz'. A unit spacelike normal c describes the
disk of future null rays p with B(c,p) ≥ 0. The north ray (1,0,0,1) is the point
at infinity in the plane. A plane disk has this ray strictly outside. Two such
oriented spherical disks have disjoint interiors when their sum is future causal
(or zero for complementary disks). They touch when that sum is future null.
Orthogonal boundaries have Lorentz product zero. Incidence, same-family
disjointness and tangencies, and nonincident primal-dual disjointness are all
retained by an isometry preserving the future cone. The outer dual disk can
be made to contain the north ray strictly, so nonincident primal disks are
bounded. This gives normalization of a supplied finite packing, as opposed to
reproving the packing existence theorem already assumed by the question.
-/

namespace OMA.S_mo_110141

abbrev Space := Fin 4 → ℝ

def B (a b : Space) : ℝ :=
  -(a 0 * b 0) + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

def Future (a : Space) : Prop := 0 ≤ a 0 ∧ B a a ≤ 0

def DiskNormal (a : Space) : Prop := B a a = 1

def Tangent (a b : Space) : Prop := Future (a + b) ∧ B a b = -1 ∧ a + b ≠ 0

def Apart (a b : Space) : Prop := Future (a + b) ∧ B a b < -1

def Orthogonal (a b : Space) : Prop := B a b = 0

def north : Space := ![1, 0, 0, 1]

noncomputable def planeDisk (x y r : ℝ) : Space :=
  ![(x ^ 2 + y ^ 2 - r ^ 2 + 1) / (2 * r), x / r, y / r,
    (x ^ 2 + y ^ 2 - r ^ 2 - 1) / (2 * r)]

def DistanceSq (a b : ℝ × ℝ) : ℝ := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

def centres : Fin 4 → ℝ × ℝ := ![(0, 0), (3, 0), (3, 2), (0, 2)]

def Triple (a b c : Space) : Prop :=
  DiskNormal a ∧ DiskNormal b ∧ DiskNormal c ∧ Tangent a b ∧ Tangent a c ∧ Tangent b c

/-- A spherical primal-dual representation of the four-rim wheel supplies these
relations among the rim, hub, and outer dual disk normals. -/
def WheelRelations (a b c d hub outer : Space) : Prop :=
  DiskNormal a ∧ DiskNormal b ∧ DiskNormal c ∧ DiskNormal d ∧
  DiskNormal hub ∧ DiskNormal outer ∧
  B a b = -1 ∧ B b c = -1 ∧ B c d = -1 ∧ B d a = -1 ∧
  B a c < -1 ∧ B b d < -1 ∧
  B hub a = -1 ∧ B hub b = -1 ∧ B hub c = -1 ∧ B hub d = -1 ∧
  B outer a = 0 ∧ B outer b = 0 ∧ B outer c = 0 ∧ B outer d = 0 ∧
  B hub outer < -1

def IsTransport (T : Space ≃ₗ[ℝ] Space) : Prop :=
  (∀ a b, B (T a) (T b) = B a b) ∧ (∀ a, Future (T a) ↔ Future a)

theorem main :
    (¬ ∃ r : Fin 4 → ℝ, (∀ i, 0 < r i) ∧
      DistanceSq (centres 0) (centres 1) = (r 0 + r 1)^2 ∧
      DistanceSq (centres 1) (centres 2) = (r 1 + r 2)^2 ∧
      DistanceSq (centres 2) (centres 3) = (r 2 + r 3)^2 ∧
      DistanceSq (centres 3) (centres 0) = (r 3 + r 0)^2) ∧
    (∀ (a b c d hub outer : Space), WheelRelations a b c d hub outer →
      B a north + B c north = B b north + B d north) ∧
    (∀ (a b c outer : Space) (x₀ y₀ r₀ x₁ y₁ r₁ x₂ y₂ r₂ : ℝ),
      Triple a b c → DiskNormal outer →
      Orthogonal outer a → Orthogonal outer b → Orthogonal outer c →
      0 < r₀ → 0 < r₁ → 0 < r₂ →
      Triple (planeDisk x₀ y₀ r₀) (planeDisk x₁ y₁ r₁) (planeDisk x₂ y₂ r₂) →
      ∃ T : Space ≃ₗ[ℝ] Space, IsTransport T ∧
        T a = planeDisk x₀ y₀ r₀ ∧ T b = planeDisk x₁ y₁ r₁ ∧
        T c = planeDisk x₂ y₂ r₂ ∧ 0 < B (T outer) north ∧
        ∀ p, DiskNormal p → (Apart p outer ∨ Tangent p outer) →
          ∃ x y r : ℝ, 0 < r ∧ T p = planeDisk x y r) := by
  sorry

end OMA.S_mo_110141
