import Mathlib

/-!
# Can Z/2 x Z/2 act freely on an infinite dimensional sphere?

Source: https://mathoverflow.net/questions/208110 (Jens Reinhold, 1 June 2015)
Credit: @sobrien032

Question. “But can it act freely on $S^{\infty}$?”
Here “it” is $\mathbb Z/2 \times \mathbb Z/2$, and the question specifies that
$S^{\infty}$ is the colimit of the finite-dimensional spheres with the weak topology.

`main` states the affirmative answer.

Conventions:
* A point of `SphereInf` is a real sequence with finite support whose squares sum to one.
  The stage with coordinates indexed by `0, …, n` is the ordinary real sphere `Sⁿ`.
  Its topology is inherited from the coordinate product, and successive inclusions append zero.
* `DirectUnion` takes the union with the final topology for all stage inclusions.
  A subset is open exactly when its preimage in each finite stage is open.
* `Multiplicative (ZMod 2 × ZMod 2)` writes the additive group of the two factors
  multiplicatively. A topological action of this discrete group is a homomorphism into
  the self-homeomorphisms. Freeness means that every point stabilizer is trivial.
* The finite-dimensional obstruction motivates the question. Contractibility identifies the
  intended infinite sphere. Neither is an additional claim in the question.
-/

namespace OMA.S_mo_208110

/-- The union of a sequence of subsets, to be given the final topology. -/
def DirectUnion {X : Type*} (stages : ℕ → Set X) :=
  {x : X // ∃ n, x ∈ stages n}

/-- The inclusion of one stage into the union. -/
def stageInclusion {X : Type*} (stages : ℕ → Set X) (n : ℕ) :
    stages n → DirectUnion stages :=
  fun x => ⟨x.1, ⟨n, x.2⟩⟩

instance {X : Type*} [TopologicalSpace X] (stages : ℕ → Set X) :
    TopologicalSpace (DirectUnion stages) :=
  ⨆ n, TopologicalSpace.coinduced (stageInclusion stages n) inferInstance

/-- A sequence supported in the first `n` coordinates. -/
def supported (n : ℕ) (x : ℕ → ℝ) : Prop := ∀ i, n ≤ i → x i = 0

/-- The square of the Euclidean norm on a finite-support sequence. -/
noncomputable def squareSum (x : ℕ → ℝ) : ℝ := ∑' i, x i ^ 2

/-- The sequence of coordinate stages with the specified defining property. -/
def sequenceStages (p : (ℕ → ℝ) → Prop) (n : ℕ) : Set (ℕ → ℝ) :=
  {x | supported n x ∧ p x}

/-- The weak-topology colimit of the standard real spheres. -/
abbrev SphereInf := DirectUnion (sequenceStages fun x => squareSum x = 1)

/-- The Klein four group acts freely on the infinite-dimensional sphere. -/
theorem main :
    ∃ ρ : Multiplicative (ZMod 2 × ZMod 2) →* (SphereInf ≃ₜ SphereInf),
      ∀ g x, ρ g x = x → g = 1 := by
  sorry

end OMA.S_mo_208110
