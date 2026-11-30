import Mathlib

/-!
# Local density and ultrabornological completion

https://mathoverflow.net/questions/505943

Local density is the sufficient condition given in the answer. Each ambient
point can be approximated by a sequence in the subspace in the gauge of a
single closed bounded disk. A Banach disk is expressed by the Cauchy
criterion in its closed unit ball: its scaled copies are precisely the
closed balls at zero for the gauge on its span.
-/

open Bornology Filter Set
open scoped Pointwise Topology

namespace OMA.S_mo_505943

variable (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [TopologicalSpace E]

structure Disk (B : Set E) : Prop where
  nonempty : B.Nonempty
  closed : IsClosed B
  balanced : Balanced 𝕜 B
  convex : Convex ℝ B
  bounded : IsVonNBounded 𝕜 B

structure BanachDisk (B : Set E) : Prop where
  disk : Disk 𝕜 E B
  complete : ∀ u : ℕ → E, (∀ n, u n ∈ B) →
    (∀ c : 𝕜, c ≠ 0 → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, u m - u n ∈ c • B) →
    ∃ x ∈ B, ∀ c : 𝕜, c ≠ 0 → ∀ᶠ n in atTop, u n - x ∈ c • B

def Bornological : Prop :=
  ∀ U : Set E, Balanced 𝕜 U → Convex ℝ U →
    (∀ B : Set E, IsVonNBounded 𝕜 B → Absorbs 𝕜 U B) → U ∈ 𝓝 0

def Ultrabornological : Prop :=
  ∀ U : Set E, Balanced 𝕜 U → Convex ℝ U →
    (∀ B : Set E, BanachDisk 𝕜 E B → Absorbs 𝕜 U B) → U ∈ 𝓝 0

variable [IsScalarTower ℝ 𝕜 E]

def LocallyDense (F : Submodule 𝕜 E) : Prop :=
  ∀ x : E, ∃ B : Set E, Disk 𝕜 E B ∧ ∃ u : ℕ → F, ∃ c : ℕ → 𝕜,
    Tendsto c atTop (𝓝 0) ∧ ∀ n, x - (u n : E) ∈ c n • B

theorem main :
    ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
      [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
      [ContinuousSMul 𝕜 E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [CompleteSpace E]
      (F : Submodule 𝕜 E), F ≠ ⊤ → Dense (F : Set E) →
      (¬ ∃ U ∈ 𝓝 (0 : F), IsVonNBounded 𝕜 U) →
      Ultrabornological 𝕜 F → LocallyDense 𝕜 E F → Ultrabornological 𝕜 E := by
  sorry

end OMA.S_mo_505943
