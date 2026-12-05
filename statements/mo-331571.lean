import Mathlib

/-! # Different versions of strong maximum principle?
https://mathoverflow.net/questions/331571
-/
namespace OMA.S_mo_331571
open Set
abbrev X (ι : Type) := ι → ℝ
noncomputable def D {ι : Type} [DecidableEq ι] (i : ι) (u : X ι → ℝ) (x : X ι) :=
  deriv (fun s : ℝ => u (x + s • Pi.single i 1)) 0
noncomputable def L {ι : Type} [Fintype ι] [DecidableEq ι] (a : X ι → ι → ι → ℝ)
    (b : X ι → ι → ℝ) (c u : X ι → ℝ) (x : X ι) :=
  (∑ i, ∑ j, a x i j * D i (D j u) x) + (∑ i, b x i * D i u x) + c x * u x

def Principle (test : ℝ → Prop) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (Ω : Set (X ι)),
  IsOpen Ω → IsConnected Ω → ∀ (a : X ι → ι → ι → ℝ) (b : X ι → ι → ℝ) (c u : X ι → ℝ),
  (∃ k : ℝ, 0 < k ∧ ∀ x ∈ Ω, ∀ ξ : X ι,
    k * (∑ i, (ξ i)^2) ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
  (∀ i j, ContinuousOn (fun x => a x i j) Ω) → (∀ i, ContinuousOn (fun x => b x i) Ω) →
  ContinuousOn c Ω → (∀ x ∈ Ω, c x ≤ 0) → ContDiffOn ℝ 2 u Ω →
  (∀ x ∈ Ω, 0 ≤ L a b c u x) → ∀ p ∈ Ω, test (u p) →
  (∀ x ∈ Ω, u x ≤ u p) → ∀ x ∈ Ω, u x = u p

theorem main : Principle (fun r => 0 < r) → Principle (fun r => 0 ≤ r) := by sorry
end OMA.S_mo_331571
