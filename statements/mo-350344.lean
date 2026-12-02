import Mathlib

/-! MO 350344. Unit-ball surjectivity at all finite stages does not force
density of an arbitrary subset of the mixed inverse limit. The Banach norm
on bounded sequences is the supremum norm; the additional locally convex
topology is induced by the norm of x ↦ (x_i/(i+1))_i. The unit-ball tests
below quantify over arbitrary topological domains. Together with the unique
short linear lift, they express the universal property in the question. -/
namespace OMA.S_mo_350344
open Set Filter Topology BoundedContinuousFunction

abbrev Seq := ℕ →ᵇ ℝ
abbrev Stage (n : ℕ) := Fin n → ℝ

noncomputable def weight : Seq →ₗ[ℝ] Seq where
  toFun x := ofNormedAddCommGroupDiscrete (fun i => x i / ((i:ℝ)+1)) ‖x‖ (by
    intro i
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) (by rw [Real.norm_of_nonneg (show 0 ≤ (i:ℝ)+1 by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) i])).trans (norm_coe_le_norm x i))
  map_add' x y := by ext i; change (x i+y i)/_ = x i/_+y i/_; ring
  map_smul' c x := by ext i; change (c*x i)/_ = c*(x i/_); ring

def segment (n : ℕ) (x : Seq) : Stage n := fun i => x i.val
def restrict {n m : ℕ} (h : n ≤ m) (x : Stage m) : Stage n := fun i => x (Fin.castLE h i)

/-- The locally convex topology is induced by the norm of the injective linear map weight. -/
noncomputable abbrev topo : TopologicalSpace Seq := TopologicalSpace.induced weight inferInstance

def outside : Set Seq := {x | ∃ i : ℕ, (i:ℝ)+1 ≤ |x i|}

theorem main :
    Function.Injective weight ∧ (∀ x, ‖weight x‖ ≤ ‖x‖) ∧
    IsComplete (weight '' {x : Seq | ‖x‖ ≤ 1}) ∧
    (∀ (S : Type) [TopologicalSpace S] (f : S → Seq), (∀ z, ‖f z‖ ≤ 1) →
      (Continuous (fun z => weight (f z)) ↔ ∀ i : ℕ, Continuous (fun z => f z i))) ∧
    (∀ n (x : Seq), ‖segment n x‖ ≤ ‖x‖) ∧
    (∀ (n m : ℕ) (h : n ≤ m) (a : Stage m), ‖restrict h a‖ ≤ ‖a‖) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (p : (n : ℕ) → E →ₗ[ℝ] Stage n), (∀ n x, ‖p n x‖ ≤ ‖x‖) →
      (∀ n m (h : n ≤ m) x, restrict h (p m x) = p n x) →
      ∃! F : E →ₗ[ℝ] Seq, (∀ x, ‖F x‖ ≤ ‖x‖) ∧ ∀ n x, segment n (F x) = p n x) ∧
    (∀ (n m : ℕ) (h : n ≤ m) (a : Stage n), ‖a‖ ≤ 1 →
      ∃ b : Stage m, ‖b‖ ≤ 1 ∧ restrict h b = a) ∧
    (∀ n, segment n '' outside = univ) ∧ (¬@Dense Seq topo outside) ∧
    (∀ x : Seq, ∃ u : ℕ → Seq, (∀ n, u n ∈ outside) ∧ ∀ i, ∀ᶠ n in atTop, u n i = x i) ∧
    (∀ U : Set Seq, (∀ x : Seq, ∃ C : ℝ, ∀ n, segment n x ∈
      closure (segment n '' (U ∩ {y : Seq | ‖y‖ ≤ C}))) → @Dense Seq topo U) := by
  sorry
end OMA.S_mo_350344
