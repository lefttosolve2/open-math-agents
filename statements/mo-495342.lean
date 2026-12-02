import Mathlib
/-! # Intersections of lattices over a real-valued spherically complete field
https://mathoverflow.net/questions/495342
-/
namespace OMA.S_mo_495342
variable (K : Type) [NormedField K] [IsUltrametricDist K]
def O : Subring K where
  carrier := {a | ‖a‖ ≤ 1}
  one_mem' := by simp
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' ha hb := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  mul_mem' {a b} ha hb := by change ‖a*b‖ ≤ 1; rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
abbrev V := K × K
def Lattice (L : Submodule (O K) (V K)) : Prop := L.FG ∧ Submodule.span K (L : Set (V K)) = ⊤
/-- Nested closed balls meet (spherical completeness of the Robinson field). -/
def Spherical := ∀ S : Set (Set K), (∀ B ∈ S, ∃ c r, 0 ≤ r ∧ B = Metric.closedBall c r) → (∀ B ∈ S, ∀ C ∈ S, B ⊆ C ∨ C ⊆ B) → ∃ c, ∀ B ∈ S, c ∈ B

theorem main : ∀ (K : Type) [NormedField K] [IsUltrametricDist K], Spherical K → (∀ r : ℝ, 0 < r → ∃ a : K, ‖a‖ = r) → ∀ M X : Submodule (O K) (V K), Lattice K M → M ≤ X → (∃ r : ℝ, ∀ p ∈ X, ‖p.1‖ ≤ r ∧ ‖p.2‖ ≤ r) → (sInf {L | Lattice K L ∧ X ≤ L}).FG := by sorry
end OMA.S_mo_495342
