import OMAStatements.S_mse_1558028
import Mathlib.Data.Fintype.Pi

namespace OMA.P_mse_1558028
open OMA.S_mse_1558028

theorem face {H G : Type u} [Group H] [Group G] (f : H →* G) {n : ℕ} (k : Fin (n + 2))
    (x : BarSimplex H (n + 1)) : barMap f (barFace k x) = barFace k (barMap f x) := by
  funext i
  simp only [barMap, barFace]
  split_ifs <;> simp

theorem degen {H G : Type u} [Group H] [Group G] (f : H →* G) {n : ℕ} (k : Fin (n + 1))
    (x : BarSimplex H n) : barMap f (barDegen k x) = barDegen k (barMap f x) := by
  funext i
  simp only [barMap, barDegen]
  split_ifs <;> simp

theorem p3 : ∃ μ₀ μ₁ : Bool → Bool → Bool,
      IsZ2Cocycle2 μ₀ ∧ IsZ2Cocycle2 μ₁ ∧ ¬ Cohomologous2 μ₀ μ₁ := by
  refine ⟨fun _ _ => false, fun a b => a && b, ?_, ?_, ?_⟩
  · unfold IsZ2Cocycle2 z2Add; decide
  · unfold IsZ2Cocycle2 z2Add; decide
  · unfold Cohomologous2 z2Add; decide

theorem p4 : ∃ ω : Bool → Bool → Bool → Bool,
      IsZ2Cocycle3 ω ∧ ¬ IsZ2Coboundary3 ω := by
  refine ⟨fun a b c => a && b && c, ?_, ?_⟩
  · unfold IsZ2Cocycle3 z2Add; decide
  · unfold IsZ2Coboundary3 z2Add; decide +kernel

end OMA.P_mse_1558028

open OMA.S_mse_1558028 OMA.P_mse_1558028 in
/-- Homomorphisms commute with bar faces/degeneracies by splitting cases; the cohomology claims are finite checks. -/
theorem OMA.solution : type_of% @OMA.S_mse_1558028.main := by
  refine ⟨fun H G _ _ f n => ⟨fun k x => face f k x, fun k x => degen f k x⟩,
    fun H G _ _ f hf => ⟨MonoidHom.mk' f hf, fun _ => rfl, fun n k x => face _ k x⟩, p3, p4⟩
