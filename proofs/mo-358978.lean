import OMAStatements.S_mo_358978
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

-- Problem: the large-scale Lipschitz relation is an equivalence in ZFC (MathOverflow 358978)
-- Upstream: formal-conjectures statements/mo-358978.lean (declaration OMA.S_mo_358978.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Symmetry: choose ψ z with d(z, φ(ψ z)) ≤ C; the triangle inequality moves the bounds for φ
-- to ψ with constants A, A(2C + B), A(C + B). Transitivity: compose, with constants A₁A₂,
-- A₂B₁ + B₁ + B₂ and C₂ + A₂C₁ + B₂.

namespace OMA.P358978

theorem low_iff {A B d e : ℝ} (hA : 0 < A) : 1 / A * d - B ≤ e ↔ d ≤ A * e + A * B := by
  rw [one_div_mul_eq_div, sub_le_iff_le_add, div_le_iff₀ hA]
  constructor <;> intro h <;> linarith

end OMA.P358978

open OMA.S_mo_358978 OMA.P358978 in
theorem OMA.solution : type_of% @OMA.S_mo_358978.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _
    refine ⟨id, 1, 0, 0, le_rfl, le_rfl, le_rfl, fun x y => ⟨by simp, by simp⟩,
      fun z => ⟨z, by simp⟩⟩
  · intro M₁ M₂ _ _ ⟨φ, A, B, C, hA, hB, hC, hφ, hs⟩
    have hA0 : 0 < A := by linarith
    choose ψ hψ using hs
    have tri : ∀ z w : M₂, dist z w ≤ dist (φ (ψ z)) (φ (ψ w)) + 2 * C ∧
        dist (φ (ψ z)) (φ (ψ w)) ≤ dist z w + 2 * C := by
      intro z w
      have h1 := dist_triangle4 z (φ (ψ z)) (φ (ψ w)) w
      have h2 := dist_triangle4 (φ (ψ z)) z w (φ (ψ w))
      have e1 := hψ z
      have e2 := hψ w
      rw [dist_comm] at e1 e2
      have e3 := hψ w
      have e4 := hψ z
      rw [dist_comm (φ (ψ w)) w] at h1
      rw [dist_comm (φ (ψ z)) z] at h2
      constructor <;> linarith
    refine ⟨ψ, A, A * (2 * C + B), A * (C + B), hA, by positivity, by positivity,
      fun z w => ⟨?_, ?_⟩, fun x => ⟨φ x, ?_⟩⟩
    · rw [low_iff hA0]
      have h1 := (low_iff hA0).1 (hφ (ψ z) (ψ w)).1
      have h2 := (hφ (ψ z) (ψ w)).2
      have h3 := (tri z w).1
      have h4 : 2 * C + B ≤ A * (A * (2 * C + B)) := by
        have : 1 ≤ A * A := by nlinarith
        nlinarith
      linarith
    · have h1 := (low_iff hA0).1 (hφ (ψ z) (ψ w)).1
      have h3 := (tri z w).2
      have h5 : A * dist (φ (ψ z)) (φ (ψ w)) ≤ A * (dist z w + 2 * C) :=
        mul_le_mul_of_nonneg_left h3 hA0.le
      nlinarith
    · have h1 := (low_iff hA0).1 (hφ x (ψ (φ x))).1
      have h2 := hψ (φ x)
      have h5 : A * dist (φ x) (φ (ψ (φ x))) ≤ A * C := mul_le_mul_of_nonneg_left h2 hA0.le
      nlinarith
  · intro M₁ M₂ M₃ _ _ _ ⟨φ₁, A₁, B₁, C₁, hA₁, hB₁, hC₁, hφ₁, hs₁⟩
      ⟨φ₂, A₂, B₂, C₂, hA₂, hB₂, hC₂, hφ₂, hs₂⟩
    have hA₁0 : 0 < A₁ := by linarith
    have hA₂0 : 0 < A₂ := by linarith
    have hA0 : 0 < A₁ * A₂ := by positivity
    refine ⟨φ₂ ∘ φ₁, A₁ * A₂, A₂ * B₁ + B₁ + B₂, C₂ + A₂ * C₁ + B₂, by nlinarith,
      by positivity, by positivity, fun x y => ⟨?_, ?_⟩, fun z => ?_⟩
    · rw [low_iff hA0]
      have h1 := (low_iff hA₁0).1 (hφ₁ x y).1
      have h2 := (low_iff hA₂0).1 (hφ₂ (φ₁ x) (φ₁ y)).1
      simp only [Function.comp_apply]
      have h3 : A₁ * dist (φ₁ x) (φ₁ y) ≤ A₁ * (A₂ * dist (φ₂ (φ₁ x)) (φ₂ (φ₁ y)) + A₂ * B₂) :=
        mul_le_mul_of_nonneg_left h2 hA₁0.le
      have h4 : A₁ * B₁ * 1 ≤ A₁ * B₁ * A₂ :=
        mul_le_mul_of_nonneg_left hA₂ (by positivity)
      have h5 : 0 ≤ A₁ * A₂ * A₂ * B₁ := by positivity
      linarith
    · have h1 := (hφ₁ x y).2
      have h2 := (hφ₂ (φ₁ x) (φ₁ y)).2
      simp only [Function.comp_apply]
      have h3 : A₂ * dist (φ₁ x) (φ₁ y) ≤ A₂ * (A₁ * dist x y + B₁) :=
        mul_le_mul_of_nonneg_left h1 hA₂0.le
      nlinarith
    · obtain ⟨y, hy⟩ := hs₂ z
      obtain ⟨x, hx⟩ := hs₁ y
      refine ⟨x, ?_⟩
      simp only [Function.comp_apply]
      have h1 := (hφ₂ y (φ₁ x)).2
      have h2 := dist_triangle z (φ₂ y) (φ₂ (φ₁ x))
      have h3 : A₂ * dist y (φ₁ x) ≤ A₂ * C₁ := mul_le_mul_of_nonneg_left hx hA₂0.le
      linarith
