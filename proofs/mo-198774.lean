import OMAStatements.S_mo_198774
import Mathlib.Tactic

open OMA.S_mo_198774

private def rotation (c : ZMod 3) : S3 := Equiv.addRight c

private theorem order_three : ∀ σ : S3, σ ^ 3 = 1 ↔ ∃ c, rotation c = σ := by
  decide

private theorem edge_test :
    ∀ (h : S3), h ^ 3 = 1 → h ≠ 1 → ∀ c d : ZMod 3,
      (∃ τ : S3, τ * (rotation c * (rotation d)⁻¹) * τ⁻¹ = h) ↔ c ≠ d := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_198774.main := by
  intro V G
  constructor
  · rintro ⟨color, hcolor⟩
    have hanchor := (order_three (rotation 1)).2 ⟨1, rfl⟩
    have hne : rotation 1 ≠ 1 := by decide
    refine ⟨rotation 1, fun v => rotation (color v), hanchor, hne, ?_, ?_⟩
    · intro v
      exact (order_three _).2 ⟨color v, rfl⟩
    · intro v w h
      exact (edge_test _ hanchor hne _ _).2 (hcolor v w h)
  · rintro ⟨anchor, vertex, hanchor, hne, hv, he⟩
    choose color hcolor using fun v => (order_three (vertex v)).1 (hv v)
    refine ⟨color, fun v w h => (edge_test anchor hanchor hne (color v) (color w)).1 ?_⟩
    simpa only [hcolor] using he v w h
