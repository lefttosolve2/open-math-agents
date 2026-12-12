import OMAStatements.S_mo_400809
import Mathlib

open Set OMA.S_mo_400809

lemma mo400809_diff (t : ℝ) (h₀ : 0 ≤ t) :
    A \ B t = Ioc t 1 ×ˢ Icc 0 1 := by
  ext ⟨x, y⟩
  simp only [A, B, mem_sdiff, mem_prod, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hx0, hx1⟩, hy0, hy1⟩, h⟩
    refine ⟨⟨?_, hx1⟩, hy0, hy1⟩
    by_contra hc
    exact h ⟨⟨hx0, le_of_not_gt hc⟩, hy0, hy1⟩
  · rintro ⟨⟨hx0, hx1⟩, hy0, hy1⟩
    refine ⟨⟨⟨by linarith, hx1⟩, hy0, hy1⟩, ?_⟩
    rintro ⟨⟨_, hxt⟩, _⟩
    linarith

lemma mo400809_frontier (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t < 1) (x y : ℝ)
    (hx : x = t ∨ x = 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (x, y) ∈ frontier (A \ B t) := by
  rw [mo400809_diff t h₀, frontier_prod_eq]
  right
  rw [frontier_Ioc h₁, closure_Icc]
  refine ⟨?_, hy0, hy1⟩
  rcases hx with rfl | rfl <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_400809.main := by
  intro t h₀ h₁
  refine ⟨t, 0, 1 - t, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · exact mo400809_frontier t h₀ h₁ _ _ (Or.inl rfl) le_rfl zero_le_one
  · exact mo400809_frontier t h₀ h₁ _ _ (Or.inr (by ring)) le_rfl zero_le_one
  · exact mo400809_frontier t h₀ h₁ _ _ (Or.inl rfl) (by linarith) (by linarith)
  · exact mo400809_frontier t h₀ h₁ _ _ (Or.inr (by ring)) (by linarith) (by linarith)
  · rintro ⟨⟨_, h⟩, _⟩
    simp only at h
    linarith
