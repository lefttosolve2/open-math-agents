import OMAStatements.S_mo_337832
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NoncommRing

-- Problem: invertibility modulo a finite intersection of ideals (MathOverflow 337832)
-- Credit: @yhay81
-- If a b₁ - 1 ∈ J₁ and a b₂ - 1 ∈ J₂ (and on the other side), then b = b₁ + b₂ - b₁ a b₂ has
-- a b - 1 = -(a b₁ - 1)(a b₂ - 1) and b a - 1 = -(b₁ a - 1)(b₂ a - 1), both in J₁ ∩ J₂.
-- Induction over the finite index set.

open OMA.S_mo_337832 in
theorem OMA.solution : type_of% @OMA.S_mo_337832.main := by
  intro R _ S _ J a
  classical
  have := Fintype.ofFinite S
  constructor
  · rintro ⟨b, hb⟩ k
    exact ⟨b, hb k⟩
  · intro h
    choose c hc using h
    have key : ∀ s : Finset S, ∃ b : R, ∀ k ∈ s, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0, fun k hk => absurd hk (Finset.notMem_empty k)⟩
      | insert j s hj ih =>
        obtain ⟨b₁, hb₁⟩ := ih
        refine ⟨b₁ + c j - b₁ * a * c j, fun k hk => ?_⟩
        have e1 : a * (b₁ + c j - b₁ * a * c j) - 1 = -((a * b₁ - 1) * (a * c j - 1)) := by
          noncomm_ring
        have e2 : (b₁ + c j - b₁ * a * c j) * a - 1 = -((b₁ * a - 1) * (c j * a - 1)) := by
          noncomm_ring
        rw [e1, e2]
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact ⟨(J k).neg_mem ((J k).mul_mem_left _ _ (hc k).1),
            (J k).neg_mem ((J k).mul_mem_left _ _ (hc k).2)⟩
        · exact ⟨(J k).neg_mem ((J k).mul_mem_right _ _ (hb₁ k hk).1),
            (J k).neg_mem ((J k).mul_mem_right _ _ (hb₁ k hk).2)⟩
    obtain ⟨b, hb⟩ := key Finset.univ
    exact ⟨b, fun k => hb k (Finset.mem_univ k)⟩
