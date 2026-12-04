import OMAReductions.R_arxiv_2203_16658_R1
import Mathlib

/-!
# Step arxiv-2203.16658.R1.H1: three-element sets avoiding zero are sequenceable

Write S = {x, y, z}. An ordering [a, b, c] works as soon as a + b and b + c are nonzero, and a
middle element with this property always exists: two different elements cannot both be the
negative of the same element.
-/

namespace OMA.Arxiv220316658Step

theorem seq3 {G : Type} [AddCommGroup G] (a b c : G) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a + b ≠ 0) (hbc : b + c ≠ 0) :
    ∀ i j : ℕ, i < j → j ≤ [a, b, c].length →
      ([a, b, c].take i).sum = ([a, b, c].take j).sum → i = 0 ∧ j = [a, b, c].length := by
  intro i j hij hj h
  simp only [List.length_cons, List.length_nil] at hj ⊢
  interval_cases j <;> interval_cases i <;>
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero] at h <;>
    first
    | exact ⟨rfl, rfl⟩
    | exact absurd h.symm ha
    | exact absurd h.symm hab
    | exact absurd (by simpa using h) hb
    | exact absurd (by simpa using h) hbc
    | exact absurd (by simpa using h) hc

end OMA.Arxiv220316658Step

open OMA.Arxiv220316658Step in
theorem OMA.solution : OMA.R_arxiv_2203_16658_R1.H1 := by
  intro G _ S h0 h3
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h0
  obtain ⟨hx, hy, hz⟩ := h0
  have hx' : x ≠ 0 := fun h => hx h.symm
  have hy' : y ≠ 0 := fun h => hy h.symm
  have hz' : z ≠ 0 := fun h => hz h.symm
  by_cases h1 : x + y = 0
  · have hxz' : x + z ≠ 0 := fun h => hyz (by rw [eq_neg_of_add_eq_zero_right h1,
      eq_neg_of_add_eq_zero_right h])
    have hzy : z + y ≠ 0 := fun h => hxz (by rw [eq_neg_of_add_eq_zero_left h1,
      eq_neg_of_add_eq_zero_left h])
    refine ⟨[x, z, y], ?_, ?_, seq3 x z y hx' hz' hy' hxz' hzy⟩
    · simp [hxy, hxz, hyz.symm]
    · intro w; simp only [List.mem_cons, List.not_mem_nil, Finset.mem_insert,
        Finset.mem_singleton, or_false]; tauto
  by_cases h2 : y + z = 0
  · have hxz' : x + z ≠ 0 := fun h => hxy (by rw [eq_neg_of_add_eq_zero_left h,
      eq_neg_of_add_eq_zero_left h2])
    have hyx : y + x ≠ 0 := by rwa [add_comm]
    refine ⟨[y, x, z], ?_, ?_, seq3 y x z hy' hx' hz' hyx hxz'⟩
    · simp [hxy, hxz, hyz, hxy.symm]
    · intro w; simp only [List.mem_cons, List.not_mem_nil, Finset.mem_insert,
        Finset.mem_singleton, or_false]; tauto
  · refine ⟨[x, y, z], ?_, ?_, seq3 x y z hx' hy' hz' h1 h2⟩
    · simp [hxy, hxz, hyz]
    · intro w; simp only [List.mem_cons, List.not_mem_nil, Finset.mem_insert,
        Finset.mem_singleton, or_false]
