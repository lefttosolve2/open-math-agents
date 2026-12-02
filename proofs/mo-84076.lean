import OMAStatements.S_mo_84076
import Mathlib

open OMA.S_mo_84076 

theorem OMA.solution : type_of% @OMA.S_mo_84076.main := by
  intro n
  have hS : {x : Fin n → ℝ | ∑ i, (x i ^ 2 - x i) ^ 2 = 0} =
      Set.range (fun b : Fin n → Bool => fun i => if b i then (1 : ℝ) else 0) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_range]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
    constructor
    · intro h
      refine ⟨fun i => decide (x i = 1), ?_⟩
      funext i
      have h1 := h i (Finset.mem_univ _)
      have h2 : x i * (x i - 1) = 0 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
        linear_combination this
      by_cases hx : x i = 1
      · simp [hx]
      · have : x i - 1 ≠ 0 := sub_ne_zero.mpr hx
        have h0 : x i = 0 := by
          rcases mul_eq_zero.mp h2 with h | h
          · exact h
          · exact absurd h this
        simp [hx, h0]
    · rintro ⟨b, rfl⟩ i _
      by_cases hb : b i <;> simp [hb]
  have hinj : Function.Injective (fun b : Fin n → Bool => fun i => if b i then (1 : ℝ) else 0) := by
    intro b1 b2 h
    funext i
    have := congrFun h i
    cases h1 : b1 i <;> cases h2 : b2 i <;> simp_all
  rw [hS, Set.ncard_range_of_injective hinj]
  simp
