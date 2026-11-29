import OMAStatements.S_mo_445506
import Mathlib

namespace MO445506Aux

theorem p1 : Set.Infinite {q : ℚ × ℚ | 0 < q.1 ∧ q.1 < 1 ∧ 0 < q.2 ∧ q.2 < 1 ∧
      ((q.1 : ℝ) ^ (1 : ℝ) + (q.2 : ℝ) ^ (1 : ℝ) = 1)} := by
  let f : ℕ → ℚ × ℚ := fun n => (1 / ((n : ℚ) + 2), 1 - 1 / ((n : ℚ) + 2))
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro a b h
    have h1 : 1 / ((a : ℚ) + 2) = 1 / ((b : ℚ) + 2) := congrArg Prod.fst h
    have ha : (0 : ℚ) < (a : ℚ) + 2 := by positivity
    have hb : (0 : ℚ) < (b : ℚ) + 2 := by positivity
    rw [div_eq_div_iff ha.ne' hb.ne'] at h1
    exact_mod_cast (by linarith : (a : ℚ) = b)
  · intro n
    have h2 : (0 : ℚ) < (n : ℚ) + 2 := by positivity
    have h3 : 1 / ((n : ℚ) + 2) < 1 := by
      rw [div_lt_one h2]; have : (0 : ℚ) ≤ n := Nat.cast_nonneg n; linarith
    have h4 : 0 < 1 / ((n : ℚ) + 2) := by positivity
    simp only [f, Set.mem_setOf_eq]
    refine ⟨h4, h3, by linarith, by linarith, ?_⟩
    simp only [Real.rpow_one]
    push_cast
    ring

theorem p2 : Set.Infinite {q : ℚ × ℚ | 0 < q.1 ∧ q.1 < 1 ∧ 0 < q.2 ∧ q.2 < 1 ∧
      ((q.1 : ℝ) ^ (2 : ℝ) + (q.2 : ℝ) ^ (2 : ℝ) = 1)} := by
  let f : ℕ → ℚ × ℚ := fun n => (2 * ((n : ℚ) + 2) / (((n : ℚ) + 2) ^ 2 + 1),
    (((n : ℚ) + 2) ^ 2 - 1) / (((n : ℚ) + 2) ^ 2 + 1))
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro a b h
    have h1 : (((a : ℚ) + 2) ^ 2 - 1) / (((a : ℚ) + 2) ^ 2 + 1)
        = (((b : ℚ) + 2) ^ 2 - 1) / (((b : ℚ) + 2) ^ 2 + 1) := congrArg Prod.snd h
    have ha : (0 : ℚ) < ((a : ℚ) + 2) ^ 2 + 1 := by positivity
    have hb : (0 : ℚ) < ((b : ℚ) + 2) ^ 2 + 1 := by positivity
    rw [div_eq_div_iff ha.ne' hb.ne'] at h1
    have h2 : ((a : ℚ) + 2) ^ 2 = ((b : ℚ) + 2) ^ 2 := by nlinarith
    have a0 : (0 : ℚ) ≤ a := Nat.cast_nonneg a
    have b0 : (0 : ℚ) ≤ b := Nat.cast_nonneg b
    have : (a : ℚ) = b := by nlinarith
    exact_mod_cast this
  · intro n
    have n0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    have hd : (0 : ℚ) < ((n : ℚ) + 2) ^ 2 + 1 := by positivity
    simp only [f, Set.mem_setOf_eq]
    refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
    · rw [div_lt_one hd]; nlinarith
    · apply div_pos _ hd; nlinarith
    · rw [div_lt_one hd]; nlinarith
    · rw [Real.rpow_two, Real.rpow_two]
      push_cast
      field_simp
      ring

end MO445506Aux

open OMA.S_mo_445506 in
theorem OMA.solution : type_of% @OMA.S_mo_445506.main := by
  intro p hp
  rcases hp with rfl | rfl
  · exact MO445506Aux.p1
  · exact MO445506Aux.p2
