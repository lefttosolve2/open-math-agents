import OMAStatements.S_mo_191932
import Mathlib

namespace OMA.P_mo_191932
open OMA.S_mo_191932

theorem s1 (a b c : ℤ) : S 1 a b c = a + b + c - 2 * (a + b + c) + 2 * (a + b + c) - (a + b + c) + 0 := by
  unfold S; ring

theorem s1' (a b c : ℤ) : S 1 a b c = 0 := by
  unfold S; ring

theorem s3 (a b c : ℤ) : S 3 a b c = 24 * (a * b * c) := by
  unfold S; ring

theorem s7 (a b c : ℤ) : S 7 a b c = -56 * (a * b * c) * Q a b c := by
  unfold S Q; ring

theorem gen (a b c d e f : ℤ) : S 1 a b c = S 1 d e f ∧
    (a * b * c = d * e * f → Q a b c = Q d e f → S 3 a b c = S 3 d e f ∧ S 7 a b c = S 7 d e f) := by
  refine ⟨by rw [s1', s1'], fun h1 h2 => ⟨by rw [s3, s3, h1], by rw [s7, s7, h1, h2]⟩⟩

end OMA.P_mo_191932

open OMA.S_mo_191932 OMA.P_mo_191932 in
theorem OMA.solution : type_of% @OMA.S_mo_191932.main := by
  refine ⟨gen, ?_⟩
  intro u hu
  have key : ∀ a b c d e f : ℤ, a * b * c = d * e * f → Q a b c = Q d e f →
      a * b * c = d * e * f ∧ Q a b c = Q d e f ∧
        S 1 a b c = S 1 d e f ∧ S 3 a b c = S 3 d e f ∧ S 7 a b c = S 7 d e f := by
    intro a b c d e f h1 h2
    exact ⟨h1, h2, (gen a b c d e f).1, ((gen a b c d e f).2 h1 h2).1, ((gen a b c d e f).2 h1 h2).2⟩
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact key _ _ _ _ _ _ (by norm_num) (by norm_num [Q])
