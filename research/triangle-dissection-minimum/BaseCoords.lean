import OMAStatements.S_oeis_a290653

open OMA.S_oeis_a290653
namespace TriLower

/-- Barycentric coordinates relative to the first vertex. -/
theorem mem_triangle {A B C X : Plane} :
    X ∈ convexHull ℝ {A, B, C} ↔ ∃ x y : ℝ,
      0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ X = A + (x • (B-A) + y • (C-A)) := by
  let F : Set Plane := {p | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 ∧
    p = A + (x • (B-A) + y • (C-A))}
  constructor
  · apply convexHull_min (t := F)
    · intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0,0,by norm_num,by norm_num,by norm_num,by simp⟩
      · exact ⟨1,0,by norm_num,by norm_num,by norm_num,by simp⟩
      · exact ⟨0,1,by norm_num,by norm_num,by norm_num,by simp⟩
    · intro p hp q hq s t hs ht hst
      obtain ⟨x,y,hx,hy,hxy,rfl⟩ := hp
      obtain ⟨z,w,hz,hw,hzw,rfl⟩ := hq
      refine ⟨s*x+t*z,s*y+t*w,by positivity,by positivity,?_,?_⟩
      · linarith [mul_le_mul_of_nonneg_left hxy hs, mul_le_mul_of_nonneg_left hzw ht]
      · rw [show t = 1-s by linarith]
        module
  · rintro ⟨x,y,hx,hy,hxy,rfl⟩
    apply mem_convexHull_of_exists_fintype ![1-x-y, x, y] ![A, B, C]
    · intro i
      fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> simp
    · simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.sum_univ_zero, add_zero]
      module

end TriLower
