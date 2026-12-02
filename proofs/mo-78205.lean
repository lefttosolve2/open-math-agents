import OMAStatements.S_mo_78205

open Finset OMA.S_mo_78205

namespace OMA.X_mo_78205

private theorem expand_quad {n : ℕ} (a c x : Fin n → ℝ) (i : Fin n) :
    (∑ j, a j*(axis x i j-c j)^2) =
      a i*x i^2 + 2*(-(a i*c i))*x i + ∑ j, a j*(c j)^2 := by
  calc
    _ = ∑ j, ((if j=i then a i*x i^2 + 2*(-(a i*c i))*x i else 0) + a j*(c j)^2) := by
      apply sum_congr rfl
      intro j _
      by_cases h : j=i
      · subst j
        simp [axis]
        ring
      · simp [axis,h]
    _ = _ := by rw [sum_add_distrib]; simp

end OMA.X_mo_78205

open OMA.X_mo_78205

theorem OMA.solution : type_of% @OMA.S_mo_78205.main := by
  intro n x u hx hu
  constructor
  · rintro ⟨a,c,t,r,hr,ha,h⟩
    let b (j : Fin (n+1)) := -(a j*c j)
    let s := r-∑ j, a j*(c j)^2
    refine ⟨a,b,t,s,ha,fun i => ⟨(h i).1,?_,?_⟩⟩
    · have hh := (h i).2.1
      rw [expand_quad] at hh
      change a i*x i^2 + 2*(-(a i*c i))*x i = r-∑ j, a j*(c j)^2
      linarith
    · intro j
      change a j*axis x i j + -(a j*c j) = t i*u i j
      rw [← sub_eq_add_neg,← mul_sub]
      exact (h i).2.2 j
  · rintro ⟨a,b,t,s,ha,h⟩
    let c (j : Fin (n+1)) := -(b j/a j)
    let r := s+∑ j, a j*(c j)^2
    have hb (j : Fin (n+1)) : -(a j*c j) = b j := by
      dsimp only [c]
      rw [mul_neg,neg_neg,div_eq_mul_inv,mul_left_comm (a j) (b j),
        mul_inv_cancel₀ (ha j).ne',mul_one]
    have hEq (i : Fin (n+1)) : (∑ j, a j*(axis x i j-c j)^2) = r := by
      rw [expand_quad,hb,(h i).2.1]
    have hN (i j : Fin (n+1)) : a j*(axis x i j-c j) = t i*u i j := by
      rw [mul_sub,sub_eq_add_neg,hb]
      exact (h i).2.2 j
    have hr : 0 < r := by
      let i : Fin (n+1) := 0
      have hu₀ : ∃ j, u i j ≠ 0 := by
        by_contra! hzero
        simpa [hzero] using hu i
      obtain ⟨j,hj⟩ := hu₀
      have ht := mul_ne_zero (h i).1.ne' hj
      rw [← hN i j] at ht
      have hp : 0 < a j*(axis x i j-c j)^2 :=
        mul_pos (ha j) (sq_pos_of_ne_zero (right_ne_zero_of_mul ht))
      rw [← hEq i]
      exact hp.trans_le (single_le_sum (f := fun k => a k*(axis x i k-c k)^2)
        (fun j _ => mul_nonneg (ha j).le (sq_nonneg _)) (mem_univ j))
    exact ⟨a,c,t,r,hr,ha,fun i => ⟨(h i).1,hEq i,hN i⟩⟩
