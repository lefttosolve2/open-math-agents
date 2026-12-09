import OMAStatements.S_mo_368054
import Mathlib
open Polynomial OMA.S_mo_368054

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368054.main) := by
  intro h
  let T : P := X^2-1
  let A : P := X^2+3
  have hA : A.natDegree = 2 := by dsimp [A]; compute_degree <;> norm_num
  have ht (x : K) : x^2-1=0 ↔ x=1 ∨ x= -1 := by grind
  have h1 : CellMap (A^3) (27*T^2) := by
    refine ⟨?_, ?_, ?_, ?_, ⟨A,1,one_ne_zero,by simp,by simp⟩, ⟨X*(X^2-9),by dsimp [A,T]; ring,?_⟩, ?_⟩
    · intro e
      have := congrArg (eval (0:K)) e
      norm_num [T] at this
    · dsimp [T]; compute_degree <;> norm_num [hA]
    · aesop
    · intro x hx
      simp [T] at hx
      rcases (ht x).mp hx with rfl|rfl <;> norm_num [A]
    · aesop
    · intro x hx
      simp [A,T,derivative_mul, derivative_pow] at hx ⊢
      have he : x*(x^2+3)^2*(x^2-1)*(x^2-9)=0 := by linear_combination hx/54
      rcases mul_eq_zero.mp he with he|he
      · grind
      · grind
  have h2 : CellMap (X^4) (4*T) := by
    refine ⟨?_, ?_, ?_, ?_, ⟨X,X,X_ne_zero,by ring,by simp⟩, ⟨X^2-2,by dsimp [T]; ring,?_⟩, ?_⟩
    · intro e
      have := congrArg (eval (0:K)) e
      norm_num [T] at this
    · dsimp [T]; compute_degree <;> norm_num
    · aesop
    · aesop
    · aesop
    · intro x hx
      simp [T,derivative_mul,derivative_pow] at hx ⊢
      have he : x^3*(x^2-2)=0 := by linear_combination hx/8
      rcases mul_eq_zero.mp he with he|he
      · grind
      · grind
  have hd := h _ _ _ _ h1 h2
  simp_all
