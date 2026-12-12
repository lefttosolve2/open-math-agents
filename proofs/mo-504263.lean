import OMAStatements.S_mo_504263
import Mathlib

open OMA.S_mo_504263
theorem OMA.solution : type_of% @OMA.S_mo_504263.main := by
  have even (n : ℕ) : 2*(n*(n+1)/2) = n*(n+1) := by
    rcases Nat.even_or_odd n with ⟨a,h⟩|⟨a,h⟩
    · rw [h,← two_mul,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    · have he : n+1 = 2*(a+1) := by omega
      rw [he, mul_left_comm n, Nat.mul_div_cancel_left _ (by decide : 0<2)]
  refine ⟨⟨rfl,?_⟩,?_,by intros; omega,?_⟩
  · intro n
    unfold dimForms
    have h := even (n+4)
    have h' := even (n+1)
    have h'' := even n
    change (n+4)*(n+5)/2 + 3*(n*(n+1)/2) = 6+4*((n+1)*(n+2)/2)
    change 2*((n+4)*(n+5)/2) = (n+4)*(n+5) at h
    change 2*((n+1)*(n+2)/2) = (n+1)*(n+2) at h'
    have hr : (n+4)*(n+5) + 3*(n*(n+1)) = 12+4*((n+1)*(n+2)) := by ring
    omega
  · intro A B C _ _ _ u v he ha hc b
    have h : b ∈ u.range := by rw [he]; exact Subsingleton.elim (v b) 0
    obtain ⟨a,rfl⟩ := h
    rw [Subsingleton.elim a 0,map_zero]

  · intro r h he i
    have aux (j : Fin 3) :
        (if r j ≤ 4 then dimForms (4-r j) else 0) = if r j = 4 then 1 else 0 := by
      have := h j
      by_cases hh : r j = 4
      · rw [hh]; decide
      · simp [show ¬ r j ≤ 4 by omega,hh]
    simp_rw [aux] at he
    by_contra hn
    have hlt := Finset.sum_lt_sum (s:=Finset.univ) (f:=fun j => if r j=4 then 1 else 0)
      (g:=fun _ => 1) (by intro j _; split <;> omega)
      ⟨i,Finset.mem_univ _,by simp [hn]⟩
    simp [he] at hlt
