import OMAStatements.S_mo_335396
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_335396.main := by
  classical
  intro n ε he q R W D
  have hd : ∀ ξ h i j, D ξ h i j = q ξ * h i j := by
    intro ξ h i j
    dsimp [D, R, W, q]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  refine ⟨hd, ⟨?_, ?_⟩, ?_⟩
  · intro hp i
    rcases he i with hi | hi
    · exact hi
    let ξ : Fin n → ℝ := fun k => if k = i then 1 else 0
    let h' : Fin n → Fin n → ℝ := fun a b => ξ a * ξ b
    have hx : ξ ≠ 0 := by
      intro e
      have e' := congrFun e i
      norm_num [ξ] at e'
    have hh : h' ≠ 0 := by
      intro e
      have e' := congrFun (congrFun e i) i
      norm_num [h', ξ] at e'
    have hq : q ξ = -1 := by
      simp [q, ξ, hi, apply_ite]
    have H := hp ξ hx h' (fun a b => mul_comm _ _) hh
    simp only [hd, hq] at H
    have H' : (∑ a, ∑ b, h' a b * (-1 * h' a b)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro a _
      apply Finset.sum_nonpos
      intro b _
      nlinarith [sq_nonneg (h' a b)]
    linarith
  · intro hp ξ hx h hs hh
    have posSq (f : Fin n → ℝ) (hf : f ≠ 0) : 0 < ∑ i, f i ^ 2 := by
      obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
        by_contra! H
        exact hf (funext H)
      exact Finset.sum_pos' (fun j _ => sq_nonneg (f j)) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
    have hq : 0 < q ξ := by simpa [q, hp] using posSq ξ hx
    obtain ⟨i, hi⟩ : ∃ i, h i ≠ 0 := by
      by_contra! H
      exact hh (funext H)
    simp only [hd]
    have e : (∑ a, ∑ b, h a b * (q ξ * h a b)) = q ξ * ∑ a, ∑ b, h a b ^ 2 := by
      simp only [Finset.mul_sum]
      congr 1
      ext a
      congr 1
      ext b
      ring
    rw [e]
    exact mul_pos hq (Finset.sum_pos' (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg (h a b))) ⟨i, Finset.mem_univ _, posSq (h i) hi⟩)
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hij : i ≠ j := by
      rintro rfl
      linarith
    let ξ : Fin n → ℝ := fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)
    refine ⟨ξ, ?_, ?_⟩
    · intro e
      have H := congrFun e i
      norm_num [ξ, hij] at H
    · have H (k : Fin n) : ξ k ^ 2 = (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
        by_cases ki : k = i <;> by_cases kj : k = j <;> simp_all [ξ]
      change (∑ k, ε k * ξ k ^ 2) = 0
      simp only [H, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
      simp [hi, hj]
