import OMAStatements.S_mo_504205
import Mathlib
open Finset
private noncomputable def D (n : ℕ) (x : ℝ) := ∑ k ∈ range n, (-1 : ℝ)^k / (x-k)
private lemma splitD (m r : ℕ) (x : ℝ) : D (m+r) x = D m x + (-1)^m * D r (x-m) := by
  unfold D; rw [sum_range_add, mul_sum]; congr 1; apply sum_congr rfl; intro k _; rw [pow_add, Nat.cast_add]; ring_nf
private lemma pair (x : ℝ) (h : 0 < x*(x-1)) : D 2 x < 0 := by
  have h₁ : x ≠ 0 := fun e => by simp [e] at h
  have h₂ : x-1 ≠ 0 := fun e => by simp [e] at h
  have E : D 2 x = -1/(x*(x-1)) := by norm_num [D, sum_range_succ]; field_simp; ring
  rw [E]; exact div_neg_of_neg_of_pos (by norm_num) h
private lemma leftpos (m : ℕ) (x : ℝ) (h : (m:ℝ)<x) : 0 < (-1:ℝ)^m * D (m+1) x := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num at h; simpa [D] using (one_div_pos.mpr h)
  | one => norm_num at h; simpa using pair x (mul_pos (by linarith) (by linarith))
  | more m ih _ =>
    push_cast at h
    have H := ih (by linarith)
    have A := pair (x-(m+1:ℕ)) (mul_pos (by push_cast; linarith) (by push_cast; linarith))
    rw [show m+2+1 = (m+1)+2 by omega, splitD, pow_succ, pow_succ]
    have ht : (-1:ℝ)^m ≠ 0 := pow_ne_zero _ (by norm_num)
    nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht) A]
private lemma rightneg (m : ℕ) (x : ℝ) (h : x<0) : D (m+1) x < 0 := by
  induction m using Nat.twoStepInduction generalizing x with
  | zero => simpa [D] using (one_div_neg.mpr h)
  | one => exact pair x (mul_pos_of_neg_of_neg h (by linarith))
  | more m ih _ =>
    rw [show m+2+1 = 2+(m+1) by omega, splitD]; norm_num; linarith [ih (x-2) (by linarith), pair x (mul_pos_of_neg_of_neg h (by linarith))]
theorem OMA.solution : type_of% @OMA.S_mo_504205.main := by
  intro n x
  unfold OMA.S_mo_504205.P
  by_cases pole : ∃ k ∈ range (n+1), x=(k:ℝ)
  · obtain ⟨k,hk,rfl⟩ := pole
    rw [sum_eq_single k]
    · apply mul_ne_zero (pow_ne_zero _ (by norm_num)); apply prod_ne_zero_iff.mpr; intro j hj; apply sub_ne_zero.mpr; exact_mod_cast (ne_of_mem_erase hj).symm
    · intro b hb h; rw [prod_eq_zero (mem_erase.mpr ⟨h.symm,hk⟩) (sub_self (k:ℝ)), mul_zero]
    · exact fun h => (h hk).elim
  push_neg at pole
  let Q := ∏ j ∈ range (n+1), (x-j)
  have eqn : (∑ k ∈ range (n+1), (-1:ℝ)^k * ∏ j ∈ (range (n+1)).erase k, (x-j)) = D (n+1) x * Q := by
    unfold D; rw [sum_mul]; apply sum_congr rfl; intro k hk
    have H := prod_erase_mul (range (n+1)) (fun j : ℕ => x-j) hk
    change _ = _ * (∏ j ∈ range (n+1), (x-j)); rw [←H]; field_simp [sub_ne_zero.mpr (pole k hk)] <;> ring
  rw [eqn]; apply mul_ne_zero _ (prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr (pole k hk))
  by_cases hn : (n:ℝ)<x
  · exact fun e => by simpa [e] using leftpos n x hn
  by_cases hx : x<0
  · exact ne_of_lt (rightneg n x hx)
  let m := ⌊x⌋₊
  have hm : (m:ℝ) ≤ x := Nat.floor_le (le_of_not_gt hx)
  have hn' : m<n := by
    by_contra! h
    have hnm : (n:ℝ) ≤ m := by exact_mod_cast h
    exact pole n (mem_range.mpr (by omega)) (by linarith)
  have hl := leftpos m x (lt_of_le_of_ne hm (pole m (mem_range.mpr (by omega))).symm)
  have hr := rightneg (n-m-1) (x-(m+1:ℕ)) (by push_cast; have H : x < (m:ℝ)+1 := Nat.lt_floor_add_one x; linarith)
  rw [show n+1 = (m+1)+(n-m-1+1) by omega, splitD, pow_succ]; intro e
  have E := congrArg (fun t : ℝ => (-1:ℝ)^m*t) e
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ((-1:ℝ)^m)) hr.le]