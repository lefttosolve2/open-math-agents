import OMAReductions.R_OeisA259667_conjecture_2_R1_H1_R2
import Mathlib
/-! `4^81 ≡ 1 (mod 3^5)`, `4^243 ≡ 1 (mod 3^6)`; a `2` in the explicit tail is a ternary digit. -/
lemma OMA.P89A259667.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 3 ^ i → x / 3 ^ i % 3 ∈ Nat.digits 3 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    have e : x / 3 ^ (i + 1) = x / 3 / 3 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ (ih (x / 3) hx)

theorem OMA.solution : OMA.R_OeisA259667_conjecture_2_R1_H1_R2.H1 := by
  intro j hj _ hr
  have hb : 3 ^ 5 ≤ 4 ^ j := (by norm_num : 3 ^ 5 ≤ 4 ^ 4).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨i, hi, h⟩ : ∃ i < 5, 4 ^ j % 243 / 3 ^ i % 3 = 2 := by
    rw [← Nat.div_add_mod j 81, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
    generalize j % 81 = r at hr
    revert r
    decide +kernel
  generalize 4 ^ j = x at h hb
  have e : x / 3 ^ i % 3 = 2 := by interval_cases i <;> norm_num at h ⊢ <;> omega
  exact e ▸ OMA.P89A259667.digit i x (Nat.div_pos ((Nat.pow_le_pow_right (by norm_num) hi.le).trans hb) (by positivity))
