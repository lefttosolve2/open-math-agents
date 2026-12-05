import OMAStatements.S_mo_504205

-- Problem: Zeros of the partial sums $\sum_{k=0}^n (-1)^k/(z-k)$
-- Upstream: formal-conjectures statements/mo-504205.lean:0 (declaration OMA.S_mo_504205.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset

/-- alternating sum of 1/(c+i) -/
lemma mo504205_alt (N : ℕ) : ∀ c : ℝ, 0 < c →
    0 < ∑ i ∈ range (N + 1), (-1 : ℝ) ^ i / (c + i) ∧
      ∑ i ∈ range (N + 1), (-1 : ℝ) ^ i / (c + i) ≤ 1 / c := by
  induction N with
  | zero => intro c hc; simp; exact hc
  | succ N ih =>
    intro c hc
    obtain ⟨h1, h2⟩ := ih (c + 1) (by linarith)
    have e : ∑ i ∈ range (N + 1 + 1), (-1 : ℝ) ^ i / (c + i)
        = 1 / c - ∑ i ∈ range (N + 1), (-1 : ℝ) ^ i / (c + 1 + i) := by
      rw [Finset.sum_range_succ']
      simp only [pow_succ, Nat.cast_add, Nat.cast_one, Nat.cast_zero, pow_zero, add_zero]
      rw [sub_eq_neg_add, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [show c + ((i : ℝ) + 1) = c + 1 + i by ring]
      ring
    rw [e]
    have : 1 / (c + 1) < 1 / c := by
      apply one_div_lt_one_div_of_lt hc; linarith
    constructor <;> linarith

lemma mo504205_alt_nonneg (N : ℕ) (c : ℝ) (hc : 0 < c) :
    0 ≤ ∑ i ∈ range N, (-1 : ℝ) ^ i / (c + i) := by
  cases N with
  | zero => simp
  | succ N => exact le_of_lt (mo504205_alt N c hc).1

theorem OMA.solution : type_of% @OMA.S_mo_504205.main := by
  intro n x
  by_cases hx : ∃ m : ℕ, m ≤ n ∧ x = m
  · obtain ⟨m, hm, rfl⟩ := hx
    unfold OMA.S_mo_504205.P
    rw [Finset.sum_eq_single m]
    · apply mul_ne_zero (pow_ne_zero _ (by norm_num))
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      rw [Finset.mem_erase] at hj
      rw [sub_ne_zero]
      exact_mod_cast (Ne.symm hj.1)
    · intro k hk hkm
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (i := m)
      · rw [Finset.mem_erase]
        exact ⟨Ne.symm hkm, Finset.mem_range.2 (by omega)⟩
      · simp
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  · push_neg at hx
    have hne : ∀ k ∈ range (n + 1), x - (k : ℝ) ≠ 0 := fun k hk =>
      sub_ne_zero.2 (hx k (by simp at hk; omega))
    have hQ0 : ∏ j ∈ range (n + 1), (x - (j : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.2 hne
    have hP : OMA.S_mo_504205.P n x = (∏ j ∈ range (n + 1), (x - (j : ℝ))) *
        ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k / (x - k) := by
      unfold OMA.S_mo_504205.P
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [← Finset.mul_prod_erase (range (n + 1)) (fun j : ℕ => x - (j : ℝ)) hk]
      field_simp [hne k hk]
    rw [hP]
    apply mul_ne_zero hQ0
    set L := min ⌈x⌉₊ (n + 1) with hLdef
    have hL : ∀ i : ℕ, i < L → (i : ℝ) < x := by
      intro i hi
      have : i < ⌈x⌉₊ := lt_of_lt_of_le hi (min_le_left _ _)
      exact Nat.lt_ceil.1 this
    have hR : ∀ i : ℕ, L ≤ i → i ≤ n → x < i := by
      intro i hi hin
      have hL' : L = ⌈x⌉₊ := by
        rcases min_choice ⌈x⌉₊ (n + 1) with h | h
        · exact h
        · omega
      have h1 : x ≤ (i : ℝ) := le_trans (Nat.le_ceil x) (by rw [← hL']; exact_mod_cast hi)
      exact lt_of_le_of_ne h1 (hx i hin)
    obtain ⟨R, hRdef⟩ : ∃ R, n + 1 = L + R := ⟨n + 1 - L, by omega⟩
    rw [hRdef, Finset.sum_range_add]
    rcases Nat.eq_zero_or_eq_succ_pred L with h0 | h0
    · -- L = 0
      rw [h0] at hR hRdef ⊢
      obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
      have hx0 : x < 0 := by have := hR 0 le_rfl (Nat.zero_le _); simpa using this
      have := (mo504205_alt R' (-x) (by linarith)).1
      have e : ∑ i ∈ range (R' + 1), (-1 : ℝ) ^ (0 + i) / (x - ((0 + i : ℕ) : ℝ))
          = -∑ i ∈ range (R' + 1), (-1 : ℝ) ^ i / (-x + i) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [zero_add]
        rw [show -x + (i : ℝ) = -(x - i) by ring, div_neg, neg_neg]
      simp only [Finset.range_zero, Finset.sum_empty, zero_add] at e ⊢
      rw [e]
      linarith
    · -- L = L' + 1
      set L' := L.pred
      rw [h0] at hRdef ⊢
      have hA := (mo504205_alt L' (x - L') (by
        have := hL L' (by omega); linarith)).1
      have hB : 0 ≤ ∑ i ∈ range R, (-1 : ℝ) ^ i / ((L' + 1 - x) + i) := by
        rcases Nat.eq_zero_or_pos R with hR0 | hR0
        · rw [hR0]; simp
        · apply mo504205_alt_nonneg
          have := hR (L' + 1) (by omega) (by omega)
          push_cast at this
          linarith
      have e1 : (-1 : ℝ) ^ L' * ∑ i ∈ range (L' + 1), (-1 : ℝ) ^ i / (x - i)
          = ∑ j ∈ range (L' + 1), (-1 : ℝ) ^ j / ((x - L') + j) := by
        rw [← Finset.sum_range_reflect, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        obtain ⟨t, ht⟩ : ∃ t, L' = t + j := ⟨L' - j, by omega⟩
        have : L' + 1 - 1 - j = t := by omega
        rw [this, ht]
        push_cast
        rw [pow_add, show (x - ((t : ℝ) + j)) + j = x - t by ring]
        have : ((-1 : ℝ) ^ t) * (-1) ^ t = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℝ) ^ t * (-1) ^ j * ((-1) ^ t / (x - t))
            = ((-1 : ℝ) ^ t * (-1) ^ t) * ((-1) ^ j / (x - t)) := by ring
          _ = (-1) ^ j / (x - t) := by rw [this, one_mul]
      have e2 : (-1 : ℝ) ^ L' * ∑ i ∈ range R, (-1 : ℝ) ^ (L' + 1 + i) / (x - ((L' + 1 + i : ℕ) : ℝ))
          = ∑ i ∈ range R, (-1 : ℝ) ^ i / ((L' + 1 - x) + i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have : ((-1 : ℝ) ^ L') * (-1) ^ L' = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        push_cast
        rw [pow_add, pow_add]
        calc (-1 : ℝ) ^ L' * ((-1) ^ L' * (-1) ^ 1 * (-1) ^ i / (x - (L' + 1 + i)))
            = ((-1 : ℝ) ^ L' * (-1) ^ L') * ((-1) ^ i / (-(x - (L' + 1 + i)))) := by
              rw [div_neg]; ring
          _ = (-1) ^ i / ((L' + 1 - x) + i) := by rw [this, one_mul]; congr 1; ring
      intro hsum
      have := congrArg (fun s => (-1 : ℝ) ^ L' * s) hsum
      simp only [mul_add, mul_zero] at this
      rw [e1, e2] at this
      linarith
