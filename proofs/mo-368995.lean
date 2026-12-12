import OMAStatements.S_mo_368995
import Mathlib

set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mo_368995.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b c
    rcases a with _|a <;> rcases b with _|b <;> rcases c with _|c <;>
      simp [Nat.add_sub_cancel, show ∀ x y : ℕ, x + 1 + (y + 1) - 1 = x + y + 1 from fun x y => by omega] <;> push_cast <;> ring
  · intro ω h n
    have := h 0 (n+1)
    simp at this
    rcases this with h1 | h1
    · exact absurd h1 (by positivity)
    · exact h1
  · intro ωX ωY h1 h2 _ a b
    have e1 := h1 0 b (a+1) 0
    have e2 := h2 a 0 0 (b+1)
    simp at e1 e2
    constructor
    · rcases e1 with h | h
      · exact absurd h (by positivity)
      · exact h
    · rcases e2 with h | h
      · exact absurd h (by positivity)
      · exact h
  · intro ω hanti hcoc
    refine ⟨fun n => if n = 1 then ω 0 2 / 2 else ω 1 n / ((n:ℚ) - 1), ?_⟩
    intro m n
    have key := hcoc 1 m n
    rw [show 1 + m - 1 = m by omega, show n + 1 - 1 = n by omega] at key
    have a1 := hanti n m
    have a2 := hanti (m + n - 1) 1
    by_cases h0 : m + n = 0
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
      have := hanti 0 0
      simp
      linarith
    by_cases h2 : m + n = 2
    · have : (m = 0 ∧ n = 2) ∨ (m = 1 ∧ n = 1) ∨ (m = 2 ∧ n = 0) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
        ring
      · have := hanti 1 1
        simp
        linarith
      · have := hanti 2 0
        simp
        linarith
    · have hN : m + n - 1 ≠ 1 := by omega
      simp only [hN, if_false]
      have hc : (((m + n - 1 : ℕ) : ℚ)) = (m:ℚ) + n - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc]
      have hne : (m:ℚ) + n - 1 - 1 ≠ 0 := by
        intro h
        have : ((m + n : ℕ) : ℚ) = 2 := by push_cast; linarith
        exact h2 (by exact_mod_cast this)
      rw [mul_div_assoc', eq_div_iff hne]
      rw [a1, a2] at key
      push_cast at key
      linear_combination key
  · intro gv
    have hz : ∀ x y z, (3 ≤ x ∨ 3 ≤ y ∨ 3 ≤ z) → gv x y z = 0 := by
      intro x y z h
      rcases x with _|_|_|x <;> rcases y with _|_|_|y <;> rcases z with _|_|_|z <;>
        first | rfl | omega
    refine ⟨?_, ?_, ?_⟩
    · intro i j k
      by_cases h : i ≤ 2 ∧ j ≤ 2 ∧ k ≤ 2
      · obtain ⟨hi, hj, hk⟩ := h
        interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num [gv]
      · rw [hz i j k (by omega), hz j i k (by omega), hz i k j (by omega)]
        simp
    · intro i j k l
      by_cases h : i ≤ 3 ∧ j ≤ 3 ∧ k ≤ 3 ∧ l ≤ 3
      · obtain ⟨hi, hj, hk, hl⟩ := h
        interval_cases i <;> interval_cases j <;> interval_cases k <;> interval_cases l <;> norm_num [gv]
      · rw [hz (i + j - 1) k l (by omega), hz (i + k - 1) j l (by omega), hz (i + l - 1) j k (by omega),
          hz (j + k - 1) i l (by omega), hz (j + l - 1) i k (by omega), hz (k + l - 1) i j (by omega)]
        simp
    · intro β hβ
      have h11 := hβ 1 1
      have h20 := hβ 2 0
      have : gv 0 1 2 = 1 := rfl
      rw [this]
      norm_num
      rw [h20]
      linarith
  · intro q w hw hs i
    have h1 := Finset.add_sum_erase (Finset.univ) w (Finset.mem_univ i)
    have h2 := Finset.card_nsmul_le_sum (Finset.univ.erase i) w (-1) (fun x _ => hw x)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h2
    have hq : 1 ≤ q := by have := i.2; omega
    simp only [nsmul_eq_mul] at h2
    rw [Nat.cast_sub hq] at h2
    push_cast at h2
    linarith
