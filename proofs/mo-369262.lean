import OMAStatements.S_mo_369262
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369262.main := by
  intro f x
  have hd : ∀ t : ℝ, deriv f t = 4 * t := by
    intro t
    have h : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (2 * (((2 : ℕ) : ℝ) * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul 2
    have h2 : deriv f t = 2 * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) := h.deriv
    rw [h2]
    have h1 : (2 - 1 : ℕ) = 1 := rfl
    rw [h1, pow_one]
    push_cast
    ring
  have key : ∀ n : ℕ, (n : ℝ) + 1 ≤ 3 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      rw [pow_succ]
      linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    show 2 * (0 : ℝ) ^ 2 ≤ 2 * y ^ 2
    nlinarith [sq_nonneg y]
  · show (-3 : ℝ) ^ 0 = 1
    norm_num
  · intro n
    rw [hd]
    show (-3 : ℝ) ^ (n + 1) = (-3) ^ n - 4 * (-3) ^ n
    rw [pow_succ]
    ring
  · intro C hC
    obtain ⟨n, hn⟩ : ∃ n : ℕ, C ^ 2 ≤ (n : ℝ) := ⟨⌈C ^ 2⌉₊, Nat.le_ceil _⟩
    refine ⟨n, ?_⟩
    have habs : |x n| = 3 ^ n := by
      show |(-3 : ℝ) ^ n| = 3 ^ n
      rw [abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [habs]
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hs : C < Real.sqrt ((n : ℝ) + 1) := by
      apply Real.lt_sqrt_of_sq_lt
      linarith
    have hsp : 0 < Real.sqrt ((n : ℝ) + 1) := lt_trans hC hs
    have hss : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
      Real.mul_self_sqrt hpos
    calc C * Real.sqrt ((n : ℝ) + 1)
        < Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) :=
          mul_lt_mul_of_pos_right hs hsp
      _ = (n : ℝ) + 1 := hss
      _ ≤ 3 ^ n := key n
