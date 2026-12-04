import OMAStatements.S_mo_267503
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_267503.main := by
  refine ⟨?_, ?_⟩
  · have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have h2 := (summable_nat_add_iff 1).mpr h
    refine h2.congr ?_
    intro n
    push_cast
    rw [one_div_pow]
  · intro h
    have ht := h.tendsto_atTop_zero
    have hev := ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have h1 := hN (N + 1) (by omega)
    have hpos : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
    have hge : (1:ℝ)/2 ≤ ((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have h3 : (1:ℝ)/4 ≤ (((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) + 1))^2 := by
      nlinarith
    linarith
