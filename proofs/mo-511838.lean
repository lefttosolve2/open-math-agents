import OMAStatements.S_mo_511838
import Mathlib

set_option maxHeartbeats 2000000 in
theorem key511838 (a b c d e f g h i j k : ℕ) (hN : 13860*a+9240*b+6930*c+5544*d+4620*e+3960*f+3465*g+3080*h+2772*i+2520*j+2310*k < 27720) :
  13860*a+9240*b+6930*c+5544*d+4620*e+3960*f+3465*g+3080*h+2772*i+2520*j+2310*k ≤ 27713 := by
  by_contra hc
  obtain ⟨T, hT⟩ : ∃ T, 13860*a+9240*b+6930*c+5544*d+4620*e+3960*f+3465*g+3080*h+2772*i+2520*j+2310*k = T := ⟨_, rfl⟩
  have h1 : 27714 ≤ T := by omega
  have h2 : T ≤ 27719 := by omega
  have hj : j ≤ 10 := by omega
  have hf : f ≤ 6 := by omega
  interval_cases T
  · have : j = 5 := by omega
    subst this
    have : f = 3 := by omega
    subst this
    omega
  · have : j = 6 := by omega
    subst this
    have : f = 6 := by omega
    subst this
    omega
  · have : j = 7 := by omega
    subst this
    have : f = 2 := by omega
    subst this
    omega
  · have : j = 8 := by omega
    subst this
    have : f = 5 := by omega
    subst this
    omega
  · have : j = 9 := by omega
    subst this
    have : f = 1 := by omega
    subst this
    omega
  · have : j = 10 := by omega
    subst this
    have : f = 4 := by omega
    subst this
    omega

theorem OMA.solution : type_of% @OMA.S_mo_511838.main := by
  have e : ∀ c : ℕ → ℕ, OMA.S_mo_511838.sumOf c 12 = (c 2 : ℚ)/2 + (c 3 : ℚ)/3 + (c 4 : ℚ)/4 + (c 5 : ℚ)/5
      + (c 6 : ℚ)/6 + (c 7 : ℚ)/7 + (c 8 : ℚ)/8 + (c 9 : ℚ)/9 + (c 10 : ℚ)/10 + (c 11 : ℚ)/11 + (c 12 : ℚ)/12 := by
    intro c
    simp [OMA.S_mo_511838.sumOf, Finset.sum_Icc_succ_top]
  refine ⟨?_, ?_⟩
  · rw [e]
    simp [OMA.S_mo_511838.best]
    norm_num
  · intro c hc
    rw [e] at hc ⊢
    have key := key511838 (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) (c 11) (c 12)
    have q1 : ((13860*c 2+9240*c 3+6930*c 4+5544*c 5+4620*c 6+3960*c 7+3465*c 8+3080*c 9+2772*c 10+2520*c 11+2310*c 12 : ℕ) : ℚ) < 27720 := by
      push_cast
      linarith
    have q2 := key (by exact_mod_cast q1)
    have q3 : ((13860*c 2+9240*c 3+6930*c 4+5544*c 5+4620*c 6+3960*c 7+3465*c 8+3080*c 9+2772*c 10+2520*c 11+2310*c 12 : ℕ) : ℚ) ≤ 27713 := by
      exact_mod_cast q2
    push_cast at q3
    linarith
