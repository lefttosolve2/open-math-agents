import OMAStatements.S_mse_630881
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_630881.main := by
  refine ⟨⟨1196, ?_⟩, ?_⟩
  · intro i hi
    set_option exponentiation.threshold 2000 in
    interval_cases i <;> norm_num
  · intro n h
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    have h2 := h 2 (by norm_num)
    have h3 := h 3 (by norm_num)
    have h4 := h 4 (by norm_num)
    norm_num at h0 h1 h2 h3 h4
    rcases Nat.lt_or_ge n 5 with hn | hn
    · interval_cases n <;> norm_num at h4
    · have hd : 32 ∣ 2 ^ n := by
        have := Nat.pow_dvd_pow 2 hn
        norm_num at this
        exact this
      generalize 2 ^ n = X at h0 h1 h2 h3 h4 hd ⊢
      omega
