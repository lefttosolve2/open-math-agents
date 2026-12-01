import OMAReductions.R_oeis_a336744_R1
open OMA.S_oeis_a336744

private theorem digitStep (b n : ℕ) (hb : 1 < b) (hn : 0 < n) :
    Ssq b n = (n % b)^2 + Ssq b (n/b) := by
  simp only [Ssq, Nat.digits_def' hb hn, List.map_cons, List.sum_cons]

private theorem digitEst (b : ℕ) (hb : b = 2 ∨ b = 4) (n : ℕ) : Ssq b n ≤ n+6 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 18
    · rcases hb with rfl | rfl <;> interval_cases n <;> decide
    · have hb' : 1 < b := by rcases hb with rfl | rfl <;> decide
      have hq := ih (n/b) (Nat.div_lt_self (by omega) hb')
      have hd : (n%b)^2 ≤ 9 := by
        have := Nat.mod_lt n (by omega : 0 < b)
        have h : n%b < 4 := by rcases hb with rfl | rfl <;> omega
        interval_cases (n%b) <;> decide
      rw [digitStep b n hb' (by omega)]
      rcases hb with rfl | rfl <;> omega

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a336744_R1.H1 := by
  intro b hb
  have hb' : 1 < b := by rcases hb with rfl | rfl <;> decide
  refine ⟨by rcases hb with rfl | rfl <;> decide, ?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hsm : m < 32
    · refine ⟨8, ?_⟩
      rcases hb with rfl | rfl <;> interval_cases m <;> decide
    · have hq := digitEst b hb (m/b)
      have hd : (m%b)^2 ≤ 9 := by
        have := Nat.mod_lt m (by omega : 0 < b)
        have h : m%b < 4 := by rcases hb with rfl | rfl <;> omega
        interval_cases (m%b) <;> decide
      have hlt : Ssq b m < m := by
        rw [digitStep b m hb' (by omega)]
        rcases hb with rfl | rfl <;> omega
      have hpos (x : ℕ) (hx : x ≠ 0) : 0 < Ssq b x := by
        induction x using Nat.strong_induction_on with
        | h x ih =>
          rw [digitStep b x hb' (by omega)]
          by_cases h : x % b = 0
          · have hxq : x/b ≠ 0 := by
              have := Nat.mod_add_div x b
              simp [h] at this
              intro hq; simp [hq] at this; omega
            have := ih (x/b) (Nat.div_lt_self (by omega) hb') hxq
            omega
          · have hnz := pow_ne_zero 2 h
            omega
      obtain ⟨t,ht⟩ := ih (Ssq b m) hlt (hpos m (by omega))
      exact ⟨t+1, by rw [Function.iterate_succ_apply,ht]⟩
