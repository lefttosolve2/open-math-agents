import OMAReductions.R_Erdos1142_erdos_1142_R2

-- Step Erdos1142.erdos_1142.R2.H1: hypothesis H1 of reduction Erdos1142.erdos_1142.R2
-- Credit: @xiehaifeng717-ui
-- H1 := ∀ L B : ℕ, ∃ n ≥ L, n ≡ 255 [MOD 256] ∧   ∀ p : ℕ, p.Prime → p≠2 → p≤B → p ∣ n

theorem OMA.solution : OMA.R_Erdos1142_erdos_1142_R2.H1 :=
  OMA.R_Erdos1142_erdos_1142_R2.finite_sieve_unbounded

