import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R2

-- Step Erdos373.erdos_373.variants.suranyi.R2.H2: hypothesis H2 of reduction Erdos373.erdos_373.variants.suranyi.R2
-- Credit: @markgoho
-- Finite check: for n < 202, k < 8, b < 9 the only solution of n(n-1)...(n-k+1) = b! with
-- 2 <= k < b <= n - k is 10 * 9 * 8 = 6!.

theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_suranyi_R2.H2 := by
  unfold OMA.R_Erdos373_erdos_373_variants_suranyi_R2.H2
  decide +kernel
