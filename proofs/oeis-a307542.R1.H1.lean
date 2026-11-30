import OMAReductions.R_oeis_a307542_R1

-- Step oeis-a307542.R1.H1: 63274 の最小の Goldbach 素数は 293（63274 - 293 = 62981 も素数）で、
-- 62981 < 293^2 = 85849。293 未満の素数 q ではすべて 63274 - q が合成数になる。

open OMA.S_oeis_a307542

theorem OMA.solution : OMA.R_oeis_a307542_R1.H1 := by
  refine ⟨by decide, 293, ⟨⟨by norm_num, by norm_num⟩, fun q hq => ?_⟩, by norm_num⟩
  obtain ⟨hq1, hq2⟩ := hq
  by_contra hlt
  push_neg at hlt
  -- 各 q について「q が素数 → 63274 - q が素数 → False」を数値計算で閉じる
  interval_cases q <;> revert hq1 hq2 <;> norm_num
