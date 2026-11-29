import OMAStatements.S_oeis_a285022

/-!
Disproof: n = 820 (Sarma 1936). The sum of phi(k) for k = 1..820 is 204376, computed in 17 blocks of
at most 50 terms by kernel evaluation, and 204376 * Pi^2 < 204376 * 3.1416^2 < 3 * 820^2 = 2017200.
-/

namespace OMA.S_oeis_a285022

set_option maxHeartbeats 4000000 in
theorem sumTotient_820 : sumTotient 820 = 204376 := by
  have c0 : ∑ k ∈ Finset.Ico 1 50, Nat.totient k = 754 := by decide +kernel
  have c1 : ∑ k ∈ Finset.Ico 50 100, Nat.totient k = 2250 := by decide +kernel
  have c2 : ∑ k ∈ Finset.Ico 100 150, Nat.totient k = 3814 := by decide +kernel
  have c3 : ∑ k ∈ Finset.Ico 150 200, Nat.totient k = 5334 := by decide +kernel
  have c4 : ∑ k ∈ Finset.Ico 200 250, Nat.totient k = 6772 := by decide +kernel
  have c5 : ∑ k ∈ Finset.Ico 250 300, Nat.totient k = 8394 := by decide +kernel
  have c6 : ∑ k ∈ Finset.Ico 300 350, Nat.totient k = 9892 := by decide +kernel
  have c7 : ∑ k ∈ Finset.Ico 350 400, Nat.totient k = 11308 := by decide +kernel
  have c8 : ∑ k ∈ Finset.Ico 400 450, Nat.totient k = 12996 := by decide +kernel
  have c9 : ∑ k ∈ Finset.Ico 450 500, Nat.totient k = 14402 := by decide +kernel
  have c10 : ∑ k ∈ Finset.Ico 500 550, Nat.totient k = 15906 := by decide +kernel
  have c11 : ∑ k ∈ Finset.Ico 550 600, Nat.totient k = 17518 := by decide +kernel
  have c12 : ∑ k ∈ Finset.Ico 600 650, Nat.totient k = 19022 := by decide +kernel
  have c13 : ∑ k ∈ Finset.Ico 650 700, Nat.totient k = 20416 := by decide +kernel
  have c14 : ∑ k ∈ Finset.Ico 700 750, Nat.totient k = 22040 := by decide +kernel
  have c15 : ∑ k ∈ Finset.Ico 750 800, Nat.totient k = 23612 := by decide +kernel
  have c16 : ∑ k ∈ Finset.Ico 800 821, Nat.totient k = 9946 := by decide +kernel
  have e : Finset.Icc 1 820 = Finset.Ico 1 821 := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  unfold sumTotient
  rw [e]
  rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ 800 by norm_num) (show 800 ≤ 821 by norm_num), ← Finset.sum_Ico_consecutive _ (show 1 ≤ 750 by norm_num) (show 750 ≤ 800 by norm_num), ← Finset.sum_Ico_consecutive _ (show 1 ≤ 700 by norm_num) (show 700 ≤ 750 by norm_num), ← Finset.sum_Ico_consecutive _ (show 1 ≤ 650 by norm_num) (show 650 ≤ 700 by norm_num), ← Finset.sum_Ico_consecutive _ (show 1 ≤ 600 by norm_num) (show 600 ≤ 650 by norm_num), ← Finset.sum_Ico_consecutive _ (show 1 ≤ 550 by norm_num) (show 550 ≤ 600 by norm_num), ← Finset.sum_Ico_consecutive _ (show 1 ≤ 500 by norm_num) (show 500 ≤ 550 by norm_num), ← Finset.sum_Ico_consecutive _ (show 1 ≤ 450 by norm_num) (show 450 ≤ 500 by norm_num), ← Finset.sum_Ico_consecutive _ (show 1 ≤ 400 by norm_num) (show 400 ≤ 450 by norm_num), ← Finset.sum_Ico_consecutive _ (show 1 ≤ 350 by norm_num) (show 350 ≤ 400 by norm_num), ← Finset.sum_Ico_consecutive _ (show 1 ≤ 300 by norm_num) (show 300 ≤ 350 by norm_num), ← Finset.sum_Ico_consecutive _ (show 1 ≤ 250 by norm_num) (show 250 ≤ 300 by norm_num), ← Finset.sum_Ico_consecutive _ (show 1 ≤ 200 by norm_num) (show 200 ≤ 250 by norm_num), ← Finset.sum_Ico_consecutive _ (show 1 ≤ 150 by norm_num) (show 150 ≤ 200 by norm_num), ← Finset.sum_Ico_consecutive _ (show 1 ≤ 100 by norm_num) (show 100 ≤ 150 by norm_num), ← Finset.sum_Ico_consecutive _ (show 1 ≤ 50 by norm_num) (show 50 ≤ 100 by norm_num)]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16]

end OMA.S_oeis_a285022

open OMA.S_oeis_a285022 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285022.main) := by
  intro h
  have h820 := h 820 (by norm_num)
  rw [sumTotient_820] at h820
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpos := Real.pi_pos
  have hsq : Real.pi ^ 2 < 3.1416 ^ 2 := pow_lt_pow_left₀ hpi hpos.le (by norm_num)
  rw [gt_iff_lt, div_lt_iff₀ (by positivity)] at h820
  norm_num at h820 hsq
  linarith
