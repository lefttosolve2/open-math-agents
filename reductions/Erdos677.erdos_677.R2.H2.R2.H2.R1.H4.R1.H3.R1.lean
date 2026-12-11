import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1
-- Author: Ethan Cheung (@Ethan-prog-netizen)

-- Reduction Erdos677.erdos_677.R2.H2.R2.H2.R1.H4.R1.H3.R1 of step Erdos677.erdos_677.R2.H2.R2.H2.R1.H4.R1.H3
-- Splits the supercubic strip (k^2 (log_2 k)^2 <= 50 * m, m^10 <= k^31) at k = 2^1048576:
--   H1: 2^4096 <= k < 2^1048576
--   H2: 2^1048576 <= k [closed by CubicClosure wall2_supercubic_closure]

namespace OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1_H3_R1

/-- Supercubic strip transition band `2 ^ 4096 <= k < 2 ^ 1048576`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 2 ^ 4096 ≤ k → k < 2 ^ 1048576 → n + k ≤ m →
    k ^ 2 * (Nat.log 2 k) ^ 2 ≤ 50 * m → m ^ 10 ≤ k ^ 31 →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Supercubic strip asymptotic closure `2 ^ 1048576 <= k` (closed by van der Corput AB + Weil). -/
def H2 : Prop :=
  ∀ m n k : ℕ, 2 ^ 1048576 ≤ k → n + k ≤ m →
    k ^ 2 * (Nat.log 2 k) ^ 2 ≤ 50 * m → m ^ 10 ≤ k ^ 31 →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1.H3 := by
  intro h1 h2 m n k hk4096 hsep hlo hhi
  by_cases hkcub : k < 2 ^ 1048576
  · exact h1 m n k hk4096 hkcub hsep hlo hhi
  · exact h2 m n k (Nat.le_of_not_lt hkcub) hsep hlo hhi

end OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1_H3_R1
