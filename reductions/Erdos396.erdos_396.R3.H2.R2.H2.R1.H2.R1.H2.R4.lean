import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R4

open Finset

-- Count the multiples of each prime power in the interval from n-k to n.
def H1 : Prop :=
  ∀ n k p : ℕ, k < n → p.Prime →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) =
      ∑ j ∈ Icc 1 (Nat.log p n), (n / p ^ j - (n - (k + 1)) / p ^ j)

-- The witness criterion now uses only quotients and remainders.
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
    ∀ p : ℕ, p.Prime → p ≤ n →
      ∑ j ∈ Icc 1 (Nat.log p n), (n / p ^ j - (n - (k + 1)) / p ^ j) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1.H2 := by
  intro counts witnesses K
  obtain ⟨k, hK, n, hkn, h⟩ := witnesses K
  have bound (p : ℕ) (hp : p.Prime) (hpn : p ≤ n) :=
    (counts n k p hkn hp).le.trans (h p hp hpn)
  refine ⟨k, hK, n, hkn, fun p hp hpk => bound p hp (by omega), ?_⟩
  intro p hp _ hpn i hi
  apply le_trans _ (bound p hp hpn)
  exact single_le_sum (f := fun t => padicValNat p (n - t))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R4
