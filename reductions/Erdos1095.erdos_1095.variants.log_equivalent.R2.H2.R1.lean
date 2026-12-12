import OMAReductions.R_Erdos1095_erdos_1095_variants_log_equivalent_R2

namespace OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R2_H2_R1

/-- Kummer's criterion, restricted to the primes relevant to the least factor. -/
def H1 : Prop :=
  ∀ k d : ℕ, 2 ≤ k → 2 ≤ d →
    (k < ((k + d).choose k).minFac ↔ (∀ p : ℕ, p.Prime → p ≤ k → ∀ j : ℕ,
    k % (p ^ j) + d % (p ^ j) < p ^ j))

/-- Find a simultaneous solution in a short initial interval. -/
def H2 : Prop :=
  ∃ A N : ℕ, ∀ k ≥ N, ∃ d : ℕ, 2 ≤ d ∧ (∀ p : ℕ, p.Prime → p ≤ k → ∀ j : ℕ,
    k % (p ^ j) + d % (p ^ j) < p ^ j) ∧
    (k + d) ^ (Nat.log 2 k + 1) < 2 ^ (A * k)

/-- Cover all sufficiently small shifts by forbidden residue classes. -/
def H3 : Prop :=
  ∃ B M : ℕ, ∀ k ≥ M, ∀ d : ℕ, 2 ≤ d →
    d ^ (B * Nat.log 2 k) < 2 ^ k →
      ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ ∃ j : ℕ,
        p ^ j ≤ k % (p ^ j) + d % (p ^ j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R2.H2 := by
  rintro bridge ⟨A, N, upper⟩ ⟨B, M, lower⟩
  refine ⟨max (A + 1) (2 * B), max 2 (max N M), ?_⟩
  intro k hk
  have hk2 : 2 ≤ k := by omega
  obtain ⟨d, hd, hc, hs⟩ := upper k (by omega)
  let S : Set ℕ := {m | k + 1 < m ∧ k < (m.choose k).minFac}
  have hm : k + d ∈ S := ⟨by omega, (bridge k d hk2 hd).mpr hc⟩
  have hg : Erdos1095.g k ∈ S := Nat.sInf_mem (show S.Nonempty from ⟨_, hm⟩)
  have hle : Erdos1095.g k ≤ k + d := Nat.sInf_le hm
  change k + 1 < Erdos1095.g k ∧ k < ((Erdos1095.g k).choose k).minFac at hg
  let g := Erdos1095.g k
  have hkg : k + 1 < g := hg.1
  have hp : 2 ^ Nat.log 2 g ≤ g := Nat.pow_log_le_self 2 (by omega)
  constructor
  · have hu : Nat.log 2 g * (Nat.log 2 k + 1) < A * k := by
      apply (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
      rw [pow_mul]
      exact lt_of_le_of_lt (Nat.pow_le_pow_left (hp.trans hle) _) hs
    have hl : Nat.log 2 k < k := Nat.log_lt_self 2 (by omega)
    refine le_trans ?_ (Nat.mul_le_mul_right k (le_max_left (A + 1) (2 * B)))
    rw [Nat.add_mul, Nat.add_mul A, one_mul, one_mul]
    change Nat.log 2 g * (Nat.log 2 k + 1) + _ ≤ _
    omega
  · have clear : (∀ p : ℕ, p.Prime → p ≤ k → ∀ j : ℕ,
    k % (p ^ j) + (g - k) % (p ^ j) < p ^ j) := by
      apply (bridge k (g - k) hk2 (by omega)).mp
      rw [Nat.add_sub_of_le (by omega : k ≤ g)]
      exact hg.2
    have bound : 2 ^ k ≤ (g - k) ^ (B * Nat.log 2 k) := by
      by_contra! h
      obtain ⟨p, prime, pk, j, bad⟩ := lower k (by omega) (g - k) (by omega) h
      exact (clear p prime pk j).not_ge bad
    have hpos : 1 ≤ Nat.log 2 g := by
      simpa only [show Nat.log 2 2 = 1 by decide] using (Nat.log_mono_right (b := 2) (show 2 ≤ g by omega))
    have small : g - k ≤ 2 ^ (2 * Nat.log 2 g) := by
      refine (Nat.sub_le g k).trans ((Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) g).le.trans ?_)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have ht := bound.trans (Nat.pow_le_pow_left small (B * Nat.log 2 k))
    rw [← pow_mul, pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))] at ht
    refine ht.trans ?_
    rw [show 2 * Nat.log 2 g * (B * Nat.log 2 k) =
      2 * B * Nat.log 2 g * Nat.log 2 k by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))

end OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R2_H2_R1
