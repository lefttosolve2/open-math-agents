import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2
import Mathlib

/-!
# Step `H1` of the reduction `Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R2`

Kummer's theorem (`padicValNat_choose`): `p ∣ (2 * n).choose n` iff some base-`p`
place carries when adding `n + n`. Since `p ∣ n - i` with `i < p`, the lowest digit of
`n` is `i`; the hypothesis `p ≤ 2 * i` makes place `1` a carry, so `p ∣ n.centralBinom`.
-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2.H1 := by
  intro p n i hp hi hle hpd h2i
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := hpd
  have hn : n = i + p * q := by omega
  have hnp : n % p = i := by rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  rw [Nat.centralBinom_eq_two_mul_choose]
  have hne : (2 * n).choose n ≠ 0 := Nat.choose_ne_zero (by omega)
  rw [dvd_iff_padicValNat_ne_zero hne]
  refine Nat.ne_of_gt ?_
  rw [padicValNat_choose (p := p) (by omega) (b := Nat.log p (2 * n) + 1) (Nat.lt_succ_self _)]
  refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_refl 1, ?_⟩, ?_⟩⟩
  · have h := Nat.log_pos hp.one_lt (show p ≤ 2 * n by omega)
    omega
  · rw [pow_one, show 2 * n - n = n by omega]
    omega
