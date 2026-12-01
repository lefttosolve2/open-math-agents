import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R2
import Mathlib

/-!
# Step `H1` of the reduction `Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R2`

Kummer's theorem (`padicValNat_choose`): a carry at base-`p` place `j` of `v + v`
(`p ^ j <= 2 * (v % p ^ j)`) makes the `p`-adic valuation of `(2 * v).choose v` positive,
i.e. `p ∣ v.centralBinom`.
-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R2.H1 := by
  intro p v j hp hj h
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Nat.centralBinom_eq_two_mul_choose]
  have hne : (2 * v).choose v ≠ 0 := Nat.choose_ne_zero (by omega)
  rw [dvd_iff_padicValNat_ne_zero hne]
  refine Nat.ne_of_gt ?_
  rw [padicValNat_choose (p := p) (by omega) (b := Nat.log p (2 * v) + 1) (Nat.lt_succ_self _)]
  refine Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, ?_⟩, ?_⟩⟩
  · refine Nat.lt_of_le_of_lt (Nat.le_log_of_pow_le hp.one_lt ?_) (Nat.lt_succ_self _)
    exact Nat.le_trans h (Nat.mul_le_mul_left 2 (Nat.mod_le v (p ^ j)))
  · rw [show 2 * v - v = v by omega]
    omega
