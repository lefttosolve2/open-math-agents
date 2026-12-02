import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3
import Mathlib

/-!
# Step H2 of `Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R3`

If `p` is prime, `1 ≤ j` and `p ^ j ≤ 2 * (m % p ^ j)`, then `p ∣ m.centralBinom`.

Proof: Kummer's theorem (`Nat.padicValNat_choose'`) writes the `p`-adic valuation of
`(m + m).choose m` as the number of `i` with `p ^ i ≤ m % p ^ i + m % p ^ i`. The hypothesis says
the lowest `j` base-`p` digits of `m`, doubled, reach `p ^ j`: a carry out of position `j`.
So `j` itself is counted, the valuation is at least one, and `p ∣ m.centralBinom`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3.H2 := by
  intro p m j hp hj hdj
  haveI : Fact p.Prime := ⟨hp⟩
  have hplt : 1 < p := hp.one_lt
  have h2m : p ^ j ≤ 2 * m := by
    have hle : m % p ^ j ≤ m := Nat.mod_le m (p ^ j)
    omega
  have hlog : j ≤ Nat.log p (2 * m) := Nat.le_log_of_pow_le hplt h2m
  have hb : Nat.log p (2 * m) < Nat.log p (2 * m) + 1 := Nat.lt_succ_self _
  have hpos : 0 < ((Finset.Ico 1 (Nat.log p (2 * m) + 1)).filter
      (fun i => p ^ i ≤ m % p ^ i + m % p ^ i)).card := by
    refine Finset.card_pos.mpr ⟨j, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hj, by omega⟩, by omega⟩
  have hval : padicValNat p m.centralBinom = ((Finset.Ico 1 (Nat.log p (2 * m) + 1)).filter
      (fun i => p ^ i ≤ m % p ^ i + m % p ^ i)).card := by
    have h := padicValNat_choose' (p := p) (n := m) (k := m)
      (b := Nat.log p (2 * m) + 1) (by simpa [two_mul] using hb)
    simpa [Nat.centralBinom, two_mul] using h
  rw [← hval] at hpos
  by_contra hdvd
  rw [padicValNat.eq_zero_of_not_dvd hdvd] at hpos
  omega
