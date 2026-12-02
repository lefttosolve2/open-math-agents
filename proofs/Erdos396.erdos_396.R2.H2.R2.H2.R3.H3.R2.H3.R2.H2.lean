import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R2_H3_R2
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R3.H3.R2.H3.R2.H2
-- Credit: @soumynona-dev
--
-- M is invertible modulo p, so the hits of M*(t+1) ≡ i+1 form one residue
-- class. Below T that class is an arithmetic progression of difference p.

open Finset

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R2_H3_R2.H2 := by
  intro p M T i hp hcop hiM
  classical
  have hge : ∀ t, i + 1 ≤ M * (t + 1) := by
    intro t
    have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    omega
  have hiff : ∀ t, p ∣ M * (t + 1) - 1 - i ↔
      ((M * (t + 1) : ℕ) : ZMod p) = ((i + 1 : ℕ) : ZMod p) := by
    intro t
    have heq : M * (t + 1) - 1 - i = M * (t + 1) - (i + 1) := by omega
    rw [heq, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub (hge t), Nat.cast_mul, sub_eq_zero]
  let S := (range T).filter (fun t => p ∣ M * (t + 1) - 1 - i)
  change S.card ≤ T / p + 1
  haveI : Fact p.Prime := ⟨hp⟩
  have hM : ((M : ℕ) : ZMod p) ≠ 0 := by
    intro h
    exact ((hp.coprime_iff_not_dvd).mp hcop) ((ZMod.natCast_eq_zero_iff M p).mp h)
  have hsame : ∀ t ∈ S, ∀ u ∈ S, (t + 1) % p = (u + 1) % p := by
    intro t ht u hu
    have htZ := (hiff t).mp (mem_filter.mp ht).2
    have huZ := (hiff u).mp (mem_filter.mp hu).2
    have heqZ : ((t + 1 : ℕ) : ZMod p) = ((u + 1 : ℕ) : ZMod p) := by
      apply mul_left_cancel₀ hM
      calc
        (M : ZMod p) * ↑(t + 1) = ((M * (t + 1) : ℕ) : ZMod p) := by simp
        _ = ((M * (u + 1) : ℕ) : ZMod p) := by rw [htZ, huZ]
        _ = (M : ZMod p) * ↑(u + 1) := by simp
    have hmod := (ZMod.natCast_eq_natCast_iff (t + 1) (u + 1) p).mp heqZ
    exact hmod
  calc
    S.card ≤ (range (T / p + 1)).card := by
      refine card_le_card_of_injOn (fun t => (t + 1) / p) ?_ ?_
      · intro t ht
        have htT : t < T := mem_range.mp (mem_filter.mp ht).1
        have hdiv : (t + 1) / p ≤ T / p := Nat.div_le_div_right (by omega : t + 1 ≤ T)
        have hlt : (t + 1) / p < T / p + 1 := by omega
        exact mem_coe.mpr (mem_range.mpr hlt)
      · intro t ht u hu heq
        have hrem := hsame t ht u hu
        have hquot : (t + 1) / p = (u + 1) / p := heq
        have : t + 1 = u + 1 := by
          calc
            t + 1 = p * ((t + 1) / p) + (t + 1) % p := (Nat.div_add_mod (t + 1) p).symm
            _ = p * ((u + 1) / p) + (u + 1) % p := by rw [hquot, hrem]
            _ = u + 1 := Nat.div_add_mod (u + 1) p
        omega
    _ = T / p + 1 := card_range _
