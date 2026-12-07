import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1
import Mathlib

/-!
Assembly of dyadic Golomb rulers for `Erdos1191.erdos_1191.parts.ii.R1.H1.R1.H2`.
-/

namespace OMA.Erdos1191R1H1R1H2

open Finset

theorem main : OMA.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1.H2 := by
  intro B d J hloc hdens
  refine ⟨2 ^ (J + 1), fun N => ?_⟩
  let S : Finset ℕ := ((Finset.range (Nat.log 2 N + 1)).biUnion B).filter (· ≤ N)
  have hS_sub : S ⊆ Finset.Icc 1 N := by
    intro a ha
    rw [mem_filter, mem_biUnion] at ha
    obtain ⟨⟨j, _, haj⟩, haN⟩ := ha
    have hIco := mem_Ico.mp (hloc j haj)
    exact mem_Icc.mpr ⟨Nat.one_le_two_pow.trans hIco.1, haN⟩
  refine ⟨S, mem_powerset.mpr hS_sub, ?_, ?_⟩
  · intro k hk
    obtain ⟨hKk, hkN⟩ := mem_Icc.mp hk
    have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hKk
    have hlog_ge : J + 1 ≤ Nat.log 2 k := by
      have h1 : Nat.log 2 (2 ^ (J + 1)) ≤ Nat.log 2 k := Nat.log_mono_right hKk
      rwa [Nat.log_pow (by norm_num : 1 < 2)] at h1
    set j := Nat.log 2 k - 1 with hj_def
    have hj_ge : J ≤ j := by omega
    have hj_succ : j + 1 = Nat.log 2 k := by omega
    have hBj_sub : B j ⊆ S.filter (fun x => x ≤ k) := by
      intro x hx
      have hxIco := mem_Ico.mp (hloc j hx)
      have hx_lt_k : x < k := by
        calc x < 2 ^ (j + 1) := hxIco.2
          _ = 2 ^ Nat.log 2 k := by rw [hj_succ]
          _ ≤ k := Nat.pow_log_le_self 2 hk_pos.ne'
      have hj_lt : j < Nat.log 2 N + 1 := by
        have hlog_le : Nat.log 2 k ≤ Nat.log 2 N := Nat.log_mono_right hkN
        omega
      rw [mem_filter]
      refine ⟨?_, hx_lt_k.le⟩
      rw [mem_filter, mem_biUnion]
      exact ⟨⟨j, mem_range.mpr hj_lt, hx⟩, hx_lt_k.le.trans hkN⟩
    have hcard_le : (B j).card ≤ (S.filter (fun x => x ≤ k)).card := Finset.card_le_card hBj_sub
    have hk_lt : k < 2 ^ (j + 2) := by
      have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
      simpa [← hj_succ, Nat.add_assoc] using h
    have hdens_j := hdens j hj_ge
    have hpow_le : 4 * (j + 1) ^ (2 * (d + 1)) ≤ (1 + Nat.log 2 k) ^ (2 * (d + 2)) := by
      have h1 : 1 + Nat.log 2 k = j + 2 := by omega
      rw [h1]
      have hsplit : 2 * (d + 2) = 2 + 2 * (d + 1) := by omega
      rw [hsplit, pow_add]
      have hbase : 4 ≤ (j + 2) ^ 2 := by nlinarith
      have htail : (j + 1) ^ (2 * (d + 1)) ≤ (j + 2) ^ (2 * (d + 1)) :=
        Nat.pow_le_pow_left (by omega) _
      exact Nat.mul_le_mul hbase htail
    calc k ≤ 2 ^ (j + 2) := hk_lt.le
      _ = 4 * 2 ^ j := by rw [pow_add]; ring
      _ ≤ 4 * ((B j).card ^ 2 * (j + 1) ^ (2 * (d + 1))) := Nat.mul_le_mul_left 4 hdens_j
      _ = (B j).card ^ 2 * (4 * (j + 1) ^ (2 * (d + 1))) := by ring
      _ ≤ (S.filter (fun x => x ≤ k)).card ^ 2 * (1 + Nat.log 2 k) ^ (2 * (d + 2)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hcard_le 2) hpow_le
  · intro a ha
    rw [mem_filter, mem_biUnion] at ha
    obtain ⟨⟨j, _, haj⟩, _⟩ := ha
    exact ⟨j, Finset.mem_coe.mpr haj⟩

end OMA.Erdos1191R1H1R1H2

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1.H2 :=
  OMA.Erdos1191R1H1R1H2.main
