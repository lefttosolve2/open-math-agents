import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H1_R1
import Mathlib

open Finset Nat
open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H1_R1.H2 := by
  intro M a T ha haM S hS hcop
  have hM : 0 < M := by omega
  have hex : ∀ n ∈ S, ∃ t d : ℕ, t < T ∧ 0 < d ∧ d ≤ M ∧ M * (t + 1) - a = d * n := by
    intro n hn
    have hnT : n < T := mem_range.mp (hS hn)
    obtain ⟨m, hmM, hm⟩ := Nat.exists_mul_mod_eq_of_coprime (M - a) (hcop n hn) hM.ne'
    obtain ⟨d, hd1, hd2, hdm⟩ : ∃ d : ℕ, 0 < d ∧ d ≤ M ∧ n * d % M = (M - a) % M := by
      by_cases h0 : m = 0
      · subst h0
        refine ⟨M, hM, le_rfl, ?_⟩
        rw [Nat.mul_mod_left]
        simpa using hm
      · exact ⟨m, by omega, by omega, hm⟩
    have hdvd : M ∣ d * n + a := by
      have h1 : n * d + a ≡ M - a + a [MOD M] := Nat.ModEq.add_right a hdm
      rw [Nat.sub_add_cancel haM] at h1
      rw [mul_comm]
      exact (Nat.modEq_zero_iff_dvd).mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    obtain ⟨c, hc⟩ := hdvd
    have hc1 : 1 ≤ c := by
      rcases c with _ | c
      · omega
      · omega
    have hcn : c ≤ n + 1 := by
      have h1 : d * n ≤ M * n := Nat.mul_le_mul_right n hd2
      have h2 : M * c ≤ M * (n + 1) := by rw [mul_add, mul_one]; omega
      exact Nat.le_of_mul_le_mul_left h2 hM
    refine ⟨c - 1, d, by omega, hd1, hd2, ?_⟩
    rw [show c - 1 + 1 = c by omega]
    omega
  choose! g dd hg using hex
  calc S.card ≤ M * (S.image g).card := by
        apply card_le_mul_card_image
        intro t _
        calc (S.filter fun n => g n = t).card ≤ (Icc 1 M).card := by
              refine card_le_card_of_injOn dd (fun n hn => ?_) (fun n1 hn1 n2 hn2 h12 => ?_)
              · rw [mem_coe, mem_filter] at hn
                obtain ⟨_, h1, h2, _⟩ := hg n hn.1
                rw [mem_coe, mem_Icc]
                omega
              · rw [mem_coe, mem_filter] at hn1 hn2
                obtain ⟨_, h1, _, e1⟩ := hg n1 hn1.1
                obtain ⟨_, _, _, e2⟩ := hg n2 hn2.1
                rw [hn1.2] at e1
                rw [hn2.2, ← h12] at e2
                exact Nat.eq_of_mul_eq_mul_left h1 (e1.symm.trans e2)
          _ = M := by simp
    _ ≤ M * ((range T).filter fun t =>
          ∃ n ∈ S, ∃ d : ℕ, 0 < d ∧ d ≤ M ∧ M * (t + 1) - a = d * n).card := by
        apply Nat.mul_le_mul_left
        apply card_le_card
        intro t ht
        rw [mem_image] at ht
        obtain ⟨n, hn, rfl⟩ := ht
        obtain ⟨h0, h1, h2, h3⟩ := hg n hn
        exact mem_filter.mpr ⟨mem_range.mpr h0, n, hn, dd n, h1, h2, h3⟩
