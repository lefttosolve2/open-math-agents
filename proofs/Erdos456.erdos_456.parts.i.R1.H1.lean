import OMAReductions.R_Erdos456_erdos_456_parts_i_R1
import Mathlib

-- READY step Erdos456.erdos_456.parts.i.R1.H1 | PR 77630 | by LB3 (claude-code, claude-opus-5-5)


open Filter

namespace LB3s456

open Nat
open scoped Topology Classical

lemma key (n : ℕ)
    (h : ¬ ∀ k : ℕ, 0 < k → n ∣ Nat.totient k → ∃ q ≤ k, q.Prime ∧ n ∣ (q - 1)) :
    Erdos456.m n < Erdos456.p n := by
  push_neg at h
  obtain ⟨k, hk, hdvd, hno⟩ := h
  have hn : n ≠ 0 := by
    rintro rfl
    have := Nat.totient_pos.mpr hk
    rw [zero_dvd_iff] at hdvd
    omega
  have hmk : Erdos456.m n ≤ k := Nat.sInf_le ⟨hk, hdvd⟩
  obtain ⟨q, hq, hnq, hqmod⟩ := Nat.exists_prime_gt_modEq_one 0 hn
  have hne : { k | k.Prime ∧ k ≡ 1 [MOD n] }.Nonempty := ⟨q, hq, hqmod⟩
  have hmem : Erdos456.p n ∈ { k | k.Prime ∧ k ≡ 1 [MOD n] } := Nat.sInf_mem hne
  have hpk : k < Erdos456.p n := by
    by_contra hcon
    push_neg at hcon
    apply hno (Erdos456.p n) hcon hmem.1
    exact (Nat.modEq_iff_dvd' hmem.1.one_le).mp hmem.2.symm
  omega

end LB3s456

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_i_R1.H1 := by
  classical
  intro hH
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  have hM2 : 2 < (M : ℝ) * ε := by
    rwa [div_lt_iff₀ hε] at hM
  have hM1 : 1 ≤ M + 1 := by omega
  obtain ⟨N₀, hN₀⟩ := hH (M + 1) hM1
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hA := hN₀ N (by omega)
  set A := ((Finset.range N).filter fun n =>
      ∀ k : ℕ, 0 < k → n ∣ Nat.totient k → ∃ q ≤ k, q.Prime ∧ n ∣ (q - 1)).card with hAdef
  have hsum : A + ((Finset.range N).filter fun n =>
      ¬ ∀ k : ℕ, 0 < k → n ∣ Nat.totient k → ∃ q ≤ k, q.Prime ∧ n ∣ (q - 1)).card = N := by
    rw [hAdef]
    have := Finset.card_filter_add_card_filter_not (s := Finset.range N)
      (fun n => ∀ k : ℕ, 0 < k → n ∣ Nat.totient k → ∃ q ≤ k, q.Prime ∧ n ∣ (q - 1))
    rw [Finset.card_range] at this
    exact this
  have hsub : ((Finset.range N).filter fun n =>
      ¬ ∀ k : ℕ, 0 < k → n ∣ Nat.totient k → ∃ q ≤ k, q.Prime ∧ n ∣ (q - 1)) ⊆
      (Finset.range N).filter fun n => Erdos456.m n < Erdos456.p n := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, LB3s456.key n hn.2⟩
  have hcard0 := Finset.card_le_card hsub
  have hcc : Nat.count (fun n ↦ Erdos456.m n < Erdos456.p n) N =
      ((Finset.range N).filter fun n => Erdos456.m n < Erdos456.p n).card :=
    Nat.count_eq_card_filter_range _ _
  have hcN0 : Nat.count (fun n ↦ Erdos456.m n < Erdos456.p n) N ≤ N := Nat.count_le _
  generalize Nat.count (fun n ↦ Erdos456.m n < Erdos456.p n) N = c at hcc hcN0 ⊢
  have hcard : _ ≤ c := hcc ▸ hcard0
  have hcN : c ≤ N := hcN0
  have h1 : N ≤ c + A := by omega
  have h1r : (N : ℝ) ≤ c + A := by exact_mod_cast h1
  have hcNr : (c : ℝ) ≤ N := by exact_mod_cast hcN
  have hAr : ((M : ℝ) + 1) * A ≤ N := by exact_mod_cast hA
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h3 : ε * (((M : ℝ) + 1) * A) ≤ ε * N := mul_le_mul_of_nonneg_left hAr hε.le
  have h4 : 2 * (A : ℝ) ≤ ((M : ℝ) * ε) * A := mul_le_mul_of_nonneg_right hM2.le hA0
  have h5 : (N : ℝ) - c < ε * N := by
    have : (0 : ℝ) < ε * N := mul_pos hε hNpos
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : (1 - ε) * N < c := by nlinarith
    have h6 : 1 - ε < (c : ℝ) / N := by rwa [lt_div_iff₀ hNpos]
    linarith
  · have h6 : (c : ℝ) / N ≤ 1 := by rw [div_le_one hNpos]; exact hcNr
    linarith
