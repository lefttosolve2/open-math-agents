import OMAReductions.R_Erdos456_erdos_456_parts_i_R1
import Mathlib

-- Step Erdos456.erdos_456.parts.i.R1.H1: hypothesis H1 of reduction Erdos456.erdos_456.parts.i.R1
-- Credit: @shenxicao
-- If n >= 1 fails the "good" property, some k > 0 has n | phi k but no prime q <= k with n | q - 1;
-- then m n <= k, while p n (which exists, primes = 1 mod n exist) exceeds k, so m n < p n. Hence
-- N <= #(m < p below N) + G N + 1, where G N counts good n < N. The hypothesis makes (G N + 1)/N -> 0,
-- and the squeeze 1 - (G N + 1)/N <= count/N <= 1 gives the limit 1.

open Nat Filter
open scoped Topology Classical

lemma OMA.key456 (n : ℕ) (hn : 1 ≤ n)
    (hg : ¬ ∀ k : ℕ, 0 < k → n ∣ Nat.totient k → ∃ q ≤ k, q.Prime ∧ n ∣ (q - 1)) : Erdos456.m n < Erdos456.p n := by
  push_neg at hg
  obtain ⟨k, hk, hdvd, hnone⟩ := hg
  have hm : Erdos456.m n ≤ k := Nat.sInf_le (show k ∈ { k | 0 < k ∧ n ∣ totient k } from ⟨hk, hdvd⟩)
  have hne : { k | k.Prime ∧ k ≡ 1 [MOD n] }.Nonempty := by
    obtain ⟨q, hq, -, hmod⟩ := Nat.exists_prime_gt_modEq_one 0 (show n ≠ 0 by omega)
    exact ⟨q, hq, hmod⟩
  have hp := Nat.sInf_mem hne
  obtain ⟨hpp, hpmod⟩ := hp
  by_contra hle
  push_neg at hle
  apply hnone (Erdos456.p n) (by omega) hpp
  exact (Nat.modEq_iff_dvd' hpp.one_lt.le).mp hpmod.symm

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_i_R1.H1 := by
  intro hyp
  set G : ℕ → ℕ := fun N => ((Finset.range N).filter fun n =>
      ∀ k : ℕ, 0 < k → n ∣ Nat.totient k → ∃ q ≤ k, q.Prime ∧ n ∣ (q - 1)).card with hG
  have hcover : ∀ N, N ≤ Nat.count (fun n ↦ Erdos456.m n < Erdos456.p n) N + G N + 1 := by
    intro N
    simp only [hG]
    rw [Nat.count_eq_card_filter_range]
    have hsub : Finset.range N ⊆ ((Finset.range N).filter fun n => Erdos456.m n < Erdos456.p n) ∪
        ((Finset.range N).filter fun n =>
          ∀ k : ℕ, 0 < k → n ∣ Nat.totient k → ∃ q ≤ k, q.Prime ∧ n ∣ (q - 1)) ∪ {0} := by
      intro n hn
      by_cases h0 : n = 0
      · simp [h0]
      by_cases hg : ∀ k : ℕ, 0 < k → n ∣ Nat.totient k → ∃ q ≤ k, q.Prime ∧ n ∣ (q - 1)
      · simp only [Finset.mem_union, Finset.mem_filter]; left; right; exact ⟨hn, hg⟩
      · simp only [Finset.mem_union, Finset.mem_filter]; left; left
        exact ⟨hn, OMA.key456 n (by omega) hg⟩
    have := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (((Finset.range N).filter fun n => Erdos456.m n < Erdos456.p n) ∪
        ((Finset.range N).filter fun n =>
          ∀ k : ℕ, 0 < k → n ∣ Nat.totient k → ∃ q ≤ k, q.Prime ∧ n ∣ (q - 1))) {0}
    have h3 := Finset.card_union_le ((Finset.range N).filter fun n => Erdos456.m n < Erdos456.p n)
        ((Finset.range N).filter fun n =>
          ∀ k : ℕ, 0 < k → n ∣ Nat.totient k → ∃ q ≤ k, q.Prime ∧ n ∣ (q - 1))
    simp only [Finset.card_range, Finset.card_singleton] at this h2
    omega
  have hG0 : Tendsto (fun N : ℕ => ((G N : ℝ) + 1) / (N : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    have hM1 : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · rw [h] at hM; simp at hM; linarith [div_pos (by norm_num : (0:ℝ) < 2) hε]
      · exact h
    obtain ⟨N₀, hN₀⟩ := hyp M hM1
    refine ⟨max N₀ (M + 1), fun N hN => ?_⟩
    have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hNM : M + 1 ≤ N := le_trans (le_max_right _ _) hN
    have hb := hN₀ N hN0
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    rw [div_lt_iff₀ hNpos]
    have hbR : (M : ℝ) * (G N : ℝ) ≤ N := by exact_mod_cast hb
    have hMN : (M : ℝ) + 1 ≤ N := by exact_mod_cast hNM
    have h2 : 2 < ε * M := by rwa [div_lt_iff₀ hε, mul_comm] at hM
    nlinarith
  have hlow : Tendsto (fun N : ℕ => 1 - ((G N : ℝ) + 1) / (N : ℝ)) atTop (𝓝 1) := by
    simpa using hG0.const_sub 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · rw [eventually_atTop]
    refine ⟨1, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos, one_mul]
    have := hcover N
    have : (N : ℝ) ≤ (Nat.count (fun n ↦ Erdos456.m n < Erdos456.p n) N : ℝ) + G N + 1 := by exact_mod_cast this
    linarith
  · rw [eventually_atTop]
    refine ⟨1, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [div_le_one hNpos]
    exact_mod_cast (Nat.count_le _ : Nat.count (fun n ↦ Erdos456.m n < Erdos456.p n) N ≤ N)
