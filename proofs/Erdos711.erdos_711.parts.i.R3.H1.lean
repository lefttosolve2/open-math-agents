import OMAReductions.R_Erdos711_erdos_711_parts_i_R3
import Mathlib

open Filter Asymptotics Topology
open scoped Classical

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R3.H1 := by
  intro hcore
  choose! N hN using hcore
  -- P n j : all thresholds `N i` for `1 ≤ i ≤ j` are passed by `n`
  let P : ℕ → ℕ → Prop := fun n j => 1 ≤ j ∧ ∀ i, 1 ≤ i → i ≤ j → N i ≤ n
  let K : ℕ → ℕ := fun n => Nat.findGreatest (P n) n
  have hK1 : ∀ n, 1 ≤ n → N 1 ≤ n → P n (K n) := by
    intro n hn hN1
    apply Nat.findGreatest_spec (m := 1) hn
    exact ⟨le_refl _, fun i hi1 hi2 => by
      have : i = 1 := by omega
      subst this; exact hN1⟩
  have hKge : ∀ j n, 1 ≤ j → j ≤ n → (∀ i, 1 ≤ i → i ≤ j → N i ≤ n) → j ≤ K n := by
    intro j n hj hjn hall
    exact Nat.le_findGreatest hjn ⟨hj, hall⟩
  refine ⟨fun n => if 1 ≤ K n then 1 / (K n : ℝ) else 1, ?_, ?_⟩
  · rw [isLittleO_one_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
    have hj0 : (0:ℝ) < j := lt_trans (by positivity) hj
    have hj1 : 1 ≤ j := by
      have : 0 < j := by exact_mod_cast hj0
      omega
    have hjε : 1 / (j:ℝ) < ε := by
      rw [div_lt_iff₀ hj0]
      rw [div_lt_iff₀ hε] at hj
      linarith
    let M := (Finset.range (j + 1)).sup N
    refine ⟨max M j, fun n hn => ?_⟩
    have hjn : j ≤ n := le_trans (le_max_right _ _) hn
    have hall : ∀ i, 1 ≤ i → i ≤ j → N i ≤ n := by
      intro i _ hi
      have : N i ≤ M := Finset.le_sup (f := N) (Finset.mem_range.2 (by omega))
      exact le_trans this (le_trans (le_max_left _ _) hn)
    have hKj := hKge j n hj1 hjn hall
    have hK1' : 1 ≤ K n := le_trans hj1 hKj
    simp only [if_pos hK1']
    have hKpos : (0:ℝ) < K n := by exact_mod_cast (show 0 < K n by omega)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    calc 1 / (K n : ℝ) ≤ 1 / j := by
          apply one_div_le_one_div_of_le hj0
          exact_mod_cast hKj
      _ < ε := hjε
  · rw [eventually_atTop]
    refine ⟨max (N 1) 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hN1 : N 1 ≤ n := le_trans (le_max_left _ _) hn
    obtain ⟨hKpos1, hKall⟩ := hK1 n hn1 hN1
    intro m
    obtain ⟨L, hL, hLpow⟩ := hN (K n) hKpos1 n (hKall (K n) hKpos1 (le_refl _)) m
    refine ⟨L, hL, ?_⟩
    simp only [if_pos hKpos1]
    have hKpos : (0:ℝ) < K n := by exact_mod_cast (show 0 < K n by omega)
    have hnR : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have hLpowR : (L : ℝ) ^ (K n) ≤ (n : ℝ) ^ (K n + 1) := by exact_mod_cast hLpow
    have e : (Real.rpow n (1 + 1 / (K n : ℝ))) ^ (K n) = (n : ℝ) ^ (K n + 1) := by
      show ((n : ℝ) ^ (1 + 1 / (K n : ℝ))) ^ (K n) = (n : ℝ) ^ (K n + 1)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR, ← Real.rpow_natCast]
      congr 1
      push_cast
      field_simp
    rw [← e] at hLpowR
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.rpow_nonneg hnR _)
      (by omega : K n ≠ 0)).1 hLpowR
