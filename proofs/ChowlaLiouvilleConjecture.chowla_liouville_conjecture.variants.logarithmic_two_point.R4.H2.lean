import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R4
import Mathlib

/-! Summation by parts: with `S N = sum_{n=1}^N f n`,
`sum_{n=1}^N f n / n = S N / N + sum_{1 <= n < N} S n / (n (n+1))`. If `|S n| <= d n` for `n >= M`, the tail
of the second sum is at most `d * sum_{M <= n < N} 1/(n+1) <= d * log N` (telescoping `1/(n+1) <= log (n+1) - log n`),
so the logarithmic mean is eventually at most `2 d`. -/

namespace ChowlaR4H2

open Finset

theorem abel (f S : ℕ → ℝ) (hS : ∀ n, S n = ∑ i ∈ Icc 1 n, f i) (N : ℕ) :
    ∑ n ∈ Icc 1 N, f n / (n : ℝ) =
      S N / (N : ℝ) + ∑ n ∈ Ico 1 N, S n / ((n : ℝ) * ((n : ℝ) + 1)) := by
  induction N with
  | zero => simp [hS]
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [hS]
    · have hS1 : S (N + 1) = S N + f (N + 1) := by
        rw [hS, hS, sum_Icc_succ_top (by omega)]
      rw [sum_Icc_succ_top (by omega), ih, sum_Ico_succ_top hN, hS1]
      have h1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp
      ring

theorem harm (M N : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Ico M N, 1 / ((n : ℝ) + 1) ≤ Real.log N - Real.log M := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    rw [sum_Ico_succ_top hMN]
    have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have key : 1 / ((N : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) - Real.log N := by
      rw [← Real.log_div (by positivity) hN.ne']
      have := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < ((N : ℝ) + 1) / N)
      rw [inv_div] at this
      have e : 1 - (N : ℝ) / (N + 1) = 1 / (N + 1) := by
        field_simp <;> ring
      linarith
    push_cast
    linarith

end ChowlaR4H2

open ChowlaR4H2 in
theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R4.H2 := by
  intro f hf
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, ∀ n, S n = ∑ i ∈ Finset.Icc 1 n, f i := ⟨_, fun _ => rfl⟩
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / 4 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨M0, hM0⟩ := hf δ hδ0
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = max M0 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hMdef ▸ le_max_right _ _
  have hSb : ∀ n, M ≤ n → |S n| ≤ δ * n := by
    intro n hn
    have h := hM0 n (le_trans (hMdef ▸ le_max_left _ _) hn)
    rw [← hS, Real.dist_eq, sub_zero, abs_div, Nat.abs_cast] at h
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [div_lt_iff₀ hn0] at h
    exact h.le
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = ∑ n ∈ Finset.Ico 1 M, |S n| / ((n : ℝ) * ((n : ℝ) + 1)) :=
    ⟨_, rfl⟩
  have hC : 0 ≤ C := hCdef ▸ Finset.sum_nonneg (fun n _ => by positivity)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    ((C + δ) / δ + 1)
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hlog
  refine ⟨max M N1, fun N hN => ?_⟩
  have hNM : M ≤ N := le_trans (le_max_left _ _) hN
  have hL : (C + δ) / δ + 1 ≤ Real.log N := hN1 N (le_trans (le_max_right _ _) hN)
  have hCd : 0 ≤ (C + δ) / δ := by positivity
  have hLpos : 0 < Real.log N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : |S N / N| ≤ δ := by
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hN0]; exact hSb N hNM
  have h2 : |∑ n ∈ Finset.Ico 1 N, S n / ((n : ℝ) * ((n : ℝ) + 1))| ≤ C + δ * Real.log N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_Ico_consecutive _ hM1 hNM]
    have hb : ∑ n ∈ Finset.Ico M N, |S n / ((n : ℝ) * ((n : ℝ) + 1))| ≤
        ∑ n ∈ Finset.Ico M N, δ * (1 / ((n : ℝ) + 1)) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n * (n + 1)), div_le_iff₀ (by positivity)]
      have := hSb n hn.1
      calc |S n| ≤ δ * n := this
        _ = δ * (1 / ((n : ℝ) + 1)) * (n * (n + 1)) := by field_simp
    have ht := harm M N hM1 hNM
    have hlM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM1)
    have hC' : ∑ n ∈ Finset.Ico 1 M, |S n / ((n : ℝ) * ((n : ℝ) + 1))| = C := by
      rw [hCdef]
      apply Finset.sum_congr rfl
      intro n _
      rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1))]
    rw [← Finset.mul_sum] at hb
    have h3 : δ * ∑ n ∈ Finset.Ico M N, 1 / ((n : ℝ) + 1) ≤ δ * Real.log N :=
      mul_le_mul_of_nonneg_left (by linarith) hδ0.le
    linarith
  have hsum : |∑ n ∈ Finset.Icc 1 N, f n / (n : ℝ)| ≤ δ + C + δ * Real.log N := by
    rw [abel f S hS N]
    have := abs_add_le (S N / N) (∑ n ∈ Finset.Ico 1 N, S n / ((n : ℝ) * ((n : ℝ) + 1)))
    linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hLpos, div_lt_iff₀ hLpos]
  have h4 : C + δ ≤ (Real.log N - 1) * δ := (div_le_iff₀ hδ0).mp (by linarith)
  have h5 : ε * Real.log N = 4 * (δ * Real.log N) := by rw [hδ]; ring
  have h6 : 0 < δ * Real.log N := mul_pos hδ0 hLpos
  nlinarith
