import OMAStatements.S_arxiv_2209_05389
import Mathlib

open OMA.S_arxiv_2209_05389

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_05389.main := by
  intro N s q lam A B C D hN hs hs1 hq hq' hA hB hC hD h1 h2
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hq2 : 2 < q := by
    have : 0 < 4 * s / N := by positivity
    linarith
  have hq0 : q ≠ 0 := by linarith
  have hnum : 0 < (q - 2) * N - 4 * s := by
    have h : 4 * s / N < q - 2 := by linarith
    rw [div_lt_iff₀ hNpos] at h
    linarith
  have hden : 0 < 2 * N - (N - 2 * s) * q := by linarith
  obtain ⟨E, rfl⟩ : ∃ E, D = q * E := ⟨D / q, by field_simp⟩
  have h2' : (N - 2 * s) * A + (N + 2) * B = N * lam * C + 2 * N * E := by
    rw [h2]; field_simp
  have ha : s * A = B + (q - 2) / (2 * q) * N * (q * E) := by
    have e : (q - 2) / (2 * q) * N * (q * E) = (q - 2) / 2 * N * E := by field_simp
    rw [e]
    linear_combination (N / 2 : ℝ) * h1 - (1 / 2) * h2'
  have hb' : 2 * (1 + s) * B - 2 * s * lam * C = (2 * N - (N - 2 * s) * q) * E := by
    linear_combination (2 * s - N) * h1 + h2'
  have hb : 2 * (1 + s) * B - 2 * s * lam * C = (2 * N / q - (N - 2 * s)) * (q * E) := by
    rw [hb']; field_simp
  have hk : 0 < kexp N s q := div_pos hnum hden
  have hden0 : 2 * (N : ℝ) - (N - 2 * s) * q ≠ 0 := hden.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hk1 : 1 + kexp N s q = 2 * s * (q - 2) / (2 * N - (N - 2 * s) * q) := by
    unfold kexp
    rw [eq_div_iff hden0, add_mul, div_mul_cancel₀ _ hden0]
    ring
  have hd : Φ lam q A B C (q * E)
      = (1 + s) / (2 * s) * (1 + kexp N s q) * B - (1 + kexp N s q) * lam / 2 * C := by
    have e1 : Φ lam q A B C (q * E) = (q - 2) / 2 * E := by
      unfold Φ
      field_simp
      linear_combination h1
    have e2 : (1 + s) / (2 * s) * (1 + kexp N s q) * B - (1 + kexp N s q) * lam / 2 * C
        = (q - 2) / (2 * (2 * N - (N - 2 * s) * q)) * (2 * (1 + s) * B - 2 * s * lam * C) := by
      rw [hk1]
      generalize 2 * (N : ℝ) - (N - 2 * s) * q = den at hden0
      field_simp
    rw [e1, e2, hb']
    generalize 2 * (N : ℝ) - (N - 2 * s) * q = den at hden0
    field_simp
  refine ⟨ha, hb, hk, hd, ?_⟩
  rw [hd]
  have : 0 ≤ (1 + s) / (2 * s) * (1 + kexp N s q) * B :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) hB
  linarith
