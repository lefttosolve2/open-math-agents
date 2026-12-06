import OMAStatements.S_arxiv_2103_02115
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_02115.main := by
  intro k t n hk ht
  have h1 : t ^ 2 + 1 ≤ 4 * (n : ℤ) := ht
  have hD : (1 : ℝ) ≤ 4 * (n : ℝ) - (t : ℝ) ^ 2 := by
    have : ((t ^ 2 + 1 : ℤ) : ℝ) ≤ ((4 * (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at this
    linarith
  set s := Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) with hs
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.2 hD
  have hs2 : s ^ 2 = 4 * (n : ℝ) - (t : ℝ) ^ 2 := Real.sq_sqrt (by linarith)
  have hn1 : (1 : ℝ) ≤ n := by
    have : (0 : ℝ) ≤ (t : ℝ) ^ 2 := sq_nonneg _
    have : (1 : ℝ) ≤ 4 * n := by linarith
    by_contra hc
    push Not at hc
    have : (n : ℝ) = 0 := by
      have h0 : n < 1 := by exact_mod_cast hc
      have : n = 0 := by omega
      simp [this]
    linarith
  set u := OMA.S_arxiv_2103_02115.quadraticRoot t n 1 with hu
  set v := OMA.S_arxiv_2103_02115.quadraticRoot t n (-1) with hv
  have huv : u - v = (s : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hu, hv, OMA.S_arxiv_2103_02115.quadraticRoot, hs] <;> ring
  have hnuv : ‖u - v‖ = s := by
    rw [huv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  have hnorm : ∀ σ : ℝ, σ ^ 2 = 1 →
      ‖OMA.S_arxiv_2103_02115.quadraticRoot t n σ‖ = Real.sqrt n := by
    intro σ hσ
    rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    congr 1
    simp only [OMA.S_arxiv_2103_02115.quadraticRoot]
    have : (σ * s / 2) * (σ * s / 2) = σ ^ 2 * s ^ 2 / 4 := by ring
    rw [this, hσ, hs2]
    ring
  have hnu : ‖u‖ = Real.sqrt n := hnorm 1 (by norm_num)
  have hnv : ‖v‖ = Real.sqrt n := hnorm (-1) (by norm_num)
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hbound : ‖OMA.S_arxiv_2103_02115.traceFactor k t n‖ ≤ 2 * Real.sqrt n ^ (k - 1) := by
    simp only [OMA.S_arxiv_2103_02115.traceFactor]
    rw [← hu, ← hv, norm_div, hnuv, div_le_iff₀ (by linarith)]
    calc ‖u ^ (k - 1) - v ^ (k - 1)‖ ≤ ‖u ^ (k - 1)‖ + ‖v ^ (k - 1)‖ := norm_sub_le _ _
      _ = 2 * Real.sqrt n ^ (k - 1) := by rw [norm_pow, norm_pow, hnu, hnv]; ring
      _ ≤ 2 * Real.sqrt n ^ (k - 1) * s := by
          have : 0 ≤ 2 * Real.sqrt n ^ (k - 1) := by positivity
          nlinarith
  have hrpow : (4 * (n : ℝ)) ^ (((k : ℝ) - 1) / 2) = (2 * Real.sqrt n) ^ (k - 1) := by
    have hk1 : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hk1, Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_natCast,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hrpow, mul_pow]
  have hp : (2 : ℝ) ≤ 2 ^ (k - 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hq : 0 < Real.sqrt n ^ (k - 1) := by positivity
  nlinarith
