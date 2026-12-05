import OMAStatements.S_mo_287928

/-!
# Proof for MathOverflow 287928

Proves `OMA.S_mo_287928.main`: in the orthonormal eigenbasis where `A` is diagonal with
eigenvalues `a, b, c` ordered so `(a - b)² ≤ (a - c)²` and `(a - b)² ≤ (b - c)²`, replacing
`a, b` by `(a + b) / 2` and keeping `c` along `![0, 0, 1]` achieves squared Frobenius distance
`(a - b)² / 2`, which minimizes `errorSq ![a, b, c] μ ν w` over all `μ, ν ∈ ℝ` and unit
vectors `w ∈ ℝ³`.

Writing `u = w₀² a + w₁² b + w₂² c`, expanding the squared Frobenius norm yields
`errorSq ![a, b, c] μ ν w = (ν - u)² + 2(μ - (a + b + c - u)/2)² + g(u)`, where
`g(t) = a² + b² + c² - t² - (a + b + c - t)² / 2` is strictly concave. Since `u` lies in the
convex hull `[min(a, b, c), max(a, b, c)]` and `g` evaluates to `(b - c)²/2`, `(a - c)²/2`,
`(a - b)²/2` at `a, b, c`, concavity forces `g(u) ≥ (a - b)² / 2`.
-/

namespace OMA.P_mo_287928

open OMA.S_mo_287928

private lemma errorSq_witness (a b c : ℝ) :
    errorSq ![a, b, c] ((a + b) / 2) c ![0, 0, 1] = (a - b) ^ 2 / 2 := by
  simp [errorSq, Fin.sum_univ_three, Matrix.vecMulVec]
  ring

private noncomputable def gVal (a b c t : ℝ) : ℝ :=
  a ^ 2 + b ^ 2 + c ^ 2 - t ^ 2 - (a + b + c - t) ^ 2 / 2

private lemma errorSq_decomp (a b c μ ν : ℝ) (w : Fin 3 → ℝ)
    (hw : (∑ i, w i ^ 2) = 1) :
    let u := w 0 ^ 2 * a + w 1 ^ 2 * b + w 2 ^ 2 * c
    errorSq ![a, b, c] μ ν w =
      (ν - u) ^ 2 + 2 * (μ - (a + b + c - u) / 2) ^ 2 + gVal a b c u := by
  rw [Fin.sum_univ_three] at hw
  simp [errorSq, gVal, Fin.sum_univ_three, Matrix.vecMulVec]
  linear_combination ((ν - μ) ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + 1) + 2 * (ν - μ) * μ) * hw

private lemma gVal_eval_min (a b c : ℝ) (hac : (a - b) ^ 2 ≤ (a - c) ^ 2)
    (hbc : (a - b) ^ 2 ≤ (b - c) ^ 2) :
    (a - b) ^ 2 / 2 ≤ gVal a b c a ∧
    (a - b) ^ 2 / 2 ≤ gVal a b c b ∧
    (a - b) ^ 2 / 2 ≤ gVal a b c c := by
  have ha : gVal a b c a = (b - c) ^ 2 / 2 := by simp [gVal]; ring
  have hb : gVal a b c b = (a - c) ^ 2 / 2 := by simp [gVal]; ring
  have hc : gVal a b c c = (a - b) ^ 2 / 2 := by simp [gVal]; ring
  refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma gVal_concave_bound {a b c m M u : ℝ}
    (hm_le : m ≤ u) (hu_le : u ≤ M)
    (hm_lb : (a - b) ^ 2 / 2 ≤ gVal a b c m)
    (hM_lb : (a - b) ^ 2 / 2 ≤ gVal a b c M) :
    (a - b) ^ 2 / 2 ≤ gVal a b c u := by
  by_cases hmM : m = M
  · have hum : u = m := le_antisymm (hmM ▸ hu_le) hm_le
    rwa [hum]
  · have hm_lt_M : m < M := lt_of_le_of_ne (le_trans hm_le hu_le) hmM
    have hid :
        (M - m) * (gVal a b c u - (a - b) ^ 2 / 2) =
          (M - u) * (gVal a b c m - (a - b) ^ 2 / 2) +
            (u - m) * (gVal a b c M - (a - b) ^ 2 / 2) +
            (3 / 2 : ℝ) * (M - u) * (u - m) * (M - m) := by
      simp [gVal]
      ring
    have h1 : 0 ≤ M - u := sub_nonneg.mpr hu_le
    have h2 : 0 ≤ u - m := sub_nonneg.mpr hm_le
    have h3 : 0 ≤ M - m := sub_nonneg.mpr hm_lt_M.le
    have h4 : 0 ≤ gVal a b c m - (a - b) ^ 2 / 2 := sub_nonneg.mpr hm_lb
    have h5 : 0 ≤ gVal a b c M - (a - b) ^ 2 / 2 := sub_nonneg.mpr hM_lb
    have hp1 : 0 ≤ (M - u) * (gVal a b c m - (a - b) ^ 2 / 2) := mul_nonneg h1 h4
    have hp2 : 0 ≤ (u - m) * (gVal a b c M - (a - b) ^ 2 / 2) := mul_nonneg h2 h5
    have hp3 : 0 ≤ (3 / 2 : ℝ) * (M - u) * (u - m) * (M - m) := by positivity
    have hmul : 0 ≤ (M - m) * (gVal a b c u - (a - b) ^ 2 / 2) := by linarith
    have hpos : 0 < M - m := sub_pos.mpr hm_lt_M
    exact le_of_not_gt fun hlt => by
      have hneg : (M - m) * (gVal a b c u - (a - b) ^ 2 / 2) < 0 :=
        mul_neg_of_pos_of_neg hpos (sub_neg.mpr hlt)
      linarith

private lemma errorSq_lower_bound (a b c μ ν : ℝ) (w : Fin 3 → ℝ)
    (hac : (a - b) ^ 2 ≤ (a - c) ^ 2) (hbc : (a - b) ^ 2 ≤ (b - c) ^ 2)
    (hw : (∑ i, w i ^ 2) = 1) :
    (a - b) ^ 2 / 2 ≤ errorSq ![a, b, c] μ ν w := by
  have hdec := errorSq_decomp a b c μ ν w hw
  dsimp only at hdec
  rw [hdec]
  set u := w 0 ^ 2 * a + w 1 ^ 2 * b + w 2 ^ 2 * c
  have hw_sum : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_three] using hw
  set m := min a (min b c)
  set M := max a (max b c)
  have hm_a : m ≤ a := min_le_left _ _
  have hm_b : m ≤ b := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm_c : m ≤ c := le_trans (min_le_right _ _) (min_le_right _ _)
  have hM_a : a ≤ M := le_max_left _ _
  have hM_b : b ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM_c : c ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have h0 : 0 ≤ w 0 ^ 2 := sq_nonneg _
  have h1 : 0 ≤ w 1 ^ 2 := sq_nonneg _
  have h2 : 0 ≤ w 2 ^ 2 := sq_nonneg _
  have hm_id : w 0 ^ 2 * m + w 1 ^ 2 * m + w 2 ^ 2 * m = m := by linear_combination m * hw_sum
  have hM_id : w 0 ^ 2 * M + w 1 ^ 2 * M + w 2 ^ 2 * M = M := by linear_combination M * hw_sum
  have hmu : m ≤ u := by
    have t0 := mul_le_mul_of_nonneg_left hm_a h0
    have t1 := mul_le_mul_of_nonneg_left hm_b h1
    have t2 := mul_le_mul_of_nonneg_left hm_c h2
    linarith
  have huM : u ≤ M := by
    have t0 := mul_le_mul_of_nonneg_left hM_a h0
    have t1 := mul_le_mul_of_nonneg_left hM_b h1
    have t2 := mul_le_mul_of_nonneg_left hM_c h2
    linarith
  obtain ⟨hga, hgb, hgc⟩ := gVal_eval_min a b c hac hbc
  have hgm : (a - b) ^ 2 / 2 ≤ gVal a b c m := by
    dsimp [m]
    rcases min_cases a (min b c) with ⟨h, _⟩ | ⟨h, _⟩
    · rwa [h]
    · rcases min_cases b c with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h']
      exacts [hgb, hgc]
  have hgM : (a - b) ^ 2 / 2 ≤ gVal a b c M := by
    dsimp [M]
    rcases max_cases a (max b c) with ⟨h, _⟩ | ⟨h, _⟩
    · rwa [h]
    · rcases max_cases b c with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h']
      exacts [hgb, hgc]
  have hgu := gVal_concave_bound hmu huM hgm hgM
  have hs1 : 0 ≤ (ν - u) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ 2 * (μ - (a + b + c - u) / 2) ^ 2 := by positivity
  linarith

end OMA.P_mo_287928

/-- Proves `OMA.S_mo_287928.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_287928.main := by
  intro A hA σ a b c hac hbc
  exact ⟨OMA.P_mo_287928.errorSq_witness a b c,
    fun μ ν w hw => OMA.P_mo_287928.errorSq_lower_bound a b c μ ν w hac hbc hw⟩
