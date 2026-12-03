import OMAStatements.S_arxiv_2203_10025

open Real

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10025.main := by
  intro k u a hk hu ha
  let b := 1 + a * u
  let c := 1 + (1 + u) * a
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have he : c = b + a := by dsimp [c, b]; ring
  have hb₁ : 1 ≤ b := by dsimp [b]; nlinarith [mul_nonneg ha.le hu]
  have h₁ : 1 ≤ c / b := (le_div_iff₀ hb).2 (by rw [he]; linarith)
  have h₂ : c / b ≤ 1 + a := (div_le_iff₀ hb).2 (by
    rw [he]
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hb₁)])
  have h₃ : 1 / (1 + a) ≤ (1 + u) / c := by
    apply (div_le_div_iff₀ (by positivity) hc).2
    dsimp [c]
    ring_nf
    linarith
  have h₄ : (1 + u) / c ≤ 1 / a := by
    apply (div_le_div_iff₀ hc ha).2
    dsimp [c]
    ring_nf
    linarith
  have hpow₁ : 1 ≤ (c / b) ^ k := one_le_rpow h₁ hk
  have hpow₂ : (c / b) ^ k ≤ (1 + a) ^ k :=
    rpow_le_rpow (by positivity) h₂ hk
  change 1 / (1 + a) ≤ (1 + u) / b ^ k * c ^ (k - 1) ∧
    (1 + u) / b ^ k * c ^ (k - 1) ≤ (1 + a) ^ k / a
  have hf : (1 + u) / b ^ k * c ^ (k - 1) = (1 + u) / c * (c / b) ^ k := by
    rw [rpow_sub hc, rpow_one, div_rpow hc.le hb.le]
    ring
  rw [hf]
  constructor
  · simpa only [mul_one] using mul_le_mul h₃ hpow₁ (by norm_num) (by positivity)
  · simpa [div_eq_mul_inv, mul_comm] using
      mul_le_mul h₄ hpow₂ (by positivity) (by positivity : 0 ≤ 1 / a)
