import OMAStatements.S_arxiv_2209_05389

open OMA.S_arxiv_2209_05389 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2209_05389.main := by
  intro N s q lam A B C D hN hs hs1 hq hden hA hB hC hD h1 h2
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have h4 : 0 < 4 * s / N := by positivity
  have hq2 : 2 < q := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hs0 : s ≠ 0 := hs.ne'
  have hdenpos : 0 < 2 * (N : ℝ) - ((N : ℝ) - 2 * s) * q := by linarith
  have hden0 : 2 * (N : ℝ) - ((N : ℝ) - 2 * s) * q ≠ 0 := hdenpos.ne'
  have hnum : 0 < (q - 2) * (N : ℝ) - 4 * s := by
    have : 4 * s / N < q - 2 := by linarith
    rw [div_lt_iff₀ hNpos] at this
    linarith
  have r1 : -2 * s * A + 2 * B = (2 * (N : ℝ) / q - N) * D := by
    linear_combination h2 - (N : ℝ) * h1
  have e2 : 2 * (1 + s) * B - 2 * s * lam * C = (2 * (N : ℝ) / q - ((N : ℝ) - 2 * s)) * D := by
    linear_combination h2 - ((N : ℝ) - 2 * s) * h1
  set Dn := 2 * (N : ℝ) - ((N : ℝ) - 2 * s) * q with hDn
  have hk : kexp N s q = ((q - 2) * (N : ℝ) - 4 * s) / Dn := rfl
  have hkpos : 0 < kexp N s q := by rw [hk]; exact div_pos hnum hdenpos
  have hk1 : 1 + kexp N s q = 2 * s * (q - 2) / Dn := by
    rw [hk, eq_div_iff hden0, add_mul, div_mul_cancel₀ _ hden0, hDn]; ring
  have hBC : (1 + s) * B - s * lam * C = (2 * (N : ℝ) / q - ((N : ℝ) - 2 * s)) * D / 2 := by
    linear_combination e2 / 2
  have hΦ : Φ lam q A B C D =
      (1 + s) / (2 * s) * (1 + kexp N s q) * B - (1 + kexp N s q) * lam / 2 * C := by
    calc Φ lam q A B C D = (q - 2) * D / (2 * q) := by
          unfold Φ
          rw [show A + B - lam * C = D by linarith]
          field_simp
          try ring
      _ = _ := by
          rw [hk1]
          have : (1 + s) / (2 * s) * (2 * s * (q - 2) / Dn) * B -
              2 * s * (q - 2) / Dn * lam / 2 * C =
              (q - 2) / Dn * ((1 + s) * B - s * lam * C) := by
            field_simp
            try ring
          rw [this, hBC]
          have hE : 2 * (N : ℝ) / q - ((N : ℝ) - 2 * s) = Dn / q := by
            rw [hDn]; field_simp
          rw [hE]
          field_simp
          try ring
  refine ⟨?_, e2, hkpos, hΦ, ?_⟩
  · have : (q - 2) / (2 * q) * (N : ℝ) * D = -(1 / 2) * ((2 * (N : ℝ) / q - N) * D) := by
      field_simp
      try ring
    rw [this]
    linear_combination (-(1 : ℝ) / 2) * r1
  · rw [hΦ]
    have : 0 ≤ (1 + s) / (2 * s) * (1 + kexp N s q) * B := by
      have : 0 < 1 + kexp N s q := by linarith
      positivity
    linarith
