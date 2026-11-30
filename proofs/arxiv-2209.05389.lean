import OMAStatements.S_arxiv_2209_05389

open OMA.S_arxiv_2209_05389

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_05389.main := by
  intro N s q lam A B C D hN hs hs1 hq1 hq2 hA hB hC hD h1 h2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : 2 < q := by
    have : 0 < 4 * s / N := by positivity
    linarith
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := hq0.ne'
  have hsne : s ≠ 0 := hs.ne'
  have hnum : 0 < (q - 2) * N - 4 * s := by
    have := (div_lt_iff₀ hN0).mp (show 4 * s / N < q - 2 by linarith)
    linarith
  set d : ℝ := 2 * N - (N - 2 * s) * q with hd_def
  have hden : 0 < d := by rw [hd_def]; linarith
  have hdne : d ≠ 0 := hden.ne'
  have hkd : kexp N s q = ((q - 2) * N - 4 * s) / d := rfl
  have hk : 1 + kexp N s q = 2 * s * (q - 2) / d := by
    rw [hkd, eq_div_iff hdne, add_mul, div_mul_cancel₀ _ hdne, hd_def]
    ring
  obtain ⟨E, hE_def⟩ : ∃ E : ℝ, E = D / q := ⟨_, rfl⟩
  have hDE : D = q * E := by rw [hE_def]; field_simp
  have e1 : 2 * N / q * D = 2 * N * E := by rw [hE_def]; ring
  rw [e1] at h2
  have hX : E * d = 2 * ((1 + s) * B - s * lam * C) := by
    rw [hd_def]
    rw [hDE] at h1
    linear_combination (N - 2 * s) * h1 - h2
  have hPhi : Φ lam q A B C D =
      (1 + s) / (2 * s) * (1 + kexp N s q) * B - (1 + kexp N s q) * lam / 2 * C := by
    have hP : Φ lam q A B C D = E * (q - 2) / 2 := by
      unfold Φ
      rw [show 1 / q * D = E by rw [hE_def]; ring]
      rw [hDE] at h1
      linear_combination (1 / 2 : ℝ) * h1
    rw [hP, hk]
    have hE' : E = 2 * ((1 + s) * B - s * lam * C) / d := by rw [eq_div_iff hdne]; exact hX
    rw [hE']
    field_simp
  refine ⟨?_, ?_, ?_, hPhi, ?_⟩
  · have e2 : (q - 2) / (2 * q) * N * D = N * D / 2 - N * E := by rw [hDE]; field_simp
    rw [e2]
    linear_combination ((N : ℝ) / 2) * h1 - (1 / 2 : ℝ) * h2
  · have e3 : (2 * N / q - (N - 2 * s)) * D = 2 * N * E - (N - 2 * s) * D := by
      rw [hDE]; field_simp
    rw [e3]
    linear_combination (-(N - 2 * s)) * h1 + h2
  · rw [hkd]; exact div_pos hnum hden
  · rw [hPhi]
    have h1k : 0 < 1 + kexp N s q := by
      rw [hk]; apply div_pos _ hden; nlinarith
    have : 0 ≤ (1 + s) / (2 * s) * (1 + kexp N s q) * B := by positivity
    linarith
