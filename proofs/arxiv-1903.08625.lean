import OMAStatements.S_arxiv_1903_08625

open OMA.S_arxiv_1903_08625

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_08625.main := by
  constructor
  · intro ⟨x, _⟩
    refine ⟨2, 1, fun q => Part.some q, by norm_num, by norm_num, Computable.id.partrec, ?_⟩
    intro q hq
    refine ⟨q, Part.mem_some q, hq, ?_⟩
    norm_num
    linarith
  · intro ⟨x, _⟩ ⟨y, _⟩ ⟨z, _⟩ hxy hyz
    rcases hxy with ⟨d₁, k₁, f₁, hd₁, hk₁, hf₁, h₁⟩
    rcases hyz with ⟨d₂, k₂, f₂, hd₂, hk₂, hf₂, h₂⟩
    refine ⟨d₁ ^ k₂ * d₂, k₁ * k₂, fun q => (f₂ q).bind f₁,
      Nat.mul_pos (pow_pos hd₁ k₂) hd₂, Nat.mul_pos hk₁ hk₂,
      hf₂.bind (hf₁.comp Computable.snd), ?_⟩
    intro q hqz
    obtain ⟨r₂, hr₂_mem, hr₂_lt, hr₂_ineq⟩ := h₂ q hqz
    obtain ⟨r₁, hr₁_mem, hr₁_lt, hr₁_ineq⟩ := h₁ r₂ hr₂_lt
    refine ⟨r₁, Part.mem_bind_iff.mpr ⟨r₂, hr₂_mem, hr₁_mem⟩, hr₁_lt, ?_⟩
    have hdiff_x : 0 < x - value r₁ := sub_pos.mpr hr₁_lt
    have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr hd₁
    have hpow1 : ((x - value r₁) ^ k₁) ^ k₂ < ((d₁ : ℝ) * (y - value r₂)) ^ k₂ :=
      pow_lt_pow_left₀ hr₁_ineq (pow_nonneg hdiff_x.le k₁) (by omega)
    have hpow2 : (d₁ : ℝ) ^ k₂ * (y - value r₂) ^ k₂ <
        (d₁ : ℝ) ^ k₂ * ((d₂ : ℝ) * (z - value q)) :=
      mul_lt_mul_of_pos_left hr₂_ineq (pow_pos hd1_pos k₂)
    calc (x - value r₁) ^ (k₁ * k₂)
        = ((x - value r₁) ^ k₁) ^ k₂ := pow_mul _ _ _
      _ < ((d₁ : ℝ) * (y - value r₂)) ^ k₂ := hpow1
      _ = (d₁ : ℝ) ^ k₂ * (y - value r₂) ^ k₂ := mul_pow _ _ _
      _ < (d₁ : ℝ) ^ k₂ * ((d₂ : ℝ) * (z - value q)) := hpow2
      _ = ((d₁ ^ k₂ * d₂ : ℕ) : ℝ) * (z - value q) := by push_cast; ring
