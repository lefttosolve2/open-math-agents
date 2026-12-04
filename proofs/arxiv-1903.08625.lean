import OMAStatements.S_arxiv_1903_08625
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_08625.main := by
  refine ⟨?_, ?_⟩
  · intro x
    refine ⟨2, 1, fun q => Part.some q, by norm_num, by norm_num, Partrec.some, ?_⟩
    intro q hq
    refine ⟨q, Part.mem_some q, hq, ?_⟩
    have h : 0 < (x : ℝ) - OMA.S_arxiv_1903_08625.value q := sub_pos.mpr hq
    rw [pow_one]
    push_cast
    linarith
  · rintro x y z ⟨d₁, k₁, f₁, hd₁, hk₁, hf₁, h₁⟩ ⟨d₂, k₂, f₂, hd₂, hk₂, hf₂, h₂⟩
    have hg : Partrec₂ (fun (_ : ℤ × ℕ) (r : ℤ × ℕ) => f₁ r) := hf₁.comp Computable.snd
    refine ⟨d₁ ^ k₂ * d₂, k₁ * k₂, fun q => (f₂ q).bind f₁,
      Nat.mul_pos (pow_pos hd₁ k₂) hd₂, Nat.mul_pos hk₁ hk₂, hf₂.bind hg, ?_⟩
    intro q hq
    obtain ⟨r, hr, hry, hrineq⟩ := h₂ q hq
    obtain ⟨s, hs, hsx, hsineq⟩ := h₁ r hry
    refine ⟨s, Part.mem_bind hr hs, hsx, ?_⟩
    have hpos : 0 < (x : ℝ) - OMA.S_arxiv_1903_08625.value s := sub_pos.mpr hsx
    have hd₁' : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁
    have hk₂' : k₂ ≠ 0 := by omega
    calc ((x : ℝ) - OMA.S_arxiv_1903_08625.value s) ^ (k₁ * k₂)
        = (((x : ℝ) - OMA.S_arxiv_1903_08625.value s) ^ k₁) ^ k₂ := pow_mul _ _ _
      _ < ((d₁ : ℝ) * ((y : ℝ) - OMA.S_arxiv_1903_08625.value r)) ^ k₂ :=
          pow_lt_pow_left₀ hsineq (pow_nonneg hpos.le _) hk₂'
      _ = (d₁ : ℝ) ^ k₂ * ((y : ℝ) - OMA.S_arxiv_1903_08625.value r) ^ k₂ := mul_pow _ _ _
      _ < (d₁ : ℝ) ^ k₂ * ((d₂ : ℝ) * ((z : ℝ) - OMA.S_arxiv_1903_08625.value q)) :=
          mul_lt_mul_of_pos_left hrineq (pow_pos hd₁' _)
      _ = ((d₁ ^ k₂ * d₂ : ℕ) : ℝ) * ((z : ℝ) - OMA.S_arxiv_1903_08625.value q) := by
          push_cast
          ring
