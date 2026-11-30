import OMAStatements.S_arxiv_1903_08625
import Mathlib

open OMA.S_arxiv_1903_08625

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_08625.main := by
  constructor
  · intro x
    refine ⟨2, 1, fun q => Part.some q, by omega, by omega, Computable.id.partrec, ?_⟩
    intro q hq
    refine ⟨q, Part.mem_some q, hq, ?_⟩
    simp only [pow_one, Nat.cast_ofNat]
    linarith
  · intro x y z ⟨d₁, k₁, f₁, hd₁, hk₁, hf₁, h₁⟩ ⟨d₂, k₂, f₂, hd₂, hk₂, hf₂, h₂⟩
    refine ⟨d₁ ^ k₂ * d₂, k₁ * k₂, fun q => (f₂ q).bind f₁,
      Nat.mul_pos (Nat.pow_pos hd₁) hd₂, Nat.mul_pos hk₁ hk₂,
      hf₂.bind (hf₁.comp Computable.snd.partrec), ?_⟩
    intro q hq
    obtain ⟨s, hs_mem, hs_lt, hs_ineq⟩ := h₂ q hq
    obtain ⟨r, hr_mem, hr_lt, hr_ineq⟩ := h₁ s hs_lt
    refine ⟨r, Part.mem_bind hs_mem hr_mem, hr_lt, ?_⟩
    have hxr_nonneg : 0 ≤ (x.1 - value r) ^ k₁ := pow_nonneg (by linarith) _
    have hstep1 : ((x.1 - value r) ^ k₁) ^ k₂ < ((d₁ : ℝ) * (y.1 - value s)) ^ k₂ :=
      pow_lt_pow_left₀ hr_ineq hxr_nonneg (by omega)
    have hd1_pos : (0 : ℝ) < (d₁ : ℝ) ^ k₂ := pow_pos (by exact_mod_cast hd₁) _
    have hstep2 : (d₁ : ℝ) ^ k₂ * (y.1 - value s) ^ k₂ <
        (d₁ : ℝ) ^ k₂ * ((d₂ : ℝ) * (z.1 - value q)) :=
      mul_lt_mul_of_pos_left hs_ineq hd1_pos
    calc
      (x.1 - value r) ^ (k₁ * k₂) = ((x.1 - value r) ^ k₁) ^ k₂ := pow_mul _ _ _
      _ < ((d₁ : ℝ) * (y.1 - value s)) ^ k₂ := hstep1
      _ = (d₁ : ℝ) ^ k₂ * (y.1 - value s) ^ k₂ := mul_pow _ _ _
      _ < (d₁ : ℝ) ^ k₂ * ((d₂ : ℝ) * (z.1 - value q)) := hstep2
      _ = ((d₁ ^ k₂ * d₂ : ℕ) : ℝ) * (z.1 - value q) := by push_cast; ring
