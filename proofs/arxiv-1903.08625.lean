import OMAStatements.S_arxiv_1903_08625

namespace OMA.P_arxiv_1903_08625
open OMA.S_arxiv_1903_08625

theorem solution :
    (∀ x : {x : ℝ // LeftCE x}, QuasiSolovay x x) ∧
    (∀ x y z : {x : ℝ // LeftCE x},
      QuasiSolovay x y → QuasiSolovay y z → QuasiSolovay x z) := by
  constructor
  · intro x
    refine ⟨2, 1, Part.some, by omega, by omega, Partrec.some, fun q hq => ?_⟩
    refine ⟨q, Part.mem_some q, hq, ?_⟩
    have hpos : 0 < x.val - value q := sub_pos.mpr hq
    norm_num
    linarith
  · rintro x y z ⟨d₁, k₁, f₁, hd₁, hk₁, hf₁, hspec₁⟩ ⟨d₂, k₂, f₂, hd₂, hk₂, hf₂, hspec₂⟩
    refine ⟨d₁ ^ k₂ * d₂, k₁ * k₂, fun q => (f₂ q).bind (fun r => f₁ r),
      by positivity, by positivity, ?_, fun q hq => ?_⟩
    · exact hf₂.bind (hf₁.comp Computable.snd)
    · obtain ⟨r, hr_mem, hr_lt, hr_ineq⟩ := hspec₂ q hq
      obtain ⟨s, hs_mem, hs_lt, hs_ineq⟩ := hspec₁ r hr_lt
      refine ⟨s, Part.mem_bind hr_mem hs_mem, hs_lt, ?_⟩
      have hpos1 : 0 < x.val - value s := sub_pos.mpr hs_lt
      have hpos2 : 0 < y.val - value r := sub_pos.mpr hr_lt
      have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr hd₁
      have hpow_lt : ((x.val - value s) ^ k₁) ^ k₂ < ((d₁ : ℝ) * (y.val - value r)) ^ k₂ :=
        pow_lt_pow_left₀ hs_ineq (pow_nonneg hpos1.le k₁) hk₂.ne'
      rw [← pow_mul, mul_pow] at hpow_lt
      have hmul_lt : (d₁ : ℝ) ^ k₂ * (y.val - value r) ^ k₂ <
          (d₁ : ℝ) ^ k₂ * ((d₂ : ℝ) * (z.val - value q)) :=
        mul_lt_mul_of_pos_left hr_ineq (pow_pos hd1_pos k₂)
      have hcast : ((d₁ ^ k₂ * d₂ : ℕ) : ℝ) * (z.val - value q) =
          (d₁ : ℝ) ^ k₂ * ((d₂ : ℝ) * (z.val - value q)) := by
        push_cast; ring
      rw [hcast]
      exact lt_trans hpow_lt hmul_lt

end OMA.P_arxiv_1903_08625

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_08625.main := OMA.P_arxiv_1903_08625.solution
