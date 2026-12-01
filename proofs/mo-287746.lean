import OMAStatements.S_mo_287746
open OMA.S_mo_287746

theorem OMA.solution : type_of% @OMA.S_mo_287746.main := by
  constructor
  · intro S inst a
    have localize : ∀ b : S, StronglyRegular b → LocalUnit b := by
      intro b ⟨x, y, hx, hy⟩
      let e := b * x
      have he : y * b = e := by
        calc
          y * b = y * (b * b * x) := congrArg (y * ·) hx
          _ = (y * (b * b)) * x := by simp only [mul_assoc]
          _ = e := by rw [← hy]
      have heb : e * b = b := by rw [← he, mul_assoc, ← hy]
      have hbe : b * e = b := by exact (mul_assoc b b x).symm.trans hx.symm
      have hee : e * e = e := by
        change e * (b * x) = e
        rw [← mul_assoc, heb]
      have hc : y * e = e * x := by
        change y * (b * x) = e * x
        rw [← mul_assoc, he]
      refine ⟨e, y * e, hee, heb, hbe, ?_, ?_, ?_, ?_⟩
      · rw [hc, ← mul_assoc, hee]
      · rw [mul_assoc, hee]
      · rw [hc, ← mul_assoc, hbe]
      · rw [mul_assoc, heb, he]
    constructor
    · constructor
      · rintro ⟨b, hi, hr⟩
        exact ⟨b, hi, localize b hr⟩
      · rintro ⟨b, hi, e, c, hee, heb, hbe, hec, hce, hbc, hcb⟩
        refine ⟨b, hi, c, c, ?_, ?_⟩
        · rw [mul_assoc, hbc, hbe]
        · rw [← mul_assoc, hcb, heb]
    · rintro ⟨b, hi, hb⟩
      exact ⟨b, hi, b, b, by rw [hb, hb], by rw [hb, hb]⟩
  · refine ⟨ℚ, inferInstance, 2, ?_, ?_⟩
    · refine ⟨1/2, ?_, ?_⟩
      · constructor <;> norm_num
      · refine ⟨2, 2, ?_, ?_⟩
        · norm_num
        · norm_num
    · rintro ⟨b, ⟨h, h'⟩, hb⟩
      have : b = (1/2 : ℚ) := by linarith
      rw [this] at hb
      norm_num at hb
