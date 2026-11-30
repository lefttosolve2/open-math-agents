import OMAStatements.S_arxiv_2007_14674

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_14674.main := by
  intro A _ _ B C S t hS hc
  dsimp only
  have hBt : B * t = t * B := (hc B).eq.symm
  have hSt : S * t = t * S := (hc S).eq.symm
  have hC : C = S * S - B * B := by rw [hS, add_sub_cancel_left]
  subst C
  constructor
  · have ht : (2 : ℚ) • (t * t - 2 * t * B - (S * S - B * B)) =
        ((t - (B + S)) * (t - (B - S)) + (t - (B - S)) * (t - (B + S))) := by
      simp only [two_smul, sub_mul, mul_sub, add_mul, mul_add, hBt, hSt]
      noncomm_ring
    rw [← ht, smul_smul]
    norm_num
  · intro hBS
    have hSB : S * B = B * S := hBS.eq.symm
    constructor <;>
      simp only [sub_mul, mul_sub, add_mul, mul_add, hBt, hSt, hSB] <;> noncomm_ring
