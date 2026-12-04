import OMAStatements.S_mo_139639

theorem OMA.solution : type_of% @OMA.S_mo_139639.main := by
  intro a c b₁ b₂ b₃ b₄ hac
  dsimp only
  let l := (b₄-b₁)/(a-c)
  let u := (b₃-b₂)/(a-c)
  constructor
  · rintro ⟨x,y,h₁,h₂,h₃,h₄⟩
    have hl : b₄ - b₁ < (x:ℝ)*(a-c) := by linarith
    have hu : (x:ℝ)*(a-c) < b₃ - b₂ := by linarith
    have hx : min l u < (x:ℝ) ∧ (x:ℝ) < max l u := by
      rcases lt_or_gt_of_ne hac with h | h
      · have hd : a-c < 0 := sub_neg.mpr h
        exact ⟨(min_le_right _ _).trans_lt ((div_lt_iff_of_neg hd).mpr (by simpa [mul_comm] using hu)),
          ((lt_div_iff_of_neg hd).mpr (by simpa [mul_comm] using hl)).trans_le (le_max_left _ _)⟩
      · have hd : 0 < a-c := sub_pos.mpr h
        exact ⟨(min_le_left _ _).trans_lt ((div_lt_iff₀ hd).mpr (by simpa [mul_comm] using hl)),
          ((lt_div_iff₀ hd).mpr (by simpa [mul_comm] using hu)).trans_le (le_max_right _ _)⟩
    have hxl := Int.floor_lt.mpr hx.1
    have hxu := Int.lt_ceil.mpr hx.2
    let m := max (a*x+b₂) (c*x+b₄)
    have hym : m < (y:ℝ) := max_lt h₂ h₄
    have hyf : ⌊m⌋ + 1 ≤ y := by
      have h := Int.floor_lt.mpr hym
      omega
    have hyf' : ((⌊m⌋ + 1 : ℤ) : ℝ) ≤ (y:ℝ) := by exact_mod_cast hyf
    refine ⟨x, Finset.mem_Icc.mpr ?_, hyf'.trans_lt (lt_min h₁ h₃)⟩
    change ⌊min l u⌋ + 1 ≤ x ∧ x ≤ ⌈max l u⌉ - 1
    omega
  · rintro ⟨x,_,hx⟩
    let m := max (a*x+b₂) (c*x+b₄)
    let y := ⌊m⌋ + 1
    have h : m < (y:ℝ) := by
      simpa [y, Int.cast_add] using Int.lt_floor_add_one m
    have hx' : (y:ℝ) < min (a*x+b₁) (c*x+b₃) := hx
    exact ⟨x,y,hx'.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt h,
      hx'.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt h⟩
