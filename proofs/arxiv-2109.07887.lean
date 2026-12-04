import OMAStatements.S_arxiv_2109_07887

namespace OMA.P_arxiv_2109_07887

open OMA.S_arxiv_2109_07887

theorem solution : type_of% @OMA.S_arxiv_2109_07887.main := by
  intro V _ _ J R hJ hskew1 hskew2 hbianchi hK1 hK2
  have hdecomp : ∀ x y : V, R x (J x) y (J y) = R x y x y + R (J x) y (J x) y := by
    intro x y
    have hb := hbianchi x (J x) y (J y)
    have h1 : R (J x) y x (J y) = -R (J x) y (J x) y := by
      rw [← hK2 (J x) y x (J y), hJ y, map_neg]
    have h2 : R y x (J x) (J y) = -R x y x y := by
      rw [hK2 y x x y, hskew1 y x x y]
    linarith
  have hdiag : ∀ x z w : V, R x x z w = 0 := by
    intro x z w
    have h := hskew1 x x z w
    linarith
  have hcol : ∀ (x : V) (a : ℝ), R x (a • x) x (a • x) = 0 := by
    intro x a
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hdiag, mul_zero]
  have hJx_ne : ∀ x : V, x ≠ 0 → J x ≠ 0 := by
    intro x hx h0
    have h1 : J (J x) = 0 := by rw [h0, map_zero]
    rw [hJ x] at h1
    exact hx (neg_eq_zero.mp h1)
  have hnot_both_dep : ∀ x y : V, x ≠ 0 → y ≠ 0 →
      (∃ a : ℝ, y = a • x) → ¬ (∃ b : ℝ, y = b • J x) := by
    rintro x y hx hy ⟨a, rfl⟩ ⟨b, hb⟩
    have h1 : J (a • x) = J (b • J x) := congrArg J hb
    rw [map_smul, map_smul, hJ x, smul_neg] at h1
    have ha0 : a ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hy; exact hy rfl
    have hb0 : b ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hb; exact hy hb
    have h2 : (a * a + b * b) • x = 0 := by
      calc (a * a + b * b) • x
          = a • (a • x) + b • (b • x) := by rw [add_smul, mul_smul, mul_smul]
        _ = a • (b • J x) + b • (b • x) := by rw [hb]
        _ = b • (a • J x) + b • (b • x) := by rw [smul_comm]
        _ = b • (-(b • x)) + b • (b • x) := by rw [h1]
        _ = 0 := by rw [smul_neg, neg_add_cancel]
    have hpos : a * a + b * b ≠ 0 := by
      have ha2 : 0 < a * a := mul_self_pos.mpr ha0
      have hb2 : 0 < b * b := mul_self_pos.mpr hb0
      linarith
    exact hx ((smul_eq_zero.mp h2).resolve_left hpos)
  constructor
  · intro hsec x y hx hy
    rw [hdecomp x y]
    have h1 : R x y x y ≤ 0 := by
      by_cases hdep : ∃ a : ℝ, y = a • x
      · obtain ⟨a, rfl⟩ := hdep; rw [hcol]
      · exact hsec x y hx hdep
    have h2 : R (J x) y (J x) y ≤ 0 := by
      by_cases hdep : ∃ b : ℝ, y = b • J x
      · obtain ⟨b, rfl⟩ := hdep; rw [hcol]
      · exact hsec (J x) y (hJx_ne x hx) hdep
    linarith
  · intro hsec x y hx hy
    rw [hdecomp x y]
    by_cases hdep : ∃ a : ℝ, y = a • x
    · have h1 : R x y x y = 0 := by
        obtain ⟨a, rfl⟩ := hdep; exact hcol x a
      have h2 : R (J x) y (J x) y < 0 :=
        hsec (J x) y (hJx_ne x hx) (hnot_both_dep x y hx hy hdep)
      linarith
    · have h1 : R x y x y < 0 := hsec x y hx hdep
      have h2 : R (J x) y (J x) y ≤ 0 := by
        by_cases hdep2 : ∃ b : ℝ, y = b • J x
        · obtain ⟨b, rfl⟩ := hdep2; rw [hcol]
        · exact (hsec (J x) y (hJx_ne x hx) hdep2).le
      linarith

end OMA.P_arxiv_2109_07887

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07887.main :=
  OMA.P_arxiv_2109_07887.solution
