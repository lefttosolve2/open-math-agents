import OMAReductions.R_oeis_a296179_R1

open OMA.S_oeis_a296179

-- On the unit interval, sin(arctan x) = x / sqrt(1 + x²) ≥ x/2.
-- The chord bound sin θ ≤ θ converts this to a lower bound for arctan.
private lemma half_le_angle {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    x / 2 ≤ Real.arctan x := by
  have hs : Real.sqrt (1 + x ^ 2) ≤ 2 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx₁) (show 0 ≤ 1 + x by linarith)]
  calc
    x / 2 ≤ x / Real.sqrt (1 + x ^ 2) :=
      div_le_div_of_nonneg_left hx (by positivity) hs
    _ = Real.sin (Real.arctan x) := (Real.sin_arctan x).symm
    _ ≤ Real.arctan x := Real.sin_le (Real.arctan_nonneg.mpr hx)

theorem OMA.solution : OMA.R_oeis_a296179_R1.H1 := by
  intro m hm
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith
  have hinv : 1 / (m : ℝ) ≤ 1 := (div_le_one hm₀).mpr hm₁
  have each (j : ℕ) (hj : j ∈ Finset.Icc 1 (m ^ 2)) :
      (1 / (m : ℝ)) / 2 ≤ alpha j := by
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    have hs : Real.sqrt j ≤ m := (Real.sqrt_le_iff).mpr
      ⟨hm₀.le, by exact_mod_cast hj₂⟩
    apply (half_le_angle (by positivity) hinv).trans
    apply Real.arctan_strictMono.monotone
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hj₁)) hs
  calc
    (m : ℝ) / 2 = ∑ _j ∈ Finset.Icc 1 (m ^ 2), (1 / (m : ℝ)) / 2 := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_pow]
      field_simp
    _ ≤ phi (m ^ 2 + 1) := by
      simpa only [phi, Nat.add_sub_cancel] using Finset.sum_le_sum each
