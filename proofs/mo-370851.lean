import OMAStatements.S_mo_370851

open OMA.S_mo_370851

private lemma mo370851_factor (X Y : ℂ) (h : X^2 + Y^2 = 0) :
    X = Y * Complex.I ∨ X = -(Y * Complex.I) := by
  have hp : (X - Y * Complex.I) * (X + Y * Complex.I) = 0 := by
    calc
      _ = X^2 - Y^2 * Complex.I^2 := by ring
      _ = 0 := by rw [Complex.I_sq, mul_neg_one, sub_neg_eq_add, h]
  rcases mul_eq_zero.mp hp with hp | hp
  · exact Or.inl (sub_eq_zero.mp hp)
  · right
    linear_combination hp

theorem OMA.solution : type_of% @OMA.S_mo_370851.main := by
  intro a b c d e f g h k hdet
  constructor
  · intro hconic
    have hz := (hconic 0 0 1).mp (by norm_num)
    have hcfC : (c : ℂ)^2 + (f : ℂ)^2 = 0 := by simpa using hz
    have hcf : c^2 + f^2 = 0 := by exact_mod_cast hcfC
    have hc : c = 0 := by
      by_contra hn
      nlinarith [sq_pos_of_ne_zero hn, sq_nonneg f]
    have hf : f = 0 := by
      by_contra hn
      nlinarith [sq_pos_of_ne_zero hn, sq_nonneg c]
    have hk : k ≠ 0 := by
      intro hk
      apply hdet
      simp [hc, hf, hk]
    have hn : 0 < a^2 + b^2 := by
      by_contra! hnonpos
      have ha : a = 0 := by
        by_contra hne
        nlinarith [sq_pos_of_ne_zero hne, sq_nonneg b]
      have hb : b = 0 := by
        by_contra hne
        nlinarith [sq_pos_of_ne_zero hne, sq_nonneg a]
      exact hdet (by simp [hc, ha, hb])
    have hi := (hconic 1 Complex.I 0).mp (by rw [Complex.I_sq]; norm_num)
    have hi' : ((a : ℂ) + b * Complex.I)^2 + ((d : ℂ) + e * Complex.I)^2 = 0 := by
      simpa using hi
    have hblock : (a = e ∧ d = -b) ∨ (a = -e ∧ d = b) := by
      rcases mo370851_factor _ _ hi' with heq | heq
      · have hre := congrArg Complex.re heq
        have him := congrArg Complex.im heq
        simp [Complex.mul_re, Complex.mul_im] at hre him
        exact Or.inr ⟨hre, him.symm⟩
      · have hre := congrArg Complex.re heq
        have him := congrArg Complex.im heq
        simp [Complex.mul_re, Complex.mul_im] at hre him
        exact Or.inl ⟨hre, by linarith⟩
    refine ⟨hc, hf, hk, div_pos hn (sq_pos_of_ne_zero hk), hblock, ?_⟩
    intro u v U V
    rcases hblock with ⟨he, hd⟩ | ⟨he, hd⟩
    · rw [← he, hd]
      field_simp [hk] <;> ring
    · have he' : e = -a := by linarith
      rw [he', hd]
      field_simp [hk] <;> ring
  · rintro ⟨hc, hf, hk, hpos, hblock, _⟩ x y z
    have hn : a^2 + b^2 ≠ 0 := by
      intro hn
      simp [hn] at hpos
    have hnC : (a : ℂ)^2 + (b : ℂ)^2 ≠ 0 := by exact_mod_cast hn
    have heq : ((a : ℂ)*x+b*y+c*z)^2+((d : ℂ)*x+e*y+f*z)^2 =
        ((a : ℂ)^2+(b : ℂ)^2)*(x^2+y^2) := by
      rw [hc, hf]
      rcases hblock with ⟨he, hd⟩ | ⟨he, hd⟩
      · rw [← he, hd]
        push_cast
        ring
      · have he' : e = -a := by linarith
        rw [he', hd]
        push_cast
        ring
    rw [heq, mul_eq_zero]
    simp [hnC]
