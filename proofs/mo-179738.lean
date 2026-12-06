import OMAStatements.S_mo_179738

namespace OMA.P_mo_179738

open OMA.S_mo_179738

private lemma plateau_mono (a b c : ℝ) (h : Heights a b c) : Monotone (plateau a b c) := by
  rcases h with ⟨ha0, hab, hbc, hc1⟩
  intro x y hxy
  dsimp [plateau]
  split_ifs <;> linarith

private lemma plateau_zero (a b c : ℝ) : plateau a b c 0 = 0 := by
  dsimp [plateau]
  rw [if_pos (by norm_num)]

private lemma plateau_one (a b c : ℝ) : plateau a b c 1 = 1 := by
  dsimp [plateau]
  rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]

private lemma heights_mul (a b c d e f : ℝ) (h1 : Heights a b c) (h2 : Heights d e f) :
    Heights (a * d) (b * e) (c * f) := by
  rcases h1 with ⟨ha0, hab, hbc, hc1⟩
  rcases h2 with ⟨hd0, hde, hef, hf1⟩
  have hb0 : 0 ≤ b := ha0.trans hab
  have hc0 : 0 ≤ c := hb0.trans hbc
  have he0 : 0 ≤ e := hd0.trans hde
  have hf0 : 0 ≤ f := he0.trans hef
  exact ⟨mul_nonneg ha0 hd0, mul_le_mul hab hde hd0 hb0,
    mul_le_mul hbc hef he0 hc0, mul_le_mul hc1 hf1 hf0 zero_le_one |>.trans_eq (one_mul 1)⟩

private lemma plateau_mul (a b c d e f x : ℝ) :
    plateau a b c x * plateau d e f x = plateau (a * d) (b * e) (c * f) x := by
  dsimp [plateau]
  split_ifs <;> ring

private lemma heights_refl (a b c : ℝ) (h : Heights a b c) :
    Heights (1 - c) (1 - b) (1 - a) := by
  rcases h with ⟨ha0, hab, hbc, hc1⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma plateau_refl (a b c x : ℝ) :
    1 - plateau a b c (1 - x) = plateau (1 - c) (1 - b) (1 - a) x := by
  dsimp [plateau]
  split_ifs <;> linarith

private lemma plateau_two_fifths (a b c : ℝ) : plateau a b c (2 / 5) = a := by
  dsimp [plateau]
  rw [if_neg (by norm_num), if_pos (by norm_num)]

private lemma plateau_half (a b c : ℝ) : plateau a b c (1 / 2) = b := by
  dsimp [plateau]
  rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]

private lemma plateau_three_fifths (a b c : ℝ) : plateau a b c (3 / 5) = c := by
  dsimp [plateau]
  rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]

private lemma plateau_inj :
    Function.Injective (fun p : ℝ × ℝ × ℝ => plateau p.1 p.2.1 p.2.2) := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  have h1 := congr_fun h (2 / 5 : ℝ)
  have h2 := congr_fun h (1 / 2 : ℝ)
  have h3 := congr_fun h (3 / 5 : ℝ)
  dsimp at h1 h2 h3
  rw [plateau_two_fifths, plateau_two_fifths] at h1
  rw [plateau_half, plateau_half] at h2
  rw [plateau_three_fifths, plateau_three_fifths] at h3
  simp [h1, h2, h3]

end OMA.P_mo_179738

open OMA.S_mo_179738 OMA.P_mo_179738 in
theorem OMA.solution : type_of% @OMA.S_mo_179738.main := by
  refine ⟨?_, ?_, ?_, plateau_inj⟩
  · intro a b c h
    exact ⟨plateau_mono a b c h, plateau_zero a b c, plateau_one a b c⟩
  · intro a b c d e f h1 h2
    exact ⟨heights_mul a b c d e f h1 h2, fun x => plateau_mul a b c d e f x⟩
  · intro a b c h
    exact ⟨heights_refl a b c h, fun x => plateau_refl a b c x⟩
