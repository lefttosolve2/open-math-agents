import OMAStatements.S_mo_179738

namespace OMA.P_mo_179738

open OMA.S_mo_179738

theorem solution : type_of% @OMA.S_mo_179738.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c ⟨ha, hab, hbc, hc⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      dsimp only [plateau]
      split_ifs <;> linarith
    · dsimp only [plateau]; norm_num
    · dsimp only [plateau]; norm_num
  · intro a b c d e f ⟨ha, hab, hbc, hc⟩ ⟨hd, hde, hef, hf⟩
    refine ⟨⟨by positivity, mul_le_mul hab hde (by linarith) (by linarith),
        mul_le_mul hbc hef (by linarith) (by linarith),
        by nlinarith⟩, fun x => ?_⟩
    dsimp only [plateau]
    split_ifs <;> ring
  · intro a b c ⟨ha, hab, hbc, hc⟩
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun x => ?_⟩
    dsimp only [plateau]
    split_ifs <;> linarith
  · rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    have ha := congrFun h (3 / 10 : ℝ)
    have hb := congrFun h (1 / 2 : ℝ)
    have hc := congrFun h (7 / 10 : ℝ)
    dsimp only [plateau] at ha hb hc
    norm_num at ha hb hc
    simp only [ha, hb, hc]

end OMA.P_mo_179738

theorem OMA.solution : type_of% @OMA.S_mo_179738.main :=
  OMA.P_mo_179738.solution
