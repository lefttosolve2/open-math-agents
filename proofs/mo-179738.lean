import OMAStatements.S_mo_179738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_179738.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c h
    obtain ⟨h0, h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      simp only [OMA.S_mo_179738.plateau]
      split_ifs <;> linarith
    · simp only [OMA.S_mo_179738.plateau]
      split_ifs <;> first | rfl | (exfalso; linarith)
    · simp only [OMA.S_mo_179738.plateau]
      split_ifs <;> first | rfl | (exfalso; linarith)
  · intro a b c d e f h h'
    obtain ⟨h0, h1, h2, h3⟩ := h
    obtain ⟨k0, k1, k2, k3⟩ := h'
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact mul_nonneg h0 k0
    · exact mul_le_mul h1 k1 k0 (le_trans h0 h1)
    · exact mul_le_mul h2 k2 (le_trans k0 k1) (le_trans h0 (le_trans h1 h2))
    · have hc : 0 ≤ c := le_trans h0 (le_trans h1 h2)
      have hf : 0 ≤ f := le_trans k0 (le_trans k1 k2)
      nlinarith [mul_nonneg hc hf, mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr k3),
        mul_nonneg hc (sub_nonneg.mpr k3)]
    · intro x
      simp only [OMA.S_mo_179738.plateau]
      split_ifs <;> first | ring1 | (exfalso; linarith)
  · intro a b c h
    obtain ⟨h0, h1, h2, h3⟩ := h
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
    intro x
    simp only [OMA.S_mo_179738.plateau]
    split_ifs <;> first | ring1 | (exfalso; linarith)
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only at h
    have ha := congrFun h (3 / 10)
    have hb := congrFun h (1 / 2)
    have hc := congrFun h (7 / 10)
    simp only [OMA.S_mo_179738.plateau] at ha hb hc
    norm_num at ha hb hc
    rw [ha, hb, hc]
