import OMAStatements.S_mo_385743
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_385743.main := by
  intro m hm
  have hcancel : ∀ a b : ZMod 0, m * a = m * b → a = b := by
    intro a b h
    have hm' : (m : ℤ) ≠ 0 := hm
    have h' : (m : ℤ) * (a : ℤ) = (m : ℤ) * (b : ℤ) := h
    exact (mul_left_cancel₀ hm' h' : (a : ℤ) = (b : ℤ))
  refine ⟨MonoidHom.mk' (fun g => match g with
      | DihedralGroup.r z => DihedralGroup.r (m * z)
      | DihedralGroup.sr z => DihedralGroup.sr (m * z)) ?_, ?_, fun z => rfl, fun z => rfl⟩
  · rintro (a | a) (b | b) <;> simp [mul_add, mul_sub]
  · rintro (a | a) (b | b) h
    · have h2 : DihedralGroup.r (m * a) = DihedralGroup.r (m * b) := h
      rw [hcancel a b (DihedralGroup.r.inj h2)]
    · have h2 : DihedralGroup.r (m * a) = DihedralGroup.sr (m * b) := h
      exact absurd h2 (by simp)
    · have h2 : DihedralGroup.sr (m * a) = DihedralGroup.r (m * b) := h
      exact absurd h2 (by simp)
    · have h2 : DihedralGroup.sr (m * a) = DihedralGroup.sr (m * b) := h
      rw [hcancel a b (DihedralGroup.sr.inj h2)]
