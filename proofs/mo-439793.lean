import OMAStatements.S_mo_439793
import Mathlib

namespace MO439793

theorem nz_ne (v w : Fin 2 → ZMod 2)
    (h : LinearIndependent (ZMod 2) (![v, w] : Fin 2 → Fin 2 → ZMod 2)) :
    v ≠ 0 ∧ v ≠ w := by
  rw [LinearIndependent.pair_iff] at h
  refine ⟨fun hv => ?_, fun hvw => ?_⟩
  · have := h 1 0 (by simp [hv])
    exact one_ne_zero this.1
  · subst hvw
    have h2 : (1 : ZMod 2) • v + (1 : ZMod 2) • v = 0 := by
      rw [← add_smul]
      have : (1 : ZMod 2) + 1 = 0 := by decide
      rw [this, zero_smul]
    have := h 1 1 h2
    exact one_ne_zero this.1

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
theorem finite_fact : ∀ a b c d : Fin 2 → ZMod 2,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False := by
  decide

end MO439793

theorem OMA.solution : type_of% @OMA.S_mo_439793.main := by
  rintro ⟨A, hA⟩
  have h01 := MO439793.nz_ne _ _ (hA 0 1 (by decide))
  have h02 := MO439793.nz_ne _ _ (hA 0 2 (by decide))
  have h03 := MO439793.nz_ne _ _ (hA 0 3 (by decide))
  have h12 := MO439793.nz_ne _ _ (hA 1 2 (by decide))
  have h13 := MO439793.nz_ne _ _ (hA 1 3 (by decide))
  have h23 := MO439793.nz_ne _ _ (hA 2 3 (by decide))
  have h30 := MO439793.nz_ne _ _ (hA 3 0 (by decide))
  exact MO439793.finite_fact _ _ _ _ h01.1 h12.1 h23.1 h30.1 h01.2 h02.2 h03.2 h12.2 h13.2 h23.2
