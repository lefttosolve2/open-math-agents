import OMAStatements.S_mo_436106
import Mathlib

namespace Aux436106
open scoped nonZeroDivisors
open NumberField OMA.S_mo_436106

theorem gen (K : Type*) [Field K] [NumberField K] :
    narrowClassNumber K = NumberField.classNumber K ↔ unitsRealizeElementSigns K := by
  have hle : (positiveElements K).map (toPrincipalIdeal (𝓞 K) K) ≤
      (toPrincipalIdeal (𝓞 K) K).range := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  have hcard : NumberField.classNumber K = (toPrincipalIdeal (𝓞 K) K).range.index := by
    unfold NumberField.classNumber
    rw [Subgroup.index_eq_card, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (ClassGroup.equiv K).toEquiv
  have hmul := Subgroup.relIndex_mul_index hle
  have hiff : (toPrincipalIdeal (𝓞 K) K).range ≤
      (positiveElements K).map (toPrincipalIdeal (𝓞 K) K) ↔ unitsRealizeElementSigns K := by
    constructor
    · intro h x
      obtain ⟨y, hy, hxy⟩ := h ⟨x, rfl⟩
      rw [toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal] at hxy
      obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hxy.symm
      refine ⟨u, fun v => ?_⟩
      rw [hu]
      exact hy v
    · intro h I hI
      obtain ⟨x, rfl⟩ := hI
      obtain ⟨u, hu⟩ := h x
      refine ⟨Units.map (algebraMap (𝓞 K) K).toMonoidHom u * x, ?_, ?_⟩
      · intro v
        have h1 := hu v
        simpa [Units.smul_def, Algebra.smul_def] using h1
      · rw [toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal]
        apply FractionalIdeal.spanSingleton_eq_spanSingleton.mpr
        refine ⟨u⁻¹, ?_⟩
        simp [Units.smul_def, Algebra.smul_def]
  unfold narrowClassNumber
  rw [hcard, ← hiff]
  constructor
  · intro h
    have hne : (toPrincipalIdeal (𝓞 K) K).range.index ≠ 0 := by
      rw [← hcard]
      exact NumberField.classNumber_ne_zero K
    have h2 := hmul
    rw [h] at h2
    have h1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne) (h2.trans (one_mul _).symm)
    exact Subgroup.relIndex_eq_one.mp h1
  · intro h
    rw [le_antisymm hle h]

end Aux436106

theorem OMA.solution : type_of% @OMA.S_mo_436106.main := by
  intro p hp ζ hζ
  exact @Aux436106.gen (OMA.S_mo_436106.realCyclo ζ) _ (OMA.S_mo_436106.realNumberField hp hζ)
