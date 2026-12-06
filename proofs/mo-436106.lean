import OMAStatements.S_mo_436106

namespace OMA.X_mo_436106

open scoped nonZeroDivisors
open NumberField OMA.S_mo_436106

theorem general (K : Type*) [Field K] [NumberField K] :
    narrowClassNumber K = NumberField.classNumber K ↔ unitsRealizeElementSigns K := by
  have h1 : NumberField.classNumber K = (toPrincipalIdeal (𝓞 K) K).range.index := by
    rw [Subgroup.index_eq_card, NumberField.classNumber, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (ClassGroup.equiv K).toEquiv
  have h2 : (positiveElements K).map (toPrincipalIdeal (𝓞 K) K) ≤
      (toPrincipalIdeal (𝓞 K) K).range := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  have h3 := Subgroup.relIndex_mul_index h2
  have h4 : (toPrincipalIdeal (𝓞 K) K).range.index ≠ 0 := by
    rw [← h1]; exact NumberField.classNumber_ne_zero K
  have h5 : narrowClassNumber K = NumberField.classNumber K ↔
      (toPrincipalIdeal (𝓞 K) K).range ≤ (positiveElements K).map (toPrincipalIdeal (𝓞 K) K) := by
    rw [← Subgroup.relIndex_eq_one, h1]
    unfold narrowClassNumber
    rw [← h3]
    constructor
    · intro h
      have h' : ((positiveElements K).map (toPrincipalIdeal (𝓞 K) K)).relIndex
          (toPrincipalIdeal (𝓞 K) K).range * (toPrincipalIdeal (𝓞 K) K).range.index =
          1 * (toPrincipalIdeal (𝓞 K) K).range.index := by rw [h, one_mul]
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h4) h'
    · intro h
      rw [h, one_mul]
  rw [h5]
  constructor
  · intro h x
    obtain ⟨y, hy, hyx⟩ := h ⟨x, rfl⟩
    rw [toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal] at hyx
    obtain ⟨z, hz⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hyx.symm
    refine ⟨z, fun v => ?_⟩
    rw [hz]
    exact hy v
  · rintro h _ ⟨x, rfl⟩
    obtain ⟨u, hu⟩ := h x
    have hy : ((Units.map (algebraMap (𝓞 K) K).toMonoidHom u * x : Kˣ) : K) = u • (x : K) := by
      simp [Units.smul_def, Algebra.smul_def]
    refine ⟨Units.map (algebraMap (𝓞 K) K).toMonoidHom u * x, ?_, ?_⟩
    · intro v
      show 0 < v ((Units.map (algebraMap (𝓞 K) K).toMonoidHom u * x : Kˣ) : K)
      rw [hy]
      exact hu v
    · rw [toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal, hy]
      exact (FractionalIdeal.spanSingleton_eq_spanSingleton.mpr ⟨u, rfl⟩).symm

end OMA.X_mo_436106

theorem OMA.solution : type_of% @OMA.S_mo_436106.main := by
  intro p hp ζ hζ
  exact @OMA.X_mo_436106.general (OMA.S_mo_436106.realCyclo ζ) _
    (OMA.S_mo_436106.realNumberField hp hζ)
