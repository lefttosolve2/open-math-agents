import OMAStatements.S_mo_430232
import Mathlib

open OMA.S_mo_430232 in
theorem OMA.solution : type_of% @OMA.S_mo_430232.main := by
  intro α G _ _ letter hsurj
  let L : Language α := {w : List α | evalWord letter w = 1}
  change Language.IsRegular L ↔ Finite G
  refine (Language.isRegular_iff_finite_range_leftQuotient (L := L)).trans ?_
  have happ : ∀ w v : List α, evalWord letter (w ++ v) = evalWord letter w * evalWord letter v := by
    intro w v
    simp [evalWord]
  let φ : G → Language α := fun g => {v : List α | g * evalWord letter v = 1}
  have hLQ : ∀ w : List α, L.leftQuotient w = φ (evalWord letter w) := by
    intro w
    ext v
    show evalWord letter (w ++ v) = 1 ↔ evalWord letter w * evalWord letter v = 1
    rw [happ]
  have hinj : Function.Injective φ := by
    intro g h hgh
    obtain ⟨v, hv⟩ := hsurj g⁻¹
    have hmem : v ∈ φ g := by
      show g * evalWord letter v = 1
      rw [hv]
      exact mul_inv_cancel g
    rw [hgh] at hmem
    have h1 : h * evalWord letter v = 1 := hmem
    rw [hv] at h1
    exact (mul_inv_eq_one.mp h1).symm
  have hrange : Set.range L.leftQuotient = Set.range φ := by
    ext S
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨_, (hLQ w).symm⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨w, rfl⟩ := hsurj g
      exact ⟨w, hLQ w⟩
  rw [hrange]
  constructor
  · intro hfin
    exact Set.finite_univ_iff.mp
      (Set.Finite.of_finite_image (by rwa [Set.image_univ]) hinj.injOn)
  · intro hG
    exact Set.finite_range φ
