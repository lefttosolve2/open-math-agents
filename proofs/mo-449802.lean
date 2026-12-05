import OMAStatements.S_mo_449802
import Mathlib

/-!
If `g ≠ x⁻¹ g x` for some `g`, then `x` does not commute with `g`, so `x` is not central.
Conversely, if `x` is not central, pick `g` not commuting with `x`; then `g ≠ x⁻¹ g x`, and
`x⁻¹ g x = z g` with `z = x⁻¹ g x g⁻¹` central, so `g` commutes with `x⁻¹ g x`. For a normal abelian
subgroup `A` and `a ∈ A` with `a ≠ x⁻¹ a x`, both `a` and `x⁻¹ a x` lie in `A`, so they commute.
-/

theorem OMA.solution : type_of% @OMA.S_mo_449802.main := by
  intro G _ x
  constructor
  · intro hc
    constructor
    · rintro ⟨g, hne, -⟩ hx
      apply hne
      have h1 : g * x = x * g := Subgroup.mem_center_iff.mp hx g
      rw [mul_assoc, h1, ← mul_assoc, inv_mul_cancel, one_mul]
    · intro hx
      have hex : ∃ g : G, g * x ≠ x * g := by
        by_contra hno
        apply hx
        rw [Subgroup.mem_center_iff]
        intro g
        by_contra hg
        exact hno ⟨g, hg⟩
      obtain ⟨g, hg⟩ := hex
      refine ⟨g, ?_, ?_⟩
      · intro h
        apply hg
        have h2 : x * g = x * (x⁻¹ * g * x) := congrArg (x * ·) h
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at h2
        exact h2.symm
      · have h3 := Subgroup.mem_center_iff.mp (hc g) g
        have h4 : x⁻¹ * g * x * g⁻¹ * g = x⁻¹ * g * x := inv_mul_cancel_right _ _
        show g * (x⁻¹ * g * x) = x⁻¹ * g * x * g
        calc g * (x⁻¹ * g * x) = g * (x⁻¹ * g * x * g⁻¹ * g) := by rw [h4]
          _ = g * (x⁻¹ * g * x * g⁻¹) * g := (mul_assoc _ _ _).symm
          _ = x⁻¹ * g * x * g⁻¹ * g * g := by rw [h3]
          _ = x⁻¹ * g * x * g := by rw [h4]
  · intro A hN hA hex
    obtain ⟨a, ha⟩ := hex
    have hmem : x⁻¹ * (a : G) * x ∈ A := by
      have h5 := hN.conj_mem (a : G) a.2 x⁻¹
      rwa [inv_inv] at h5
    exact ⟨(a : G), ha, hA a ⟨_, hmem⟩⟩
