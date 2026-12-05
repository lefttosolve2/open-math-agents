import OMAStatements.S_mo_351377
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_351377.main := by
  intro G H M _ _ _ _ π hπ
  constructor
  · intro h z hz k hk
    obtain ⟨w, hw, a, ha⟩ := h z hz
    have h1 : w 1 = 0 := by
      have h11 := hw 1 1
      simpa using h11
    rw [ha k, hk, h1]
    simp
  · intro h z hz
    have key : ∀ g g', π g = π g' → z g = z g' := by
      intro g g' hgg
      have hk : π (g⁻¹ * g') = 1 := by
        rw [map_mul, map_inv, hgg, inv_mul_cancel]
      have h2 := hz g (g⁻¹ * g')
      rw [mul_inv_cancel_left, h z hz _ hk, smul_zero, add_zero] at h2
      exact h2.symm
    refine ⟨fun x => z (Function.surjInv hπ x), ?_, 0, ?_⟩
    · intro x y
      show z (Function.surjInv hπ (x * y))
        = z (Function.surjInv hπ x) + (MonoidHom.id H x) • z (Function.surjInv hπ y)
      have e : z (Function.surjInv hπ (x * y))
          = z (Function.surjInv hπ x * Function.surjInv hπ y) := by
        apply key
        simp [Function.surjInv_eq hπ]
      have e2 := hz (Function.surjInv hπ x) (Function.surjInv hπ y)
      rw [Function.surjInv_eq hπ] at e2
      rw [e, e2]
      simp
    · intro g
      have e : z (Function.surjInv hπ (π g)) = z g :=
        key _ _ (Function.surjInv_eq hπ _)
      simp [e]
