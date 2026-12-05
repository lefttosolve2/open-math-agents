import OMAStatements.S_mo_230947

namespace OMA.P_mo_230947

open OMA.S_mo_230947

theorem solution : type_of% @OMA.S_mo_230947.main := by
  rintro ⟨e⟩
  let toPoly : TensorAlgebra ℤ ℤ →ₐ[ℤ] Polynomial ℤ :=
    TensorAlgebra.lift ℤ ((LinearMap.id (R := ℤ) (M := ℤ)).smulRight Polynomial.X)
  let fromPoly : Polynomial ℤ →ₐ[ℤ] TensorAlgebra ℤ ℤ :=
    Polynomial.aeval (TensorAlgebra.ι ℤ (1 : ℤ))
  have hleft : ∀ x : TensorAlgebra ℤ ℤ, fromPoly (toPoly x) = x := by
    have hcomp : fromPoly.comp toPoly = AlgHom.id ℤ (TensorAlgebra ℤ ℤ) := by
      apply TensorAlgebra.hom_ext
      ext
      simp [toPoly, fromPoly]
    intro x
    exact AlgHom.congr_fun hcomp x
  have hpoly_unit : ∀ p : Polynomial ℤ, IsUnit p → p = 1 ∨ p = -1 := by
    intro p hp
    rw [Polynomial.isUnit_iff] at hp
    rcases hp with ⟨r, hr, rfl⟩
    rcases Int.isUnit_iff.mp hr with rfl | rfl
    · left; simp
    · right; simp
  have hT_unit : ∀ u : TensorAlgebra ℤ ℤ, IsUnit u → u = 1 ∨ u = -1 := by
    intro u hu
    have hp : IsUnit (toPoly u) := hu.map toPoly.toRingHom
    rcases hpoly_unit (toPoly u) hp with h1 | h1
    · left
      have := congrArg fromPoly h1
      simpa [hleft u, map_one] using this
    · right
      have := congrArg fromPoly h1
      simpa [hleft u, map_neg, map_one] using this
  let x : AddMonoidAlgebra ℤ ℤ := AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)
  let y : AddMonoidAlgebra ℤ ℤ := AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ)
  have hx_unit : IsUnit x := by
    refine ⟨⟨x, y, ?_, ?_⟩, rfl⟩
    · change AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ) * AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ) = 1
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, ← AddMonoidAlgebra.one_def]
    · change AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ) * AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ) = 1
      rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one, ← AddMonoidAlgebra.one_def]
  let ev : AddMonoidAlgebra ℤ ℤ →ₐ[ℤ] ℚ :=
    AddMonoidAlgebra.lift ℤ ℚ ℤ
      { toFun := fun n => (2 : ℚ) ^ (Multiplicative.toAdd n)
        map_one' := by simp
        map_mul' := fun a b => by
          change (2 : ℚ) ^ (Multiplicative.toAdd a + Multiplicative.toAdd b) = _
          rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)] }
  have hev_x : ev x = (2 : ℚ) := by
    change AddMonoidAlgebra.lift ℤ ℚ ℤ _ (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)) = (2 : ℚ)
    rw [AddMonoidAlgebra.lift_single]
    simp
  have hx_ne1 : x ≠ 1 := by
    intro h
    have h0 := congrArg ev h
    rw [hev_x, map_one] at h0
    norm_num at h0
  have hx_ne_neg1 : x ≠ -1 := by
    intro h
    have h0 := congrArg ev h
    rw [hev_x, map_neg, map_one] at h0
    norm_num at h0
  have hu : IsUnit (e.symm x) := hx_unit.map e.symm.toRingHom
  rcases hT_unit (e.symm x) hu with h1 | h1
  · apply hx_ne1
    have := congrArg e h1
    simpa [map_one] using this
  · apply hx_ne_neg1
    have := congrArg e h1
    simpa [map_neg, map_one] using this

end OMA.P_mo_230947

theorem OMA.solution : type_of% @OMA.S_mo_230947.main :=
  OMA.P_mo_230947.solution
