import OMAStatements.S_mo_385925

theorem OMA.solution : type_of% @OMA.S_mo_385925.main := by
  intro k L _ _ _ hnil D
  obtain ⟨s, hs⟩ := D.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ D)
  have hsq : ∀ q : L ⧸ D, D.mkQ (s q) = q := fun q => LinearMap.congr_fun hs q
  have hcentral_right : ∀ x : L, ∀ d ∈ D, ⁅x, d⁆ = 0 := by
    intro x d hd
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hd
    · rintro _ ⟨⟨y, z⟩, rfl⟩
      exact hnil x y z
    · simp
    · intro u v _ _ hu hv
      rw [lie_add, hu, hv, add_zero]
    · intro c u _ hu
      rw [lie_smul, hu, smul_zero]
  have hcentral_left : ∀ d ∈ D, ∀ y : L, ⁅d, y⁆ = 0 := by
    intro d hd y
    rw [← lie_skew, hcentral_right y d hd, neg_zero]
  have hsub_mem : ∀ x : L, x - s (D.mkQ x) ∈ D := by
    intro x
    rw [← Submodule.Quotient.mk_eq_zero]
    change D.mkQ (x - s (D.mkQ x)) = 0
    rw [map_sub, hsq, sub_self]
  let e : L ≃ₗ[k] (L ⧸ D) × D :=
    { toFun := fun x => (D.mkQ x, ⟨x - s (D.mkQ x), hsub_mem x⟩)
      invFun := fun p => s p.1 + p.2.val
      map_add' := fun x y => by
        apply Prod.ext
        · simp
        · apply Subtype.ext; simp [sub_add_sub_comm]
      map_smul' := fun c x => by
        apply Prod.ext
        · simp [RingHom.id_apply]
        · apply Subtype.ext; simp [RingHom.id_apply, smul_sub]
      left_inv := fun x => by simp
      right_inv := fun ⟨q, ⟨d, hd⟩⟩ => by
        have hd0 : D.mkQ d = 0 := (Submodule.Quotient.mk_eq_zero D).mpr hd
        apply Prod.ext
        · change D.mkQ (s q + d) = q
          rw [map_add, hsq, hd0, add_zero]
        · apply Subtype.ext
          change s q + d - s (D.mkQ (s q + d)) = d
          rw [map_add, hsq, hd0, add_zero, add_sub_cancel_left] }
  refine ⟨s, e, hsq, fun x => rfl, ?_⟩
  intro x y
  have hxyD : ⁅x, y⁆ ∈ D := Submodule.subset_span ⟨(x, y), rfl⟩
  have hxy0 : D.mkQ ⁅x, y⁆ = 0 := (Submodule.Quotient.mk_eq_zero D).mpr hxyD
  refine ⟨hxy0, ?_⟩
  change ⁅x, y⁆ - s (D.mkQ ⁅x, y⁆) = ⁅s (D.mkQ x), s (D.mkQ y)⁆
  rw [hxy0, map_zero, sub_zero]
  have hx : x = s (D.mkQ x) + (x - s (D.mkQ x)) := by abel
  have hy : y = s (D.mkQ y) + (y - s (D.mkQ y)) := by abel
  conv_lhs => rw [hx, hy]
  rw [add_lie, lie_add, lie_add,
    hcentral_right (s (D.mkQ x)) _ (hsub_mem y),
    hcentral_left _ (hsub_mem x) (s (D.mkQ y)),
    hcentral_left _ (hsub_mem x) (y - s (D.mkQ y))]
  simp
