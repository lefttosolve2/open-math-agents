import OMAStatements.S_mo_300871
open scoped Matrix.Norms.Elementwise

theorem OMA.solution : type_of% @OMA.S_mo_300871.main := by
  classical
  intro n m hnm E hE
  obtain ⟨g, hg⟩ := (Matrix.toLin' E).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hE)
  let D := Matrix.toLin'.symm g
  have hD : D * E = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    simpa [D] using hg
  let T : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun A => A * E
      map_add' := fun A B => Matrix.add_mul A B E
      map_smul' := fun c A => Matrix.smul_mul c A E }
  have hr : T.range = ⊤ := LinearMap.range_eq_top.mpr (fun B => ⟨B * D, by change B * D * E = B; rw [Matrix.mul_assoc, hD, Matrix.mul_one]⟩)
  have hd := T.finrank_range_add_finrank_ker
  rw [hr, finrank_top] at hd
  simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, Nat.mul_one] at hd
  let e := LinearEquiv.ofFinrankEq (Fin (n * (m - n)) → ℝ) T.ker (R := ℝ) (by
    rw [Module.finrank_pi, Fintype.card_fin, Nat.mul_sub]; omega)
  let i := T.ker.subtype.comp e.toLinearMap
  have hi : Function.Injective i := Subtype.val_injective.comp e.injective
  obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨fun x => i x + D, fun F => p (F - D), ?_, ?_, ?_, ?_⟩
  · ext F
    constructor
    · rintro ⟨x, rfl⟩
      have hx : i x * E = 0 := (e x).property
      have h : (i x + D) * E = 1 := by rw [Matrix.add_mul, hx, zero_add, hD]
      refine ⟨h, ?_⟩
      have ht := congrArg Matrix.transpose h
      rw [Matrix.transpose_mul, Matrix.transpose_one] at ht
      have hl := congrArg Matrix.toLin' ht
      rw [Matrix.toLin'_mul, Matrix.toLin'_one] at hl
      apply Function.LeftInverse.injective (g := Matrix.toLin' E.transpose)
      intro y
      exact LinearMap.congr_fun hl y
    · rintro ⟨h, -⟩
      have hk : F - D ∈ T.ker := by change (F - D) * E = 0; rw [Matrix.sub_mul, h, hD, sub_self]
      refine ⟨e.symm ⟨F - D, hk⟩, ?_⟩
      change (e (e.symm ⟨F - D, hk⟩)).val + D = F
      simp
  · intro x
    simp only [add_sub_cancel_right]
    exact LinearMap.congr_fun hp x
  · exact i.toContinuousLinearMap.contDiff.add contDiff_const
  · exact p.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
