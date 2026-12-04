import OMAStatements.S_mo_168559

open OMA.S_mo_168559 Equiv

theorem OMA.solution : type_of% @OMA.S_mo_168559.main := by
  let r (i : Fin 2) : Perm ℤ :=
    ⟨fun x => (i.val : ℤ) - x, fun x => (i.val : ℤ) - x, by intro x; dsimp; omega, by intro x; dsimp; omega⟩
  let φ := FreeGroup.lift r
  have hr (i : Fin 2) : (r i)^2 = 1 := by
    ext x
    rw [pow_two, Perm.mul_apply, Perm.one_apply]
    change (i.val : ℤ) - ((i.val : ℤ) - x) = x
    omega
  have hkill : φ.comp α = 1 := by
    apply FreeGroup.lift.symm.injective
    funext i
    change φ (α (FreeGroup.of i)) = 1
    simp [α, φ, hr]
  have hshift (n : ℕ) (x : ℤ) : (φ ab ^ n) x = x - n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, ih]
      have hx (y : ℤ) : φ ab y = y - 1 := by
        simp only [ab, map_mul, Perm.mul_apply, φ, FreeGroup.lift_apply_of]
        change (0 : ℤ) - (1 - y) = y - 1
        omega
      rw [hx]
      omega
  have hdistinct (j k : ℕ) (hne : j ≠ k) : (ab ^ j)⁻¹ * ab ^ k ∉ α.range := by
    rintro ⟨g, hg⟩
    have hm : φ (α g) = 1 := DFunLike.congr_fun hkill g
    rw [hg, map_mul, map_inv, map_pow, map_pow] at hm
    have he := inv_mul_eq_one.mp hm
    have hz := congrArg (fun ρ : Perm ℤ => ρ 0) he
    rw [hshift, hshift] at hz
    exact hne (by omega)
  refine ⟨hdistinct, α.range.index_eq_zero_iff_infinite.mpr ?_⟩
  apply Infinite.of_injective (fun j : ℕ => ((ab ^ j : FreeGroup (Fin 2)) : FreeGroup (Fin 2) ⧸ α.range))
  intro j k he
  by_contra hne
  exact hdistinct j k hne (QuotientGroup.eq.mp he)
