import OMAStatements.S_mo_168559

open OMA.S_mo_168559

-- Both generator squares act trivially, while their product translates by one.
private def reflection (c : ℤ) : Equiv.Perm ℤ where
  toFun x := c - x
  invFun x := c - x
  left_inv x := by dsimp; omega
  right_inv x := by dsimp; omega

private lemma reflection_sq (c : ℤ) : reflection c ^ 2 = 1 := by
  ext x
  rw [pow_two]
  change c - (c - x) = x
  omega

private def integerAction : FreeGroup (Fin 2) →* Equiv.Perm ℤ :=
  FreeGroup.lift fun i => reflection (if i = 0 then 1 else 0)

private lemma integerAction_comp :
    integerAction.comp α = (1 : FreeGroup (Fin 2) →* Equiv.Perm ℤ) := by
  apply FreeGroup.ext_hom
  intro i
  change integerAction (FreeGroup.lift (fun t : Fin 2 => FreeGroup.of t ^ 2)
    (FreeGroup.of i)) = 1
  rw [FreeGroup.lift_apply_of, map_pow]
  simpa only [integerAction, FreeGroup.lift_apply_of] using
    reflection_sq (if i = 0 then 1 else 0)

private lemma integerAction_ab (x : ℤ) : integerAction ab x = x + 1 := by
  rw [ab, map_mul]
  simp only [integerAction, FreeGroup.lift_apply_of]
  change (if (0 : Fin 2) = 0 then 1 else 0) -
    ((if (1 : Fin 2) = 0 then 1 else 0) - x) = x + 1
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp only [if_neg h]
  change 1 - (0 - x) = x + 1
  omega

private lemma integerAction_pow (n : ℕ) :
    integerAction (ab ^ n) 0 = (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul]
    change integerAction ab (integerAction (ab ^ n) 0) = (↑(n + 1) : ℤ)
    rw [integerAction_ab, ih]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_168559.main := by
  have distinct : ∀ j k : ℕ, j ≠ k → (ab ^ j)⁻¹ * ab ^ k ∉ α.range := by
    intro j k hjk hmem
    obtain ⟨g, hg⟩ := hmem
    have hker : integerAction (α g) = 1 :=
      DFunLike.congr_fun integerAction_comp g
    rw [hg, map_mul, map_inv] at hker
    have heq : integerAction (ab ^ j) = integerAction (ab ^ k) := by
      calc
        integerAction (ab ^ j) = integerAction (ab ^ j) * 1 := by simp
        _ = integerAction (ab ^ j) *
            ((integerAction (ab ^ j))⁻¹ * integerAction (ab ^ k)) := by rw [hker]
        _ = integerAction (ab ^ k) := by simp [← mul_assoc]
    have hzero := congrArg (fun p : Equiv.Perm ℤ => p 0) heq
    rw [integerAction_pow, integerAction_pow] at hzero
    exact hjk (by omega)
  refine ⟨distinct, Subgroup.index_eq_zero_iff_infinite.mpr ?_⟩
  apply Infinite.of_injective
    (fun n : ℕ => (QuotientGroup.mk (ab ^ n) : FreeGroup (Fin 2) ⧸ α.range))
  intro j k hjk
  by_contra hne
  exact distinct j k hne (QuotientGroup.eq.mp hjk)
