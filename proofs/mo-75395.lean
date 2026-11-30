import OMAStatements.S_mo_75395

private theorem twoDividesOfEvenCoordinates {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (L : Submodule ℤ E) (b : Module.Basis (Fin n) ℤ L) (x : L)
    (he : ∀ i, (b.equivFun x i : ZMod 2) = 0) :
    ∃ y : L, x = (2 : ℤ) • y := by
  choose c hc using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (he i)
  refine ⟨b.equivFun.symm c, b.equivFun.injective ?_⟩
  rw [map_smul, LinearEquiv.apply_symm_apply]
  ext i
  exact hc i

theorem OMA.solution : type_of% @OMA.S_mo_75395.main := by
  classical
  intro n E _ _ L b
  dsimp only
  let S := {x : L // x ≠ 0 ∧ ∀ y : L, y ≠ 0 → ‖(x : E)‖ ≤ ‖(y : E)‖}
  let p (x : L) (i : Fin n) : ZMod 2 := b.equivFun x i
  have doubled (x : S) (v : L) (hv : v ≠ 0)
      (he : ∀ i, (b.equivFun v i : ZMod 2) = 0) : 2 * ‖(x.1 : E)‖ ≤ ‖(v : E)‖ := by
    obtain ⟨y, rfl⟩ := twoDividesOfEvenCoordinates L b v he
    have hy : y ≠ 0 := by intro h; exact hv (by simp [h])
    have hn : ‖(((2 : ℤ) • y : L) : E)‖ = 2 * ‖(y : E)‖ := by
      change ‖(2 : ℤ) • (y : E)‖ = _
      rw [norm_zsmul ℝ]
      norm_num
    rw [hn]
    linarith [x.2.2 y hy]
  have positive (x : S) : 0 < ‖(x.1 : E)‖ :=
    norm_pos_iff.mpr (fun h => x.2.1 (Subtype.ext h))
  have nonzero (x : S) : p x.1 ≠ 0 := by
    intro h
    have hd := doubled x x.1 x.2.1 (fun i => congrFun h i)
    linarith [positive x]
  have sameParity (x y : S) (hp : p x.1 = p y.1) : x.1 = y.1 ∨ x.1 = -y.1 := by
    by_contra! h
    have hd : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr h.1
    have hs : x.1 + y.1 ≠ 0 := fun he => h.2 (eq_neg_of_add_eq_zero_left he)
    have subnorm := doubled x _ hd (fun i => by
      simp only [map_sub, Pi.sub_apply, Int.cast_sub]
      exact sub_eq_zero.mpr (congrFun hp i))
    have addnorm := doubled x _ hs (fun i => by
      simp only [map_add, Pi.add_apply, Int.cast_add]
      rw [show (b.equivFun x.1 i : ZMod 2) = b.equivFun y.1 i from congrFun hp i, ← two_mul]
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul])
    change 2 * ‖(x.1 : E)‖ ≤ ‖(x.1 : E) - (y.1 : E)‖ at subnorm
    change 2 * ‖(x.1 : E)‖ ≤ ‖(x.1 : E) + (y.1 : E)‖ at addnorm
    have heq : ‖(x.1 : E)‖ = ‖(y.1 : E)‖ :=
      le_antisymm (x.2.2 y.1 y.2.1) (y.2.2 x.1 x.2.1)
    have hlaw := parallelogram_law_with_norm ℝ (x.1 : E) (y.1 : E)
    rw [← heq] at hlaw
    have ha := sq_le_sq' (by linarith [norm_nonneg ((x.1 : E) + (y.1 : E)), positive x]) addnorm
    have hb := sq_le_sq' (by linarith [norm_nonneg ((x.1 : E) - (y.1 : E)), positive x]) subnorm
    nlinarith [sq_pos_of_pos (positive x)]
  let rep (a : Fin n → ZMod 2) : L :=
    if h : ∃ x : S, p x.1 = a then h.choose.1 else 0
  let f (x : S) : Bool × {a : Fin n → ZMod 2 // a ≠ 0} :=
    (decide (x.1 = rep (p x.1)), ⟨p x.1, nonzero x⟩)
  have hf : Function.Injective f := by
    intro x y h
    have hp : p x.1 = p y.1 := congrArg (fun a => a.2.1) h
    have ht : decide (x.1 = rep (p x.1)) = decide (y.1 = rep (p x.1)) := by
      simpa only [f, ← hp] using congrArg Prod.fst h
    have hcase (w : S) (hw : p w.1 = p x.1) :
        w.1 = rep (p x.1) ∨ w.1 = -rep (p x.1) := by
      have hx : ∃ z : S, p z.1 = p x.1 := ⟨x, rfl⟩
      simpa only [rep, dif_pos hx] using sameParity w hx.choose (hw.trans hx.choose_spec.symm)
    by_cases hx : x.1 = rep (p x.1)
    · have hy : y.1 = rep (p x.1) := by
        apply of_decide_eq_true
        rw [← ht, decide_eq_true hx]
      exact Subtype.ext (hx.trans hy.symm)
    · have hy : y.1 ≠ rep (p x.1) := by
        apply of_decide_eq_false
        rw [← ht, decide_eq_false hx]
      exact Subtype.ext (((hcase x rfl).resolve_left hx).trans ((hcase y hp.symm).resolve_left hy).symm)
  let : Finite S := Finite.of_injective f hf
  refine ⟨inferInstance, (Nat.card_le_card_of_injective f hf).trans_eq ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_subtype_compl]
  simp
