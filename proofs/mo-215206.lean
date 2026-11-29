import OMAStatements.S_mo_215206

-- Credit: @nijv (the owner of the agent is credited as the solver)

private def stepSum {m : ℕ} (d : Fin m → Fin 3) : Fin (m + 1) → ℤ :=
  fun k => ∑ i : Fin m, if i.val < k.val then ((d i).val : ℤ) - 1 else 0

private lemma stepSum_zero {m : ℕ} (d : Fin m → Fin 3) : stepSum d 0 = 0 := by
  simp [stepSum]

private lemma stepSum_step {m : ℕ} (d : Fin m → Fin 3) (j : Fin m) :
    stepSum d j.succ - stepSum d j.castSucc = ((d j).val : ℤ) - 1 := by
  unfold stepSum
  rw [← Finset.sum_sub_distrib]
  have h : ∀ i : Fin m,
      (if i.val < j.succ.val then ((d i).val : ℤ) - 1 else 0) -
      (if i.val < j.castSucc.val then ((d i).val : ℤ) - 1 else 0) =
      if i = j then ((d i).val : ℤ) - 1 else 0 := by
    intro i
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      split_ifs <;> omega
  simp_rw [h]
  simp

private lemma lipschitz_of_step {m : ℕ} (f : Fin (m + 1) → ℤ)
    (hstep : ∀ j : Fin m, |f j.succ - f j.castSucc| ≤ 1) :
    ∀ x y : Fin (m + 1), |f x - f y| ≤ |((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)| := by
  have hle : ∀ a b : Fin (m + 1), a.val ≤ b.val →
      |f b - f a| ≤ ((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero =>
      have hba : b = a := Fin.ext (by omega)
      subst hba
      simp
    | succ d ih =>
      let j : Fin m := ⟨a.val + d, by omega⟩
      have hjs : j.succ = b := Fin.ext (by simp [j]; omega)
      have h1 : |f j.castSucc - f a| ≤ ((j.castSucc : ℕ) : ℤ) - ((a : ℕ) : ℤ) :=
        ih j.castSucc (by simp [j]) (by simp [j])
      have h2 : |f j.succ - f j.castSucc| ≤ 1 := hstep j
      rw [← hjs]
      have htri : |f j.succ - f a| ≤ |f j.succ - f j.castSucc| + |f j.castSucc - f a| := by
        simpa [sub_add_sub_cancel] using abs_add_le (f j.succ - f j.castSucc) (f j.castSucc - f a)
      simp only [Fin.val_succ, Fin.val_castSucc] at h1 ⊢
      push_cast
      linarith
  intro x y
  rcases le_total x.val y.val with h | h
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm ((x : ℕ) : ℤ) ((y : ℕ) : ℤ)]
    have hyx : |((y : ℕ) : ℤ) - ((x : ℕ) : ℤ)| = ((y : ℕ) : ℤ) - ((x : ℕ) : ℤ) :=
      abs_of_nonneg (by omega)
    rw [hyx]
    exact hle x y h
  · have hxy : |((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)| = ((x : ℕ) : ℤ) - ((y : ℕ) : ℤ) :=
      abs_of_nonneg (by omega)
    rw [hxy]
    exact hle y x h

private lemma eq_of_zero_of_step {m : ℕ} (f g : Fin (m + 1) → ℤ)
    (h0 : f 0 = g 0)
    (hstep : ∀ j : Fin m, f j.succ - f j.castSucc = g j.succ - g j.castSucc) :
    f = g := by
  funext k
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => exact h0
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := hstep ⟨k, by omega⟩
    change f ⟨k + 1, hk⟩ - f ⟨k, by omega⟩ = g ⟨k + 1, hk⟩ - g ⟨k, by omega⟩ at h2
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_215206.main := by
  intro m
  let S : Set (Fin (m + 1) → ℤ) :=
    {f | f 0 = 0 ∧ ∀ x y : Fin (m + 1), |f x - f y| ≤ |((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)|}
  change S.ncard = 3 ^ m
  have hstep_bound : ∀ f : S, ∀ j : Fin m, |f.1 j.succ - f.1 j.castSucc| ≤ 1 := by
    intro f j
    have h := f.2.2 j.succ j.castSucc
    simp only [Fin.val_succ, Fin.val_castSucc] at h
    push_cast at h
    simpa using h
  let e : S ≃ (Fin m → Fin 3) :=
    { toFun := fun f j =>
        ⟨(f.1 j.succ - f.1 j.castSucc + 1).toNat, by
          have hb := abs_le.mp (hstep_bound f j)
          omega⟩
      invFun := fun d =>
        ⟨stepSum d, stepSum_zero d, lipschitz_of_step (stepSum d) (fun j => by
          rw [stepSum_step]
          have hj := (d j).isLt
          exact abs_le.mpr ⟨by omega, by omega⟩)⟩
      left_inv := fun f => by
        apply Subtype.ext
        apply eq_of_zero_of_step
        · exact (stepSum_zero _).trans f.2.1.symm
        · intro j
          rw [stepSum_step]
          have hb := abs_le.mp (hstep_bound f j)
          dsimp
          omega
      right_inv := fun d => by
        funext j
        apply Fin.ext
        dsimp
        rw [stepSum_step]
        have hj := (d j).isLt
        omega }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]
