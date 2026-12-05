import OMAStatements.S_mo_240470

-- Problem: mo-240470
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.ab240470 (n : ℕ) : ∀ (k : ℕ) (A : Type) [Group A] [MulAction A (Fin n)]
    (S : Finset (Fin n)), S.card = k → (∀ a b : A, a * b = b * a) →
    (∀ a : A, (∀ y : Fin n, a • y = y) → a = 1) →
    (∀ (a : A) (y : Fin n), y ∉ S → a • y = y) → Nat.card A ≤ 2 ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A _ _ S hS hcomm hfaith hfix
    classical
    by_cases hne : S = ∅
    · subst hne
      have h1 : ∀ a : A, a = 1 := fun a => hfaith a (fun y => hfix a y (Finset.notMem_empty y))
      have hsub : Subsingleton A := ⟨fun a b => by rw [h1 a, h1 b]⟩
      have hle : Nat.card A ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
      exact le_trans hle Nat.one_le_two_pow
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hOS : ∀ y ∈ MulAction.orbit A x, y ∈ S := by
        rintro y ⟨a, rfl⟩
        by_contra hy
        have h1 : a • (a • x) = a • x := hfix a _ hy
        have h2 : a • x = x := smul_left_cancel a h1
        apply hy
        show a • x ∈ S
        rw [h2]
        exact hx
      have hKfix : ∀ (c : MulAction.stabilizer A x) (y : Fin n),
          y ∈ MulAction.orbit A x → c • y = y := by
        rintro ⟨c, hc⟩ y ⟨a, rfl⟩
        show c • (a • x) = a • x
        rw [smul_smul, hcomm c a, ← smul_smul, MulAction.mem_stabilizer_iff.mp hc]
      have hcard : (S.filter (fun y => y ∈ MulAction.orbit A x)).card +
          (S.filter (fun y => ¬ y ∈ MulAction.orbit A x)).card = S.card :=
        Finset.card_filter_add_card_filter_not _
      have hOcard : Nat.card (MulAction.orbit A x) =
          (S.filter (fun y => y ∈ MulAction.orbit A x)).card := by
        rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
        congr 1
        ext y
        simp only [Finset.coe_filter, Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨hOS y h, h⟩, fun h => h.2⟩
      have hOpos : 0 < (S.filter (fun y => y ∈ MulAction.orbit A x)).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, MulAction.mem_orbit_self x⟩⟩
      have hK := ih (S.filter (fun y => ¬ y ∈ MulAction.orbit A x)).card (by omega)
        (MulAction.stabilizer A x) (S.filter (fun y => ¬ y ∈ MulAction.orbit A x)) rfl
        (fun a b => Subtype.ext (hcomm a b))
        (fun c hc => Subtype.ext (hfaith c (fun y => hc y)))
        (fun c y hy => by
          by_cases hyO : y ∈ MulAction.orbit A x
          · exact hKfix c y hyO
          · have hyS : y ∉ S := fun h => hy (Finset.mem_filter.mpr ⟨h, hyO⟩)
            exact hfix c y hyS)
      have hprod : Nat.card A = Nat.card (MulAction.orbit A x) *
          Nat.card (MulAction.stabilizer A x) := by
        rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer A x),
          Nat.card_congr (MulAction.orbitEquivQuotientStabilizer A x)]
      rw [hprod, hOcard, ← hS, ← hcard, pow_add]
      exact Nat.mul_le_mul (Nat.lt_two_pow_self).le hK

theorem OMA.solution : type_of% @OMA.S_mo_240470.main := by
  intro m n hmn G hG
  classical
  have hprod : Nat.card G = Nat.card (MulAction.orbit G (Fin.castLEEmb hmn.le)) *
      Nat.card (MulAction.stabilizer G (Fin.castLEEmb hmn.le)) :=
    (Subgroup.card_eq_card_quotient_mul_card_subgroup
      (MulAction.stabilizer G (Fin.castLEEmb hmn.le))).trans
      (congrArg (fun z => z * Nat.card (MulAction.stabilizer G (Fin.castLEEmb hmn.le)))
        (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G (Fin.castLEEmb hmn.le))).symm)
  have h2 : Nat.card (MulAction.orbit G (Fin.castLEEmb hmn.le)) ≤ n ^ m := by
    calc Nat.card (MulAction.orbit G (Fin.castLEEmb hmn.le))
        ≤ Nat.card (Fin m ↪ Fin n) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = n.descFactorial m := by
          rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
          simp
      _ ≤ n ^ m := Nat.descFactorial_le_pow n m
  have hstab : ∀ (c : MulAction.stabilizer G (Fin.castLEEmb hmn.le)) (i : Fin m),
      c.1.val (Fin.castLEEmb hmn.le i) = Fin.castLEEmb hmn.le i := by
    intro c i
    exact DFunLike.congr_fun (MulAction.mem_stabilizer_iff.mp c.2) i
  have h3 : Nat.card (MulAction.stabilizer G (Fin.castLEEmb hmn.le)) ≤ 2 ^ (n - m) := by
    refine OMA.ab240470 n (n - m) (MulAction.stabilizer G (Fin.castLEEmb hmn.le))
      ((Finset.univ.map (Fin.castLEEmb hmn.le))ᶜ) ?_ ?_ ?_ ?_
    · simp [Finset.card_compl]
    · intro c d
      exact Subtype.ext (hG (Fin.castLEEmb hmn.le) c.1 d.1 (hstab c) (hstab d))
    · intro c hc
      exact Subtype.ext (Subtype.ext (Equiv.ext (fun y => hc y)))
    · intro c y hy
      rw [Finset.mem_compl, not_not, Finset.mem_map] at hy
      obtain ⟨i, _, rfl⟩ := hy
      exact hstab c i
  rw [hprod]
  exact Nat.mul_le_mul h2 h3
