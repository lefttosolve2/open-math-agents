import OMAStatements.S_mo_181034

-- Problem: Periodic group with bound on order of finite subgroups
-- Upstream: formal-conjectures statements/mo-181034.lean:0 (declaration OMA.S_mo_181034.main)
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_181034.main := by
  intros G _ M hfin hcard g

  -- g has finite order
  have hg_fin : IsOfFinOrder g := hfin g
  have hg_ord_pos : 0 < orderOf g := IsOfFinOrder.orderOf_pos hg_fin

  -- zpowers g is finite
  have zpow_fin : (Subgroup.zpowers g : Set G).Finite := IsOfFinOrder.finite_zpowers hg_fin

  -- By hypothesis, card(zpowers g) ≤ M
  have card_le : Nat.card (Subgroup.zpowers g : Set G) ≤ M := hcard (Subgroup.zpowers g) zpow_fin

  -- We have g^(orderOf g) = 1
  have pow_ord : g ^ orderOf g = 1 := pow_orderOf_eq_one g

  -- orderOf g = Nat.card (zpowers g) (key lemma!)
  have card_eq : Nat.card (Subgroup.zpowers g : Set G) = orderOf g := Nat.card_zpowers g

  -- orderOf g ≤ M
  have ord_le : orderOf g ≤ M := by
    rw [← card_eq]
    exact card_le

  -- orderOf g ∣ M.factorial
  have ord_dvd : orderOf g ∣ M.factorial :=
    Nat.dvd_factorial hg_ord_pos ord_le

  -- Therefore g^(M.factorial) = 1
  obtain ⟨k, hk⟩ := ord_dvd
  rw [hk, pow_mul, pow_ord]
  simp

