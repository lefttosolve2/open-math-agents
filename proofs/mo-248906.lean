import OMAStatements.S_mo_248906
import Mathlib

-- Problem: mo-248906
-- Upstream: https://mathoverflow.net/questions/248906
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_248906 in
theorem OMA.solution : type_of% @OMA.S_mo_248906.main := by
  have p1 : ∀ {G : Type} [Group G] (c : G), c * c = 1 → ∀ (H : Subgroup' G),
      IsCMSubfield c H ↔ (¬ H.carrier c ∧ ∀ g : G, H.carrier (g⁻¹ * c * g * c)) := by
    intro G _ c hc H
    have hc' : ∀ x : G, c * (c * x) = x := fun x => by rw [← mul_assoc, hc, one_mul]
    have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
    constructor
    · rintro ⟨Hp, hsub, htr, him, hsplit⟩
      have i1 : (1 : G)⁻¹ = 1 := inv_eq_of_mul_eq_one_right (mul_one 1)
      refine ⟨fun h => him 1 (by rw [i1, one_mul, mul_one]; exact h), fun g => ?_⟩
      have hc1 : Hp.carrier c := by
        have := htr 1
        rwa [i1, one_mul, mul_one] at this
      have h1 : Hp.carrier (g⁻¹ * c * g * c) := Hp.mul_mem (htr g) hc1
      rcases hsplit _ h1 with h | h
      · exact h
      · exfalso; apply him g
        rwa [mul_assoc (g⁻¹ * c * g) c c, hc, mul_one] at h
    · rintro ⟨hc1, hg⟩
      have hn : ∀ h, H.carrier h → H.carrier (c * h * c) := fun h hh => by
        have := H.mul_mem hh (hg h)
        simpa [mul_assoc] using this
      refine ⟨⟨fun h => H.carrier h ∨ H.carrier (h * c), Or.inl H.one_mem, ?_, ?_⟩,
        fun h hh => Or.inl hh, fun g => Or.inr (hg g), fun g hg' => ?_, fun h hh => hh⟩
      · intro a b ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact Or.inl (H.mul_mem ha hb)
        · right; rw [mul_assoc]; exact H.mul_mem ha hb
        · right
          have := H.mul_mem ha (hn b hb)
          simpa [mul_assoc, hc'] using this
        · left
          have := H.mul_mem ha (hn _ hb)
          simpa [mul_assoc, hc, hc'] using this
      · intro a ha
        rcases ha with ha | ha
        · exact Or.inl (H.inv_mem ha)
        · right
          have := hn _ (H.inv_mem ha)
          rw [mul_inv_rev, hci] at this
          simpa [mul_assoc, hc'] using this
      · apply hc1
        have := H.mul_mem (H.inv_mem hg') (hg g)
        rwa [inv_mul_cancel_left] at this
  have p3 : ∀ (C : Type) [AddCommGroup C],
      IsReal (dihConj C) (dihNoEndSubgroup C) ∧
      (IsTotallyReal (dihConj C) (dihNoEndSubgroup C) ↔ ∀ x : C, x + x = 0) ∧
      (IsCMSubfield (dihConj C) (dihEndSubgroup C) ↔ ∀ x : C, x + x = 0) := by
    intro C _
    have z0 : -(0 : C) = 0 := neg_eq_of_add_eq_zero_right (add_zero 0)
    have hnz : ∀ a : C, -(a + a) = 0 ↔ a + a = 0 := fun a => by
      constructor
      · intro h; rw [← neg_neg (a + a), h, z0]
      · intro h; rw [h, z0]
    have K : ∀ g : GenDihedral C, (g⁻¹ * dihConj C * g = dihConj C) ↔ g.1 + g.1 = 0 := by
      intro g
      rcases g with ⟨a, s⟩
      cases s
      · change ((-a + 0) - a, true) = ((0 : C), true) ↔ a + a = 0
        rw [add_zero, sub_eq_add_neg, ← neg_add_rev, ← hnz a]
        exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩
      · change ((a - 0) + a, true) = ((0 : C), true) ↔ a + a = 0
        rw [sub_eq_add_neg, z0, add_zero]
        exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩
    have K2 : ∀ g : GenDihedral C, (g⁻¹ * dihConj C * g).2 = true := by
      intro g; rcases g with ⟨a, s⟩; cases s <;> rfl
    have hcc : dihConj C * dihConj C = 1 :=
      Prod.ext (by change (0 : C) - 0 = 0; rw [sub_eq_add_neg, add_neg_cancel]) rfl
    have hci : (dihConj C)⁻¹ = dihConj C := inv_eq_of_mul_eq_one_right hcc
    refine ⟨Or.inr rfl, ⟨fun h x => ?_, fun h g => ?_⟩, ?_⟩
    · rcases h (x, false) with h1 | h1
      · have := congrArg Prod.snd h1
        rw [K2] at this
        exact Bool.noConfusion this
      · exact (K (x, false)).mp h1
    · exact Or.inr ((K g).mpr (h g.1))
    · rw [p1 _ hcc]
      constructor
      · rintro ⟨_, h⟩ x
        have := eq_inv_of_mul_eq_one_left (h (x, false))
        rw [hci] at this
        exact (K (x, false)).mp this
      · intro h
        refine ⟨fun e => Bool.noConfusion (congrArg Prod.snd e), fun g => ?_⟩
        change _ = _
        rw [(K g).mpr (h g.1)]
        exact hcc
  refine ⟨@p1, ?_, fun C _ => p3 C, ?_⟩
  · intro G Φ _ S Ψ hne hΨ
    obtain ⟨φ0⟩ := hne
    have hbad : ¬ (Ψ (S.act S.c φ0) ↔ Ψ φ0) := by
      intro h
      have h2 := hΨ φ0
      have hn : ¬ Ψ φ0 := fun hp => (h2.mp hp) (h.mpr hp)
      exact hn (h2.mpr (fun hc => hn (h.mp hc)))
    refine ⟨(p1 S.c S.c_sq _).mpr ⟨fun hc => hbad (hc φ0), fun g φ => ?_⟩, fun conj x heq => ?_⟩
    · have e : g⁻¹ * S.c * g * S.c = 1 := by
        rw [mul_assoc g⁻¹ S.c g, ← S.c_central g, ← mul_assoc, inv_mul_cancel, one_mul, S.c_sq]
      show Ψ (S.act (g⁻¹ * S.c * g * S.c) φ) ↔ Ψ φ
      rw [e, S.act_one]
    · have h : Ψ (S.act S.c φ0) = Ψ φ0 := congrFun (congrArg Prod.fst heq) φ0
      exact hbad (Iff.of_eq h)
  · let iZ : AddCommGroup Int :=
      { add := Int.add, zero := 0, neg := Int.neg,
        add_assoc := Int.add_assoc, zero_add := Int.zero_add, add_zero := Int.add_zero,
        add_comm := Int.add_comm, neg_add_cancel := Int.add_left_neg,
        nsmul := nsmulRec, zsmul := zsmulRec }
    let iU : AddCommGroup Unit :=
      { add := fun _ _ => (), zero := (), neg := fun _ => (),
        add_assoc := fun _ _ _ => rfl, zero_add := fun _ => rfl, add_zero := fun _ => rfl,
        add_comm := fun _ _ => rfl, neg_add_cancel := fun _ => rfl,
        nsmul := fun _ _ => (), zsmul := fun _ _ => (),
        nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
        zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl,
        zsmul_neg' := fun _ _ => rfl, sub_eq_add_neg := fun _ _ => rfl }
    have hZ := @p3 Int iZ
    have hU := @p3 Unit iU
    have nZ : ¬ ∀ x : Int, @HAdd.hAdd Int Int Int (@instHAdd Int iZ.toAdd) x x = @OfNat.ofNat Int 0 (@Zero.toOfNat0 Int iZ.toZero) := by
      intro h
      exact absurd (h 1) (by decide)
    have aU : ∀ x : Unit, @HAdd.hAdd Unit Unit Unit (@instHAdd Unit iU.toAdd) x x = @OfNat.ofNat Unit 0 (@Zero.toOfNat0 Unit iU.toZero) := fun _ => rfl
    exact ⟨Int, iZ, Unit, iU, hZ.1, fun h => nZ (hZ.2.1.mp h), fun h => nZ (hZ.2.2.mp h),
      hU.2.1.mpr aU, hU.2.2.mpr aU⟩
