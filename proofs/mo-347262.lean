import OMAStatements.S_mo_347262

namespace OMA.P_mo_347262
open OMA.S_mo_347262

theorem solution : ∀ M : ℕ,
    (∀ x : Triple, Atom M x ↔ x ∈ generators M) ∧
    (generators M).card = M+1 := by
  intro M
  constructor
  · intro ⟨a, b, c⟩
    constructor
    · rintro ⟨hbal, hne, hatom⟩
      dsimp only [OMA.S_mo_347262.Balanced] at hbal
      have hc1 : c = 1 := by
        by_contra hcne
        rcases lt_or_gt_of_ne hcne with hc0 | hc2
        · have hc0' : c = 0 := by omega
          subst hc0'
          have : a = 0 ∧ b = 0 := by omega
          exact hne (by ext <;> simp [this.1, this.2])
        · have hge : M ≤ a + b := by nlinarith
          let u : Triple := (min a M, M - min a M, 1)
          let v : Triple := (a - min a M, b - (M - min a M), c - 1)
          have hbu : OMA.S_mo_347262.Balanced M u := by dsimp only [OMA.S_mo_347262.Balanced, u]; omega
          have hbv : OMA.S_mo_347262.Balanced M v := by
            dsimp only [OMA.S_mo_347262.Balanced, v]
            have : M * (c - 1) + M = M * c := by
              cases c with
              | zero => omega
              | succ k => simp [Nat.mul_succ]
            omega
          have huv : u + v = (a, b, c) := by
            ext <;> dsimp only [u, v, Prod.fst_add, Prod.snd_add] <;> omega
          have hu0 : u ≠ 0 := by intro h; have := congrArg (fun t : Triple => t.2.2) h; simp [u] at this
          have hv0 : v ≠ 0 := by intro h; have := congrArg (fun t : Triple => t.2.2) h; simp [v] at this; omega
          rcases hatom u v hbu hbv huv with h | h
          · exact hu0 h
          · exact hv0 h
      subst hc1
      simp only [generators, Finset.mem_image, Finset.mem_range]
      refine ⟨a, by omega, by ext <;> simp <;> omega⟩
    · intro hmem
      simp only [generators, Finset.mem_image, Finset.mem_range] at hmem
      obtain ⟨i, hi, heq⟩ := hmem
      have ha : a = i := congrArg Prod.fst heq |>.symm
      have hb : b = M - i := congrArg (fun t : Triple => t.2.1) heq |>.symm
      have hc : c = 1 := congrArg (fun t : Triple => t.2.2) heq |>.symm
      subst ha hb hc
      refine ⟨by dsimp only [OMA.S_mo_347262.Balanced]; omega, by intro h; have := congrArg (fun t : Triple => t.2.2) h; simp at this, ?_⟩
      intro u v hbu hbv huv
      have huc : u.2.2 + v.2.2 = 1 := congrArg (fun t : Triple => t.2.2) huv
      rcases (show u.2.2 = 0 ∨ v.2.2 = 0 by omega) with hu0 | hv0
      · left
        dsimp only [OMA.S_mo_347262.Balanced] at hbu
        rw [hu0, mul_zero] at hbu
        ext <;> simp <;> omega
      · right
        dsimp only [OMA.S_mo_347262.Balanced] at hbv
        rw [hv0, mul_zero] at hbv
        ext <;> simp <;> omega
  · dsimp only [generators]
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range (M + 1)
    · intro i j hij
      exact congrArg Prod.fst hij

end OMA.P_mo_347262

theorem OMA.solution : type_of% @OMA.S_mo_347262.main := OMA.P_mo_347262.solution
