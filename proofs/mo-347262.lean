import OMAStatements.S_mo_347262

namespace OMA.X_mo_347262
open OMA.S_mo_347262

theorem atom_iff (M : ℕ) (x : Triple) : Atom M x ↔ x ∈ generators M := by
  obtain ⟨a, b, c⟩ := x
  simp only [Atom, S_mo_347262.Balanced, generators, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hbal, hne, hat⟩
    rcases Nat.lt_or_ge c 2 with hc | hc
    · interval_cases c
      · exfalso; apply hne
        have h0 : a = 0 ∧ b = 0 := by simp at hbal; omega
        rw [h0.1, h0.2]; rfl
      · refine ⟨a, by simp at hbal; omega, ?_⟩
        simp at hbal
        ext <;> simp <;> omega
    · exfalso
      have hMc : M ≤ M * c := Nat.le_mul_of_pos_right _ (by omega)
      have hsub : M * (c - 1) = M * c - M := Nat.mul_sub_one M c
      have h := hat (min a M, M - min a M, 1) (a - min a M, b - (M - min a M), c - 1)
        (by simp only; omega) (by simp only; rw [hsub]; omega)
        (by ext <;> simp <;> omega)
      rcases h with h | h
      · have := congrArg (fun t : Triple => t.2.2) h; simp at this
      · have := congrArg (fun t : Triple => t.2.2) h; simp at this; omega
  · rintro ⟨i, hi, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨by simp; omega, by simp, ?_⟩
    rintro ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ hu hv huv
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at huv hu hv
    obtain ⟨_, _, h3⟩ := huv
    rcases Nat.eq_zero_or_pos u3 with h | h
    · left
      rw [h, mul_zero] at hu
      have : u1 = 0 ∧ u2 = 0 := by omega
      rw [this.1, this.2, h]; rfl
    · right
      have hv3 : v3 = 0 := by omega
      rw [hv3, mul_zero] at hv
      have : v1 = 0 ∧ v2 = 0 := by omega
      rw [this.1, this.2, hv3]; rfl

theorem card_gen (M : ℕ) : (generators M).card = M + 1 := by
  unfold generators
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro i j h
  simp only [Prod.mk.injEq] at h
  exact h.1

end OMA.X_mo_347262

theorem OMA.solution : type_of% @OMA.S_mo_347262.main :=
  fun M => ⟨fun x => OMA.X_mo_347262.atom_iff M x, OMA.X_mo_347262.card_gen M⟩
