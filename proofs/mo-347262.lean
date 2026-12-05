import OMAStatements.S_mo_347262

open OMA.S_mo_347262

namespace OMA.P_mo_347262

theorem bal_zero {M : ℕ} {u : Triple} (h : Balanced M u) (hc : u.2.2 = 0) : u = 0 := by
  obtain ⟨a, b, c⟩ := u
  have h' : a + b = M * c := h
  have hc' : c = 0 := hc
  subst hc'
  rw [Nat.mul_zero] at h'
  have h2 : a = 0 ∧ b = 0 := by omega
  obtain ⟨rfl, rfl⟩ := h2
  rfl

theorem atom_mem {M : ℕ} {x : Triple} (h : Atom M x) : x ∈ generators M := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨hb, hne, hdec⟩ := h
  have hb' : a + b = M * c := hb
  simp only [generators, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  rcases Nat.lt_or_ge c 2 with hc | hc
  · have hc01 : c = 0 ∨ c = 1 := by omega
    rcases hc01 with rfl | rfl
    · exact absurd (bal_zero hb rfl) hne
    · rw [Nat.mul_one] at hb'
      exact ⟨a, by omega, rfl, by omega, rfl⟩
  · exfalso
    have hM : M * c = M + M * (c - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    have hM2 : M ≤ M * (c - 1) := Nat.le_mul_of_pos_right M (by omega)
    have g1 : Balanced M (min a M, M - min a M, 1) := by
      show min a M + (M - min a M) = M * 1
      rw [Nat.mul_one]; omega
    have g2 : Balanced M (a - min a M, b - (M - min a M), c - 1) := by
      show (a - min a M) + (b - (M - min a M)) = M * (c - 1)
      omega
    have g3 : ((min a M, M - min a M, 1) : Triple) + (a - min a M, b - (M - min a M), c - 1)
        = (a, b, c) := by
      show ((min a M + (a - min a M), (M - min a M) + (b - (M - min a M)), 1 + (c - 1)) : Triple)
        = (a, b, c)
      simp only [Prod.mk.injEq]; omega
    rcases hdec _ _ g1 g2 g3 with h | h
    · have h4 := congrArg (fun t : Triple => t.2.2) h
      simp at h4
    · have h4 : c - 1 = 0 := congrArg (fun t : Triple => t.2.2) h
      omega

theorem mem_atom {M : ℕ} {x : Triple} (h : x ∈ generators M) : Atom M x := by
  simp only [generators, Finset.mem_image, Finset.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · show i + (M - i) = M * 1
    rw [Nat.mul_one]; omega
  · intro h
    have h4 : (1 : ℕ) = 0 := congrArg (fun t : Triple => t.2.2) h
    omega
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ hu hv huv
    have hc : c + c' = 1 := congrArg (fun t : Triple => t.2.2) huv
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · left; exact bal_zero hu h0
    · right; exact bal_zero hv (by show c' = 0; omega)

end OMA.P_mo_347262

theorem OMA.solution : type_of% @OMA.S_mo_347262.main := by
  intro M
  refine ⟨fun x => ⟨OMA.P_mo_347262.atom_mem, OMA.P_mo_347262.mem_atom⟩, ?_⟩
  unfold generators
  rw [Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj h).1), Finset.card_range]
