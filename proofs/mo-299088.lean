import OMAStatements.S_mo_299088
open OMA.S_mo_299088

theorem OMA.solution : type_of% @OMA.S_mo_299088.main := by
  intro G inst
  classical
  constructor
  · intro h a b c d
    let s : Finset G := {a,b,c,d}
    let H : Subgroup G := Subgroup.closure (s : Set G)
    have hs : s.card ≤ 4 := by
      have h₁ := Finset.card_insert_le a ({b,c,d} : Finset G)
      have h₂ := Finset.card_insert_le b ({c,d} : Finset G)
      have h₃ := Finset.card_insert_le c ({d} : Finset G)
      simp only [Finset.card_singleton] at h₃
      dsimp [s]
      omega
    have ha : a ∈ H := Subgroup.subset_closure (by simp [s])
    have hb : b ∈ H := Subgroup.subset_closure (by simp [s])
    have hc : c ∈ H := Subgroup.subset_closure (by simp [s])
    have hd : d ∈ H := Subgroup.subset_closure (by simp [s])
    have hm := h H ⟨s, hs, rfl⟩ ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩
    exact congrArg Subtype.val hm
  · intro h H hgen a b c d
    apply Subtype.ext
    exact h a b c d