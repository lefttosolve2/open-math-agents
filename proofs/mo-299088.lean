import OMAStatements.S_mo_299088

open OMA.S_mo_299088
open scoped commutatorElement

theorem OMA.solution : type_of% @OMA.S_mo_299088.main := by
  intro G _
  classical
  constructor
  · intro h a b c d
    let s : Finset G := {a,b,c,d}
    let H := Subgroup.closure (s : Set G)
    have hcard : s.card ≤ 4 := by
      calc
        s.card ≤ (insert b (insert c ({d} : Finset G)) : Finset G).card + 1 := Finset.card_insert_le _ _
        _ ≤ ((insert c ({d} : Finset G) : Finset G).card + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) _
        _ ≤ 4 := by
          have hc := Finset.card_insert_le c ({d} : Finset G)
          simp only [Finset.card_singleton] at hc
          omega
    have hmem (x : G) (hx : x ∈ s) : x ∈ H := Subgroup.subset_closure hx
    have hm := h H ⟨s,hcard,rfl⟩
      ⟨a,hmem a (by simp [s])⟩ ⟨b,hmem b (by simp [s])⟩
      ⟨c,hmem c (by simp [s])⟩ ⟨d,hmem d (by simp [s])⟩
    exact congrArg Subtype.val hm
  · intro h H _ a b c d
    apply Subtype.ext
    exact h a b c d
