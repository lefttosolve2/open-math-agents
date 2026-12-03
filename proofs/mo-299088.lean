import OMAStatements.S_mo_299088

namespace OMA.P_mo_299088

open OMA.S_mo_299088
open scoped commutatorElement

theorem solution : ∀ (G : Type*) [Group G],
  (∀ H : Subgroup G, (∃ s : Finset G, s.card ≤ 4 ∧ Subgroup.closure (s : Set G) = H) → metabelian H)
    ↔ metabelian G := by
  intro G _
  classical
  constructor
  · intro h a b c d
    let s : Finset G := {a, b, c, d}
    have hcard : s.card ≤ 4 := by
      have h1 : ({a, b, c, d} : Finset G).card ≤ ({b, c, d} : Finset G).card + 1 :=
        Finset.card_insert_le _ _
      have h2 : ({b, c, d} : Finset G).card ≤ ({c, d} : Finset G).card + 1 :=
        Finset.card_insert_le _ _
      have h3 : ({c, d} : Finset G).card ≤ ({d} : Finset G).card + 1 :=
        Finset.card_insert_le _ _
      have h4 : ({d} : Finset G).card = 1 := Finset.card_singleton d
      dsimp only [s]
      omega
    have hm := h (Subgroup.closure (s : Set G)) ⟨s, hcard, rfl⟩
    let a' : Subgroup.closure (s : Set G) := ⟨a, Subgroup.subset_closure (by simp [s])⟩
    let b' : Subgroup.closure (s : Set G) := ⟨b, Subgroup.subset_closure (by simp [s])⟩
    let c' : Subgroup.closure (s : Set G) := ⟨c, Subgroup.subset_closure (by simp [s])⟩
    let d' : Subgroup.closure (s : Set G) := ⟨d, Subgroup.subset_closure (by simp [s])⟩
    have := congr_arg Subtype.val (hm a' b' c' d')
    simpa [commutatorElement_def, a', b', c', d'] using this
  · intro h H _ a b c d
    apply Subtype.ext
    simpa [commutatorElement_def] using h a.1 b.1 c.1 d.1

end OMA.P_mo_299088

theorem OMA.solution : type_of% @OMA.S_mo_299088.main := OMA.P_mo_299088.solution
