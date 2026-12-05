import OMAStatements.S_mo_299088
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_299088.main := by
  intro G _
  constructor
  · intro hall a b c d
    classical
    have hH := hall (Subgroup.closure ((({a, b, c, d} : Finset G)) : Set G))
      ⟨{a, b, c, d}, Finset.card_le_four, rfl⟩
    have ha : a ∈ Subgroup.closure ((({a, b, c, d} : Finset G)) : Set G) :=
      Subgroup.subset_closure (by simp)
    have hb : b ∈ Subgroup.closure ((({a, b, c, d} : Finset G)) : Set G) :=
      Subgroup.subset_closure (by simp)
    have hc : c ∈ Subgroup.closure ((({a, b, c, d} : Finset G)) : Set G) :=
      Subgroup.subset_closure (by simp)
    have hd : d ∈ Subgroup.closure ((({a, b, c, d} : Finset G)) : Set G) :=
      Subgroup.subset_closure (by simp)
    have h := hH ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩
    have h2 := congrArg Subtype.val h
    simpa [commutatorElement_def] using h2
  · intro hG H _ a b c d
    apply Subtype.ext
    have h := hG (a : G) (b : G) (c : G) (d : G)
    simpa [commutatorElement_def] using h
