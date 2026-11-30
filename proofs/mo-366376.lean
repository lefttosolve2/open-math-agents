import OMAStatements.S_mo_366376
import Mathlib


theorem OMA.mo366376_mem_row (I : LowerSet (Fin 2)) (x : Fin 2) :
    x ∈ OMA.S_mo_366376.row I ↔ ∃ y : Fin 2, (y ∉ I ∧ ∀ z : Fin 2, z ∉ I → z ≤ y → y ≤ z) ∧ x ≤ y := by
  unfold OMA.S_mo_366376.row
  simp only [mem_lowerClosure, Set.mem_setOf_eq, Minimal]

theorem OMA.mo366376_mem_star (a b : LowerSet (Fin 2)) (x : Fin 2) :
    x ∈ OMA.S_mo_366376.star a b ↔ (x ∈ a ∨ x ∈ b) ∧
      ∃ y : Fin 2, ((y ∉ a ∨ y ∉ b) ∧ ∀ z : Fin 2, (z ∉ a ∨ z ∉ b) → z ≤ y → y ≤ z) ∧ x ≤ y := by
  have hm : ∀ y : Fin 2, y ∈ a ⊓ b ↔ y ∈ a ∧ y ∈ b := fun y => Iff.rfl
  show (x ∈ a ∨ x ∈ b) ∧ x ∈ OMA.S_mo_366376.row (a ⊓ b) ↔ _
  rw [OMA.mo366376_mem_row]
  simp only [hm, not_and_or]

theorem OMA.mo366376_bot (x : Fin 2) : x ∈ (⊥ : LowerSet (Fin 2)) ↔ False := by
  rw [← SetLike.mem_coe, LowerSet.coe_bot]
  simp

theorem OMA.mo366376_low (e : LowerSet (Fin 2)) : (1 : Fin 2) ∈ e → (0 : Fin 2) ∈ e :=
  fun h => e.lower (Fin.zero_le _) h

theorem OMA.mo366376_nonassoc :
    ¬ (∀ a b c : LowerSet (Fin 2), OMA.S_mo_366376.star (OMA.S_mo_366376.star a b) c = OMA.S_mo_366376.star a (OMA.S_mo_366376.star b c)) := by
  intro h
  have h1 := congrArg (fun I : LowerSet (Fin 2) => (1 : Fin 2) ∈ I) (h ⊥ ⊤ ⊤)
  have c1 : ¬ ((1 : Fin 2) ≤ 0) := by decide
  have c2 : (0 : Fin 2) ≤ 1 := by decide
  simp only [OMA.mo366376_mem_star, LowerSet.mem_top, OMA.mo366376_bot, Fin.exists_fin_two,
    Fin.forall_fin_two, eq_iff_iff, c1, c2, le_refl] at h1
  tauto

theorem OMA.mo366376_nonunital :
    ¬ (∃ e : LowerSet (Fin 2), ∀ x : LowerSet (Fin 2), OMA.S_mo_366376.star e x = x) := by
  rintro ⟨e, he⟩
  have h1 := SetLike.ext_iff.mp (he ⊤)
  have h2 := SetLike.ext_iff.mp (he ⊥)
  have hl := OMA.mo366376_low e
  have a0 := h1 0
  have a1 := h1 1
  have b0 := h2 0
  have c1 : ¬ ((1 : Fin 2) ≤ 0) := by decide
  have c2 : (0 : Fin 2) ≤ 1 := by decide
  simp only [OMA.mo366376_mem_star, LowerSet.mem_top, OMA.mo366376_bot, Fin.exists_fin_two,
    Fin.forall_fin_two, c1, c2, le_refl] at a0 a1 b0
  tauto

theorem OMA.solution : type_of% @OMA.S_mo_366376.main :=
  ⟨OMA.mo366376_nonassoc, OMA.mo366376_nonunital⟩
