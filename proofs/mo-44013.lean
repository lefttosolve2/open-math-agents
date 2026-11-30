import OMAStatements.S_mo_44013

open Set OMA.S_mo_44013

-- A set containing 1, 2 and 3 is required to contain 0.
private def closedSets : ClosureOperator (Set (Fin 4)) :=
  ClosureOperator.ofPred
    (fun s => s ∪ {i | i = 0 ∧ 1 ∈ s ∧ 2 ∈ s ∧ 3 ∈ s})
    (fun s => 1 ∈ s → 2 ∈ s → 3 ∈ s → 0 ∈ s)
    (fun _ _ hi => Or.inl hi)
    (by
      intro s h₁ h₂ h₃
      have mem_of_ne (i : Fin 4) (hi : i ≠ 0) :
          i ∈ s ∪ {j | j = 0 ∧ 1 ∈ s ∧ 2 ∈ s ∧ 3 ∈ s} → i ∈ s := by
        rintro (h | h)
        · exact h
        · exact (hi h.1).elim
      exact Or.inr ⟨rfl, mem_of_ne 1 (by decide) h₁, mem_of_ne 2 (by decide) h₂,
        mem_of_ne 3 (by decide) h₃⟩)
    (by
      intro s t hsub ht i hi
      rcases hi with hi | ⟨rfl, h₁, h₂, h₃⟩
      · exact hsub hi
      · exact ht (hsub h₁) (hsub h₂) (hsub h₃))

private abbrev ClosedFamily := closedSets.Closeds

local instance : CompleteLattice ClosedFamily := closedSets.gi.liftCompleteLattice

private def atom (i : Fin 4) : ClosedFamily :=
  ⟨{i}, by
    change (1 : Fin 4) = i → (2 : Fin 4) = i → (3 : Fin 4) = i → (0 : Fin 4) = i
    rintro rfl h _
    exact (by decide : (2 : Fin 4) ≠ 1) h |>.elim⟩

private def side (i j : Fin 4) : ClosedFamily :=
  ⟨{i, j}, by
    change (1 = i ∨ 1 = j) → (2 = i ∨ 2 = j) → (3 = i ∨ 3 = j) → (0 = i ∨ 0 = j)
    rintro (rfl | rfl) (h₂ | h₂) (h₃ | h₃) <;> omega⟩

@[local simp] private theorem mem_atom (i j : Fin 4) : i ∈ (atom j).val ↔ i = j := Iff.rfl

@[local simp] private theorem mem_side (i j k : Fin 4) :
    i ∈ (side j k).val ↔ i = j ∨ i = k := Iff.rfl

@[local simp] private theorem mem_inf (i : Fin 4) (a b : ClosedFamily) :
    i ∈ (a ⊓ b).val ↔ i ∈ a.val ∧ i ∈ b.val := Iff.rfl

@[local simp] private theorem not_mem_bot (i : Fin 4) : i ∉ (⊥ : ClosedFamily).val := by
  change i ∉ (∅ : Set (Fin 4)) ∪ {j | j = 0 ∧ 1 ∈ (∅ : Set (Fin 4)) ∧
    2 ∈ (∅ : Set (Fin 4)) ∧ 3 ∈ (∅ : Set (Fin 4))}
  simp

private theorem pair_sdiff {a b : ClosedFamily} (hne : a ≠ b) :
    ({a, b} : Set ClosedFamily) \ {a} = {b} := by
  ext y
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hy | hy, hya⟩
    · exact (hya hy).elim
    · exact hy
  · intro hy
    exact ⟨Or.inr hy, hy ▸ hne.symm⟩

private theorem pair_disjoint {a b : ClosedFamily} (hne : a ≠ b) (hab : a ⊓ b = ⊥) :
    MutuallyDisjoint ({a, b} : Set ClosedFamily) := by
  intro x hx
  rcases Set.mem_insert_iff.mp hx with hxa | hxb
  · subst x
    refine ⟨b, ?_, hab⟩
    rw [pair_sdiff hne]
    exact isLUB_singleton
  · have hxb' := Set.mem_singleton_iff.mp hxb
    subst x
    have heq : ({a, b} : Set ClosedFamily) \ {b} = {a} := by
      rw [Set.pair_comm a b, pair_sdiff hne.symm]
    exact ⟨a, heq ▸ isLUB_singleton, (inf_comm b a).trans hab⟩

private theorem atom_le_iff (i : Fin 4) (s : ClosedFamily) : atom i ≤ s ↔ i ∈ s.val := by
  change ({i} : Set (Fin 4)) ⊆ s.val ↔ i ∈ s.val
  exact Set.singleton_subset_iff

private theorem eq_of_membership {a b : ClosedFamily}
    (h : ∀ i : Fin 4, i ∈ a.val ↔ i ∈ b.val) : a = b :=
  Subtype.ext (Set.ext h)

private theorem atom_injective : Function.Injective atom := by
  intro i j hij
  have h : i ∈ (atom j).val := hij ▸ (show i ∈ (atom i).val from Set.mem_singleton i)
  exact Set.mem_singleton_iff.mp h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_44013.main) := by
  intro h
  let rows : Set ClosedFamily := {side 0 1, side 2 3}
  let cols : Set ClosedFamily := {side 0 2, side 1 3}
  have hr : MutuallyDisjoint rows := by
    apply pair_disjoint
    · intro heq
      have hm : (0 : Fin 4) ∈ (side 2 3).val := heq ▸ (show (0 : Fin 4) ∈ (side 0 1).val from Or.inl rfl)
      change (0 : Fin 4) = 2 ∨ (0 : Fin 4) = 3 at hm
      omega
    · apply eq_of_membership
      intro i
      simp only [mem_inf, mem_side, not_mem_bot, iff_false]
      omega
  have hc : MutuallyDisjoint cols := by
    apply pair_disjoint
    · intro heq
      have hm : (0 : Fin 4) ∈ (side 1 3).val := heq ▸ (show (0 : Fin 4) ∈ (side 0 2).val from Or.inl rfl)
      change (0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3 at hm
      omega
    · apply eq_of_membership
      intro i
      simp only [mem_inf, mem_side, not_mem_bot, iff_false]
      omega
  have hmem (i : Fin 4) : atom i ∈ Set.image2 (· ⊓ ·) rows cols := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl
    · refine ⟨side 0 1, Or.inl rfl, side 0 2, Or.inl rfl, eq_of_membership ?_⟩
      intro j
      simp only [mem_inf, mem_side, mem_atom]
      omega
    · refine ⟨side 0 1, Or.inl rfl, side 1 3, Or.inr rfl, eq_of_membership ?_⟩
      intro j
      simp only [mem_inf, mem_side, mem_atom]
      omega
    · refine ⟨side 2 3, Or.inr rfl, side 0 2, Or.inl rfl, eq_of_membership ?_⟩
      intro j
      simp only [mem_inf, mem_side, mem_atom]
      omega
    · refine ⟨side 2 3, Or.inr rfl, side 1 3, Or.inr rfl, eq_of_membership ?_⟩
      intro j
      simp only [mem_inf, mem_side, mem_atom]
      omega
  obtain ⟨s, hs, hsbot⟩ := h ClosedFamily rows cols hr hc (atom 0) (hmem 0)
  have hle (i : Fin 4) (hi : i ≠ 0) : i ∈ s.val :=
    (atom_le_iff i s).mp (hs.1 ⟨hmem i, fun heq => hi (atom_injective heq)⟩)
  have hzero : (0 : Fin 4) ∈ s.val := s.property
    (hle 1 (by decide)) (hle 2 (by decide)) (hle 3 (by decide))
  have hbot : atom 0 = ⊥ := (inf_eq_left.mpr ((atom_le_iff 0 s).mpr hzero)).symm.trans hsbot
  have hfalse : (0 : Fin 4) ∈ (⊥ : ClosedFamily).val := hbot ▸ (Set.mem_singleton 0)
  exact not_mem_bot 0 hfalse
