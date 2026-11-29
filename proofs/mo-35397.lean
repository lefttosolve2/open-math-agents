import OMAStatements.S_mo_35397

open scoped commutatorElement

theorem OMA.solution : type_of% @OMA.S_mo_35397.main := by
  intro ι G _ g
  constructor
  · intro hg
    rw [commutator_eq_closure] at hg
    have hg' : g ∈ (Subgroup.closure (commutatorSet (∀ i, G i))).toSubmonoid := hg
    rw [Subgroup.closure_toSubmonoid] at hg'
    have key : ∀ l : List (∀ i, G i), (∀ y ∈ l, y ∈ commutatorSet (∀ i, G i) ∪
        (commutatorSet (∀ i, G i))⁻¹) →
        ∃ l' : List ((∀ i, G i) × (∀ i, G i)),
          l.prod = (l'.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod := by
      intro l
      induction l with
      | nil => intro _; exact ⟨[], by simp⟩
      | cons y l ih =>
        intro hl
        obtain ⟨l', hl'⟩ := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
        have hy := hl y List.mem_cons_self
        rcases hy with hy | hy
        · obtain ⟨a, b, rfl⟩ := mem_commutatorSet_iff.mp hy
          exact ⟨(a, b) :: l', by simp [hl', commutatorElement_def]⟩
        · obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.mp (show y⁻¹ ∈ commutatorSet _ from hy)
          have : y = ⁅b, a⁆ := by
            rw [← commutatorElement_inv, hab]; simp
          exact ⟨(b, a) :: l', by simp [hl', this, commutatorElement_def]⟩
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hg'
    have this := key l hl
    obtain ⟨l', hl'⟩ := this
    refine ⟨l'.length, fun i => ⟨l'.map fun p => (p.1 i, p.2 i), by simp, ?_⟩⟩
    rw [hl']
    have := map_list_prod (Pi.evalMonoidHom G i) (l'.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹)
    simp only [Pi.evalMonoidHom_apply] at this
    rw [this]
    simp [List.map_map, Function.comp_def, commutatorElement_def]
  · rintro ⟨c, hc⟩
    induction c generalizing g with
    | zero =>
      have : g = 1 := by
        funext i
        obtain ⟨l, hl, h⟩ := hc i
        have : l = [] := List.length_eq_zero_iff.mp (by omega)
        subst this
        simpa using h
      rw [this]; exact one_mem _
    | succ c ih =>
      have hex : ∀ i, ∃ (a b g'' : G i), (∃ l : List (G i × G i), l.length ≤ c ∧
          g'' = (l.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod) ∧ g i = (a * b * a⁻¹ * b⁻¹) * g'' := by
        intro i
        obtain ⟨l, hl, h⟩ := hc i
        cases l with
        | nil => exact ⟨1, 1, 1, ⟨[], by simp, by simp⟩, by simpa using h⟩
        | cons p l =>
          exact ⟨p.1, p.2, _, ⟨l, by simpa using hl, rfl⟩, by simpa using h⟩
      choose a b g'' hg'' hg using hex
      have h1 : g = (a * b * a⁻¹ * b⁻¹) * g'' := by
        funext i
        simp [hg i]
      rw [h1]
      refine Subgroup.mul_mem _ ?_ (ih g'' (fun i => hg'' i))
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
