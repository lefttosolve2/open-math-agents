import OMAStatements.S_mo_469845
import Mathlib

theorem OMA.aux_left {V : Type} (G : SimpleGraph V) (n : ℕ) :
    ∀ {x y : V ⊕ Fin n} (p : (G.map (Function.Embedding.inl : V ↪ V ⊕ Fin n)).Walk x y),
      ¬ p.Nil → ∀ z ∈ p.support, ∃ a : V, z = Sum.inl a := by
  intro x y p
  induction p with
  | nil => intro h; exact absurd SimpleGraph.Walk.Nil.nil h
  | @cons u v w h p ih =>
    intro _ z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    obtain ⟨a, b, -, ha, hb⟩ := (SimpleGraph.map_adj _ _ _ _).1 h
    rcases hz with rfl | hz
    · exact ⟨a, ha.symm⟩
    · by_cases hp : p.Nil
      · have hvw := hp.eq
        subst hvw
        rw [SimpleGraph.Walk.nil_iff_eq_nil.1 hp, SimpleGraph.Walk.support_nil,
          List.mem_singleton] at hz
        exact ⟨b, hz.trans hb.symm⟩
      · exact ih hp z hz

theorem OMA.aux_card {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (n : ℕ) :
    Nat.card (OMA.S_mo_469845.RootedCycles
      (G.map (Function.Embedding.inl : V ↪ V ⊕ Fin n))) ≤
      Nat.card (V × {l : List V // l.Nodup}) := by
  classical
  let φ : V ⊕ Fin n → V := Sum.elim id (fun _ => Classical.arbitrary V)
  have hφ : ∀ z : V ⊕ Fin n, (∃ a, z = Sum.inl a) → Sum.inl (φ z) = z := by
    rintro _ ⟨a, rfl⟩
    rfl
  have key : ∀ c : OMA.S_mo_469845.RootedCycles
      (G.map (Function.Embedding.inl : V ↪ V ⊕ Fin n)),
      ∀ z ∈ c.2.1.support, Sum.inl (φ z) = z :=
    fun c z hz => hφ z (OMA.aux_left G n c.2.1 c.2.2.not_nil z hz)
  let F : OMA.S_mo_469845.RootedCycles (G.map (Function.Embedding.inl : V ↪ V ⊕ Fin n)) →
      V × {l : List V // l.Nodup} := fun c =>
    (φ c.1, ⟨c.2.1.support.tail.map φ, by
      refine List.Nodup.map_on ?_ c.2.2.support_nodup
      intro x hx y hy hxy
      rw [← key c x (List.mem_of_mem_tail hx), ← key c y (List.mem_of_mem_tail hy), hxy]⟩)
  have hF : Function.Injective F := by
    rintro ⟨x, w, hw⟩ ⟨x', w', hw'⟩ h
    simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hx : x = x' := by
      rw [← key ⟨x, w, hw⟩ x w.start_mem_support, ← key ⟨x', w', hw'⟩ x' w'.start_mem_support,
        h1]
    subst hx
    have e1 : (w.support.tail.map φ).map Sum.inl = w.support.tail := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id w.support.tail]
      exact List.map_congr_left (fun z hz => key ⟨x, w, hw⟩ z (List.mem_of_mem_tail hz))
    have e2 : (w'.support.tail.map φ).map Sum.inl = w'.support.tail := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id w'.support.tail]
      exact List.map_congr_left (fun z hz => key ⟨x, w', hw'⟩ z (List.mem_of_mem_tail hz))
    have h3 : w.support.tail = w'.support.tail := by
      rw [← e1, ← e2, h2]
    have h4 : w = w' :=
      SimpleGraph.Walk.ext_support (by rw [w.support_eq_cons, w'.support_eq_cons, h3])
    subst h4
    rfl
  exact Nat.card_le_card_of_injective F hF

theorem OMA.solution : type_of% @OMA.S_mo_469845.main := by
  classical
  intro V _ _ G
  refine ⟨Fintype.card (V × {l : List V // l.Nodup}),
    G.map (Function.Embedding.inl :
      V ↪ V ⊕ Fin (Fintype.card (V × {l : List V // l.Nodup}))),
    ⟨SimpleGraph.Embedding.map _ G⟩, ?_⟩
  refine (OMA.aux_card G _).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  exact Nat.le_add_left _ _
