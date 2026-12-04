import OMAStatements.S_mo_484835

open OMA.S_mo_484835

lemma mo484835_transversal_subset {X : Type*} (r : Setoid X) (s : Set X)
    (h : ∀ x, ∃ y, y ∈ s ∧ r.r x y) :
    ∃ T, IsTransversal r T ∧ T ⊆ s := by
  classical
  have hq : ∀ q : Quotient r, ∃ y, y ∈ s ∧ Quotient.mk r y = q := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    obtain ⟨y, hy, hxy⟩ := h x
    exact ⟨y, hy, (Quotient.sound hxy).symm⟩
  choose f hf using hq
  refine ⟨Set.range f, ?_, ?_⟩
  · intro x
    refine ⟨f (Quotient.mk r x), ⟨⟨_, rfl⟩, Quotient.exact (hf _).2.symm⟩, ?_⟩
    rintro z ⟨⟨q, rfl⟩, hz⟩
    have heq : Quotient.mk r x = q := (Quotient.sound hz).trans (hf q).2
    exact congrArg f heq.symm
  · rintro y ⟨q, rfl⟩
    exact (hf q).1

def mo484835_topology : TopologicalSpace Bool where
  IsOpen U := U.Nonempty → true ∈ U
  isOpen_univ := fun _ => Set.mem_univ _
  isOpen_inter := by
    intro U V hU hV h
    obtain ⟨x, hxU, hxV⟩ := h
    exact ⟨hU ⟨x, hxU⟩, hV ⟨x, hxV⟩⟩
  isOpen_sUnion := by
    intro S hS h
    obtain ⟨x, hx⟩ := h
    obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.1 hx
    exact Set.mem_sUnion.2 ⟨U, hU, hS U hU ⟨x, hxU⟩⟩

lemma mo484835_singleton (b : Bool) : IsTransversal (⊤ : Setoid Bool) {b} := by
  intro x
  refine ⟨b, ⟨by simp, trivial⟩, ?_⟩
  intro y hy
  simpa using hy.1

theorem OMA.solution : type_of% @OMA.S_mo_484835.main := by
  classical
  constructor
  · intro X _ r
    constructor
    · constructor
      · intro hd U hU hn
        by_contra h
        have hs : ∀ x, ∃ y, y ∈ Uᶜ ∧ r.r x y := by
          intro x
          have hx : ¬ {y | r.r x y} ⊆ U := fun hsub => h ⟨x, hsub⟩
          obtain ⟨y, hy, hyU⟩ := Set.not_subset.mp hx
          exact ⟨y, hyU, hy⟩
        obtain ⟨T, hT, hsT⟩ := mo484835_transversal_subset r Uᶜ hs
        obtain ⟨y, hy⟩ := dense_iff_inter_open.1 (hd T hT) U hU hn
        first
        | exact (hsT hy.2) hy.1
        | exact (hsT hy.1) hy.2
      · intro h T hT
        refine dense_iff_inter_open.2 ?_
        intro U hU hn
        obtain ⟨x, hx⟩ := h U hU hn
        obtain ⟨y, hy, _⟩ := hT x
        exact ⟨y, by first | exact ⟨hx hy.2, hy.1⟩ | exact ⟨hy.1, hx hy.2⟩⟩
    · intro hd
      obtain ⟨T, hT, _⟩ := mo484835_transversal_subset r Set.univ
        (fun x => ⟨x, Set.mem_univ x, r.refl x⟩)
      exact ⟨T, hT, hd T hT⟩
  · refine ⟨mo484835_topology, ?_⟩
    letI : TopologicalSpace Bool := mo484835_topology
    constructor
    · refine ⟨{true}, mo484835_singleton true, dense_iff_inter_open.2 ?_⟩
      intro U hU hn
      have ht : true ∈ U := hU hn
      exact ⟨true, by simp [ht]⟩
    · intro hs
      have hd := hs {false} (mo484835_singleton false)
      have ho : IsOpen ({true} : Set Bool) := fun _ => by simp
      have hn : ({true} : Set Bool).Nonempty := ⟨true, by simp⟩
      have hi := dense_iff_inter_open.1 hd _ ho hn
      rcases hi with ⟨b, hb⟩
      simpa using hb
