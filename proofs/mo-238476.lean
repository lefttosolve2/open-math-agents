import OMAStatements.S_mo_238476

open OMA.S_mo_238476

theorem OMA.solution : type_of% @OMA.S_mo_238476.main := by
  constructor
  · intro p hp
    have hthird : Continuous (fun q : V × V × V => q.2.2) :=
      continuous_snd.comp continuous_snd
    have hclosed : IsClosed {q : V × V × V | q.2.2 2 = 0} :=
      isClosed_eq ((continuous_apply (2 : Fin 3)).comp hthird) continuous_const
    refine closure_minimal ?_ hclosed hp
    intro q hq
    change q.1 2 = 0 ∧ q.2.1 2 = 0 ∧
      q.2.2 ∈ Submodule.span ℂ ({q.1, q.2.1} : Set V) at hq
    obtain ⟨hfirst, hsecond, hspan⟩ := hq
    change q.2.2 2 = 0
    refine Submodule.span_induction (p := fun x _ => x 2 = 0) ?_ ?_ ?_ ?_ hspan
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hfirst
      · exact hsecond
    · rfl
    · intro x y _ _ hx hy
      change x 2 + y 2 = 0
      simp [hx, hy]
    · intro a x _ hx
      change a * x 2 = 0
      simp [hx]
  · exact ⟨fun _ => 1, one_ne_zero⟩
