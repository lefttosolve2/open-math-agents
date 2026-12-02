import OMAStatements.S_mo_476950

theorem OMA.solution : type_of% @OMA.S_mo_476950.main := by
  intro X _ f g hf hg hfg p
  have hff : ∀ x, f (f x) = f x := fun x => congrArg (fun h : sSupHom X X => h x) hf
  have hgg : ∀ x, g (g x) = g x := fun x => congrArg (fun h : sSupHom X X => h x) hg
  have hcomm : ∀ x, f (g x) = g (f x) := fun x => congrArg (fun h : sSupHom X X => h x) hfg
  have hpf : p.comp f = p := by
    ext x
    change f (g (f x)) = f (g x)
    rw [← hcomm x, hff (g x)]
  have hpg : p.comp g = p := by
    ext x
    change f (g (g x)) = f (g x)
    rw [hgg x]
  have hpp : p.comp p = p := by
    ext x
    change f (g (f (g x))) = f (g x)
    rw [← hcomm (g x), hff (g (g x)), hgg x]
  refine ⟨hpp, ?_, hpf, hpg, ?_⟩
  · ext x
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, rfl⟩
      change f (f (g y)) = f (g y) ∧ g (f (g y)) = f (g y)
      refine ⟨hff (g y), ?_⟩
      rw [← hcomm (g y), hgg y]
    · rintro ⟨hfx, hgx⟩
      refine ⟨x, ?_⟩
      change f (g x) = x
      rw [hgx, hfx]
  · intro Y _ q
    constructor
    · rintro ⟨hqf, hqg⟩
      ext x
      have h1 : q (f (g x)) = q (g x) := congrArg (fun h : sSupHom X Y => h (g x)) hqf
      have h2 : q (g x) = q x := congrArg (fun h : sSupHom X Y => h x) hqg
      exact h1.trans h2
    · intro hqp
      constructor
      · ext x
        have h1 : q (p (f x)) = q (f x) := congrArg (fun h : sSupHom X Y => h (f x)) hqp
        have h2 : p (f x) = p x := congrArg (fun h : sSupHom X X => h x) hpf
        have h3 : q (p x) = q x := congrArg (fun h : sSupHom X Y => h x) hqp
        exact (h1.symm.trans (congrArg q h2)).trans h3
      · ext x
        have h1 : q (p (g x)) = q (g x) := congrArg (fun h : sSupHom X Y => h (g x)) hqp
        have h2 : p (g x) = p x := congrArg (fun h : sSupHom X X => h x) hpg
        have h3 : q (p x) = q x := congrArg (fun h : sSupHom X Y => h x) hqp
        exact (h1.symm.trans (congrArg q h2)).trans h3
