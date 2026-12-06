import OMAStatements.S_mo_430750

theorem OMA.solution : type_of% @OMA.S_mo_430750.main := by
  intro X Y _ _ f g C D K L hg hgf hfg
  constructor
  · intro x x'
    have h1 := dist_triangle x (g (f x)) x'
    have h2 := dist_triangle (g (f x)) (g (f x')) x'
    have h3 := hg (f x) (f x')
    have h4 := hgf x
    have h5 := hgf x'
    rw [dist_comm (g (f x)) x] at h4
    linarith
  · intro y
    exact ⟨g y, hfg y⟩