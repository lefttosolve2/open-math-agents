import OMAStatements.S_mo_369793

/-!
Fixed states of the delayed iteration, asked by user3799934.
The canonical state representation was contributed by Genbox.
-/
theorem OMA.solution : type_of% @OMA.S_mo_369793.main := by
  intro X Y f g s
  change (((f s.1.1 s.1.2, g s.2.1 s.2.2), s.1) = s) ↔ _
  constructor
  · intro h
    have hist : s.1 = s.2 := congrArg Prod.snd h
    have hg : g s.2.1 s.2.2 = s.1.2 := congrArg (fun u => u.1.2) h
    exact ⟨hist.symm, congrArg (fun u => u.1.1) h, by simpa only [← hist] using hg⟩
  · rintro ⟨hist, hx, hy⟩
    exact Prod.ext (Prod.ext hx (by simpa only [hist] using hy)) hist.symm
