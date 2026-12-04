import OMAStatements.S_mo_476950

theorem OMA.solution : type_of% @OMA.S_mo_476950.main := by
  intro X _ f g hf hg hfg
  have hff (x : X) : f (f x) = f x := DFunLike.congr_fun hf x
  have hgg (x : X) : g (g x) = g x := DFunLike.congr_fun hg x
  have hcomm (x : X) : f (g x) = g (f x) := DFunLike.congr_fun hfg x
  change (f.comp g).comp (f.comp g) = f.comp g ∧
    Set.range (f.comp g) = {x | f x = x ∧ g x = x} ∧
    (f.comp g).comp f = f.comp g ∧ (f.comp g).comp g = f.comp g ∧ _
  have hpF (x : X) : f (g (f x)) = f (g x) := by rw [← hcomm x, hff]
  have hpG (x : X) : f (g (g x)) = f (g x) := by rw [hgg]
  refine ⟨?_, ?_, sSupHom.ext hpF, sSupHom.ext hpG, ?_⟩
  · apply sSupHom.ext
    intro x
    exact (hpF (g x)).trans (hpG x)
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      change f (f (g y)) = f (g y) ∧ g (f (g y)) = f (g y)
      exact ⟨hff (g y), ((hcomm (g y)).symm.trans (hpG y))⟩
    · rintro ⟨hx, hy⟩
      exact ⟨x, show f (g x) = x from (congrArg f hy).trans hx⟩
  · intro Y _ q
    constructor
    · rintro ⟨hqf, hqg⟩
      exact sSupHom.ext fun x => (DFunLike.congr_fun hqf (g x)).trans
        (DFunLike.congr_fun hqg x)
    · intro hqp
      have h (x : X) : q (f (g x)) = q x := DFunLike.congr_fun hqp x
      exact ⟨sSupHom.ext fun x => ((h (f x)).symm.trans (congrArg q (hpF x))).trans (h x),
        sSupHom.ext fun x => ((h (g x)).symm.trans (congrArg q (hpG x))).trans (h x)⟩
