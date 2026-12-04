import OMAStatements.S_mo_381162
open OMA.S_mo_381162

theorem OMA.solution : type_of% @OMA.S_mo_381162.main := by
  classical
  constructor
  · intro L _ _ M _ reals hinj
    by_contra! h
    choose φ hφ using h
    have hφinj : Function.Injective φ := by
      intro r s hrs
      apply hinj
      have hr := (hφ r (reals r)).2 rfl
      rw [hrs] at hr
      exact (hφ s (reals r)).1 hr
    exact not_countable (hφinj.countable)
  · intro M _ reals hinj
    exact not_countable (hinj.countable)
