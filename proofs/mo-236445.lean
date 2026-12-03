import OMAStatements.S_mo_236445

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_236445.main := by
  intro m G A _ _ Gi _ Ki g a gi hg ha hgL haL
  have hk : g.ker ≤ a.ker := by
    intro w hw
    have h : ∀ᶠ i : ℕ in atTop, a w = 1 := by
      filter_upwards [hgL w, haL w] with i hi hj
      exact hj.mp ((hi.mpr (MonoidHom.mem_ker.mp hw)).symm ▸ (Ki i).one_mem)
    exact h.exists.choose_spec
  let φ := g.liftOfSurjective hg ⟨a, hk⟩
  have hc : φ.comp g = a := MonoidHom.liftOfRightInverse_comp _ _ _ _
  refine ⟨φ, ?_, hc, fun w => ?_⟩
  · intro y
    obtain ⟨w, rfl⟩ := ha y
    exact ⟨g w, DFunLike.congr_fun hc w⟩
  · rw [MonoidHom.mem_ker, show φ (g w) = a w from DFunLike.congr_fun hc w]
    constructor
    · intro h
      filter_upwards [haL w] with i hi using hi.mpr h
    · intro h
      have he : ∀ᶠ i : ℕ in atTop, a w = 1 := by
        filter_upwards [haL w, h] with i hi hw using hi.mp hw
      exact he.exists.choose_spec
