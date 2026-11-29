import OMAStatements.S_mo_394346

theorem OMA.solution : type_of% @OMA.S_mo_394346.main := by
  let φ : ℝ → ℝ := fun θ => (1 - Real.cos θ) / 2
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (contDiff_const.sub Real.contDiff_cos).div_const _
  have hmaps : Set.MapsTo φ Set.univ (Set.Icc 0 1) := by
    intro θ _
    have h1 := Real.neg_one_le_cos θ
    have h2 := Real.cos_le_one θ
    constructor <;> simp only [φ] <;> linarith
  refine ⟨fun f => f ∘ φ, fun f g => rfl, fun c f => rfl, ?_, ?_⟩
  · intro f hf
    refine ⟨?_, ?_⟩
    · rw [← contDiffOn_univ]
      exact hf.comp hφ.contDiffOn hmaps
    · intro θ
      simp [φ, Real.cos_add_two_pi]
  · intro f g _ _ h x hx
    have hx1 : -1 ≤ 1 - 2 * x := by linarith [hx.2]
    have hx2 : 1 - 2 * x ≤ 1 := by linarith [hx.1]
    have e : φ (Real.arccos (1 - 2 * x)) = x := by
      simp only [φ]; rw [Real.cos_arccos hx1 hx2]; ring
    have := congrFun h (Real.arccos (1 - 2 * x))
    simp only [Function.comp, e] at this
    exact this

