import OMAStatements.S_mo_117478

open MeasureTheory

lemma OMA.S_mo_117478.zero_of (u : OMA.S_mo_117478.Space → ℝ) (h1 : ContDiff ℝ ⊤ u)
    (h2 : HasCompactSupport u) : u = 0 := by
  have ha : AnalyticOnNhd ℝ u Set.univ := h1.analyticOnNhd
  have hK := h2.isCompact
  have : ∃ z, z ∉ tsupport u := by
    by_contra hc
    push_neg at hc
    have : tsupport u = Set.univ := Set.eq_univ_of_forall hc
    rw [this] at hK
    exact noncompact_univ _ hK
  obtain ⟨z, hz⟩ := this
  have hz' := (notMem_tsupport_iff_eventuallyEq).1 hz
  funext x
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) hz' (Set.mem_univ x)

lemma OMA.S_mo_117478.adm (s : Set OMA.S_mo_117478.Space) :
    IsLeast (OMA.S_mo_117478.admissible s) 0 := by
  refine ⟨⟨le_refl _, ?_⟩, fun C hC => hC.1⟩
  intro u h1 h2
  have := OMA.S_mo_117478.zero_of u h1 h2
  subst this
  simp

theorem OMA.solution : type_of% @OMA.S_mo_117478.main := by
  refine ⟨0, OMA.S_mo_117478.adm _, ?_⟩
  simpa using OMA.S_mo_117478.adm _
