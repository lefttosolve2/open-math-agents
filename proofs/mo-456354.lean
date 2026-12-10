import OMAStatements.S_mo_456354

open MeasureTheory ProbabilityTheory OMA.S_mo_456354

theorem OMA.solution : type_of% @OMA.S_mo_456354.main := by
  intro Ω m P hP d k T b σ g f itoInt W ξ₁ ξ₂ X₁ X₂ Y₁ Y₂ Z₁ Z₂
    hW hi₁ hi₂ hξ hstrong hyw hsol₁ hsol₂
  let μ := fun t => Measure.map (fun ω => X₁ ω t) P
  obtain ⟨Φ, hΦ, hrepr, htransport⟩ := hyw μ ξ₁ X₁ Y₁ Z₁ hi₁ hsol₁
  have hjoint := hξ.prodMk (IdentDistrib.refl hW) hi₁ hi₂
  have hlaw (t : ℝ) :
      μ t = Measure.map (fun ω => (Φ (ξ₂ ω, W ω)).1 t) P := by
    have h := hjoint.comp ((measurable_pi_apply t).comp (measurable_fst.comp hΦ))
    calc
      μ t = Measure.map (fun ω => (Φ (ξ₁ ω, W ω)).1 t) P :=
        Measure.map_congr (hrepr.mono fun ω hω => congrArg (fun p => p.1 t) hω)
      _ = _ := h.map_eq
  have hnew := htransport ξ₂ hi₂ hξ
  have hmf : IsMeanFieldFBSDE P T b σ g f itoInt W ξ₂
      (fun ω => (Φ (ξ₂ ω, W ω)).1)
      (fun ω => (Φ (ξ₂ ω, W ω)).2.1)
      (fun ω => (Φ (ξ₂ ω, W ω)).2.2) := by
    unfold IsMeanFieldFBSDE
    rw [← funext hlaw]
    exact hnew
  intro s hs
  rw [show Measure.map (fun ω => X₁ ω s) P = μ s from rfl, hlaw s]
  exact Measure.map_congr
    ((hstrong ξ₂ ξ₂ _ X₂ _ Y₂ _ Z₂ Filter.EventuallyEq.rfl hmf hsol₂ s hs).mono
      fun ω hω => congrArg Prod.fst hω)
