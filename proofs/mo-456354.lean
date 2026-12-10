import OMAStatements.S_mo_456354

open OMA.S_mo_456354
open MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_456354.main := by
  intro Ω mΩ P hP d k T b σ g f itoInt W ξ₁ ξ₂ X₁ X₂ Y₁ Y₂ Z₁ Z₂
  intro hW hi₁ hi₂ hξ hstrong hyw h₁ h₂
  obtain ⟨Φ, hΦ, heq, htransfer⟩ :=
    hyw (fun s => Measure.map (fun ω => X₁ ω s) P) ξ₁ X₁ Y₁ Z₁ hi₁ h₁
  have hpair := hξ.prodMk (IdentDistrib.refl hW) hi₁ hi₂
  have hdist := hpair.comp hΦ
  have hlaw (s : ℝ) :
      Measure.map (fun ω => X₁ ω s) P =
        Measure.map (fun ω => (Φ (ξ₂ ω, W ω)).1 s) P := by
    have hproj := hdist.comp ((measurable_pi_apply s).comp measurable_fst)
    calc
      _ = Measure.map (fun ω => (Φ (ξ₁ ω, W ω)).1 s) P := by
        apply Measure.map_congr
        filter_upwards [heq] with ω hω
        exact congrArg (fun p => p.1 s) hω
      _ = _ := hproj.map_eq
  have hnew := htransfer ξ₂ hi₂ hξ
  have hflow :
      (fun s => Measure.map (fun ω => X₁ ω s) P) =
        (fun s => Measure.map (fun ω => (Φ (ξ₂ ω, W ω)).1 s) P) :=
    funext hlaw
  rw [hflow] at hnew
  have hm :
      IsMeanFieldFBSDE P T b σ g f itoInt W ξ₂
        (fun ω => (Φ (ξ₂ ω, W ω)).1)
        (fun ω => (Φ (ξ₂ ω, W ω)).2.1)
        (fun ω => (Φ (ξ₂ ω, W ω)).2.2) := hnew
  intro s hs
  have hu := hstrong ξ₂ ξ₂ _ X₂ _ Y₂ _ Z₂ (Filter.EventuallyEq.rfl) hm h₂ s hs
  rw [hlaw]
  apply Measure.map_congr
  filter_upwards [hu] with ω hω
  exact congrArg Prod.fst hω
