import OMAStatements.S_mo_476945

namespace OMA.P_mo_476945

open OMA.S_mo_476945 Filter Topology

theorem solution :
    ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (e : X ≃ Y),
      (∀ (f : X → ℝ) (x : X), IsLocalMin f x ↔ IsLocalMin (f ∘ e.symm) (e x)) ↔
      Continuous e ∧ Continuous e.symm := by
  intro X Y _ _ e
  constructor
  · intro h
    constructor
    · rw [continuous_iff_continuousAt]
      intro x
      rw [Metric.continuousAt_iff]
      intro ε hε
      let g : Y → ℝ := fun y => if dist y (e x) < ε then 0 else -1
      have hg_min : IsLocalMin g (e x) := by
        rw [IsLocalMin, IsMinFilter]
        filter_upwards [Metric.ball_mem_nhds (e x) hε] with y hy
        simp [g, Metric.mem_ball.mp hy, hε]
      have hf_min : IsLocalMin (g ∘ e) x := by
        have hcomp : (g ∘ e) ∘ e.symm = g := by ext y; simp
        rw [h (g ∘ e) x, hcomp]
        exact hg_min
      rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hf_min
      obtain ⟨δ, hδ, hδb⟩ := hf_min
      refine ⟨δ, hδ, fun x' hx' => ?_⟩
      have hle := hδb hx'
      simp only [Function.comp_apply, g, dist_self, hε, ↓reduceIte] at hle
      by_contra hge
      rw [if_neg hge] at hle
      norm_num at hle
    · rw [continuous_iff_continuousAt]
      intro y
      rw [Metric.continuousAt_iff]
      intro ε hε
      let f : X → ℝ := fun x => if dist x (e.symm y) < ε then 0 else -1
      have hf_min : IsLocalMin f (e.symm y) := by
        rw [IsLocalMin, IsMinFilter]
        filter_upwards [Metric.ball_mem_nhds (e.symm y) hε] with x hx
        simp [f, Metric.mem_ball.mp hx, hε]
      have hg_min : IsLocalMin (f ∘ e.symm) y := by
        have := (h f (e.symm y)).mp hf_min
        simpa using this
      rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hg_min
      obtain ⟨δ, hδ, hδb⟩ := hg_min
      refine ⟨δ, hδ, fun y' hy' => ?_⟩
      have hle := hδb hy'
      simp only [Function.comp_apply, f, dist_self, hε, ↓reduceIte] at hle
      by_contra hge
      rw [if_neg hge] at hle
      norm_num at hle
  · rintro ⟨he, heinv⟩ f x
    constructor
    · intro hmin
      rw [IsLocalMin, IsMinFilter] at hmin ⊢
      have hcont : ContinuousAt e.symm (e x) := heinv.continuousAt
      have hev := hcont.eventually (by simpa using hmin)
      filter_upwards [hev] with y hy
      simpa using hy
    · intro hmin
      rw [IsLocalMin, IsMinFilter] at hmin ⊢
      have hcont : ContinuousAt e x := he.continuousAt
      have hev := hcont.eventually hmin
      filter_upwards [hev] with x' hx'
      simpa using hx'

end OMA.P_mo_476945

theorem OMA.solution : type_of% @OMA.S_mo_476945.main := OMA.P_mo_476945.solution
