import OMAStatements.S_mo_460936

open OMA.S_mo_460936 Filter Set
open scoped Topology

private noncomputable def constStage (a b : ℝ) (c : ℂ) : Stage a b 1 where
  f := fun _ => c
  series := PowerSeries.C c
  holo := differentiableOn_const c
  asymptotic n w := by
    cases n with
    | zero =>
      refine ⟨‖c‖, fun z _ => ?_⟩
      simp [remainder]
    | succ n =>
      refine ⟨0, fun z _ => ?_⟩
      simp [remainder]

theorem OMA.solution : type_of% @OMA.S_mo_460936.main := by
  intro a b _ _ hcont
  have hconst : @Continuous _ _ inferInstance (stageTopology a b 1) (constStage a b) := by
    refine continuous_iInf_rng.2 fun n => continuous_iInf_rng.2 fun w =>
      continuous_induced_rng.2 ?_
    cases n with
    | zero =>
      have hrem : ((fun s : Stage a b 1 => UniformFun.ofFun (fun z : w.points =>
          remainder s.f s.series 0 z)) ∘ constStage a b) =
          fun c : ℂ => UniformFun.ofFun (fun _ : w.points => c) := by
        ext c
        simp [constStage, remainder]
      rw [hrem, continuous_iff_continuousAt]
      intro c
      rw [ContinuousAt, UniformFun.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
      intro ε hε
      exact Filter.Eventually.mono (Metric.ball_mem_nhds c hε) fun c' hc' _ => by
        simpa [dist_comm] using hc'
    | succ n =>
      have hrem : ((fun s : Stage a b 1 => UniformFun.ofFun (fun z : w.points =>
          remainder s.f s.series (n + 1) z)) ∘ constStage a b) =
          fun _ : ℂ => UniformFun.ofFun (fun _ : w.points => (0 : ℂ)) := by
        ext c
        simp [constStage, remainder]
      rw [hrem]
      exact continuous_const
  have hgerm : @Continuous _ _ (stageTopology a b 1) (germTopology a b)
      (toGerm (by norm_num : (0 : ℝ) < 1)) :=
    (@continuous_iff_coinduced_le _ _ (toGerm (by norm_num : (0 : ℝ) < 1))
      (stageTopology a b 1) (germTopology a b)).2
      (le_iSup₂ (f := fun r hr =>
        TopologicalSpace.coinduced (toGerm hr) (stageTopology a b r)) 1 (by norm_num))
  have hC : @Continuous ℂ (PowerSeries ℂ) inferInstance
      (Ideal.span {(PowerSeries.X : PowerSeries ℂ)}).adicTopology PowerSeries.C :=
    @Continuous.comp _ _ _ inferInstance (germTopology a b)
      (Ideal.span {(PowerSeries.X : PowerSeries ℂ)}).adicTopology _ _ hcont
      (@Continuous.comp _ _ _ inferInstance (stageTopology a b 1) (germTopology a b) _ _
        hgerm hconst)
  let I : Ideal (PowerSeries ℂ) := Ideal.span {(PowerSeries.X : PowerSeries ℂ)}
  have hopen_ideal : @IsOpen (PowerSeries ℂ) I.adicTopology (I : Set (PowerSeries ℂ)) := by
    have h := @OpenAddSubgroup.isOpen (PowerSeries ℂ) _ I.adicTopology (I.openAddSubgroup 1)
    have heq : (@SetLike.coe (@OpenAddSubgroup (PowerSeries ℂ) _ I.adicTopology)
        (PowerSeries ℂ) _ (I.openAddSubgroup 1)) = (I : Set (PowerSeries ℂ)) := by
      change (↑(I ^ 1) : Set (PowerSeries ℂ)) = ↑I
      rw [pow_one]
    rwa [heq] at h
  have hpre : (PowerSeries.C ⁻¹' (I : Set (PowerSeries ℂ))) = ({0} : Set ℂ) := by
    ext c
    simp only [Set.mem_preimage, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · intro hc
      rw [Ideal.mem_span_singleton] at hc
      rcases hc with ⟨g, hg⟩
      have := congr_arg PowerSeries.constantCoeff hg
      simpa using this
    · rintro rfl
      simp
  have hopen0 : IsOpen ({0} : Set ℂ) := by
    rw [← hpre]
    exact @Continuous.isOpen_preimage _ _ inferInstance I.adicTopology _ hC _ hopen_ideal
  rw [Metric.isOpen_iff] at hopen0
  rcases hopen0 0 rfl with ⟨ε, hε, hball⟩
  have hmem : ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
    simp [Metric.mem_ball, abs_of_pos hε]
    linarith
  have hzero : ((ε / 2 : ℝ) : ℂ) = 0 := hball hmem
  have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : ε / 2 ≠ 0)
  exact hne hzero
