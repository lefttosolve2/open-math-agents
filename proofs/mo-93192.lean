import OMAStatements.S_mo_93192

open Filter Set OMA.S_mo_93192
open scoped Topology

private theorem bastiani_pi (ι : Type) (k : ℕ) :
    ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      (U : Set E) (f : E → ι → ℝ),
      Bastiani k U f ↔ ∀ i : ι, Bastiani k U (fun x => f x i) := by
  induction k with
  | zero =>
    intro E _ _ _ U f
    simp only [Bastiani, continuousOn_pi]
  | succ k ih =>
    intro E _ _ _ U f
    simp only [Bastiani]
    constructor
    · rintro ⟨hc, df, hd, hdf⟩ i
      refine ⟨(continuousOn_pi.mp hc) i, (fun x => df x i), ?_,
        (ih _ _ _).mp hdf i⟩
      intro x hx v
      exact (tendsto_pi_nhds.mp (hd x hx v)) i
    · intro h
      choose df hd hdf using fun i => (h i).2
      refine ⟨continuousOn_pi.mpr (fun i => (h i).1), (fun x i => df i x), ?_,
        (ih _ _ _).mpr hdf⟩
      intro x hx v
      exact tendsto_pi_nhds.mpr (fun i => hd i x hx v)

theorem OMA.solution : type_of% @OMA.S_mo_93192.main := by
  intro E ι _ _ _ _ _ _ U _ f
  constructor
  · intro h i k
    exact (bastiani_pi ι k E U f).mp (h k) i
  · intro h k
    exact (bastiani_pi ι k E U f).mpr (fun i => h i k)
