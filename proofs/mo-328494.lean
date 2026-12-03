import OMAStatements.S_mo_328494
import Mathlib
open Filter Metric Set
open scoped Topology

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_328494.main := by
  intro X _ _ Y _ _ n i hi U hU hiU r hr hri f g hg hclose
  have hK : IsCompact (Set.range i) := isCompact_range hi
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hiU
  have hc : IsCompact (cthickening δ (Set.range i)) := isCompact_iff_isClosed_bounded.2 ⟨isClosed_cthickening, hK.isBounded.cthickening⟩
  have hu := hc.uniformContinuousOn_of_continuous (hr.mono hsub)
  have hmem : ∀ k x, dist (g k x) (i (f k x)) < δ →
      g k x ∈ cthickening δ (Set.range i) := by
    intro k x hx
    exact mem_cthickening_of_dist_le (g k x) (i (f k x)) δ (Set.range i) (Set.mem_range_self (f k x)) hx.le
  have hev : ∀ᶠ k in atTop, ∀ x, g k x ∈ cthickening δ (Set.range i) :=
    (hclose δ hδ).mono fun k hk x => hmem k x (hk x)
  constructor
  · filter_upwards [hev] with k hk
    have hgu : Set.range (g k) ⊆ U := by
      rintro _ ⟨x, rfl⟩
      exact hsub (hk x)
    exact ⟨hgu, hr.comp_continuous (hg k) (fun x => hgu (Set.mem_range_self x))⟩
  · intro ε hε
    obtain ⟨η, hη, hηbound⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
    filter_upwards [hev, hclose η hη] with k hk hclosek
    intro x
    have hiMem : i (f k x) ∈ cthickening δ (Set.range i) :=
      mem_cthickening_of_dist_le (i (f k x)) (i (f k x)) δ (Set.range i)
        (Set.mem_range_self _) (by simpa using hδ.le)
    simpa only [hri] using hηbound (g k x) (hk x) (i (f k x)) hiMem (hclosek x)
