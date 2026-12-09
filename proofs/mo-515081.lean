import OMAStatements.S_mo_515081
import Mathlib

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

open OMA.S_mo_515081 in
theorem OMA.solution : type_of% @OMA.S_mo_515081.main := by
  intro ν f u p hν hinc
  exfalso
  obtain ⟨-, -, -, hu, -, -, -, -, K, hK, hvan, hblow⟩ := hinc
  obtain ⟨t, ht, x, -, hpos⟩ := hblow 0 1 one_pos
  have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa using ht
  obtain ⟨y0, hy0⟩ := (Set.ne_univ_iff_exists_notMem K).1 hK.ne_univ
  have hzero := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun y _ => (hu.contDiffAt (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨ht', trivial⟩) (Set.prod_mono Set.Ioo_subset_Ico_self le_rfl))).analyticAt.comp
        (analyticAt_const.prod analyticAt_id)) isPreconnected_univ (Set.mem_univ y0)
    (by filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy0] with y hy
        exact (hvan t ⟨ht'.1.le, ht'.2⟩ y hy).1)
  simp [show u (t, x) = 0 from hzero (Set.mem_univ x)] at hpos
