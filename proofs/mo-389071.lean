import OMAStatements.S_mo_389071
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_389071.main := by
  intro m a b v hv
  have near : ∀ᶠ x in 𝓝 v, ∀ i, inner ℝ (a i) v ≠ b i → inner ℝ (a i) x ≤ b i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases h : inner ℝ (a i) v = b i
    · exact Filter.Eventually.of_forall fun _ hn => (hn h).elim
    · have hc : Continuous (fun x => inner ℝ (a i) x) := continuous_const.inner continuous_id
      have hh : ∀ᶠ x in 𝓝 v, inner ℝ (a i) x < b i :=
        hc.continuousAt.eventually_lt continuousAt_const (lt_of_le_of_ne (hv i) h)
      exact hh.mono fun x hx _ => hx.le
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨ε, hε, ?_⟩
  intro r _ hr
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter, Metric.mem_sphere,
    inner_sub_right, sub_nonpos]
  constructor
  · rintro ⟨hx, hs⟩
    exact ⟨hs, fun i hi => hi.symm ▸ hx i⟩
  · rintro ⟨hs, ht⟩
    refine ⟨?_, hs⟩
    intro i
    by_cases hi : inner ℝ (a i) v = b i
    · exact (ht i hi).trans (hv i)
    · exact hnear (hs.trans_lt hr) i hi