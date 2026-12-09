import OMAStatements.S_arxiv_2302_13040
import Mathlib

open OMA.S_arxiv_2302_13040

private theorem vanishes (u : Component) (hu : ContDiff ℝ ⊤ u)
    (hc : HasCompactSupport u) : u = 0 := by
  obtain ⟨q, hq⟩ : ∃ q, q ∉ tsupport u := by
    by_contra! h
    exact noncompact_univ Plane (Set.eq_univ_of_forall h ▸ hc)
  have hz : u =ᶠ[nhds q] 0 := by
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hq] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  funext x
  exact hu.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ q) hz (Set.mem_univ x)

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13040.main := by
  have hzero (m a b : ℝ) : eigenvalueSq m a b = 0 := by
    unfold eigenvalueSq
    refine Eq.trans (congrArg sInf (Set.eq_empty_iff_forall_notMem.mpr ?_)) Real.sInf_empty
    rintro r ⟨u, v, ⟨hu, hv, hc, hd, _⟩, hp, _⟩
    simp [vanishes u hu hc, vanishes v hv hd, massNormSq] at hp
  intro m a b k _ _ _ _
  simp [hzero]
