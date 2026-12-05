import OMAStatements.S_mo_290953

open OMA.S_mo_290953

namespace OMA.P_mo_290953

end OMA.P_mo_290953

theorem OMA.solution : type_of% @OMA.S_mo_290953.main := by
  intro I J _ r q α h0 h1 hr hq sr sq i
  refine ⟨fun j => ?_, ?_⟩
  · have := mul_nonneg h0 (hr j)
    have := mul_nonneg (sub_nonneg.mpr h1) (hq i j)
    linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sr, sq i]
    ring
