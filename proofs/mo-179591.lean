import OMAStatements.S_mo_179591
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_179591.main := by
  intro E M _ _ _ _ _ _ _ p ε _ hc r hr
  have htb : TotallyBounded (OMA.S_mo_179591.neighborhood (E := E) p ε) :=
    hc.totallyBounded.subset subset_closure
  obtain ⟨t, hts, htf, hcover⟩ := Metric.finite_approx_of_totallyBounded htb r hr
  exact ⟨t, htf, hts, hcover⟩
