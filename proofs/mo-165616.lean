import OMAStatements.S_mo_165616
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_165616.main := by
  intro m n hc hm hn
  have h := frobeniusNumber_iff.1 (frobeniusNumber_pair hc hm hn)
  simp only [AddSubmonoid.mem_closure_pair, smul_eq_mul] at h
  exact ⟨h.1, fun k hk => h.2 k hk⟩
