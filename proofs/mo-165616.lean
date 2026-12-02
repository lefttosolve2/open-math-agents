import OMAStatements.S_mo_165616
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_165616.main := by
  intro m n h hm hn
  have H := frobeniusNumber_pair h hm hn
  rw [frobeniusNumber_iff] at H
  obtain ⟨h1, h2⟩ := H
  simp only [AddSubmonoid.mem_closure_pair, smul_eq_mul] at h1 h2
  refine ⟨fun ⟨x, y, hxy⟩ => h1 ⟨x, y, hxy⟩, fun k hk => ?_⟩
  obtain ⟨x, y, e⟩ := h2 k hk
  exact ⟨x, y, e⟩
