import OMAStatements.S_mo_173520
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_173520.main := by
  intro a b hcop ha hb
  have h := frobeniusNumber_iff.mp (frobeniusNumber_pair hcop ha hb)
  simp only [AddSubmonoid.mem_closure_pair, smul_eq_mul] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rintro ⟨i, j, hij⟩
    exact h1 ⟨i, j, hij.symm⟩
  · intro k hk
    obtain ⟨i, j, hij⟩ := h2 k hk
    exact ⟨i, j, hij.symm⟩
