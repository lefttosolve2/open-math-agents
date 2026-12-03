import OMAStatements.S_mo_173520
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_173520.main := fun a b hcop ha hb => by
  obtain ⟨h1, h2⟩ := frobeniusNumber_iff.mp (frobeniusNumber_pair hcop ha hb)
  constructor
  · rintro ⟨i, j, hij⟩
    apply h1
    rw [AddSubmonoid.mem_closure_pair]
    exact ⟨i, j, by rw [hij]; simp [smul_eq_mul]⟩
  · intro k hk
    have hmem := h2 k hk
    rw [AddSubmonoid.mem_closure_pair] at hmem
    obtain ⟨i, j, hij⟩ := hmem
    exact ⟨i, j, by rw [← hij]; simp [smul_eq_mul]⟩
