import OMAStatements.S_oeis_a392107

open OMA.S_oeis_a392107

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a392107.main) := by
  intro h
  obtain ⟨w, hw, hdigits, hmatch, _⟩ := h 2 (by decide) 0
  have hd := hdigits w[0] (List.getElem_mem hw)
  have hz := hmatch ⟨0, hw⟩
  change w[0] = residue 2 at hz
  rw [show residue 2 = 0 by simp [residue, Nat.nth_prime_one_eq_three]] at hz
  omega
