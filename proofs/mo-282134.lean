-- Upstream: statements/mo-282134.lean (declaration OMA.S_mo_282134.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_282134
import Mathlib

open CategoryTheory

namespace SB282134

theorem val_zero {d l : ℕ} (h : ¬ l ∣ d) : d.factorization l = 0 :=
  Nat.factorization_eq_zero_of_not_dvd h

end SB282134

theorem OMA.solution : type_of% @OMA.S_mo_282134.main := by
  intro C _ ι A B degree hA
  refine ⟨⟨1, rfl, fun i l hl => ?_⟩, fun B' hmul m hm q hq => ⟨m, rfl, fun i l hl => ?_⟩⟩
  · obtain ⟨f, hf⟩ := hA i l hl
    refine ⟨f, ?_, ?_⟩
    · rw [SB282134.val_zero hf]; simp
    · rw [SB282134.val_zero hf]; simp
  · obtain ⟨f, hf⟩ := hA i l hl
    have hf0 : degree f ≠ 0 := by
      rintro h; exact hf (h ▸ dvd_zero l)
    refine ⟨f ≫ q i, ?_, ?_⟩
    · rw [hmul, hq, Nat.factorization_mul hf0 hm.ne', Finsupp.add_apply, SB282134.val_zero hf, zero_add]
    · rw [hmul, hq, Nat.factorization_mul hf0 hm.ne', Finsupp.add_apply, SB282134.val_zero hf, zero_add]
      exact Nat.ordProj_dvd m l
