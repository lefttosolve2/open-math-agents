import OMAStatements.S_mo_202553
import Mathlib

/-!
The statement fails for an empty index type. Take `k = R = ℚ`, `D = ⊥` and no ideals at all. The
hypothesis is vacuous and both suprema are `⊥`. But `1` lies in the closure of `⊥` along `D = ⊥`,
since the only `s ∈ D` is `0` and `0 ^ 1 * 1 = 0`. So the left side is not `⊥`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202553.main) := by
  intro h
  have h1 := h ℚ ℚ Empty (⊥ : Ideal ℚ) (fun i => i.elim) (fun i => i.elim)
  simp only [iSup_of_empty] at h1
  have h2 : (1 : ℚ) ∈ OMA.S_mo_202553.closureIdeal (⊥ : Ideal ℚ) ⊥ := by
    show ∀ s ∈ (⊥ : Ideal ℚ), ∃ n : ℕ, s ^ n * (1 : ℚ) ∈ (⊥ : Ideal ℚ)
    intro s hs
    rw [Ideal.mem_bot] at hs
    subst hs
    exact ⟨1, by simp⟩
  rw [h1] at h2
  exact one_ne_zero (Ideal.mem_bot.mp h2)
