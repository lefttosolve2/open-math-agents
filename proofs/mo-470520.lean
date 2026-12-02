import OMAStatements.S_mo_470520
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470520.main) := by
  intro h
  obtain ⟨μ, hμ, hsum, hf⟩ := h (Bool × Bool) (fun p => if p = ⊥ then 0 else 1)
    (by
      intro a b hab
      by_cases ha : a = ⊥
      · simp only [ha]; split_ifs <;> norm_num
      · have hb : b ≠ ⊥ := by
          intro hb; rw [hb] at hab; exact ha (le_bot_iff.mp hab)
        simp [ha, hb])
    (by intro p; split_ifs <;> norm_num)
    (by intro p; split_ifs <;> norm_num)
    (by rw [if_neg (by decide)])
  have h0 := hf (false, false)
  have h1 := hf (true, false)
  have h2 := hf (false, true)
  have h3 := hf (true, true)
  have e0 : ((false, false) : Bool × Bool) = ⊥ := rfl
  have e1 : ((true, false) : Bool × Bool) ≠ ⊥ := by decide
  have e2 : ((false, true) : Bool × Bool) ≠ ⊥ := by decide
  have e3 : ((true, true) : Bool × Bool) ≠ ⊥ := by decide
  rw [if_pos e0] at h0
  rw [if_neg e1] at h1
  rw [if_neg e2] at h2
  rw [if_neg e3] at h3
  have hbf : ¬ (true ≤ false) := by decide
  simp [Finset.sum_filter, Fintype.sum_prod_type, hbf] at h0 h1 h2 h3 hsum
  have := hμ (true, true)
  linarith
