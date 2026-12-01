import OMAReductions.R_oeis_a317688_R1

-- Step oeis-a317688.R1.H1: hypothesis H1 of reduction oeis-a317688.R1
-- Credit: @DataCraftsmanAU
-- The digit permutations of 991 give 199, 919 and 991, all prime, and 991 has a digit 9.

open OMA.S_oeis_a317688

theorem OMA.solution : OMA.R_oeis_a317688_R1.H1 := by
  have hd : Nat.digits 10 991 = [1, 9, 9] := by norm_num
  refine ⟨?_, ?_⟩
  · intro l hl
    rw [hd] at hl
    have hc := hl.count_eq 1
    have hmem : ∀ x ∈ l, x = 1 ∨ x = 9 := fun x hx => by
      have := hl.subset hx
      simpa using this
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hl.length_eq
    rcases hmem a (by simp) with rfl | rfl <;> rcases hmem b (by simp) with rfl | rfl <;>
      rcases hmem c (by simp) with rfl | rfl
    all_goals first
      | (exfalso; simp at hc; done)
      | norm_num [Nat.ofDigits]
  · intro h
    have h9 := h 9 (by rw [hd]; simp)
    omega
