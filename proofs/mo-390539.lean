import OMAStatements.S_mo_390539
import Mathlib

/-! The round-robin colouring with vertex 0 as the fixed point: the pair {0, j} gets 2j and the pair {i, j} with
0 < i gets i + j. Modulo the odd number m = N - 1 the vertices 1, ..., N - 1 are the residues of ℤ/m, and 0 is
the extra point. -/

theorem OMA.solution : type_of% @OMA.S_mo_390539.main := by
  refine ⟨fun i j => if i = 0 then 2 * j else i + j, ?_⟩
  intro N hN i j i' j' hij hjN hij' hjN' hf
  obtain ⟨u, rfl⟩ := hN
  obtain ⟨m, hm⟩ : ∃ m : ℕ, u + u - 1 = m := ⟨_, rfl⟩
  dsimp only at hf
  rw [hm] at hf
  have hu : 1 ≤ u := by omega
  have hmZ : (m : ℤ) = 2 * (u : ℤ) - 1 := by omega
  by_cases hs : i = i' ∨ i = j' ∨ j = i' ∨ j = j'
  · left
    split_ifs at hf
    all_goals
      obtain ⟨c, hc⟩ := Nat.modEq_iff_dvd.mp (show Nat.ModEq m _ _ from hf)
      push_cast at hc
      have hc1 : c < 2 := by
        by_contra hcon
        push_neg at hcon
        have : (m : ℤ) * 2 ≤ (m : ℤ) * c := mul_le_mul_of_nonneg_left hcon (by positivity)
        omega
      have hc2 : -2 < c := by
        by_contra hcon
        push_neg at hcon
        have : (m : ℤ) * c ≤ (m : ℤ) * (-2) := mul_le_mul_of_nonneg_left hcon (by positivity)
        omega
      interval_cases c <;> omega
  · right
    push_neg at hs
    obtain ⟨h1, h2, h3, h4⟩ := hs
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
      Finset.mem_singleton]
    omega
