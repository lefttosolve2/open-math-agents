import OMAStatements.S_mo_511601
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_511601.main := by
  refine ⟨ℕ, fun u v => (1 ≤ u ∧ u < v) ∨ (u = 0 ∧ Odd v ∧ 3 ≤ v), fun v => v - 1, ⟨0⟩,
    ?_, ?_, ?_, ?_⟩
  · intro v
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · exact ⟨3, Or.inr ⟨rfl, ⟨1, rfl⟩, le_refl 3⟩⟩
    · exact ⟨v + 1, Or.inl ⟨hv, Nat.lt_succ_self v⟩⟩
  · refine Subrelation.wf (r := (· < ·)) ?_ wellFounded_lt
    intro a b h
    rcases h with ⟨_, h2⟩ | ⟨rfl, _, h3⟩
    · exact h2
    · show 0 < b
      omega
  · intro v
    refine ⟨?_, ?_⟩
    · rintro n ⟨u, hE, rfl⟩
      show (u - 1) + 1 ≤ v - 1
      rcases hE with ⟨h1, h2⟩ | ⟨rfl, _, h3⟩ <;> omega
    · intro b hb
      show v - 1 ≤ b
      by_cases hv : v ≤ 1
      · omega
      · have h : (v - 1 - 1) + 1 ≤ b := hb ⟨v - 1, Or.inl ⟨by omega, by omega⟩, rfl⟩
        omega
  · rintro ⟨_, h⟩
    obtain ⟨w, hE, hnr, _⟩ := h 0 ⟨0, rfl⟩
    rcases hE with ⟨h1, _⟩ | ⟨_, ⟨k, hk⟩, _⟩
    · omega
    · exact hnr ⟨k, by show w - 1 = k + k; omega⟩
