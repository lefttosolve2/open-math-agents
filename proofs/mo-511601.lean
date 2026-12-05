import OMAStatements.S_mo_511601
import Mathlib

namespace GrAux

def E (u v : ℕ) : Prop := (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (3 ≤ u ∧ v = u + 1)

def ρ (n : ℕ) : ℕ := if n ≤ 1 then 0 else if n = 2 then 1 else n - 1

end GrAux

theorem OMA.solution : type_of% @OMA.S_mo_511601.main := by
  refine ⟨ℕ, GrAux.E, GrAux.ρ, ⟨0⟩, ?_, ?_, ?_, ?_⟩
  · intro v
    unfold GrAux.E
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ 3 ≤ v by omega) with h | h | h | h
    · exact ⟨3, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨2, Or.inr (Or.inl ⟨h, rfl⟩)⟩
    · exact ⟨3, Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))⟩
    · exact ⟨v + 1, Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))⟩
  · refine Subrelation.wf (r := (· < ·)) ?_ wellFounded_lt
    intro u v h
    unfold GrAux.E at h
    omega
  · intro v
    constructor
    · rintro n ⟨u, hE, rfl⟩
      unfold GrAux.E at hE
      rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, rfl⟩
      · unfold GrAux.ρ; decide
      · unfold GrAux.ρ; decide
      · unfold GrAux.ρ; decide
      · unfold GrAux.ρ
        split_ifs <;> omega
    · intro b hb
      rcases (show v ≤ 1 ∨ v = 2 ∨ v = 3 ∨ 4 ≤ v by omega) with h | h | h | h
      · unfold GrAux.ρ
        rw [if_pos h]
        exact Nat.zero_le b
      · subst h
        exact hb ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩), by unfold GrAux.ρ; decide⟩
      · subst h
        exact hb ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by unfold GrAux.ρ; decide⟩
      · refine hb ⟨v - 1, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)), ?_⟩
        unfold GrAux.ρ
        split_ifs <;> omega
  · rintro ⟨_, hv⟩
    obtain ⟨w, hE, hw, _⟩ := hv 0 (by unfold GrAux.ρ; decide)
    unfold GrAux.E at hE
    rcases hE with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hw (by unfold GrAux.ρ; decide)
    all_goals omega
