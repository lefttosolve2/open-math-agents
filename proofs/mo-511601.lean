import OMAStatements.S_mo_511601
import Mathlib.Order.Bounds.Basic

-- Problem: the parity-of-rank coloring for well-founded leafless DAGs (MathOverflow 511601)
-- Proof: vertices 0 = r₀, 1 = b₁, 2 = r₂, 3 = b₃, 4 = b₁', 5 = r₂', 6 = r₄ and a ray 6 → 7 → ⋯;
-- edges raise the rank, so the graph is well-founded. The red vertex 5 (rank 2) has the single
-- successor 6, of rank 4, so it has no blue successor.

namespace OMA.P511601

def E (u v : ℕ) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 6) ∨ (u = 0 ∧ v = 4) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (6 ≤ u ∧ v = u + 1)

def ρ (v : ℕ) : ℕ := if v = 4 then 1 else if v = 5 then 2 else if v ≤ 3 then v else v - 2

theorem incr {u v : ℕ} (h : E u v) : ρ u < ρ v := by
  unfold E at h
  unfold ρ
  split_ifs <;> omega

theorem pred_attained (v : ℕ) : v = 0 ∨ ∃ u, E u v ∧ ρ u + 1 = ρ v := by
  by_cases h0 : v = 0
  · exact Or.inl h0
  right
  by_cases h4 : v = 4
  · exact ⟨0, by unfold E; omega, by subst h4; rfl⟩
  by_cases h5 : v = 5
  · exact ⟨4, by unfold E; omega, by subst h5; rfl⟩
  by_cases h6 : v = 6
  · exact ⟨3, by unfold E; omega, by subst h6; rfl⟩
  refine ⟨v - 1, by unfold E; omega, ?_⟩
  unfold ρ
  split_ifs <;> omega

end OMA.P511601

open OMA.S_mo_511601 OMA.P511601 in
theorem OMA.solution : type_of% @OMA.S_mo_511601.main := by
  refine ⟨ℕ, E, ρ, ⟨0⟩, ?_, ?_, ?_, ?_⟩
  · intro v
    refine ⟨if v = 3 ∨ v = 5 then 6 else v + 1, ?_⟩
    unfold E
    split_ifs <;> omega
  · exact Subrelation.wf (r := InvImage (· < ·) ρ) (fun h => incr h) (InvImage.wf ρ wellFounded_lt)
  · intro v
    refine ⟨?_, ?_⟩
    · rintro n ⟨u, hu, rfl⟩
      exact incr hu
    · intro b hb
      rcases pred_attained v with h | ⟨u, hu, he⟩
      · subst h
        exact Nat.zero_le _
      · rw [← he]
        exact hb ⟨u, hu, rfl⟩
  · rintro ⟨-, h⟩
    obtain ⟨w, hw, hnot, -⟩ := h 5 ⟨1, rfl⟩
    have hw6 : w = 6 := by unfold E at hw; omega
    subst hw6
    exact hnot ⟨2, rfl⟩
