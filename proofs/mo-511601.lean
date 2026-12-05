import OMAStatements.S_mo_511601
import Mathlib
open OMA.S_mo_511601
namespace OMAAux_S_mo_511601

theorem main_aux :
    ∃ (V : Type) (E : V → V → Prop) (ρ : V → ℕ), Nonempty V ∧ (∀ v, ∃ w, E v w) ∧
      WellFounded E ∧ (∀ v, IsLUB {n | ∃ u, E u v ∧ n = ρ u + 1} (ρ v)) ∧
        ¬ Valid E (fun v => Even (ρ v))  := by
  let ρ : Option ℕ → ℕ := fun v => v.getD 0
  let E : Option ℕ → Option ℕ → Prop := fun u v =>
    (∃ n, u = some n ∧ v = some (n + 1)) ∨ (u = none ∧ v = some 2)
  have inc : ∀ u v, E u v → ρ u < ρ v := by
    rintro u v (⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Nat.lt_succ_self n
    · exact Nat.zero_lt_two
  refine ⟨Option ℕ, E, ρ, ⟨none⟩, ?_, ?_, ?_, ?_⟩
  · rintro (_ | n)
    · exact ⟨some 2, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨some (n + 1), Or.inl ⟨n, rfl, rfl⟩⟩
  · exact Subrelation.wf (fun {u v} h => inc u v h) (InvImage.wf ρ Nat.lt_wfRel.wf)
  · intro v
    constructor
    · rintro n ⟨u, hu, rfl⟩
      exact inc u v hu
    · intro b hb
      rcases v with _ | (_ | n)
      · exact Nat.zero_le b
      · exact Nat.zero_le b
      · exact hb ⟨some n, Or.inl ⟨n, rfl, rfl⟩, rfl⟩
  · rintro ⟨-, h⟩
    obtain ⟨w, hw, hodd, -⟩ := h none (show Even 0 from Even.zero)
    rcases hw with ⟨n, hn, -⟩ | ⟨-, rfl⟩
    · exact Option.some_ne_none n hn.symm
    · exact hodd (show Even 2 from even_two)
end OMAAux_S_mo_511601

theorem OMA.solution : type_of% @OMA.S_mo_511601.main := by exact @OMAAux_S_mo_511601.main_aux
