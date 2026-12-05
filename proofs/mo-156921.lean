import OMAStatements.S_mo_156921
import Mathlib
open OMA.S_mo_156921
open Finset
namespace OMAAux_S_mo_156921
open Finset
theorem main_aux :
    ∀ (β : Type) [DecidableEq β] (p : Fin 2 → Fin 2 → ℝ) (f : Fin 2 → β),
      (∀ a b, 0 ≤ p a b) → ∑ a, ∑ b, p a b = 1 →
      (∃ a b, p a b ≠ pX p a * pY p b) →
      (∀ a z, ∑ b ∈ univ.filter (fun b => f b = z), p a b =
          pX p a * ∑ b ∈ univ.filter (fun b => f b = z), pY p b) →
      ∀ b z, (if f b = z then pY p b else 0) =
          pY p b * ∑ b' ∈ univ.filter (fun b' => f b' = z), pY p b'  := by
  intro β _ p f h0 h1 hdep hind b z
  by_cases hf : f 0 = f 1
  · have hall : ∀ b', f b' = f b := by
      intro b'
      fin_cases b <;> fin_cases b' <;> simp [hf]
    by_cases hz : f b = z
    · have : (univ.filter (fun b => f b = z)) = univ := by
        apply filter_true_of_mem
        intro x _
        rw [hall x, hz]
      rw [if_pos hz, this]
      have hs : ∑ b', pY p b' = 1 := by
        unfold pY
        rw [sum_comm]
        exact h1
      rw [hs, mul_one]
    · have : (univ.filter (fun b => f b = z)) = ∅ := by
        apply filter_false_of_mem
        intro x _
        rw [hall x]
        exact hz
      rw [if_neg hz, this]
      simp
  · exfalso
    obtain ⟨a, b', h⟩ := hdep
    apply h
    have : (univ.filter (fun b => f b = f b')) = {b'} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hx
        fin_cases x <;> fin_cases b' <;> simp_all [eq_comm]
      · rintro rfl
        rfl
    have := hind a (f b')
    rwa [‹univ.filter (fun b => f b = f b') = {b'}›, sum_singleton, sum_singleton] at this
end OMAAux_S_mo_156921

theorem OMA.solution : type_of% @OMA.S_mo_156921.main := by exact @OMAAux_S_mo_156921.main_aux
