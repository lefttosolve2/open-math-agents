import OMAStatements.S_mo_346972
import Mathlib

open OMA.S_mo_346972

theorem OMA.mo346972_key (K : Type) [Field K] [Fintype K] [DecidableEq K] (m : ℕ)
    (h1 : ∀ c : K, (Finset.univ.filter
      (fun A : Matrix (Fin 2) (Fin 2) K => A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ c)).card < m)
    (h2 : (Finset.univ.filter
      (fun A : Matrix (Fin 2) (Fin 2) K => A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 1)).card + 1 = m) :
    IsLeast {m : ℕ | Covers K 2 m} m := by
  constructor
  · intro Q hQ c
    by_contra hne
    have hsub : Q ⊆ Finset.univ.filter
        (fun A : Matrix (Fin 2) (Fin 2) K => A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ c) := by
      intro A hA
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hA'
      exact hne ⟨A, hA, by rw [Matrix.det_fin_two]; exact hA'⟩
    have hc1 := Finset.card_le_card hsub
    have hc2 := h1 c
    omega
  · intro m' hm'
    by_contra hlt
    have hle : m' ≤ (Finset.univ.filter
        (fun A : Matrix (Fin 2) (Fin 2) K => A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 1)).card := by
      omega
    obtain ⟨A, hA, hdet⟩ := hm' _ hle 1
    rw [Finset.mem_filter] at hA
    rw [Matrix.det_fin_two] at hdet
    exact hA.2 hdet

theorem OMA.solution : type_of% @OMA.S_mo_346972.main := by
  refine ⟨?_, ?_⟩
  · apply OMA.mo346972_key
    · decide +kernel
    · decide +kernel
  · apply OMA.mo346972_key
    · decide +kernel
    · decide +kernel
