import OMAStatements.S_mse_1856319
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1856319.main := by
  intro α A B h1 hB
  classical
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ici, exists_prop]
  constructor
  · rintro ⟨n, hn, hx⟩
    have hP : ∃ m, 1 ≤ m ∧ x ∈ A m := ⟨n, hn, hx⟩
    refine ⟨Nat.find hP, (Nat.find_spec hP).1, ?_⟩
    rcases Nat.lt_or_ge (Nat.find hP) 2 with hlt | hge
    · have hm1 : Nat.find hP = 1 := by have := (Nat.find_spec hP).1; omega
      have hxa := (Nat.find_spec hP).2
      rw [hm1] at hxa ⊢
      rw [h1]
      exact hxa
    · rw [hB _ hge]
      refine ⟨(Nat.find_spec hP).2, ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop, not_exists, not_and]
      intro i hi hxi
      exact Nat.find_min hP (by omega : i < Nat.find hP) ⟨hi.1, hxi⟩
  · rintro ⟨n, hn, hx⟩
    refine ⟨n, hn, ?_⟩
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · have : n = 1 := by omega
      subst this
      rwa [h1] at hx
    · rw [hB n hge] at hx
      exact hx.1
