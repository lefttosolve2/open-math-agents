import OMAStatements.S_mo_381732
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381732.main := by
  intro n hn
  refine ⟨fun x y hx hy => ?_, ?_⟩
  · unfold OMA.S_mo_381732.dot
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i)
  · obtain ⟨i0, i1, hne⟩ : ∃ i0 i1 : Fin n, i0 ≠ i1 :=
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    have hc : ∀ j : Fin n, OMA.S_mo_381732.cone n (Pi.single j (1 : ℝ)) := by
      intro j i
      by_cases h : i = j
      · subst h
        simp
      · rw [Pi.single_eq_of_ne h]
    have hd : ∀ j : Fin n,
        OMA.S_mo_381732.dot n (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) = 1 := by
      intro j
      unfold OMA.S_mo_381732.dot
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb]
        simp
      · intro h
        exact absurd (Finset.mem_univ j) h
    refine ⟨Pi.single i0 1, Pi.single i1 1, hc i0, hc i1, hd i0, hd i1, ?_⟩
    unfold OMA.S_mo_381732.dot
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : i = i0
    · have h1 : i ≠ i1 := h ▸ hne
      rw [Pi.single_eq_of_ne h1]
      simp
    · rw [Pi.single_eq_of_ne h]
      simp
