import OMAStatements.S_mo_407950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407950.main := by
  intro M f hc
  classical
  set S := Finset.univ.filter (fun σ : Fin 4 → Bool =>
      ∀ m : Fin M, ∃ i : Fin 3, σ (f m i).1 = (f m i).2) with hS
  have hcard : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hc]
    simp
  obtain ⟨σ0, hσ0⟩ := Finset.card_eq_one.1 hcard
  have h0 : σ0 ∉ S := by
    have : σ0 ∈ Finset.univ \ S := by rw [hσ0]; exact Finset.mem_singleton_self _
    exact (Finset.mem_sdiff.1 this).2
  have h0' : ∃ m : Fin M, ∀ i : Fin 3, σ0 (f m i).1 ≠ (f m i).2 := by
    by_contra h
    push Not at h
    exact h0 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  obtain ⟨m, hm⟩ := h0'
  obtain ⟨v, hv⟩ : ∃ v : Fin 4, ∀ i : Fin 3, (f m i).1 ≠ v := by
    by_contra h
    push Not at h
    have hs : Function.Surjective (fun i : Fin 3 => (f m i).1) := fun v => (h v)
    have := Fintype.card_le_of_surjective _ hs
    simp at this
  set σ1 := Function.update σ0 v (!σ0 v) with hσ1
  have hne : σ1 ≠ σ0 := by
    intro h
    have := congrFun h v
    simp [hσ1] at this
  have h1 : σ1 ∉ S := by
    intro h1
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 h1).2 m
    apply hm i
    rw [hσ1, Function.update_of_ne (hv i)] at hi
    exact hi
  have : σ1 ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h1⟩
  rw [hσ0, Finset.mem_singleton] at this
  exact hne this
