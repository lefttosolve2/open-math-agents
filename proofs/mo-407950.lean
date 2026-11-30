import OMAStatements.S_mo_407950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407950.main := by
  classical
  intro M f h
  set P : (Fin 4 → Bool) → Prop := fun σ => ∀ m : Fin M, ∃ i : Fin 3, σ (f m i).1 = (f m i).2 with hP
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4 → Bool))) P
  have hU : (Finset.univ : Finset (Fin 4 → Bool)).card = 16 := by simp
  have hc : (Finset.univ.filter (fun σ => ¬ P σ)).card = 1 := by
    have : (Finset.univ.filter P).card = 15 := h
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
  have key : ∀ σ0 : Fin 4 → Bool, ¬ P σ0 → ∃ σ1, σ1 ≠ σ0 ∧ ¬ P σ1 := by
    intro σ0 hσ0
    simp only [hP, not_forall, not_exists] at hσ0
    obtain ⟨m, hm⟩ := hσ0
    have hv : ∃ v : Fin 4, ∀ i, (f m i).1 ≠ v := by
      by_contra hcon
      push Not at hcon
      have hsurj : Function.Surjective (fun i : Fin 3 => (f m i).1) := by
        intro v
        obtain ⟨i, hi⟩ := hcon v
        exact ⟨i, hi⟩
      have := Fintype.card_le_of_surjective _ hsurj
      simp at this
    obtain ⟨v, hv⟩ := hv
    refine ⟨Function.update σ0 v (!σ0 v), ?_, ?_⟩
    · intro heq
      have := congrFun heq v
      simp at this
    · simp only [hP, not_forall, not_exists]
      refine ⟨m, fun i => ?_⟩
      rw [Function.update_of_ne (hv i)]
      exact hm i
  have hne : (Finset.univ.filter (fun σ => ¬ P σ)).Nonempty := by
    rw [← Finset.card_pos, hc]; exact one_pos
  obtain ⟨σ0, hσ0⟩ := hne
  have hσ0' := (Finset.mem_filter.mp hσ0).2
  obtain ⟨σ1, hne1, hσ1⟩ := key σ0 hσ0'
  have h0 : σ0 ∈ Finset.univ.filter (fun σ => ¬ P σ) := hσ0
  have h1 : σ1 ∈ Finset.univ.filter (fun σ => ¬ P σ) := by simpa using hσ1
  rw [ha] at h0 h1
  rw [Finset.mem_singleton] at h0 h1
  exact hne1 (h1.trans h0.symm)
