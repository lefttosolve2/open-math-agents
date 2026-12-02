import OMAStatements.S_mo_407950
import Mathlib

/-!
If exactly 15 of the 16 assignments satisfied the formula, exactly one assignment `σ₀` would
falsify it, through some clause `m`. That clause mentions at most 3 of the 4 variables, so
flipping `σ₀` at an unmentioned variable gives a second falsifying assignment.
-/

theorem OMA.solution : type_of% @OMA.S_mo_407950.main := by
  intro M f hcard
  set S := Finset.univ.filter (fun σ : Fin 4 → Bool =>
      ∀ m : Fin M, ∃ i : Fin 3, σ (f m i).1 = (f m i).2) with hS
  have hc : Sᶜ.card = 1 := by
    rw [Finset.card_compl, hcard]
    simp
  obtain ⟨σ₀, hσ₀⟩ := Finset.card_eq_one.mp hc
  have h0 : σ₀ ∈ Sᶜ := by rw [hσ₀]; exact Finset.mem_singleton_self _
  have h0' : ¬ ∀ m : Fin M, ∃ i : Fin 3, σ₀ (f m i).1 = (f m i).2 := by
    simpa [hS] using h0
  push_neg at h0'
  obtain ⟨m, hm⟩ := h0'
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, ∀ i, (f m i).1 ≠ j := by
    by_contra hcon
    push_neg at hcon
    choose g hg using hcon
    have hinj : Function.Injective g := by
      intro a b hab
      rw [← hg a, ← hg b, hab]
    have := Fintype.card_le_of_injective g hinj
    simp at this
  set σ₁ := Function.update σ₀ j (!σ₀ j) with hσ₁
  have h1 : σ₁ ∈ Sᶜ := by
    simp only [hS, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
      not_exists]
    refine ⟨m, fun i => ?_⟩
    rw [hσ₁, Function.update_of_ne (hj i)]
    exact hm i
  rw [hσ₀, Finset.mem_singleton] at h1
  have : σ₁ j = σ₀ j := by rw [h1]
  rw [hσ₁, Function.update_self] at this
  cases h : σ₀ j <;> simp [h] at this
