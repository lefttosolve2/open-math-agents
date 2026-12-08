import OMAStatements.S_mo_73004
import Mathlib
open scoped BigOperators
open OMA.S_mo_73004

theorem OMA.solution : type_of% @OMA.S_mo_73004.main := by
  constructor
  · intro n hn perms
    let z : Fin n → Bool := fun _ => false
    let o : Fin n → Bool := fun _ => true
    let f : (Fin n → Bool) → ℝ := fun _ => 0
    let g : (Fin n → Bool) → ℝ := fun s => ∑ i, if s i then 1 else 0
    refine ⟨f, g, ?_, ?_, ?_⟩
    · tauto
    · intro p hp s
      apply Finset.sum_equiv p
      · simp
      · simp
    · refine ⟨z, o, rfl, ?_⟩
      simp [g, z, o]
      positivity
  · intro n
    let e : (Fin n → Bool) ≃ Fin (Fintype.card (Fin n → Bool)) := Fintype.equivFin _
    let f : (Fin n → Bool) → ℝ := fun s => (e s : ℝ)
    refine ⟨f, ?_, ?_⟩
    · intro p hp s
      subst p
      simp
    · intro reps hcov
      have hall : ∀ s : Fin n → Bool, s ∈ reps := by
        intro s
        obtain ⟨t, ht, hst⟩ := hcov s
        dsimp [f] at hst
        have he : e t = e s := by ext; simp_all
        have hts : t = s := e.injective he
        grind
      have heq : reps = Finset.univ := by grind
      rw [heq, Finset.card_univ]
      simp
