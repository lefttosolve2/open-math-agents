import OMAStatements.S_mo_285521
import Mathlib

open OMA.S_mo_285521

theorem OMA.solution : type_of% @OMA.S_mo_285521.main := by
  classical
  intro V A
  let e : (V → A) ≃ Unary V A := {
    toFun := fun x => ⟨fun s => {v | x v = s},
      fun v => ⟨x v, rfl, fun s hs => hs.symm⟩⟩
    invFun := fun P v => (P.property v).choose
    left_inv := by
      intro x
      funext v
      exact ((show ∃! s, x v = s from ⟨x v, rfl, fun _ h => h.symm⟩).choose_spec.1).symm
    right_inv := by
      intro P
      apply Subtype.ext
      funext s
      ext v
      change (P.property v).choose = s ↔ v ∈ P.val s
      constructor
      · rintro rfl
        exact (P.property v).choose_spec.1
      · intro hv
        exact ((P.property v).choose_spec.2 s hv).symm }
  refine ⟨e, fun _ _ _ => Iff.rfl, ?_⟩
  intro σ x y
  constructor
  · intro h
    funext v
    have hm : v ∈ (e y).val (y v) := rfl
    rw [h] at hm
    obtain ⟨u, hu, he⟩ := hm
    subst v
    change y (σ u) = x (σ.symm (σ u))
    rw [σ.symm_apply_apply]
    exact hu.symm
  · rintro rfl s
    ext v
    change x (σ.symm v) = s ↔ ∃ u, x u = s ∧ σ u = v
    exact ⟨fun h => ⟨σ.symm v, h, σ.apply_symm_apply v⟩,
      fun ⟨u, hu, he⟩ => by subst v; simpa using hu⟩
