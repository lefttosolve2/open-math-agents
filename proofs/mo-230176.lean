import OMAStatements.S_mo_230176
import Mathlib

theorem OMA.m230176_aux (X : Type) [AddCommGroup X] [Module ℚ X]
    (h : Cardinal.mk X = Cardinal.mk ℝ) : Nonempty (ℝ ≃ₗ[ℚ] X) := by
  apply nonempty_linearEquiv_of_rank_eq
  rw [Real.rank_rat_real, Module.Free.rank_eq_mk_of_infinite_lt ℚ X, h, Cardinal.mk_real]
  simpa [h, Cardinal.mk_real] using Cardinal.aleph0_lt_continuum

theorem OMA.m230176_aux2 (X : Type) [AddCommGroup X] [Module ℚ X]
    (hX : Cardinal.mk X = Cardinal.mk ℝ) :
    ∃ f : ℝ → X, Function.Bijective f ∧ ∀ x y, f (x + y) = f x + f y := by
  obtain ⟨e⟩ := OMA.m230176_aux X hX
  exact ⟨e, e.bijective, e.map_add⟩

theorem OMA.solution : type_of% @OMA.S_mo_230176.main := by
  intro U
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.symm.addCommGroup, ?_, ⟨f.symm.module ℚ⟩⟩
    intro x y
    show f (f.symm x + f.symm y) = U x y
    rw [hf, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rintro ⟨G, hG, ⟨M⟩⟩
    obtain ⟨f, hbij, hadd⟩ := @OMA.m230176_aux2 ℝ G M rfl
    exact ⟨Equiv.ofBijective f hbij, fun x y => (hadd x y).trans (hG _ _)⟩
