import OMAStatements.S_mo_230176
import Mathlib

open Cardinal

theorem OMA.helper230176 (V : Type) [AddCommGroup V] [Module ℚ V] (e : V ≃ ℝ) :
    ∃ f : ℝ ≃ V, ∀ x y : ℝ, f (x + y) = f x + f y := by
  have hc : #V = 𝔠 := (Cardinal.mk_congr e).trans Cardinal.mk_real
  have hr : Module.rank ℚ V = 𝔠 := by
    refine (Module.Free.rank_eq_mk_of_infinite_lt ℚ V ?_).trans hc
    simpa [hc] using Cardinal.aleph0_lt_continuum
  obtain ⟨L⟩ := nonempty_linearEquiv_of_rank_eq (Real.rank_rat_real.trans hr.symm)
  exact ⟨L.toEquiv, fun x y => L.map_add x y⟩

theorem OMA.solution : type_of% @OMA.S_mo_230176.main := by
  intro U
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.symm.addCommGroup, ?_, ⟨f.symm.module ℚ⟩⟩
    intro x y
    show f (f.symm x + f.symm y) = U x y
    rw [hf, f.apply_symm_apply, f.apply_symm_apply]
  · rintro ⟨G, hG, ⟨M⟩⟩
    obtain ⟨f, hf⟩ := @OMA.helper230176 ℝ G M (Equiv.refl ℝ)
    refine ⟨f, fun x y => ?_⟩
    rw [← hG]
    exact hf x y
