import OMAStatements.S_mo_257424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_257424.main := by
  intro R _ _ _ a b c f g hfg
  have h1 : Module.length R (Fin b → R) =
      Module.length R (LinearMap.ker g) + Module.length R (LinearMap.range g) :=
    Module.length_eq_add_of_exact (LinearMap.ker g).subtype g.rangeRestrict
      (Submodule.subtype_injective _) g.surjective_rangeRestrict
      (by
        rw [LinearMap.exact_iff]
        simp [LinearMap.ker_rangeRestrict])
  have h2 : Module.length R (LinearMap.ker g) ≤ Module.length R (Fin a → R) := by
    have hk : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.mp hfg
    rw [hk]
    exact Module.length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have h3 : Module.length R (LinearMap.range g) ≤ Module.length R (Fin c → R) :=
    Module.length_le_of_injective (LinearMap.range g).subtype (Submodule.subtype_injective _)
  have hl : Module.length R R ≠ ⊤ := Module.length_ne_top
  have hpos : Module.length R R ≠ 0 := Module.length_pos.ne'
  simp only [Module.length_pi, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h1 h2 h3
  have h4 : (b : ℕ∞) * Module.length R R ≤ ((a : ℕ∞) + c) * Module.length R R := by
    rw [add_mul, h1]; exact add_le_add h2 h3
  have h5 := (ENat.mul_le_mul_right_iff hpos hl).mp h4
  exact_mod_cast h5
