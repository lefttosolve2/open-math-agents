import OMAStatements.S_mo_257424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_257424.main := by
  intro R _ _ _ a b c f g hfg
  have hℓ : Module.length R R ≠ ⊤ := Module.length_ne_top
  have hpos : 0 < Module.length R R := Module.length_pos
  have hb : Module.length R (Fin b → R) = Module.length R (LinearMap.ker g)
      + Module.length R (LinearMap.range g) :=
    Module.length_eq_add_of_exact (LinearMap.ker g).subtype g.rangeRestrict
      (Submodule.subtype_injective _) g.surjective_rangeRestrict (by
        rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype])
  have hker : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.mp hfg
  have h1 : Module.length R (LinearMap.range f) ≤ Module.length R (Fin a → R) :=
    Module.length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have h2 : Module.length R (LinearMap.range g) ≤ Module.length R (Fin c → R) :=
    Module.length_le_of_injective (LinearMap.range g).subtype (Submodule.subtype_injective _)
  rw [hker] at hb
  simp only [Module.length_pi, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hb h1 h2
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hℓ
  rw [← hm] at hb h1 h2 hpos
  have hm0 : 0 < m := by exact_mod_cast hpos
  have key : (b : ℕ∞) * m ≤ (a : ℕ∞) * m + (c : ℕ∞) * m := by
    rw [hb]; exact add_le_add h1 h2
  have key' : b * m ≤ a * m + c * m := by exact_mod_cast key
  have : b * m ≤ (a + c) * m := by rw [add_mul]; exact key'
  exact Nat.le_of_mul_le_mul_right this hm0
