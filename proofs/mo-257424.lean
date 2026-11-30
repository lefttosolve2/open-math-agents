import OMAStatements.S_mo_257424

theorem OMA.solution : type_of% @OMA.S_mo_257424.main := by
  intro R _ _ _ a b c f g h
  have hk : Module.length R (LinearMap.ker g) ≤ Module.length R (Fin a → R) := by
    rw [(LinearMap.exact_iff.mp h)]
    exact Module.length_le_of_surjective f.rangeRestrict (LinearMap.surjective_rangeRestrict f)
  have hr : Module.length R (LinearMap.range g) ≤ Module.length R (Fin c → R) :=
    Module.length_le_of_injective (LinearMap.range g).subtype (Submodule.subtype_injective _)
  have he : Function.Exact (LinearMap.ker g).subtype g.rangeRestrict := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict]
  have hsum := Module.length_eq_add_of_exact (LinearMap.ker g).subtype g.rangeRestrict
    (Submodule.subtype_injective _) (LinearMap.surjective_rangeRestrict g) he
  have hle := hsum.le.trans (add_le_add hk hr)
  simp only [Module.length_pi, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle
  rw [← add_mul] at hle
  have hp : Module.length R R ≠ 0 := Module.length_pos.ne'
  have hf : Module.length R R ≠ ⊤ := Module.length_ne_top
  exact_mod_cast (ENat.mul_le_mul_right_iff hp hf).mp hle
