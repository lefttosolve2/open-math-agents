import OMAStatements.S_mo_257424

theorem OMA.solution : type_of% @OMA.S_mo_257424.main := by
  intro R _ _ _ a b c f g hfg
  have hker : LinearMap.ker g.rangeRestrict = LinearMap.range f :=
    (LinearMap.ker_rangeRestrict g).trans (LinearMap.exact_iff.mp hfg)
  have hlen_b :
      Module.length R (Fin b → R) =
        Module.length R (LinearMap.ker g.rangeRestrict) +
          Module.length R (LinearMap.range g) :=
    Module.length_eq_add_of_exact
      (LinearMap.ker g.rangeRestrict).subtype
      g.rangeRestrict
      (Submodule.subtype_injective _)
      g.surjective_rangeRestrict
      (LinearMap.exact_subtype_ker_map g.rangeRestrict)
  have hlen_ker :
      Module.length R (LinearMap.ker g.rangeRestrict) ≤ Module.length R (Fin a → R) := by
    rw [(LinearEquiv.ofEq _ _ hker).length_eq]
    exact Module.length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have hlen_im :
      Module.length R (LinearMap.range g) ≤ Module.length R (Fin c → R) :=
    Module.length_le_of_injective (LinearMap.range g).subtype (Submodule.subtype_injective _)
  have hle :
      Module.length R (Fin b → R) ≤
        Module.length R (Fin a → R) + Module.length R (Fin c → R) := by
    rw [hlen_b]
    exact add_le_add hlen_ker hlen_im
  have hpi : ∀ n : ℕ, Module.length R (Fin n → R) = (n : ℕ∞) * Module.length R R := by
    intro n
    rw [Module.length_pi, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rw [hpi b, hpi a, hpi c] at hle
  have hpos : 0 < Module.length R R := Module.length_pos
  have hntop : Module.length R R ≠ ⊤ := Module.length_ne_top
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hntop
  rw [← hk] at hpos hle
  have hk_pos : 0 < k := Nat.cast_pos.mp hpos
  have hmul : ((b * k : ℕ) : ℕ∞) ≤ (((a + c) * k : ℕ) : ℕ∞) := by
    simpa [Nat.cast_mul, Nat.cast_add, add_mul] using hle
  have hmul_nat : b * k ≤ (a + c) * k := Nat.cast_le.mp hmul
  exact Nat.le_of_mul_le_mul_right hmul_nat hk_pos
