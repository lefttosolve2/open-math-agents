import OMAStatements.S_mo_257424

open LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_257424.main := by
  intro R _ _ _ a b c f g h
  have hlen := Module.length_eq_add_of_exact (ker g.rangeRestrict).subtype g.rangeRestrict
    (Submodule.subtype_injective _) g.surjective_rangeRestrict g.rangeRestrict.exact_subtype_ker_map
  rw [ker_rangeRestrict, LinearMap.exact_iff.mp h] at hlen
  have h₁ := Module.length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have h₂ := Module.length_le_of_injective (range g).subtype (Submodule.subtype_injective _)
  have hineq := hlen.le.trans (add_le_add h₁ h₂)
  simp only [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hineq
  have hh : Module.length R R ≠ ⊤ := Module.length_ne_top
  let l := (Module.length R R).toNat
  have hl : (l : ℕ∞) = Module.length R R := ENat.natCast_toNat hh
  have hp : 0 < l := by
    by_contra! hz
    have hh' : l = 0 := by omega
    rw [hh'] at hl
    exact (Module.length_pos (R := R) (M := R)).ne' hl.symm
  rw [← hl] at hineq
  have h' : b*l ≤ a*l+c*l := by exact_mod_cast hineq
  exact Nat.le_of_mul_le_mul_right (by simpa [Nat.add_mul] using h') hp
