import OMAStatements.S_mo_257424

/-!
# Rank inequality for exact sequences of finite free modules over a left Artinian ring

-- Credit: @Oceanswave

Over a nontrivial left Artinian ring `R`, Hopkins–Levitzki ensures that `R` is also left
Noetherian, so the left regular module `R` has finite positive composition length `l`.
Additivity of `Module.length` along `0 → ker g → R^b → range g → 0`, exactness
`ker g = range f`, and monotonicity under surjections and injections yield `b * l ≤ (a + c) * l`,
and hence `b ≤ a + c`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_257424.main := by
  intro R _ _ _ a b c f g hfg
  have hker : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.mp hfg
  have hex : Function.Exact (Submodule.subtype (LinearMap.ker g)) g.rangeRestrict :=
    LinearMap.exact_iff.mpr (by rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype])
  have hlen_b : Module.length R (Fin b → R) =
      Module.length R (LinearMap.ker g) + Module.length R (LinearMap.range g) :=
    Module.length_eq_add_of_exact (Submodule.subtype (LinearMap.ker g)) g.rangeRestrict
      (Submodule.subtype_injective _) g.surjective_rangeRestrict hex
  have hlen_ker : Module.length R (LinearMap.ker g) = Module.length R (LinearMap.range f) :=
    congrArg (fun S : Submodule R (Fin b → R) => Module.length R S) hker
  have hlen_f : Module.length R (LinearMap.range f) ≤ Module.length R (Fin a → R) :=
    Module.length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have hlen_g : Module.length R (LinearMap.range g) ≤ Module.length R (Fin c → R) :=
    Module.length_le_of_injective (Submodule.subtype (LinearMap.range g))
      (Submodule.subtype_injective _)
  have hle : Module.length R (Fin b → R) ≤
      Module.length R (Fin a → R) + Module.length R (Fin c → R) := by
    rw [hlen_b, hlen_ker]
    exact add_le_add hlen_f hlen_g
  simp only [Module.length_pi, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle
  have hne : Module.length R R ≠ ⊤ := Module.length_ne_top (R := R) (M := R)
  obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.mp hne
  have hl_pos : 0 < l := by
    have hpos : ((0 : ℕ) : ℕ∞) < (l : ℕ∞) := by
      simpa [hl] using (Module.length_pos (R := R) (M := R))
    exact ENat.natCast_lt_natCast.mp hpos
  rw [← hl, ← add_mul, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul,
    ENat.natCast_le_natCast] at hle
  exact Nat.le_of_mul_le_mul_right hle hl_pos
