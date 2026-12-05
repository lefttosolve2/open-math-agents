import OMAStatements.S_mo_257424
open OMA.S_mo_257424
namespace OMAAux_S_mo_257424

theorem main_aux :
    ∀ (R : Type*) [Ring R] [Nontrivial R] [IsArtinianRing R] (a b c : ℕ)
      (f : (Fin a → R) →ₗ[R] (Fin b → R)) (g : (Fin b → R) →ₗ[R] (Fin c → R)),
      Function.Exact f g → b ≤ a + c  := by
  intro R _ _ _ a b c f g h
  set l := Module.length R R with hl
  have fin : l ≠ ⊤ := Module.length_ne_top
  have pos : l ≠ 0 := (Module.length_pos (R := R) (M := R)).ne'
  have free : ∀ m : ℕ, Module.length R (Fin m → R) = m * l := by
    intro m
    rw [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hl]
  have split : Module.length R (Fin b → R) =
      Module.length R (LinearMap.ker g) + Module.length R (LinearMap.range g) :=
    Module.length_eq_add_of_exact (LinearMap.ker g).subtype g.rangeRestrict (Submodule.injective_subtype _)
      g.surjective_rangeRestrict (by
        intro x
        constructor
        · intro hx
          exact ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩
        · rintro ⟨y, rfl⟩
          exact Subtype.ext y.2)
  have ker : LinearMap.ker g = LinearMap.range f := h.linearMap_ker_eq
  have le1 : Module.length R (LinearMap.range f) ≤ Module.length R (Fin a → R) :=
    Module.length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have le2 : Module.length R (LinearMap.range g) ≤ Module.length R (Fin c → R) :=
    Module.length_le_of_injective (LinearMap.range g).subtype (Submodule.injective_subtype _)
  have total : (b : ℕ∞) * l ≤ ((a : ℕ∞) + c) * l := by
    rw [add_mul, ← free, ← free, ← free, split, ker]
    exact add_le_add le1 le2
  lift l to ℕ using fin with k hk
  have k0 : 0 < k := Nat.pos_of_ne_zero (fun h0 => pos (by rw [h0, Nat.cast_zero]))
  have : b * k ≤ (a + c) * k := by exact_mod_cast total
  exact Nat.le_of_mul_le_mul_right this k0
end OMAAux_S_mo_257424

theorem OMA.solution : type_of% @OMA.S_mo_257424.main := by exact @OMAAux_S_mo_257424.main_aux
