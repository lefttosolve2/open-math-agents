import OMAStatements.S_mo_296077
open OMA.S_mo_296077
namespace OMAAux_S_mo_296077

theorem main_aux : ∀ (R M : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (I : Ideal R), I ≠ ⊤ → (⨅ i : ℕ, I ^ i • ⊤ : Submodule R M) = ⊥  := by
  intro R M _ _ _ _ _ _ I h
  exact I.iInf_pow_smul_eq_bot_of_isLocalRing h
end OMAAux_S_mo_296077

theorem OMA.solution : type_of% @OMA.S_mo_296077.main := by exact @OMAAux_S_mo_296077.main_aux
