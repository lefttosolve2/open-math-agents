-- Upstream: statements/mo-338887.lean (declaration OMA.S_mo_338887.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_338887
import Mathlib

open Module IntermediateField

namespace SB338887

theorem gen {F E : Type*} [Field F] [Field E] [Algebra F E] (h : finrank F E = 3) (x : E) :
    F⟮x⟯ = ⊤ ↔ x ∉ Set.range (algebraMap F E) := by
  have : FiniteDimensional F E := Module.finite_of_finrank_eq_succ h
  constructor
  · rintro hx ⟨c, rfl⟩
    have h1 : F⟮algebraMap F E c⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (IntermediateField.algebraMap_mem _ c)
    have h2 := finrank_top' (F := F) (E := E)
    rw [← hx, h1, IntermediateField.finrank_bot] at h2
    omega
  · intro hx
    have hd : finrank F F⟮x⟯ ∣ 3 := h ▸ ⟨_, (finrank_mul_finrank F F⟮x⟯ E).symm⟩
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h1 | h3
    · exact absurd (adjoin_simple_eq_bot_iff.mp (finrank_eq_one_iff.mp h1)) hx
    · exact IntermediateField.eq_of_le_of_finrank_eq le_top (h3.trans (h.symm.trans finrank_top'.symm))

end SB338887

open SB338887 in
theorem OMA.solution : type_of% @OMA.S_mo_338887.main := by
  intro F E _ _ _ h
  have : FiniteDimensional F E := Module.finite_of_finrank_eq_succ h
  refine ⟨gen h, ⟨Module.finBasisOfFinrankEq F E h⟩, fun b i j hij => (gen h _).mpr ?_⟩
  rintro ⟨c, hc⟩
  have hj : b j ≠ 0 := b.ne_zero j
  have he : b i = c • b j := by
    rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hj]
  have := congrArg (fun v => b.repr v i) he
  simp [hij.symm] at this
