import OMAStatements.S_mo_403451
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403451.main := by
  intro k _ _ P hP K _ _ j hdense hsmall hunit L _ _ _ hext θ hθ ι
  obtain ⟨p, hp⟩ := CharP.exists k
  have := hp
  obtain ⟨n, hprime, hcard⟩ := FiniteField.card k p
  have : Fact p.Prime := ⟨hprime⟩
  let φ : k →+* L := (algebraMap K L).comp
    (j.comp ((algebraMap (Polynomial k) (RatFunc k)).comp Polynomial.C))
  have : CharP L p := charP_of_injective_ringHom φ.injective p
  have hcoe : ∀ (z : L) (m : ℕ), ι (z ^ m) = (ι z) ^ m := fun z m =>
    map_pow (UniformSpace.Completion.coeRingHom : L →+* UniformSpace.Completion L) z m
  refine ⟨fun x => x ^ Fintype.card k, continuous_pow _, ?_, iterateFrobenius L p n, ?_, ?_⟩
  · intro x
    rw [hθ, map_pow, hcoe]
  · intro z
    rw [iterateFrobenius_def, hcard]
  · intro z
    rw [iterateFrobenius_def, hcoe, hcard]
