import OMAStatements.S_mo_378744
import Mathlib

/-! Disproof. No such equivariant bijection exists. The ordered pairs `(σ 0, σ 1)` with
`σ ∈ S₄` are the `12` off-diagonal pairs, so by injectivity and equivariance the `12` sets
`σ · s` (with `s = f (0, 1)` and `σ · s = s.image (Option.map σ)`) for permutations with different
`(σ 0, σ 1)` are pairwise distinct. But the `S₄`-orbit of any subset of `Option (Fin 4)` has at most
`C(4, 2) = 6` elements; the resulting finite contradiction is checked by `decide`. -/

namespace OMA.P_mo_378744
open OMA.S_mo_378744

lemma no_twelve : ∀ s : Finset (Option (Fin 4)),
    ¬ ∀ σ σ' : Equiv.Perm (Fin 4), (σ 0, σ 1) ≠ (σ' 0, σ' 1) →
      s.image (Option.map σ) ≠ s.image (Option.map σ') := by
  decide +kernel

theorem result : ¬ (type_of% @OMA.S_mo_378744.main) := by
  rintro ⟨f, hf⟩
  apply no_twelve (f (0, 1)).1
  intro σ σ' h heq
  rw [← hf σ (0, 1), ← hf σ' (0, 1)] at heq
  exact h (f.injective (Subtype.ext heq))

end OMA.P_mo_378744

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378744.main) := OMA.P_mo_378744.result
