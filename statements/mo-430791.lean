import Mathlib

/-!
# Endo reversible words

Source: https://mathoverflow.net/questions/430791
Credit: @synrize

Let `r >= 1` and let `w` be a word in the free group `F` on `r` generators, viewed as a word map
on groups: for a group `G`, it sends a tuple `v : Fin r -> G` to `wordEval w v`.

The source observes that there is an endomorphism `theta` of `F` with `theta w = w^(-1)` if and
only if for every group `G` the image of the word map of `w` is closed under inversion.  It then
asks the following question, which is the statement formalised here: if the image of the word map
of `w` is closed under inversion on every *finite* group `G`, does there necessarily exist an
endomorphism `theta` of `F` with `theta w = w^(-1)`?

The statement below quantifies over the rank `r` and over all words `w` of `F = F_r`, as in the
source.
-/

namespace OMA.S_mo_430791

/-- The value of the word `w` under the substitution sending the `i`-th free generator to the
`i`-th entry of the tuple `v`. -/
noncomputable def wordEval {r : ℕ} (w : FreeGroup (Fin r)) {G : Type*} [Group G]
    (v : Fin r → G) : G :=
  (FreeGroup.lift v) w

/-- The question of MathOverflow 430791: for a word `w` in the free group of rank `r >= 1`, if
the image of the word map of `w` is closed under inversion in every finite group, then there is an
endomorphism `theta` of the free group with `theta w = w^(-1)`. -/
theorem main :
    ∀ (r : ℕ), 1 ≤ r → ∀ (w : FreeGroup (Fin r)),
      (∀ (G : Type) [Group G] [Fintype G], ∀ v : Fin r → G,
        ∃ v' : Fin r → G, wordEval w v' = (wordEval w v)⁻¹) →
      ∃ θ : FreeGroup (Fin r) →* FreeGroup (Fin r), θ w = w⁻¹ := by
  sorry

end OMA.S_mo_430791
