import Mathlib

/-!
# Products of spaces containing no copies of ℓ₂(Γ)

Source: https://mathoverflow.net/questions/163210
Credit: @bufoproover

Given an infinite set Γ, is the class of Banach spaces containing no copies
of ℓ₂(Γ) closed under finite products? The statement below gives the
affirmative answer. For countably infinite Γ, the source notes that the
answer is positive because containing no copy of ℓ₂ is equivalent to being
totally incomparable with ℓ₂.

All spaces and maps use the same scalar field, real or complex. The space
ℓ₂(Γ) consists of square-summable scalar families indexed by Γ. A copy means
a closed subspace isomorphic to ℓ₂(Γ) as a Banach space, not necessarily
complemented. Equivalently, it is the range of a continuous linear map T
from ℓ₂(Γ) such that c * ‖x‖ ≤ ‖T x‖ for every x and some real c > 0.
The factors are indexed by an arbitrary finite type, including the empty
type, and their product carries the supremum norm.
-/

namespace OMA.S_mo_163210

def HasL2Copy (𝕜 : Type*) [RCLike 𝕜] (Γ : Type*) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  ∃ T : lp (fun _ : Γ => 𝕜) 2 →L[𝕜] E,
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖T x‖

theorem main :
    ∀ (𝕜 : Type*) [RCLike 𝕜] (Γ : Type*) [Infinite Γ]
      (ι : Type*) [Fintype ι] (E : ι → Type*)
      [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
      [∀ i, CompleteSpace (E i)],
      (∀ i, ¬ HasL2Copy 𝕜 Γ (E i)) → ¬ HasL2Copy 𝕜 Γ ((i : ι) → E i) := by
  sorry

end OMA.S_mo_163210
