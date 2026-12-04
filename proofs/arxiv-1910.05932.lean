import OMAStatements.S_arxiv_1910_05932
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-1910.05932`: A cut dichotomy in an ordered abelian group

Assume the upper set `U` is not closed under translation by any negative element and does not
separate any element from its double (so `γ ∈ U ↔ γ + γ ∈ U`).

- Every `x > 0` lies in `U`: otherwise `x + x ∉ U`, and choosing `y ∈ U` with `y - x ∉ U`
  gives `x + x < y` (since `U` is upward closed), hence `y < (y - x) + (y - x)`, so
  `(y - x) + (y - x) ∈ U`, contradicting `y - x ∉ U`.
- Every `x < 0` lies outside `U`: otherwise `x + x ∈ U`, and choosing `y ∈ U` with `y + x ∉ U`
  gives `y + x < x + x`, so `y < x` and `y + y < y + x`; since `y + y ∈ U`, this yields
  `y + x ∈ U`, contradiction.

Depending on whether `0 ∈ U`, we conclude `U = Set.Ici 0` or `U = Set.Ioi 0`.
-/

namespace OMA.S_arxiv_1910_05932.ProofAux

private lemma main_proof {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (U : Set Γ) (hU : IsUpperSet U) :
    (∃ γ : Γ, γ < 0 ∧ ∀ x ∈ U, x + γ ∈ U) ∨
    (∃ γ : Γ, γ ∉ U ∧ γ + γ ∈ U) ∨
    (∃ γ : Γ, γ + γ ∉ U ∧ γ ∈ U) ∨
    U = Set.Ioi 0 ∨ U = Set.Ici 0 := by
  by_cases h1 : ∃ γ : Γ, γ < 0 ∧ ∀ x ∈ U, x + γ ∈ U
  · exact Or.inl h1
  right
  by_cases h2 : ∃ γ : Γ, γ ∉ U ∧ γ + γ ∈ U
  · exact Or.inl h2
  right
  by_cases h3 : ∃ γ : Γ, γ + γ ∉ U ∧ γ ∈ U
  · exact Or.inl h3
  right
  have hnot1 : ∀ γ : Γ, γ < 0 → ∃ y ∈ U, y + γ ∉ U := by
    intro γ hγ
    by_contra h
    apply h1
    refine ⟨γ, hγ, fun x hx => ?_⟩
    by_contra hxg
    exact h ⟨x, hx, hxg⟩
  have hnot2 : ∀ γ : Γ, γ ∉ U → γ + γ ∉ U := fun γ hγ hγγ => h2 ⟨γ, hγ, hγγ⟩
  have hnot3 : ∀ γ : Γ, γ ∈ U → γ + γ ∈ U := by
    intro γ hγ
    by_contra hγγ
    exact h3 ⟨γ, hγγ, hγ⟩
  have hpos : ∀ x : Γ, 0 < x → x ∈ U := by
    intro x hx
    by_contra hxU
    have hxxU : x + x ∉ U := hnot2 x hxU
    obtain ⟨y, hyU, hyxU⟩ := hnot1 (-x) (neg_lt_zero.2 hx)
    have h2yxU : (y + -x) + (y + -x) ∉ U := hnot2 (y + -x) hyxU
    have hlt : x + x < y := by
      rcases lt_or_ge (x + x) y with h | h
      · exact h
      · exact absurd (hU h hyU) hxxU
    have hle : y ≤ (y + -x) + (y + -x) := by
      have hsum : (x + x) + (y + (-x + -x)) ≤ y + (y + (-x + -x)) :=
        add_le_add hlt.le le_rfl
      have hl : (x + x) + (y + (-x + -x)) = y := by abel
      have hr : y + (y + (-x + -x)) = (y + -x) + (y + -x) := by abel
      rwa [hl, hr] at hsum
    exact h2yxU (hU hle hyU)
  have hneg : ∀ x : Γ, x < 0 → x ∉ U := by
    intro x hx hxU
    have hxxU : x + x ∈ U := hnot3 x hxU
    obtain ⟨y, hyU, hyxU⟩ := hnot1 x hx
    have hyyU : y + y ∈ U := hnot3 y hyU
    have hlt : y + x < x + x := by
      rcases lt_or_ge (y + x) (x + x) with h | h
      · exact h
      · exact absurd (hU h hxxU) hyxU
    have hyx : y < x := lt_of_add_lt_add_right hlt
    have hle : y + y ≤ y + x := add_le_add le_rfl hyx.le
    exact hyxU (hU hle hyyU)
  by_cases h0 : (0 : Γ) ∈ U
  · right
    ext x
    simp only [Set.mem_Ici]
    constructor
    · intro hxU
      rcases le_or_gt 0 x with h | h
      · exact h
      · exact absurd hxU (hneg x h)
    · intro hx
      rcases eq_or_lt_of_le hx with rfl | h
      · exact h0
      · exact hpos x h
  · left
    ext x
    simp only [Set.mem_Ioi]
    constructor
    · intro hxU
      rcases lt_or_ge 0 x with h | h
      · exact h
      · rcases eq_or_lt_of_le h with rfl | hlt
        · exact absurd hxU h0
        · exact absurd hxU (hneg x hlt)
    · intro hx
      exact hpos x hx

end OMA.S_arxiv_1910_05932.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_05932.main := by
  intro Γ _ _ _ U hU
  exact OMA.S_arxiv_1910_05932.ProofAux.main_proof U hU
