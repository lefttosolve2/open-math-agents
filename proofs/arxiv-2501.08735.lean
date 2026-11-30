import OMAStatements.S_arxiv_2501_08735
import Mathlib

open OMA.S_arxiv_2501_08735

namespace OMA.P_arxiv_2501_08735

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {c : V → Bool}

/-- A set of neighbours of `v`, all of the other colour, has at most `d` elements. -/
theorem card_le_of_other
    (hdeg : ∀ v, (Finset.univ.filter (fun w => G.Adj v w ∧ c w ≠ c v)).card ≤ d)
    (v : V) (S : Finset V) (hS : ∀ x ∈ S, G.Adj v x ∧ c x ≠ c v) : S.card ≤ d := by
  refine le_trans (Finset.card_le_card ?_) (hdeg v)
  intro x hx
  simpa using hS x hx

/-- If `x₁, x₂ ∈ X` have different colours and every vertex of `X` is adjacent to every vertex of
`Y`, then `|Y| ≤ 2d`. -/
theorem card_le_two_mul [DecidableEq V]
    (hdeg : ∀ v, (Finset.univ.filter (fun w => G.Adj v w ∧ c w ≠ c v)).card ≤ d)
    (X Y : Finset V) (hXY : ∀ a ∈ X, ∀ b ∈ Y, G.Adj a b) (x₁ x₂ : V) (h₁ : x₁ ∈ X) (h₂ : x₂ ∈ X)
    (hne : c x₁ ≠ c x₂) : Y.card ≤ 2 * d := by
  have hsub : Y ⊆ Y.filter (fun y => c y ≠ c x₁) ∪ Y.filter (fun y => c y ≠ c x₂) := by
    intro y hy
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : c y = c x₁
    · right; exact ⟨hy, by rw [h]; exact hne⟩
    · left; exact ⟨hy, h⟩
  have e₁ : (Y.filter (fun y => c y ≠ c x₁)).card ≤ d :=
    card_le_of_other hdeg x₁ _ (fun y hy => by
      rw [Finset.mem_filter] at hy; exact ⟨hXY x₁ h₁ y hy.1, hy.2⟩)
  have e₂ : (Y.filter (fun y => c y ≠ c x₂)).card ≤ d :=
    card_le_of_other hdeg x₂ _ (fun y hy => by
      rw [Finset.mem_filter] at hy; exact ⟨hXY x₂ h₂ y hy.1, hy.2⟩)
  calc Y.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 * d := by omega

/-- If `x ∈ X`, every vertex of `X` is adjacent to every vertex of `Y`, and `|Y| > d`, then some
vertex of `Y` has the colour of `x`. -/
theorem exists_same
    (hdeg : ∀ v, (Finset.univ.filter (fun w => G.Adj v w ∧ c w ≠ c v)).card ≤ d)
    (X Y : Finset V) (hXY : ∀ a ∈ X, ∀ b ∈ Y, G.Adj a b) (x : V) (hx : x ∈ X)
    (hY : d < Y.card) : ∃ y ∈ Y, c y = c x := by
  by_contra hcon
  push Not at hcon
  have : Y.card ≤ d := card_le_of_other hdeg x Y (fun y hy => ⟨hXY x hx y hy, hcon y hy⟩)
  omega

/-- One side of the biclique is monochromatic. -/
theorem side_mono [DecidableEq V]
    (hdeg : ∀ v, (Finset.univ.filter (fun w => G.Adj v w ∧ c w ≠ c v)).card ≤ d) (hd : 1 ≤ d)
    (A B : Finset V) (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hB : 2 * d ≤ B.card) (hmax : 2 * d + 1 ≤ max A.card B.card) :
    ∀ x ∈ A, ∀ y ∈ A, c x = c y := by
  intro x₁ h₁ x₂ h₂
  by_contra hne
  have hBA : ∀ a ∈ B, ∀ b ∈ A, G.Adj a b := fun a ha b hb => (hAB b hb a ha).symm
  have hBc : B.card ≤ 2 * d := card_le_two_mul hdeg A B hAB x₁ x₂ h₁ h₂ hne
  obtain ⟨y₁, hy₁, e₁⟩ := exists_same hdeg A B hAB x₁ h₁ (by omega)
  obtain ⟨y₂, hy₂, e₂⟩ := exists_same hdeg A B hAB x₂ h₂ (by omega)
  have hAc : A.card ≤ 2 * d :=
    card_le_two_mul hdeg B A hBA y₁ y₂ hy₁ hy₂ (by rw [e₁, e₂]; exact hne)
  have : max A.card B.card ≤ 2 * d := max_le hAc hBc
  omega

end OMA.P_arxiv_2501_08735

open OMA.P_arxiv_2501_08735 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_08735.main := by
  intro V _ _ G _ d c hd hcol
  obtain ⟨-, -, hdeg⟩ := hcol
  refine ⟨?_, ?_⟩
  · intro r K hr hK v hv w hw
    by_contra hne
    have hcl := hK.isClique
    have hcard := hK.card_eq
    -- vertices of K with the colour of v, and those with the other colour
    have e₁ : (K.filter (fun x => c x ≠ c v)).card ≤ d := by
      refine card_le_of_other hdeg v _ (fun x hx => ?_)
      rw [Finset.mem_filter] at hx
      refine ⟨hcl hv hx.1 ?_, hx.2⟩
      rintro rfl; exact hx.2 rfl
    have e₂ : (K.filter (fun x => ¬ (c x ≠ c v))).card ≤ d := by
      refine card_le_of_other hdeg w _ (fun x hx => ?_)
      rw [Finset.mem_filter, not_not] at hx
      refine ⟨hcl hw hx.1 ?_, ?_⟩
      · rintro rfl; exact hne hx.2.symm
      · rw [hx.2]; exact hne
    have := Finset.card_filter_add_card_filter_not (s := K) (fun x => c x ≠ c v)
    omega
  · intro r s A B _ hr hs hAB hmin hmax
    subst hr hs
    have hA : 2 * d ≤ A.card := le_trans hmin (min_le_left _ _)
    have hB : 2 * d ≤ B.card := le_trans hmin (min_le_right _ _)
    have hBA : ∀ a ∈ B, ∀ b ∈ A, G.Adj a b := fun a ha b hb => (hAB b hb a ha).symm
    have mA := side_mono hdeg hd A B hAB hB hmax
    have mB := side_mono hdeg hd B A hBA hA (by rw [max_comm]; exact hmax)
    obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb⟩ := exists_same hdeg A B hAB a ha (by omega)
    -- every vertex of A ∪ B has the colour of a
    have key : ∀ x ∈ A ∪ B, c x = c a := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact mA x hx a ha
      · rw [mB x hx b hb.1, hb.2]
    intro v hv w hw
    rw [key v hv, key w hw]
