import OMAReductions.R_opg_strong_edge_colouring_conjecture_R2

/-!
For strong edge colouring, two edges conflict when they meet or an edge of
`G` joins their endpoints. In a set of uncoloured edges, we can delete any
edge that conflicts with fewer edges than the palette size. We can also
identify two nonconflicting edges when one sees every conflict of the other.
The residual hypotheses concern edge sets surviving both reductions. The
first has an edge whose conflict count is exactly the palette size, and the
second has more conflicts at every edge.
-/

namespace OMA.R_opg_strong_edge_colouring_conjecture_R2_H3_R1

open Finset OMA.S_opg_strong_edge_colouring_conjecture

private def Budget (d : ℕ) : ℕ :=
  if Even d then 5 * d ^ 2 / 4 else (5 * d ^ 2 + 1 - 2 * d) / 4

private def Conflict {V : Type} (G : SimpleGraph V) (e f : G.edgeSet) : Prop :=
  e ≠ f ∧ ∃ x ∈ (e : Sym2 V), ∃ y ∈ (f : Sym2 V), x = y ∨ G.Adj x y

private theorem conflict_symm {V : Type} {G : SimpleGraph V} (e f : G.edgeSet) :
    Conflict G e f → Conflict G f e := by
  rintro ⟨hne, x, hx, y, hy, h⟩
  exact ⟨hne.symm, y, hy, x, hx, h.elim (fun hxy => Or.inl hxy.symm) (fun hxy => Or.inr hxy.symm)⟩

private noncomputable def Conflicts {V : Type} (G : SimpleGraph V)
    (S : Finset G.edgeSet) (e : G.edgeSet) : Finset G.edgeSet := by
  classical
  exact S.filter (Conflict G e)

private def Dominated {V : Type} (G : SimpleGraph V) (S : Finset G.edgeSet)
    (e : G.edgeSet) : Prop :=
  ∃ f ∈ S, f ≠ e ∧ Conflicts G S e ⊆ Conflicts G S f

private def Colored {E : Type} (C : E → E → Prop) (S : Finset E) {m : ℕ}
    (c : E → Fin m) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, C e f → c e ≠ c f

private theorem extend_coloring {E : Type} [DecidableEq E] {m : ℕ}
    {C : E → E → Prop} (hsymm : ∀ x y, C x y → C y x) (hloop : ∀ x, ¬ C x x)
    {S : Finset E} {e : E} {c : E → Fin m} (hc : Colored C (S.erase e) c)
    {k : Fin m} (hk : ∀ f ∈ S.erase e, C e f → k ≠ c f) :
    Colored C S (Function.update c e k) := by
  intro x hx y hy h
  by_cases hxe : x = e <;> by_cases hye : y = e
  · subst x; subst y
    exact (hloop e h).elim
  · subst x
    simpa only [Function.update_self, Function.update_of_ne hye] using
      hk y (mem_erase.mpr ⟨hye, hy⟩) h
  · subst y
    simpa only [Function.update_self, Function.update_of_ne hxe] using
      (hk x (mem_erase.mpr ⟨hxe, hx⟩) (hsymm x e h)).symm
  · simpa only [Function.update_of_ne hxe, Function.update_of_ne hye] using
      hc x (mem_erase.mpr ⟨hxe, hx⟩) y (mem_erase.mpr ⟨hye, hy⟩) h

/-- An irreducible edge set with minimum conflict count equal to the budget. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    4 ≤ G.maxDegree → ∀ S : Finset G.edgeSet,
    (∀ e ∈ S, Budget G.maxDegree ≤ (Conflicts G S e).card) →
    (∀ e ∈ S, ¬ Dominated G S e) →
    (∃ e ∈ S, (Conflicts G S e).card = Budget G.maxDegree) →
    ∃ c : G.edgeSet → Fin (Budget G.maxDegree), Colored (Conflict G) S c

/-- A nonempty irreducible edge set with minimum conflict count above the budget. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    4 ≤ G.maxDegree → ∀ S : Finset G.edgeSet, S.Nonempty →
    (∀ e ∈ S, Budget G.maxDegree < (Conflicts G S e).card) →
    (∀ e ∈ S, ¬ Dominated G S e) →
    ∃ c : G.edgeSet → Fin (Budget G.maxDegree), Colored (Conflict G) S c

theorem main : H1 → H2 → OMA.R_opg_strong_edge_colouring_conjecture_R2.H3 := by
  classical
  intro h₁ h₂ V _ G _ hΔ
  let d := G.maxDegree
  let m := Budget d
  have hdlin : 2 * d + 4 ≤ 5 * d ^ 2 := by
    change 4 ≤ d at hΔ
    nlinarith [Nat.zero_le (d * (d - 4)), Nat.sub_add_cancel hΔ]
  have hm : 0 < m := by
    unfold m Budget
    split <;> omega
  have color (n : ℕ) (S : Finset G.edgeSet) (hn : S.card = n) :
      ∃ c : G.edgeSet → Fin m, Colored (Conflict G) S c := by
    induction n using Nat.strong_induction_on generalizing S with
    | h n ih =>
      have eraseColor (e : G.edgeSet) (he : e ∈ S) :=
        ih _ (hn ▸ card_erase_lt_of_mem he) (S.erase e) rfl
      by_cases hlow : ∃ e ∈ S, (Conflicts G S e).card < m
      · obtain ⟨e, he, hlt⟩ := hlow
        obtain ⟨c, hc⟩ := eraseColor e he
        let used := (Conflicts G S e).image c
        have hused : used.card < m := card_image_le.trans_lt hlt
        have hmissing : ∃ k : Fin m, k ∉ used := by
          by_contra! hfull
          have huniv : used = univ := eq_univ_of_forall hfull
          rw [huniv, card_univ, Fintype.card_fin] at hused
          exact (lt_irrefl _ hused)
        obtain ⟨k, hk⟩ := hmissing
        refine ⟨_, extend_coloring conflict_symm (fun x h => h.1 rfl) hc (k := k) ?_⟩
        intro f hf hconf hsame
        exact hk (mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_of_mem_erase hf, hconf⟩, hsame.symm⟩)
      by_cases hdom : ∃ e ∈ S, Dominated G S e
      · obtain ⟨e, he, f, hf, hfe, hsub⟩ := hdom
        obtain ⟨c, hc⟩ := eraseColor e he
        refine ⟨_, extend_coloring conflict_symm (fun x h => h.1 rfl) hc (k := c f) ?_⟩
        intro g hg hconf
        have hfg := (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_of_mem_erase hg, hconf⟩))).2
        exact hc f (mem_erase.mpr ⟨hfe, hf⟩) g hg hfg
      by_cases heq : ∃ e ∈ S, (Conflicts G S e).card = m
      · exact h₁ V G hΔ S (fun e he => le_of_not_gt (fun h => hlow ⟨e, he, h⟩))
          (fun e he h => hdom ⟨e, he, h⟩) heq
      by_cases hS : S.Nonempty
      · apply h₂ V G hΔ S hS _ (fun e he h => hdom ⟨e, he, h⟩)
        intro e he
        exact lt_of_le_of_ne (le_of_not_gt (fun h => hlow ⟨e, he, h⟩))
          (fun h => heq ⟨e, he, h.symm⟩)
      · rw [not_nonempty_iff_eq_empty.mp hS]
        exact ⟨fun _ => ⟨0, hm⟩, by simp [Colored]⟩
  obtain ⟨c, hc⟩ := color _ univ rfl
  refine ⟨m, c, ?_, ?_, ?_⟩
  · intro e f hef hcolor x hx y hy
    constructor
    · intro hxy
      exact hc e (mem_univ _) f (mem_univ _) ⟨hef, x, hx, y, hy, Or.inl hxy⟩ hcolor
    · intro hxy
      exact hc e (mem_univ _) f (mem_univ _) ⟨hef, x, hx, y, hy, Or.inr hxy⟩ hcolor
  · intro he
    change Even d at he
    change 4 * Budget d ≤ 5 * d ^ 2
    simp only [Budget, if_pos he]
    omega
  · intro ho
    change Odd d at ho
    change 4 * Budget d + 2 * d ≤ 5 * d ^ 2 + 1
    have hne : ¬ Even d := by
      obtain ⟨k, hk⟩ := ho
      rw [Nat.even_iff]
      omega
    simp only [Budget, if_neg hne]
    omega

end OMA.R_opg_strong_edge_colouring_conjecture_R2_H3_R1
