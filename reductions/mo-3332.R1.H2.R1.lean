import OMAReductions.R_mo_3332_R1

-- Reduction mo-3332.R1.H2.R1 of step mo-3332.R1.H2
-- Credit: @para1lel

/-!
The two cases are a periodic orbit of one map inside the fixed-point set of the other, and the
absence of every such orbit. In the second case, a coincidence-free pair has disjoint minimal
closed invariant sets inside the two fixed-point sets. Each cross-map acts surjectively on its
minimal set, and all its points there are aperiodic.
-/

namespace OMA.R_mo_3332_R1_H2_R1

open Set Metric Function

private theorem exists_minimal_invariant_set {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {g : X → X} (hg : Continuous g) {S : Set X} (hScl : IsClosed S)
    (hSne : S.Nonempty) (hSg : MapsTo g S S) :
    ∃ A : Set X, A ⊆ S ∧ A.Nonempty ∧ IsClosed A ∧ g '' A = A ∧
      (∀ T : Set X, T ⊆ A → T.Nonempty → IsClosed T → MapsTo g T T → T = A) := by
  let admissible : Set (Set X) := {A | A ⊆ S ∧ A.Nonempty ∧ IsClosed A ∧ MapsTo g A A}
  have hS : S ∈ admissible := ⟨Subset.rfl, hSne, hScl, hSg⟩
  obtain ⟨A, hAS, hA⟩ := zorn_superset_nonempty admissible (fun C hC hchain hCne => by
    obtain ⟨U₀, hU₀⟩ := hCne
    let nonemptyChain : Nonempty C := ⟨⟨U₀, hU₀⟩⟩
    have hCne' : ∀ U ∈ C, U.Nonempty := fun U hU => (hC hU).2.1
    have hCcl : ∀ U ∈ C, IsClosed U := fun U hU => (hC hU).2.2.1
    have hCdir : DirectedOn (· ⊇ ·) C := by
      intro U hU V hV
      by_cases hEq : U = V
      · subst V
        exact ⟨U, hU, Subset.rfl, Subset.rfl⟩
      · rcases hchain hU hV hEq with hUV | hVU
        · exact ⟨U, hU, Subset.rfl, hUV⟩
        · exact ⟨V, hV, hVU, Subset.rfl⟩
    have hIne : (⋂₀ C).Nonempty :=
      IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hCdir
        hCne' (fun U hU => (hCcl U hU).isCompact) hCcl
    refine ⟨⋂₀ C, ⟨(sInter_subset_of_mem hU₀).trans (hC hU₀).1, hIne,
      isClosed_sInter hCcl, ?_⟩, fun _ hU => sInter_subset_of_mem hU⟩
    intro x hx
    exact mem_sInter.mpr fun U hU => (hC hU).2.2.2 (mem_sInter.mp hx U hU)) S hS
  obtain ⟨_, hAne, hAcl, hAg⟩ := hA.prop
  have hImage : g '' A ⊆ A := image_subset_iff.mpr hAg
  have hImageNe : (g '' A).Nonempty := hAne.image g
  have hImageCl : IsClosed (g '' A) := (hAcl.isCompact.image hg).isClosed
  have hImageMap : MapsTo g (g '' A) (g '' A) := by
    intro x hx
    exact mem_image_of_mem g (hImage hx)
  exact ⟨A, hAS, hAne, hAcl,
    hA.eq_of_subset ⟨hImage.trans hAS, hImageNe, hImageCl, hImageMap⟩ hImage,
    fun T hTA hTne hTcl hTg => hA.eq_of_subset ⟨hTA.trans hAS, hTne, hTcl, hTg⟩ hTA⟩

/-- Periodic case. On the periodic orbit, `f` fixes every point and `g` permutes the points. -/
def H1 : Prop :=
  ∀ (f g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
    Continuous f → Continuous g → f ∘ g = g ∘ f →
    ¬ Bijective f → ¬ Bijective g →
    (∃ x₁ x₂, x₁ ≠ x₂ ∧ f x₁ = x₁ ∧ f x₂ = x₂) →
    (∃ y₁ y₂, y₁ ≠ y₂ ∧ g y₁ = y₁ ∧ g y₂ = y₂) →
    (∃ x n, 0 < n ∧ f x = x ∧ (g^[n]) x = x) →
    ∃ x, f x = g x

/-- Aperiodic case. Rule out a coincidence-free pair with two disjoint minimal closed sets,
one fixed pointwise by each map and invariant under the other. -/
def H2 : Prop :=
  ∀ (f g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (A B : Set (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)),
    Continuous f → Continuous g → f ∘ g = g ∘ f →
    ¬ Bijective f → ¬ Bijective g →
    (∀ x, f x ≠ g x) → Disjoint A B →
    (∀ x n, 0 < n → f x = x → (g^[n]) x ≠ x) →
    (∀ y n, 0 < n → g y = y → (f^[n]) y ≠ y) →
    A.Nonempty → IsClosed A → (∀ x ∈ A, f x = x) → g '' A = A →
    (∀ T : Set (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      T ⊆ A → T.Nonempty → IsClosed T → MapsTo g T T → T = A) →
    B.Nonempty → IsClosed B → (∀ y ∈ B, g y = y) → f '' B = B →
    (∀ T : Set (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      T ⊆ B → T.Nonempty → IsClosed T → MapsTo f T T → T = B) → False

theorem main : H1 → H2 → OMA.R_mo_3332_R1.H2 := by
  classical
  intro hperiodic haperiodic f g hf hg hcomm hfb hgb hff hgg hfg hgf
  by_cases hl : ∃ x n, 0 < n ∧ f x = x ∧ (g^[n]) x = x
  · exact hperiodic f g hf hg hcomm hfb hgb hff hgg hl
  by_cases hr : ∃ y n, 0 < n ∧ g y = y ∧ (f^[n]) y = y
  · obtain ⟨y, hy⟩ := hperiodic g f hg hf hcomm.symm hgb hfb hgg hff hr
    exact ⟨y, hy.symm⟩
  by_contra hcoin
  have hne : ∀ x, f x ≠ g x := fun x hx => hcoin ⟨x, hx⟩
  obtain ⟨x, _, _, hx, _⟩ := hff
  obtain ⟨y, _, _, hy, _⟩ := hgg
  obtain ⟨A, hAS, hAne, hAcl, hAg, hAmin⟩ :=
    exists_minimal_invariant_set hg (isClosed_eq hf continuous_id)
      ⟨x, hx⟩ (show MapsTo g {x | f x = x} {x | f x = x} from fun x hx => hfg x hx)
  obtain ⟨B, hBS, hBne, hBcl, hBf, hBmin⟩ :=
    exists_minimal_invariant_set hf (isClosed_eq hg continuous_id)
      ⟨y, hy⟩ (show MapsTo f {y | g y = y} {y | g y = y} from fun y hy => hgf y hy)
  have hAB : Disjoint A B := disjoint_left.mpr fun z hzA hzB =>
    hne z ((hAS hzA).trans (hBS hzB).symm)
  exact haperiodic f g A B hf hg hcomm hfb hgb hne hAB
    (fun z n hn hz hperiod => hl ⟨z, n, hn, hz, hperiod⟩)
    (fun z n hn hz hperiod => hr ⟨z, n, hn, hz, hperiod⟩)
    hAne hAcl (fun _ hz => hAS hz) hAg hAmin hBne hBcl (fun _ hz => hBS hz) hBf hBmin

end OMA.R_mo_3332_R1_H2_R1
