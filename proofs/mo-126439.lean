import OMAStatements.S_mo_126439

namespace OMA.X_mo_126439

open SimpleGraph

/-- The diamond on `Fin 4`: all pairs except `{2, 3}`. -/
def dAdj (i j : Fin 4) : Prop := i ≠ j ∧ ¬ (i.val + j.val = 5)

/-- `G` together with a disjoint diamond. -/
def Hg {V : Type} (G : SimpleGraph V) : SimpleGraph (V ⊕ Fin 4) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr i, Sum.inr j => dAdj i j
    | _, _ => False
  symm := by
    refine ⟨fun x y h => ?_⟩
    rcases x with u | i <;> rcases y with v | j
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact ⟨fun e => h.1 e.symm, fun e => h.2 (by omega)⟩
  loopless := by
    refine ⟨fun x h => ?_⟩
    rcases x with u | i
    · exact G.loopless.irrefl u h
    · exact h.1 rfl

theorem nb_inl {V : Type} (G : SimpleGraph V) (v : V) :
    (Hg G).neighborSet (Sum.inl v) = Sum.inl '' G.neighborSet v := by
  ext y
  rcases y with u | i
  · simp [Hg, SimpleGraph.mem_neighborSet]
  · simp [Hg, SimpleGraph.mem_neighborSet]

theorem nb_inr {V : Type} (G : SimpleGraph V) (i : Fin 4) :
    (Hg G).neighborSet (Sum.inr i) ⊆ Sum.inr '' ({i}ᶜ : Set (Fin 4)) := by
  intro y hy
  rcases y with u | j
  · exact absurd hy (by simp [Hg, SimpleGraph.mem_neighborSet])
  · refine ⟨j, ?_, rfl⟩
    have h : dAdj i j := hy
    exact fun e => h.1 (Set.mem_singleton_iff.1 e).symm

theorem X_main :
    ∀ (V : Type) [Finite V] (G : SimpleGraph V) (d : ℕ),
      3 ≤ d → (∀ v, (G.neighborSet v).ncard ≤ d) →
      ∃ H : SimpleGraph (V ⊕ Fin 4),
        (∀ v, (H.neighborSet v).ncard ≤ d) ∧
        (∃ a b c e : V ⊕ Fin 4, c ≠ e ∧
          H.Adj a b ∧ H.Adj a c ∧ H.Adj b c ∧ H.Adj a e ∧ H.Adj b e) ∧
        ∀ (k : ℕ) (C : Finset V),
          (∀ u ∈ C, ∀ v ∈ C, u ≠ v → ∃ w : G.Walk u v, w.length ≤ k) →
          ∃ D : Finset (V ⊕ Fin 4), D.card = C.card ∧
            ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ∃ w : H.Walk u v, w.length ≤ k := by
  intro V _ G d hd hG
  refine ⟨Hg G, ?_, ?_, ?_⟩
  · intro x
    rcases x with v | i
    · rw [nb_inl, Set.ncard_image_of_injective _ Sum.inl_injective]
      exact hG v
    · have h1 := Set.ncard_le_ncard (nb_inr G i) (Set.toFinite _)
      rw [Set.ncard_image_of_injective _ Sum.inr_injective] at h1
      have h3 : ∀ j : Fin 4, (({j}ᶜ : Set (Fin 4))).toFinset.card = 3 := by decide
      have h2 : (({i}ᶜ : Set (Fin 4))).ncard = 3 := by
        rw [Set.ncard_eq_toFinset_card']
        exact h3 i
      omega
  · refine ⟨Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3,
      Sum.inr_injective.ne (by decide), ?_, ?_, ?_, ?_, ?_⟩
    all_goals (show dAdj _ _; unfold dAdj; decide)
  · intro k C hC
    let φ : G →g Hg G := ⟨Sum.inl, fun h => h⟩
    refine ⟨C.map ⟨Sum.inl, Sum.inl_injective⟩, Finset.card_map _, ?_⟩
    intro u' hu v' hv huv
    obtain ⟨u, huC, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨v, hvC, rfl⟩ := Finset.mem_map.1 hv
    obtain ⟨w, hw⟩ := hC u huC v hvC (fun e => huv (by rw [e]))
    exact ⟨w.map φ, by rw [Walk.length_map]; exact hw⟩

end OMA.X_mo_126439

theorem OMA.solution : type_of% @OMA.S_mo_126439.main := OMA.X_mo_126439.X_main
