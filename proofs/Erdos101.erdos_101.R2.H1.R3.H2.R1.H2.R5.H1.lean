import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5

/-!
# Three-coordinate iterative low-degree pruning for triple systems

By induction on `V1.card + V2.card + V3.card` for active coordinate sets
`V1, V2, V3 : Finset S`, if any triple `e ∈ T` has degree less than `(η₀ / 6) * S.card`
in one of its three coordinates, we delete all triples sharing that coordinate value
and remove that vertex from the corresponding active set. Starting from
`V1 = V2 = V3 = Finset.univ` (total size `3 * S.card`), at most
`3 * S.card * ((η₀ / 6) * S.card) = (η₀ / 2) * S.card ^ 2` triples are removed.
-/

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5
-- Credit: @tarnhold

open EuclideanGeometry
open scoped Classical

private lemma prune_triples {S : Finset ℝ²} (d : ℝ) (hd : 0 ≤ d) :
    ∀ k : ℕ, ∀ V1 V2 V3 : Finset S, V1.card + V2.card + V3.card = k →
      ∀ T : Finset (S × S × S),
        (∀ e ∈ T, e.1 ∈ V1 ∧ e.2.1 ∈ V2 ∧ e.2.2 ∈ V3) →
        ∃ T' ⊆ T,
          (T.card : ℝ) ≤ (T'.card : ℝ) + d * ((V1.card + V2.card + V3.card : ℕ) : ℝ) ∧
          ∀ e ∈ T',
            d ≤ (T'.filter (fun f => f.1 = e.1)).card ∧
            d ≤ (T'.filter (fun f => f.2.1 = e.2.1)).card ∧
            d ≤ (T'.filter (fun f => f.2.2 = e.2.2)).card := by
  intro k
  induction k with
  | zero =>
    intro V1 V2 V3 hk T hmem
    have hT0 : T = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      have h1 : V1.card = 0 := by omega
      exact Finset.notMem_empty e.1 ((Finset.card_eq_zero.mp h1) ▸ (hmem e he).1)
    subst hT0
    exact ⟨∅, Finset.Subset.refl _, by simp [hk], fun e he => (Finset.notMem_empty e he).elim⟩
  | succ k ih =>
    intro V1 V2 V3 hk T hmem
    by_cases hgood : ∀ e ∈ T,
        d ≤ (T.filter (fun f => f.1 = e.1)).card ∧
        d ≤ (T.filter (fun f => f.2.1 = e.2.1)).card ∧
        d ≤ (T.filter (fun f => f.2.2 = e.2.2)).card
    · refine ⟨T, Finset.Subset.refl T, ?_, hgood⟩
      have hnn : 0 ≤ d * ((V1.card + V2.card + V3.card : ℕ) : ℝ) := by positivity
      linarith
    · push Not at hgood
      obtain ⟨e, heT, hbad⟩ := hgood
      have heV := hmem e heT
      by_cases h1 : ((T.filter (fun f => f.1 = e.1)).card : ℝ) < d
      · let T1 := T.filter (fun f => f.1 ≠ e.1)
        let V1' := V1.erase e.1
        have hV1' : V1'.card + 1 = V1.card := Finset.card_erase_add_one heV.1
        have hk' : V1'.card + V2.card + V3.card = k := by omega
        have hmem' : ∀ f ∈ T1, f.1 ∈ V1' ∧ f.2.1 ∈ V2 ∧ f.2.2 ∈ V3 := by
          intro f hf
          obtain ⟨hfT, hne⟩ := Finset.mem_filter.mp hf
          exact ⟨Finset.mem_erase.mpr ⟨hne, (hmem f hfT).1⟩, (hmem f hfT).2.1, (hmem f hfT).2.2⟩
        obtain ⟨T', hT'sub, hT'card, hT'deg⟩ := ih V1' V2 V3 hk' T1 hmem'
        have hsplit : T.card = T1.card + (T.filter (fun f => f.1 = e.1)).card := by
          have hdisj : Disjoint T1 (T.filter (fun f => f.1 = e.1)) :=
            Finset.disjoint_filter.mpr fun _ _ hne heq => hne heq
          have hunion : T1 ∪ T.filter (fun f => f.1 = e.1) = T := by
            ext f; simp only [Finset.mem_union, T1, Finset.mem_filter]
            constructor
            · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
            · intro hf; by_cases hfe : f.1 = e.1; exact Or.inr ⟨hf, hfe⟩; exact Or.inl ⟨hf, hfe⟩
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hsplitR : (T.card : ℝ) = (T1.card : ℝ) + ((T.filter (fun f => f.1 = e.1)).card : ℝ) := by
          exact_mod_cast hsplit
        have hsumR : ((V1.card + V2.card + V3.card : ℕ) : ℝ) =
            ((V1'.card + V2.card + V3.card : ℕ) : ℝ) + 1 := by
          have : V1.card + V2.card + V3.card = V1'.card + V2.card + V3.card + 1 := by omega
          exact_mod_cast this
        refine ⟨T', hT'sub.trans (Finset.filter_subset _ T), ?_, hT'deg⟩
        nlinarith
      · by_cases h2 : ((T.filter (fun f => f.2.1 = e.2.1)).card : ℝ) < d
        · let T1 := T.filter (fun f => f.2.1 ≠ e.2.1)
          let V2' := V2.erase e.2.1
          have hV2' : V2'.card + 1 = V2.card := Finset.card_erase_add_one heV.2.1
          have hk' : V1.card + V2'.card + V3.card = k := by omega
          have hmem' : ∀ f ∈ T1, f.1 ∈ V1 ∧ f.2.1 ∈ V2' ∧ f.2.2 ∈ V3 := by
            intro f hf
            obtain ⟨hfT, hne⟩ := Finset.mem_filter.mp hf
            exact ⟨(hmem f hfT).1, Finset.mem_erase.mpr ⟨hne, (hmem f hfT).2.1⟩, (hmem f hfT).2.2⟩
          obtain ⟨T', hT'sub, hT'card, hT'deg⟩ := ih V1 V2' V3 hk' T1 hmem'
          have hsplit : T.card = T1.card + (T.filter (fun f => f.2.1 = e.2.1)).card := by
            have hdisj : Disjoint T1 (T.filter (fun f => f.2.1 = e.2.1)) :=
              Finset.disjoint_filter.mpr fun _ _ hne heq => hne heq
            have hunion : T1 ∪ T.filter (fun f => f.2.1 = e.2.1) = T := by
              ext f; simp only [Finset.mem_union, T1, Finset.mem_filter]
              constructor
              · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
              · intro hf; by_cases hfe : f.2.1 = e.2.1; exact Or.inr ⟨hf, hfe⟩; exact Or.inl ⟨hf, hfe⟩
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          have hsplitR : (T.card : ℝ) = (T1.card : ℝ) + ((T.filter (fun f => f.2.1 = e.2.1)).card : ℝ) := by
            exact_mod_cast hsplit
          have hsumR : ((V1.card + V2.card + V3.card : ℕ) : ℝ) =
              ((V1.card + V2'.card + V3.card : ℕ) : ℝ) + 1 := by
            have : V1.card + V2.card + V3.card = V1.card + V2'.card + V3.card + 1 := by omega
            exact_mod_cast this
          refine ⟨T', hT'sub.trans (Finset.filter_subset _ T), ?_, hT'deg⟩
          nlinarith
        · have h3 : ((T.filter (fun f => f.2.2 = e.2.2)).card : ℝ) < d :=
            hbad (le_of_not_gt h1) (le_of_not_gt h2)
          let T1 := T.filter (fun f => f.2.2 ≠ e.2.2)
          let V3' := V3.erase e.2.2
          have hV3' : V3'.card + 1 = V3.card := Finset.card_erase_add_one heV.2.2
          have hk' : V1.card + V2.card + V3'.card = k := by omega
          have hmem' : ∀ f ∈ T1, f.1 ∈ V1 ∧ f.2.1 ∈ V2 ∧ f.2.2 ∈ V3' := by
            intro f hf
            obtain ⟨hfT, hne⟩ := Finset.mem_filter.mp hf
            exact ⟨(hmem f hfT).1, (hmem f hfT).2.1, Finset.mem_erase.mpr ⟨hne, (hmem f hfT).2.2⟩⟩
          obtain ⟨T', hT'sub, hT'card, hT'deg⟩ := ih V1 V2 V3' hk' T1 hmem'
          have hsplit : T.card = T1.card + (T.filter (fun f => f.2.2 = e.2.2)).card := by
            have hdisj : Disjoint T1 (T.filter (fun f => f.2.2 = e.2.2)) :=
              Finset.disjoint_filter.mpr fun _ _ hne heq => hne heq
            have hunion : T1 ∪ T.filter (fun f => f.2.2 = e.2.2) = T := by
              ext f; simp only [Finset.mem_union, T1, Finset.mem_filter]
              constructor
              · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
              · intro hf; by_cases hfe : f.2.2 = e.2.2; exact Or.inr ⟨hf, hfe⟩; exact Or.inl ⟨hf, hfe⟩
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          have hsplitR : (T.card : ℝ) = (T1.card : ℝ) + ((T.filter (fun f => f.2.2 = e.2.2)).card : ℝ) := by
            exact_mod_cast hsplit
          have hsumR : ((V1.card + V2.card + V3.card : ℕ) : ℝ) =
              ((V1.card + V2.card + V3'.card : ℕ) : ℝ) + 1 := by
            have : V1.card + V2.card + V3.card = V1.card + V2.card + V3'.card + 1 := by omega
            exact_mod_cast this
          refine ⟨T', hT'sub.trans (Finset.filter_subset _ T), ?_, hT'deg⟩
          nlinarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5.H1 := by
  intro η₀ hη₀ S T₁ hT₁
  let V : Finset S := Finset.univ
  have hd : 0 ≤ (η₀ / 6) * (S.card : ℝ) := by positivity
  obtain ⟨T₂, hT₂sub, hT₂card, hT₂deg⟩ :=
    prune_triples ((η₀ / 6) * (S.card : ℝ)) hd (V.card + V.card + V.card) V V V rfl T₁
      (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _⟩)
  have hVcard : V.card = S.card := by simp [V]
  have hsum : ((V.card + V.card + V.card : ℕ) : ℝ) = 3 * (S.card : ℝ) := by
    rw [hVcard]
    push_cast
    ring
  rw [hsum] at hT₂card
  refine ⟨T₂, hT₂sub, ?_, hT₂deg⟩
  linarith
