import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R3

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R3.H4.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R3.H4.R3
-- Credit: @rossallandahl
-- H2 := ∀ η₀ : ℝ, 0 < η₀ → η₀ < 1 → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,     ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →     ∀ T₀ : Finset (S × S × S), ExplicitDisjoint T₀ → η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →       S.card ^ 2 < 2 * T₀.card →       (∃ x₀ : S, S.card < 2 * (T₀.filter (fun e => e.1 = x₀)).card) →       (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →       (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧         line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →     ∀ a b d : S → S → ℝˣ,       (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧         (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧         d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →       (∀ e ∈ T₀, a e.1 e.2.2 * d e.1 e.2.1 / b e.2.1 e.2.2 = 1) →       (∀ e ∈ T₀,         (1 : ℝ) + (d e.1 e.2.1 : ℝ) ≠ 0 ∧         (a e.1 e.2.2 : ℝ) * (1 + (d e.1 e.2.1 : ℝ)) = 1 ∧         (e.2.2 : ℝ²) - (e.1 : ℝ²) = (b e.2.1 e.2.2 : ℝ) • ((e.2.1 : ℝ²) - (e.1 : ℝ²))) →       (∀ x : S, (T₀.filter (fun e => e.1 = x)).card ≤ S.card) →       η₀ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 →       (∃ y₀ : S,         η₀ * S.card ≤ (T₀.filter (fun e => e.2.1 = y₀)).card ∧         ((T₀.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =           (T₀.filter (fun e => e.2.1 = y₀)).card) →       ∃ T : Finset (S × S × S), T ⊆ T₀ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧         ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →           (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K

-- The hypotheses are contradictory. The map e => line through e.1 and e.2.1 is injective on T0 and
-- e.1 differs from e.2.1, so e => (e.1, e.2.1) and e => (e.2.1, e.1) are injective on T0 with disjoint
-- images inside S x S. Hence 2 * T0.card <= S.card ^ 2, against S.card ^ 2 < 2 * T0.card.
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R3.H2 := by
  classical
  intro η₀ _ _
  refine ⟨0, 1, one_pos, 0, ?_⟩
  intro S _ _ T₀ _ _ hgt _ hinj hne
  exfalso
  have hf : Set.InjOn (fun e : S × S × S => (e.1, e.2.1)) (T₀ : Set (S × S × S)) := by
    intro e he e' he' h
    simp only [Prod.mk.injEq] at h
    apply hinj he he'
    dsimp only
    rw [h.1, h.2]
  have hg : Set.InjOn (fun e : S × S × S => (e.2.1, e.1)) (T₀ : Set (S × S × S)) := by
    intro e he e' he' h
    simp only [Prod.mk.injEq] at h
    apply hinj he he'
    dsimp only
    rw [h.1, h.2]
  have hdisj : Disjoint (T₀.image (fun e : S × S × S => (e.1, e.2.1)))
      (T₀.image (fun e : S × S × S => (e.2.1, e.1))) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨e', he', h⟩ := Finset.mem_image.mp hq
    simp only [Prod.mk.injEq] at h
    have hee : e' = e := by
      apply hinj (Finset.mem_coe.mpr he') (Finset.mem_coe.mpr he)
      dsimp only
      rw [← h.1, ← h.2, Set.pair_comm]
    subst hee
    exact (hne e' he').1 h.2
  have hcard : (T₀.image (fun e : S × S × S => (e.1, e.2.1)) ∪
      T₀.image (fun e : S × S × S => (e.2.1, e.1))).card ≤ (Finset.univ : Finset (S × S)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hf,
    Finset.card_image_of_injOn hg, Finset.card_univ, Fintype.card_prod, Fintype.card_coe] at hcard
  have hsq : S.card ^ 2 = S.card * S.card := sq _
  omega
