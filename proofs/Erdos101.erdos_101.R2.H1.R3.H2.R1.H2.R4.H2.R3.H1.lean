import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R3

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R3
-- Credit: @joffewilliam
-- Take a subfamily maximising the number of triples minus a charge for every point in use. The
-- barycentric weights are nonzero, so the third point shares no first coordinate with the others.

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R3.H1 := by
  intro η₀ hη S T₁ _ hT hx a b d hrel
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (η₀ / 6) * (S.card : ℝ) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  obtain ⟨T₂, hT₂, hmax⟩ := T₁.powerset.exists_max_image
    (fun T => (T.card : ℝ) - c * (((T.image (fun f => f.1)).card : ℝ)
      + ((T.image (fun f => f.2.1)).card : ℝ) + ((T.image (fun f => f.2.2)).card : ℝ)))
    ⟨T₁, Finset.mem_powerset_self _⟩
  have hsub : T₂ ⊆ T₁ := Finset.mem_powerset.1 hT₂
  have himg : ∀ g : S × S × S → S, ((T₁.image g).card : ℝ) ≤ (S.card : ℝ) := by
    intro g
    have h := Finset.card_le_univ (T₁.image g)
    rw [Fintype.card_coe] at h
    exact_mod_cast h
  have hbig : η₀ / 2 * (S.card : ℝ) ^ 2 ≤ (T₂.card : ℝ) - c *
      (((T₂.image (fun f => f.1)).card : ℝ) + ((T₂.image (fun f => f.2.1)).card : ℝ)
        + ((T₂.image (fun f => f.2.2)).card : ℝ)) := by
    refine le_trans ?_ (hmax T₁ (Finset.mem_powerset_self _))
    have h : c * (((T₁.image (fun f => f.1)).card : ℝ) + ((T₁.image (fun f => f.2.1)).card : ℝ)
        + ((T₁.image (fun f => f.2.2)).card : ℝ)) ≤ c * (3 * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_left (by
        linarith [himg (fun f => f.1), himg (fun f => f.2.1), himg (fun f => f.2.2)]) hc0
    have e : c * (3 * (S.card : ℝ)) = η₀ / 2 * (S.card : ℝ) ^ 2 := by
      rw [hc]
      ring
    show η₀ / 2 * (S.card : ℝ) ^ 2 ≤ (T₁.card : ℝ) - c *
      (((T₁.image (fun f => f.1)).card : ℝ) + ((T₁.image (fun f => f.2.1)).card : ℝ)
        + ((T₁.image (fun f => f.2.2)).card : ℝ))
    linarith
  have le : ∀ (p : S × S × S → Prop) [DecidablePred p] (g : S × S × S → S),
      (((T₂.filter p).image g).card : ℝ) ≤ ((T₂.image g).card : ℝ) := by
    intro p _ g
    exact_mod_cast Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  have hdeg : ∀ e ∈ T₂,
      c ≤ ((T₂.filter (fun f => f.1 = e.1)).card : ℝ)
      ∧ c ≤ ((T₂.filter (fun f => f.2.1 = e.2.1)).card : ℝ)
      ∧ c ≤ ((T₂.filter (fun f => f.2.2 = e.2.2)).card : ℝ) := by
    intro e he
    have drop : ∀ g : S × S × S → S,
        (((T₂.filter (fun f => ¬ g f = g e)).image g).card : ℝ) + 1
          ≤ ((T₂.image g).card : ℝ) := by
      intro g
      have h : ((T₂.filter (fun f => ¬ g f = g e)).image g).card < (T₂.image g).card := by
        refine Finset.card_lt_card
          ⟨Finset.image_subset_image (Finset.filter_subset _ _), fun hs => ?_⟩
        obtain ⟨f, hf, hfe⟩ :=
          Finset.mem_image.1 (hs (Finset.mem_image.2 ⟨e, he, rfl⟩))
        exact (Finset.mem_filter.1 hf).2 hfe
      exact_mod_cast h
    have key : ∀ g : S × S × S → S,
        (((T₂.filter (fun f => ¬ g f = g e)).image (fun f => f.1)).card : ℝ)
          + (((T₂.filter (fun f => ¬ g f = g e)).image (fun f => f.2.1)).card : ℝ)
          + (((T₂.filter (fun f => ¬ g f = g e)).image (fun f => f.2.2)).card : ℝ) + 1
          ≤ ((T₂.image (fun f => f.1)).card : ℝ) + ((T₂.image (fun f => f.2.1)).card : ℝ)
            + ((T₂.image (fun f => f.2.2)).card : ℝ) →
        c ≤ ((T₂.filter (fun f => g f = g e)).card : ℝ) := by
      intro g hsum
      have hm := hmax (T₂.filter (fun f => ¬ g f = g e))
        (Finset.mem_powerset.2 ((Finset.filter_subset _ _).trans hsub))
      try dsimp only at hm
      have hsplit : ((T₂.filter (fun f => g f = g e)).card : ℝ)
          + ((T₂.filter (fun f => ¬ g f = g e)).card : ℝ) = (T₂.card : ℝ) := by
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := T₂) (fun f => g f = g e)
      have h := mul_le_mul_of_nonneg_left hsum hc0
      rw [mul_add, mul_one] at h
      linarith
    refine ⟨?_, ?_, ?_⟩
    · refine key (fun f => f.1) ?_
      have p := drop (fun f => f.1)
      have q := le (fun f => ¬ f.1 = e.1) (fun f => f.2.1)
      have r := le (fun f => ¬ f.1 = e.1) (fun f => f.2.2)
      try dsimp only at p q r ⊢
      linarith
    · refine key (fun f => f.2.1) ?_
      have p := drop (fun f => f.2.1)
      have q := le (fun f => ¬ f.2.1 = e.2.1) (fun f => f.1)
      have r := le (fun f => ¬ f.2.1 = e.2.1) (fun f => f.2.2)
      try dsimp only at p q r ⊢
      linarith
    · refine key (fun f => f.2.2) ?_
      have p := drop (fun f => f.2.2)
      have q := le (fun f => ¬ f.2.2 = e.2.2) (fun f => f.1)
      have r := le (fun f => ¬ f.2.2 = e.2.2) (fun f => f.2.1)
      try dsimp only at p q r ⊢
      linarith
  have hfirst : ∀ e ∈ T₂, (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0
      ∧ (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 := by
    intro e he
    obtain ⟨hsum, hpt, _⟩ := hrel e (hsub he)
    have hne := hx e (hsub he)
    have h0 : (a e.1 e.2.2 : ℝ) * (e.1 : ℝ²) 0 + (b e.2.1 e.2.2 : ℝ) * (e.2.1 : ℝ²) 0
        = (e.2.2 : ℝ²) 0 := by
      have h := congrArg (fun v : ℝ² => v 0) hpt
      simpa using h
    have ha : (a e.1 e.2.2 : ℝ) ≠ 0 := Units.ne_zero _
    have hb : (b e.2.1 e.2.2 : ℝ) ≠ 0 := Units.ne_zero _
    constructor
    · intro h
      have m : (b e.2.1 e.2.2 : ℝ) * ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) = 0 := by
        linear_combination h0 - (e.1 : ℝ²) 0 * hsum - h
      rcases mul_eq_zero.1 m with k | k
      · exact hb k
      · exact hne (sub_eq_zero.1 k).symm
    · intro h
      have m : (a e.1 e.2.2 : ℝ) * ((e.1 : ℝ²) 0 - (e.2.1 : ℝ²) 0) = 0 := by
        linear_combination h0 - (e.2.1 : ℝ²) 0 * hsum - h
      rcases mul_eq_zero.1 m with k | k
      · exact ha k
      · exact hne (sub_eq_zero.1 k)
  refine ⟨T₂, hsub, T₂.image (fun f => f.1), T₂.image (fun f => f.2.1),
    T₂.image (fun f => f.2.2), ?_, ?_, ?_, ?_, ?_, hfirst⟩
  · exact hbig.trans (sub_le_self _ (mul_nonneg hc0
      (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))))
  · intro e he
    exact ⟨Finset.mem_image.2 ⟨e, he, rfl⟩, Finset.mem_image.2 ⟨e, he, rfl⟩,
      Finset.mem_image.2 ⟨e, he, rfl⟩⟩
  · intro x hxm
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hxm
    rw [← hc]
    exact (hdeg e he).1
  · intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
    rw [← hc]
    exact (hdeg e he).2.1
  · intro z hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz
    rw [← hc]
    exact (hdeg e he).2.2
