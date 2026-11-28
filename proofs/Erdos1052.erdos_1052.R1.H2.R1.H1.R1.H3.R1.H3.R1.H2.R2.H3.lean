import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R2.H3

Induction on the depth bound `D`. If `D = 0`, no point of `P` outside `T` can step down, so
`P ⊆ T`. In general remove `T`: put `P' = P \ T` and let `T' ⊆ P'` be the points with a step
into `P ∩ T`. Every point of `P' \ T'` steps inside `P'`, every point of `P'` has rank `≥ 1`,
and choosing a step `T' → T` is injective (a point has at most one parent). So by induction,
with `rank - 1` and `D`, `|P'| ≤ D |T'| ≤ D |T|`, and `|P| ≤ |T| + |P'| ≤ (D + 1) |T|`.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R2
-- Credit: @SulkBash

namespace Erdos1052StepR2H3

open Finset

theorem layers (R : ℕ → ℕ → Prop) :
    ∀ (D : ℕ) (P T : Finset ℕ) (rank : ℕ → ℕ),
    (∀ p ∈ P, rank p ≤ D) →
    (∀ p ∈ P, p ∉ T → ∃ r ∈ P, R p r) →
    (∀ p ∈ P, ∀ r ∈ P, R p r → rank r < rank p) →
    (∀ p ∈ P, ∀ s ∈ P, ∀ r ∈ P, R p r → R s r → p = s) →
    P.card ≤ (D+1)*T.card := by
  classical
  intro D
  induction D with
  | zero =>
    intro P T rank hD hstep hrank _
    have hsub : P ⊆ T := by
      intro p hp
      by_contra hpT
      obtain ⟨r, hr, hpr⟩ := hstep p hp hpT
      have := hrank p hp r hr hpr
      have := hD p hp
      omega
    simpa using card_le_card hsub
  | succ D ih =>
    intro P T rank hD hstep hrank huniq
    set P' := P.filter (fun p => p ∉ T) with hP'
    set T' := P'.filter (fun p => ∃ r ∈ P, r ∈ T ∧ R p r) with hT'
    -- every point of `P'` has positive rank
    have hpos : ∀ p ∈ P', 1 ≤ rank p := by
      intro p hp
      obtain ⟨hpP, hpT⟩ := mem_filter.mp hp
      obtain ⟨r, hr, hpr⟩ := hstep p hpP hpT
      have := hrank p hpP r hr hpr
      omega
    have hP'sub : P' ⊆ P := filter_subset _ _
    have hind : P'.card ≤ (D+1) * T'.card := by
      apply ih P' T' (fun p => rank p - 1)
      · intro p hp
        have := hD p (hP'sub hp)
        omega
      · intro p hp hpT'
        obtain ⟨hpP, hpT⟩ := mem_filter.mp hp
        obtain ⟨r, hr, hpr⟩ := hstep p hpP hpT
        refine ⟨r, mem_filter.mpr ⟨hr, fun hrT => hpT' ?_⟩, hpr⟩
        exact mem_filter.mpr ⟨hp, r, hr, hrT, hpr⟩
      · intro p hp r hr hpr
        have h1 := hrank p (hP'sub hp) r (hP'sub hr) hpr
        have h2 := hpos r hr
        omega
      · intro p hp s hs r hr hpr hsr
        exact huniq p (hP'sub hp) s (hP'sub hs) r (hP'sub hr) hpr hsr
    -- choosing a step into `T` is injective on `T'`
    have hT'card : T'.card ≤ T.card := by
      have hex : ∀ p ∈ T', ∃ r ∈ P, r ∈ T ∧ R p r := fun p hp => (mem_filter.mp hp).2
      let f : ℕ → ℕ := fun p => if h : ∃ r ∈ P, r ∈ T ∧ R p r then h.choose else 0
      have hf : ∀ p ∈ T', f p ∈ P ∧ f p ∈ T ∧ R p (f p) := by
        intro p hp
        have h := hex p hp
        simp only [f, dif_pos h]
        exact ⟨h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2⟩
      apply card_le_card_of_injOn f
      · intro p hp; exact (hf p hp).2.1
      · intro p hp s hs hps
        have hp' : p ∈ T' := hp
        have hs' : s ∈ T' := hs
        obtain ⟨h1, -, h3⟩ := hf p hp'
        obtain ⟨-, -, h6⟩ := hf s hs'
        rw [hps] at h3
        exact huniq p (hP'sub (filter_subset _ _ hp')) s (hP'sub (filter_subset _ _ hs'))
          (f s) (hps ▸ h1) h3 h6
    -- split `P` into `P ∩ T` and `P'`
    have hsplit : P.card = (P.filter (fun p => p ∈ T)).card + P'.card :=
      (card_filter_add_card_filter_not (fun p => p ∈ T)).symm
    have hPT : (P.filter (fun p => p ∈ T)).card ≤ T.card := by
      apply card_le_card
      intro p hp
      exact (mem_filter.mp hp).2
    calc P.card = (P.filter (fun p => p ∈ T)).card + P'.card := hsplit
      _ ≤ T.card + (D+1) * T.card := by
          have := Nat.mul_le_mul_left (D+1) hT'card
          omega
      _ = (D + 1 + 1) * T.card := by ring

end Erdos1052StepR2H3

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2.H3 := by
  intro P T R rank D hD hstep hrank huniq
  exact Erdos1052StepR2H3.layers R D P T rank hD hstep hrank huniq
