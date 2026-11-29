import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R3
-- Credit: @joffewilliam
-- Keep the larger sign class, then take a subfamily maximising
-- (size) - (rho n / 8) * (number of first points + number of third points).

open Finset
open scoped Classical

namespace OMA.SignCore

/-- Pruning to a core: every surviving element has at least `c` companions under both keys. -/
lemma core {α β : Type*} [DecidableEq α] [DecidableEq β] (T : Finset α) (f g : α → β) (c : ℝ)
    (hc : 0 ≤ c) :
    ∃ U ⊆ T, (T.card : ℝ) - c * ((T.image f).card + (T.image g).card) ≤ U.card ∧
      ∀ e ∈ U, c ≤ ((U.filter fun x => f x = f e).card : ℝ) ∧
        c ≤ ((U.filter fun x => g x = g e).card : ℝ) := by
  set w : Finset α → ℝ := fun U => (U.card : ℝ) - c * ((U.image f).card + (U.image g).card) with hw
  obtain ⟨U, hU, hmax⟩ := T.powerset.exists_max_image w ⟨∅, Finset.empty_mem_powerset T⟩
  have hUT : U ⊆ T := Finset.mem_powerset.1 hU
  have key : ∀ h : α → β, (∀ V : Finset α, w V = (V.card : ℝ) - c * ((V.image f).card + (V.image g).card)) →
      (h = f ∨ h = g) → ∀ e ∈ U, c ≤ ((U.filter fun x => h x = h e).card : ℝ) := by
    intro h _ hh e he
    by_contra hlt
    rw [not_le] at hlt
    set V := U.filter (fun x => ¬ h x = h e) with hV
    have hVU : V ⊆ U := Finset.filter_subset _ _
    have hsplit : (U.filter fun x => h x = h e).card + V.card = U.card :=
      Finset.card_filter_add_card_filter_not _
    have hmono : ∀ k : α → β, (V.image k).card ≤ (U.image k).card :=
      fun k => Finset.card_le_card (Finset.image_subset_image hVU)
    have hdrop : (V.image h).card + 1 ≤ (U.image h).card := by
      have hlt' : V.image h ⊂ U.image h := by
        refine (Finset.ssubset_iff_of_subset (Finset.image_subset_image hVU)).2
          ⟨h e, Finset.mem_image_of_mem h he, ?_⟩
        intro hmem
        obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hmem
        exact (Finset.mem_filter.1 hx).2 hxe
      exact Finset.card_lt_card hlt'
    have hsum : ((V.image f).card : ℝ) + (V.image g).card + 1
        ≤ ((U.image f).card : ℝ) + (U.image g).card := by
      have : (V.image f).card + (V.image g).card + 1 ≤ (U.image f).card + (U.image g).card := by
        rcases hh with rfl | rfl
        · have := hmono g
          omega
        · have := hmono f
          omega
      exact_mod_cast this
    have hsplitR : ((U.filter fun x => h x = h e).card : ℝ) + V.card = U.card := by
      exact_mod_cast hsplit
    have hle : w V ≤ w U := hmax V (Finset.mem_powerset.2 (hVU.trans hUT))
    have hmul := mul_le_mul_of_nonneg_left hsum hc
    simp only [hw] at hle
    nlinarith
  refine ⟨U, hUT, ?_, fun e he => ⟨key f (fun _ => rfl) (Or.inl rfl) e he,
    key g (fun _ => rfl) (Or.inr rfl) e he⟩⟩
  have h1 : w T ≤ w U := hmax T (Finset.mem_powerset_self T)
  have h2 : (0 : ℝ) ≤ c * ((U.image f).card + (U.image g).card) :=
    mul_nonneg hc (by positivity)
  simp only [hw] at h1
  linarith

end OMA.SignCore

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3.H1 := by
  intro S T₀ a ρ₀ hρ hcard
  set P := T₀.filter (fun e => 0 < (a e : ℝ)) with hP
  set Q := T₀.filter (fun e => ¬ 0 < (a e : ℝ)) with hQ
  have hsplit : (P.card : ℝ) + Q.card = T₀.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := T₀) (fun e => 0 < (a e : ℝ))
  have hsign : ∃ R ⊆ T₀, ρ₀ / 2 * (S.card : ℝ) ^ 2 ≤ R.card ∧
      ((∀ e ∈ R, 0 < (a e : ℝ)) ∨ (∀ e ∈ R, (a e : ℝ) < 0)) := by
    rcases le_total (Q.card : ℝ) P.card with h | h
    · refine ⟨P, Finset.filter_subset _ _, by linarith, Or.inl fun e he => ?_⟩
      exact (Finset.mem_filter.1 he).2
    · refine ⟨Q, Finset.filter_subset _ _, by linarith, Or.inr fun e he => ?_⟩
      exact lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 he).2) (a e).ne_zero
  obtain ⟨R, hRT, hR, hRs⟩ := hsign
  have hc : (0 : ℝ) ≤ ρ₀ / 8 * S.card := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  obtain ⟨U, hUR, hUcard, hUdeg⟩ :=
    OMA.SignCore.core R (fun e => e.1) (fun e => e.2.2) (ρ₀ / 8 * S.card) hc
  refine ⟨U, hUR.trans hRT, ?_, ?_, ?_⟩
  · have himg : ∀ k : (S × S × S) → S, ((R.image k).card : ℝ) ≤ S.card := by
      intro k
      have h := Finset.card_le_univ (R.image k)
      rw [Fintype.card_coe] at h
      exact_mod_cast h
    have h1 := himg (fun e => e.1)
    have h2 := himg (fun e => e.2.2)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc
    nlinarith
  · rcases hRs with h | h
    · exact Or.inl fun e he => h e (hUR he)
    · exact Or.inr fun e he => h e (hUR he)
  · intro e he
    exact hUdeg e he
