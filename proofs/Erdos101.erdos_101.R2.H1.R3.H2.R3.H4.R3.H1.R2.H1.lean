import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R3_H1_R2
import Mathlib

/-!
Step Erdos101.erdos_101.R2.H1.R3.H2.R3.H4.R3.H1.R2.H1: rainbow colouring and minimum-degree core.

* `exists_colouring`: averaging over all colourings `α → Fin 3`. For a triple with distinct
  entries, recolouring its three entries maps every colouring to a good one with fibres of size
  at most 27, so some colouring is good for at least `|F| / 27` triples.
* `prune`: among the subsets `U` of the coloured family take one maximising
  `|U| - w * (number of (vertex, slot) pairs used by U)`. If some used pair had fewer than `w`
  triples, deleting them would increase this quantity. The three slots use disjoint colour
  classes, so at most `|S|` pairs are used and at most `w * |S|` triples are lost.
* With `w = (η₁ / 54) * |S|` this leaves `(η₁ / 27 - η₁ / 54) * |S| ^ 2` triples.
-/

namespace OMA101
open Finset

/-- Some 3-colouring makes at least a 27th of the triples rainbow in the prescribed order. -/
theorem exists_colouring {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (α × α × α))
    (hF : ∀ e ∈ F, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) :
    ∃ c : α → Fin 3,
      F.card ≤ 27 * (F.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card := by
  classical
  have key : ∀ e ∈ F, (univ : Finset (α → Fin 3)).card ≤
      27 * ((univ : Finset (α → Fin 3)).filter
        (fun c => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := hF e he
    apply Finset.card_le_mul_card_image_of_maps_to
      (f := fun c : α → Fin 3 =>
        Function.update (Function.update (Function.update c e.1 0) e.2.1 1) e.2.2 2)
    · intro c _
      rw [mem_filter]
      refine ⟨mem_univ _, ?_, ?_, ?_⟩
      · simp [h1, h2]
      · simp [h3]
      · simp
    · intro g _
      calc _ ≤ ((univ : Finset (Fin 3 × Fin 3 × Fin 3)).image (fun t =>
              Function.update (Function.update (Function.update g e.1 t.1) e.2.1 t.2.1)
                e.2.2 t.2.2)).card := by
            apply card_le_card
            intro c hc
            rw [mem_filter] at hc
            rw [mem_image]
            refine ⟨(c e.1, c e.2.1, c e.2.2), mem_univ _, ?_⟩
            rw [← hc.2]
            funext w
            simp only [Function.update_apply]
            split_ifs <;> simp_all
        _ ≤ (univ : Finset (Fin 3 × Fin 3 × Fin 3)).card := card_image_le
        _ = 27 := by simp
  by_contra hcon
  push Not at hcon
  have h1 : ∑ c : α → Fin 3,
      27 * (F.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card
      < ∑ _c : α → Fin 3, F.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hcon c)
  have h2 : ∑ c : α → Fin 3,
      27 * (F.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card
      = ∑ e ∈ F, 27 * ((univ : Finset (α → Fin 3)).filter
        (fun c => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card := by
    simp only [Finset.card_filter, Finset.mul_sum]
    exact Finset.sum_comm
  have h3 : ∑ _e ∈ F, (univ : Finset (α → Fin 3)).card ≤ ∑ e ∈ F, 27 *
      ((univ : Finset (α → Fin 3)).filter
        (fun c => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card :=
    Finset.sum_le_sum key
  rw [h2] at h1
  simp only [Finset.sum_const, smul_eq_mul] at h1 h3
  have := lt_of_le_of_lt h3 h1
  rw [mul_comm] at this
  exact lt_irrefl _ this

theorem drop_aux {β γ : Type*} [DecidableEq β] [DecidableEq γ] (U : Finset β) (π : β → γ) (x : γ)
    (hx : x ∈ U.image π) :
    ((U.filter (fun f => π f ≠ x)).image π).card + 1 ≤ (U.image π).card := by
  have hsub : (U.filter (fun f => π f ≠ x)).image π ⊆ (U.image π).erase x := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hy
    rw [mem_filter] at hf
    exact mem_erase.mpr ⟨hf.2, mem_image_of_mem _ hf.1⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem hx] at h1
  have h2 : 0 < (U.image π).card := card_pos.mpr ⟨x, hx⟩
  omega

theorem keep_aux {β γ : Type*} [DecidableEq β] [DecidableEq γ] (U : Finset β) (π : β → γ)
    (p : β → Prop) [DecidablePred p] :
    ((U.filter p).image π).card ≤ (U.image π).card :=
  card_le_card (image_subset_image (filter_subset _ _))

/-- Deleting triples through light (vertex, slot) pairs. -/
theorem prune {α : Type*} [DecidableEq α] (F : Finset (α × α × α)) (w : ℝ) (hw : 0 ≤ w) :
    ∃ U ⊆ F, (F.card : ℝ) - w * (((F.image (fun f => f.1)).card : ℝ) +
        ((F.image (fun f => f.2.1)).card : ℝ) + ((F.image (fun f => f.2.2)).card : ℝ)) ≤ U.card ∧
      ∀ e ∈ U, w ≤ ((U.filter (fun f => f.1 = e.1)).card : ℝ) ∧
        w ≤ ((U.filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
        w ≤ ((U.filter (fun f => f.2.2 = e.2.2)).card : ℝ) := by
  classical
  let Φ : Finset (α × α × α) → ℝ := fun U => (U.card : ℝ) - w *
    (((U.image (fun f => f.1)).card : ℝ) + ((U.image (fun f => f.2.1)).card : ℝ) +
      ((U.image (fun f => f.2.2)).card : ℝ))
  obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image F.powerset Φ ⟨F, mem_powerset.mpr subset_rfl⟩
  have hUF := mem_powerset.mp hU
  refine ⟨U, hUF, ?_, ?_⟩
  · have h := hmax F (mem_powerset.mpr subset_rfl)
    have hnn : 0 ≤ w * (((U.image (fun f => f.1)).card : ℝ) +
        ((U.image (fun f => f.2.1)).card : ℝ) + ((U.image (fun f => f.2.2)).card : ℝ)) := by
      positivity
    simp only [Φ] at h
    linarith
  · intro e he
    have step : ∀ (π : α × α × α → α), 
        (((U.filter (fun f => π f ≠ π e)).image π).card : ℝ) + 1 ≤ ((U.image π).card : ℝ) := by
      intro π
      exact_mod_cast drop_aux U π (π e) (mem_image_of_mem _ he)
    have keep : ∀ (π ρ : α × α × α → α),
        (((U.filter (fun f => π f ≠ π e)).image ρ).card : ℝ) ≤ ((U.image ρ).card : ℝ) := by
      intro π ρ
      exact_mod_cast keep_aux U ρ _
    have split : ∀ (π : α × α × α → α),
        ((U.filter (fun f => π f = π e)).card : ℝ) + ((U.filter (fun f => π f ≠ π e)).card : ℝ)
          = (U.card : ℝ) := by
      intro π
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := U) (fun f => π f = π e)
    have sub : ∀ (π : α × α × α → α), U.filter (fun f => π f ≠ π e) ∈ F.powerset := fun π =>
      mem_powerset.mpr ((filter_subset _ _).trans hUF)
    refine ⟨?_, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have h := hmax _ (sub (fun f => f.1))
      have s1 := step (fun f => f.1)
      have k2 := keep (fun f => f.1) (fun f => f.2.1)
      have k3 := keep (fun f => f.1) (fun f => f.2.2)
      have sp := split (fun f => f.1)
      simp only [Φ] at h
      nlinarith [mul_le_mul_of_nonneg_left s1 hw, mul_le_mul_of_nonneg_left k2 hw,
        mul_le_mul_of_nonneg_left k3 hw]
    · by_contra hlt
      push Not at hlt
      have h := hmax _ (sub (fun f => f.2.1))
      have s1 := step (fun f => f.2.1)
      have k2 := keep (fun f => f.2.1) (fun f => f.1)
      have k3 := keep (fun f => f.2.1) (fun f => f.2.2)
      have sp := split (fun f => f.2.1)
      simp only [Φ] at h
      nlinarith [mul_le_mul_of_nonneg_left s1 hw, mul_le_mul_of_nonneg_left k2 hw,
        mul_le_mul_of_nonneg_left k3 hw]
    · by_contra hlt
      push Not at hlt
      have h := hmax _ (sub (fun f => f.2.2))
      have s1 := step (fun f => f.2.2)
      have k2 := keep (fun f => f.2.2) (fun f => f.1)
      have k3 := keep (fun f => f.2.2) (fun f => f.2.1)
      have sp := split (fun f => f.2.2)
      simp only [Φ] at h
      nlinarith [mul_le_mul_of_nonneg_left s1 hw, mul_le_mul_of_nonneg_left k2 hw,
        mul_le_mul_of_nonneg_left k3 hw]

theorem key {α : Type*} [Fintype α] [DecidableEq α] (η : ℝ) (hη : 0 < η)
    (F : Finset (α × α × α)) (hcard : η * (Fintype.card α : ℝ) ^ 2 ≤ (F.card : ℝ))
    (hF : ∀ e ∈ F, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) :
    ∃ U ⊆ F, (η / 54) * (Fintype.card α : ℝ) ^ 2 ≤ (U.card : ℝ) ∧
      (∃ c : α → Fin 3, ∀ e ∈ U, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
      (∀ e ∈ U,
        (η / 54) * (Fintype.card α : ℝ) ≤ ((U.filter (fun f => f.1 = e.1)).card : ℝ) ∧
        (η / 54) * (Fintype.card α : ℝ) ≤ ((U.filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
        (η / 54) * (Fintype.card α : ℝ) ≤ ((U.filter (fun f => f.2.2 = e.2.2)).card : ℝ)) := by
  classical
  obtain ⟨c, hc⟩ := exists_colouring F hF
  set F₁ := F.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) with hF₁
  have hn : (0 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ (η / 54) * (Fintype.card α : ℝ) := by positivity
  obtain ⟨U, hUF, hUcard, hdeg⟩ := prune F₁ ((η / 54) * (Fintype.card α : ℝ)) hw
  -- the three projections of `F₁` live in the three colour classes
  have himg : (F₁.image (fun f => f.1)).card + (F₁.image (fun f => f.2.1)).card +
      (F₁.image (fun f => f.2.2)).card ≤ Fintype.card α := by
    have a0 : (F₁.image (fun f => f.1)).card ≤ ((univ : Finset α).filter (fun x => c x = 0)).card := by
      apply card_le_card
      intro x hx
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.1⟩
    have a1 : (F₁.image (fun f => f.2.1)).card ≤ ((univ : Finset α).filter (fun x => c x = 1)).card := by
      apply card_le_card
      intro x hx
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.2.1⟩
    have a2 : (F₁.image (fun f => f.2.2)).card ≤ ((univ : Finset α).filter (fun x => c x = 2)).card := by
      apply card_le_card
      intro x hx
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.2.2⟩
    have tot := Finset.card_eq_sum_card_fiberwise (f := c) (s := (univ : Finset α))
      (t := (univ : Finset (Fin 3))) (fun x _ => mem_univ _)
    rw [Fin.sum_univ_three, Finset.card_univ] at tot
    omega
  have himg' : ((F₁.image (fun f => f.1)).card : ℝ) + ((F₁.image (fun f => f.2.1)).card : ℝ) +
      ((F₁.image (fun f => f.2.2)).card : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast himg
  have hc' : (F.card : ℝ) ≤ 27 * (F₁.card : ℝ) := by exact_mod_cast hc
  refine ⟨U, hUF.trans (filter_subset _ _), ?_, ⟨c, fun e he => (mem_filter.mp (hUF he)).2⟩, hdeg⟩
  nlinarith [mul_le_mul_of_nonneg_left himg' hw]

end OMA101

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R3_H1_R2.H1 := by
  classical
  intro η hη S F hcard hF
  have h := OMA101.key (α := S) η hη F (by rw [Fintype.card_coe]; exact hcard) hF
  rw [Fintype.card_coe] at h
  obtain ⟨U, hU, h1, h2, h3⟩ := h
  exact ⟨U, hU, h1, h2, fun e he => by convert h3 e he⟩
