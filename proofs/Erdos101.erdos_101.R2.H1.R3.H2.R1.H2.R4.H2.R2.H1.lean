import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R2

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R2.H1
-- Credit: @trnorga

open Finset
open scoped Classical

section
variable {α : Type*} [DecidableEq α]

lemma OMA.img_lt (π : α × α × α → α) (T : Finset (α × α × α)) {e : α × α × α} (he : e ∈ T) :
    ((T.filter (fun f => π f ≠ π e)).image π).card < (T.image π).card := by
  refine card_lt_card ⟨image_subset_image (filter_subset _ _), fun h => ?_⟩
  obtain ⟨f, hf, hfe⟩ := mem_image.1 (h (mem_image_of_mem π he))
  exact (mem_filter.1 hf).2 hfe

lemma OMA.split_card (π : α × α × α → α) (T : Finset (α × α × α)) (e : α × α × α) :
    (T.card : ℝ) = ((T.filter (fun f => π f = π e)).card : ℝ) + ((T.filter (fun f => π f ≠ π e)).card : ℝ) := by
  have := card_filter_add_card_filter_not (s := T) (fun f => π f = π e)
  rw [← this]; push_cast; ring

lemma OMA.peel (c : ℝ) (hc : 0 ≤ c) : ∀ (m : ℕ) (T : Finset (α × α × α)),
    (T.image (·.1)).card + (T.image (·.2.1)).card + (T.image (·.2.2)).card = m →
    ∃ T₂ ⊆ T, (T.card : ℝ) ≤ T₂.card + c * m ∧ ∀ e ∈ T₂,
      c ≤ (T₂.filter (fun f => f.1 = e.1)).card ∧ c ≤ (T₂.filter (fun f => f.2.1 = e.2.1)).card ∧
      c ≤ (T₂.filter (fun f => f.2.2 = e.2.2)).card := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro T hm
  have hsub : ∀ (π σ : α × α × α → α) (e : α × α × α),
      ((T.filter (fun f => π f ≠ π e)).image σ).card ≤ (T.image σ).card :=
    fun π σ e => card_le_card (image_subset_image (filter_subset _ _))
  have step : ∀ (π : α × α × α → α) (e : α × α × α), e ∈ T →
      ((T.filter (fun f => π f = π e)).card : ℝ) < c →
      ((T.filter (fun f => π f ≠ π e)).image (·.1)).card +
        ((T.filter (fun f => π f ≠ π e)).image (·.2.1)).card +
        ((T.filter (fun f => π f ≠ π e)).image (·.2.2)).card < m →
      ∃ T₂ ⊆ T, (T.card : ℝ) ≤ T₂.card + c * m ∧ ∀ e ∈ T₂,
        c ≤ (T₂.filter (fun f => f.1 = e.1)).card ∧ c ≤ (T₂.filter (fun f => f.2.1 = e.2.1)).card ∧
        c ≤ (T₂.filter (fun f => f.2.2 = e.2.2)).card := by
    intro π e he hlt hm'
    set m' := ((T.filter (fun f => π f ≠ π e)).image (·.1)).card +
        ((T.filter (fun f => π f ≠ π e)).image (·.2.1)).card +
        ((T.filter (fun f => π f ≠ π e)).image (·.2.2)).card with hm'def
    obtain ⟨T₂, hT₂, hineq, hgood⟩ := ih m' hm' _ hm'def.symm
    refine ⟨T₂, hT₂.trans (filter_subset _ _), ?_, hgood⟩
    have hs := OMA.split_card π T e
    have hmR : (m' : ℝ) + 1 ≤ m := by exact_mod_cast hm'
    nlinarith [mul_le_mul_of_nonneg_left hmR hc]
  by_cases h1 : ∃ e ∈ T, ((T.filter (fun f => f.1 = e.1)).card : ℝ) < c
  · obtain ⟨e, he, hlt⟩ := h1
    refine step (·.1) e he hlt ?_
    have := OMA.img_lt (·.1) T he
    have := hsub (·.1) (·.2.1) e; have := hsub (·.1) (·.2.2) e
    omega
  by_cases h2 : ∃ e ∈ T, ((T.filter (fun f => f.2.1 = e.2.1)).card : ℝ) < c
  · obtain ⟨e, he, hlt⟩ := h2
    refine step (·.2.1) e he hlt ?_
    have := OMA.img_lt (·.2.1) T he
    have := hsub (·.2.1) (·.1) e; have := hsub (·.2.1) (·.2.2) e
    omega
  by_cases h3 : ∃ e ∈ T, ((T.filter (fun f => f.2.2 = e.2.2)).card : ℝ) < c
  · obtain ⟨e, he, hlt⟩ := h3
    refine step (·.2.2) e he hlt ?_
    have := OMA.img_lt (·.2.2) T he
    have := hsub (·.2.2) (·.1) e; have := hsub (·.2.2) (·.2.1) e
    omega
  push Not at h1 h2 h3
  refine ⟨T, subset_rfl, ?_, fun e he => ⟨h1 e he, h2 e he, h3 e he⟩⟩
  have : (0 : ℝ) ≤ c * m := mul_nonneg hc (Nat.cast_nonneg _)
  linarith
end

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R2.H1 := by
  intro η hη S T₁ hT
  have hc : (0 : ℝ) ≤ (η / 6) * S.card := by positivity
  obtain ⟨T₂, hT₂, hineq, hgood⟩ := OMA.peel ((η / 6) * S.card) hc _ T₁ rfl
  refine ⟨T₂, hT₂, ?_, hgood⟩
  have hb : ∀ π : S × S × S → S, ((T₁.image π).card : ℝ) ≤ S.card := fun π => by
    have := card_le_univ (T₁.image π)
    rw [Fintype.card_coe] at this
    exact_mod_cast this
  have h1 := hb (·.1); have h2 := hb (·.2.1); have h3 := hb (·.2.2)
  push_cast at hineq
  have hS : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  nlinarith
