import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5
-- Credit: @k-sandhu

lemma image_filter_ne_card_add_one_le {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (T : Finset β) (π : β → γ) {e : β} (he : e ∈ T) :
    ((T.filter (fun f => π f ≠ π e)).image π).card + 1 ≤ (T.image π).card := by
  have hsub : (T.filter (fun f => π f ≠ π e)).image π ⊆ (T.image π).erase (π e) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨f, hf, rfl⟩
    rcases Finset.mem_filter.mp hf with ⟨hfT, hne⟩
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem π hfT⟩
  have hmem : π e ∈ T.image π := Finset.mem_image_of_mem π he
  have hle : ((T.filter (fun f => π f ≠ π e)).image π).card ≤ ((T.image π).erase (π e)).card :=
    Finset.card_le_card hsub
  have herase : ((T.image π).erase (π e)).card + 1 = (T.image π).card :=
    Finset.card_erase_add_one hmem
  omega

lemma filter_eq_add_filter_ne_card {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (T : Finset β) (π : β → γ) (e : β) :
    (T.filter (fun f => π f = π e)).card + (T.filter (fun f => π f ≠ π e)).card = T.card := by
  have hdisj : Disjoint (T.filter (fun f => π f = π e)) (T.filter (fun f => π f ≠ π e)) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    exact (Finset.mem_filter.mp hf2).2 (Finset.mem_filter.mp hf1).2
  have hunion : T.filter (fun f => π f = π e) ∪ T.filter (fun f => π f ≠ π e) = T := by
    ext f
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : π f = π e <;> simp [h]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma trim_triples {α : Type*} [DecidableEq α] [Fintype α]
    (η₀ : ℝ) (hη : 0 < η₀) (T₁ : Finset (α × α × α))
    (hT₁ : η₀ * (Fintype.card α : ℝ) ^ 2 ≤ T₁.card) :
    ∃ T₂ ⊆ T₁, (η₀ / 2) * (Fintype.card α : ℝ) ^ 2 ≤ T₂.card ∧
      ∀ e ∈ T₂,
        (η₀ / 6) * (Fintype.card α : ℝ) ≤ (T₂.filter (fun f => f.1 = e.1)).card ∧
        (η₀ / 6) * (Fintype.card α : ℝ) ≤ (T₂.filter (fun f => f.2.1 = e.2.1)).card ∧
        (η₀ / 6) * (Fintype.card α : ℝ) ≤ (T₂.filter (fun f => f.2.2 = e.2.2)).card := by
  let N : ℝ := (Fintype.card α : ℝ)
  have hT₁' : η₀ * N ^ 2 ≤ (T₁.card : ℝ) := hT₁
  let c : ℝ := (η₀ / 6) * N
  have hc : 0 ≤ c := by
    dsimp only [c, N]
    positivity
  let ψ : Finset (α × α × α) → ℝ := fun T =>
    (T.card : ℝ) - c *
      (((T.image (fun f => f.1)).card : ℝ) +
       ((T.image (fun f => f.2.1)).card : ℝ) +
       ((T.image (fun f => f.2.2)).card : ℝ))
  obtain ⟨T₂, hT₂_mem, hmax⟩ :=
    Finset.exists_max_image T₁.powerset ψ ⟨T₁, Finset.mem_powerset.mpr Finset.Subset.rfl⟩
  have hT₂_sub : T₂ ⊆ T₁ := Finset.mem_powerset.mp hT₂_mem
  have hψ1 : (η₀ / 2) * N ^ 2 ≤ ψ T₁ := by
    have h1 : ((T₁.image (fun f => f.1)).card : ℝ) ≤ N :=
      Nat.cast_le.mpr (Finset.card_le_univ _)
    have h2 : ((T₁.image (fun f => f.2.1)).card : ℝ) ≤ N :=
      Nat.cast_le.mpr (Finset.card_le_univ _)
    have h3 : ((T₁.image (fun f => f.2.2)).card : ℝ) ≤ N :=
      Nat.cast_le.mpr (Finset.card_le_univ _)
    have hsum : ((T₁.image (fun f => f.1)).card : ℝ) +
        ((T₁.image (fun f => f.2.1)).card : ℝ) +
        ((T₁.image (fun f => f.2.2)).card : ℝ) ≤ 3 * N := by linarith
    have hmul : c * (((T₁.image (fun f => f.1)).card : ℝ) +
        ((T₁.image (fun f => f.2.1)).card : ℝ) +
        ((T₁.image (fun f => f.2.2)).card : ℝ)) ≤ c * (3 * N) :=
      mul_le_mul_of_nonneg_left hsum hc
    have hring : c * (3 * N) = (η₀ / 2) * N ^ 2 := by
      dsimp only [c]
      ring
    dsimp only [ψ]
    linarith
  have hψ12 : ψ T₁ ≤ ψ T₂ := hmax T₁ (Finset.mem_powerset.mpr Finset.Subset.rfl)
  have hψ2 : ψ T₂ ≤ (T₂.card : ℝ) := by
    have hnonneg : 0 ≤ c *
        (((T₂.image (fun f => f.1)).card : ℝ) +
         ((T₂.image (fun f => f.2.1)).card : ℝ) +
         ((T₂.image (fun f => f.2.2)).card : ℝ)) := by positivity
    dsimp only [ψ]
    linarith
  have hT₂_card : (η₀ / 2) * N ^ 2 ≤ (T₂.card : ℝ) := by linarith
  refine ⟨T₂, hT₂_sub, hT₂_card, fun e he => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · let T' := T₂.filter (fun f => f.1 ≠ e.1)
    have hT'_sub : T' ⊆ T₂ := Finset.filter_subset _ _
    have hψ_le : ψ T' ≤ ψ T₂ := hmax T' (Finset.mem_powerset.mpr (hT'_sub.trans hT₂_sub))
    have hsplit : ((T₂.filter (fun f => f.1 = e.1)).card : ℝ) + (T'.card : ℝ) = (T₂.card : ℝ) := by
      exact_mod_cast filter_eq_add_filter_ne_card T₂ (fun f => f.1) e
    have himg1 : ((T'.image (fun f => f.1)).card : ℝ) + 1 ≤ ((T₂.image (fun f => f.1)).card : ℝ) := by
      exact_mod_cast image_filter_ne_card_add_one_le T₂ (fun f => f.1) he
    have himg2 : ((T'.image (fun f => f.2.1)).card : ℝ) ≤ ((T₂.image (fun f => f.2.1)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hT'_sub))
    have himg3 : ((T'.image (fun f => f.2.2)).card : ℝ) ≤ ((T₂.image (fun f => f.2.2)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hT'_sub))
    have hsum : (((T'.image (fun f => f.1)).card : ℝ) +
        ((T'.image (fun f => f.2.1)).card : ℝ) +
        ((T'.image (fun f => f.2.2)).card : ℝ)) + 1 ≤
        ((T₂.image (fun f => f.1)).card : ℝ) +
        ((T₂.image (fun f => f.2.1)).card : ℝ) +
        ((T₂.image (fun f => f.2.2)).card : ℝ) := by linarith
    have hmul : c * ((((T'.image (fun f => f.1)).card : ℝ) +
        ((T'.image (fun f => f.2.1)).card : ℝ) +
        ((T'.image (fun f => f.2.2)).card : ℝ)) + 1) ≤
        c * (((T₂.image (fun f => f.1)).card : ℝ) +
        ((T₂.image (fun f => f.2.1)).card : ℝ) +
        ((T₂.image (fun f => f.2.2)).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum hc
    rw [mul_add, mul_one] at hmul
    dsimp only [ψ] at hψ_le
    change c ≤ _
    linarith
  · let T' := T₂.filter (fun f => f.2.1 ≠ e.2.1)
    have hT'_sub : T' ⊆ T₂ := Finset.filter_subset _ _
    have hψ_le : ψ T' ≤ ψ T₂ := hmax T' (Finset.mem_powerset.mpr (hT'_sub.trans hT₂_sub))
    have hsplit : ((T₂.filter (fun f => f.2.1 = e.2.1)).card : ℝ) + (T'.card : ℝ) = (T₂.card : ℝ) := by
      exact_mod_cast filter_eq_add_filter_ne_card T₂ (fun f => f.2.1) e
    have himg1 : ((T'.image (fun f => f.1)).card : ℝ) ≤ ((T₂.image (fun f => f.1)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hT'_sub))
    have himg2 : ((T'.image (fun f => f.2.1)).card : ℝ) + 1 ≤ ((T₂.image (fun f => f.2.1)).card : ℝ) := by
      exact_mod_cast image_filter_ne_card_add_one_le T₂ (fun f => f.2.1) he
    have himg3 : ((T'.image (fun f => f.2.2)).card : ℝ) ≤ ((T₂.image (fun f => f.2.2)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hT'_sub))
    have hsum : (((T'.image (fun f => f.1)).card : ℝ) +
        ((T'.image (fun f => f.2.1)).card : ℝ) +
        ((T'.image (fun f => f.2.2)).card : ℝ)) + 1 ≤
        ((T₂.image (fun f => f.1)).card : ℝ) +
        ((T₂.image (fun f => f.2.1)).card : ℝ) +
        ((T₂.image (fun f => f.2.2)).card : ℝ) := by linarith
    have hmul : c * ((((T'.image (fun f => f.1)).card : ℝ) +
        ((T'.image (fun f => f.2.1)).card : ℝ) +
        ((T'.image (fun f => f.2.2)).card : ℝ)) + 1) ≤
        c * (((T₂.image (fun f => f.1)).card : ℝ) +
        ((T₂.image (fun f => f.2.1)).card : ℝ) +
        ((T₂.image (fun f => f.2.2)).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum hc
    rw [mul_add, mul_one] at hmul
    dsimp only [ψ] at hψ_le
    change c ≤ _
    linarith
  · let T' := T₂.filter (fun f => f.2.2 ≠ e.2.2)
    have hT'_sub : T' ⊆ T₂ := Finset.filter_subset _ _
    have hψ_le : ψ T' ≤ ψ T₂ := hmax T' (Finset.mem_powerset.mpr (hT'_sub.trans hT₂_sub))
    have hsplit : ((T₂.filter (fun f => f.2.2 = e.2.2)).card : ℝ) + (T'.card : ℝ) = (T₂.card : ℝ) := by
      exact_mod_cast filter_eq_add_filter_ne_card T₂ (fun f => f.2.2) e
    have himg1 : ((T'.image (fun f => f.1)).card : ℝ) ≤ ((T₂.image (fun f => f.1)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hT'_sub))
    have himg2 : ((T'.image (fun f => f.2.1)).card : ℝ) ≤ ((T₂.image (fun f => f.2.1)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hT'_sub))
    have himg3 : ((T'.image (fun f => f.2.2)).card : ℝ) + 1 ≤ ((T₂.image (fun f => f.2.2)).card : ℝ) := by
      exact_mod_cast image_filter_ne_card_add_one_le T₂ (fun f => f.2.2) he
    have hsum : (((T'.image (fun f => f.1)).card : ℝ) +
        ((T'.image (fun f => f.2.1)).card : ℝ) +
        ((T'.image (fun f => f.2.2)).card : ℝ)) + 1 ≤
        ((T₂.image (fun f => f.1)).card : ℝ) +
        ((T₂.image (fun f => f.2.1)).card : ℝ) +
        ((T₂.image (fun f => f.2.2)).card : ℝ) := by linarith
    have hmul : c * ((((T'.image (fun f => f.1)).card : ℝ) +
        ((T'.image (fun f => f.2.1)).card : ℝ) +
        ((T'.image (fun f => f.2.2)).card : ℝ)) + 1) ≤
        c * (((T₂.image (fun f => f.1)).card : ℝ) +
        ((T₂.image (fun f => f.2.1)).card : ℝ) +
        ((T₂.image (fun f => f.2.2)).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum hc
    rw [mul_add, mul_one] at hmul
    dsimp only [ψ] at hψ_le
    change c ≤ _
    linarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5.H1 := by
  classical
  intro η₀ hη S T₁ hT₁
  have hcard : (Fintype.card S : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Fintype.card_coe S
  rw [← hcard] at hT₁ ⊢
  obtain ⟨T₂, hsub, hT₂, hdeg⟩ := trim_triples η₀ hη T₁ hT₁
  refine ⟨T₂, hsub, hT₂, fun e he => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hdeg e he
  refine ⟨?_, ?_, ?_⟩
  · exact h1.trans (le_of_eq (congrArg (fun s : Finset _ => (s.card : ℝ)) (by ext f; simp)))
  · exact h2.trans (le_of_eq (congrArg (fun s : Finset _ => (s.card : ℝ)) (by ext f; simp)))
  · exact h3.trans (le_of_eq (congrArg (fun s : Finset _ => (s.card : ℝ)) (by ext f; simp)))
