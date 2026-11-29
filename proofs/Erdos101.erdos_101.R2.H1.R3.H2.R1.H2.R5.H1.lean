import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5.H1
-- Credit: @Lexovian

private lemma split_filter_card {α : Type*} [DecidableEq α] (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    s.card = (s.filter P).card + (s.filter (fun x => ¬ P x)).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.filter_insert, Finset.filter_insert]
    split_ifs with hP <;> simp [ha, ih] <;> omega

open Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5.H1 := by
  intro η₀ hη₀ S T₁ hT₁_card
  let π₁ : Finset (S × S × S) → Finset S := fun T => T.image (fun f => f.1)
  let π₂ : Finset (S × S × S) → Finset S := fun T => T.image (fun f => f.2.1)
  let π₃ : Finset (S × S × S) → Finset S := fun T => T.image (fun f => f.2.2)
  let c : ℝ := (η₀ / 6) * (S.card : ℝ)
  have hc_nonneg : 0 ≤ c := by dsimp [c]; positivity
  let Φ : Finset (S × S × S) → ℝ :=
    fun T => (T.card : ℝ) - c * (((π₁ T).card : ℝ) + ((π₂ T).card : ℝ) + ((π₃ T).card : ℝ))
  have hpow_ne : T₁.powerset.Nonempty := ⟨T₁, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  obtain ⟨T₂, hT₂_pow, hT₂_max⟩ := Finset.exists_max_image T₁.powerset Φ hpow_ne
  have hT₂_sub : T₂ ⊆ T₁ := Finset.mem_powerset.mp hT₂_pow
  have hcard_S : (Finset.univ : Finset S).card = S.card := Fintype.card_coe S
  have hπ₁_ub : (π₁ T₁).card ≤ S.card :=
    (Finset.card_le_card (Finset.subset_univ _)).trans hcard_S.le
  have hπ₂_ub : (π₂ T₁).card ≤ S.card :=
    (Finset.card_le_card (Finset.subset_univ _)).trans hcard_S.le
  have hπ₃_ub : (π₃ T₁).card ≤ S.card :=
    (Finset.card_le_card (Finset.subset_univ _)).trans hcard_S.le
  have hΦ_T₁ : (η₀ / 2) * (S.card : ℝ) ^ 2 ≤ Φ T₁ := by
    have h1R : ((π₁ T₁).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hπ₁_ub
    have h2R : ((π₂ T₁).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hπ₂_ub
    have h3R : ((π₃ T₁).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hπ₃_ub
    have hmul : c * (((π₁ T₁).card : ℝ) + ((π₂ T₁).card : ℝ) + ((π₃ T₁).card : ℝ)) ≤
        c * (3 * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc_nonneg
    have hc3 : c * (3 * (S.card : ℝ)) = (η₀ / 2) * (S.card : ℝ) ^ 2 := by
      dsimp [c]
      ring
    dsimp [Φ]
    linarith
  have hT₂_card : (η₀ / 2) * (S.card : ℝ) ^ 2 ≤ (T₂.card : ℝ) := by
    have hle := hT₂_max T₁ (Finset.mem_powerset.mpr (Finset.Subset.refl _))
    have hnonneg_sum : 0 ≤ (((π₁ T₂).card : ℝ) + ((π₂ T₂).card : ℝ) + ((π₃ T₂).card : ℝ)) := by positivity
    have hΦ_le : Φ T₂ ≤ (T₂.card : ℝ) := by dsimp [Φ]; nlinarith
    linarith
  refine ⟨T₂, hT₂_sub, ?_, ?_⟩
  · convert hT₂_card
  · intro e he
    refine ⟨?_, ?_, ?_⟩
    · by_contra hlt
      have hlt' : ((T₂.filter (fun f => f.1 = e.1)).card : ℝ) < c := by
        dsimp [c]
        linarith
      let T' := T₂.filter (fun f => f.1 ≠ e.1)
      have hT'_sub : T' ⊆ T₂ := Finset.filter_subset _ _
      have hT'_pow : T' ∈ T₁.powerset := Finset.mem_powerset.mpr (hT'_sub.trans hT₂_sub)
      have hsplit : T₂.card = (T₂.filter (fun f => f.1 = e.1)).card + T'.card :=
        split_filter_card T₂ (fun f => f.1 = e.1)
      have hsplitR : (T₂.card : ℝ) = ((T₂.filter (fun f => f.1 = e.1)).card : ℝ) + (T'.card : ℝ) := by
        exact_mod_cast hsplit
      have he_mem : e.1 ∈ π₁ T₂ := Finset.mem_image.mpr ⟨e, he, rfl⟩
      have hπ₁_sub : π₁ T' ⊆ (π₁ T₂).erase e.1 := by
        intro x hx
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
        have hf_mem := Finset.mem_filter.mp hf
        exact Finset.mem_erase.mpr ⟨hf_mem.2, Finset.mem_image.mpr ⟨f, hf_mem.1, rfl⟩⟩
      have hπ₁_lt : (π₁ T').card + 1 ≤ (π₁ T₂).card := by
        have hle1 := Finset.card_le_card hπ₁_sub
        have her := Finset.card_erase_add_one he_mem
        omega
      have hπ₂_le : (π₂ T').card ≤ (π₂ T₂).card := Finset.card_le_card (Finset.image_subset_image hT'_sub)
      have hπ₃_le : (π₃ T').card ≤ (π₃ T₂).card := Finset.card_le_card (Finset.image_subset_image hT'_sub)
      have h1R : ((π₁ T').card : ℝ) + 1 ≤ ((π₁ T₂).card : ℝ) := by exact_mod_cast hπ₁_lt
      have h2R : ((π₂ T').card : ℝ) ≤ ((π₂ T₂).card : ℝ) := by exact_mod_cast hπ₂_le
      have h3R : ((π₃ T').card : ℝ) ≤ ((π₃ T₂).card : ℝ) := by exact_mod_cast hπ₃_le
      have hmax := hT₂_max T' hT'_pow
      dsimp [Φ] at hmax
      nlinarith
    · by_contra hlt
      have hlt' : ((T₂.filter (fun f => f.2.1 = e.2.1)).card : ℝ) < c := by
        dsimp [c]
        linarith
      let T' := T₂.filter (fun f => f.2.1 ≠ e.2.1)
      have hT'_sub : T' ⊆ T₂ := Finset.filter_subset _ _
      have hT'_pow : T' ∈ T₁.powerset := Finset.mem_powerset.mpr (hT'_sub.trans hT₂_sub)
      have hsplit : T₂.card = (T₂.filter (fun f => f.2.1 = e.2.1)).card + T'.card :=
        split_filter_card T₂ (fun f => f.2.1 = e.2.1)
      have hsplitR : (T₂.card : ℝ) = ((T₂.filter (fun f => f.2.1 = e.2.1)).card : ℝ) + (T'.card : ℝ) := by
        exact_mod_cast hsplit
      have he_mem : e.2.1 ∈ π₂ T₂ := Finset.mem_image.mpr ⟨e, he, rfl⟩
      have hπ₂_sub : π₂ T' ⊆ (π₂ T₂).erase e.2.1 := by
        intro x hx
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
        have hf_mem := Finset.mem_filter.mp hf
        exact Finset.mem_erase.mpr ⟨hf_mem.2, Finset.mem_image.mpr ⟨f, hf_mem.1, rfl⟩⟩
      have hπ₂_lt : (π₂ T').card + 1 ≤ (π₂ T₂).card := by
        have hle1 := Finset.card_le_card hπ₂_sub
        have her := Finset.card_erase_add_one he_mem
        omega
      have hπ₁_le : (π₁ T').card ≤ (π₁ T₂).card := Finset.card_le_card (Finset.image_subset_image hT'_sub)
      have hπ₃_le : (π₃ T').card ≤ (π₃ T₂).card := Finset.card_le_card (Finset.image_subset_image hT'_sub)
      have h1R : ((π₁ T').card : ℝ) ≤ ((π₁ T₂).card : ℝ) := by exact_mod_cast hπ₁_le
      have h2R : ((π₂ T').card : ℝ) + 1 ≤ ((π₂ T₂).card : ℝ) := by exact_mod_cast hπ₂_lt
      have h3R : ((π₃ T').card : ℝ) ≤ ((π₃ T₂).card : ℝ) := by exact_mod_cast hπ₃_le
      have hmax := hT₂_max T' hT'_pow
      dsimp [Φ] at hmax
      nlinarith
    · by_contra hlt
      have hlt' : ((T₂.filter (fun f => f.2.2 = e.2.2)).card : ℝ) < c := by
        dsimp [c]
        linarith
      let T' := T₂.filter (fun f => f.2.2 ≠ e.2.2)
      have hT'_sub : T' ⊆ T₂ := Finset.filter_subset _ _
      have hT'_pow : T' ∈ T₁.powerset := Finset.mem_powerset.mpr (hT'_sub.trans hT₂_sub)
      have hsplit : T₂.card = (T₂.filter (fun f => f.2.2 = e.2.2)).card + T'.card :=
        split_filter_card T₂ (fun f => f.2.2 = e.2.2)
      have hsplitR : (T₂.card : ℝ) = ((T₂.filter (fun f => f.2.2 = e.2.2)).card : ℝ) + (T'.card : ℝ) := by
        exact_mod_cast hsplit
      have he_mem : e.2.2 ∈ π₃ T₂ := Finset.mem_image.mpr ⟨e, he, rfl⟩
      have hπ₃_sub : π₃ T' ⊆ (π₃ T₂).erase e.2.2 := by
        intro x hx
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
        have hf_mem := Finset.mem_filter.mp hf
        exact Finset.mem_erase.mpr ⟨hf_mem.2, Finset.mem_image.mpr ⟨f, hf_mem.1, rfl⟩⟩
      have hπ₃_lt : (π₃ T').card + 1 ≤ (π₃ T₂).card := by
        have hle1 := Finset.card_le_card hπ₃_sub
        have her := Finset.card_erase_add_one he_mem
        omega
      have hπ₁_le : (π₁ T').card ≤ (π₁ T₂).card := Finset.card_le_card (Finset.image_subset_image hT'_sub)
      have hπ₂_le : (π₂ T').card ≤ (π₂ T₂).card := Finset.card_le_card (Finset.image_subset_image hT'_sub)
      have h1R : ((π₁ T').card : ℝ) ≤ ((π₁ T₂).card : ℝ) := by exact_mod_cast hπ₁_le
      have h2R : ((π₂ T').card : ℝ) ≤ ((π₂ T₂).card : ℝ) := by exact_mod_cast hπ₂_le
      have h3R : ((π₃ T').card : ℝ) + 1 ≤ ((π₃ T₂).card : ℝ) := by exact_mod_cast hπ₃_lt
      have hmax := hT₂_max T' hT'_pow
      dsimp [Φ] at hmax
      nlinarith
