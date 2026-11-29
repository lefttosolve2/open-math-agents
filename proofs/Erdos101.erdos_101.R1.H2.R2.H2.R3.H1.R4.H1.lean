import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R4
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R4.H1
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
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R4.H1 := by
  intro δ hδ n S A
  let active : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) →
      Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun B => S.filter (fun p => ∃ L ∈ B, p ∈ L)
  let c : ℝ := δ * (n : ℝ)
  have hc_nonneg : 0 ≤ c := by dsimp [c]; positivity
  let Φ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ :=
    fun B => (B.card : ℝ) - c * ((active B).card : ℝ)
  have hpow_ne : A.powerset.Nonempty := ⟨A, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  obtain ⟨A', hA'_pow, hA'_max⟩ := Finset.exists_max_image A.powerset Φ hpow_ne
  have hA'_sub : A' ⊆ A := Finset.mem_powerset.mp hA'_pow
  refine ⟨A', hA'_sub, ?_, ?_⟩
  · have hle := hA'_max A (Finset.mem_powerset.mpr (Finset.Subset.refl _))
    have hact_le : (active A).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hact_R : ((active A).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hact_le
    have hmul_A : c * ((active A).card : ℝ) ≤ c * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hact_R hc_nonneg
    have hnonneg_A' : 0 ≤ c * ((active A').card : ℝ) := mul_nonneg hc_nonneg (Nat.cast_nonneg _)
    have hc_eq : c * (S.card : ℝ) = δ * (n : ℝ) * (S.card : ℝ) := rfl
    dsimp [Φ] at hle
    linarith
  · intro p hp hex
    by_contra hlt
    have hlt' : ((A'.filter (fun L => p ∈ L)).card : ℝ) < c := by
      dsimp [c]
      linarith
    let B := A'.filter (fun L => ¬ (p ∈ L))
    have hB_sub : B ⊆ A' := Finset.filter_subset _ _
    have hB_pow : B ∈ A.powerset := Finset.mem_powerset.mpr (hB_sub.trans hA'_sub)
    have hsplit : A'.card = (A'.filter (fun L => p ∈ L)).card + B.card :=
      split_filter_card A' (fun L => p ∈ L)
    have hsplitR : (A'.card : ℝ) = ((A'.filter (fun L => p ∈ L)).card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast hsplit
    have hp_act : p ∈ active A' := Finset.mem_filter.mpr ⟨hp, hex⟩
    have hact_sub : active B ⊆ (active A').erase p := by
      intro q hq
      obtain ⟨hqS, L, hLB, hqL⟩ := Finset.mem_filter.mp hq
      obtain ⟨hLA', hp_notL⟩ := Finset.mem_filter.mp hLB
      have hqp : q ≠ p := fun heq => hp_notL (heq ▸ hqL)
      exact Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨hqS, L, hLA', hqL⟩⟩
    have hact_lt : (active B).card + 1 ≤ (active A').card := by
      have h1 := Finset.card_le_card hact_sub
      have h2 := Finset.card_erase_add_one hp_act
      omega
    have hact_ltR : ((active B).card : ℝ) + 1 ≤ ((active A').card : ℝ) := by exact_mod_cast hact_lt
    have hmul_B : c * (((active B).card : ℝ) + 1) ≤ c * ((active A').card : ℝ) :=
      mul_le_mul_of_nonneg_left hact_ltR hc_nonneg
    have hmul_B' : c * ((active B).card : ℝ) + c = c * (((active B).card : ℝ) + 1) := by ring
    have hmax := hA'_max B hB_pow
    dsimp [Φ] at hmax
    linarith
