import OMAReductions.R_Erdos101_erdos_101_R3_H2_R13
import Mathlib
namespace OMAProof84862H1
open EuclideanGeometry
open scoped Classical
lemma split_parts {α : Type*} [DecidableEq α] {S P B C : Finset α} (hB : B ⊆ P) (hC : C ⊆ S \ P) :
    (B ∪ C) ∩ P = B ∧ (B ∪ C) \ P = C := by
  constructor
  · ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact h
      · exact absurd hx (Finset.mem_sdiff.mp (hC h)).2
    · intro h; exact ⟨Or.inl h, hB h⟩
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact absurd (hB h) hx
      · exact h
    · intro h; exact ⟨Or.inr h, (Finset.mem_sdiff.mp (hC h)).2⟩

lemma count_split {α : Type*} [DecidableEq α] (S P : Finset α) (hP : P ⊆ S) (h4 : P.card = 4) :
    (S.powerset.filter (fun A => (A ∩ P).card = 2)).card = 6 * 2 ^ (S.card - 4) := by
  have hc : ((P.powersetCard 2) ×ˢ ((S \ P).powerset)).card = 6 * 2 ^ (S.card - 4) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powerset,
      Finset.card_sdiff_of_subset hP, h4]
    rfl
  rw [← hc]
  symm
  apply Finset.card_bij (fun bc _ => bc.1 ∪ bc.2)
  · intro bc hbc
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hbc
    obtain ⟨h1s, h1c⟩ := Finset.mem_powersetCard.mp h1
    have h2s := Finset.mem_powerset.mp h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset (h1s.trans hP) (h2s.trans Finset.sdiff_subset)), ?_⟩
    rw [(split_parts h1s h2s).1, h1c]
  · intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hb
    have ka := split_parts (Finset.mem_powersetCard.mp ha1).1 (Finset.mem_powerset.mp ha2)
    have kb := split_parts (Finset.mem_powersetCard.mp hb1).1 (Finset.mem_powerset.mp hb2)
    apply Prod.ext
    · rw [← ka.1, ← kb.1]; rw [hab]
    · rw [← ka.2, ← kb.2]; rw [hab]
  · intro A hA
    obtain ⟨hAS, hA2⟩ := Finset.mem_filter.mp hA
    have hAS' := Finset.mem_powerset.mp hAS
    refine ⟨(A ∩ P, A \ P), Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hA2⟩,
       Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hAS' le_rfl)⟩, ?_⟩
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto

theorem main : OMA.R_Erdos101_erdos_101_R3_H2_R13.H1 := by
  intro S B η hη hB hBcard
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.card := ⟨_, rfl⟩
  rw [← hn] at hBcard ⊢
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  let P : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun p => p ∈ L)
  have hPS : ∀ L, P L ⊆ S := fun L => Finset.filter_subset _ _
  -- averaging over subsets
  let good : Finset ℝ² → AffineSubspace ℝ ℝ² → Prop := fun A L => (A ∩ P L).card = 2
  have hsum : ∑ A ∈ S.powerset, (B.filter (good A)).card = B.card * (6 * 2 ^ (S.card - 4)) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.card_eq_sum_ones B, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro L hL
    rw [one_mul, ← count_split S (P L) (hPS L) (hB L hL), Finset.card_filter]
  obtain ⟨A, hAS, hAgood⟩ : ∃ A ∈ S.powerset, 6 * B.card ≤ 16 * (B.filter (good A)).card := by
    by_contra hcon
    push_neg at hcon
    have hlt : ∑ A ∈ S.powerset, 16 * (B.filter (good A)).card <
        ∑ A ∈ S.powerset, 6 * B.card :=
      Finset.sum_lt_sum_of_nonempty ⟨∅, Finset.empty_mem_powerset S⟩ hcon
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_powerset, smul_eq_mul] at hlt
    by_cases hS4 : 4 ≤ S.card
    · have : 2 ^ S.card = 2 ^ (S.card - 4) * 16 := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, Nat.sub_add_cancel hS4]
      rw [this] at hlt
      nlinarith
    · -- no line can have 4 points: B is empty
      have hBe : B = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro L hL
        have := Finset.card_le_card (hPS L)
        rw [hB L hL] at this
        omega
      rw [hBe] at hlt
      simp at hlt
  have hAS' : A ⊆ S := Finset.mem_powerset.mp hAS
  let B0 := B.filter (good A)
  have hB0 : (3 * η / 8) * (n : ℝ) ^ 2 ≤ (B0.card : ℝ) := by
    have h1 : (6 * B.card : ℝ) ≤ 16 * (B0.card : ℝ) := by exact_mod_cast hAgood
    nlinarith
  -- the two sides on a good line
  have hside : ∀ L ∈ B0, (A.filter (fun p => p ∈ L)).card = 2 ∧
      ((S \ A).filter (fun p => p ∈ L)).card = 2 := by
    intro L hL
    obtain ⟨hLB, hLg⟩ := Finset.mem_filter.mp hL
    have e1 : A.filter (fun p => p ∈ L) = A ∩ P L := by
      ext x; simp only [Finset.mem_filter, Finset.mem_inter, P]
      constructor
      · rintro ⟨hx, hxL⟩; exact ⟨hx, hAS' hx, hxL⟩
      · rintro ⟨hx, -, hxL⟩; exact ⟨hx, hxL⟩
    have e2 : (S \ A).filter (fun p => p ∈ L) = P L \ A := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, P]; tauto
    have hc : (P L \ A).card + (A ∩ P L).card = 4 := by
      rw [← hB L hLB]
      have := Finset.card_sdiff_add_card_inter (P L) A
      rw [Finset.inter_comm] at this
      exact this
    refine ⟨by rw [e1]; exact hLg, ?_⟩
    rw [e2]; change (A ∩ P L).card = 2 at hLg; omega
  -- pruning
  let GX : Finset ℝ² → Finset (AffineSubspace ℝ ℝ²) :=
    fun X => B0.filter (fun L => ∀ p ∈ S, p ∈ L → p ∈ X)
  have hGXS : GX S = B0 := by
    apply Finset.filter_true_of_mem
    intro L _ p hp _; exact hp
  let δ : ℝ := 3 * η / 16
  have hδ : 0 < δ := by positivity
  let c0 : ℝ := (B0.card : ℝ) - δ * n * n
  let s := S.powerset.filter (fun X => c0 ≤ ((GX X).card : ℝ) - δ * n * X.card)
  have hSs : S ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (le_refl _), ?_⟩
    rw [hGXS, ← hn]
  obtain ⟨X, hXs, hmin⟩ := Finset.exists_min_image s Finset.card ⟨S, hSs⟩
  obtain ⟨hXU', hXΦ⟩ := Finset.mem_filter.mp hXs
  have hXU : X ⊆ S := Finset.mem_powerset.mp hXU'
  have hc0 : δ * n ^ 2 ≤ c0 := by
    show δ * n ^ 2 ≤ (B0.card : ℝ) - δ * n * n
    have : δ * n ^ 2 = (3 * η / 16) * n ^ 2 := rfl
    nlinarith
  have hGX_big : δ * n ^ 2 ≤ ((GX X).card : ℝ) := by
    have : 0 ≤ δ * n * (X.card : ℝ) := by positivity
    linarith
  have hedge : ∀ L ∈ GX X, ∀ T : Finset ℝ², T ⊆ S →
      (T.filter (fun x => x ∈ X)).filter (fun p => p ∈ L) = T.filter (fun p => p ∈ L) := by
    intro L hL T hTS
    have hL' := (Finset.mem_filter.mp hL).2
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro p hp
    exact ⟨fun h => h.2, fun h => ⟨hL' p (hTS hp) h, h⟩⟩
  refine ⟨A.filter (fun x => x ∈ X), (S \ A).filter (fun x => x ∈ X), GX X,
    (Finset.filter_subset _ _).trans hAS', (Finset.filter_subset _ _).trans Finset.sdiff_subset,
    ?_, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), hGX_big, ?_, ?_⟩
  · exact Finset.disjoint_filter_filter Finset.disjoint_sdiff
  · intro L hL
    have hLB0 : L ∈ B0 := (Finset.mem_filter.mp hL).1
    rw [hedge L hL A hAS', hedge L hL (S \ A) Finset.sdiff_subset]
    exact hside L hLB0
  · intro q hq
    have hqX : q ∈ X := by
      simp only [Finset.mem_union, Finset.mem_filter] at hq
      rcases hq with h | h <;> exact h.2
    by_contra hdeg
    push_neg at hdeg
    change _ < δ * (n : ℝ) at hdeg
    have hsub : (GX X).filter (fun L => ¬ q ∈ L) ⊆ GX (X.erase q) := by
      intro L hL
      obtain ⟨hl1, hl2⟩ := Finset.mem_filter.mp hL
      obtain ⟨hlG, hlX⟩ := Finset.mem_filter.mp hl1
      refine Finset.mem_filter.mpr ⟨hlG, fun p hp hinc => ?_⟩
      refine Finset.mem_erase.mpr ⟨?_, hlX p hp hinc⟩
      rintro rfl; exact hl2 hinc
    have hsplit : ((GX X).filter (fun L => q ∈ L)).card +
        ((GX X).filter (fun L => ¬ q ∈ L)).card = (GX X).card :=
      Finset.card_filter_add_card_filter_not _
    have hcard1 : (((GX X).filter (fun L => ¬ q ∈ L)).card : ℝ) ≤ (GX (X.erase q)).card := by
      exact_mod_cast Finset.card_le_card hsub
    have hsplitR : (((GX X).filter (fun L => q ∈ L)).card : ℝ) +
        (((GX X).filter (fun L => ¬ q ∈ L)).card : ℝ) = ((GX X).card : ℝ) := by
      exact_mod_cast hsplit
    have hXe : ((X.erase q).card : ℝ) = (X.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hqX]
      have : 1 ≤ X.card := Finset.card_pos.mpr ⟨q, hqX⟩
      push_cast [this]; ring
    have hmem : X.erase q ∈ s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        ((Finset.erase_subset q X).trans hXU), ?_⟩
      rw [hXe]
      nlinarith
    have := hmin _ hmem
    rw [Finset.card_erase_of_mem hqX] at this
    have : 1 ≤ X.card := Finset.card_pos.mpr ⟨q, hqX⟩
    omega

end OMAProof84862H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R13.H1 := OMAProof84862H1.main
