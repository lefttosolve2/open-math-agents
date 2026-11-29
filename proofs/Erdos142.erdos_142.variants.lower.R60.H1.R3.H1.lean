import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R3

-- Step Erdos142.erdos_142.variants.lower.R60.H1.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R60.H1.R3
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R60_H1_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3.H1
  intro N A hA
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hA0 : A = ∅ := Finset.subset_empty.mp (fun x hx => absurd (Finset.mem_Icc.mp (hA hx)) (by omega))
    subst hA0
    exact ⟨0, ∅, Finset.empty_subset _, by simp, by simp⟩
  have hmaps : ∀ p ∈ A ×ˢ A, (fun q : ℕ × ℕ => q.1 + q.2) p ∈ Finset.Icc 1 (2 * N) := by
    intro p hp
    rw [Finset.mem_product] at hp
    have h1 := Finset.mem_Icc.mp (hA hp.1)
    have h2 := Finset.mem_Icc.mp (hA hp.2)
    simp only [Finset.mem_Icc]
    omega
  have htne : (Finset.Icc 1 (2 * N)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨s0, hs0, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 (2 * N))
    (fun b => ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = b)).card) htne
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hle : (A ×ˢ A).card ≤ (Finset.Icc 1 (2 * N)).card *
      ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = s0)).card := by
    rw [hsum]
    calc _ ≤ ∑ b ∈ Finset.Icc 1 (2 * N), ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = s0)).card :=
          Finset.sum_le_sum (fun b hb => hmax b hb)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  refine ⟨s0, A.filter (fun x => ∃ y ∈ A, x + y = s0), Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxA, y, hyA, hxy⟩ := Finset.mem_filter.mp hx
    exact ⟨y, Finset.mem_filter.mpr ⟨hyA, x, hxA, by omega⟩, hxy⟩
  · have hinj : ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = s0)).card ≤
        (A.filter (fun x => ∃ y ∈ A, x + y = s0)).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp
        have hp' : p ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = s0) := by simpa using hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp'
        rw [Finset.mem_product] at hp1
        have : p.1 ∈ A.filter (fun x => ∃ y ∈ A, x + y = s0) :=
          Finset.mem_filter.mpr ⟨hp1.1, p.2, hp1.2, hp2⟩
        simpa using this
      · intro p hp q hq hpq
        have hp' : p ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = s0) := by simpa using hp
        have hq' : q ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = s0) := by simpa using hq
        have h1 := (Finset.mem_filter.mp hp').2
        have h2 := (Finset.mem_filter.mp hq').2
        have hpq' : p.1 = q.1 := hpq
        exact Prod.ext hpq' (by omega)
    have htc : (Finset.Icc 1 (2 * N)).card = 2 * N := by simp
    rw [Finset.card_product, htc] at hle
    calc A.card ^ 2 = A.card * A.card := sq _
      _ ≤ 2 * N * _ := hle
      _ ≤ _ := Nat.mul_le_mul_left _ hinj

end ODStep_Erdos142_erdos_142_variants_lower_R60_H1_R3_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3.H1 := ODStep_Erdos142_erdos_142_variants_lower_R60_H1_R3_H1.leaf
