import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3

-- Problem: Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H1
-- Credit: @mijuny (reusing apFree_iff and card_le_r from @mucoucah in Erdos142.erdos_142.variants.lower.R3)

namespace Aux_43762

open Erdos142

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU


end Aux_43762

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3.H1 := by
  intro k M q hk _ f hf hno
  let S : ℕ → Finset ℕ := fun c => (Finset.Icc 1 M).filter (fun x => f x = c)
  have hcov : Finset.Icc 1 M ⊆ (Finset.range q).biUnion S := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨f x, Finset.mem_range.mpr (hf x hx),
      Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hbound : ∀ c ∈ Finset.range q, (S c).card ≤ Erdos142.r k M := by
    intro c _
    apply Aux_43762.card_le_r (Finset.filter_subset _ _)
    rw [Aux_43762.apFree_iff (by omega)]
    rintro ⟨a, d, hd, hterms⟩
    have ha0 : a ∈ S c := by
      have h0 : a + 0 * d ∈ (S c : Set ℕ) := hterms 0 (by omega)
      simpa only [zero_mul, add_zero, Finset.mem_coe] using h0
    have hfa : f a = c := (Finset.mem_filter.mp ha0).2
    refine hno ⟨a, d, hd, fun i hi => ?_⟩
    obtain ⟨hmem, hfc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp (hterms i hi))
    exact ⟨hmem, hfc.trans hfa.symm⟩
  calc
    M = (Finset.Icc 1 M).card := by simp
    _ ≤ ((Finset.range q).biUnion S).card := Finset.card_le_card hcov
    _ ≤ ∑ c ∈ Finset.range q, (S c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ Finset.range q, Erdos142.r k M := Finset.sum_le_sum hbound
    _ = q * Erdos142.r k M := by simp
