import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7

namespace OMA.S142delk

/-- Every `k`-AP-free subset of `Finset.Icc 1 N` has cardinality at most `r k N`. -/
lemma card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)) : S.card ≤ Erdos142.r k N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

/-- Deleting the first term of every `m`-term progression (with `2 ≤ m`) leaves an
`m`-AP-free set. -/
lemma sdiff_free {m N : ℕ} {S : Finset ℕ} (hm : 2 ≤ m) (hS : S ⊆ Finset.Icc 1 N) :
    ((S \ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun p => ∀ i < m, p.1 + i * p.2 ∈ S)).image Prod.fst : Finset ℕ) : Set ℕ).IsAPOfLengthFree
        (m : ℕ∞) := by
  intro t ht hAP
  exfalso
  obtain ⟨a, d, hc, hterms⟩ := hAP
  have hmem (i : ℕ) (hi : i < m) : a + i * d ∈ t := by
    rw [hterms]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hm' : (1 : ℕ∞) < (m : ℕ∞) := by exact_mod_cast (by omega : 1 < m)
  have hd : 0 < d := by
    by_contra! h
    have he : d = 0 := Nat.eq_zero_of_le_zero h
    have hs : t = {a} := by
      apply Set.Subset.antisymm
      · rw [hterms, he]
        rintro _ ⟨i, -, rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa using hmem 0 (by omega)
    rw [hs] at hc
    exact hm'.ne (by simpa using hc)
  have htS : ∀ x, x ∈ t → x ∈ S := fun x hx =>
    (Finset.mem_sdiff.mp (Finset.mem_coe.mp (ht hx))).1
  have h0 : a + 0 * d ∈ t := hmem 0 (by omega)
  have h1 : a + 1 * d ∈ t := hmem 1 (by omega)
  have h0S := Finset.mem_Icc.mp (hS (htS _ h0))
  have h1S := Finset.mem_Icc.mp (hS (htS _ h1))
  simp only [zero_mul, add_zero, one_mul] at h0 h0S h1S
  have haP : (a, d) ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun p => ∀ i < m, p.1 + i * p.2 ∈ S) := by
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨Finset.mem_Icc.mpr ⟨h0S.1, h0S.2⟩, Finset.mem_Icc.mpr ⟨hd, by omega⟩⟩, ?_⟩
    intro i hi
    exact htS _ (hmem i hi)
  have himg : a ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun p => ∀ i < m, p.1 + i * p.2 ∈ S)).image Prod.fst :=
    Finset.mem_image.mpr ⟨(a, d), haP, rfl⟩
  exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp (ht h0))).2 himg

end OMA.S142delk

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7.H1 := by
  intro k N S hk hS hP
  have h1 : S.card ≤ (S \ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun p => ∀ i < k - 1, p.1 + i * p.2 ∈ S)).image Prod.fst).card +
      (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun p => ∀ i < k - 1, p.1 + i * p.2 ∈ S)).image Prod.fst).card :=
    Finset.card_le_card_sdiff_add_card
  have h2 : (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun p => ∀ i < k - 1, p.1 + i * p.2 ∈ S)).image Prod.fst).card ≤
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun p => ∀ i < k - 1, p.1 + i * p.2 ∈ S)).card := Finset.card_image_le
  have hsub : S \ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun p => ∀ i < k - 1, p.1 + i * p.2 ∈ S)).image Prod.fst ⊆ Finset.Icc 1 N :=
    Finset.sdiff_subset.trans hS
  have hr := OMA.S142delk.card_le_maxCard hsub
    (OMA.S142delk.sdiff_free (m := k - 1) (by omega) hS)
  omega
