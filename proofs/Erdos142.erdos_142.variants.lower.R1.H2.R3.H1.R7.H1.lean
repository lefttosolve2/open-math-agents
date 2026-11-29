import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7
import Mathlib

/-!
# Deleting one element per sparse (k-1)-progression

If the positive-step (k-1)-term progressions inside S, counted as pairs (start, step) in
[1, N] x [1, N], number at most |S| / 2, delete the start of each of them. At most |S| / 2
elements go, and what is left has no (k-1)-term progression of positive step: its start
would still be in the set, and the progression is one of the counted pairs. So the rest is
(k-1)-AP-free inside [1, N], has at most r (k-1) N elements, and |S| is at most twice that.
-/

namespace Erdos142SparseDeletion

/- The next lemma is copied from reductions/Erdos142.erdos_142.variants.lower.R1.H2.R5.lean,
where it is credited to futurum-dev (PR 36820). -/

/-- A set with no k-term progression of positive step is k-AP-free in the library sense. -/
lemma free_of_no_step {A : Set ℕ} {k : ℕ} (hk : 1 < k)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) : A.IsAPOfLengthFree k := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  intro T hsub hT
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

/-- The deletion argument. -/
theorem sparse_deletion : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7.H1 := by
  intro k N S hk hS hP
  set P := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
    (fun p => ∀ i < k - 1, p.1 + i * p.2 ∈ S) with hPdef
  set S' := S \ P.image Prod.fst with hS'def
  have hcard : S.card ≤ S'.card + P.card :=
    calc S.card ≤ (S \ P.image Prod.fst).card + (P.image Prod.fst).card :=
          Finset.card_le_card_sdiff_add_card
      _ ≤ S'.card + P.card := Nat.add_le_add_left Finset.card_image_le _
  have hsub : S' ⊆ Finset.Icc 1 N := Finset.sdiff_subset.trans hS
  have hfree : (S' : Set ℕ).IsAPOfLengthFree (k - 1) := by
    apply free_of_no_step (by omega)
    rintro ⟨a, d, hd, hmem⟩
    have ha : a ∈ S' := by simpa using Finset.mem_coe.mp (hmem 0 (by omega))
    have had : a + 1 * d ∈ S' := Finset.mem_coe.mp (hmem 1 (by omega))
    have haI := Finset.mem_Icc.mp (hsub ha)
    have hadI := Finset.mem_Icc.mp (hsub had)
    have hPmem : (a, d) ∈ P := by
      rw [hPdef, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨Finset.mem_Icc.mpr haI, Finset.mem_Icc.mpr ⟨hd, by omega⟩⟩, ?_⟩
      intro i hi
      exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp (hmem i hi))).1
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨(a, d), hPmem, rfl⟩)
  have hr := OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7.card_le_r hsub hfree
  omega

end Erdos142SparseDeletion

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7.H1 :=
  Erdos142SparseDeletion.sparse_deletion
