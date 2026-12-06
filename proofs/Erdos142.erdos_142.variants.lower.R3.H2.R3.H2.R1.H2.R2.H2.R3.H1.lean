import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R2_H2_R3
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R2_H2_R3.H1 := by
  classical
  intro k p hk hp E hE
  haveI : NeZero p := ⟨by omega⟩
  set S : Finset ℕ := (Finset.Icc 1 p).filter (fun x => ((x : ℕ) : ZMod p) ∈ E) with hS
  have hSsub : S ⊆ Finset.Icc 1 p := Finset.filter_subset _ _
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    intro t ht hAP
    by_contra hk1
    have hk2 : 2 ≤ k := by
      by_contra h
      apply hk1
      have : k ≤ 1 := by omega
      exact_mod_cast this
    obtain ⟨a, d, hcard, heq⟩ := hAP
    have hkn : ((k : ℕ) : ℕ∞) = (k : ℕ∞) := rfl
    have hmem : ∀ n : ℕ, n < k → a + n • d ∈ t := by
      intro n hn
      rw [heq]
      exact ⟨n, by exact_mod_cast hn, rfl⟩
    have hd : d ≠ 0 := by
      intro hd0
      have : t = {a} := by
        rw [heq]; ext x
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hd0, smul_zero, add_zero]
        constructor
        · rintro ⟨n, _, rfl⟩; rfl
        · rintro rfl; exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
      rw [this] at hcard
      simp at hcard
      have h2 : (2 : ℕ∞) ≤ k := by exact_mod_cast hk2
      rw [← hcard] at h2
      norm_num at h2
    have hmemS : ∀ n : ℕ, n < k → a + n • d ∈ S := fun n hn => ht (hmem n hn)
    have h0 := Finset.mem_Icc.mp (hSsub (by simpa using hmemS 0 (by omega)))
    have h1 := Finset.mem_Icc.mp (hSsub (by simpa using hmemS 1 (by omega)))
    have h0' : 1 ≤ a ∧ a ≤ p := by simpa using h0
    have h1' : 1 ≤ a + d ∧ a + d ≤ p := by simpa using h1
    have hdp : d < p := by omega
    have hdne : ((d : ℕ) : ZMod p) ≠ 0 := by
      intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    apply hE
    refine ⟨(a : ZMod p), (d : ZMod p), hdne, fun i hi => ?_⟩
    have := (Finset.mem_filter.mp (by simpa using hmemS i hi : a + i • d ∈ S)).2
    simpa using this
  have hsub : E ⊆ S.image (fun x : ℕ => (x : ZMod p)) := by
    intro e he
    rw [Finset.mem_image]
    by_cases h0 : e.val = 0
    · have he0 : e = 0 := (ZMod.val_eq_zero e).mp h0
      subst he0
      refine ⟨p, ?_, by simp⟩
      rw [hS, Finset.mem_filter]
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩, ?_⟩
      simpa using he
    · refine ⟨e.val, ?_, by simp⟩
      rw [hS, Finset.mem_filter]
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, (ZMod.val_lt e).le⟩, ?_⟩
      simpa using he
  have hcardle : E.card ≤ S.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  refine hcardle.trans ?_
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨p, ?_⟩
    rintro n ⟨T, hT, _, rfl⟩
    simpa using Finset.card_le_card hT
  · exact ⟨S, hSsub, hfree, rfl⟩
