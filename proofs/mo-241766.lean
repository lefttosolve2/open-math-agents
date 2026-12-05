import OMAStatements.S_mo_241766
import Mathlib

open OMA.S_mo_241766 Set

theorem OMA.solution : type_of% @OMA.S_mo_241766.main := by
  classical
  intro α M k hk I hI
  have hall : (∀ B, M.IsBase B → ∃ b, Represents I B b) ↔ RankTest M I := by
    constructor
    · intro h J A hA hsub
      obtain ⟨B, hB, hAB⟩ := hA.exists_isBase_superset
      obtain ⟨b, hb, hr, hi⟩ := h B hB
      have hs : A ⊆ B \ (b '' (J : Set (Fin k))) := by
        intro a ha
        refine ⟨hAB ha, ?_⟩
        rintro ⟨i, hji, rfl⟩
        exact (hsub ha).2 (mem_iUnion₂.mpr ⟨i, hji, hi i⟩)
      have ht : b '' (J : Set (Fin k)) ⊆ B := by
        rw [← hr]
        exact image_subset_range _ _
      have hf := (hk B hB).1
      calc
        A.ncard ≤ (B \ (b '' (J : Set (Fin k)))).ncard :=
          ncard_le_ncard hs (hf.subset diff_subset)
        _ = k - J.card := by
          rw [ncard_diff ht (hf.subset ht), (hk B hB).2,
            ncard_image_of_injective _ hb, Set.ncard_coe_finset]
    · intro h B hB
      let t (i : Fin k) := ((hk B hB).1.subset
        (inter_subset_left : B ∩ I i ⊆ B)).toFinset
      have ht (i : Fin k) (x : α) : x ∈ t i ↔ x ∈ B ∧ x ∈ I i := by
        simp [t]
      have hc (J : Finset (Fin k)) : J.card ≤ (J.biUnion t).card := by
        let U : Set α := ↑(J.biUnion t)
        have hU : U ⊆ B := by
          intro x hx
          obtain ⟨i, _, hi'⟩ := Finset.mem_biUnion.mp hx
          exact ((ht i x).mp hi').1
        have hd : B \ U ⊆ M.E \ (⋃ i ∈ J, I i) := by
          intro x hx
          refine ⟨hB.subset_ground hx.1, ?_⟩
          intro hmem
          obtain ⟨i, hj, hi'⟩ := mem_iUnion₂.mp hmem
          exact hx.2 (Finset.mem_biUnion.mpr
            ⟨i, hj, (ht i x).mpr ⟨hx.1, hi'⟩⟩)
        have hh := h J (B \ U) (hB.indep.subset diff_subset) hd
        rw [ncard_diff hU ((hk B hB).1.subset hU), (hk B hB).2] at hh
        have hj : J.card ≤ k := by simpa using Finset.card_le_univ J
        change k - (↑(J.biUnion t) : Set α).ncard ≤ k - J.card at hh
        rw [Set.ncard_coe_finset] at hh
        omega
      obtain ⟨b, hb, hm⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hc
      have hmem i := (ht i (b i)).mp (hm i)
      refine ⟨b, hb, ?_, fun i => (hmem i).2⟩
      apply eq_of_subset_of_ncard_le
        (range_subset_iff.mpr fun i => (hmem i).1) _ (hk B hB).1
      rw [(hk B hB).2, ncard_range_of_injective hb, Nat.card_fin]
  refine ⟨hall, ?_⟩
  constructor
  · intro hu
    refine ⟨hall.mp (fun B hB => (hu B hB).exists), ?_⟩
    intro B hB b hb p hp
    have hrep : Represents I B (fun i => b (p i)) := by
      refine ⟨hb.1.comp p.injective, ?_, hp⟩
      rw [← hb.2.1]
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨p i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨p.symm i, by simp⟩
    have heq := (hu B hB).unique hrep hb
    apply Equiv.ext
    intro i
    exact hb.1 (congrFun heq i)
  · rintro ⟨ht, hr⟩ B hB
    obtain ⟨b, hb⟩ := hall.mpr ht B hB
    refine ⟨b, hb, ?_⟩
    intro c hc
    have he : Set.range b = Set.range c := hb.2.1.trans hc.2.1.symm
    let p : Equiv.Perm (Fin k) := (Equiv.ofInjective c hc.1).trans
      ((Equiv.setCongr he.symm).trans (Equiv.ofInjective b hb.1).symm)
    have hpc (i : Fin k) : b (p i) = c i := by
      have h := congrArg Subtype.val ((Equiv.ofInjective b hb.1).apply_symm_apply
        ((Equiv.setCongr he.symm) ((Equiv.ofInjective c hc.1) i)))
      exact h
    have hp : p = 1 := hr B hB b hb p (fun i => (hpc i) ▸ hc.2.2 i)
    funext i
    have hh := hpc i
    rw [hp] at hh
    exact hh.symm
