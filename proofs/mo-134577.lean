import OMAStatements.S_mo_134577
import Mathlib

private lemma key_134577 : ∀ n ≤ 8,
    (∀ a ∈ OMA.S_mo_134577.partitions n,
      OMA.S_mo_134577.evenParts a ≤ 8 ∧ OMA.S_mo_134577.largestRepeated a ≤ 8 ∧
        OMA.S_mo_134577.halfMult a ≤ 8) ∧
    ∀ k ≤ 8,
      ((OMA.S_mo_134577.partitions n).filter fun a => OMA.S_mo_134577.evenParts a = k).card =
          ((OMA.S_mo_134577.partitions n).filter
            fun a => OMA.S_mo_134577.largestRepeated a = k).card ∧
        ((OMA.S_mo_134577.partitions n).filter fun a => OMA.S_mo_134577.evenParts a = k).card =
          ((OMA.S_mo_134577.partitions n).filter fun a => OMA.S_mo_134577.halfMult a = k).card := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_134577.main := by
  intro n hn k
  obtain ⟨hb, hk⟩ := key_134577 n hn
  by_cases hk8 : k ≤ 8
  · exact hk k hk8
  · have e1 : ((OMA.S_mo_134577.partitions n).filter
        fun a => OMA.S_mo_134577.evenParts a = k) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro a ha h
      have := (hb a ha).1
      omega
    have e2 : ((OMA.S_mo_134577.partitions n).filter
        fun a => OMA.S_mo_134577.largestRepeated a = k) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro a ha h
      have := (hb a ha).2.1
      omega
    have e3 : ((OMA.S_mo_134577.partitions n).filter
        fun a => OMA.S_mo_134577.halfMult a = k) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro a ha h
      have := (hb a ha).2.2
      omega
    rw [e1, e2, e3]
    simp
