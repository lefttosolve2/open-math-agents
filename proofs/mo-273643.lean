import OMAStatements.S_mo_273643
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273643.main := by
  intro M N d A hrow rows
  let bad : Finset (Fin N) := rows.biUnion fun i => Finset.univ.filter fun j => A i j = true
  refine ⟨Finset.univ \ bad, ?_, ?_⟩
  · have hbad : bad.card ≤ rows.card * d := by
      calc bad.card ≤ ∑ i ∈ rows, (Finset.univ.filter fun j : Fin N => A i j = true).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ rows, d := Finset.sum_le_sum fun i _ => hrow i
        _ = rows.card * d := by rw [Finset.sum_const, smul_eq_mul]
    have hsub : bad ⊆ Finset.univ := Finset.subset_univ bad
    have hcard : (Finset.univ \ bad).card = N - bad.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ, Fintype.card_fin]
    omega
  · intro i hi j hj
    rw [Finset.mem_sdiff] at hj
    have hnot : j ∉ bad := hj.2
    have hnf : A i j ≠ true := by
      intro ht
      exact hnot (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht⟩⟩)
    cases h : A i j
    · rfl
    · exact False.elim (hnf h)
