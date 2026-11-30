import OMAStatements.S_mo_222508
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_222508.main := by
  intro n l μ _ _ P m v t hv hmax hinj
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  have wf : @WellFoundedGT (OMA.S_mo_222508.Tab n l μ) P.toLT := by
    letI : Preorder (OMA.S_mo_222508.Tab n l μ) := P.toPreorder
    exact Finite.to_wellFoundedGT
  obtain ⟨a, ⟨i, hi, rfl⟩, hmin⟩ := (@wellFounded_gt (OMA.S_mo_222508.Tab n l μ) P.toLT wf).has_min
    {s | ∃ i, g i ≠ 0 ∧ t i = s} (by obtain ⟨i, hi⟩ := hne; exact ⟨t i, i, hi, rfl⟩)
  have key := congrFun hg (t i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at key
  rw [Finset.sum_eq_single i] at key
  · exact mul_ne_zero hi (hv i) key
  · intro j _ hji
    by_cases hgj : g j = 0
    · simp [hgj]
    · have hz : v j (t i) = 0 := by
        by_contra hvj
        have hle := hmax j (t i) hvj
        rcases @LE.le.lt_or_eq _ P _ _ hle with hlt | heq
        · exact hmin (t j) ⟨j, hgj, rfl⟩ hlt
        · exact hji (hinj heq.symm)
      simp [hz]
  · intro h
    exact absurd (Finset.mem_univ i) h
