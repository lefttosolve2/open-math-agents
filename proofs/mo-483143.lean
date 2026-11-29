import OMAStatements.S_mo_483143

open OMA.S_mo_483143

theorem OMA.solution : type_of% @OMA.S_mo_483143.main := by
  intro n F _ A hA
  classical
  have hpos : 0 < (below F A).card := Finset.card_pos.mpr
    ⟨A, Finset.mem_filter.mpr ⟨hA, Finset.Subset.rfl⟩⟩
  unfold q coInformation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hSA := Finset.mem_powerset.mp hS
  have silent (B : Finset (Fin n)) (hB : B ⊆ A) : Disjoint (A \ S) B ↔ B ⊆ S := by
    rw [Finset.disjoint_left]
    constructor
    · intro h i hi
      by_contra hn
      exact h (Finset.mem_sdiff.mpr ⟨hB hi, hn⟩) hi
    · intro h i hi hb
      exact (Finset.mem_sdiff.mp hi).2 (h hb)
  have leaf (B : Finset (Fin n)) (hb : B ∈ below F A) :
      (below F A).filter (fun C => report (A \ S) C = report (A \ S) B) =
      if B ⊆ S then below F S else {B} := by
    have hBA := (Finset.mem_filter.mp hb).2
    by_cases hbs : B ⊆ S
    · rw [if_pos hbs]
      ext C
      by_cases hca : C ⊆ A
      · simp [below, report, silent C hca, silent B hBA, hbs, hca]
      · have hcs : ¬ C ⊆ S := fun hc => hca (hc.trans hSA)
        simp [below, hca, hcs]
    · rw [if_neg hbs]
      ext C
      by_cases hc : C = B
      · subst C
        simp [hb]
      · simp [report, silent B hBA, hbs, hc, ite_eq_iff]
  have summands : (∑ B ∈ below F A,
      Real.logb 2 (((below F A).filter (fun C => report (A \ S) C = report (A \ S) B)).card)) =
      (below F S).card * Real.logb 2 (below F S).card := by
    trans ∑ B ∈ below F A, if B ⊆ S then Real.logb 2 (below F S).card else 0
    · apply Finset.sum_congr rfl
      intro B hb
      rw [leaf B hb]
      split <;> simp_all
    · rw [← Finset.sum_filter]
      have heq : (below F A).filter (· ⊆ S) = below F S := by
        ext x
        simp only [below, Finset.mem_filter]
        grind
      simp [heq]
  unfold conditionalBits
  rw [summands]
  have hne : ((below F A).card : ℝ) ≠ 0 := by positivity
  field_simp
