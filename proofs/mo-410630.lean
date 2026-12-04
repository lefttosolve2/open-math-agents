import OMAStatements.S_mo_410630

namespace OMA.S_mo_410630

def twoGrades (f : ℤ →+ ℤ) (r : ℕ) : ℤ →+ ℤ :=
  if r = 1 then f else if r = 2 then AddMonoidHom.id ℤ - f else 0

theorem twoGrades_a6 (f : ℤ →+ ℤ) : A6 ℤ (twoGrades f) := by
  have vanishes (A : ℤ) (r : ℕ) (hr : 3 ≤ r) : twoGrades f r A = 0 := by
    simp [twoGrades, show r ≠ 1 by omega, show r ≠ 2 by omega]
  refine ⟨fun A => ⟨3, vanishes A⟩, ?_, ?_⟩
  · intro A N hN
    calc
      A = ∑ r ∈ Finset.range 3, twoGrades f r A := by
        simp [Finset.sum_range_succ, twoGrades]
      _ = ∑ r ∈ Finset.range N, twoGrades f r A := by
        rcases le_total N 3 with h | h
        · symm
          apply Finset.sum_subset (Finset.range_mono h)
          intro r _ hr
          exact hN r (by simpa only [Finset.mem_range, not_lt] using hr)
        · apply Finset.sum_subset (Finset.range_mono h)
          intro r _ hr
          exact vanishes A r (by simpa only [Finset.mem_range, not_lt] using hr)
  · intro lam hlam A r
    have hl : lam = 0 := by simpa [twoGrades] using hlam.symm
    subst lam
    simp

theorem singleGrade_apply (r : ℕ) (A : ℤ) :
    twoGrades (AddMonoidHom.id ℤ) r A = if r = 1 then A else 0 := by
  by_cases hr : r = 1 <;> simp [twoGrades, hr]

theorem singleGrade_unique : Unique ℤ (twoGrades (AddMonoidHom.id ℤ)) := by
  intro A N B hB hA r hr
  have hzero (i : ℕ) (hi : i ≠ 1) : B i = 0 := by
    obtain ⟨x, hx⟩ := hB i
    rw [← hx, singleGrade_apply, if_neg hi]
  by_cases h : r = 1
  · subst r
    have hsum : (∑ i ∈ Finset.range N, B i) = B 1 := by
      apply Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr hr)
      intro i _ hi
      exact hzero i hi
    simpa [singleGrade_apply] using (hA.trans hsum).symm
  · simp [singleGrade_apply, h, hzero r h]

end OMA.S_mo_410630

open OMA.S_mo_410630

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410630.main) := by
  intro h
  rcases h with h | h | h
  · let f : ℤ →+ ℤ := AddMonoidHom.id ℤ + AddMonoidHom.id ℤ
    let x (r : ℕ) : ℤ := if r = 1 then 1 else 2
    let B (r : ℕ) : ℤ := twoGrades f r (x r)
    have hsum : (0 : ℤ) = ∑ r ∈ Finset.range 3, B r := by
      norm_num [Finset.sum_range_succ, B, f, x, twoGrades]
    have hB := h ℤ (twoGrades f) (twoGrades_a6 f) 0 3 B
      (fun r => ⟨x r, rfl⟩) hsum 1 (by omega)
    norm_num [B, f, x, twoGrades] at hB
  · obtain ⟨x, hx⟩ := h ℤ _ (twoGrades_a6 _) singleGrade_unique
    norm_num [singleGrade_apply] at hx
  · have hq := h ℤ _ (twoGrades_a6 _) singleGrade_unique
    have hOne := hq 1 (by omega) 1 ⟨1, by simp [singleGrade_apply]⟩ (fun A r => by simp)
    exact one_ne_zero hOne
