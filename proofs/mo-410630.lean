import OMAStatements.S_mo_410630

open OMA.S_mo_410630

namespace OMA.GradeExamples

-- Degrees zero and one act on the integers by -1 and 2, whose sum is 1.
private def overlap (r : ℕ) : ℤ →+ ℤ :=
  (if r = 0 then -(AddMonoidHom.id ℤ) else 0) +
  (if r = 1 then AddMonoidHom.id ℤ + AddMonoidHom.id ℤ else 0)

private lemma overlap_apply (r : ℕ) (x : ℤ) : overlap r x =
    (if r = 0 then -x else 0) + (if r = 1 then x+x else 0) := by
  by_cases h : r = 0 <;> by_cases h' : r = 1 <;> simp [overlap,h,h']

private lemma overlapAxioms : A6 ℤ overlap := by
  refine ⟨fun a => ⟨2, fun r hr => ?_⟩, ?_, ?_⟩
  · simp [overlap_apply, show r ≠ 0 by omega, show r ≠ 1 by omega]
  · intro a N ht
    by_cases h : 1 < N
    · simp [overlap_apply, Finset.sum_add_distrib, h, show 0 < N by omega]
    · have e := ht 1 (by omega)
      simp [overlap_apply] at e
      have : a = 0 := by omega
      simp [this]
  · intro lam h a r
    simp [overlap_apply] at h
    have : lam = 0 := by omega
    simp [this]

private lemma overlapNotUnique : ¬ Unique ℤ overlap := by
  intro hu
  let B := fun r : ℕ => if r = 0 then (2 : ℤ) else 0
  have hg (r : ℕ) : B r ∈ Grade ℤ overlap r := by
    by_cases h : r = 0
    · subst r
      exact ⟨-2, by norm_num [overlap_apply,B]⟩
    · exact ⟨0, by simp [B,h]⟩
  have he := hu 2 1 B hg (by simp [B]) 0 (by decide)
  norm_num [B,overlap_apply] at he

-- Putting the whole ring in degree one has unique components.
private def shifted (r : ℕ) : ℤ →+ ℤ := if r = 1 then AddMonoidHom.id ℤ else 0

private lemma shifted_apply (r : ℕ) (x : ℤ) : shifted r x = if r = 1 then x else 0 := by
  by_cases h : r = 1 <;> simp [shifted,h]

private lemma shiftedAxioms : A6 ℤ shifted := by
  refine ⟨fun a => ⟨2, fun r hr => ?_⟩, ?_, ?_⟩
  · simp [shifted_apply,show r ≠ 1 by omega]
  · intro a N ht
    by_cases h : 1 < N
    · simp [shifted_apply,h]
    · have e := ht 1 (by omega)
      simpa [shifted_apply,h] using e
  · intro lam h a r
    have : lam = 0 := by simpa [shifted_apply,eq_comm] using h
    simp [this]

private lemma shiftedUnique : Unique ℤ shifted := by
  intro a N B hg he j hj
  have hb (r : ℕ) : B r = if r = 1 then B 1 else 0 := by
    by_cases h : r = 1
    · simp [h]
    · obtain ⟨v,hv⟩ := hg r
      simpa [shifted_apply,h] using hv.symm
  by_cases h : j = 1
  · subst j
    calc
      B 1 = a := by
        rw [he]
        calc
          B 1 = ∑ r ∈ Finset.range N, (if r = 1 then B 1 else 0) := by simp [hj]
          _ = _ := Finset.sum_congr rfl (fun r _ => (hb r).symm)
      _ = shifted 1 a := by simp [shifted_apply]
  · simpa [shifted_apply,h] using hb j

end OMA.GradeExamples

open OMA.GradeExamples in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410630.main) := by
  rintro (h | h | h)
  · exact overlapNotUnique (h ℤ overlap overlapAxioms)
  · obtain ⟨v,hv⟩ := h ℤ shifted shiftedAxioms shiftedUnique
    simp [shifted_apply] at hv
  · have e := h ℤ shifted shiftedAxioms shiftedUnique 1 (by decide) 1
      ⟨1, by simp [shifted_apply]⟩ (by intro a s; simp)
    exact one_ne_zero e
