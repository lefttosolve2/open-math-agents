import OMAStatements.S_mo_480950

open OMA.S_mo_480950
open scoped BigOperators

namespace OMA.Mo480950Witness

/-- Label the parallel lines in each of the four directions of the affine plane
over the field with three elements. Coordinate index `i` represents `(i % 3, i / 3)`. -/
private def lineLabel (k : Fin 4) (i : Fin 9) : ZMod 3 :=
  let x : ZMod 3 := (i.val % 3 : ℕ)
  let y : ZMod 3 := (i.val / 3 : ℕ)
  if k = 0 then x else if k = 1 then y else if k = 2 then y - x else y + x

private theorem directionExists :
    ∀ i j : Fin 9, i ≠ j → ∃ k : Fin 4, lineLabel k i = lineLabel k j := by
  decide

private theorem directionUnique :
    ∀ i j : Fin 9, i ≠ j → ∀ k l : Fin 4,
      lineLabel k i = lineLabel k j → lineLabel l i = lineLabel l j → k = l := by
  decide

private theorem directionNonempty :
    ∀ k : Fin 4, ∃ i j : Fin 9, i ≠ j ∧ lineLabel k i = lineLabel k j := by
  decide

private def part (k : Fin 4) : Set (Fin 9 → ℝ) :=
  {v | ∃ i j : Fin 9, i ≠ j ∧ lineLabel k i = lineLabel k j ∧ v = rootVector i j}

/-- Sum the coordinates along one line. -/
private noncomputable def lineSum (k : Fin 4) (a : ZMod 3) : (Fin 9 → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => lineLabel k i = a), LinearMap.proj i

private theorem lineSum_single (k : Fin 4) (a : ZMod 3) (i : Fin 9) :
    lineSum k a (Pi.single i (1 : ℝ)) = if lineLabel k i = a then 1 else 0 := by
  simp [lineSum, LinearMap.sum_apply]

private theorem span_le_lineSum_ker (k : Fin 4) (a : ZMod 3) :
    Submodule.span ℝ (part k) ≤ LinearMap.ker (lineSum k a) := by
  rw [Submodule.span_le]
  rintro _ ⟨i, j, _, hlabel, rfl⟩
  simp [LinearMap.mem_ker, rootVector, lineSum_single, hlabel]

/-- A root with endpoints on different lines has line sum one on the first line. -/
private theorem sameLine_of_mem_span {k : Fin 4} {i j : Fin 9}
    (hv : rootVector i j ∈ Submodule.span ℝ (part k)) :
    lineLabel k i = lineLabel k j := by
  by_contra h
  have hz := LinearMap.mem_ker.mp (span_le_lineSum_ker k (lineLabel k i) hv)
  simp [rootVector, lineSum_single, Ne.symm h] at hz

private theorem part_subset_roots (k : Fin 4) : part k ⊆ roots 8 := by
  rintro _ ⟨i, j, hij, _, rfl⟩
  exact ⟨i, j, hij, rfl⟩

private theorem four_admissible : 4 ∈ admissibleSizes 8 := by
  refine ⟨by decide, part, ?_, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨i, j, hij, hlabel⟩ := directionNonempty k
    exact ⟨rootVector i j, i, j, hij, hlabel, rfl⟩
  · intro k l hkl
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨i, j, hij, hlabel, rfl⟩ hl
    exact hkl (directionUnique i j hij k l hlabel
      (sameLine_of_mem_span (Submodule.subset_span hl)))
  · apply Set.Subset.antisymm
    · intro v hv
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
      exact part_subset_roots k hk
    · rintro _ ⟨i, j, hij, rfl⟩
      obtain ⟨k, hlabel⟩ := directionExists i j hij
      exact Set.mem_iUnion.mpr ⟨k, i, j, hij, hlabel, rfl⟩
  · intro k
    apply Set.Subset.antisymm
    · intro v hv
      exact ⟨part_subset_roots k hv, Submodule.subset_span hv⟩
    · rintro _ ⟨⟨i, j, hij, rfl⟩, hv⟩
      exact ⟨i, j, hij, sameLine_of_mem_span hv, rfl⟩

end OMA.Mo480950Witness

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480950.main) := by
  intro claim
  have hmin := (claim 8 (by decide)).2 OMA.Mo480950Witness.four_admissible
  have hfalse : 6 ≤ (4 : ℕ) := hmin
  exact (by decide : ¬ (6 ≤ (4 : ℕ))) hfalse
