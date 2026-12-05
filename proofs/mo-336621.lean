import OMAStatements.S_mo_336621
import Mathlib

open OMA.S_mo_336621

/-- A tripod with three nonempty arms has no resolution fan: the centre has three
neighbours, but in a chain of rays a vertex has at most one neighbour on each side. -/
theorem OMA.aux_no_fan (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ¬ HasResolutionFan a b c := by
  rintro ⟨lo, hi, rays, _, _, e, he⟩
  have hm : ∀ i : Fin 3, (some (i, 0) : Vertex a b c) ∈ vertices a b c := by
    intro i
    show (0:ℕ) < armLength a b c i
    fin_cases i <;> simpa [armLength]
  let c0 : vertices a b c := ⟨none, trivial⟩
  let v : Fin 3 → vertices a b c := fun i => ⟨some (i, 0), hm i⟩
  have hadj : ∀ i, c0 ≠ v i ∧ ¬ ∃ r ∈ rays,
      (e c0).val < r ∧ r < (e (v i)).val ∨ (e (v i)).val < r ∧ r < (e c0).val := by
    intro i
    exact (he c0 (v i)).mp (by show (0:ℕ) = 0; rfl)
  have hvne : ∀ i j : Fin 3, i ≠ j → (e (v i)).val ≠ (e (v j)).val := by
    intro i j hij h
    have h1 : v i = v j := e.injective (Subtype.ext h)
    have h2 : (some (i, 0) : Vertex a b c) = some (j, 0) := congrArg Subtype.val h1
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h2
    exact hij h2
  have h0ne : ∀ i, (e (v i)).val ≠ (e c0).val := by
    intro i h
    exact (hadj i).1 (e.injective (Subtype.ext h)).symm
  have hlow : ∀ i j : Fin 3, i ≠ j →
      ¬ ((e (v i)).val < (e c0).val ∧ (e (v j)).val < (e c0).val) := by
    rintro i j hij ⟨hi', hj'⟩
    rcases lt_or_gt_of_ne (hvne i j hij) with h | h
    · exact (hadj i).2 ⟨(e (v j)).val, (e (v j)).2, Or.inr ⟨h, hj'⟩⟩
    · exact (hadj j).2 ⟨(e (v i)).val, (e (v i)).2, Or.inr ⟨h, hi'⟩⟩
  have hhigh : ∀ i j : Fin 3, i ≠ j →
      ¬ ((e c0).val < (e (v i)).val ∧ (e c0).val < (e (v j)).val) := by
    rintro i j hij ⟨hi', hj'⟩
    rcases lt_or_gt_of_ne (hvne i j hij) with h | h
    · exact (hadj j).2 ⟨(e (v i)).val, (e (v i)).2, Or.inl ⟨hi', h⟩⟩
    · exact (hadj i).2 ⟨(e (v j)).val, (e (v j)).2, Or.inl ⟨hj', h⟩⟩
  rcases lt_or_gt_of_ne (h0ne 0) with a0 | a0 <;>
    rcases lt_or_gt_of_ne (h0ne 1) with a1 | a1 <;>
    rcases lt_or_gt_of_ne (h0ne 2) with a2 | a2 <;>
    first
      | exact hlow 0 1 (by decide) ⟨a0, a1⟩
      | exact hlow 0 2 (by decide) ⟨a0, a2⟩
      | exact hlow 1 2 (by decide) ⟨a1, a2⟩
      | exact hhigh 0 1 (by decide) ⟨a0, a1⟩
      | exact hhigh 0 2 (by decide) ⟨a0, a2⟩
      | exact hhigh 1 2 (by decide) ⟨a1, a2⟩

theorem OMA.solution : type_of% @OMA.S_mo_336621.main := by
  refine ⟨fun n hn => OMA.aux_no_fan 1 1 (n-3) one_pos one_pos (by omega),
    OMA.aux_no_fan 1 2 2 (by norm_num) (by norm_num) (by norm_num),
    OMA.aux_no_fan 1 2 3 (by norm_num) (by norm_num) (by norm_num),
    OMA.aux_no_fan 1 2 4 (by norm_num) (by norm_num) (by norm_num)⟩
