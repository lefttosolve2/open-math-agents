import OMAStatements.S_mo_514771
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Proof of `mo-514771`

We construct two 2-by-2 linear matrix families `famA` and `famB` over `ℂ`, each with a valid
entry-labeling pattern (`HasPattern`), whose single-matrix generic rank is 1 (for all `p ≠ 0`),
while their horizontal concatenations `fromCols (A p) (A q)` and `fromCols (B p) (B q)` have
generic ranks 1 and 2 respectively (whenever `p 0 * q 1 - p 1 * q 0 ≠ 0`).

Specifically:
- `famA p = !![p 0, p 1; 0, 0]`: its second row is identically zero, so both `famA p` and
  `fromCols (famA p) (famA q)` have range contained in `span ℂ {![1, 0]}` and rank 1.
- `famB p = !![p 0, 0; p 1, 0]`: its second column is zero, so `famB p` has range `span ℂ {p}`
  and rank 1 for `p ≠ 0`; meanwhile `fromCols (famB p) (famB q)` contains `p` and `q` as columns,
  so by Cramer's rule its column space is all of `Fin 2 → ℂ` and its rank is 2.
-/

open Matrix

namespace OMA.S_mo_514771

private def famA : Family where
  toFun p := !![p 0, p 1; 0, 0]
  map_add' p q := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c p := by ext i j; fin_cases i <;> fin_cases j <;> simp

private def famB : Family where
  toFun p := !![p 0, 0; p 1, 0]
  map_add' p q := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c p := by ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma hasPattern_famA : HasPattern famA := by
  refine ⟨![![some 0, some 1], ![none, none]], ?_, ?_, ?_⟩
  · intro p i j; fin_cases i <;> fin_cases j <;> simp [famA]
  · decide
  · decide

private lemma hasPattern_famB : HasPattern famB := by
  refine ⟨![![some 0, none], ![some 1, none]], ?_, ?_, ?_⟩
  · intro p i j; fin_cases i <;> fin_cases j <;> simp [famB]
  · decide
  · decide

private lemma one_le_rank_of_mulVec_ne_zero {α : Type*} [Fintype α]
    (M : Matrix (Fin 2) α ℂ) (x : α → ℂ) (hx : M.mulVec x ≠ 0) : 1 ≤ M.rank := by
  rw [Matrix.rank]
  exact Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨M.mulVec x, x, rfl⟩, fun h => hx (congrArg Subtype.val h)⟩)

private lemma rank_le_one_of_range_le_span {α : Type*} [Fintype α]
    (M : Matrix (Fin 2) α ℂ) (v : Fin 2 → ℂ)
    (h : ∀ x, M.mulVec x ∈ Submodule.span ℂ ({v} : Set (Fin 2 → ℂ))) : M.rank ≤ 1 := by
  have hle : LinearMap.range M.mulVecLin ≤ Submodule.span ℂ ({v} : Set (Fin 2 → ℂ)) := by
    rintro _ ⟨x, rfl⟩
    exact h x
  calc M.rank = Module.finrank ℂ (LinearMap.range M.mulVecLin) := rfl
    _ ≤ Module.finrank ℂ (Submodule.span ℂ ({v} : Set (Fin 2 → ℂ))) := Submodule.finrank_mono hle
    _ ≤ ({v} : Set (Fin 2 → ℂ)).toFinset.card := finrank_span_le_card ({v} : Set (Fin 2 → ℂ))
    _ = 1 := by simp

private lemma rank_eq_one_of_row1_zero {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix (Fin 2) α ℂ) (hrow : ∀ j, M 1 j = 0) (j0 : α) (hj0 : M 0 j0 ≠ 0) :
    M.rank = 1 := by
  apply le_antisymm
  · refine rank_le_one_of_range_le_span M ![1, 0] (fun x => ?_)
    have hmul : M.mulVec x = (M.mulVec x 0) • (![1, 0] : Fin 2 → ℂ) := by
      ext i
      fin_cases i
      · simp
      · simp [Matrix.mulVec, dotProduct, hrow]
    rw [hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · refine one_le_rank_of_mulVec_ne_zero M (Pi.single j0 1) ?_
    intro h0
    have h1 : M.mulVec (Pi.single j0 1) 0 = 0 := congrFun h0 0
    simp at h1
    exact hj0 h1

private lemma famA_rank (p : Parameters) (hp : p ≠ 0) : (famA p).rank = 1 := by
  by_cases h0 : p 0 = 0
  · have h1 : p 1 ≠ 0 := by
      intro h1
      apply hp
      ext i; fin_cases i <;> simp [h0, h1]
    exact rank_eq_one_of_row1_zero (famA p) (fun j => by fin_cases j <;> simp [famA]) 1 (by simpa [famA] using h1)
  · exact rank_eq_one_of_row1_zero (famA p) (fun j => by fin_cases j <;> simp [famA]) 0 (by simpa [famA] using h0)

private lemma famB_rank (p : Parameters) (hp : p ≠ 0) : (famB p).rank = 1 := by
  apply le_antisymm
  · refine rank_le_one_of_range_le_span (famB p) p (fun x => ?_)
    have hmul : (famB p).mulVec x = x 0 • p := by
      ext i; fin_cases i <;> simp [famB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    rw [hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · refine one_le_rank_of_mulVec_ne_zero (famB p) ![1, 0] ?_
    have hmul : (famB p).mulVec ![1, 0] = p := by
      ext i; fin_cases i <;> simp [famB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hmul]
    exact hp

private lemma fromCols_famA_rank (p q : Parameters) (hdet : p 0 * q 1 - p 1 * q 0 ≠ 0) :
    (fromCols (famA p) (famA q)).rank = 1 := by
  have hrow : ∀ j, fromCols (famA p) (famA q) 1 j = 0 := by
    rintro (j | j) <;> fin_cases j <;> simp [famA]
  by_cases h0 : p 0 = 0
  · have h1 : p 1 ≠ 0 := by
      intro h1
      exact hdet (by simp [h0, h1])
    exact rank_eq_one_of_row1_zero (fromCols (famA p) (famA q)) hrow (Sum.inl 1) (by simpa [famA] using h1)
  · exact rank_eq_one_of_row1_zero (fromCols (famA p) (famA q)) hrow (Sum.inl 0) (by simpa [famA] using h0)

private lemma fromCols_famB_rank (p q : Parameters) (hdet : p 0 * q 1 - p 1 * q 0 ≠ 0) :
    (fromCols (famB p) (famB q)).rank = 2 := by
  have hrange : LinearMap.range (fromCols (famB p) (famB q)).mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨Sum.elim ![(y 0 * q 1 - y 1 * q 0) / (p 0 * q 1 - p 1 * q 0), 0]
      ![(p 0 * y 1 - p 1 * y 0) / (p 0 * q 1 - p 1 * q 0), 0], ?_⟩
    ext i
    fin_cases i
    · simp [famB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet]
      ring
    · simp [famB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet]
      ring
  rw [Matrix.rank, hrange, finrank_top, Module.finrank_fin_fun]

end OMA.S_mo_514771

theorem OMA.solution : type_of% @OMA.S_mo_514771.main := by
  refine ⟨OMA.S_mo_514771.famA, OMA.S_mo_514771.famB,
    OMA.S_mo_514771.hasPattern_famA, OMA.S_mo_514771.hasPattern_famB, ?_, ?_⟩
  · intro p hp
    exact ⟨OMA.S_mo_514771.famA_rank p hp, OMA.S_mo_514771.famB_rank p hp⟩
  · intro p q hdet
    exact ⟨OMA.S_mo_514771.fromCols_famA_rank p q hdet, OMA.S_mo_514771.fromCols_famB_rank p q hdet⟩
