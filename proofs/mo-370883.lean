import OMAStatements.S_mo_370883
import Mathlib

open Polynomial

/-- The general element of the plane. -/
def OMA.E370883 (c d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![c, d, 0; d, -c, 0; 0, 0, 0]

theorem OMA.char370883 (c d r : ℝ) (hr : r ^ 2 = c ^ 2 + d ^ 2) :
    (OMA.E370883 c d).charpoly = (X - C (-r)) * (X - C 0) * (X - C r) := by
  apply Polynomial.funext
  intro t
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [OMA.E370883]
  linear_combination t * hr

theorem OMA.mem370883 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A ∈ Submodule.span ℝ ({OMA.E370883 1 0, OMA.E370883 0 1} : Set (Matrix (Fin 3) (Fin 3) ℝ))
      ↔ ∃ c d : ℝ, A = OMA.E370883 c d := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨c, d, rfl⟩
    refine ⟨c, d, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.E370883]
  · rintro ⟨c, d, rfl⟩
    refine ⟨c, d, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.E370883]

theorem OMA.solution : type_of% @OMA.S_mo_370883.main := by
  refine ⟨Submodule.span ℝ {OMA.E370883 1 0, OMA.E370883 0 1}, ?_, ?_, ?_⟩
  · have hli : LinearIndependent ℝ ![OMA.E370883 1 0, OMA.E370883 0 1] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have h00 := congrFun (congrFun hst 0) 0
      have h01 := congrFun (congrFun hst 0) 1
      simp [OMA.E370883] at h00 h01
      exact ⟨h00, h01⟩
    have hr : Set.range ![OMA.E370883 1 0, OMA.E370883 0 1]
        = ({OMA.E370883 1 0, OMA.E370883 0 1} : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
      ext x
      simp
      exact or_comm
    rw [← hr, finrank_span_eq_card hli]
    simp
  · intro A hA
    obtain ⟨c, d, rfl⟩ := (OMA.mem370883 A).1 hA
    constructor
    · show (OMA.E370883 c d).transpose = OMA.E370883 c d
      ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.E370883, Matrix.transpose_apply]
    · simp [OMA.E370883, Matrix.trace, Fin.sum_univ_three]
  · intro A hA hA0
    obtain ⟨c, d, rfl⟩ := (OMA.mem370883 A).1 hA
    have hpos : 0 < c ^ 2 + d ^ 2 := by
      by_contra hle
      have hc : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
      have hd : d = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
      apply hA0
      rw [hc, hd]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.E370883]
    refine ⟨-Real.sqrt (c ^ 2 + d ^ 2), 0, Real.sqrt (c ^ 2 + d ^ 2),
      by linarith [Real.sqrt_pos.2 hpos], Real.sqrt_pos.2 hpos, ?_⟩
    exact OMA.char370883 c d _ (Real.sq_sqrt hpos.le)
