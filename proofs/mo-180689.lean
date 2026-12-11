import OMAStatements.S_mo_180689
import Mathlib

/-!
The statement is false: with no constraints (`m = 0`) in dimension `n = 1` the feasible set is
the whole line, the zero objective attains its minimum everywhere, but the line has no extreme
point (every `v` is the midpoint of `v + 1` and `v - 1`).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180689.main) := by
  intro hmain
  have hfeas : ∀ x : Fin 1 → ℝ,
      x ∈ OMA.S_mo_180689.feasible (0 : Matrix (Fin 0) (Fin 1) ℝ) 0 := fun x i => i.elim0
  obtain ⟨v, hv, -⟩ := hmain 0 1 0 0 0 ⟨0, hfeas 0, fun y _ => by simp⟩
  rw [mem_extremePoints] at hv
  have hseg : v ∈ openSegment ℝ (v + 1) (v - 1) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
    ring
  have h3 := congrFun (hv.2 (v + 1) (hfeas _) (v - 1) (hfeas _) hseg).1 0
  simp only [Pi.add_apply, Pi.one_apply] at h3
  linarith
