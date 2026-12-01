import OMAStatements.S_mo_409105
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_409105.main := by
  have coord (a x : Fin 2 → ℝ) (r : ℝ) (hr : 0 ≤ r) : a ∈ Metric.closedBall x r ↔ ∀ i, |a i - x i| ≤ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr]
    rfl
  ext y
  constructor
  · intro h
    apply h 0 1
    intro a ha
    change |a 0| + |a 1| ≤ 1 at ha
    apply (coord _ _ _ (by norm_num)).2
    intro i
    fin_cases i <;> simp <;> linarith [abs_nonneg (a 0), abs_nonneg (a 1)]
  · intro hy x r h
    have hz : (0 : Fin 2 → ℝ) ∈ Metric.closedBall x r := h (by norm_num)
    have hr := dist_nonneg.trans (Metric.mem_closedBall.mp hz)
    apply (coord _ _ _ hr).2
    intro i
    let a : Fin 2 → ℝ := fun j => if j = i then y i else 0
    have hb := (coord _ _ _ (by norm_num : (0:ℝ) ≤ 1)).1 hy i
    simp at hb
    have ha : |a 0| + |a 1| ≤ 1 := by
      fin_cases i <;> simpa [a] using hb
    have hh := (coord _ _ _ hr).1 (h (show a ∈ {b : Fin 2 → ℝ | |b 0| + |b 1| ≤ 1} from ha)) i
    simpa [a] using hh