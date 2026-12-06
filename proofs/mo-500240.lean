import OMAStatements.S_mo_500240
import Mathlib

open OMA.S_mo_500240

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500240.main) := by
  intro h
  obtain ⟨p, hp, q, hq, hmax, hpc, hqc⟩ :=
    h {(5, 0), (-3, 4), (-3, -4), (-4, 0)} ⟨(5, 0), by simp⟩ (0, 0) 5
      ⟨by rintro _ h; simp at h; rcases h with rfl | rfl | rfl | rfl <;>
            (rw [edist2, Real.sqrt_le_iff]; norm_num),
       by intro c r hc
          have ⟨hr, h1⟩ := Real.sqrt_le_iff.mp (hc (5, 0) (by simp))
          have h2 := (Real.sqrt_le_iff.mp (hc (-3, 4) (by simp))).2
          have h3 := (Real.sqrt_le_iff.mp (hc (-3, -4) (by simp))).2
          nlinarith [sq_nonneg c.1, sq_nonneg c.2]⟩
  have hAD := (Real.sqrt_le_sqrt_iff (by positivity)).mp (hmax (5, 0) (by simp) (-4, 0) (by simp))
  rw [edist2, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)] at hpc hqc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num at hpc
  all_goals rcases hq with rfl | rfl | rfl | rfl <;> norm_num at hqc
  all_goals norm_num at hAD
