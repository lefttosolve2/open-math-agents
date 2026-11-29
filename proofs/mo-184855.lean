import OMAStatements.S_mo_184855
import Mathlib

namespace OMA.P184855

open Set MeasureTheory

/-- The one-dimensional set `(-1,1) \ {0}`. -/
def S : Set ℝ := Ioo (-1) 1 \ {0}

theorem S_open : IsOpen S := isOpen_Ioo.sdiff isClosed_singleton

theorem closure_S_sub : closure S ⊆ Icc (-1) 1 :=
  closure_minimal (fun x hx => Ioo_subset_Icc_self hx.1) isClosed_Icc

theorem Ioo_sub_closure_S : Ioo (-1 : ℝ) 1 ⊆ closure S := by
  intro x hx
  rcases lt_trichotomy x 0 with h | h | h
  · exact subset_closure ⟨hx, ne_of_lt h⟩
  · subst h
    have h1 : (0 : ℝ) ∈ closure (Ioo 0 1) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact ⟨le_rfl, by norm_num⟩
    refine closure_mono ?_ h1
    intro y hy
    exact ⟨⟨by linarith [hy.1], hy.2⟩, ne_of_gt hy.1⟩
  · exact subset_closure ⟨hx, ne_of_gt h⟩

theorem zero_mem_frontier_S : (0 : ℝ) ∈ frontier S := by
  refine ⟨Ioo_sub_closure_S ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [S_open.interior_eq]
  exact fun h => h.2 rfl

theorem zero_not_mem_frontier_closure_S : (0 : ℝ) ∉ frontier (closure S) := by
  intro h
  apply h.2
  exact interior_maximal Ioo_sub_closure_S isOpen_Ioo ⟨by norm_num, by norm_num⟩

theorem frontier_S_sub : frontier S ⊆ ({-1, 0, 1} : Set ℝ) := by
  intro x hx
  have h1 := closure_S_sub hx.1
  have h2 : x ∉ S := by
    intro hs; exact hx.2 (by rw [S_open.interior_eq]; exact hs)
  simp only [S, mem_sdiff, mem_Ioo, mem_singleton_iff, not_and, not_not] at h2
  simp only [mem_insert_iff, mem_singleton_iff]
  rcases h1 with ⟨h1, h1'⟩
  rcases eq_or_lt_of_le h1 with h | h
  · left; exact h.symm
  rcases eq_or_lt_of_le h1' with h' | h'
  · right; right; exact h'
  · right; left; exact h2 ⟨h, h'⟩

/-- Evaluation at the only coordinate of `Fin 1 → ℝ`. -/
def ev : (Fin 1 → ℝ) → ℝ := fun x => x 0

theorem ev_cont : Continuous ev := continuous_apply 0

theorem ev_open : IsOpenMap ev := isOpenMap_eval 0

theorem ev_surj : Function.Surjective ev := fun y => ⟨fun _ => y, rfl⟩

/-- The counterexample in `ℝ^1`. -/
def A : Set (Fin 1 → ℝ) := ev ⁻¹' S

theorem frontier_A : frontier A = ev ⁻¹' frontier S :=
  (ev_open.preimage_frontier_eq_frontier_preimage ev_cont S).symm

theorem closure_A : closure A = ev ⁻¹' closure S :=
  (ev_open.preimage_closure_eq_closure_preimage ev_cont S).symm

theorem frontier_closure_A : frontier (closure A) = ev ⁻¹' frontier (closure S) := by
  rw [closure_A]
  exact (ev_open.preimage_frontier_eq_frontier_preimage ev_cont _).symm

theorem A_bounded : Bornology.IsBounded A := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun x hx => ?_⟩
  have hx' : x 0 ∈ Ioo (-1 : ℝ) 1 := hx.1
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨hx'.1.le, hx'.2.le⟩

theorem A_null : volume (frontier A) = 0 := by
  rw [frontier_A]
  have hfin : (frontier S).Finite := (toFinite ({-1, 0, 1} : Set ℝ)).subset frontier_S_sub
  have h0 : volume (frontier S) = 0 := hfin.measure_zero _
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have : ev ⁻¹' frontier S = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' frontier S := rfl
  rw [this]
  exact (hmp.measure_preimage hfin.measurableSet.nullMeasurableSet).trans h0

end OMA.P184855

open OMA.P184855 OMA.S_mo_184855 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184855.main) := by
  intro h
  have h1 := h 1 A ⟨A_bounded, A_null⟩
  rw [frontier_A, frontier_closure_A] at h1
  have h2 := (Set.preimage_injective.mpr ev_surj) h1
  exact zero_not_mem_frontier_closure_S (h2 ▸ zero_mem_frontier_S)
