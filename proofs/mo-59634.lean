import OMAStatements.S_mo_59634
import Mathlib

namespace OMA.X_mo_59634

open OMA.S_mo_59634 MeasureTheory

lemma bal_iff (x : Fin 3 → ℝ) : balanced (id : Fin 3 → Fin 3) x ↔ ∀ t, x (t - 1) = x t := by
  unfold balanced
  simp

lemma free : freeCoordinates (id : Fin 3 → Fin 3) (![0] : Fin (3 + 1 - 3) → Fin 3) := by
  refine ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨fun _ => y 0, ?_, ?_⟩⟩
  · refine ⟨(bal_iff _).2 fun t => rfl, fun i => ?_⟩
    have : i = 0 := Subsingleton.elim _ _
    subst this; rfl
  · rintro x ⟨hb, hx⟩
    rw [bal_iff] at hb
    have h0 := hx 0
    simp only [Matrix.cons_val_fin_one] at h0
    have h1 := hb 1
    have h2 := hb 2
    simp at h1 h2
    funext j
    fin_cases j
    · simpa using h0
    · simp; rw [← h1]; simpa using h0
    · simp; rw [← h2, ← h1]; simpa using h0

lemma region_le : volume.real (region (id : Fin 3 → Fin 3) (![0] : Fin (3 + 1 - 3) → Fin 3)) ≤ 1 := by
  have hsub : region (id : Fin 3 → Fin 3) (![0] : Fin (3 + 1 - 3) → Fin 3) ⊆
      Set.Icc (0 : Fin (3 + 1 - 3) → ℝ) 1 := by
    rintro y ⟨x, hx, -, hxy⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [← hxy i]; exact hx.1 _
    · rw [← hxy i]; exact hx.2 _
  have hv : volume.real (Set.Icc (0 : Fin (3 + 1 - 3) → ℝ) 1) = 1 := by
    simp [Measure.real, Real.volume_Icc_pi]
  calc _ ≤ volume.real (Set.Icc (0 : Fin (3 + 1 - 3) → ℝ) 1) :=
        measureReal_mono hsub (by simp [Real.volume_Icc_pi])
    _ = 1 := hv

end OMA.X_mo_59634

open OMA.S_mo_59634 OMA.X_mo_59634 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59634.main) := by
  intro h
  have := h 3 3 id Function.surjective_id ![0] free
  have hv := region_le
  have hb : (6 * (((3 : ℕ) : ℝ) - 1) / (Real.pi * ((3 : ℕ) : ℝ))) ^ ((((3 : ℕ) : ℝ) - 1) / 2) =
      4 / Real.pi := by
    norm_num
    ring
  rw [hb] at this
  have hpi := Real.pi_lt_four
  have hpi0 := Real.pi_pos
  have : 4 / Real.pi ≤ 1 := le_trans this hv
  rw [div_le_one hpi0] at this
  linarith
