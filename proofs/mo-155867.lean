import OMAStatements.S_mo_155867
import Mathlib
open OMA.S_mo_155867
private theorem ple (l : List E) (x : E) {a : ℝ} (ha : 0 ≤ a) : peak l x ≤ a ↔ ∀ u ∈ l, |inner ℝ u x| ≤ a := by
  induction l with
  | nil => simp [peak,ha]
  | cons u l ih => simpa [peak, max_le_iff] using (and_congr_right (a := |inner ℝ u x| ≤ a) fun _ => ih)
private theorem scale (l : List E) (x : E) (t : ℝ) (ht : 0 ≤ t) : peak l (t • x) = t * peak l x := by
  induction l with
  | nil => simp [peak]
  | cons u l ih =>
    change max |inner ℝ u (t • x)| (peak l (t • x)) = t * max |inner ℝ u x| (peak l x)
    rw [ih, real_inner_smul_right, abs_mul, abs_of_nonneg ht, mul_max_of_nonneg _ _ ht]
private theorem peakNN (l : List E) (x : E) : 0 ≤ peak l x := by
  induction l with
  | nil => exact le_rfl
  | cons u l ih => exact ih.trans (le_max_right _ _)
theorem OMA.solution : type_of% @OMA.S_mo_155867.main := by
  intro p k Q r hr
  constructor
  · intro h x
    have test (a : ℝ) (ha : 0 < a) : p x ≤ a ↔ peak (normals k) (Q x) / r ≤ a := by
      have H := (h (a⁻¹ • x)).trans (ple _ _ hr.le).symm
      rw [map_smul Q, scale _ _ _ (inv_nonneg.mpr ha.le), map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_le_iff₀ ha, inv_mul_le_iff₀ ha] at H
      simpa [div_le_iff₀ hr, mul_comm] using H
    have nn := div_nonneg (peakNN (normals k) (Q x)) hr.le
    have pn := apply_nonneg p x
    apply le_antisymm <;> by_contra! hh
    · have := (test ((p x + peak (normals k) (Q x) / r)/2) (by linarith)).2 (by linarith)
      linarith
    · have := (test ((p x + peak (normals k) (Q x) / r)/2) (by linarith)).1 (by linarith)
      linarith
  · intro h x
    rw [h, div_le_iff₀ hr, one_mul, ple _ _ hr.le]
