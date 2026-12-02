import OMAStatements.S_mo_230406
import Mathlib

namespace W259B

open Matrix

variable {R : Type*} [CommRing R]

lemma inv_val (g : GL (Fin 2) R) (Y : Matrix (Fin 2) (Fin 2) R) (h : g.val * Y = 1) :
    (g⁻¹).val = Y := by
  calc (g⁻¹).val = (g⁻¹).val * (g.val * Y) := by rw [h, mul_one]
    _ = Y := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

lemma det_unit (g : GL (Fin 2) R) : ∃ u, g.val.det * u = 1 :=
  ⟨(g⁻¹).val.det, by rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]⟩

def D (ε : R) : Subgroup (GL (Fin 2) R) where
  carrier := {g | ∃ a b : R, g.val = !![a, b * ε; b, a] ∨ g.val = !![a, b * ε; -b, -a]}
  one_mem' := ⟨1, 0, Or.inl (by ext i j; fin_cases i <;> fin_cases j <;> simp)⟩
  mul_mem' := by
    rintro x y ⟨a, b, hx | hx⟩ ⟨c, d, hy | hy⟩
    · refine ⟨a * c + b * d * ε, a * d + b * c, Or.inl ?_⟩
      rw [Units.val_mul, hx, hy]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · refine ⟨a * c - b * d * ε, a * d - b * c, Or.inr ?_⟩
      rw [Units.val_mul, hx, hy]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · refine ⟨a * c + b * d * ε, a * d + b * c, Or.inr ?_⟩
      rw [Units.val_mul, hx, hy]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · refine ⟨a * c - b * d * ε, a * d - b * c, Or.inl ?_⟩
      rw [Units.val_mul, hx, hy]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  inv_mem' := by
    rintro x ⟨a, b, hx | hx⟩
    · obtain ⟨u, hu⟩ := det_unit x
      rw [hx, det_fin_two_of] at hu
      refine ⟨u * a, -(u * b), Or.inl ?_⟩
      apply inv_val
      rw [hx]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination hu
    · obtain ⟨u, hu⟩ := det_unit x
      rw [hx, det_fin_two_of] at hu
      refine ⟨-(u * a), -(u * b), Or.inr ?_⟩
      apply inv_val
      rw [hx]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination hu

lemma memD (ε : R) (g : GL (Fin 2) R) (hg : g ∈ D ε) : ∃ a b u : R, (a ^ 2 - ε * b ^ 2) * u = 1 ∧
    ((g.val = !![a, b * ε; b, a] ∧ (g⁻¹).val = !![u * a, -(u * b) * ε; -(u * b), u * a]) ∨
     (g.val = !![a, b * ε; -b, -a] ∧ (g⁻¹).val = !![u * a, u * b * ε; -(u * b), -(u * a)])) := by
  obtain ⟨a, b, hx | hx⟩ := hg
  · obtain ⟨u, hu⟩ := det_unit g
    rw [hx, det_fin_two_of] at hu
    refine ⟨a, b, u, by linear_combination hu, Or.inl ⟨hx, ?_⟩⟩
    apply inv_val
    rw [hx]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination hu
  · obtain ⟨u, hu⟩ := det_unit g
    rw [hx, det_fin_two_of] at hu
    refine ⟨a, b, -u, by linear_combination hu, Or.inr ⟨hx, ?_⟩⟩
    apply inv_val
    rw [hx]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination hu

def K (ε : R) : Subgroup (GL (Fin 2) R) where
  carrier := {g | ∃ a b u : R, (a ^ 2 - ε * b ^ 2) * u = 1 ∧
        g.val = !![u * (a ^ 2 + ε * b ^ 2), u * (2 * a * b) * ε;
                   u * (2 * a * b), u * (a ^ 2 + ε * b ^ 2)]}
  one_mem' := ⟨1, 0, 1, by ring, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  mul_mem' := by
    rintro x y ⟨a, b, u, hu, hx⟩ ⟨c, d, v, hv, hy⟩
    refine ⟨a * c + b * d * ε, a * d + b * c, u * v, ?_, ?_⟩
    · linear_combination ((c ^ 2 - ε * d ^ 2) * v) * hu + hv
    · rw [Units.val_mul, hx, hy]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  inv_mem' := by
    rintro x ⟨a, b, u, hu, hx⟩
    refine ⟨a, -b, u, by linear_combination hu, ?_⟩
    apply inv_val
    rw [hx]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
      | ring1
      | linear_combination (u * (a ^ 2 - ε * b ^ 2) + 1) * hu
      | linear_combination -(u * (a ^ 2 - ε * b ^ 2) + 1) * hu

lemma comm_le (ε : R) : ⁅D ε, D ε⁆ ≤ K ε := by
  rw [Subgroup.commutator_le]
  intro x hx y hy
  obtain ⟨a, b, u, hu, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩⟩ := memD ε x hx <;>
  obtain ⟨c, d, v, hv, ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩⟩ := memD ε y hy
  · refine ⟨1, 0, 1, by ring, ?_⟩
    rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, hx1, hx2, hy1, hy2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
      | ring1
      | linear_combination ((c ^ 2 - ε * d ^ 2) * v) * hu + hv
      | linear_combination ((a ^ 2 - ε * b ^ 2) * u) * hv + hu
  · refine ⟨a, b, u, hu, ?_⟩
    rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, hx1, hx2, hy1, hy2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
      | linear_combination (u * (a ^ 2 + ε * b ^ 2)) * hv
      | linear_combination (u * (2 * a * b * ε)) * hv
      | linear_combination (u * (2 * a * b)) * hv
      | linear_combination (-u * (a ^ 2 + ε * b ^ 2)) * hv
      | linear_combination (-u * (2 * a * b * ε)) * hv
      | linear_combination (-u * (2 * a * b)) * hv
  · refine ⟨c, -d, v, by linear_combination hv, ?_⟩
    rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, hx1, hx2, hy1, hy2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
      | linear_combination (v * (c ^ 2 + ε * d ^ 2)) * hu
      | linear_combination (v * (2 * c * d * ε)) * hu
      | linear_combination (v * (2 * c * d)) * hu
      | linear_combination (-v * (c ^ 2 + ε * d ^ 2)) * hu
      | linear_combination (-v * (2 * c * d * ε)) * hu
      | linear_combination (-v * (2 * c * d)) * hu
  · refine ⟨a * c - b * d * ε, a * d - b * c, u * v, ?_, ?_⟩
    · linear_combination ((c ^ 2 - ε * d ^ 2) * v) * hu + hv
    · rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, hx1, hx2, hy1, hy2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end W259B

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_230406.main := by
  intro p n _ ε g
  constructor
  · intro hg
    have h1 : OMA.S_mo_230406.H ε ≤ W259B.D ε := Subgroup.closure_le _ |>.mpr (fun x hx => hx)
    exact W259B.comm_le ε (Subgroup.commutator_mono h1 h1 hg)
  · rintro ⟨a, b, u, hu, hg⟩
    let z : GL (Fin 2) (ZMod (p ^ n)) := ⟨!![a, b * ε; b, a], !![u * a, -(u * b) * ε; -(u * b), u * a],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          first | ring1 | linear_combination hu,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          first | ring1 | linear_combination hu⟩
    let s : GL (Fin 2) (ZMod (p ^ n)) := ⟨!![1, 0 * ε; -0, -1], !![1, 0 * ε; -0, -1],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    have hz : z ∈ OMA.S_mo_230406.H ε := Subgroup.subset_closure ⟨a, b, Or.inl rfl⟩
    have hs : s ∈ OMA.S_mo_230406.H ε := Subgroup.subset_closure ⟨1, 0, Or.inr rfl⟩
    have hc := Subgroup.commutator_mem_commutator hz hs
    convert hc using 1
    apply Units.ext
    rw [hg, commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul]
    simp only [z, s, Units.inv_mk]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
