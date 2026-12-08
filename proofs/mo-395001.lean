import OMAStatements.S_mo_395001
import Mathlib

-- Problem: mo-395001
-- Upstream: https://mathoverflow.net/questions/395001
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux395001

open Polynomial OMA.S_mo_395001

/-- The swap matrix as an element of GL_2. -/
def w : GL2 :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

lemma ent_mul (g t : GL2) (i j : Fin 2) :
    ent (g * t) i j = ent g i 0 * ent t 0 j + ent g i 1 * ent t 1 j := by
  simp [ent, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

lemma ent_w : ent w 0 0 = 0 ∧ ent w 0 1 = 1 ∧ ent w 1 0 = 1 ∧ ent w 1 1 = 0 := by
  simp [ent, w]

lemma det_eq (g : GL2) : (g : Matrix (Fin 2) (Fin 2) ℂ).det
    = ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 := by
  simp [ent, Matrix.det_fin_two]

lemma det_ne (g : GL2) : (g : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 :=
  (Matrix.isUnits_det_units g).ne_zero

lemma ent_mul_w0 (g : GL2) (i : Fin 2) : ent (g * w) i 0 = ent g i 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := ent_w
  rw [ent_mul, h00, h10]; ring

lemma ent_mul_w1 (g : GL2) (i : Fin 2) : ent (g * w) i 1 = ent g i 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := ent_w
  rw [ent_mul, h01, h11]; ring

lemma detInv_mul_w (g : GL2) : detInv (g * w) = -detInv g := by
  unfold detInv
  rw [det_eq, det_eq, ent_mul_w0, ent_mul_w0, ent_mul_w1, ent_mul_w1, ← inv_neg]
  congr 1; ring

/-- The subalgebra of functions invariant under right translation by `w`. -/
def S : Subalgebra ℂ (GL2 → ℂ) where
  carrier := {φ | ∀ g, φ (g * w) = φ g}
  mul_mem' := by
    intro a b ha hb g
    simp only [Set.mem_ofPred_eq] at ha hb
    simp [Pi.mul_apply, ha g, hb g]
  add_mem' := by
    intro a b ha hb g
    simp only [Set.mem_ofPred_eq] at ha hb
    simp [Pi.add_apply, ha g, hb g]
  algebraMap_mem' := by
    intro r g
    simp

lemma matCoeffs_le (k : ℕ) (hk : Even k) : Algebra.adjoin ℂ (matCoeffs k) ≤ S := by
  apply Algebra.adjoin_le
  rintro f ⟨i, rfl⟩
  show ∀ g, _ = _
  intro g
  simp only
  rw [ent_mul_w0, ent_mul_w0, ent_mul_w1, ent_mul_w1, detInv_mul_w, hk.neg_pow, mul_comm
    ((C (ent g 0 1) * X + C (ent g 1 1)) ^ k)]

/-- The witness. -/
noncomputable def f : GL2 → ℂ := fun g => ent g 0 0 * ent g 1 1 * detInv g

lemma f_mem : f ∈ polyFunctions := by
  have h1 : (fun g : GL2 => ent g 0 0) ∈ polyFunctions :=
    Algebra.subset_adjoin (Or.inl ⟨0, 0, rfl⟩)
  have h2 : (fun g : GL2 => ent g 1 1) ∈ polyFunctions :=
    Algebra.subset_adjoin (Or.inl ⟨1, 1, rfl⟩)
  have h3 : detInv ∈ polyFunctions := Algebra.subset_adjoin (Or.inr rfl)
  exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ h1 h2) h3

lemma f_inv (g t : GL2) (h01 : ent t 0 1 = 0) (h10 : ent t 1 0 = 0) : f (g * t) = f g := by
  have hg := det_ne g
  have ht := det_ne t
  rw [det_eq] at hg ht
  rw [h01, h10] at ht
  simp only [mul_zero, sub_zero] at ht
  have h0 : ent t 0 0 ≠ 0 := left_ne_zero_of_mul ht
  have h1 : ent t 1 1 ≠ 0 := right_ne_zero_of_mul ht
  unfold f detInv
  rw [det_eq, det_eq]
  simp only [ent_mul, h01, h10, mul_zero, add_zero, zero_add]
  have e : ent g 0 0 * ent t 0 0 * (ent g 1 1 * ent t 1 1) - ent g 0 1 * ent t 1 1 *
      (ent g 1 0 * ent t 0 0) = (ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0) *
      (ent t 0 0 * ent t 1 1) := by ring
  rw [e]
  field_simp

lemma f_not_mem : f ∉ S := by
  intro h
  have h1 : f ((1 : GL2) * w) = f 1 := h 1
  have a : f (1 : GL2) = 1 := by
    simp [f, ent, detInv]
  have b : f ((1 : GL2) * w) = 0 := by
    obtain ⟨h00, h01, h10, h11⟩ := ent_w
    simp [f, h00]
  rw [a, b] at h1
  exact zero_ne_one h1

end OMA.Aux395001

theorem OMA.solution : type_of% @OMA.S_mo_395001.main := by
  intro k hk _
  exact ⟨OMA.Aux395001.f, OMA.Aux395001.f_mem, OMA.Aux395001.f_inv,
    fun h => OMA.Aux395001.f_not_mem (OMA.Aux395001.matCoeffs_le k hk h)⟩
