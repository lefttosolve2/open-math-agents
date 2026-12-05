import OMAStatements.S_mo_362291
import Mathlib

/-!
Disproof of MathOverflow 362291 as stated: for every odd prime `p` some subgroup of
`GL₂(𝔽_p)` has a non-trivial first cohomology on `𝔽_p²`.

Take `H` = the upper unitriangular matrices `g = [[1, b], [0, 1]]`. Then
`f g = (b (b - 1) / 2, b)` is a 1-cocycle, using `2⁻¹` since `p` is odd. Every coboundary
`g v - v` has second coordinate `0`, but `f [[1, 1], [0, 1]] = (0, 1)`.
-/

open OMA.S_mo_362291

namespace OMA.P362291

variable (p : ℕ) [Fact p.Prime]

/-- Upper unitriangularity of an invertible `2 × 2` matrix. -/
def Uni (g : GL (Fin 2) (ZMod p)) : Prop :=
  (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = 1 ∧ (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 ∧
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 = 1

lemma uni_mul {g h : GL (Fin 2) (ZMod p)} (hg : Uni p g) (hh : Uni p h) : Uni p (g * h) := by
  obtain ⟨g00, g10, g11⟩ := hg
  obtain ⟨h00, h10, h11⟩ := hh
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, g00, g10, g11, h00, h10, h11]

lemma uni_inv {g : GL (Fin 2) (ZMod p)} (hg : Uni p g) : Uni p g⁻¹ := by
  obtain ⟨g00, g10, g11⟩ := hg
  have e : ((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 := Units.inv_mul g
  have e00 := congrFun (congrFun e 0) 0
  have e10 := congrFun (congrFun e 1) 0
  have e11 := congrFun (congrFun e 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, g00, g10, g11, -Matrix.coe_units_inv] at e00 e10 e11
  refine ⟨e00, e10, ?_⟩
  rw [e10] at e11
  simpa using e11

/-- The unitriangular subgroup. -/
def H : Subgroup (GL (Fin 2) (ZMod p)) where
  carrier := {g | Uni p g}
  mul_mem' := fun hg hh => uni_mul p hg hh
  one_mem' := by refine ⟨?_, ?_, ?_⟩ <;> simp
  inv_mem' := fun hg => uni_inv p hg

/-- The cocycle `f g = (b (b - 1) / 2, b)` with `b = g₀₁`. -/
noncomputable def f (g : H p) : Fin 2 → ZMod p :=
  ![((g : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 *
      (((g : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 - 1) * 2⁻¹,
    ((g : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1]

lemma two_ne_zero' (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have hd : p ∣ 2 := by
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    exact (ZMod.natCast_eq_zero_iff 2 p).mp this
  have hle := Nat.le_of_dvd two_pos hd
  have h2 := (Fact.out : p.Prime).two_le
  omega

lemma cocycle (hp2 : p ≠ 2) (g h : H p) :
    f p (g * h) = f p g + Matrix.mulVec ((g : GL (Fin 2) (ZMod p)) :
      Matrix (Fin 2) (Fin 2) (ZMod p)) (f p h) := by
  obtain ⟨g00, g10, g11⟩ := g.2
  obtain ⟨h00, h10, h11⟩ := h.2
  have h2 := two_ne_zero' p hp2
  ext i
  fin_cases i
  · simp only [f, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mulVec, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.add_apply, Fin.zero_eta, Fin.isValue]
    rw [g00, h11]
    field_simp
    ring
  · simp only [f, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mulVec, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.add_apply, Fin.mk_one, Fin.isValue]
    rw [g00, g10, g11, h11]
    ring

/-- The unipotent element `[[1, 1], [0, 1]]`. -/
def u0 : GL (Fin 2) (ZMod p) :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

lemma u0_mem : u0 p ∈ H p := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [u0]

end OMA.P362291

open OMA.P362291 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362291.main) := by
  rintro ⟨p, hp, hp2, h⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv⟩ := h (H p) (f p) (cocycle p hp2)
  have e := congrFun (hv ⟨u0 p, u0_mem p⟩) 1
  simp [f, u0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e
