import OMAStatements.S_mo_325451
import Mathlib

namespace OMA.MO325451

open Matrix OMA.S_mo_325451

/-- `A x = (x, 0)`. -/
def A0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 1 else 0

def f0 : (Fin 1 → ℝ) → ℝ := fun x => (x 0) ^ 2

def g0 : (Fin 2 → ℝ) → ℝ := fun y => (y 0) ^ 2 + (y 1 - 1) ^ 2

lemma f0_convex : ConvexOn ℝ Set.univ f0 := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [f0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0), mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0))]

lemma g0_convex : ConvexOn ℝ Set.univ g0 := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [g0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 1 - y 1))]

/-- On the range of `A0`, every value of the dual objective is `≥ 0`. -/
lemma restricted_ge (x0 : Fin 1 → ℝ) :
    (0 : EReal) ≤ conj f0 (A0ᵀ *ᵥ (A0 *ᵥ x0)) + conj g0 (-(A0 *ᵥ x0)) := by
  have h1 : (0 : EReal) ≤ conj f0 (A0ᵀ *ᵥ (A0 *ᵥ x0)) := by
    unfold conj
    refine le_trans ?_ (le_iSup _ (0 : Fin 1 → ℝ))
    simp [f0]
  have h2 : (0 : EReal) ≤ conj g0 (-(A0 *ᵥ x0)) := by
    unfold conj
    refine le_trans ?_ (le_iSup _ (![0, 1] : Fin 2 → ℝ))
    have : ((-(A0 *ᵥ x0)) ⬝ᵥ (![0, 1] : Fin 2 → ℝ) - g0 ![0, 1] : ℝ) = 0 := by
      simp [g0, A0, dotProduct, mulVec]
    rw [this]; simp
  have := add_le_add h1 h2
  simpa using this

/-- At `β = (0, 2)` the dual objective is `≤ -1`. -/
lemma full_le : conj f0 (A0ᵀ *ᵥ (![0, 2] : Fin 2 → ℝ)) + conj g0 (-(![0, 2] : Fin 2 → ℝ))
    ≤ ((-1 : ℝ) : EReal) := by
  have h1 : conj f0 (A0ᵀ *ᵥ (![0, 2] : Fin 2 → ℝ)) ≤ ((0 : ℝ) : EReal) := by
    unfold conj
    refine iSup_le fun x => ?_
    rw [EReal.coe_le_coe_iff]
    simp [f0, A0, dotProduct, mulVec, transpose]
    nlinarith [sq_nonneg (x 0)]
  have h2 : conj g0 (-(![0, 2] : Fin 2 → ℝ)) ≤ ((-1 : ℝ) : EReal) := by
    unfold conj
    refine iSup_le fun y => ?_
    rw [EReal.coe_le_coe_iff]
    simp [g0, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have := add_le_add h1 h2
  refine le_trans this ?_
  rw [← EReal.coe_add]
  norm_num

end OMA.MO325451

open OMA.MO325451 Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325451.main) := by
  intro h
  have key := h 1 2 A0 f0 g0 f0_convex g0_convex
  have hlow : (0 : EReal) ≤ ⨅ β ∈ Set.range A0.mulVec,
      OMA.S_mo_325451.conj f0 (A0ᵀ *ᵥ β) + OMA.S_mo_325451.conj g0 (-β) := by
    refine le_iInf fun β => le_iInf fun hβ => ?_
    obtain ⟨x0, rfl⟩ := hβ
    exact restricted_ge x0
  have hup : (⨅ β : Fin 2 → ℝ, OMA.S_mo_325451.conj f0 (A0ᵀ *ᵥ β) +
      OMA.S_mo_325451.conj g0 (-β)) ≤ ((-1 : ℝ) : EReal) :=
    le_trans (iInf_le _ (![0, 2] : Fin 2 → ℝ)) full_le
  rw [key] at hlow
  have := le_trans hlow hup
  have h' : ((0 : ℝ) : EReal) ≤ ((-1 : ℝ) : EReal) := by simpa using this
  rw [EReal.coe_le_coe_iff] at h'
  norm_num at h'
