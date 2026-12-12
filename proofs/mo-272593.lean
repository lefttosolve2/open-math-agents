import OMAStatements.S_mo_272593
import Mathlib

-- Credit: @pankajarm
namespace OMA.S_mo_272593
open MvPolynomial

lemma jac_det {R : Type} [CommRing R] (s q t : R) (v : I → R) (h : s * q = 1) :
    (jac s q t v).det = -1 := by
  simp [jac, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  linear_combination ((s * q) ^ 2 + s * q + 1) * h

end OMA.S_mo_272593

theorem OMA.solution : type_of% @OMA.S_mo_272593.main := by
  open OMA.S_mo_272593 MvPolynomial in
  refine ⟨?_, fun R _ x => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b c d
    simp only [entries, ← map_mul]
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨a, b, c, d, rfl⟩
  · intro a b c
    exact ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _)).sub
      ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _))
  · intro u
    unfold relations
    rw [Ideal.span_le]
    constructor
    · intro h a b c
      have := h ⟨a, b, c, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, rel, map_sub, map_mul, eval_C, eval_X] at this
      exact sub_eq_zero.mp this
    · rintro h p ⟨a, b, c, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, rel, map_sub, map_mul, eval_C, eval_X]
      exact sub_eq_zero.mpr (h a b c)
  · constructor
    · intro h a b c d
      have := h c d a b
      try simp only
      linear_combination this
    · intro h a b c d
      have := h c d a b
      try simp only at this
      linear_combination this
  · intro i u hu
    constructor
    · rintro ⟨hc, hinc⟩
      refine ⟨fun c => x i c, fun a c => ?_, fun v hv => funext fun c => ?_⟩
      · have := hinc a i c
        rw [hu] at this
        linear_combination this
      · have := hv i c
        rw [hu] at this
        try simp only
        linear_combination -this
    · rintro ⟨v, hv, -⟩
      refine ⟨fun a b c d => ?_, fun a b c => ?_⟩
      · rw [hv, hv, hv, hv]; ring
      · rw [hv, hv]; ring
  · rintro i j hc ⟨w, hw⟩
    refine ⟨fun a => x a j * ↑w⁻¹, ⟨?_, fun a b c => ?_⟩, fun u' ⟨hu1, hinc⟩ => funext fun a => ?_⟩
    · simp only [← hw, Units.mul_inv]
    · have := hc a b c j
      try simp only
      linear_combination (↑w⁻¹ : R) * this
    · have := hinc a i j
      rw [hu1, ← hw] at this
      try simp only
      have hh : (↑w⁻¹ : R) * ↑w = 1 := Units.inv_mul w
      linear_combination -(↑w⁻¹ : R) * this - u' a * hh
  · intro i j k u hk hinc hunit
    have := hinc k i j
    rw [hk, mul_one] at this
    rw [← this] at hunit
    exact isUnit_of_mul_isUnit_right hunit
  · intro u a b c
    simp
  · intro s q t v h
    exact jac_det s q t v h
  · intro i j u w hu hw hincu hincw k l
    have h1 := hincu k i l
    have h2 := hincw l j i
    rw [hu] at h1
    rw [hw] at h2
    try simp only at h2
    linear_combination h1 + u k * h2
