import OMAStatements.S_mo_413704
import Mathlib

/-!
Take the basis of characters b k (x) = e (-(k x)), where e is the standard additive character of
ZMod N; it is the image of the standard basis under the discrete Fourier transform, which is a
linear equivalence. Each character is an eigenvector of the difference operator because
e (-(k (x + 1))) = e (-(k x)) e (-k). Orthonormality for the periodic inner product is the
orthogonality relation for the primitive character e, and the literal inner product differs from
it by the single extra term (1/N) b k (0) conj (b l (0)) = 1/N.
-/

open scoped ComplexConjugate in
open OMA.S_mo_413704 in
theorem OMA.solution : type_of% @OMA.S_mo_413704.main := by
  intro N _
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (ZMod N) ℂ (ZMod N → ℂ),
      ∀ k x, b k x = ZMod.stdAddChar (-(k * x)) := by
    refine ⟨(Pi.basisFun ℂ (ZMod N)).map ZMod.dft, fun k x => ?_⟩
    rw [Module.Basis.map_apply, Pi.basisFun_apply, ZMod.dft_apply, Finset.sum_eq_single k]
    · rw [Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have hb0 : ∀ k, b k 0 = 1 := by
    intro k
    rw [hb, mul_zero, neg_zero, AddChar.map_zero_eq_one]
  have hsum : ∀ k l : ZMod N, ∑ x : ZMod N, b k x * conj (b l x) =
      if k = l then (N : ℂ) else 0 := by
    intro k l
    have e : ∀ x : ZMod N, b k x * conj (b l x) = ZMod.stdAddChar (x * (l - k)) := by
      intro x
      rw [hb, hb, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
      exact congrArg _ (by ring)
    rw [Finset.sum_congr rfl (fun x _ => e x),
      AddChar.sum_mulShift (l - k) (ZMod.isPrimitive_stdAddChar N), ZMod.card]
    by_cases h : k = l
    · rw [if_pos h, if_pos (sub_eq_zero.mpr h.symm)]
    · rw [if_neg h, if_neg (fun h' => h (sub_eq_zero.mp h').symm), Nat.cast_zero]
  have hper : ∀ k l : ZMod N, (1 / (N : ℂ)) * ∑ x : ZMod N, b k x * conj (b l x) =
      if k = l then 1 else 0 := by
    intro k l
    rw [hsum k l]
    by_cases h : k = l
    · rw [if_pos h, if_pos h, one_div, inv_mul_cancel₀ hN]
    · rw [if_neg h, if_neg h, mul_zero]
  refine ⟨b, fun k => ⟨Complex.I * (N : ℂ) * (ZMod.stdAddChar (-k) - 1), ?_⟩, hper,
    fun k l => ?_⟩
  · funext x
    show Complex.I * (N : ℂ) * (b k (x + 1) - b k x) =
      (Complex.I * (N : ℂ) * (ZMod.stdAddChar (-k) - 1)) * b k x
    rw [hb, hb, show -(k * (x + 1)) = -(k * x) + -k by ring, AddChar.map_add_eq_mul]
    ring
  · have e : (1 / (N : ℂ)) * (∑ x : ZMod N, b k x * conj (b l x) + b k 0 * conj (b l 0)) -
        (if k = l then (1 : ℂ) else 0) = 1 / (N : ℂ) := by
      rw [mul_add, hper k l, hb0, hb0, map_one]
      ring
    have hn : ‖(1 / (N : ℂ))‖ = 1 / (N : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    show ‖(1 / (N : ℂ)) * (∑ x : ZMod N, b k x * conj (b l x) + b k 0 * conj (b l 0)) -
        (if k = l then (1 : ℂ) else 0)‖ ≤ 1 / (N : ℝ)
    exact le_of_eq (by rw [e, hn])
