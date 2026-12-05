import OMAStatements.S_mo_129351
import Mathlib

/-!
# Reversing rank-one operator tensors scales the projective norm by `n + 1`

Proves `OMA.S_mo_129351.main` on any Hilbert space `H` with orthonormal sequence `v : ℕ → H`
by choosing `a i = |v i⟩⟨v 0|` and `b i = |v 0⟩⟨v i|`.
- For any contractions `X, Y`, `(∑ i, a i * X * b i * Y) x = ⟪v 0, X (v 0)⟫ • ∑ i, ⟪v i, Y x⟫ • v i`,
  which has norm `≤ |⟪v 0, X (v 0)⟫| * ‖Y x‖ ≤ ‖x‖` by Cauchy-Schwarz and Bessel's inequality.
- On the other hand, `(∑ i, b i * a i) (v 0) = (n + 1) • v 0`, so `n + 1 ≤ ‖∑ i, b i * a i‖`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_129351.main := by
  intro H _ _ _ v hv n
  let a : Fin (n + 1) → (H →L[ℂ] H) := fun i => (innerSL ℂ (v 0)).smulRight (v i.1)
  let b : Fin (n + 1) → (H →L[ℂ] H) := fun i => (innerSL ℂ (v i.1)).smulRight (v 0)
  refine ⟨a, b, ?_, ?_⟩
  · intro X Y hX hY
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have hv' : Orthonormal ℂ (fun i : Fin (n + 1) => v i.1) := hv.comp Fin.val Fin.val_injective
    have heval : (∑ i : Fin (n + 1), a i * X * b i * Y) x =
        @inner ℂ H _ (v 0) (X (v 0)) •
          ∑ i : Fin (n + 1), @inner ℂ H _ (v i.1) (Y x) • v i.1 := by
      rw [sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change a i (X (b i (Y x))) = _
      simp only [a, b, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_smul,
        smul_smul, mul_comm]
    rw [heval, norm_smul, one_mul]
    have hc : ‖@inner ℂ H _ (v 0) (X (v 0))‖ ≤ 1 := by
      calc ‖@inner ℂ H _ (v 0) (X (v 0))‖
          ≤ ‖v 0‖ * ‖X (v 0)‖ := norm_inner_le_norm _ _
        _ ≤ ‖v 0‖ * (‖X‖ * ‖v 0‖) := by gcongr; exact X.le_opNorm _
        _ ≤ 1 := by rw [hv.norm_eq_one 0, one_mul, mul_one]; exact hX
    have hw : ‖∑ i : Fin (n + 1), @inner ℂ H _ (v i.1) (Y x) • v i.1‖ ≤ ‖x‖ := by
      have hwsq : ‖∑ i : Fin (n + 1), @inner ℂ H _ (v i.1) (Y x) • v i.1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [@norm_sq_eq_re_inner ℂ, hv'.inner_sum (fun i => @inner ℂ H _ (v i.1) (Y x))
          (fun i => @inner ℂ H _ (v i.1) (Y x)) Finset.univ, map_sum]
        have hsum : (∑ i : Fin (n + 1),
            RCLike.re (starRingEnd ℂ (@inner ℂ H _ (v i.1) (Y x)) * @inner ℂ H _ (v i.1) (Y x))) =
            ∑ i : Fin (n + 1), ‖@inner ℂ H _ (v i.1) (Y x)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          change Complex.re _ = _
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rw [hsum]
        have hbessel := hv'.sum_inner_products_le (Y x) (s := Finset.univ)
        have hYx : ‖Y x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          have h1 : ‖Y x‖ ≤ ‖x‖ :=
            (Y.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hY (norm_nonneg x))
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        exact hbessel.trans hYx
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hwsq
    calc ‖@inner ℂ H _ (v 0) (X (v 0))‖ * ‖∑ i : Fin (n + 1), @inner ℂ H _ (v i.1) (Y x) • v i.1‖
        ≤ 1 * ‖x‖ := mul_le_mul hc hw (norm_nonneg _) zero_le_one
      _ = ‖x‖ := one_mul _
  · have hsum_v0 : (∑ i : Fin (n + 1), b i * a i) (v 0) = (n + 1) • v 0 := by
      rw [sum_apply]
      have hterm : ∀ i : Fin (n + 1), (b i * a i) (v 0) = v 0 := fun i => by
        change b i (a i (v 0)) = v 0
        simp only [a, b, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right]
        have h0 : @inner ℂ H _ (v 0) (v 0) = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hv.norm_eq_one 0]; simp
        have hi : @inner ℂ H _ (v i.1) (v i.1) = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hv.norm_eq_one i.1]; simp
        rw [h0, hi, mul_one, one_smul]
      simp_rw [hterm, Finset.sum_const, Finset.card_fin]
    have hnorm : (n + 1 : ℝ) = ‖(∑ i : Fin (n + 1), b i * a i) (v 0)‖ := by
      rw [hsum_v0, ← Nat.cast_smul_eq_nsmul ℂ, norm_smul, hv.norm_eq_one 0, mul_one,
        Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    have hbound : ‖(∑ i : Fin (n + 1), b i * a i) (v 0)‖ ≤ ‖∑ i : Fin (n + 1), b i * a i‖ := by
      have hle := (∑ i : Fin (n + 1), b i * a i).le_opNorm (v 0)
      rwa [hv.norm_eq_one 0, mul_one] at hle
    exact hnorm.trans_le hbound
