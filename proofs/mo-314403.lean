import OMAStatements.S_mo_314403
import Mathlib

/-!
# Proof of MO 314403: Minkowski interval-preserving maps are uniquely affine Lorentz maps

Squaring `I n c (φ x) (φ y) = I n c x y` in `ℂ` via `Complex.cpow_nat_inv_pow` shows that `φ`
preserves the quadratic interval `Q n c (x - y)`. Setting `a = φ 0` and `f x = φ x - a`, we have
`f 0 = 0`, `Q n c (f x) = Q n c x`, and by polarization `f` preserves the nondegenerate symmetric
bilinear form `B u v = ∑ i, u i * v i - c ^ 2 * u n * v n`. Defining the linear map `ψ` on the
standard basis `e k = Pi.single k 1` by `ψ (e k) = f (e k)`, bilinearity implies
`B (ψ u) (ψ v) = B u v`, so `ψ` is injective and hence surjective by finite-dimensionality.
For every `x` and `v`, `B (f x - ψ x) (ψ v) = B x v - B x v = 0`, so nondegeneracy yields
`f = ψ`. Thus `φ x = ψ x + a`, `ψ` preserves `Q n c`, and evaluating at `0` gives uniqueness.
-/

-- Credit: @Oceanswave

open OMA.S_mo_314403

theorem OMA.solution : type_of% @OMA.S_mo_314403.main := by
  intro n c hc φ hI
  have hsq_root : ∀ r : ℝ, ((r : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = (r : ℂ) := by
    intro r
    have hhalf : (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ := by norm_num
    rw [hhalf]
    exact Complex.cpow_nat_inv_pow (r : ℂ) (by norm_num : (2 : ℕ) ≠ 0)
  have hQdiff : ∀ x y, Q n c (φ x - φ y) = Q n c (x - y) := by
    intro x y
    have hceq : ((Q n c (φ x - φ y) : ℝ) : ℂ) = ((Q n c (x - y) : ℝ) : ℂ) := by
      calc ((Q n c (φ x - φ y) : ℝ) : ℂ)
          = (I n c (φ x) (φ y)) ^ 2 := (hsq_root _).symm
        _ = (I n c x y) ^ 2 := by rw [hI x y]
        _ = ((Q n c (x - y) : ℝ) : ℂ) := hsq_root _
    exact Complex.ofReal_injective hceq
  let a : Fin (n + 1) → ℝ := φ 0
  let f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x => φ x - a
  have hf0 : f 0 = 0 := sub_self (φ 0)
  have hfQdiff : ∀ x y, Q n c (f x - f y) = Q n c (x - y) := by
    intro x y
    have hsub : f x - f y = φ x - φ y := sub_sub_sub_cancel_right (φ x) (φ y) a
    rw [hsub]
    exact hQdiff x y
  have hfQ : ∀ x, Q n c (f x) = Q n c x := by
    intro x
    have h0 := hfQdiff x 0
    rwa [hf0, sub_zero, sub_zero] at h0
  let B : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ := fun u v =>
    ∑ i : Fin n, u (Fin.castSucc i) * v (Fin.castSucc i) -
      c ^ 2 * (u (Fin.last n) * v (Fin.last n))
  have hB_symm : ∀ u v, B u v = B v u := by
    intro u v
    simp only [B]
    have h1 : ∑ i : Fin n, u (Fin.castSucc i) * v (Fin.castSucc i) =
        ∑ i : Fin n, v (Fin.castSucc i) * u (Fin.castSucc i) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, mul_comm (u (Fin.last n))]
  have hB_zero_left : ∀ v, B 0 v = 0 := by
    intro v
    simp [B]
  have hB_add_right : ∀ u v w, B u (v + w) = B u v + B u w := by
    intro u v w
    simp only [B, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  have hB_sub_left : ∀ u₁ u₂ v, B (u₁ - u₂) v = B u₁ v - B u₂ v := by
    intro u₁ u₂ v
    simp only [B, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  have hB_smul_right : ∀ u (r : ℝ) v, B u (r • v) = r * B u v := by
    intro u r v
    simp only [B, Pi.smul_apply, smul_eq_mul]
    have hs : ∑ i : Fin n, u (Fin.castSucc i) * (r * v (Fin.castSucc i)) =
        r * ∑ i : Fin n, u (Fin.castSucc i) * v (Fin.castSucc i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs]
    ring
  have hB_smul_left : ∀ (r : ℝ) u v, B (r • u) v = r * B u v := by
    intro r u v
    rw [hB_symm, hB_smul_right, hB_symm]
  have hB_sum_right : ∀ u (s : Finset (Fin (n + 1))) (g : Fin (n + 1) → Fin (n + 1) → ℝ),
      B u (∑ k ∈ s, g k) = ∑ k ∈ s, B u (g k) := by
    intro u s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [B]
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, hB_add_right, ih, Finset.sum_insert hk]
  have hB_sum_left : ∀ (s : Finset (Fin (n + 1))) (g : Fin (n + 1) → Fin (n + 1) → ℝ) v,
      B (∑ k ∈ s, g k) v = ∑ k ∈ s, B (g k) v := by
    intro s g v
    rw [hB_symm, hB_sum_right]
    exact Finset.sum_congr rfl fun k _ => hB_symm v (g k)
  have hB_polar : ∀ u v, 2 * B u v = Q n c u + Q n c v - Q n c (u - v) := by
    intro u v
    simp only [B, Q, Pi.sub_apply]
    have hsum : 2 * ∑ i : Fin n, u (Fin.castSucc i) * v (Fin.castSucc i) =
        ∑ i : Fin n, u (Fin.castSucc i) ^ 2 + ∑ i : Fin n, v (Fin.castSucc i) ^ 2 -
        ∑ i : Fin n, (u (Fin.castSucc i) - v (Fin.castSucc i)) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith [hsum, show -2 * (c ^ 2 * (u (Fin.last n) * v (Fin.last n))) =
        -(c ^ 2 * u (Fin.last n) ^ 2) - (c ^ 2 * v (Fin.last n) ^ 2) +
        c ^ 2 * (u (Fin.last n) - v (Fin.last n)) ^ 2 by ring]
  have hfB : ∀ x y, B (f x) (f y) = B x y := by
    intro x y
    have h1 := hB_polar (f x) (f y)
    have h2 := hB_polar x y
    rw [hfQ x, hfQ y, hfQdiff x y] at h1
    linarith
  have hB_nondeg : ∀ u, (∀ v, B u v = 0) → u = 0 := by
    intro u hu
    ext k
    refine Fin.lastCases ?_ ?_ k
    · have h0 := hu (Pi.single (Fin.last n) 1)
      have h1 : c ^ 2 * u (Fin.last n) = 0 := by
        simp only [B, Pi.single_apply, Fin.castSucc_ne_last, ite_false, mul_zero,
          Finset.sum_const_zero, ite_true, mul_one, zero_sub, neg_eq_zero] at h0
        exact h0
      rcases mul_eq_zero.mp h1 with hc0 | hu0
      · exact absurd hc0 (pow_ne_zero 2 hc.ne')
      · exact hu0
    · intro j
      have h0 := hu (Pi.single (Fin.castSucc j) 1)
      simp [B, Pi.single_apply, (Fin.castSucc_ne_last j).symm] at h0
      exact h0
  let e : Fin (n + 1) → Fin (n + 1) → ℝ := fun k => Pi.single k 1
  have hbasis : ∀ v : Fin (n + 1) → ℝ, v = ∑ k : Fin (n + 1), v k • e k := by
    intro v
    ext j
    simp [e, Finset.sum_apply, Pi.single_apply]
  let ψ : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun v => ∑ k : Fin (n + 1), v k • f (e k)
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hψB : ∀ u v, B (ψ u) (ψ v) = B u v := by
    intro u v
    change B (∑ j, u j • f (e j)) (∑ k, v k • f (e k)) = B u v
    rw [hB_sum_left]
    simp only [hB_smul_left, hB_sum_right, hB_smul_right, hfB]
    conv_rhs => rw [hbasis u, hbasis v]
    rw [hB_sum_left]
    simp only [hB_smul_left, hB_sum_right, hB_smul_right]
  have hψ_inj : Function.Injective ψ := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hB_nondeg
    intro w
    have h0 : ψ (u - v) = 0 := by rw [map_sub, huv, sub_self]
    rw [← hψB (u - v) w, h0, hB_zero_left]
  have hψ_surj : Function.Surjective ψ := LinearMap.injective_iff_surjective.mp hψ_inj
  have hfx : ∀ x, f x = ψ x := by
    intro x
    apply sub_eq_zero.mp
    apply hB_nondeg
    intro w
    obtain ⟨v, rfl⟩ := hψ_surj w
    rw [hB_sub_left, hψB]
    change B (f x) (∑ k, v k • f (e k)) - B x v = 0
    rw [hB_sum_right]
    simp only [hB_smul_right, hfB]
    have hxv : B x v = ∑ k, v k * B x (e k) := by
      conv_lhs => rw [hbasis v]
      rw [hB_sum_right]
      simp only [hB_smul_right]
    linarith
  refine ⟨a, ψ, ?_, ?_, ?_⟩
  · intro x
    rw [← hfx x]
    exact (sub_add_cancel (φ x) a).symm
  · intro v
    rw [← hfx v]
    exact hfQ v
  · intro a' ψ' h'
    have ha' : a' = a := by
      have h0 := h' 0
      rw [map_zero, zero_add] at h0
      exact h0.symm
    refine ⟨ha', ?_⟩
    apply LinearMap.ext
    intro x
    have hx := h' x
    rw [ha'] at hx
    have hsub : ψ' x + a = ψ x + a := by
      calc ψ' x + a = φ x := hx.symm
        _ = f x + a := (sub_add_cancel (φ x) a).symm
        _ = ψ x + a := by rw [hfx x]
    exact add_right_cancel hsub
