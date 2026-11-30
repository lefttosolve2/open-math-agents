import OMAStatements.S_mo_438941
import Mathlib

open Metric Set Module
open scoped Manifold ContDiff RealInnerProductSpace EuclideanSpace
open OMA.S_mo_438941

private theorem crossPar (n0 n1 n2 m0 m1 m2 d0 d1 d2 w0 w1 w2 : ℝ)
    (h1 : n0 * d0 + n1 * d1 + n2 * d2 = 0) (h2 : m0 * d0 + m1 * d1 + m2 * d2 = 0)
    (e0 : w0 = n1 * m2 - n2 * m1) (e1 : w1 = n2 * m0 - n0 * m2) (e2 : w2 = n0 * m1 - n1 * m0) :
    (w0 ^ 2 + w1 ^ 2 + w2 ^ 2) * d0 = (d0 * w0 + d1 * w1 + d2 * w2) * w0 ∧
    (w0 ^ 2 + w1 ^ 2 + w2 ^ 2) * d1 = (d0 * w0 + d1 * w1 + d2 * w2) * w1 ∧
    (w0 ^ 2 + w1 ^ 2 + w2 ^ 2) * d2 = (d0 * w0 + d1 * w1 + d2 * w2) * w2 := by
  subst e0 e1 e2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ((n2 * m0 - n0 * m2) * n2 - (n0 * m1 - n1 * m0) * n1) * h2
      - ((n2 * m0 - n0 * m2) * m2 - (n0 * m1 - n1 * m0) * m1) * h1
  · linear_combination ((n0 * m1 - n1 * m0) * n0 - (n1 * m2 - n2 * m1) * n2) * h2
      - ((n0 * m1 - n1 * m0) * m0 - (n1 * m2 - n2 * m1) * m2) * h1
  · linear_combination ((n1 * m2 - n2 * m1) * n1 - (n2 * m0 - n0 * m2) * n0) * h2
      - ((n1 * m2 - n2 * m1) * m1 - (n2 * m0 - n0 * m2) * m0) * h1

private theorem normStep (a0 a1 a2 b0 b1 b2 w0 w1 w2 W δ : ℝ)
    (hW : W = w0 ^ 2 + w1 ^ 2 + w2 ^ 2)
    (P0 : W * (a0 - b0) = δ * w0) (P1 : W * (a1 - b1) = δ * w1) (P2 : W * (a2 - b2) = δ * w2)
    (ha : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1) (hb : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1) :
    W * δ * (δ - 2 * (a0 * w0 + a1 * w1 + a2 * w2)) = 0 := by
  linear_combination W ^ 2 * (hb - ha) - (W * (a0 - b0) + δ * w0 - 2 * W * a0) * P0
    - (W * (a1 - b1) + δ * w1 - 2 * W * a1) * P1 - (W * (a2 - b2) + δ * w2 - 2 * W * a2) * P2
    + δ ^ 2 * hW

set_option maxHeartbeats 2000000 in
private theorem alg (n0 n1 n2 a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℝ)
    (hn : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 = 1)
    (ha : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1) (hb : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1)
    (hc : c0 ^ 2 + c1 ^ 2 + c2 ^ 2 = 1)
    (ia : n0 * a0 + n1 * a1 + n2 * a2 = 0) (ib : n0 * b0 + n1 * b1 + n2 * b2 = 0)
    (ic : n0 * c0 + n1 * c1 + n2 * c2 = 0)
    (La : n0 + n1 + n2 + 2 * a1 * n1 + 4 * a2 * n2 = 0)
    (Lb : n0 + n1 + n2 + 2 * b1 * n1 + 4 * b2 * n2 = 0)
    (Lc : n0 + n1 + n2 + 2 * c1 * n1 + 4 * c2 * n2 = 0) :
    (a0 = b0 ∧ a1 = b1 ∧ a2 = b2) ∨ (a0 = c0 ∧ a1 = c1 ∧ a2 = c2) ∨
      (b0 = c0 ∧ b1 = c1 ∧ b2 = c2) := by
  set w0 := n1 * (4 * n2) - n2 * (2 * n1) with e0
  set w1 := n2 * 0 - n0 * (4 * n2) with e1
  set w2 := n0 * (2 * n1) - n1 * 0 with e2
  set W := w0 ^ 2 + w1 ^ 2 + w2 ^ 2 with hW
  by_cases hW0 : W = 0
  · exfalso
    have z0 : w0 = 0 := by nlinarith [sq_nonneg w0, sq_nonneg w1, sq_nonneg w2]
    have z1 : w1 = 0 := by nlinarith [sq_nonneg w0, sq_nonneg w1, sq_nonneg w2]
    have z2 : w2 = 0 := by nlinarith [sq_nonneg w0, sq_nonneg w1, sq_nonneg w2]
    have h12 : n1 * n2 = 0 := by linear_combination z0 / 2
    have h02 : n0 * n2 = 0 := by linear_combination -z1 / 4
    have h01 : n0 * n1 = 0 := by linear_combination z2 / 2
    have : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 = 0 := by
      linear_combination (n0 + n1 + n2) * La - 2 * n1 * ia - 4 * n2 * ia
        - (2 + 2 * a1 - 2 * a0) * h01 - (2 + 4 * a2 - 4 * a0) * h02 - (2 + 2 * a2 - 2 * a1) * h12
    linarith
  · obtain ⟨P0, P1, P2⟩ := crossPar n0 n1 n2 0 (2 * n1) (4 * n2) (a0 - b0) (a1 - b1) (a2 - b2)
      w0 w1 w2 (by linear_combination ia - ib) (by linear_combination (La - Lb)) e0 e1 e2
    obtain ⟨Q0, Q1, Q2⟩ := crossPar n0 n1 n2 0 (2 * n1) (4 * n2) (a0 - c0) (a1 - c1) (a2 - c2)
      w0 w1 w2 (by linear_combination ia - ic) (by linear_combination (La - Lc)) e0 e1 e2
    rw [← hW] at P0 P1 P2 Q0 Q1 Q2
    set δ := (a0 - b0) * w0 + (a1 - b1) * w1 + (a2 - b2) * w2
    set ε := (a0 - c0) * w0 + (a1 - c1) * w1 + (a2 - c2) * w2
    have Hd := normStep a0 a1 a2 b0 b1 b2 w0 w1 w2 W δ hW P0 P1 P2 ha hb
    have He := normStep a0 a1 a2 c0 c1 c2 w0 w1 w2 W ε hW Q0 Q1 Q2 ha hc
    rcases mul_eq_zero.1 Hd with Hd | Hd
    · rcases mul_eq_zero.1 Hd with Hd | Hd
      · exact absurd Hd hW0
      · left
        rw [Hd, zero_mul] at P0 P1 P2
        refine ⟨?_, ?_, ?_⟩
        · have := (mul_eq_zero.1 P0).resolve_left hW0; linarith
        · have := (mul_eq_zero.1 P1).resolve_left hW0; linarith
        · have := (mul_eq_zero.1 P2).resolve_left hW0; linarith
    rcases mul_eq_zero.1 He with He | He
    · rcases mul_eq_zero.1 He with He | He
      · exact absurd He hW0
      · right; left
        rw [He, zero_mul] at Q0 Q1 Q2
        refine ⟨?_, ?_, ?_⟩
        · have := (mul_eq_zero.1 Q0).resolve_left hW0; linarith
        · have := (mul_eq_zero.1 Q1).resolve_left hW0; linarith
        · have := (mul_eq_zero.1 Q2).resolve_left hW0; linarith
    right; right
    have hde : δ = ε := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have : W * (c0 - b0) = 0 := by linear_combination P0 - Q0 + (w0) * (hde)
      have := (mul_eq_zero.1 this).resolve_left hW0; linarith
    · have : W * (c1 - b1) = 0 := by linear_combination P1 - Q1 + (w1) * (hde)
      have := (mul_eq_zero.1 this).resolve_left hW0; linarith
    · have : W * (c2 - b2) = 0 := by linear_combination P2 - Q2 + (w2) * (hde)
      have := (mul_eq_zero.1 this).resolve_left hW0; linarith

private noncomputable def UA (p : Ambient) : ℝ := p 0 + p 1 + p 2 + p 1 ^ 2 + 2 * p 2 ^ 2

private noncomputable def uu (q : S2) : ℝ := UA (q : Ambient)

private theorem UA_contDiff : ContDiff ℝ ∞ UA := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ (fun p : Ambient => p i) := fun i =>
    (EuclideanSpace.proj i : Ambient →L[ℝ] ℝ).contDiff
  unfold UA
  exact ((((h 0).add (h 1)).add (h 2)).add ((h 1).pow 2)).add (contDiff_const.mul ((h 2).pow 2))

private theorem uu_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ uu :=
  UA_contDiff.contMDiff.comp contMDiff_coe_sphere

private theorem ND (x n : S2) (h : ⟪(n : Ambient), (x : Ambient)⟫ = 0) :
    normalDerivative uu x n h = (n : Ambient) 0 + (n : Ambient) 1 + (n : Ambient) 2
      + 2 * (x : Ambient) 1 * (n : Ambient) 1 + 4 * (x : Ambient) 2 * (n : Ambient) 2 := by
  have hg : ∀ i : Fin 3, HasDerivAt (fun t => Real.cos t * (x : Ambient) i + Real.sin t * (n : Ambient) i)
      ((n : Ambient) i) 0 := by
    intro i
    have := ((Real.hasDerivAt_cos 0).mul_const ((x : Ambient) i)).add
      ((Real.hasDerivAt_sin 0).mul_const ((n : Ambient) i))
    convert this using 1 <;> first | rfl | simp
  have H : HasDerivAt (fun t =>
      (Real.cos t * (x : Ambient) 0 + Real.sin t * (n : Ambient) 0) +
      (Real.cos t * (x : Ambient) 1 + Real.sin t * (n : Ambient) 1) +
      (Real.cos t * (x : Ambient) 2 + Real.sin t * (n : Ambient) 2) +
      (Real.cos t * (x : Ambient) 1 + Real.sin t * (n : Ambient) 1) ^ 2 +
      2 * (Real.cos t * (x : Ambient) 2 + Real.sin t * (n : Ambient) 2) ^ 2) _ 0 := ((((hg 0).add (hg 1)).add (hg 2)).add ((hg 1).pow 2)).add (((hg 2).pow 2).const_mul 2)
  have e : (fun t => uu (normalCurve x n h t)) = fun t =>
      (Real.cos t * (x : Ambient) 0 + Real.sin t * (n : Ambient) 0) +
      (Real.cos t * (x : Ambient) 1 + Real.sin t * (n : Ambient) 1) +
      (Real.cos t * (x : Ambient) 2 + Real.sin t * (n : Ambient) 2) +
      (Real.cos t * (x : Ambient) 1 + Real.sin t * (n : Ambient) 1) ^ 2 +
      2 * (Real.cos t * (x : Ambient) 2 + Real.sin t * (n : Ambient) 2) ^ 2 := by
    funext t
    simp [uu, UA, normalCurve, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  unfold normalDerivative
  rw [e, H.deriv]
  simp
  ring

private theorem sq1 (x : S2) : (x : Ambient) 0 ^ 2 + (x : Ambient) 1 ^ 2 + (x : Ambient) 2 ^ 2 = 1 := by
  have hx : ‖(x : Ambient)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using x.property
  have : ⟪(x : Ambient), (x : Ambient)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  rw [PiLp.inner_apply, Fin.sum_univ_three] at this
  simp only [RCLike.inner_apply, conj_trivial] at this
  linear_combination this

private theorem inn (n x : S2) (h : ⟪(n : Ambient), (x : Ambient)⟫ = 0) :
    (n : Ambient) 0 * (x : Ambient) 0 + (n : Ambient) 1 * (x : Ambient) 1
      + (n : Ambient) 2 * (x : Ambient) 2 = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three] at h
  simp only [RCLike.inner_apply, conj_trivial] at h
  linear_combination h

private theorem eqpt (x y : S2) (h : (x : Ambient) 0 = (y : Ambient) 0 ∧ (x : Ambient) 1 = (y : Ambient) 1
    ∧ (x : Ambient) 2 = (y : Ambient) 2) : x = y := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438941.main) := by
  intro hm
  obtain ⟨n, x₁, x₂, x₃, h12, h13, h23, h₁, h₂, h₃, d₁, d₂, d₃⟩ := hm uu uu_smooth
  rw [ND] at d₁ d₂ d₃
  rcases alg _ _ _ _ _ _ _ _ _ _ _ _ (sq1 n) (sq1 x₁) (sq1 x₂) (sq1 x₃) (inn n x₁ h₁) (inn n x₂ h₂)
    (inn n x₃ h₃) d₁ d₂ d₃ with h | h | h
  · exact h12 (eqpt _ _ h)
  · exact h13 (eqpt _ _ h)
  · exact h23 (eqpt _ _ h)
