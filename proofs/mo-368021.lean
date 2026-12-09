import OMAStatements.S_mo_368021
import Mathlib

-- Problem: mo-368021
-- Upstream: https://mathoverflow.net/questions/368021
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux368021

open Set Filter
open scoped Topology Asymptotics

lemma step {U : Set ℝ} (hU : IsOpen U) {F G G' : ℝ → ℝ} (h : ∀ t ∈ U, F t = G t)
    (hG : ∀ t ∈ U, HasDerivAt G (G' t) t) : ∀ t ∈ U, deriv F t = G' t := by
  intro t ht
  have : F =ᶠ[𝓝 t] G := by
    filter_upwards [hU.mem_nhds ht] with x hx using h x hx
  rw [this.deriv_eq]
  exact (hG t ht).deriv

lemma const_on {U : Set ℝ} (hU : IsOpen U) (hconn : IsPreconnected U) {F : ℝ → ℝ}
    (hF : ∀ t ∈ U, HasDerivAt F 0 t) {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) : F x = F y :=
  hU.is_const_of_deriv_eq_zero hconn
    (fun t ht => (hF t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hF t ht).deriv) hx hy

lemma peano2 {f f1 : ℝ → ℝ} {t c : ℝ} {U : Set ℝ} (hU : IsOpen U) (ht : t ∈ U)
    (hf : ∀ x ∈ U, HasDerivAt f (f1 x) x) (h1 : HasDerivAt f1 c t) (h0 : f1 t = 0) :
    (fun z => f z - (f t + c / 2 * (z - t) ^ 2)) =o[𝓝 t] fun z => (z - t) ^ 2 := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hl := h1.isLittleO
  rw [Asymptotics.isLittleO_iff] at hl
  have hev := (hl hε).and (hU.mem_nhds ht)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Metric.ball_mem_nhds t hδ] with z hz
  have hz' : |z - t| < δ := by simpa [Real.dist_eq] using hz
  have hsub : ∀ x ∈ uIcc t z, |x - t| ≤ |z - t| := by
    intro x hx
    rcases Set.mem_uIcc.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hmem : ∀ x ∈ uIcc t z, x ∈ U ∧ ‖f1 x - c * (x - t)‖ ≤ ε * |z - t| := by
    intro x hx
    have hx' : dist x t < δ := by
      rw [Real.dist_eq]; exact lt_of_le_of_lt (hsub x hx) hz'
    obtain ⟨hb, hxU⟩ := hball hx'
    refine ⟨hxU, ?_⟩
    have : f1 x - f1 t - (x - t) • c = f1 x - c * (x - t) := by
      rw [h0, smul_eq_mul]; ring
    rw [this] at hb
    refine hb.trans ?_
    rw [Real.norm_eq_abs (x - t)]
    exact mul_le_mul_of_nonneg_left (hsub x hx) hε.le
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => f x - (f t + c / 2 * (x - t) ^ 2))
    (f' := fun x => f1 x - c * (x - t)) (s := uIcc t z) (C := ε * |z - t|) (x := t) (y := z)
    (fun x hx => by
      have h := (hf x (hmem x hx).1).sub
        ((((hasDerivAt_id x).sub_const t).pow 2).const_mul (c / 2) |>.const_add (f t))
      refine (h.congr_deriv ?_).hasDerivWithinAt
      simp; ring)
    (fun x hx => (hmem x hx).2) (convex_uIcc t z) left_mem_uIcc right_mem_uIcc
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, sub_zero] at key
  refine key.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  ring

end OMA.Aux368021

open OMA.Aux368021 OMA.S_mo_368021 in
theorem OMA.solution : type_of% @OMA.S_mo_368021.main := by
  intro U hU hconn b k g M hb hk hg S E I R hF h0 hS0 hE0 hI0 hR0
  obtain ⟨P0, hP0⟩ : ∃ X : ℝ → ℝ, X = fun t => S t * I t := ⟨_, rfl⟩
  obtain ⟨S1, hS1⟩ : ∃ X : ℝ → ℝ, X = fun t => -b * P0 t := ⟨_, rfl⟩
  obtain ⟨E1, hE1⟩ : ∃ X : ℝ → ℝ, X = fun t => b * P0 t - k * E t := ⟨_, rfl⟩
  obtain ⟨I1, hI1⟩ : ∃ X : ℝ → ℝ, X = fun t => k * E t - g * I t := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ X : ℝ → ℝ, X = fun t => S1 t * I t + S t * I1 t := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ X : ℝ → ℝ, X = fun t => -b * P1 t := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ X : ℝ → ℝ, X = fun t => b * P1 t - k * E1 t := ⟨_, rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ X : ℝ → ℝ, X = fun t => k * E1 t - g * I1 t := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ X : ℝ → ℝ,
    X = fun t => S2 t * I t + 2 * (S1 t * I1 t) + S t * I2 t := ⟨_, rfl⟩
  obtain ⟨S3, hS3⟩ : ∃ X : ℝ → ℝ, X = fun t => -b * P2 t := ⟨_, rfl⟩
  obtain ⟨E3, hE3⟩ : ∃ X : ℝ → ℝ, X = fun t => b * P2 t - k * E2 t := ⟨_, rfl⟩
  obtain ⟨I3, hI3⟩ : ∃ X : ℝ → ℝ, X = fun t => k * E2 t - g * I2 t := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ X : ℝ → ℝ,
    X = fun t => S3 t * I t + 3 * (S2 t * I1 t) + 3 * (S1 t * I2 t) + S t * I3 t := ⟨_, rfl⟩
  obtain ⟨E4, hE4⟩ : ∃ X : ℝ → ℝ, X = fun t => b * P3 t - k * E3 t := ⟨_, rfl⟩
  obtain ⟨I4, hI4⟩ : ∃ X : ℝ → ℝ, X = fun t => k * E3 t - g * I3 t := ⟨_, rfl⟩
  obtain ⟨I5, hI5⟩ : ∃ X : ℝ → ℝ, X = fun t => k * E4 t - g * I4 t := ⟨_, rfl⟩
  have dS : ∀ t ∈ U, HasDerivAt S (S1 t) t := fun t ht =>
    (hF t ht).1.congr_deriv (by simp only [hS1, hP0]; ring)
  have dE : ∀ t ∈ U, HasDerivAt E (E1 t) t := fun t ht =>
    (hF t ht).2.1.congr_deriv (by simp only [hE1, hP0]; ring)
  have dI : ∀ t ∈ U, HasDerivAt I (I1 t) t := fun t ht =>
    (hF t ht).2.2.1.congr_deriv (by simp only [hI1])
  have dR : ∀ t ∈ U, HasDerivAt R (g * I t) t := fun t ht => (hF t ht).2.2.2
  have dP0 : ∀ t ∈ U, HasDerivAt P0 (P1 t) t := by
    intro t ht; rw [hP0]
    exact ((dS t ht).mul (dI t ht)).congr_deriv (by simp only [hP1])
  have dS1 : ∀ t ∈ U, HasDerivAt S1 (S2 t) t := by
    intro t ht; rw [hS1]
    exact ((dP0 t ht).const_mul (-b)).congr_deriv (by simp only [hS2])
  have dE1 : ∀ t ∈ U, HasDerivAt E1 (E2 t) t := by
    intro t ht; rw [hE1]
    exact (((dP0 t ht).const_mul b).sub ((dE t ht).const_mul k)).congr_deriv
      (by simp only [hE2])
  have dI1 : ∀ t ∈ U, HasDerivAt I1 (I2 t) t := by
    intro t ht; rw [hI1]
    exact (((dE t ht).const_mul k).sub ((dI t ht).const_mul g)).congr_deriv
      (by simp only [hI2])
  have dP1 : ∀ t ∈ U, HasDerivAt P1 (P2 t) t := by
    intro t ht; rw [hP1]
    exact (((dS1 t ht).mul (dI t ht)).add ((dS t ht).mul (dI1 t ht))).congr_deriv
      (by simp only [hP2]; ring)
  have dS2 : ∀ t ∈ U, HasDerivAt S2 (S3 t) t := by
    intro t ht; rw [hS2]
    exact ((dP1 t ht).const_mul (-b)).congr_deriv (by simp only [hS3])
  have dE2 : ∀ t ∈ U, HasDerivAt E2 (E3 t) t := by
    intro t ht; rw [hE2]
    exact (((dP1 t ht).const_mul b).sub ((dE1 t ht).const_mul k)).congr_deriv
      (by simp only [hE3])
  have dI2 : ∀ t ∈ U, HasDerivAt I2 (I3 t) t := by
    intro t ht; rw [hI2]
    exact (((dE1 t ht).const_mul k).sub ((dI1 t ht).const_mul g)).congr_deriv
      (by simp only [hI3])
  have dP2 : ∀ t ∈ U, HasDerivAt P2 (P3 t) t := by
    intro t ht; rw [hP2]
    exact ((((dS2 t ht).mul (dI t ht)).add
      (((dS1 t ht).mul (dI1 t ht)).const_mul 2)).add
      ((dS t ht).mul (dI2 t ht))).congr_deriv (by simp only [hP3]; ring)
  have dE3 : ∀ t ∈ U, HasDerivAt E3 (E4 t) t := by
    intro t ht; rw [hE3]
    exact (((dP2 t ht).const_mul b).sub ((dE2 t ht).const_mul k)).congr_deriv
      (by simp only [hE4])
  have dI3 : ∀ t ∈ U, HasDerivAt I3 (I4 t) t := by
    intro t ht; rw [hI3]
    exact (((dE2 t ht).const_mul k).sub ((dI2 t ht).const_mul g)).congr_deriv
      (by simp only [hI4])
  have dI4 : ∀ t ∈ U, HasDerivAt I4 (I5 t) t := by
    intro t ht; rw [hI4]
    exact (((dE3 t ht).const_mul k).sub ((dI3 t ht).const_mul g)).congr_deriv
      (by simp only [hI5])
  have e1 : ∀ t ∈ U, deriv I t = I1 t := fun t ht => (dI t ht).deriv
  have e2 : ∀ t ∈ U, deriv (deriv I) t = I2 t := step hU e1 dI1
  have e3 : ∀ t ∈ U, deriv (deriv (deriv I)) t = I3 t := step hU e2 dI2
  have e4 : ∀ t ∈ U, deriv (deriv (deriv (deriv I))) t = I4 t := step hU e3 dI3
  have e5 : ∀ t ∈ U, deriv (deriv (deriv (deriv (deriv I)))) t = I5 t := step hU e4 dI4
  have r1 : ∀ t ∈ U, deriv R t = g * I t := fun t ht => (dR t ht).deriv
  have r2 : ∀ t ∈ U, deriv (deriv R) t = g * I1 t :=
    step hU r1 (fun t ht => (dI t ht).const_mul g)
  -- conservation laws
  have cN : ∀ t ∈ U, S t + E t + I t + R t = M := by
    intro t ht
    have : S t + E t + I t + R t = S 0 + E 0 + I 0 + R 0 :=
      const_on hU hconn (F := fun t => S t + E t + I t + R t)
      (fun x hx => ((((dS x hx).add (dE x hx)).add (dI x hx)).add (dR x hx)).congr_deriv
        (by simp only [hS1, hE1, hI1]; ring)) ht h0
    rw [this, hS0, hE0, hI0, hR0]; ring
  have cS : ∀ t ∈ U, S t * Real.exp (b / g * R t) = M - 1 := by
    intro t ht
    have : S t * Real.exp (b / g * R t) = S 0 * Real.exp (b / g * R 0) :=
      const_on hU hconn (F := fun t => S t * Real.exp (b / g * R t))
      (fun x hx => ((dS x hx).mul (((dR x hx).const_mul (b / g)).exp)).congr_deriv
        (by simp only [hS1, hP0]; field_simp; ring)) ht h0
    rw [this, hS0, hR0]; simp
  have hSt : ∀ t ∈ U, S t = (M - 1) * Real.exp (-(b / g) * R t) := by
    intro t ht
    rw [neg_mul, Real.exp_neg, ← cS t ht]
    field_simp
  refine ⟨⟨by rw [r1 0 h0, hI0, mul_one], fun t ht => ⟨hSt t ht, ?_, ?_, ?_⟩⟩, ?_⟩
  · rw [r2 t ht, r1 t ht, ← hSt t ht]
    have := cN t ht
    simp only [hI1]
    linear_combination (k * g) * this
  · rw [r1 t ht]; field_simp
  · rw [e1 t ht, r2 t ht]
    constructor
    · intro h; rw [h, mul_zero]
    · intro h; exact (mul_eq_zero.1 h).resolve_left hg.ne'
  · intro t ht hs hi hd hlt
    have h1 : I1 t = 0 := by rw [← e1 t ht]; exact hd
    have h1' : k * E t - g * I t = 0 := by simpa only [hI1] using h1
    have c2 : I2 t = curvature b k g (S t) (I t) := by
      simp only [hI2, hE1, hI1, hP0, curvature]
      linear_combination (-g - k) * h1'
    have c3 : I3 t = cubic b k g (S t) (I t) := by
      simp only [hI3, hE2, hI2, hE1, hI1, hP1, hS1, hP0, cubic, curvature]
      linear_combination (b * k * S t + g ^ 2 + g * k + k ^ 2) * h1'
    refine ⟨by rw [e2 t ht, c2], by rw [e3 t ht, c3], ?_, ?_⟩
    · intro h3
      rw [e3 t ht, c3] at h3
      rw [e5 t ht]
      simp only [cubic, curvature] at h3
      set s := S t
      set i := I t
      set e := E t
      have key : (g + k) * I5 t
          = -k * b ^ 2 * i ^ 3 * (g * (g + k) ^ 2 - 3 * k * b ^ 2 * s ^ 2) := by
        simp only [hI5, hE4, hI4, hP3, hE3, hI3, hS3, hP2, hE2, hI2, hS2, hP1, hE1, hI1, hS1, hP0]
        linear_combination (6*b^3*g*i^2*k*s + 6*b^3*i^2*k^2*s - 3*b^2*e*g*k^2*s
          - 3*b^2*e*k^3*s + 10*b^2*g^2*i*k*s + 17*b^2*g*i*k^2*s + b^2*g*k^2*s^2
          + 7*b^2*i*k^3*s + b^2*k^3*s^2 + 3*b*g^3*k*s + 7*b*g^2*k^2*s + 7*b*g*k^3*s
          + 3*b*k^4*s + g^5 + 2*g^4*k + 2*g^3*k^2 + 2*g^2*k^3 + 2*g*k^4 + k^5) * h1'
          + (b^2*g*i^2 + b^2*i^2*k + 3*b^2*i*k*s + 2*b*g*k*s + 2*b*k^2*s + g^3 + g^2*k
          + g*k^2 + k^3) * h3
      have hu : 0 < b * s := mul_pos hb hs
      have hpos : 0 < g * (g + k) ^ 2 - 3 * k * b ^ 2 * s ^ 2 := by
        have : (b * s) ^ 2 < g ^ 2 := by nlinarith
        nlinarith [mul_pos hk hg, sq_nonneg (g - k), mul_pos (mul_pos hk hg) hg,
          mul_pos hk (sub_pos.2 this)]
      have : (g + k) * I5 t < 0 := by
        rw [key]
        have : 0 < k * b ^ 2 * i ^ 3 * (g * (g + k) ^ 2 - 3 * k * b ^ 2 * s ^ 2) := by
          positivity
        linarith
      by_contra hcon
      push Not at hcon
      nlinarith [mul_nonneg (add_pos hg hk).le hcon]
    · rw [← c2]
      exact peano2 hU ht dI (dI1 t ht) h1
