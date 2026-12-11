-- Upstream: statements/mo-30306.lean (declaration OMA.S_mo_30306.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_30306
import Mathlib

open OMA.S_mo_30306

namespace SB30306

lemma cancel1 (θ : ℝ) (z : ℂ) :
    Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * (Complex.exp ((θ : ℂ) * Complex.I) * z) = z := by
  rw [← mul_assoc, ← Complex.exp_add]
  have h : ((-θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [h, Complex.exp_zero, one_mul]

lemma cancel2 (θ : ℝ) (z : ℂ) :
    Complex.exp ((θ : ℂ) * Complex.I) * (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * z) = z := by
  rw [← mul_assoc, ← Complex.exp_add]
  have h : (θ : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [h, Complex.exp_zero, one_mul]

lemma hdot {n : ℕ} (u q b : Fin n → ℝ) (t : ℝ) :
    dot u (fun i => q i + t * b i) = dot u q + t * dot u b := by
  simp only [dot, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma dot_comm' {n : ℕ} (u v : Fin n → ℝ) : dot u v = dot v u := by
  simp only [dot, mul_comm]

lemma normSq_ne {n : ℕ} (b : Fin n → ℝ) (hb : b ≠ 0) : dot b b ≠ 0 := by
  intro h
  apply hb
  funext i
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (b i))).1 h
  simpa using h0 i (Finset.mem_univ _)

lemma phase_quad {n : ℕ} (a b q : Fin n → ℝ) (hb : b ≠ 0) (t : ℝ) :
    chirpPhase a b (fun i => q i + t * b i) =
      chirpPhase a b q + dot a q * t + dot a b / 2 * t ^ 2 := by
  have hN := normSq_ne b hb
  simp only [chirpPhase, normSq, hdot]
  field_simp
  ring

lemma phase_deriv {n : ℕ} (a b q : Fin n → ℝ) (hb : b ≠ 0) :
    HasDerivAt (fun t : ℝ => chirpPhase a b (fun i => q i + t * b i)) (dot a q) 0 := by
  have hf : (fun t : ℝ => chirpPhase a b (fun i => q i + t * b i)) =
      fun t => chirpPhase a b q + dot a q * t + dot a b / 2 * t ^ 2 :=
    funext (phase_quad a b q hb)
  rw [hf]
  have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (dot a q)).const_add (chirpPhase a b q)
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (dot a b / 2)
  have h3 := h1.add h2
  have e : ((fun x => chirpPhase a b q + dot a q * id x) + fun y => dot a b / 2 * y ^ 2) =
      fun t : ℝ => chirpPhase a b q + dot a q * t + dot a b / 2 * t ^ 2 := by
    funext t; simp
  rw [e] at h3
  exact h3.congr_deriv (by simp)

lemma gamma0 {n : ℕ} (q b : Fin n → ℝ) : (fun i => q i + (0 : ℝ) * b i) = q := by
  funext i; simp

end SB30306

open SB30306 in
theorem OMA.solution : type_of% @OMA.S_mo_30306.main := by
  refine ⟨fun n a b ψ q hb hdiff => ⟨cancel1 _ _, cancel2 _ _, ?_, ?_⟩,
    fun n a b k q hb => ⟨?_, ?_⟩, fun n v x y ψ₁ ψ₂ k p₁ p₂ => ⟨?_, ?_, ?_, ?_⟩,
    fun R ψ₁ ψ₂ h1 h2 => ?_⟩
  · simp only [chirpUnitary]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · have hf := phase_deriv a b q hb
    have hE := ((hf.ofReal_comp).mul_const Complex.I).cexp
    have hg := hdiff.hasDerivAt
    have hP := hE.mul hg
    have hd : deriv (fun t : ℝ => chirpUnitary a b ψ (fun i => q i + t * b i)) 0 =
        Complex.exp (((chirpPhase a b (fun i => q i + (0 : ℝ) * b i) : ℝ) : ℂ) * Complex.I) *
          (((dot a q : ℝ) : ℂ) * Complex.I) * ψ (fun i => q i + (0 : ℝ) * b i) +
        Complex.exp (((chirpPhase a b (fun i => q i + (0 : ℝ) * b i) : ℝ) : ℂ) * Complex.I) *
          deriv (fun t : ℝ => ψ (fun i => q i + t * b i)) 0 := hP.deriv
    simp only [phiOp, chirpUnitaryInv, dirMom]
    rw [hd, gamma0]
    have he : Complex.exp (((-chirpPhase a b q : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((chirpPhase a b q : ℝ) : ℂ) * Complex.I) = 1 := by
      have := cancel1 (chirpPhase a b q) 1
      rwa [mul_one] at this
    linear_combination (((dot a q : ℝ) : ℂ) * ψ q) * Complex.I_sq +
      (Complex.I * (((dot a q : ℝ) : ℂ) * Complex.I * ψ q +
        deriv (fun t : ℝ => ψ (fun i => q i + t * b i)) 0)) * he
  · simp only [eigenFn]
    exact Complex.norm_exp_ofReal_mul_I _
  · have hf := phase_deriv a b q hb
    have hk : HasDerivAt (fun t : ℝ => dot k (fun i => q i + t * b i)) (dot k b) 0 := by
      have e : (fun t : ℝ => dot k (fun i => q i + t * b i)) = fun t => dot k q + t * dot k b :=
        funext (hdot k q b)
      rw [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dot k b)).const_add (dot k q)
    have hE := (((hk.sub hf).ofReal_comp).mul_const Complex.I).cexp
    have hd : deriv (fun t : ℝ => eigenFn a b k (fun i => q i + t * b i)) 0 =
        Complex.exp (((dot k (fun i => q i + (0 : ℝ) * b i) -
          chirpPhase a b (fun i => q i + (0 : ℝ) * b i) : ℝ) : ℂ) * Complex.I) *
          (((dot k b - dot a q : ℝ) : ℂ) * Complex.I) := hE.deriv
    simp only [phiOp, dirMom]
    rw [hd, gamma0, dot_comm' b k]
    simp only [eigenFn]
    push_cast
    linear_combination (-(Complex.exp (((dot k q : ℂ) - (chirpPhase a b q : ℂ)) * Complex.I) *
      ((dot k b : ℂ) - (dot a q : ℂ)))) * Complex.I_sq
  · by_cases hx : dot v k < x <;> by_cases hy : dot v k < y <;> simp [specProj, hx, hy, lt_min_iff]
  · by_cases h : dot v k < x <;> simp [specProj, h]
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · have hF : Continuous (fun t => starRingEnd ℂ (ψ₁ t) * ψ₂ t) :=
      (Complex.continuous_conj.comp h1).mul h2
    have hD : ∀ x : ℝ, HasDerivAt (spectralCDF R ψ₁ ψ₂) (starRingEnd ℂ (ψ₁ x) * ψ₂ x) x :=
      fun x => (hF.integral_hasStrictDerivAt (-R) x).hasDerivAt
    refine ⟨hD, ?_⟩
    have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R)
      (u := fun t : ℝ => (t : ℂ)) (u' := fun _ => (1 : ℂ)) (v := spectralCDF R ψ₁ ψ₂)
      (v' := fun t => starRingEnd ℂ (ψ₁ t) * ψ₂ t)
      (fun x _ => by simpa using (hasDerivAt_id x).ofReal_comp) (fun x _ => hD x)
      intervalIntegrable_const (hF.intervalIntegrable _ _)
    rw [key]
    simp [spectralCDF]
