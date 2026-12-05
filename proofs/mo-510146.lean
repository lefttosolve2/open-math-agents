import OMAStatements.S_mo_510146
import Mathlib

open OMA.S_mo_510146

theorem OMA.aux510146_phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem OMA.aux510146_phase_ne (x : ℝ) : phase x ≠ 0 := by
  unfold phase
  exact Complex.exp_ne_zero _

theorem OMA.aux510146_phase_pi : phase Real.pi = -1 := by
  unfold phase
  exact Complex.exp_pi_mul_I

theorem OMA.aux510146_phase_one (t : ℝ) :
    phase t = 1 ↔ ∃ k : ℤ, t = k * (2 * Real.pi) := by
  unfold phase
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : (t : ℂ) * Complex.I = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hn]; push_cast; ring
    have h2 := mul_right_cancel₀ Complex.I_ne_zero h
    exact_mod_cast h2
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_mo_510146.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ φ ψ t
    have e1 : (ψ + t + φ) / 2 = (ψ + φ) / 2 + t / 2 := by ring
    have e2 : (ψ + t - φ) / 2 = (ψ - φ) / 2 + t / 2 := by ring
    have e3 : (ψ + 2 * Real.pi + φ) / 2 = (ψ + φ) / 2 + Real.pi := by ring
    have e4 : (ψ + 2 * Real.pi - φ) / 2 = (ψ - φ) / 2 + Real.pi := by ring
    refine ⟨?_, ?_⟩
    · have key : euler θ φ (ψ + t) = euler θ φ ψ ↔ phase (t / 2) = 1 := by
        unfold euler
        rw [e1, e2, OMA.aux510146_phase_add, OMA.aux510146_phase_add]
        simp only [Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2⟩
          have hcs : Real.cos (θ / 2) ≠ 0 ∨ Real.sin (θ / 2) ≠ 0 := by
            by_contra hcon
            push_neg at hcon
            have hsc := Real.sin_sq_add_cos_sq (θ / 2)
            rw [hcon.1, hcon.2] at hsc
            norm_num at hsc
          rcases hcs with hc | hs
          · have hne : ((Real.cos (θ / 2) : ℝ) : ℂ) * phase ((ψ + φ) / 2) ≠ 0 :=
              mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) (OMA.aux510146_phase_ne _)
            have h1' : ((Real.cos (θ / 2) : ℝ) : ℂ) * phase ((ψ + φ) / 2) * phase (t / 2)
                = ((Real.cos (θ / 2) : ℝ) : ℂ) * phase ((ψ + φ) / 2) * 1 := by
              linear_combination h1
            exact mul_left_cancel₀ hne h1'
          · have hne : ((Real.sin (θ / 2) : ℝ) : ℂ) * phase ((ψ - φ) / 2) ≠ 0 :=
              mul_ne_zero (Complex.ofReal_ne_zero.mpr hs) (OMA.aux510146_phase_ne _)
            have h2' : ((Real.sin (θ / 2) : ℝ) : ℂ) * phase ((ψ - φ) / 2) * phase (t / 2)
                = ((Real.sin (θ / 2) : ℝ) : ℂ) * phase ((ψ - φ) / 2) * 1 := by
              linear_combination h2
            exact mul_left_cancel₀ hne h2'
        · intro h
          rw [h]
          simp
      rw [key, OMA.aux510146_phase_one]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k, by linear_combination 2 * hk⟩
      · rintro ⟨k, hk⟩
        exact ⟨k, by linear_combination (1 / 2 : ℝ) * hk⟩
    · unfold euler
      rw [e3, e4, OMA.aux510146_phase_add, OMA.aux510146_phase_add, OMA.aux510146_phase_pi]
      simp only [Prod.neg_mk, Prod.mk.injEq]
      constructor <;> ring
  · intro u ψ t hu
    rw [OMA.aux510146_phase_add, ← OMA.aux510146_phase_one t]
    have hu2 : ((u / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    constructor
    · intro h
      have h' : ((u / 2 : ℝ) : ℂ) * phase ψ * phase t = ((u / 2 : ℝ) : ℂ) * phase ψ * 1 := by
        linear_combination h
      exact mul_left_cancel₀ (mul_ne_zero hu2 (OMA.aux510146_phase_ne _)) h'
    · intro h
      rw [h, mul_one]
  · intro u ψ du dψ
    linear_combination ((du ^ 2 + u ^ 2 * dψ ^ 2) / 4) * Real.sin_sq_add_cos_sq ψ
  · intro p q
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    unfold invMap
    simp only [Prod.mk.injEq, Prod.neg_mk]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with e1 | e1 <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with e3 | e3
      · exact Or.inl ⟨e1, e3⟩
      · have hz : q1 * q2 = 0 := by
          rw [e1, e3] at h2
          linear_combination (-1 / 2 : ℂ) * h2
        rcases mul_eq_zero.mp hz with z | z
        · right
          exact ⟨by simp [e1, z], e3⟩
        · left
          exact ⟨e1, by simp [e3, z]⟩
      · have hz : q1 * q2 = 0 := by
          rw [e1, e3] at h2
          linear_combination (-1 / 2 : ℂ) * h2
        rcases mul_eq_zero.mp hz with z | z
        · left
          exact ⟨by simp [e1, z], e3⟩
        · right
          exact ⟨e1, by simp [e3, z]⟩
      · exact Or.inr ⟨e1, e3⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨by ring, by ring, by ring⟩
