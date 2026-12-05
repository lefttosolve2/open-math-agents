import OMAStatements.S_mo_510146

namespace MO510146Proof

open OMA.S_mo_510146 Real

private lemma phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma phase_ne_zero (t : ℝ) : phase t ≠ 0 :=
  Complex.exp_ne_zero _

private lemma phase_pi : phase Real.pi = -1 := by
  simp [phase, Complex.exp_pi_mul_I]

private lemma phase_eq_one_iff (t : ℝ) : phase t = 1 ↔ ∃ k : ℤ, t = k * (2 * Real.pi) := by
  rw [phase, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : (t : ℂ) * Complex.I = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hk]
      push_cast
      ring
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

private lemma part1 (θ φ ψ t : ℝ) :
    (euler θ φ (ψ + t) = euler θ φ ψ ↔ ∃ k : ℤ, t = k * (4 * Real.pi)) ∧
    euler θ φ (ψ + 2 * Real.pi) = -(euler θ φ ψ) := by
  constructor
  · constructor
    · intro h
      have h1 : (Real.cos (θ / 2) : ℂ) * phase ((ψ + t + φ) / 2) =
          (Real.cos (θ / 2) : ℂ) * phase ((ψ + φ) / 2) := congrArg Prod.fst h
      have h2 : (Real.sin (θ / 2) : ℂ) * phase ((ψ + t - φ) / 2) =
          (Real.sin (θ / 2) : ℂ) * phase ((ψ - φ) / 2) := congrArg Prod.snd h
      have hnz : Real.cos (θ / 2) ≠ 0 ∨ Real.sin (θ / 2) ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have hsc := Real.sin_sq_add_cos_sq (θ / 2)
        rw [hboth.1, hboth.2] at hsc
        norm_num at hsc
      have hp : phase (t / 2) = 1 := by
        rcases hnz with hc | hs
        · have hcC : (Real.cos (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
          have heq := mul_left_cancel₀ hcC h1
          have hsplit : (ψ + t + φ) / 2 = (ψ + φ) / 2 + t / 2 := by ring
          rw [hsplit, phase_add] at heq
          have heq' : phase ((ψ + φ) / 2) * phase (t / 2) = phase ((ψ + φ) / 2) * 1 := by
            simpa using heq
          exact mul_left_cancel₀ (phase_ne_zero _) heq'
        · have hsC : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
          have heq := mul_left_cancel₀ hsC h2
          have hsplit : (ψ + t - φ) / 2 = (ψ - φ) / 2 + t / 2 := by ring
          rw [hsplit, phase_add] at heq
          have heq' : phase ((ψ - φ) / 2) * phase (t / 2) = phase ((ψ - φ) / 2) * 1 := by
            simpa using heq
          exact mul_left_cancel₀ (phase_ne_zero _) heq'
      rcases (phase_eq_one_iff (t / 2)).mp hp with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    · rintro ⟨k, rfl⟩
      have hp : phase (k * (4 * Real.pi) / 2) = 1 :=
        (phase_eq_one_iff _).mpr ⟨k, by ring⟩
      apply Prod.ext
      · change (Real.cos (θ / 2) : ℂ) * phase ((ψ + k * (4 * Real.pi) + φ) / 2) =
          (Real.cos (θ / 2) : ℂ) * phase ((ψ + φ) / 2)
        have hsplit : (ψ + k * (4 * Real.pi) + φ) / 2 =
            (ψ + φ) / 2 + k * (4 * Real.pi) / 2 := by ring
        rw [hsplit, phase_add, hp, mul_one]
      · change (Real.sin (θ / 2) : ℂ) * phase ((ψ + k * (4 * Real.pi) - φ) / 2) =
          (Real.sin (θ / 2) : ℂ) * phase ((ψ - φ) / 2)
        have hsplit : (ψ + k * (4 * Real.pi) - φ) / 2 =
            (ψ - φ) / 2 + k * (4 * Real.pi) / 2 := by ring
        rw [hsplit, phase_add, hp, mul_one]
  · apply Prod.ext
    · change (Real.cos (θ / 2) : ℂ) * phase ((ψ + 2 * Real.pi + φ) / 2) =
        -((Real.cos (θ / 2) : ℂ) * phase ((ψ + φ) / 2))
      have hsplit : (ψ + 2 * Real.pi + φ) / 2 = (ψ + φ) / 2 + Real.pi := by ring
      rw [hsplit, phase_add, phase_pi]
      ring
    · change (Real.sin (θ / 2) : ℂ) * phase ((ψ + 2 * Real.pi - φ) / 2) =
        -((Real.sin (θ / 2) : ℂ) * phase ((ψ - φ) / 2))
      have hsplit : (ψ + 2 * Real.pi - φ) / 2 = (ψ - φ) / 2 + Real.pi := by ring
      rw [hsplit, phase_add, phase_pi]
      ring

private lemma part2 (u ψ t : ℝ) (hu : 0 < u) :
    ((u / 2 : ℝ) : ℂ) * phase (ψ + t) = ((u / 2 : ℝ) : ℂ) * phase ψ ↔
      ∃ k : ℤ, t = k * (2 * Real.pi) := by
  have huC : ((u / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  constructor
  · intro h
    have heq := mul_left_cancel₀ huC h
    rw [phase_add] at heq
    have heq' : phase ψ * phase t = phase ψ * 1 := by simpa using heq
    exact (phase_eq_one_iff t).mp (mul_left_cancel₀ (phase_ne_zero ψ) heq')
  · intro hk
    have hp : phase t = 1 := (phase_eq_one_iff t).mpr hk
    rw [phase_add, hp, mul_one]

private lemma part3 (u ψ du dψ : ℝ) :
    (du * Real.cos ψ / 2 - u * Real.sin ψ * dψ / 2) ^ 2 +
      (du * Real.sin ψ / 2 + u * Real.cos ψ * dψ / 2) ^ 2 =
      (du ^ 2 + u ^ 2 * dψ ^ 2) / 4 := by
  linear_combination ((du ^ 2 + u ^ 2 * dψ ^ 2) / 4) * Real.sin_sq_add_cos_sq ψ

private lemma part4 (p q : ℂ × ℂ) : invMap p = invMap q ↔ p = q ∨ p = -q := by
  constructor
  · intro h
    have h1 : p.1 ^ 2 = q.1 ^ 2 := congrArg Prod.fst h
    have h12 : p.1 * p.2 = q.1 * q.2 := congrArg (fun x => x.2.1) h
    have h2 : p.2 ^ 2 = q.2 ^ 2 := congrArg (fun x => x.2.2) h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h1p | h1n
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h2p | h2n
      · left
        exact Prod.ext h1p h2p
      · have h2q : (2 : ℂ) * (q.1 * q.2) = 0 := by
          rw [h1p, h2n] at h12
          linear_combination -h12
        have hq0 : q.1 * q.2 = 0 := (mul_eq_zero.mp h2q).resolve_left two_ne_zero
        rcases mul_eq_zero.mp hq0 with hq1 | hq2
        · right
          apply Prod.ext
          · simp [h1p, hq1]
          · exact h2n
        · left
          apply Prod.ext
          · exact h1p
          · simp [h2n, hq2]
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h2p | h2n
      · have h2q : (2 : ℂ) * (q.1 * q.2) = 0 := by
          rw [h1n, h2p] at h12
          linear_combination -h12
        have hq0 : q.1 * q.2 = 0 := (mul_eq_zero.mp h2q).resolve_left two_ne_zero
        rcases mul_eq_zero.mp hq0 with hq1 | hq2
        · left
          apply Prod.ext
          · simp [h1n, hq1]
          · exact h2p
        · right
          apply Prod.ext
          · exact h1n
          · simp [h2p, hq2]
      · right
        exact Prod.ext h1n h2n
  · rintro (rfl | rfl)
    · rfl
    · dsimp [invMap]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

end MO510146Proof

theorem OMA.solution : type_of% @OMA.S_mo_510146.main :=
  ⟨MO510146Proof.part1, MO510146Proof.part2, MO510146Proof.part3, MO510146Proof.part4⟩
