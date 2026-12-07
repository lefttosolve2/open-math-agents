import OMAStatements.S_oeis_a182755

/-! The two parities use the same cancellation and coprimality argument.
Adapted from the Left to Solve proof by @agchua. -/

open OMA.S_oeis_a182755

private theorem step (n : ℕ) : a (n + 3) = 90 * a (n + 1) := rfl

private theorem odd (k : ℕ) : a (2 * k + 1) = 90 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, step, ih]
    ring

private theorem even (k : ℕ) : a (2 * k + 2) = 35 * 90 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = 2 * k + 1 + 3 by ring, step,
      show 2 * k + 1 + 1 = 2 * k + 2 by ring, ih]
    ring

private theorem noIntermediate {u v t d s f c h : ℕ}
    (hprod : u * v = d * f) (hsum : u + v = s * f)
    (hf : 0 < f) (hs : s ≠ 0) (hsvp : s * u * v ≠ 0)
    (test : ∀ q ∈ Nat.divisors s, ∀ p ∈ Nat.divisors (s * u * v),
      v * q < p → p < t * q → ¬ (d * q * p ∣ s * (u * q + p) * (v * q + p)))
    (hc : 0 < c) (hl : v * c < h) (hr : h < t * c)
    (hd : u * c * (v * c) * h ∣ (u * c + v * c) * (u * c + h) * (v * c + h)) : False := by
  have gpos := Nat.gcd_pos_of_pos_right h hc
  obtain ⟨g, p, q, hg, hcop, rfl, rfl⟩ :
      ∃ g p q : ℕ, 0 < g ∧ Nat.Coprime p q ∧ h = p * g ∧ c = q * g :=
    ⟨Nat.gcd h c, h / Nat.gcd h c, c / Nat.gcd h c, gpos,
      Nat.coprime_div_gcd_div_gcd gpos, (Nat.div_mul_cancel (Nat.gcd_dvd_left h c)).symm,
      (Nat.div_mul_cancel (Nat.gcd_dvd_right h c)).symm⟩
  have hq : 0 < q := Nat.pos_of_ne_zero fun hq => by simp [hq] at hc
  have hl' : v * q < p := Nat.lt_of_mul_lt_mul_right (by simpa only [Nat.mul_assoc] using hl)
  have hr' : p < t * q := Nat.lt_of_mul_lt_mul_right (by simpa only [Nat.mul_assoc] using hr)
  rw [show u * (q * g) * (v * (q * g)) * (p * g) = (u * v) * q * p * (q * g ^ 3) by ring,
    show (u * (q * g) + v * (q * g)) * (u * (q * g) + p * g) * (v * (q * g) + p * g) =
      (u + v) * (u * q + p) * (v * q + p) * (q * g ^ 3) by ring,
    hprod, hsum] at hd
  have hd' : d * q * p ∣ s * (u * q + p) * (v * q + p) := by
    apply Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos hf (Nat.mul_pos hq (pow_pos hg 3)))
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hd
  have hq' : q ∣ s * p ^ 2 := by
    have e := dvd_trans (show q ∣ d * q * p from ⟨d * p, by ring⟩) hd'
    rw [show s * (u * q + p) * (v * q + p) =
      q * (s * (u * v * q + (u + v) * p)) + s * p ^ 2 by ring] at e
    exact (Nat.dvd_add_right (dvd_mul_right q _)).mp e
  have hp' : p ∣ s * u * v * q ^ 2 := by
    have e := dvd_trans (dvd_mul_left p (d * q)) hd'
    rw [show s * (u * q + p) * (v * q + p) =
      p * (s * ((u + v) * q + p)) + s * u * v * q ^ 2 by ring] at e
    exact (Nat.dvd_add_right (dvd_mul_right p _)).mp e
  exact test q (Nat.mem_divisors.mpr ⟨(hcop.symm.pow_right 2).dvd_of_dvd_mul_right hq', hs⟩)
    p (Nat.mem_divisors.mpr ⟨(hcop.pow_right 2).dvd_of_dvd_mul_right hp', hsvp⟩) hl' hr' hd'

private theorem caseA (c : ℕ) (hc : 0 < c) :
    IsLeast {h : ℕ | 35 * c < h ∧
      c * (35 * c) * h ∣ (c + 35 * c) * (c + h) * (35 * c + h)} (90 * c) ∧
    (c + 35 * c) * (c + 90 * c) * (35 * c + 90 * c) = 130 * (c * (35 * c) * (90 * c)) := by
  refine ⟨⟨⟨by omega, 130, by ring⟩, fun h hh => ?_⟩, by ring⟩
  exact not_lt.mp fun ht => noIntermediate (u := 1) (v := 35) (t := 90) (d := 35) (s := 36) (f := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    hc hh.1 ht (by simpa only [one_mul] using hh.2)

private theorem caseB (c : ℕ) (hc : 0 < c) :
    IsLeast {h : ℕ | 90 * c < h ∧
      35 * c * (90 * c) * h ∣ (35 * c + 90 * c) * (35 * c + h) * (90 * c + h)} (90 * (35 * c)) ∧
    (35 * c + 90 * c) * (35 * c + 90 * (35 * c)) * (90 * c + 90 * (35 * c)) =
      130 * (35 * c * (90 * c) * (90 * (35 * c))) := by
  refine ⟨⟨⟨by omega, 130, by ring⟩, fun h hh => ?_⟩, by ring⟩
  exact not_lt.mp fun ht => noIntermediate (u := 35) (v := 90) (t := 3150)
    (d := 126) (s := 5) (f := 25) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) hc hh.1 (by simpa only [← Nat.mul_assoc] using ht) hh.2

theorem OMA.solution : type_of% @OMA.S_oeis_a182755.main := by
  intro n hn
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 3 ∨ n = 2 * k + 4 := ⟨(n - 3) / 2, by omega⟩
  · have e : a (2 * k + 3) = 90 * 90 ^ k := by rw [step, odd]
    rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, show 2 * k + 3 - 2 = 2 * k + 1 by omega,
      e, even, odd]
    exact caseA (90 ^ k) (pow_pos (by norm_num) k)
  · have e : a (2 * k + 3) = 90 * 90 ^ k := by rw [step, odd]
    have e' : a (2 * k + 4) = 90 * (35 * 90 ^ k) := by
      rw [show 2 * k + 4 = 2 * k + 1 + 3 by ring, step,
        show 2 * k + 1 + 1 = 2 * k + 2 by ring, even]
    rw [show 2 * k + 4 - 1 = 2 * k + 3 by omega, show 2 * k + 4 - 2 = 2 * k + 2 by omega,
      e, e', even]
    exact caseB (90 ^ k) (pow_pos (by norm_num) k)
