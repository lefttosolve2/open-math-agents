import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1

theorem L1 : ∀ (a : ℕ → ℂ) (N : ℕ), (∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors, if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) → ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n := by
  intro a N h m n hmn
  rw [h m n, Nat.Coprime.gcd_eq_one hmn]
  simp [Nat.divisors_one, Finset.sum_singleton, Nat.coprime_one_left]

theorem L2 : ∀ (p r : ℕ), p.Prime → p.gcd (p ^ (r + 1)) = p := by
  intro p r _hp
  exact Nat.gcd_eq_left (dvd_pow_self p (Nat.succ_ne_zero r))

theorem L3 : ∀ (p r : ℕ), p.Prime → p * p ^ (r + 1) / p ^ 2 = p ^ r := by
  intro p r hp
  have e : p * p ^ (r + 1) = p ^ 2 * p ^ r := by ring
  rw [e, Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]

theorem L4 : ∀ (a : ℕ → ℂ) (N : ℕ), (∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors, if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) → ∀ p r : ℕ, p.Prime → ¬ p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r) := by
  intro a N h p r hp hpN
  have h1 := h p (p ^ (r + 1))
  rw [L2 p r hp, hp.divisors, Finset.sum_pair hp.one_lt.ne, if_pos (Nat.coprime_one_left N), if_pos ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN), one_pow, Nat.div_one, L3 p r hp, show p * p ^ (r + 1) = p ^ (r + 2) by ring] at h1
  push_cast at h1
  linear_combination -h1

theorem L5 : ∀ (a : ℕ → ℂ) (N : ℕ), (∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors, if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) → ∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) := by
  intro a N h p r hp hpN
  have h1 := h p (p ^ (r + 1))
  rw [L2 p r hp, hp.divisors, Finset.sum_pair hp.one_lt.ne,
    if_pos (Nat.coprime_one_left N),
    if_neg (fun hc => (Nat.Prime.coprime_iff_not_dvd hp).mp hc hpN),
    one_pow, Nat.div_one, show p * p ^ (r + 1) = p ^ (r + 2) by ring] at h1
  push_cast at h1
  linear_combination -h1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1.H2 := by
  intro a N ha h
  exact ⟨L1 a N h, L4 a N h, L5 a N h⟩
