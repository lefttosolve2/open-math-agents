import OMAStatements.S_mo_505998

open OMA.S_mo_505998

private theorem two_or_ten_of_dvd (t : ℕ) (hm : t % 4 = 2) (hd : t ∣ 5120) :
    t = 2 ∨ t = 10 := by
  let u := t / 2
  have ht : t = 2 * u := by dsimp [u]; omega
  have hu : ¬ 2 ∣ u := by omega
  have hc : u.Coprime (2^9) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hu).symm).pow_right 9
  have hd' : 2 * u ∣ 2 * (2^9 * 5) := by simpa [← ht] using hd
  have hu5 : u ∣ 5 := hc.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left (by decide)).mp hd')
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hu5 with h | h <;> omega

private theorem only_solution (p : ℕ) (s : ℤ)
    (hp : p.Prime) (hs : s^2 = (48:ℤ)*p+52) (hd : (s+12) ∣ (5120:ℤ)) :
    p = 3 ∧ s = -14 := by
  have hp2 := hp.two_le
  have hmod : s^2 % 16 = 4 := by rw [hs]; omega
  rw [pow_two, Int.mul_emod] at hmod
  have hs0 : 0 ≤ s % 16 := Int.emod_nonneg _ (by decide)
  have hs16 : s % 16 < 16 := Int.emod_lt_of_pos _ (by decide)
  have hs4 : s % 4 = 2 := by
    interval_cases h : s % 16 <;> norm_num at hmod <;> omega
  have hdiv : (s+12).natAbs ∣ 5120 := by
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  have habs : (s+12).natAbs % 4 = 2 := by omega
  have hf := two_or_ten_of_dvd _ habs hdiv
  have hs_values : s = -14 ∨ s = -10 ∨ s = -22 ∨ s = -2 := by omega
  rcases hs_values with rfl | rfl | rfl | rfl
  · norm_num at hs; omega
  · norm_num at hs; omega
  · norm_num at hs
    have hp9 : p = 9 := by omega
    subst p
    exact ((by decide : ¬ Nat.Prime 9) hp).elim
  · norm_num at hs; omega

theorem solutions_eq_singleton : solutions = {(3, -14)} := by
  ext ⟨p, s⟩
  constructor
  · intro h
    change p.Prime ∧ p ≤ 5000 ∧ _ ∧ _ ∧ _ at h
    obtain ⟨hp, -, -, hs, hd⟩ := h
    have hs' : s^2 = (48 : ℤ)*p+52 := by norm_num at hs ⊢; linarith
    have hd' : (s+12) ∣ (5120:ℤ) := by
      have hh : |s+12| ∣ (-5120:ℤ) := by norm_num at hd ⊢; simpa using hd
      simpa using (abs_dvd (s+12) (-5120:ℤ)).mp hh
    obtain ⟨rfl, rfl⟩ := only_solution p s hp hs' hd'
    simp
  · intro h
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    norm_num [solutions]
    decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_505998.main) := by
  rw [solutions_eq_singleton]
  simp

