import OMAStatements.S_mo_131653

namespace OMA.S_mo_131653

/-- Every odd square is congruent to 1 mod 8. -/
private lemma odd_sq_mod_8 (j : ℕ) : (2 * j + 1) ^ 2 % 8 = 1 := by
  have h : (2 * j + 1) ^ 2 = 4 * (j * (j + 1)) + 1 := by ring
  rw [h]
  have h2 : 2 ∣ j * (j + 1) := by
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self j
    exact ⟨k, by linarith⟩
  obtain ⟨k, hk⟩ := h2
  rw [hk]
  have h3 : 4 * (2 * k) = 8 * k := by ring
  rw [h3]
  omega

/-- `f` is supported on exponents congruent to 1 mod 8. -/
private lemma f_supported : ∀ n, PowerSeries.coeff n f ≠ 0 → n % 8 = 1 % 8 := by
  intro n hn
  classical
  unfold f at hn
  rw [PowerSeries.coeff_mk] at hn
  have hex : ∃ j : ℕ, n = (2 * j + 1) ^ 2 := by
    by_contra hc
    simp [hc] at hn
  obtain ⟨j, hj⟩ := hex
  rw [hj, odd_sq_mod_8 j]

/-- If `g` is supported on residue `a mod 8` and `h` on residue `b mod 8`,
then `g * h` is supported on residue `(a + b) mod 8`. -/
private lemma supported_mul {a b : ℕ} {g h : PowerSeries (ZMod 2)}
    (hg : ∀ n, PowerSeries.coeff n g ≠ 0 → n % 8 = a % 8)
    (hh : ∀ n, PowerSeries.coeff n h ≠ 0 → n % 8 = b % 8) :
    ∀ n, PowerSeries.coeff n (g * h) ≠ 0 → n % 8 = (a + b) % 8 := by
  intro n hn
  rw [PowerSeries.coeff_mul] at hn
  have hne : ∃ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 h ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hn (Finset.sum_eq_zero hc)
  obtain ⟨p, hp_mem, hp_ne⟩ := hne
  obtain ⟨i, j⟩ := p
  rw [Finset.mem_antidiagonal] at hp_mem
  have hi : PowerSeries.coeff i g ≠ 0 := fun h => hp_ne (by rw [h, zero_mul])
  have hj : PowerSeries.coeff j h ≠ 0 := fun h => hp_ne (by rw [h, mul_zero])
  have hia := hg i hi
  have hjb := hh j hj
  rw [← hp_mem, Nat.add_mod, hia, hjb, ← Nat.add_mod]

/-- The main statement: exponents of nonzero coefficients of `f ^ k` are `≡ k (mod 8)`. -/
theorem main_proof : ∀ k m : ℕ, PowerSeries.coeff m (f ^ k) ≠ 0 → m % 8 = k % 8 := by
  intro k
  induction k with
  | zero =>
    intro n hn
    simp only [pow_zero] at hn
    simp only [Nat.zero_mod]
    have hn0 : n = 0 := by
      by_contra h
      rw [PowerSeries.coeff_one] at hn
      simp [h] at hn
    rw [hn0]
  | succ k ih =>
    intro n hn
    rw [pow_add f k 1] at hn
    simp only [pow_one] at hn
    exact supported_mul ih f_supported n hn

end OMA.S_mo_131653

theorem OMA.solution : type_of% @OMA.S_mo_131653.main := by
  exact OMA.S_mo_131653.main_proof
