import OMAReductions.R_oeis_a128666_R1

open OMA.S_oeis_a128666

private def factMod : ℕ → ℕ → ℕ
  | 0, M => 1 % M
  | k + 1, M => ((k + 1) * factMod k M) % M

private lemma factMod_eq : ∀ (k M : ℕ), factMod k M = k.factorial % M := by
  intro k M
  induction k with
  | zero => simp [factMod]
  | succ k ih =>
    simp only [factMod, ih, Nat.factorial_succ]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma wilson_of_factMod (n p : ℕ) (hp : p.Prime) (hnp : n ≤ p)
    (hmod : ((factMod (n - 1) (p ^ 2) * factMod (p - n) (p ^ 2) : ℤ) - (-1 : ℤ) ^ n) % (p : ℤ) ^ 2 = 0) :
    IsGenWilsonPrime n p := by
  refine ⟨hp, hnp, ?_⟩
  rw [factMod_eq, factMod_eq] at hmod
  have hdvd : (p : ℤ) ^ 2 ∣ (((n - 1).factorial % p ^ 2 * ((p - n).factorial % p ^ 2) : ℕ) : ℤ) - (-1 : ℤ) ^ n := by
    have := Int.dvd_of_emod_eq_zero hmod
    push_cast at this ⊢
    exact this
  have hcong : (((n - 1).factorial * (p - n).factorial : ℕ) : ℤ) ≡
      (((n - 1).factorial % p ^ 2 * ((p - n).factorial % p ^ 2) : ℕ) : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    rw [← Nat.cast_pow, Int.natCast_modEq_iff]
    exact Nat.ModEq.mul (Nat.mod_modEq _ _).symm (Nat.mod_modEq _ _).symm
  have hsub : (((n - 1).factorial * (p - n).factorial : ℕ) : ℤ) - (-1 : ℤ) ^ n ≡
      (((n - 1).factorial % p ^ 2 * ((p - n).factorial % p ^ 2) : ℕ) : ℤ) - (-1 : ℤ) ^ n [ZMOD (p : ℤ) ^ 2] :=
    hcong.sub_right _
  have hdiv := hsub.dvd_iff.mpr hdvd
  push_cast at hdiv ⊢
  exact hdiv

private lemma prime_10429 : (10429 : ℕ).Prime := by norm_num

private lemma w4_mod :
    ((factMod 3 (10429 ^ 2) * factMod 10425 (10429 ^ 2) : ℤ) - (-1 : ℤ) ^ 4) % (10429 : ℤ) ^ 2 = 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a128666_R1.H1 := by
  intro n h1 h7
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, by norm_num, by omega, by norm_num [Nat.factorial]⟩
  · exact ⟨2, by norm_num, by omega, by norm_num [Nat.factorial]⟩
  · exact ⟨7, by norm_num, by omega, by norm_num [Nat.factorial]⟩
  · exact ⟨10429, wilson_of_factMod 4 10429 prime_10429 (by omega) w4_mod⟩
  · exact ⟨5, by norm_num, by omega, by norm_num [Nat.factorial]⟩
  · exact ⟨11, by norm_num, by omega, by norm_num [Nat.factorial]⟩
  · exact ⟨17, by norm_num, by omega, by norm_num [Nat.factorial]⟩
