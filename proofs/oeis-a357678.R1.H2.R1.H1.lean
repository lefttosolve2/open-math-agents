import OMAReductions.R_oeis_a357678_R1_H2_R1

namespace OMA.GFN10_20

def sqMod10 : ℕ → ℕ → ℕ
  | 0, d => 10 % d
  | k + 1, d =>
    let r := sqMod10 k d
    (r * r) % d

theorem sqMod10_eq (k d : ℕ) : sqMod10 k d = 10 ^ (2 ^ k) % d := by
  induction k with
  | zero => simp [sqMod10]
  | succ k ih =>
    simp only [sqMod10, ih]
    rw [← Nat.mul_mod, ← pow_two, ← pow_mul, mul_comm (2 ^ k) 2, ← pow_succ']

theorem not_prime_gfn10 (k d m : ℕ) (h2 : 2 ≤ d) (hm : m ≤ 2 ^ k) (hdm : d < 10 ^ m)
    (hsq : sqMod10 k d = d - 1) : ¬ (10 ^ 2 ^ k + 1).Prime := by
  rw [sqMod10_eq] at hsq
  have hdvd : d ∣ 10 ^ 2 ^ k + 1 := by
    have hmod : (10 ^ 2 ^ k + 1) % d = 0 := by
      rw [Nat.add_mod, hsq, Nat.mod_eq_of_lt (by omega : 1 < d)]
      have : d - 1 + 1 = d := by omega
      rw [this, Nat.mod_self]
    exact Nat.dvd_of_mod_eq_zero hmod
  have hlt : d < 10 ^ 2 ^ k + 1 := by
    have hpow : 10 ^ m ≤ 10 ^ 2 ^ k := Nat.pow_le_pow_right (by omega) hm
    omega
  intro hP
  rcases hP.eq_one_or_self_of_dvd d hdvd with h1 | hself
  · omega
  · omega

end OMA.GFN10_20

theorem OMA.solution : OMA.R_oeis_a357678_R1_H2_R1.H1 := by
  intro k h1 h2
  open OMA.GFN10_20 in
  interval_cases k
  · exact not_prime_gfn10 2 73 4 (by decide) (by decide) (by decide) (by decide)
  · exact not_prime_gfn10 3 17 8 (by decide) (by decide) (by decide) (by decide)
  · exact not_prime_gfn10 4 353 16 (by decide) (by decide) (by decide) (by decide)
  · exact not_prime_gfn10 5 19841 32 (by decide) (by decide) (by decide) (by decide)
  · exact not_prime_gfn10 6 1265011073 40 (by decide) (by decide) (by decide) (by decide)
  · exact not_prime_gfn10 7 257 40 (by decide) (by decide) (by decide) (by decide)
  · exact not_prime_gfn10 8 10753 40 (by decide) (by decide) (by decide) (by decide)
  · exact not_prime_gfn10 9 1514497 40 (by decide) (by decide) (by decide) (by decide)
  · exact not_prime_gfn10 10 1856104284667693057 40 (by decide) (by decide) (by decide) (by decide)
  · exact not_prime_gfn10 11 106907803649 40 (by decide) (by decide) (by decide) (by decide)
  · exact not_prime_gfn10 12 458924033 40 (by decide) (by decide) (by decide) (by decide)
  · exact not_prime_gfn10 13 3635898263938497962802538435084289 40 (by decide) (by decide) (by decide) (by decide)
  · exact not_prime_gfn10 14 1702047085242613845984907230501142529 40 (by decide) (by decide) (by decide) (by decide)
  · exact not_prime_gfn10 15 65537 40 (by decide) (by decide) (by decide) (by decide)
  · exact not_prime_gfn10 16 8257537 40 (by decide) (by decide) (by decide) (by decide)
  · exact not_prime_gfn10 17 175636481 40 (by decide) (by decide) (by decide) (by decide)
  · exact not_prime_gfn10 18 639631361 40 (by decide) (by decide) (by decide) (by decide)
  · exact not_prime_gfn10 19 70254593 40 (by decide) (by decide) (by decide) (by decide)
  · exact not_prime_gfn10 20 167772161 40 (by decide) (by decide) (by decide) (by decide)
