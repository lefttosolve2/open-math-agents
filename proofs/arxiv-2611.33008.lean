import OMAStatements.S_arxiv_2611_33008

/- g = gcd(a, b) divides both n + i d and n + j d, hence (j - i) d. Any common divisor of g and d divides n, so gcd(g, d) ∣ gcd(n, d) = 1. So g is coprime to d and g ∣ j - i. -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_33008.main := by
  intro n d i j a b hnd ha hb
  have h1 : (Int.gcd a b : ℤ) ∣ n + i * d := (Int.gcd_dvd_left a b).trans ha
  have h2 : (Int.gcd a b : ℤ) ∣ n + j * d := (Int.gcd_dvd_right a b).trans hb
  have h3 : (Int.gcd a b : ℤ) ∣ (j - i) * d := by
    have := dvd_sub h2 h1
    rwa [show n + j * d - (n + i * d) = (j - i) * d by ring] at this
  have hcop : IsCoprime (Int.gcd a b : ℤ) d := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    set g : ℤ := (Int.gcd a b : ℤ)
    have e1 : (Int.gcd g d : ℤ) ∣ n + i * d := (Int.gcd_dvd_left g d).trans h1
    have e2 : (Int.gcd g d : ℤ) ∣ i * d := (Int.gcd_dvd_right g d).mul_left i
    have hn : (Int.gcd g d : ℤ) ∣ n := by
      have := dvd_sub e1 e2
      rwa [add_sub_cancel_right] at this
    have h := Int.dvd_gcd hn (Int.gcd_dvd_right g d)
    rw [Int.isCoprime_iff_gcd_eq_one.mp hnd] at h
    first | exact Nat.dvd_one.mp h | exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h)
  exact hcop.dvd_of_dvd_mul_right h3
