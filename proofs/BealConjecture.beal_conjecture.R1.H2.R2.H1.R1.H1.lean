import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Proof of `BealConjecture.beal_conjecture.R1.H2.R2.H1.R1.H1`

A single symmetric Bézout coprimality lemma on `s ^ m + t ^ n = (w : ℤ) ^ 4` yields both
`x.natAbs.Coprime w` and `y.natAbs.Coprime w` without sign-case splitting, oddness of `p, q`
eliminates the `(-, -)` sign case, and `Odd.pow` + `Nat.prime_two.dvd_mul` yields `2 ∣ a * b * w`.
-/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro p q x y w hp hq hp2 hpq hx hy hw hcop heq
  have hcw : ∀ {s t : ℤ} {m n : ℕ}, IsCoprime s t → s ^ m + t ^ n = (w : ℤ) ^ 4 → 1 ≤ m →
      s.natAbs.Coprime w := fun {s t m n} hst h hm => by
    obtain ⟨u, v, huv⟩ : IsCoprime (s ^ m) (t ^ n) := hst.pow_left.pow_right
    have hs : s ^ (m - 1) * s = s ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
    exact Int.isCoprime_iff_nat_coprime.mp (show IsCoprime s (w : ℤ) from
      ⟨(u - v) * s ^ (m - 1), v * (w : ℤ) ^ 3, by linear_combination huv - v * h + (u - v) * hs⟩)
  have hpo := hp.odd_of_ne_two (by omega)
  have hqo := hq.odd_of_ne_two (by omega)
  have hcases : x.natAbs ^ p + y.natAbs ^ q = w ^ 4 ∨
      x.natAbs ^ p = y.natAbs ^ q + w ^ 4 ∨ y.natAbs ^ q = x.natAbs ^ p + w ^ 4 := by
    rcases Int.natAbs_eq x with hx' | hx' <;> rcases Int.natAbs_eq y with hy' | hy'
    · left; rw [hx', hy'] at heq; exact_mod_cast heq
    · right; left; rw [hx', hy', hqo.neg_pow] at heq
      exact_mod_cast (show (x.natAbs : ℤ) ^ p = (y.natAbs : ℤ) ^ q + (w : ℤ) ^ 4 by linarith)
    · right; right; rw [hx', hy', hpo.neg_pow] at heq
      exact_mod_cast (show (y.natAbs : ℤ) ^ q = (x.natAbs : ℤ) ^ p + (w : ℤ) ^ 4 by linarith)
    · exfalso; rw [hx', hy', hpo.neg_pow, hqo.neg_pow] at heq
      linarith [pow_pos (Int.natCast_pos.mpr hw) 4,
        pow_nonneg (Int.natCast_nonneg x.natAbs) p, pow_nonneg (Int.natCast_nonneg y.natAbs) q]
  have hev : 2 ∣ x.natAbs * y.natAbs * w := by
    by_contra h
    simp only [Nat.prime_two.dvd_mul, not_or] at h
    have hm (n k : ℕ) (hn : ¬ 2 ∣ n) : n ^ k % 2 = 1 :=
      Nat.odd_iff.mp (Nat.odd_iff.mpr (by omega : n % 2 = 1)).pow
    have := hm _ p h.1.1; have := hm _ q h.1.2; have := hm _ 4 h.2
    rcases hcases with h | h | h <;> omega
  exact ⟨Int.natAbs_pos.mpr hx, Int.natAbs_pos.mpr hy, Int.isCoprime_iff_nat_coprime.mp hcop,
    hcw hcop heq (by omega : 1 ≤ p),
    hcw hcop.symm (by rw [add_comm]; exact heq) (by omega : 1 ≤ q), hev, hcases⟩
