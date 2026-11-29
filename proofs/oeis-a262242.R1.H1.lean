import OMAReductions.R_oeis_a262242_R1

-- Step oeis-a262242.R1.H1: hypothesis H1 of reduction oeis-a262242.R1
-- Credit: @richardhazinski-create
-- An elementary 2-adic descent (in the spirit of Szalay 2002). Write `y = x + d` and `P = 2 ^ x`.
-- The even one of `k, k + 1` is `2P * u`, giving `u * (2P * u + ε) = 1 + 2 ^ d` with `ε = ±1`.
-- If `u ≥ 2` then `u = 2P * v + ε`, then `v = 4P * w - ε`, and
-- `16P³w² - 8P²εw + 4Pεw + εw + P - 1 = 2 ^ f` with `d = 2x + 3 + f`.
-- `w = 0` gives `(1, 6, 11)`; `w ≥ 1` forces `x ≥ 1` and `f ≥ 3x + 4`, i.e. `y ≥ 6x + 7`.

namespace A262242H1

/-- If `2 ^ d = 2 ^ a * Q` in `ℤ` then `Q = 2 ^ j` with `d = a + j`. -/
theorem pow2_factor {a d : ℕ} {Q : ℤ} (h : (2 : ℤ) ^ d = 2 ^ a * Q) :
    ∃ j : ℕ, Q = 2 ^ j ∧ d = a + j := by
  have hQ : 0 < Q := by
    have h1 : (0 : ℤ) < 2 ^ d := by positivity
    have h2 : (0 : ℤ) < 2 ^ a := by positivity
    rw [h] at h1
    exact pos_of_mul_pos_right h1 h2.le
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, Q = q := ⟨Q.toNat, (Int.toNat_of_nonneg hQ.le).symm⟩
  have hn : 2 ^ d = 2 ^ a * q := by exact_mod_cast h
  have hdvd : q ∣ 2 ^ d := ⟨2 ^ a, by rw [hn, mul_comm]⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  subst hj
  refine ⟨j, by simp, ?_⟩
  rw [← pow_add] at hn
  exact Nat.pow_right_injective (le_refl 2) hn

/-- `2 ^ a = 2 ^ b + 1` only for `a = 1`, `b = 0`. -/
theorem pow_eq_pow_add_one {a b : ℕ} (h : 2 ^ a = 2 ^ b + 1) : a = 1 ∧ b = 0 := by
  rcases a with _ | a
  · have : 0 < 2 ^ b := by positivity
    simp at h
  · rcases b with _ | b
    · rw [pow_succ] at h
      have : 2 ^ a = 1 := by omega
      exact ⟨by simpa using (Nat.pow_eq_one.1 this).resolve_left (by norm_num), rfl⟩
    · rw [pow_succ, pow_succ] at h; omega

theorem pow_eq_pow_add_one_int {a b : ℕ} (h : (2 : ℤ) ^ a = 2 ^ b + 1) : a = 1 ∧ b = 0 :=
  pow_eq_pow_add_one (by exact_mod_cast h)

theorem lt_of_pow_lt {m n : ℕ} (h : (2 : ℤ) ^ m < 2 ^ n) : m < n := by
  have h' : 2 ^ m < 2 ^ n := by exact_mod_cast h
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h'

/-- The `x = 0`, `w ≥ 1` contradiction: `w * (16 w - 3 ε)` is never a power of two. -/
theorem no_x0 (ε w : ℤ) (f : ℕ) (hε : ε = 1 ∨ ε = -1) (hw : 1 ≤ w)
    (h : w * (16 * w - 3 * ε) = 2 ^ f) : False := by
  have hpos : 0 < 16 * w - 3 * ε := by rcases hε with rfl | rfl <;> omega
  obtain ⟨b, hb⟩ : ∃ b : ℕ, 16 * w - 3 * ε = b := ⟨_, (Int.toNat_of_nonneg hpos.le).symm⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, w = c := ⟨_, (Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ w)).symm⟩
  rw [hb, hc] at h
  have hn : c * b = 2 ^ f := by exact_mod_cast h
  have hdvd : b ∣ 2 ^ f := ⟨c, by rw [← hn, mul_comm]⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  have hodd : b % 2 = 1 := by
    have : (b : ℤ) % 2 = 1 := by rw [← hb]; rcases hε with rfl | rfl <;> omega
    omega
  rcases j with _ | j
  · simp at hj; rw [hj] at hb; rcases hε with rfl | rfl <;> omega
  · rw [hj, pow_succ] at hodd; omega

/-- The 2-adic descent on `u * (2 P u + ε) = 1 + 2 ^ d`. -/
theorem core (x d : ℕ) (ε u : ℤ) (hε : ε = 1 ∨ ε = -1) (hu : 1 ≤ u)
    (h : u * (2 * 2 ^ x * u + ε) = 1 + 2 ^ d) :
    (u = 1 ∧ ε = 1 ∧ d = x + 1) ∨ (u = 1 ∧ ε = -1 ∧ x = 1 ∧ d = 1) ∨
      (u = 3 ∧ ε = -1 ∧ x = 1 ∧ d = 5) ∨ (1 ≤ x ∧ 5 * x + 7 ≤ d) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  set P : ℤ := 2 ^ x with hPdef
  have hP : 1 ≤ P := one_le_pow₀ (by norm_num)
  by_cases hu1 : u = 1
  · subst hu1
    rcases hε with rfl | rfl
    · left
      refine ⟨rfl, rfl, ?_⟩
      have : (2 : ℤ) ^ d = 2 ^ (x + 1) := by rw [pow_succ]; linarith
      have : 2 ^ d = 2 ^ (x + 1) := by exact_mod_cast this
      exact Nat.pow_right_injective (le_refl 2) this
    · right; left
      refine ⟨rfl, rfl, ?_⟩
      rcases d with _ | d
      · exfalso
        have : (2 : ℤ) * 2 ^ x = 3 := by simp at h; linarith
        have : 2 * 2 ^ x = 3 := by exact_mod_cast this
        omega
      · have : (2 : ℤ) ^ x = 2 ^ d + 1 := by rw [pow_succ] at h; linarith
        obtain ⟨h1, h2⟩ := pow_eq_pow_add_one_int this
        exact ⟨h1, by omega⟩
  · have hu2 : 2 ≤ u := by omega
    -- d > x
    have hdx : x < d := by
      apply lt_of_pow_lt
      have : (2 : ℤ) ^ d = 2 * P * u ^ 2 + ε * u - 1 := by linear_combination -h
      rw [this, ← hPdef]
      have hA : 2 * u ^ 2 - 1 ≤ P * (2 * u ^ 2 - 1) := le_mul_of_one_le_left (by nlinarith) hP
      rcases hε with rfl | rfl <;> nlinarith
    obtain ⟨e, rfl⟩ : ∃ e, d = x + 1 + e := ⟨d - x - 1, by omega⟩
    have h2d : (2 : ℤ) ^ (x + 1 + e) = 2 * P * 2 ^ e := by rw [pow_add, pow_succ]; ring
    have key : ε * u - 1 = 2 * P * (2 ^ e - u ^ 2) := by linear_combination h - h2d
    set v : ℤ := ε * (2 ^ e - u ^ 2) with hv
    clear_value v
    have huv : u = 2 * P * v + ε := by rw [hv]; linear_combination ε * key - u * hε2
    have hv1 : 1 ≤ v := by
      by_contra hc
      push Not at hc
      have : 2 * P * v ≤ 0 := by nlinarith
      rcases hε with rfl | rfl <;> omega
    -- Q1 = 2 ^ e
    have hQ1 : (2 : ℤ) ^ e = 4 * P ^ 2 * v ^ 2 + 4 * P * ε * v + 1 + ε * v := by
      have hP0 : (2 * P) ≠ 0 := by positivity
      apply mul_left_cancel₀ hP0
      have : 2 * P * 2 ^ e = 2 * P * u ^ 2 + ε * u - 1 := by linear_combination -key
      rw [this, huv]
      linear_combination (2 * P + 1) * hε2
    have hex : x + 1 < e := by
      apply lt_of_pow_lt
      rw [hQ1, pow_succ, ← hPdef]
      have hPv : P ≤ P * v := le_mul_of_one_le_right (by linarith) hv1
      have hvP : v ≤ P * v := le_mul_of_one_le_left (by linarith) hP
      rcases hε with rfl | rfl
      · nlinarith
      · by_cases hv' : v = 1
        · rw [hv'] at hQ1 ⊢
          by_cases hP1 : P = 1
          · exfalso
            have : (2 : ℤ) ^ e = 0 := by rw [hQ1, hP1]; norm_num
            exact absurd this (by positivity)
          · have : 2 ≤ P := by omega
            nlinarith
        · have hv2 : 2 ≤ v := by omega
          have ht : 2 ≤ P * v := by nlinarith
          nlinarith
    obtain ⟨f, rfl⟩ : ∃ f, e = x + 2 + f := ⟨e - x - 2, by omega⟩
    have h2e : (2 : ℤ) ^ (x + 2 + f) = 4 * P * 2 ^ f := by rw [pow_add, pow_add]; ring
    have key2 : 1 + ε * v = 4 * P * (2 ^ f - P * v ^ 2 - ε * v) := by linear_combination h2e - hQ1
    set w : ℤ := ε * (2 ^ f - P * v ^ 2 - ε * v) with hw
    clear_value w
    have hvw : v = 4 * P * w - ε := by rw [hw]; linear_combination ε * key2 - v * hε2
    have hQ2 : (2 : ℤ) ^ f = 16 * P ^ 3 * w ^ 2 - 8 * P ^ 2 * ε * w + 4 * P * ε * w + ε * w + P - 1 := by
      have hP0 : (4 * P) ≠ 0 := by positivity
      apply mul_left_cancel₀ hP0
      have : 4 * P * 2 ^ f = 4 * P ^ 2 * v ^ 2 + 4 * P * ε * v + 1 + ε * v := by rw [← h2e, hQ1]
      rw [this, hvw]
      linear_combination (4 * P ^ 2 - 4 * P - 1) * hε2
    have hw0 : 0 ≤ w := by
      by_contra hc
      push Not at hc
      have : 4 * P * w ≤ -(4 * P) := by nlinarith
      rcases hε with rfl | rfl <;> nlinarith
    rcases (show w = 0 ∨ 1 ≤ w by omega) with hw0' | hw1
    · -- w = 0: the solution (1, 6, 11)
      have hεm : ε = -1 := by rcases hε with rfl | rfl <;> [skip; rfl]; rw [hw0'] at hvw; omega
      subst hεm
      rw [hw0'] at hQ2 hvw
      have : (2 : ℤ) ^ x = 2 ^ f + 1 := by rw [← hPdef] at *; linarith
      obtain ⟨hx1, hf0⟩ := pow_eq_pow_add_one_int this
      subst hx1; subst hf0
      right; right; left
      refine ⟨?_, rfl, rfl, by norm_num⟩
      rw [huv, hvw, hPdef]; norm_num
    · rcases Nat.eq_zero_or_pos x with hx0 | hxpos
      · exfalso
        subst hx0
        have hP1 : P = 1 := by rw [hPdef]; norm_num
        rw [hP1] at hQ2
        exact no_x0 ε w f hε hw1 (by linear_combination -hQ2)
      · right; right; right
        refine ⟨hxpos, ?_⟩
        have hP2 : 2 ≤ P := by
          rw [hPdef]
          calc (2 : ℤ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ x := pow_le_pow_right₀ (by norm_num) hxpos
        have hbig : (2 : ℤ) ^ (3 * x + 3) < 2 ^ f := by
          have e8 : (2 : ℤ) ^ (3 * x + 3) = 8 * P ^ 3 := by rw [hPdef, pow_add, pow_mul']; ring
          rw [e8, hQ2]
          have hPw : P ≤ P * w := le_mul_of_one_le_right (by linarith) hw1
          have hP3 : 8 * P ^ 3 ≤ 16 * P ^ 3 * w - 8 * P ^ 3 := by nlinarith
          rcases hε with rfl | rfl <;> nlinarith
        have := lt_of_pow_lt hbig
        omega

end A262242H1

open A262242H1 in
theorem OMA.solution : OMA.R_oeis_a262242_R1.H1 := by
  intro x y k hxy hk
  have hz : (2 * k + 1) ^ 2 = 2 ^ (y + 3) + 2 ^ (x + 3) + 1 := by
    have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    rw [this, hk]; ring
  obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
  have hk' : k * (k + 1) = 2 ^ (x + 1) * (1 + 2 ^ d) := by rw [hk]; ring
  rcases Nat.even_or_odd k with hke | hko
  · have hcop : Nat.Coprime (2 ^ (x + 1)) (k + 1) :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hke.add_one)
    have hdvd : 2 ^ (x + 1) ∣ k := hcop.dvd_of_dvd_mul_right ⟨1 + 2 ^ d, hk'⟩
    obtain ⟨u, hu⟩ := hdvd
    have heq : u * (2 ^ (x + 1) * u + 1) = 1 + 2 ^ d := by
      have h2 : 2 ^ (x + 1) * (u * (2 ^ (x + 1) * u + 1)) = 2 ^ (x + 1) * (1 + 2 ^ d) := by
        rw [← hk', hu]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) h2
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · subst h0; simp at heq; have : 0 < 2 ^ d := by positivity
        omega
      · exact h0
    have hz' : (u : ℤ) * (2 ^ (x + 1) * u + 1) = 1 + 2 ^ d := by exact_mod_cast heq
    rcases core x d 1 (u : ℤ) (Or.inl rfl) (by exact_mod_cast hu1)
        (by rw [pow_succ] at hz'; linear_combination hz') with
      ⟨h1, -, h3⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨h1, h2⟩
    · have : u = 1 := by exact_mod_cast h1
      right; right; left
      exact ⟨by omega, by rw [hu, this, mul_one]⟩
    · norm_num at h2
    · norm_num at h2
    · right; right; right
      exact ⟨h1, by omega, hz⟩
  · have hcop : Nat.Coprime (2 ^ (x + 1)) k :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hko)
    have hdvd : 2 ^ (x + 1) ∣ k + 1 := hcop.dvd_of_dvd_mul_left ⟨1 + 2 ^ d, hk'⟩
    obtain ⟨u, hu⟩ := hdvd
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · subst h0; simp at hu
      · exact h0
    have hkz : (k : ℤ) = 2 ^ (x + 1) * u - 1 := by
      have : (k : ℤ) + 1 = 2 ^ (x + 1) * u := by exact_mod_cast hu
      linarith
    have hk'z : (k : ℤ) * (k + 1) = 2 ^ (x + 1) * (1 + 2 ^ d) := by exact_mod_cast hk'
    have heq : (u : ℤ) * (2 * 2 ^ x * u + -1) = 1 + 2 ^ d := by
      have h2 : (2 : ℤ) ^ (x + 1) * (u * (2 * 2 ^ x * u + -1)) = 2 ^ (x + 1) * (1 + 2 ^ d) := by
        rw [← hk'z, hkz, pow_succ]; ring
      exact mul_left_cancel₀ (by positivity) h2
    rcases core x d (-1) (u : ℤ) (Or.inr rfl) (by exact_mod_cast hu1) heq with
      ⟨-, h2, -⟩ | ⟨h1, -, hx, hd⟩ | ⟨h1, -, hx, hd⟩ | ⟨h1, h2⟩
    · norm_num at h2
    · subst hx; subst hd
      left
      refine ⟨rfl, rfl, ?_⟩
      have : (k : ℤ) = 3 := by rw [hkz, h1]; norm_num
      exact_mod_cast this
    · subst hx; subst hd
      right; left
      refine ⟨rfl, rfl, ?_⟩
      have : (k : ℤ) = 11 := by rw [hkz, h1]; norm_num
      exact_mod_cast this
    · right; right; right
      exact ⟨h1, by omega, hz⟩
