import OMAStatements.S_oeis_a085152
import Mathlib

-- Problem: A085152: there are only finitely many n such that n and n+1 are both 5-smooth.
-- Upstream: formal-conjectures statements/oeis-a085152.lean:0 (declaration OMA.S_oeis_a085152.main)
-- Credit: @npnelson (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof. Write n = 2^a 3^b 5^c and n + 1 = 2^a' 3^b' 5^c'. The two numbers are coprime, so each of
the three primes divides at most one of them, and therefore one of the two numbers is a prime
power p^e with p in {2, 3, 5}. The other number w = p^e + 1 or p^e - 1 divides p^(4e) - 1.
Lifting the exponent bounds every power of 2, 3 or 5 dividing p^(4e) - 1 by 16 e, so
p^e - 1 <= w <= (16 e)^3, which forces e < 40 and n <= 5^40.
-/

namespace SmoothPairProof

/-- A positive 5-smooth number has the form `2 ^ a * 3 ^ b * 5 ^ c`. -/
theorem smooth_form : ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 5) →
    ∃ a b c : ℕ, m = 2 ^ a * 3 ^ b * 5 ^ c := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hs
    by_cases h1 : m = 1
    · exact ⟨0, 0, 0, by simp [h1]⟩
    · have hp := Nat.minFac_prime h1
      have hle := hs _ hp (Nat.minFac_dvd m)
      obtain ⟨k, hk⟩ := Nat.minFac_dvd m
      have h2 := hp.two_le
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h, Nat.mul_zero] at hk
          omega
        · exact h
      have hklt : k < m := by nlinarith
      have hsk : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ 5 := fun p pp pd =>
        hs p pp (pd.trans ⟨m.minFac, by rw [Nat.mul_comm]; exact hk⟩)
      obtain ⟨a, b, c, habc⟩ := ih k hklt hk0 hsk
      have h4 : m.minFac ≠ 4 := fun h => by
        rw [h] at hp
        norm_num at hp
      have hcase : m.minFac = 2 ∨ m.minFac = 3 ∨ m.minFac = 5 := by omega
      rcases hcase with h | h | h
      · exact ⟨a + 1, b, c, by rw [hk, h, habc]; ring⟩
      · exact ⟨a, b + 1, c, by rw [hk, h, habc]; ring⟩
      · exact ⟨a, b, c + 1, by rw [hk, h, habc]; ring⟩

/-- Lifting the exponent for an odd prime `q` dividing `x - 1` exactly once. -/
theorem odd_bound (q x e a : ℕ) [hq : Fact q.Prime] (hodd : Odd q) (hx1 : 1 < x)
    (hqx : q ∣ x - 1) (hnq : ¬ q ∣ x) (hsq : ¬ q ^ 2 ∣ x - 1) (he : e ≠ 0)
    (h : q ^ a ∣ x ^ e - 1) : q ^ a ≤ q * e := by
  have hT : x ^ e - 1 ≠ 0 := by
    have : 1 < x ^ e := Nat.one_lt_pow he hx1
    omega
  have h1 : a ≤ padicValNat q (x ^ e - 1) := (padicValNat_dvd_iff_le hT).1 h
  have h2 : padicValNat q (x ^ e - 1 ^ e) = padicValNat q (x - 1) + padicValNat q e :=
    padicValNat.pow_sub_pow hodd hx1 hqx hnq he
  rw [one_pow] at h2
  have h3 : padicValNat q (x - 1) ≤ 1 := by
    by_contra hc
    exact hsq ((padicValNat_dvd_iff_le (by omega)).2 (by omega))
  have h5 : q ^ padicValNat q e ≤ e :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero he) pow_padicValNat_dvd
  calc q ^ a ≤ q ^ (1 + padicValNat q e) := Nat.pow_le_pow_right hq.out.pos (by omega)
    _ = q * q ^ padicValNat q e := by rw [pow_add, pow_one]
    _ ≤ q * e := Nat.mul_le_mul_left _ h5

/-- Lifting the exponent for the prime 2 and the bases 9 and 25. -/
theorem two_bound (x e a : ℕ) (hx : x = 9 ∨ x = 25) (he : e ≠ 0)
    (h : 2 ^ a ∣ x ^ (2 * e) - 1) : 2 ^ a ≤ 16 * e := by
  have hx1 : 1 < x := by omega
  have hT : x ^ (2 * e) - 1 ≠ 0 := by
    have : 1 < x ^ (2 * e) := Nat.one_lt_pow (by omega) hx1
    omega
  have h1 : a ≤ padicValNat 2 (x ^ (2 * e) - 1) := (padicValNat_dvd_iff_le hT).1 h
  have h2 : padicValNat 2 (x ^ (2 * e) - 1 ^ (2 * e)) + 1 =
      padicValNat 2 (x + 1) + padicValNat 2 (x - 1) + padicValNat 2 (2 * e) :=
    padicValNat.pow_two_sub_pow hx1 (by omega) (by omega) (by omega) (even_two_mul e)
  rw [one_pow] at h2
  have h3 : padicValNat 2 (x + 1) ≤ 1 := by
    by_contra hc
    have h := (padicValNat_dvd_iff_le (p := 2) (a := x + 1) (n := 2) (by omega)).2 (by omega)
    omega
  have h4 : padicValNat 2 (x - 1) ≤ 3 := by
    by_contra hc
    have h := (padicValNat_dvd_iff_le (p := 2) (a := x - 1) (n := 4) (by omega)).2 (by omega)
    omega
  have h6 : padicValNat 2 (2 * e) = 1 + padicValNat 2 e := by
    rw [padicValNat.mul (by norm_num) he]
    simp
  have h5 : 2 ^ padicValNat 2 e ≤ e :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero he) pow_padicValNat_dvd
  calc 2 ^ a ≤ 2 ^ (4 + padicValNat 2 e) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 16 * 2 ^ padicValNat 2 e := by rw [pow_add]; norm_num
    _ ≤ 16 * e := Nat.mul_le_mul_left _ h5

/-- A positive power of `p` does not divide `p ^ (4 * e) - 1`. -/
theorem diag (p e a : ℕ) (hp : 2 ≤ p) (he : e ≠ 0) (h : p ^ a ∣ p ^ (4 * e) - 1) :
    p ^ a ≤ 16 * e := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [pow_zero]
    omega
  · exfalso
    have h3 : p ∣ p ^ (4 * e) - 1 := (dvd_pow_self p (by omega)).trans h
    have h4 : 1 ≤ p ^ (4 * e) := Nat.one_le_pow _ _ (by omega)
    have h2 : p ∣ p ^ (4 * e) - 1 + 1 := by
      rw [Nat.sub_add_cancel h4]
      exact dvd_pow_self p (by omega)
    have h5 : p ∣ 1 := (Nat.dvd_add_right h3).1 h2
    have := Nat.le_of_dvd one_pos h5
    omega

/-- For `p, q` in `{2, 3, 5}`, a power of `q` dividing `p ^ (4 * e) - 1` is at most `16 * e`. -/
theorem pow_bound (p q e a : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 5) (hq : q = 2 ∨ q = 3 ∨ q = 5)
    (he : e ≠ 0) (h : q ^ a ∣ p ^ (4 * e) - 1) : q ^ a ≤ 16 * e := by
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero he
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact diag 2 e a (by norm_num) he h
  · rw [pow_mul] at h
    have := odd_bound 3 16 e a (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he h
    omega
  · rw [pow_mul] at h
    have := odd_bound 5 16 e a (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he h
    omega
  · have h9 : (3 : ℕ) ^ (4 * e) = 9 ^ (2 * e) := by
      rw [show 4 * e = 2 * (2 * e) by ring, pow_mul]
      norm_num
    rw [h9] at h
    exact two_bound 9 e a (Or.inl rfl) he h
  · exact diag 3 e a (by norm_num) he h
  · rw [pow_mul] at h
    have := odd_bound 5 81 e a (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he h
    omega
  · have h25 : (5 : ℕ) ^ (4 * e) = 25 ^ (2 * e) := by
      rw [show 4 * e = 2 * (2 * e) by ring, pow_mul]
      norm_num
    rw [h25] at h
    exact two_bound 25 e a (Or.inr rfl) he h
  · rw [pow_mul] at h
    have := odd_bound 3 625 e a (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) he h
    omega
  · exact diag 5 e a (by norm_num) he h

theorem big : ∀ e : ℕ, 40 ≤ e → (16 * e) ^ 3 + 1 < 2 ^ e := by
  intro e he
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
    have h2 : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
    have h1 : 3 * e ^ 2 + 3 * e + 1 ≤ e ^ 3 := by
      nlinarith [Nat.mul_le_mul he (le_refl (e ^ 2)), Nat.mul_le_mul he (le_refl e)]
    rw [h2]
    nlinarith

/-- If the 5-smooth number `w` is next to the prime power `p ^ e`, then `e < 40`. -/
theorem exp_bound (p e w a b c : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 5)
    (hw : w = p ^ e + 1 ∨ w + 1 = p ^ e) (habc : w = 2 ^ a * 3 ^ b * 5 ^ c) : e < 40 := by
  by_contra hcon
  have he : e ≠ 0 := by omega
  have hp2 : 2 ≤ p := by omega
  have h1 : 1 ≤ p ^ e := Nat.one_le_pow _ _ (by omega)
  have hfac : p ^ (4 * e) - 1 = (p ^ e - 1) * (p ^ e + 1) * (p ^ (2 * e) + 1) := by
    obtain ⟨t, ht⟩ : ∃ t, p ^ e = t + 1 := ⟨p ^ e - 1, by omega⟩
    rw [show 4 * e = e * 4 by ring, show 2 * e = e * 2 by ring, pow_mul, pow_mul, ht,
      Nat.add_sub_cancel, show (t + 1) ^ 4 = t * (t + 1 + 1) * ((t + 1) ^ 2 + 1) + 1 by ring,
      Nat.add_sub_cancel]
  have hdiv : w ∣ p ^ (4 * e) - 1 := by
    rw [hfac]
    rcases hw with h | h
    · rw [h]
      exact (Dvd.intro_left (p ^ e - 1) rfl).mul_right _
    · have h' : w = p ^ e - 1 := by omega
      rw [h']
      exact (Dvd.intro (p ^ e + 1) rfl).mul_right _
  have h2 : 2 ^ a ≤ 16 * e := pow_bound p 2 e a hp (Or.inl rfl) he
    (dvd_trans ⟨3 ^ b * 5 ^ c, by rw [habc]; ring⟩ hdiv)
  have h3 : 3 ^ b ≤ 16 * e := pow_bound p 3 e b hp (Or.inr (Or.inl rfl)) he
    (dvd_trans ⟨2 ^ a * 5 ^ c, by rw [habc]; ring⟩ hdiv)
  have h5 : 5 ^ c ≤ 16 * e := pow_bound p 5 e c hp (Or.inr (Or.inr rfl)) he
    (dvd_trans ⟨2 ^ a * 3 ^ b, by rw [habc]; ring⟩ hdiv)
  have hwle : w ≤ (16 * e) ^ 3 := by
    rw [habc]
    calc 2 ^ a * 3 ^ b * 5 ^ c ≤ 16 * e * (16 * e) * (16 * e) :=
          Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h5
      _ = (16 * e) ^ 3 := by ring
  have hpe : p ^ e ≤ w + 1 := by
    rcases hw with h | h <;> omega
  have h2e : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp2 e
  have hbig := big e (by omega)
  omega

theorem case_bound (p e n w a b c : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 5)
    (hw : w = p ^ e + 1 ∨ w + 1 = p ^ e) (habc : w = 2 ^ a * 3 ^ b * 5 ^ c)
    (hn : n ≤ p ^ e) : n ≤ 5 ^ 40 := by
  have he := exp_bound p e w a b c hp hw habc
  have h5 : p ≤ 5 := by omega
  exact hn.trans ((Nat.pow_le_pow_left h5 e).trans (Nat.pow_le_pow_right (by norm_num) he.le))

end SmoothPairProof

theorem OMA.solution : type_of% @OMA.S_oeis_a085152.main := by
  refine Set.Finite.subset (Set.finite_Iic (5 ^ 40)) ?_
  rintro n ⟨hn, hs1, hs2⟩
  simp only [Set.mem_Iic]
  obtain ⟨a, b, c, hA⟩ := SmoothPairProof.smooth_form n hn hs1
  obtain ⟨a', b', c', hB⟩ := SmoothPairProof.smooth_form (n + 1) (by omega) hs2
  have cop : ∀ q : ℕ, 2 ≤ q → q ∣ n → q ∣ n + 1 → False := by
    intro q hq d1 d2
    have h1 := (Nat.dvd_add_right d1).1 d2
    have := Nat.le_of_dvd one_pos h1
    omega
  have ha : a = 0 ∨ a' = 0 := by
    by_contra hcon
    rw [not_or] at hcon
    refine cop 2 (by norm_num) ?_ ?_
    · rw [hA]
      exact ((dvd_pow_self 2 hcon.1).mul_right _).mul_right _
    · rw [hB]
      exact ((dvd_pow_self 2 hcon.2).mul_right _).mul_right _
  have hb : b = 0 ∨ b' = 0 := by
    by_contra hcon
    rw [not_or] at hcon
    refine cop 3 (by norm_num) ?_ ?_
    · rw [hA]
      exact ((dvd_pow_self 3 hcon.1).mul_left _).mul_right _
    · rw [hB]
      exact ((dvd_pow_self 3 hcon.2).mul_left _).mul_right _
  have hc : c = 0 ∨ c' = 0 := by
    by_contra hcon
    rw [not_or] at hcon
    refine cop 5 (by norm_num) ?_ ?_
    · rw [hA]
      exact (dvd_pow_self 5 hcon.1).mul_left _
    · rw [hB]
      exact (dvd_pow_self 5 hcon.2).mul_left _
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · rw [hA]
    norm_num
  · have hA' : n = 5 ^ c := by simpa using hA
    exact SmoothPairProof.case_bound 5 c n (n + 1) a' b' 0 (by decide) (Or.inl (by omega)) hB
      (by omega)
  · have hA' : n = 3 ^ b := by simpa using hA
    exact SmoothPairProof.case_bound 3 b n (n + 1) a' 0 c' (by decide) (Or.inl (by omega)) hB
      (by omega)
  · have hB' : n + 1 = 2 ^ a' := by simpa using hB
    exact SmoothPairProof.case_bound 2 a' n n 0 b c (by decide) (Or.inr hB') hA (by omega)
  · have hA' : n = 2 ^ a := by simpa using hA
    exact SmoothPairProof.case_bound 2 a n (n + 1) 0 b' c' (by decide) (Or.inl (by omega)) hB
      (by omega)
  · have hB' : n + 1 = 3 ^ b' := by simpa using hB
    exact SmoothPairProof.case_bound 3 b' n n a 0 c (by decide) (Or.inr hB') hA (by omega)
  · have hB' : n + 1 = 5 ^ c' := by simpa using hB
    exact SmoothPairProof.case_bound 5 c' n n a b 0 (by decide) (Or.inr hB') hA (by omega)
  · have hB' : n + 1 = 1 := by simpa using hB
    omega
