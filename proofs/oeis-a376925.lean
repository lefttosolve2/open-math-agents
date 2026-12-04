import OMAStatements.S_oeis_a376925
import Mathlib

/-!
The second prime is `3`, and `9 = 1 + 8` is a coprime sum of `3`-smooth numbers. Conversely a
`3`-smooth number is `2 ^ a * 3 ^ b`; if `x`, `y` are coprime and `x`, `y`, `x + y` are
`3`-smooth, each of the primes `2` and `3` divides at most one of the three numbers, so the sum
is `1 + 1`, or a solution of `3 ^ b + 1 = 2 ^ e`, or a solution of `2 ^ a + 1 = 3 ^ f`. Reducing
modulo `8` shows `2 ^ e ≤ 4` in the second case, and reducing modulo `80` shows `3 ^ f ≤ 9` in
the third.
-/

private lemma oeis_a376925_rep : ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → q ≤ 3) →
    ∃ a b : ℕ, m = 2 ^ a * 3 ^ b := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hq
    rcases Nat.lt_or_ge m 2 with h | h
    · refine ⟨0, 0, ?_⟩
      rw [pow_zero, pow_zero]
      omega
    · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
      have hle := hq p hp hdvd
      have h2 := hp.two_le
      obtain ⟨m', hm'⟩ := hdvd
      have hm'pos : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with h0 | h0
        · rw [h0, Nat.mul_zero] at hm'
          omega
        · exact h0
      have hlt : m' < m := by
        calc m' < 2 * m' := by omega
          _ ≤ p * m' := Nat.mul_le_mul_right m' h2
          _ = m := hm'.symm
      obtain ⟨a, b, hab⟩ := ih m' hlt hm'pos
        (fun q hqp hqd => hq q hqp (hqd.trans (Dvd.intro_left p hm'.symm)))
      have hp23 : p = 2 ∨ p = 3 := by omega
      rcases hp23 with hp2 | hp3
      · refine ⟨a + 1, b, ?_⟩
        rw [hm', hp2, hab]
        ring
      · refine ⟨a, b + 1, ?_⟩
        rw [hm', hp3, hab]
        ring

private lemma oeis_a376925_e1 (a f : ℕ) (h : 2 ^ a + 1 = 3 ^ f) : 3 ^ f ≤ 9 := by
  by_cases ha : a ≤ 3
  · have h8 : 2 ^ a ≤ 8 := by
      calc 2 ^ a ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) ha
        _ = 8 := by norm_num
    omega
  · exfalso
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 4 := ⟨a - 4, by omega⟩
    have h16 : 2 ^ (a' + 4) = 16 * 2 ^ a' := by
      rw [pow_add]
      ring
    have h81 : ∀ k : ℕ, 81 ^ k % 80 = 1 := fun k => by
      rw [Nat.pow_mod]
      norm_num
    have hf : 3 ^ f = 81 ^ (f / 4) * 3 ^ (f % 4) := by
      rw [show (81 : ℕ) = 3 ^ 4 by norm_num, ← pow_mul, ← pow_add, Nat.div_add_mod]
    have hr : f % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have h81' := h81 (f / 4)
    generalize 81 ^ (f / 4) = t at hf h81'
    generalize f % 4 = r at hf hr
    rw [hf, h16] at h
    have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr4 with rfl | rfl | rfl | rfl
    · rw [pow_zero, mul_one] at h
      have h5 : 5 ∣ 2 ^ a' := by omega
      have h52 : 5 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) h5
      omega
    · rw [pow_one] at h
      omega
    · rw [show (3 : ℕ) ^ 2 = 9 by norm_num] at h
      omega
    · rw [show (3 : ℕ) ^ 3 = 27 by norm_num] at h
      omega

private lemma oeis_a376925_e2 (b e : ℕ) (h : 3 ^ b + 1 = 2 ^ e) : 2 ^ e ≤ 4 := by
  by_cases he : e ≤ 2
  · calc 2 ^ e ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) he
      _ = 4 := by norm_num
  · exfalso
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 3 := ⟨e - 3, by omega⟩
    have h8 : 2 ^ (e' + 3) = 8 * 2 ^ e' := by
      rw [pow_add]
      ring
    have h9 : ∀ k : ℕ, 9 ^ k % 8 = 1 := fun k => by
      rw [Nat.pow_mod]
      norm_num
    have hb : 3 ^ b = 9 ^ (b / 2) * 3 ^ (b % 2) := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_add, Nat.div_add_mod]
    have hr : b % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have h9' := h9 (b / 2)
    generalize 9 ^ (b / 2) = t at hb h9'
    generalize b % 2 = r at hb hr
    rw [hb, h8] at h
    have hr2 : r = 0 ∨ r = 1 := by omega
    rcases hr2 with rfl | rfl
    · rw [pow_zero, mul_one] at h
      omega
    · rw [pow_one] at h
      omega

private lemma oeis_a376925_nodvd (p x y : ℕ) (hp : 1 < p) (hc : Nat.gcd x y = 1)
    (hx : p ∣ x) (hy : p ∣ y) : False := by
  have h := Nat.dvd_gcd hx hy
  rw [hc] at h
  have h1 := Nat.le_of_dvd one_pos h
  omega

open OMA.S_oeis_a376925 in
theorem OMA.solution : type_of% @OMA.S_oeis_a376925.main := by
  have h3 : Nat.nth Nat.Prime (2 - 1) = 3 := Nat.nth_prime_one_eq_three
  have d2 : ∀ a b : ℕ, 0 < a → 2 ∣ 2 ^ a * 3 ^ b :=
    fun a b h => Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
  have d3 : ∀ a b : ℕ, 0 < b → 3 ∣ 2 ^ a * 3 ^ b :=
    fun a b h => Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) _
  have key1 : ∀ m, IsSmooth 3 m → IsSmooth (Nat.nth Nat.Prime (2 - 1)) m := by
    rw [h3]
    exact fun _ h => h
  have key2 : ∀ m, IsSmooth (Nat.nth Nat.Prime (2 - 1)) m → IsSmooth 3 m := by
    rw [h3]
    exact fun _ h => h
  refine ⟨?_, ?_⟩
  · refine ⟨1, 8, Nat.coprime_one_left 8, key1 _ ?_, key1 _ ?_, key1 _ ?_, rfl⟩
    · exact ⟨one_pos, fun q _ hd => (Nat.le_of_dvd one_pos hd).trans (by norm_num)⟩
    · refine ⟨by norm_num, fun q hq hd => ?_⟩
      have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 from hd)
      exact (Nat.le_of_dvd two_pos hq2).trans (by norm_num)
    · refine ⟨by norm_num, fun q hq hd => ?_⟩
      have hq3 : q ∣ 3 := hq.dvd_of_dvd_pow (show q ∣ 3 ^ 2 from hd)
      exact Nat.le_of_dvd (by norm_num) hq3
  · rintro s ⟨x, y, hcop, hx, hy, hs, rfl⟩
    have hx' := key2 _ hx
    have hy' := key2 _ hy
    have hs' := key2 _ hs
    obtain ⟨a, b, rfl⟩ := oeis_a376925_rep x hx'.1 hx'.2
    obtain ⟨c, d, rfl⟩ := oeis_a376925_rep y hy'.1 hy'.2
    obtain ⟨e, f, hef⟩ := oeis_a376925_rep _ hs'.1 hs'.2
    have hgcd : Nat.gcd (2 ^ a * 3 ^ b) (2 ^ c * 3 ^ d) = 1 := hcop
    have hac : a = 0 ∨ c = 0 := by
      rcases Nat.eq_zero_or_pos a with h | h
      · exact Or.inl h
      · rcases Nat.eq_zero_or_pos c with h' | h'
        · exact Or.inr h'
        · exact (oeis_a376925_nodvd 2 _ _ (by norm_num) hgcd (d2 a b h) (d2 c d h')).elim
    have hbd : b = 0 ∨ d = 0 := by
      rcases Nat.eq_zero_or_pos b with h | h
      · exact Or.inl h
      · rcases Nat.eq_zero_or_pos d with h' | h'
        · exact Or.inr h'
        · exact (oeis_a376925_nodvd 3 _ _ (by norm_num) hgcd (d3 a b h) (d3 c d h')).elim
    have hea : 0 < e → a = 0 ∧ c = 0 := by
      intro he
      have hs2 : 2 ∣ 2 ^ a * 3 ^ b + 2 ^ c * 3 ^ d := by
        rw [hef]
        exact d2 e f he
      constructor
      · rcases Nat.eq_zero_or_pos a with h | h
        · exact h
        · exact (oeis_a376925_nodvd 2 _ _ (by norm_num) hgcd (d2 a b h)
            ((Nat.dvd_add_right (d2 a b h)).mp hs2)).elim
      · rcases Nat.eq_zero_or_pos c with h | h
        · exact h
        · exact (oeis_a376925_nodvd 2 _ _ (by norm_num) hgcd
            ((Nat.dvd_add_left (d2 c d h)).mp hs2) (d2 c d h)).elim
    have hfb : 0 < f → b = 0 ∧ d = 0 := by
      intro hf
      have hs3 : 3 ∣ 2 ^ a * 3 ^ b + 2 ^ c * 3 ^ d := by
        rw [hef]
        exact d3 e f hf
      constructor
      · rcases Nat.eq_zero_or_pos b with h | h
        · exact h
        · exact (oeis_a376925_nodvd 3 _ _ (by norm_num) hgcd (d3 a b h)
            ((Nat.dvd_add_right (d3 a b h)).mp hs3)).elim
      · rcases Nat.eq_zero_or_pos d with h | h
        · exact h
        · exact (oeis_a376925_nodvd 3 _ _ (by norm_num) hgcd
            ((Nat.dvd_add_left (d3 c d h)).mp hs3) (d3 c d h)).elim
    rcases Nat.eq_zero_or_pos e with he | he
    · rcases Nat.eq_zero_or_pos f with hf | hf
      · rw [he, hf, pow_zero, pow_zero] at hef
        omega
      · obtain ⟨hb0, hd0⟩ := hfb hf
        rw [he, hb0, hd0, pow_zero, pow_zero, mul_one, mul_one, one_mul] at hef
        rw [hb0, hd0, pow_zero, mul_one, mul_one]
        rcases hac with ha0 | hc0
        · rw [ha0, pow_zero] at hef
          rw [ha0, pow_zero]
          have h9 := oeis_a376925_e1 c f (by omega)
          omega
        · rw [hc0, pow_zero] at hef
          rw [hc0, pow_zero]
          have h9 := oeis_a376925_e1 a f hef
          omega
    · obtain ⟨ha0, hc0⟩ := hea he
      rcases Nat.eq_zero_or_pos f with hf | hf
      · rw [hf, ha0, hc0, pow_zero, pow_zero, one_mul, one_mul, mul_one] at hef
        rw [ha0, hc0, pow_zero, one_mul, one_mul]
        rcases hbd with hb0 | hd0
        · rw [hb0, pow_zero] at hef
          rw [hb0, pow_zero]
          have h4 := oeis_a376925_e2 d e (by omega)
          omega
        · rw [hd0, pow_zero] at hef
          rw [hd0, pow_zero]
          have h4 := oeis_a376925_e2 b e hef
          omega
      · obtain ⟨hb0, hd0⟩ := hfb hf
        rw [ha0, hc0, hb0, hd0]
        norm_num
