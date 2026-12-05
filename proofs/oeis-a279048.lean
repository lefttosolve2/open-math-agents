/-
Euler's theorem in the form used by the statement: `2 ^ k * n` is practical for a suitable `k`.

Every `n` with `0 < n` divides some `2 ^ k`-multiple which is practical: write `n = 2 ^ s`
for the trivial case, and otherwise note that an element of the "practical" family is
`2 ^ k * n` with `n <= 2 ^ k`, because every `m <= 2 ^ k * n` splits as
`m = q * n + r` with `q, r < 2 ^ (k + 1)`, and both `q` and `r` are sums of distinct powers
of two; multiplying the powers of `q` by `n` gives distinct divisors of `2 ^ k * n`.
-/
import OMAStatements.S_oeis_a279048

open OMA.S_oeis_a279048

theorem OMA.solution : type_of% @OMA.S_oeis_a279048.main := by
  have exists_pow2_sum : ∀ (b m : ℕ), m < 2 ^ b →
      ∃ s : Finset ℕ, (∀ i ∈ s, i < b) ∧ s.sum (fun i => 2 ^ i) = m := by
    intro b
    induction b with
    | zero =>
        intro m h
        have hm : m = 0 := by omega
        subst hm
        exact ⟨∅, by simp⟩
    | succ b ih =>
        intro m h
        rcases Nat.lt_or_ge m (2 ^ b) with hm | hm
        · obtain ⟨s, hs, hsum⟩ := ih m hm
          exact ⟨s, fun i hi => by have := hs i hi; omega, hsum⟩
        · have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; ring
          obtain ⟨s, hs, hsum⟩ := ih (m - 2 ^ b) (by omega)
          have hb : b ∉ s := fun hc => by have := hs b hc; omega
          refine ⟨insert b s, ?_, ?_⟩
          · intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hmem
            · omega
            · have := hs i hmem; omega
          · rw [Finset.sum_insert hb, hsum]
            omega
  have practical_pow2 : ∀ t : ℕ, Practical (2 ^ t) := by
    intro t m hm _
    obtain ⟨s, hs, hsum⟩ := exists_pow2_sum (t + 1) m (by
      have h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
      omega)
    refine ⟨s.image (fun i => 2 ^ i), ?_, ?_⟩
    · intro d hd
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
      exact pow_dvd_pow 2 (by have := hs i hi; omega)
    · rw [Finset.sum_image (fun i _ j _ h => Nat.pow_right_injective (by norm_num : 2 ≤ 2) h)]
      exact hsum
  have dvd_pow2_of_mul : ∀ (a : ℕ) (i j : ℕ), 2 ^ i * a = 2 ^ j → ∃ t, a = 2 ^ t := by
    intro a i j h
    have hdvd : a ∣ 2 ^ j := ⟨2 ^ i, by rw [mul_comm]; exact h.symm⟩
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    exact ⟨t, ht⟩
  have practical_mul_pow2 : ∀ (a k : ℕ), 0 < a → a ≤ 2 ^ k → (∀ t, a ≠ 2 ^ t) →
      Practical (2 ^ k * a) := by
    intro a k ha hk hnp m hm hle
    have hqr : m = m / a * a + m % a := by
      have h := Nat.div_add_mod m a; rw [Nat.mul_comm] at h; omega
    have hrlt : m % a < a := Nat.mod_lt _ ha
    have hqle : m / a ≤ 2 ^ k := by
      have h1 : m / a * a ≤ m := by omega
      have h2 : m / a * a ≤ 2 ^ k * a := by omega
      exact Nat.le_of_mul_le_mul_right h2 ha
    obtain ⟨s1, hs1, h1⟩ := exists_pow2_sum (k + 1) (m / a) (by
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      omega)
    obtain ⟨s2, hs2, h2⟩ := exists_pow2_sum (k + 1) (m % a) (by
      have h3 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      omega)
    have hdisj : Disjoint (s1.image (fun i => 2 ^ i * a)) (s2.image (fun i => 2 ^ i)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd1
      obtain ⟨j, hj, hdj⟩ := Finset.mem_image.mp hd2
      obtain ⟨t, ht⟩ := dvd_pow2_of_mul a i j hdj.symm
      exact hnp t ht
    refine ⟨s1.image (fun i => 2 ^ i * a) ∪ s2.image (fun i => 2 ^ i), ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hd | hd
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
        have hik : i ≤ k := by have := hs1 i hi; omega
        exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 hik) a
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
        have hik : i ≤ k := by have := hs2 i hi; omega
        exact dvd_trans (pow_dvd_pow 2 hik) ⟨a, by ring⟩
    · have hs1' : ∑ d ∈ s1.image (fun i => 2 ^ i * a), d = (m / a) * a := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_mul, h1]
        · intro i _ j _ h
          have h' : 2 ^ i = 2 ^ j := mul_right_cancel₀ (show a ≠ 0 by omega) h
          exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h'
      have hs2' : ∑ d ∈ s2.image (fun i => 2 ^ i), d = m % a := by
        rw [Finset.sum_image]
        · exact h2
        · intro i _ j _ h
          exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h
      rw [Finset.sum_union hdisj, hs1', hs2']
      omega
  intro n hn
  by_cases hpow : ∃ t, n = 2 ^ t
  · obtain ⟨t, rfl⟩ := hpow
    exact ⟨0, by simpa using practical_pow2 t⟩
  · push_neg at hpow
    have hle : n ≤ 2 ^ n := by
      clear hn hpow
      induction n with
      | zero => simp
      | succ k ih =>
          have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
          have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
          omega
    exact ⟨n, practical_mul_pow2 n n hn hle hpow⟩
