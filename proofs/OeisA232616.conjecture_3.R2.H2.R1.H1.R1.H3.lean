import OMAReductions.R_OeisA232616_conjecture_3_R2_H2_R1_H1_R1
import Mathlib

lemma p1 (x j m : ℕ) (h : x ^ 2 % m = 1 % m) : x ^ (2 * j + 1) % m = x % m := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (x ^ 2) j m, h, ← Nat.pow_mod, one_pow,
    ← Nat.mul_mod, one_mul]

lemma nf (d t : ℕ) (hd : 1 < d) (ht : 0 < t) (hn : (d ^ 2 * t).Coprime 2) :
    d % 2 = 1 ∧ t % 2 = 1 ∧ 4 ≤ d ^ 2 * t ∧ (d ^ 2 * t) % 2 = 1 := by
  have h2 : (d ^ 2 * t) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (d ^ 2 * t) with h | h
    · have : 2 ∣ Nat.gcd (d ^ 2 * t) 2 := Nat.dvd_gcd (by omega) dvd_rfl
      rw [hn] at this; omega
    · exact h
  have h4 : 4 ≤ d ^ 2 * t := by
    have : 4 ≤ d ^ 2 := by nlinarith
    nlinarith
  refine ⟨?_, ?_, h4, h2⟩
  · rcases Nat.mod_two_eq_zero_or_one d with h | h
    · exfalso
      have : 2 ∣ d ^ 2 * t := Dvd.dvd.mul_right (dvd_pow (by omega) (by norm_num)) t
      omega
    · exact h
  · rcases Nat.mod_two_eq_zero_or_one t with h | h
    · exfalso
      have : 2 ∣ d ^ 2 * t := Dvd.dvd.mul_left (by omega) _
      omega
    · exact h

lemma p3 (x j : ℕ) : x ^ (2 * j + 1) % 3 = x % 3 := by
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h | h | h
  · have hx : 3 ∣ x := by omega
    rw [h]
    exact Nat.mod_eq_zero_of_dvd (hx.trans (dvd_pow_self x (by omega)))
  · apply p1; rw [Nat.pow_mod, h]
  · apply p1; rw [Nat.pow_mod, h]

theorem OMA.solution : OMA.R_OeisA232616_conjecture_3_R2_H2_R1_H1_R1.H3 := by
  intro d a b t hd ha hb ht hab n hn h3 heq
  obtain ⟨_, _, h4, hnodd⟩ := nf d t hd ht hn
  have e1 : d ^ (n - 2) % 3 = d % 3 := by
    have : n - 2 = 2 * ((n - 3) / 2) + 1 := by show d ^ 2 * t - 2 = _; omega
    rw [this]; exact p3 d _
  have e2 : a ^ n % 3 = a % 3 := by
    have : n = 2 * ((n - 1) / 2) + 1 := by show d ^ 2 * t = _; omega
    rw [this]; exact p3 a _
  have hm : (d ^ (n - 2) * a ^ n + t) % 3 = (d * a + t) % 3 := by
    rw [Nat.add_mod, Nat.mul_mod, e1, e2, ← Nat.mul_mod, ← Nat.add_mod]
  have sq : ∀ y < 3, y ^ 2 % 3 = 0 ∨ y ^ 2 % 3 = 1 := by decide
  have hb2 := sq (b % 3) (Nat.mod_lt _ (by norm_num))
  rw [← Nat.pow_mod, ← heq, hm] at hb2
  omega
