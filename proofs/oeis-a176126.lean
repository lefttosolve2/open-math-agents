import OMAStatements.S_oeis_a176126
import Mathlib

namespace OMA.S_oeis_a176126

def gg (n : ℕ) : ℤ := if n % 4 = 0 ∨ n % 4 = 3 then 4 else 2

lemma num_div (A B : ℤ) (hB : 0 < B) : ((A : ℚ) / B).num * ((Int.gcd A B : ℕ) : ℤ) = A := by
  have hg : 0 < Int.gcd A B := Int.gcd_pos_of_ne_zero_right A hB.ne'
  have hdiv := Int.gcd_div_gcd_div_gcd (i := A) (j := B) hg
  obtain ⟨A', hA'⟩ := Int.gcd_dvd_left (a := A) (b := B)
  obtain ⟨B', hB'⟩ := Int.gcd_dvd_right (a := A) (b := B)
  generalize Int.gcd A B = g at *
  have hgz : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have e1 : A / (g : ℤ) = A' := by
    rw [hA']; exact Int.mul_ediv_cancel_left _ hgz
  have e2 : B / (g : ℤ) = B' := by
    rw [hB']; exact Int.mul_ediv_cancel_left _ hgz
  rw [e1, e2] at hdiv
  have hB'pos : 0 < B' := by
    have : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg
    by_contra h
    have h' : B' ≤ 0 := not_lt.mp h
    nlinarith
  have hq : (A : ℚ) / B = (A' : ℚ) / B' := by
    have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    rw [hA', hB']
    push_cast
    rw [mul_div_mul_left _ _ hgq]
  rw [hq, Rat.num_div_eq_of_coprime hB'pos hdiv]
  rw [hA']; ring

lemma gcd_val (n : ℕ) :
    ((Int.gcd (((n : ℤ) ^ 2 + n - 4)) ((n : ℤ) * (n + 1)) : ℕ) : ℤ) = gg n := by
  have hB : 0 < (n : ℤ) * (n + 1) ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · right; exact h
    · left; positivity
  generalize hg : Int.gcd (((n : ℤ) ^ 2 + n - 4)) ((n : ℤ) * (n + 1)) = g
  have hA1 : (g : ℤ) ∣ ((n : ℤ) ^ 2 + n - 4) := by rw [← hg]; exact Int.gcd_dvd_left _ _
  have hB1 : (g : ℤ) ∣ ((n : ℤ) * (n + 1)) := by rw [← hg]; exact Int.gcd_dvd_right _ _
  have h4 : (g : ℤ) ∣ 4 := by
    have := dvd_sub hB1 hA1
    have e : (n : ℤ) * (n + 1) - ((n : ℤ) ^ 2 + n - 4) = 4 := by ring
    rwa [e] at this
  have h4' : g ∣ 4 := by exact_mod_cast h4
  have hg4 : g ≤ 4 := Nat.le_of_dvd (by norm_num) h4'
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r : ℕ, r < 4 ∧ n = 4 * t + r := ⟨n / 4, n % 4, by omega, by omega⟩
  have hmod : (4 * t + r) % 4 = r := by omega
  have dA2 : (2 : ℤ) ∣ ((((4 * t + r : ℕ) : ℤ)) ^ 2 + ((4 * t + r : ℕ) : ℤ) - 4) := by
    interval_cases r
    · exact ⟨8 * (t : ℤ) ^ 2 + 2 * t - 2, by push_cast; ring⟩
    · exact ⟨8 * (t : ℤ) ^ 2 + 6 * t - 1, by push_cast; ring⟩
    · exact ⟨8 * (t : ℤ) ^ 2 + 10 * t + 1, by push_cast; ring⟩
    · exact ⟨8 * (t : ℤ) ^ 2 + 14 * t + 4, by push_cast; ring⟩
  have dB2 : (2 : ℤ) ∣ ((((4 * t + r : ℕ) : ℤ)) * (((4 * t + r : ℕ) : ℤ) + 1)) := by
    interval_cases r
    · exact ⟨2 * (t : ℤ) * (4 * t + 1), by push_cast; ring⟩
    · exact ⟨(4 * (t : ℤ) + 1) * (2 * t + 1), by push_cast; ring⟩
    · exact ⟨(2 * (t : ℤ) + 1) * (4 * t + 3), by push_cast; ring⟩
    · exact ⟨(4 * (t : ℤ) + 3) * (2 * t + 2), by push_cast; ring⟩
  have hdvd2' : 2 ∣ g := by
    rw [← hg]
    exact Int.dvd_gcd (by exact_mod_cast dA2) (by exact_mod_cast dB2)
  unfold gg
  rw [hmod]
  interval_cases r
  · -- r = 0: 4 divides both
    have : 4 ∣ g := by
      rw [← hg]
      exact Int.dvd_gcd (c := 4) (by push_cast; exact ⟨4 * (t : ℤ) ^ 2 + t - 1, by push_cast; ring⟩)
        (by push_cast; exact ⟨(t : ℤ) * (4 * t + 1), by push_cast; ring⟩)
    have : g = 4 := Nat.dvd_antisymm h4' this
    simp [this]
  · -- r = 1
    have hne : g ≠ 4 := by
      intro h
      rw [h] at hB1
      obtain ⟨c, hc⟩ := hB1
      push_cast at hc
      have : ((4 * (t : ℤ) + 1) * (4 * t + 1 + 1)) = 16 * (t * t) + 12 * t + 2 := by ring
      omega
    have : g = 2 := by
      have : g ≤ 4 := hg4
      interval_cases g <;> simp_all
    simp [this]
  · have hne : g ≠ 4 := by
      intro h
      rw [h] at hB1
      obtain ⟨c, hc⟩ := hB1
      push_cast at hc
      have : ((4 * (t : ℤ) + 2) * (4 * t + 2 + 1)) = 16 * (t * t) + 20 * t + 6 := by ring
      omega
    have : g = 2 := by
      have : g ≤ 4 := hg4
      interval_cases g <;> simp_all
    simp [this]
  · have : 4 ∣ g := by
      rw [← hg]
      exact Int.dvd_gcd (c := 4) (by push_cast; exact ⟨4 * (t : ℤ) ^ 2 + 7 * t + 2, by push_cast; ring⟩)
        (by push_cast; exact ⟨(4 * (t : ℤ) + 3) * (t + 1), by push_cast; ring⟩)
    have : g = 4 := Nat.dvd_antisymm h4' this
    simp [this]

lemma a_gg (n : ℕ) : a n * gg n = (n : ℤ) ^ 2 + n - 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a, gg]
  · have hn' : n ≠ 0 := hn.ne'
    have hB : 0 < (n : ℤ) * (n + 1) := by positivity
    have e : (-A127276 n / A001788 n) = (((n : ℤ) ^ 2 + n - 4 : ℤ) : ℚ) / (((n : ℤ) * (n + 1) : ℤ) : ℚ) := by
      unfold A127276 A001788
      have h1 : (n : ℚ) ≠ 0 := by exact_mod_cast hn'
      have h2 : (n : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    have := num_div ((n : ℤ) ^ 2 + n - 4) ((n : ℤ) * (n + 1)) hB
    rw [gcd_val] at this
    unfold a
    rw [if_neg hn', e]
    exact this

set_option maxHeartbeats 4000000 in
lemma rec_all : ∀ n : ℕ, 9 ≤ n →
    a n = 3 * a (n - 1) - 6 * a (n - 2) + 10 * a (n - 3) - 12 * a (n - 4) + 12 * a (n - 5) -
      10 * a (n - 6) + 6 * a (n - 7) - 3 * a (n - 8) + a (n - 9) := by
  intro n hn
  have c : ∀ k : ℕ, k ≤ 9 → ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by
    intro k hk; omega
  have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have ff : ∀ k : ℕ, k ≤ 9 → ∀ e : ℤ, gg (n - k) = e →
      a (n - k) * e = ((n : ℤ) - k) ^ 2 + ((n : ℤ) - k) - 4 := by
    intro k hk e he
    have hh := a_gg (n - k)
    rw [c k hk, he] at hh
    exact hh
  rcases hm with h | h | h | h
  · have g0 : gg n = 4 := by rw [gg, if_pos (by omega)]
    have g1 : gg (n - 1) = 4 := by rw [gg, if_pos (by omega)]
    have g2 : gg (n - 2) = 2 := by rw [gg, if_neg (by omega)]
    have g3 : gg (n - 3) = 2 := by rw [gg, if_neg (by omega)]
    have g4 : gg (n - 4) = 4 := by rw [gg, if_pos (by omega)]
    have g5 : gg (n - 5) = 4 := by rw [gg, if_pos (by omega)]
    have g6 : gg (n - 6) = 2 := by rw [gg, if_neg (by omega)]
    have g7 : gg (n - 7) = 2 := by rw [gg, if_neg (by omega)]
    have g8 : gg (n - 8) = 4 := by rw [gg, if_pos (by omega)]
    have g9 : gg (n - 9) = 4 := by rw [gg, if_pos (by omega)]
    have f0 := a_gg n
    rw [g0] at f0
    have f1 := ff 1 (by omega) 4 g1
    have f2 := ff 2 (by omega) 2 g2
    have f3 := ff 3 (by omega) 2 g3
    have f4 := ff 4 (by omega) 4 g4
    have f5 := ff 5 (by omega) 4 g5
    have f6 := ff 6 (by omega) 2 g6
    have f7 := ff 7 (by omega) 2 g7
    have f8 := ff 8 (by omega) 4 g8
    have f9 := ff 9 (by omega) 4 g9
    push_cast at f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
    linarith [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]
  · have g0 : gg n = 2 := by rw [gg, if_neg (by omega)]
    have g1 : gg (n - 1) = 4 := by rw [gg, if_pos (by omega)]
    have g2 : gg (n - 2) = 4 := by rw [gg, if_pos (by omega)]
    have g3 : gg (n - 3) = 2 := by rw [gg, if_neg (by omega)]
    have g4 : gg (n - 4) = 2 := by rw [gg, if_neg (by omega)]
    have g5 : gg (n - 5) = 4 := by rw [gg, if_pos (by omega)]
    have g6 : gg (n - 6) = 4 := by rw [gg, if_pos (by omega)]
    have g7 : gg (n - 7) = 2 := by rw [gg, if_neg (by omega)]
    have g8 : gg (n - 8) = 2 := by rw [gg, if_neg (by omega)]
    have g9 : gg (n - 9) = 4 := by rw [gg, if_pos (by omega)]
    have f0 := a_gg n
    rw [g0] at f0
    have f1 := ff 1 (by omega) 4 g1
    have f2 := ff 2 (by omega) 4 g2
    have f3 := ff 3 (by omega) 2 g3
    have f4 := ff 4 (by omega) 2 g4
    have f5 := ff 5 (by omega) 4 g5
    have f6 := ff 6 (by omega) 4 g6
    have f7 := ff 7 (by omega) 2 g7
    have f8 := ff 8 (by omega) 2 g8
    have f9 := ff 9 (by omega) 4 g9
    push_cast at f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
    linarith [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]
  · have g0 : gg n = 2 := by rw [gg, if_neg (by omega)]
    have g1 : gg (n - 1) = 2 := by rw [gg, if_neg (by omega)]
    have g2 : gg (n - 2) = 4 := by rw [gg, if_pos (by omega)]
    have g3 : gg (n - 3) = 4 := by rw [gg, if_pos (by omega)]
    have g4 : gg (n - 4) = 2 := by rw [gg, if_neg (by omega)]
    have g5 : gg (n - 5) = 2 := by rw [gg, if_neg (by omega)]
    have g6 : gg (n - 6) = 4 := by rw [gg, if_pos (by omega)]
    have g7 : gg (n - 7) = 4 := by rw [gg, if_pos (by omega)]
    have g8 : gg (n - 8) = 2 := by rw [gg, if_neg (by omega)]
    have g9 : gg (n - 9) = 2 := by rw [gg, if_neg (by omega)]
    have f0 := a_gg n
    rw [g0] at f0
    have f1 := ff 1 (by omega) 2 g1
    have f2 := ff 2 (by omega) 4 g2
    have f3 := ff 3 (by omega) 4 g3
    have f4 := ff 4 (by omega) 2 g4
    have f5 := ff 5 (by omega) 2 g5
    have f6 := ff 6 (by omega) 4 g6
    have f7 := ff 7 (by omega) 4 g7
    have f8 := ff 8 (by omega) 2 g8
    have f9 := ff 9 (by omega) 2 g9
    push_cast at f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
    linarith [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]
  · have g0 : gg n = 4 := by rw [gg, if_pos (by omega)]
    have g1 : gg (n - 1) = 2 := by rw [gg, if_neg (by omega)]
    have g2 : gg (n - 2) = 2 := by rw [gg, if_neg (by omega)]
    have g3 : gg (n - 3) = 4 := by rw [gg, if_pos (by omega)]
    have g4 : gg (n - 4) = 4 := by rw [gg, if_pos (by omega)]
    have g5 : gg (n - 5) = 2 := by rw [gg, if_neg (by omega)]
    have g6 : gg (n - 6) = 2 := by rw [gg, if_neg (by omega)]
    have g7 : gg (n - 7) = 4 := by rw [gg, if_pos (by omega)]
    have g8 : gg (n - 8) = 4 := by rw [gg, if_pos (by omega)]
    have g9 : gg (n - 9) = 2 := by rw [gg, if_neg (by omega)]
    have f0 := a_gg n
    rw [g0] at f0
    have f1 := ff 1 (by omega) 2 g1
    have f2 := ff 2 (by omega) 2 g2
    have f3 := ff 3 (by omega) 4 g3
    have f4 := ff 4 (by omega) 4 g4
    have f5 := ff 5 (by omega) 2 g5
    have f6 := ff 6 (by omega) 2 g6
    have f7 := ff 7 (by omega) 4 g7
    have f8 := ff 8 (by omega) 4 g8
    have f9 := ff 9 (by omega) 2 g9
    push_cast at f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
    linarith [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]

end OMA.S_oeis_a176126

theorem OMA.solution : type_of% @OMA.S_oeis_a176126.main := OMA.S_oeis_a176126.rec_all
