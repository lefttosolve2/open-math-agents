import OMAStatements.S_oeis_a070875
import Mathlib


/-!
Proof of Beck's characterization. Write d(m) = A(m) - s(m). The recurrences give d(2n) = d(n)
and d(2n+1) = A(n-1) + d(n) + d(n+1) for n >= 1, and A(j) >= 1 for j >= 1. Strong induction
on m shows at once that d(m) >= 0, that d(m) = 0 exactly for m = 0, 2^k, 3 * 2^k, and that
d(m) = 1 exactly for m = 5 * 2^k, 7 * 2^k: for odd m = 2n+1 with n >= 2, d(m) = 1 forces
d(n) = d(n+1) = 0, and two consecutive zeros of d at n >= 2 occur only at n = 2, 3.
-/

namespace OMA.P_oeis_a070875

/-- m is c times a power of two. -/
def Q (c m : ℕ) : Prop := ∃ k : ℕ, m = c * 2 ^ k

theorem Q_even (c : ℕ) (hc : c % 2 = 1) (n : ℕ) : Q c (2 * n) ↔ Q c n := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simp at hk; omega
    | succ k => exact ⟨k, by rw [pow_succ] at hk; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rw [hk, pow_succ]; ring⟩

theorem Q_odd (c : ℕ) (hc : c % 2 = 1) (n : ℕ) : Q c (2 * n + 1) ↔ 2 * n + 1 = c := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simpa using hk
    | succ k =>
      have : 2 ∣ 2 * n + 1 := ⟨c * 2 ^ k, by rw [hk, pow_succ]; ring⟩
      omega
  · intro h; exact ⟨0, by simp [h]⟩

theorem Q_zero (c : ℕ) (hc : c % 2 = 1) : ¬ Q c 0 := by
  rintro ⟨k, hk⟩
  have : 0 < c * 2 ^ k := Nat.mul_pos (by omega) (by positivity)
  omega

def Z (m : ℕ) : Prop := m = 0 ∨ Q 1 m ∨ Q 3 m
def W (m : ℕ) : Prop := Q 5 m ∨ Q 7 m

theorem Z_even (n : ℕ) (hn : 1 ≤ n) : Z (2 * n) ↔ Z n := by
  unfold Z
  rw [Q_even 1 (by norm_num), Q_even 3 (by norm_num)]
  constructor
  · rintro (h | h | h)
    · omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem W_even (n : ℕ) : W (2 * n) ↔ W n := by
  unfold W; rw [Q_even 5 (by norm_num), Q_even 7 (by norm_num)]

theorem Z_odd (n : ℕ) : Z (2 * n + 1) ↔ n = 0 ∨ n = 1 := by
  unfold Z; rw [Q_odd 1 (by norm_num), Q_odd 3 (by norm_num)]; omega

theorem W_odd (n : ℕ) : W (2 * n + 1) ↔ n = 2 ∨ n = 3 := by
  unfold W; rw [Q_odd 5 (by norm_num), Q_odd 7 (by norm_num)]; omega

theorem consec (n : ℕ) (hn : 2 ≤ n) (h1 : Z n) (h2 : Z (n + 1)) : n = 2 ∨ n = 3 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [Z_odd] at h2; omega
  · rw [Z_odd] at h1; omega

section
variable (A s : ℕ → ℕ)
    (hA0 : A 0 = 0) (hA1 : A 1 = 1)
    (hAe : ∀ n : ℕ, A (2 * n) = A n)
    (hAo : ∀ n : ℕ, 1 ≤ n → A (2 * n + 1) = A (n - 1) + A n + A (n + 1))
    (hs0 : s 0 = 0) (hs1 : s 1 = 1)
    (hse : ∀ n : ℕ, s (2 * n) = s n)
    (hso : ∀ n : ℕ, s (2 * n + 1) = s n + s (n + 1))
include hA1 hAe hAo

theorem A_pos : ∀ j, 1 ≤ j → 1 ≤ A j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [hAe]; exact ih n (by omega) (by omega)
    · rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp [hA1]
      · rw [hAo n h]
        have := ih n (by omega) h
        omega

include hA0 hs0 hs1 hse hso in
theorem main_ind : ∀ m, 0 ≤ (A m : ℤ) - s m ∧ ((A m : ℤ) - s m = 0 ↔ Z m) ∧
    ((A m : ℤ) - s m = 1 ↔ W m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
    · rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        have e0 : (A (2 * 0) : ℤ) - s (2 * 0) = 0 := by simp [hA0, hs0]
        rw [e0]
        refine ⟨le_rfl, iff_of_true rfl (Or.inl rfl), iff_of_false (by norm_num) ?_⟩
        rintro (h | h)
        · exact Q_zero 5 (by norm_num) h
        · exact Q_zero 7 (by norm_num) h
      · rw [hAe, hse, Z_even n h, W_even n]
        exact ih n (by omega)
    · rcases Nat.lt_or_ge n 2 with h | h
      · interval_cases n
        · have e0 : (A (2 * 0 + 1) : ℤ) - s (2 * 0 + 1) = 0 := by simp [hA1, hs1]
          rw [e0]
          exact ⟨le_rfl, iff_of_true rfl ((Z_odd 0).mpr (Or.inl rfl)),
            iff_of_false (by norm_num) (by rw [W_odd]; omega)⟩
        · have h3 := hAo 1 le_rfl
          have h3' := hso 1
          have h2 := hAe 1
          have h2' := hse 1
          simp only [mul_one, Nat.sub_self, hA0, hA1, hs1] at h3 h3' h2 h2'
          rw [h3, h3', h2, h2']
          simp only [Z_odd, W_odd]
          norm_num
      · have e := hAo n (by omega)
        have e' := hso n
        have hpos := A_pos A hA1 hAe hAo (n - 1) (by omega)
        obtain ⟨a1, a2, a3⟩ := ih n (by omega)
        obtain ⟨b1, b2, b3⟩ := ih (n + 1) (by omega)
        have hd : (A (2 * n + 1) : ℤ) - s (2 * n + 1) =
            (A (n - 1) : ℤ) + ((A n : ℤ) - s n) + ((A (n + 1) : ℤ) - s (n + 1)) := by
          rw [e, e']; push_cast; ring
        rw [hd, Z_odd, W_odd]
        have hpos' : (1 : ℤ) ≤ A (n - 1) := by exact_mod_cast hpos
        refine ⟨by linarith, ⟨fun h0 => by linarith, fun h0 => by omega⟩, ?_⟩
        constructor
        · intro h1
          have z1 : (A n : ℤ) - s n = 0 := by linarith
          have z2 : (A (n + 1) : ℤ) - s (n + 1) = 0 := by linarith
          exact consec n h (a2.mp z1) (b2.mp z2)
        · rintro (rfl | rfl)
          · have hz2 : Z 2 := Or.inr (Or.inl ⟨1, by norm_num⟩)
            have hz3 : Z 3 := Or.inr (Or.inr ⟨0, by norm_num⟩)
            rw [a2.mpr hz2, b2.mpr hz3]
            simp [hA1]
          · have hz3 : Z 3 := Or.inr (Or.inr ⟨0, by norm_num⟩)
            have hz4 : Z 4 := Or.inr (Or.inl ⟨2, by norm_num⟩)
            have hA2 : A 2 = 1 := by rw [show (2 : ℕ) = 2 * 1 by rfl, hAe, hA1]
            rw [a2.mpr hz3, b2.mpr hz4]
            simp [hA2]

end

end OMA.P_oeis_a070875

open OMA.P_oeis_a070875 in
theorem OMA.solution : type_of% @OMA.S_oeis_a070875.main := by
  intro A s hA0 hA1 hAe hAo hs0 hs1 hse hso m
  rw [(main_ind A s hA0 hA1 hAe hAo hs0 hs1 hse hso m).2.2]
  unfold W Q
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨0, k, by norm_num, by simpa using hk⟩
    · exact ⟨1, k, le_rfl, by simpa using hk⟩
  · rintro ⟨x, k, hx, hk⟩
    interval_cases x
    · exact Or.inl ⟨k, by simpa using hk⟩
    · exact Or.inr ⟨k, by simpa using hk⟩
