import OMAStatements.S_oeis_a348175
import Mathlib

namespace OMA.S_oeis_a348175

def P : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, k => (k % 2) :: P n (k / 2)

def R : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k => (k % 2) * 2 ^ n + R n (k / 2)

theorem R_lt : ∀ n k, R n k < 2 ^ n := by
  intro n
  induction n with
  | zero => intro k; simp [R]
  | succ n ih =>
    intro k
    have h := ih (k / 2)
    simp only [R, pow_succ]
    have : k % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rcases Nat.lt_or_ge (k % 2) 1 with h1 | h1
    · have : k % 2 = 0 := by omega
      rw [this]; omega
    · have : k % 2 = 1 := by omega
      rw [this]; omega

theorem digits_pow_add : ∀ n k, k < 2 ^ n → Nat.digits 2 (2 ^ n + k) = P n k ++ [1] := by
  intro n
  induction n with
  | zero => intro k hk; have : k = 0 := by simpa using hk
            subst this; simp [P]
  | succ n ih =>
    intro k hk
    have hpos : 2 ^ (n + 1) + k ≠ 0 := by positivity
    rw [Nat.digits_def' (by norm_num) (by positivity)]
    have h2 : (2 ^ (n + 1) + k) / 2 = 2 ^ n + k / 2 := by rw [pow_succ]; omega
    have h3 : (2 ^ (n + 1) + k) % 2 = k % 2 := by rw [pow_succ]; omega
    rw [h2, h3, ih (k / 2) (by rw [pow_succ] at hk; omega)]
    simp [P]

theorem len_P : ∀ n k, (P n k).length = n := by
  intro n; induction n with
  | zero => intro k; simp [P]
  | succ n ih => intro k; simp [P, ih]

theorem ofDigits_rev : ∀ n k, Nat.ofDigits 2 (P n k).reverse = R n k := by
  intro n; induction n with
  | zero => intro k; simp [P, R]
  | succ n ih =>
    intro k
    simp only [P, List.reverse_cons, R]
    rw [Nat.ofDigits_append, ih, List.length_reverse, len_P]
    simp [Nat.ofDigits]
    ring

theorem A030109_eq (n k : ℕ) (hk : k < 2 ^ n) : A030109 (2 ^ n + k) = R n k := by
  unfold A030109
  rw [digits_pow_add n k hk, List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
  rw [Nat.ofDigits_cons, ofDigits_rev]
  omega

theorem wrec (m : ℕ) : (Nat.digits 2 m).sum = m % 2 + (Nat.digits 2 (m / 2)).sum := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · rw [Nat.digits_def' (by norm_num) h]; simp

theorem wt_aux : ∀ n s, s < 2 ^ n → (Nat.digits 2 (2 ^ n + s)).sum = (Nat.digits 2 s).sum + 1 := by
  intro n
  induction n with
  | zero => intro s hs; have : s = 0 := by simpa using hs
            subst this; simp
  | succ n ih =>
    intro s hs
    rw [wrec (2 ^ (n + 1) + s), wrec s]
    have h2 : (2 ^ (n + 1) + s) / 2 = 2 ^ n + s / 2 := by rw [pow_succ]; omega
    have h3 : (2 ^ (n + 1) + s) % 2 = s % 2 := by rw [pow_succ]; omega
    rw [h2, h3, ih (s / 2) (by rw [pow_succ] at hs; omega)]
    omega

theorem A_double (s : ℕ) : A119733 (2 * s) = 2 * A119733 s := by
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h; simp [A119733]
  · rw [A119733]; simp [show 2 * s ≠ 0 by omega]

theorem A_odd (s : ℕ) : A119733 (2 * s + 1) = 2 * A119733 s + 3 ^ (Nat.digits 2 s).sum := by
  rw [A119733]; simp

theorem A_pow : ∀ n r, r < 2 ^ n → A119733 (2 ^ n + r) = 3 * A119733 r + 2 ^ n := by
  intro n
  induction n with
  | zero => intro r hr; have : r = 0 := by simpa using hr
            subst this; simp [A119733]
  | succ n ih =>
    intro r hr
    have hr' : r / 2 < 2 ^ n := by rw [pow_succ] at hr; omega
    obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' r
    · have e : 2 ^ (n + 1) + 2 * s = 2 * (2 ^ n + s) := by rw [pow_succ]; ring
      have hs : s < 2 ^ n := by rw [pow_succ] at hr; omega
      rw [e, A_double, ih s hs, A_double, pow_succ]; ring
    · have e : 2 ^ (n + 1) + (2 * s + 1) = 2 * (2 ^ n + s) + 1 := by rw [pow_succ]; ring
      have hs : s < 2 ^ n := by rw [pow_succ] at hr; omega
      rw [e, A_odd, A_odd, ih s hs, wt_aux n s hs, pow_succ, pow_succ]; ring

theorem mainpf : ∀ n k : ℕ, k < 2 ^ n → T n k = A119733 (A030109 (2 ^ n + k)) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by simpa using hk
    subst this
    simp [T, A030109, A119733]
  | succ n ih =>
    intro k hk
    have hk' : k / 2 < 2 ^ n := by rw [pow_succ] at hk; omega
    have e1 : A030109 (2 ^ (n + 1) + k) = R (n + 1) k := A030109_eq (n + 1) k hk
    have e2 := ih (k / 2) hk'
    have e3 := A030109_eq n (k / 2) hk'
    rw [e3] at e2
    rw [e1]
    simp only [T, R]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · simp [h, e2]
    · have h' : (k - 1) / 2 = k / 2 := by omega
      simp only [h, h', e2]
      simp
      exact (A_pow n _ (R_lt n _)).symm

end OMA.S_oeis_a348175

theorem OMA.solution : type_of% @OMA.S_oeis_a348175.main := OMA.S_oeis_a348175.mainpf
