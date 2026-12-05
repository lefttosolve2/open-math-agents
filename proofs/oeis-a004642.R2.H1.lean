import OMAReductions.R_oeis_a004642_R2

namespace OMA.A004642R2H1

def M3 : ℕ := 2541865828329

def scanFixed : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, x => (x % 3 == 0) || scanFixed k (x / 3)

theorem scanFixed_mem : ∀ k m, 3 ^ k ≤ m → scanFixed k (m % 3 ^ k) = true → 0 ∈ Nat.digits 3 m := by
  intro k
  induction k with
  | zero => intro m _ h; simp [scanFixed] at h
  | succ k ih =>
    intro m hm h
    have hmpos : 0 < m := by
      have : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      omega
    rw [Nat.digits_def' (by omega : 1 < 3) hmpos]
    simp only [scanFixed, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h0 | hrest
    · have hmod3 : m % 3 = 0 := by
        have h3dvd : 3 ∣ 3 ^ (k + 1) := ⟨3 ^ k, by rw [pow_succ']⟩
        rw [Nat.mod_mod_of_dvd m h3dvd] at h0
        exact h0
      rw [hmod3]
      exact List.mem_cons_self ..
    · right
      have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := pow_succ 3 k
      rw [hpow, Nat.mod_mul_left_div_self] at hrest
      have hdiv : 3 ^ k ≤ m / 3 := by
        rw [hpow] at hm
        exact (Nat.le_div_iff_mul_le (by omega : 0 < 3)).mpr hm
      exact ih (m / 3) hdiv hrest

def checkSmall : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, n, v => (0 ∈ Nat.digits 3 v) && checkSmall c (n + 1) (2 * v)

def checkLarge : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, r => scanFixed 26 r && checkLarge c ((2 * r) % M3)

theorem checkSmall_ok : checkSmall 26 16 (2 ^ 16) = true := by decide +kernel
theorem checkLarge_ok : checkLarge 1416 1856180682775 = true := by decide +kernel

theorem checkSmall_sound : ∀ c n, checkSmall c n (2 ^ n) = true →
    ∀ m, n ≤ m → m < n + c → 0 ∈ Nat.digits 3 (2 ^ m) := by
  intro c
  induction c with
  | zero => intro n _ m h1 h2; omega
  | succ c ih =>
    intro n hc m h1 h2
    simp only [checkSmall, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact hc.1
    · have h2 : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ']
      rw [h2] at hc
      exact ih (n + 1) hc.2 m (by omega) (by omega)

theorem pow3_le_pow2_42 : 3 ^ 26 ≤ 2 ^ 42 := by decide

theorem checkLarge_sound : ∀ c n, 42 ≤ n → checkLarge c (2 ^ n % M3) = true →
    ∀ m, n ≤ m → m < n + c → 0 ∈ Nat.digits 3 (2 ^ m) := by
  intro c
  induction c with
  | zero => intro n _ _ m h1 h2; omega
  | succ c ih =>
    intro n hn hc m h1 h2
    simp only [checkLarge, Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · have hle : 3 ^ 26 ≤ 2 ^ n := le_trans pow3_le_pow2_42 (Nat.pow_le_pow_right (by omega) hn)
      have hM : M3 = 3 ^ 26 := by decide
      rw [hM] at hc
      exact scanFixed_mem 26 (2 ^ n) hle hc.1
    · have hstep : (2 * (2 ^ n % M3)) % M3 = 2 ^ (n + 1) % M3 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ']
      rw [hstep] at hc
      exact ih (n + 1) (by omega) hc.2 m (by omega) (by omega)

end OMA.A004642R2H1

theorem OMA.solution : OMA.R_oeis_a004642_R2.H1 := by
  intro n h15 h1457
  by_cases h42 : n < 42
  · exact OMA.A004642R2H1.checkSmall_sound 26 16 OMA.A004642R2H1.checkSmall_ok n (by omega) h42
  · have hc := OMA.A004642R2H1.checkLarge_ok
    rw [show (1856180682775 : ℕ) = 2 ^ 42 % OMA.A004642R2H1.M3 by decide] at hc
    exact OMA.A004642R2H1.checkLarge_sound 1416 42 (by omega) hc n (by omega) (by omega)
