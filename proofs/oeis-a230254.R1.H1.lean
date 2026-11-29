import OMAReductions.R_oeis_a230254_R1

/-!
# oeis-a230254.R1.H1: the range 3 < n <= 1000

A table gives one prime p for each n; the kernel checks every row with an exact primality
test (one gcd against a factorial, valid below 25,000,000).
-/

namespace PW

def force {α : Sort u} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (m+1)) n

theorem force_eq {α : Sort u} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

def fct : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * fct n

theorem dvd_fct : ∀ (m q : ℕ), 0 < q → q ≤ m → q ∣ fct m
  | 0, q, h0, h => by omega
  | m+1, q, h0, h => by
    rcases Nat.lt_or_ge q (m+1) with h1 | h1
    · exact Dvd.dvd.mul_left (dvd_fct m q h0 (by omega)) _
    · have : q = m+1 := by omega
      subst this
      exact Dvd.intro _ rfl

theorem le_of_prime_dvd_fct : ∀ (m q : ℕ), q.Prime → q ∣ fct m → q ≤ m
  | 0, q, hq, h => by
    have := Nat.le_of_dvd Nat.one_pos h
    have := hq.two_le
    omega
  | m+1, q, hq, h => by
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact Nat.le_of_dvd (Nat.succ_pos m) h1
    · exact (le_of_prime_dvd_fct m q hq h1).trans (Nat.le_succ m)

theorem prime_of_gcd (p B : ℕ) (h1 : 1 < p) (h2 : p < B*B) (h3 : Nat.gcd p (fct (B-1)) = 1) :
    p.Prime := by
  by_contra hnp
  have hq : (p.minFac).Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    nlinarith [this]
  have hlt : p.minFac < B := by
    by_contra hge
    have : B * B ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd : p.minFac ∣ Nat.gcd p (fct (B-1)) :=
    Nat.dvd_gcd (Nat.minFac_dvd p) (dvd_fct _ _ hq.pos (by omega))
  rw [h3] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

theorem blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  rw [Nat.blt_eq]

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

def g (k j : ℕ) : Bool := Nat.beq (Nat.gcd k (fct j)) 1

theorem tier (k B : ℕ) (h1 : 1 < k) (hB : B ≤ k) (h : k < B*B) :
    g k (B-1) = true ↔ k.Prime := by
  unfold g
  rw [beq_iff]
  constructor
  · exact prime_of_gcd k B h1 h
  · intro hk
    apply (Nat.Prime.coprime_iff_not_dvd hk).mpr
    intro hd
    have := le_of_prime_dvd_fct _ _ hk hd
    omega

def isP (k : ℕ) : Bool :=
  bif Nat.blt k 3 then Nat.beq k 2
  else bif Nat.blt k 9 then g k 2
  else bif Nat.blt k 81 then g k 8
  else bif Nat.blt k 5041 then g k 70
  else g k 5040

theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases e : Nat.blt a b with
  | false => rfl
  | true => exact absurd ((blt_iff a b).mp e) h

theorem isP_iff (k : ℕ) (hk : k < 25000000) : isP k = true ↔ k.Prime := by
  unfold isP
  by_cases h3 : k < 3
  · rw [(blt_iff _ _).mpr h3, cond_true, beq_iff]
    constructor
    · rintro rfl; exact Nat.prime_two
    · intro hp; have := hp.two_le; omega
  rw [blt_false h3, cond_false]
  by_cases h9 : k < 9
  · rw [(blt_iff _ _).mpr h9, cond_true]
    exact tier k 3 (by omega) (by omega) (by omega)
  rw [blt_false h9, cond_false]
  by_cases h81 : k < 81
  · rw [(blt_iff _ _).mpr h81, cond_true]
    exact tier k 9 (by omega) (by omega) (by omega)
  rw [blt_false h81, cond_false]
  by_cases h5041 : k < 5041
  · rw [(blt_iff _ _).mpr h5041, cond_true]
    exact tier k 71 (by omega) (by omega) (by omega)
  rw [blt_false h5041, cond_false]
  exact tier k 5041 (by omega) (by omega) (by omega)

def chkA : List ℕ → ℕ → Bool
  | [], _ => true
  | p :: t, n => Nat.ble p n && (isP p && (Nat.beq ((p + 1) * (n - p) % 2) 0 &&
      (isP ((p + 1) * (n - p) / 2 + 1) && chkA t (n + 1))))

theorem chkA_sound : ∀ (l : List ℕ) (n0 : ℕ), chkA l n0 = true →
    ∀ n, n0 ≤ n → n < n0 + l.length → n ≤ 1000 →
      ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)
  | [], n0, _, n, h1, h2, _ => by simp at h2; omega
  | p :: t, n0, h, n, h1, h2, h3 => by
    simp only [chkA, Bool.and_eq_true] at h
    obtain ⟨hle, hp, hev, hq, ht⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      have hle' : p ≤ n0 := Nat.le_of_ble_eq_true hle
      have hb : (p + 1) * (n0 - p) ≤ 1001 * 1000 := Nat.mul_le_mul (by omega) (by omega)
      refine ⟨p, n0 - p, by omega, (isP_iff p (by omega)).mp hp, ?_, ?_⟩
      · exact Nat.dvd_of_mod_eq_zero ((beq_iff _ _).mp hev)
      · exact (isP_iff _ (by omega)).mp hq
    · exact chkA_sound t (n0 + 1) ht n (by omega) (by simp at h2; omega) h3

def W : List ℕ := [3, 3, 2, 5, 3, 3, 2, 3, 3, 11, 2, 5, 7, 3, 3, 5, 7, 3, 2, 3, 3, 5, 2, 5, 11, 3, 2, 5, 3, 3, 7, 7, 3, 5, 3, 3, 19, 5, 2, 11, 3, 29, 2, 3, 11, 11, 2, 3, 7, 3, 2, 5, 3, 3, 11, 3, 47, 13, 11, 11, 7, 5, 2, 7, 3, 5, 2, 3, 3, 11, 2, 5, 7, 3, 3, 5, 7, 3, 19, 11, 3, 5, 2, 11, 11, 3, 47, 7, 3, 3, 2, 5, 23, 5, 3, 3, 7, 3, 2, 13, 7, 59, 2, 5, 3, 5, 2, 11, 7, 11, 3, 5, 3, 3, 11, 3, 47, 5, 2, 3, 19, 19, 11, 5, 3, 5, 2, 3, 11, 11, 2, 17, 11, 3, 3, 11, 79, 3, 2, 3, 3, 5, 7, 17, 11, 3, 2, 5, 23, 11, 2, 7, 3, 5, 3, 3, 7, 3, 2, 13, 11, 47, 19, 5, 3, 13, 7, 3, 7, 23, 47, 7, 3, 3, 23, 3, 59, 11, 2, 11, 7, 5, 2, 5, 11, 3, 2, 17, 3, 11, 3, 5, 7, 3, 11, 7, 7, 3, 19, 3, 47, 5, 2, 3, 23, 5, 2, 5, 3, 3, 7, 5, 11, 11, 3, 3, 7, 7, 2, 13, 3, 5, 2, 3, 11, 5, 19, 3, 11, 3, 2, 5, 3, 29, 31, 7, 59, 5, 3, 41, 11, 7, 2, 5, 3, 5, 2, 5, 3, 11, 2, 5, 7, 3, 11, 7, 7, 5, 7, 3, 3, 7, 2, 5, 11, 7, 107, 17, 7, 3, 2, 5, 3, 11, 19, 5, 7, 3, 2, 23, 3, 59, 7, 3, 3, 5, 2, 3, 19, 11, 2, 7, 3, 5, 11, 3, 47, 11, 3, 3, 11, 7, 2, 5, 11, 3, 2, 3, 3, 29, 7, 17, 7, 5, 3, 7, 19, 11, 11, 3, 3, 19, 2, 5, 43, 3, 47, 7, 3, 3, 2, 5, 11, 5, 19, 3, 59, 3, 11, 11, 3, 5, 11, 7, 3, 5, 2, 5, 7, 3, 47, 5, 19, 3, 11, 5, 359, 5, 2, 11, 7, 7, 2, 5, 11, 3, 7, 11, 3, 13, 3, 47, 19, 5, 3, 5, 7, 3, 2, 3, 11, 17, 2, 3, 19, 3, 47, 11, 11, 11, 7, 5, 3, 13, 131, 23, 79, 3, 2, 13, 19, 5, 2, 3, 3, 5, 2, 17, 7, 3, 2, 5, 3, 3, 59, 13, 59, 5, 2, 11, 7, 17, 71, 17, 11, 3, 2, 3, 3, 41, 3, 5, 11, 5, 179, 5, 7, 3, 2, 3, 3, 5, 3, 5, 23, 17, 2, 7, 11, 29, 7, 17, 3, 7, 3, 11, 79, 13, 2, 11, 11, 5, 11, 3, 71, 11, 79, 3, 7, 3, 2, 7, 3, 11, 11, 3, 107, 5, 7, 11, 19, 7, 2, 5, 3, 5, 2, 3, 11, 13, 2, 5, 43, 11, 3, 5, 7, 3, 2, 11, 83, 7, 2, 3, 23, 3, 47, 7, 3, 3, 2, 5, 47, 11, 3, 3, 7, 5, 3, 13, 7, 107, 2, 3, 3, 7, 47, 5, 31, 3, 3, 7, 19, 3, 11, 7, 47, 5, 2, 71, 31, 5, 3, 5, 3, 3, 2, 3, 71, 11, 2, 137, 11, 3, 23, 5, 7, 3, 7, 11, 3, 17, 7, 3, 11, 5, 2, 5, 19, 11, 2, 7, 11, 7, 3, 3, 7, 7, 23, 11, 3, 5, 2, 5, 3, 5, 2, 5, 7, 3, 11, 79, 3, 5, 19, 3, 59, 5, 7, 3, 7, 5, 2, 13, 11, 3, 47, 3, 11, 11, 2, 5, 7, 3, 3, 13, 19, 3, 43, 11, 23, 5, 2, 3, 19, 5, 179, 5, 3, 11, 11, 17, 71, 7, 83, 11, 19, 3, 3, 11, 3, 17, 2, 3, 3, 5, 19, 3, 11, 3, 3, 5, 3, 11, 23, 7, 47, 7, 2, 3, 11, 7, 2, 5, 11, 5, 107, 5, 11, 13, 2, 5, 7, 5, 11, 7, 7, 5, 2, 3, 23, 7, 3, 11, 19, 3, 2, 17, 7, 3, 2, 7, 11, 13, 19, 5, 59, 5, 2, 11, 7, 29, 7, 3, 23, 5, 2, 11, 23, 43, 2, 5, 3, 3, 11, 3, 419, 7, 3, 11, 43, 5, 2, 11, 3, 3, 2, 5, 3, 23, 7, 137, 7, 11, 3, 5, 19, 47, 23, 3, 3, 5, 2, 3, 11, 3, 2, 5, 3, 23, 2, 5, 167, 7, 3, 17, 19, 5, 11, 11, 3, 5, 7, 5, 3, 5, 2, 11, 7, 19, 3, 5, 11, 3, 11, 3, 107, 11, 2, 29, 7, 5, 3, 5, 3, 17, 127, 7, 3, 19, 3, 5, 23, 5, 11, 5, 67, 3, 2, 3, 11, 37, 3, 3, 11, 3, 2, 7, 3, 3, 7, 37, 3, 5, 71, 17, 7, 3, 2, 23, 23, 29, 2, 5, 11, 5, 19, 3, 7, 11, 2, 7, 3, 3, 19, 5, 59, 17, 11, 11, 11, 5, 11, 7, 11, 3, 7, 3, 3, 13, 2, 5, 47, 3, 59, 13, 7, 11, 2, 3, 3, 7, 2, 47, 23, 3, 2, 7, 7, 3, 7, 17, 3, 5, 31, 3, 47, 29, 2, 11, 23, 29, 2, 5, 83, 7, 7, 3, 7, 19, 3, 5, 3, 3, 11, 5, 179, 5, 7, 3, 71, 7, 23, 5, 3, 5, 7, 5, 11, 11, 3, 5, 7, 11, 3, 11, 19, 5, 2, 19, 11, 7, 3, 5, 11, 17, 47, 7, 7, 3, 2, 5, 3, 5, 3, 3, 7, 3, 3, 19, 47, 17, 43, 3, 11, 5, 2, 11, 11, 3, 2, 5, 3, 5, 11, 3, 59, 11, 7, 29, 31, 7, 2, 5, 3, 3, 2, 19, 83, 31, 2, 17, 7, 3, 3, 7, 59, 11, 2, 13, 11, 17, 7, 11, 31, 3, 2, 11, 3, 29, 2, 5, 3, 17, 11, 3, 19]

set_option maxRecDepth 10000000 in
theorem run : chkA W 4 = true := by decide +kernel

end PW

set_option maxRecDepth 10000000 in
theorem OMA.solution : OMA.R_oeis_a230254_R1.H1 := by
  intro n h3 h1000
  exact PW.chkA_sound PW.W 4 PW.run n (by omega) (by
    have : PW.W.length = 997 := by decide +kernel
    omega) h1000
