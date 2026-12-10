import OMAReductions.R_oeis_a196934_R1
import Mathlib

/-! Every prime `11 < p ≤ 500` is the middle of a progression `p - 6 k, p, p + 6 k` of primes:
for each `p` in range the kernel either finds a proper divisor of `p` or a `k ≤ p / 6` with
`p - 6 k` and `p + 6 k` passing a trial-division primality test whose soundness is proved. -/

namespace OMA.Helpers.A196934H1

/-- Trial division by `d, d + 2, d + 4, ...` with fuel `f`; `true` means no divisor was found
below the square root. -/
def td (n f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih d => cond (Nat.blt n (d * d)) true (cond (Nat.beq (n % d) 0) false (ih (d + 2)))) f

/-- A kernel-friendly primality test. -/
def isP (n : ℕ) : Bool := Nat.beq n 2 || (Nat.ble 2 n && !Nat.beq (n % 2) 0 && td n n 3)

theorem td_zero (n d : ℕ) : td n 0 d = false := rfl

theorem td_succ (n f d : ℕ) : td n (f + 1) d =
    cond (Nat.blt n (d * d)) true (cond (Nat.beq (n % d) 0) false (td n f (d + 2))) := rfl

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hc) h

theorem ne_of_beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  intro e
  rw [e, Nat.beq_refl] at h
  exact Bool.noConfusion h

theorem blt_false_of_not {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hc : Nat.blt a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hc) h

theorem td_sound (n : ℕ) : ∀ f d, td n f d = true →
    ∀ m, d ≤ m → m * m ≤ n → m % 2 = d % 2 → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d h; simp [td_zero] at h
  | succ f ih =>
    intro d h m hdm hmm hpar hdvd
    rw [td_succ] at h
    by_cases h1 : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [blt_false_of_not h1] at h
      by_cases h2 : n % d = 0
      · have hb2 : Nat.beq (n % d) 0 = true := by rw [h2]; rfl
        rw [hb2] at h
        exact Bool.noConfusion h
      · rw [beq_false_of_ne h2] at h
        simp only [cond_false] at h
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
        · exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 2) h m (by omega) hmm (by omega) hdvd

theorem isP_sound (n : ℕ) (h : isP n = true) : n.Prime := by
  unfold isP at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with h | ⟨⟨h2, hodd⟩, htd⟩
  · have : n = 2 := Nat.eq_of_beq_eq_true h
    subst this
    exact Nat.prime_two
  · have h2' : 2 ≤ n := Nat.le_of_ble_eq_true h2
    have hodd' : n % 2 ≠ 0 := ne_of_beq_false hodd
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2', fun m hm hms hdvd => ?_⟩
    rw [Nat.le_sqrt] at hms
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · exact hodd' (Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero he).trans hdvd))
    · have hm3 : 3 ≤ m := by omega
      exact td_sound n n 3 htd m hm3 hms (by omega) hdvd


/-- `p` has a divisor `d` with `1 < d < p`, or some `0 < k ≤ p / 6` works. -/
def ok (p : ℕ) : Bool :=
  (List.range p).any (fun d => Nat.blt 1 d && Nat.beq (p % d) 0) ||
    (List.range (p / 6 + 1)).any fun k => Nat.blt 0 k && isP (p - 6 * k) && isP (p + 6 * k)

/-- All `p` in `(11, 500]` pass. -/
def allOk : Bool := (List.range 501).all fun p => Nat.ble p 11 || ok p

theorem allOk_true : allOk = true := by decide +kernel

end OMA.Helpers.A196934H1

open OMA.Helpers.A196934H1 in
theorem OMA.solution : OMA.R_oeis_a196934_R1.H1 := by
  intro p hp hprime h11
  have h := allOk_true
  unfold allOk at h
  rw [List.all_eq_true] at h
  have hk' := h p (List.mem_range.mpr (by omega))
  have hc : Nat.ble p 11 = false := by
    rw [Bool.eq_false_iff]; intro hb; simp only [Nat.ble_eq] at hb; omega
  rw [hc, Bool.false_or] at hk'
  unfold ok at hk'
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at hk'
  rcases hk' with ⟨d, hd, hdd⟩ | ⟨k, hk, hkk⟩
  · exfalso
    rw [Bool.and_eq_true] at hdd
    have h1 : 1 < d := by simpa [Nat.blt_eq] using hdd.1
    have h2 : p % d = 0 := by simpa [Nat.beq_eq] using hdd.2
    have h3 := List.mem_range.mp hd
    have := (Nat.prime_def_lt.mp hprime).2 d h3 (Nat.dvd_of_mod_eq_zero h2)
    omega
  · rw [Bool.and_eq_true, Bool.and_eq_true] at hkk
    have h0 : 0 < k := by simpa [Nat.blt_eq] using hkk.1.1
    exact ⟨k, h0, isP_sound _ hkk.1.2, isP_sound _ hkk.2⟩
