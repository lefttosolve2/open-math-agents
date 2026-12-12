import OMAStatements.S_oeis_a308818

/-!
The only way to make 4 is to look up the initial 2 twice, as observed by
@thehalvo in desk note #555453. One can test for this event one step earlier.
At each multiple a(n-2) = n*q, the next lookup of that term uses the index
q modulo n-1. Thus only these sparse candidate times need to be considered,
and the obstruction depends only on the prefix through n-2.
-/

namespace OMA.R_oeis_a308818_R1

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 2 → a 1 = 3 →
    (∀ n : ℕ, 2 ≤ n → a n = a (a (n - 1) % n) + a (a (n - 2) % n)) →
    ∀ n : ℕ, n < 16384 → a n ≠ 4

def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 2 → a 1 = 3 →
    (∀ n : ℕ, 2 ≤ n → a n = a (a (n - 1) % n) + a (a (n - 2) % n)) →
    ∀ n : ℕ, 16384 ≤ n → ∀ q : ℕ, 0 < q → a (n - 2) = n * q →
      ¬ n ∣ a (q % (n - 1)) + a (a (n - 3) % (n - 1))

lemma minimum_term (a : ℕ → ℕ) (h0 : a 0 = 2) (h1 : a 1 = 3)
    (hr : ∀ n : ℕ, 2 ≤ n → a n = a (a (n - 1) % n) + a (a (n - 2) % n))
    (n : ℕ) : 2 ≤ a n ∧ (a n = 2 → n = 0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · have hleft := (ih _ (Nat.mod_lt (a (n - 1)) (by omega : 0 < n))).1
      have hright := (ih _ (Nat.mod_lt (a (n - 2)) (by omega : 0 < n))).1
      rw [hr n hn]
      omega
    · interval_cases n <;> simp [h0, h1]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308818.main := by
  intro small tail a h0 h1 hr
  refine ⟨4, by decide, ?_⟩
  intro n
  by_cases hn : n < 16384
  · exact small a h0 h1 hr n hn
  intro hit
  have low := minimum_term a h0 h1 hr
  have l := low (a (n - 1) % n)
  have r := low (a (n - 2) % n)
  rw [hr n (by omega)] at hit
  have hl : n ∣ a (n - 1) := Nat.dvd_of_mod_eq_zero (l.2 (by omega))
  have hd : n ∣ a (n - 2) := Nat.dvd_of_mod_eq_zero (r.2 (by omega))
  obtain ⟨q, hq⟩ := hd
  have pos : 0 < q := by
    have := (low (n - 2)).1
    by_contra! hz
    rw [show q = 0 by omega, Nat.mul_zero] at hq
    omega
  apply tail a h0 h1 hr n (by omega) q pos hq
  have shift : (n * q) % (n - 1) = q % (n - 1) := by
    rw [show n * q = q + (n - 1) * q by
          conv => lhs; lhs; rw [show n = n - 1 + 1 by omega]
          ring]
    exact Nat.add_mul_mod_self_left q (n - 1) q
  rw [hr (n - 1) (by omega), show n - 1 - 1 = n - 2 by omega,
    show n - 1 - 2 = n - 3 by omega, hq, shift] at hl
  exact hl

end OMA.R_oeis_a308818_R1
