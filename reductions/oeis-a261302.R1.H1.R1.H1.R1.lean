import OMAReductions.R_oeis_a261302_R1_H1_R1

-- Reduction oeis-a261302.R1.H1.R1.H1.R1 of step oeis-a261302.R1.H1.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a261302_R1_H1_R1_H1_R1

open OMA.S_oeis_a261302

private theorem next_eq_sub {n : ℕ} (hn : 1 ≤ n) (ha : 0 < a n) :
    a (n + 1) = a n - (a n).gcd (2 * n + 1) := by
  have hg := Nat.gcd_le_left (2 * n + 1) ha
  cases n with
  | zero => omega
  | succ n =>
    rw [a, ← Int.ofNat_sub hg]
    simp

private theorem jump_gcd_odd (n : ℕ) : Odd ((a n).gcd (2 * n + 1)) :=
  (show Odd (2 * n + 1) from ⟨n, rfl⟩).of_dvd_nat (Nat.gcd_dvd_right _ _)

private theorem parity (n : ℕ) : a n % 2 = n % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change a (n + 1) % 2 = (n + 1) % 2
    by_cases hn : n = 0
    · subst n
      decide
    by_cases ha : a n = 0
    · cases n with
      | zero => contradiction
      | succ n =>
        rw [a, ha, Nat.gcd_zero_left]
        simp
        omega
    · have h₀ : 0 < a n := Nat.pos_of_ne_zero ha
      rw [next_eq_sub (by omega) h₀]
      have hg := Nat.odd_iff.mp (jump_gcd_odd n)
      have hle := Nat.gcd_le_left (2 * n + 1) h₀
      omega

-- The only remaining obstruction with a factor 5 is a transition from 6 to 3.
def H1 : Prop := ∀ n : ℕ, n % 30 = 28 → a n ≠ 6

-- Any other obstruction has small post-jump value and no factor 3 or 5.
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → 1 < (a n).gcd (2 * n + 1) →
    0 < a n → 0 < a (n + 1) →
    let d := 2 * a (n + 1) + 2 * n + 3
    ¬d.Prime → ¬3 ∣ d → ¬5 ∣ d → a (n + 1) ^ 2 < d → d.minFac ≤ a (n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a261302_R1_H1_R1.H1 := by
  intro hSix hLarge n hn hJump ha hb hNonprime
  let g := (a n).gcd (2 * n + 1)
  let b := a (n + 1)
  let d := 2 * b + 2 * n + 3
  have hgOld : g ∣ a n := Nat.gcd_dvd_left _ _
  have hgIndex : g ∣ 2 * n + 1 := Nat.gcd_dvd_right _ _
  have hgLe := Nat.le_of_dvd ha hgOld
  have hbEq : b = a n - g := next_eq_sub hn ha
  have hrewrite : 2 * a n + (2 * n + 1) - 2 * (g - 1) = d := by
    dsimp [d]
    omega
  change ¬(2 * a n + (2 * n + 1) - 2 * (g - 1)).Prime at hNonprime
  change (2 * a n + (2 * n + 1) - 2 * (g - 1)).minFac ≤ b
  rw [hrewrite] at hNonprime ⊢
  have hdPos : 0 < d := by dsimp [d]; omega
  have hgNew : g ∣ b := hbEq ▸ Nat.dvd_sub hgOld (dvd_refl g)
  have hgb : g ≤ b := Nat.le_of_dvd hb hgNew
  have hgOdd : g % 2 = 1 := Nat.odd_iff.mp (jump_gcd_odd n)
  have hg3 : 3 ≤ g := by change 1 < g at hJump; omega
  by_cases hsquare : b ^ 2 < d
  swap
  · have hm := Nat.minFac_sq_le_self hdPos hNonprime
    by_contra! h
    have hmul := Nat.mul_le_mul (show b + 1 ≤ d.minFac by omega)
      (show b + 1 ≤ d.minFac by omega)
    nlinarith only [hm, hsquare, hmul]
  by_cases hThree : 3 ∣ d
  · exact (Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) hThree).trans (hg3.trans hgb)
  by_cases hFive : 5 ∣ d
  · by_cases hb5 : 5 ≤ b
    · exact (Nat.minFac_le_of_dvd (by decide : 2 ≤ 5) hFive).trans hb5
    have hgEq : g = 3 := by omega
    have hbThree : b = 3 := by
      rw [hgEq] at hgNew
      omega
    have haSix : a n = 6 := by omega
    have hnThree : 3 ∣ 2 * n + 1 := hgEq ▸ hgIndex
    have hnFive : 5 ∣ (2 * n + 9) := by
      have hdEq : d = 2 * n + 9 := by dsimp [d]; omega
      simpa only [hdEq] using hFive
    have hnEven := parity n
    rw [haSix] at hnEven
    exact (hSix n (by omega) haSix).elim
  exact hLarge n hn hJump ha hb hNonprime hThree hFive hsquare

end OMA.R_oeis_a261302_R1_H1_R1_H1_R1
