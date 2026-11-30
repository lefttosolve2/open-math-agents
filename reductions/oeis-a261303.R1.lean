import OMAStatements.S_oeis_a261303

-- Reduction oeis-a261303.R1 of A261303: a(n+1) = abs(a(n) - gcd(a(n), 3n+2)), a(1) = 1.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a261303_R1

open OMA.S_oeis_a261303 (a)

-- After a prime-sized decrement, a composite projected endpoint still has
-- a factor no larger than the remaining countdown.
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → 0 < a n →
  (Nat.gcd (a n) (3 * n + 2)).Prime →
  let C := 3 * (n + 1 + a (n + 1)) + 2
  ¬ C.Prime → C.minFac ≤ a (n + 1)

-- The same bound for a composite-sized decrement.
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → 0 < a n →
  let d := Nat.gcd (a n) (3 * n + 2)
  1 < d → ¬ d.Prime →
  let C := 3 * (n + 1 + a (n + 1)) + 2
  ¬ C.Prime → C.minFac ≤ a (n + 1)

lemma countdown {n : ℕ} (hn : 0 < n) (ha : 0 < a n) :
    a (n + 1) = a n - Nat.gcd (a n) (3 * n + 2) := by
  have hle := Nat.le_of_dvd ha (Nat.gcd_dvd_left (a n) (3 * n + 2))
  rw [a, if_neg (Nat.ne_of_gt hn), ← Int.ofNat_sub hle]
  rfl

lemma reset {n : ℕ} (hn : 0 < n) (ha : a n = 0) : a (n + 1) = 3 * n + 2 := by
  rw [a, if_neg (Nat.ne_of_gt hn), ha, Nat.gcd_zero_left, Nat.cast_zero, zero_sub]
  exact Int.natAbs_neg _

lemma reset_bound {q : ℕ} (hq : 5 ≤ q) (hp : ¬ (4 * q + 3).Prime) :
    (4 * q + 3).minFac ≤ q := by
  have hfac := Nat.minFac_sq_le_self (show 0 < 4 * q + 3 by omega) hp
  have hsize : 4 * q + 3 ≤ q ^ 2 := by
    have hmul := Nat.mul_le_mul_right q hq
    nlinarith
  by_contra! h
  have hlt : q ^ 2 < (4 * q + 3).minFac ^ 2 := Nat.pow_lt_pow_left h (by decide)
  exact (not_lt_of_ge (hfac.trans hsize)) hlt

lemma unit_preserves {n : ℕ} (hg : Nat.gcd (a n) (3 * n + 2) = 1)
    (hbound : (3 * (n + a n) + 2).minFac ≤ a n) :
    (3 * (n + a n) + 2).minFac ≤ a n - 1 := by
  have hne : (3 * (n + a n) + 2).minFac ≠ a n := by
    intro heq
    have hsum : a n ∣ (3 * n + 2) + 3 * a n := by
      rw [← heq]
      convert Nat.minFac_dvd (3 * (n + a n) + 2) using 1
      omega
    have hdiv : a n ∣ 3 * n + 2 :=
      (Nat.dvd_add_iff_left (dvd_mul_left (a n) 3)).2 hsum
    have hone : a n ∣ 1 := hg ▸ Nat.dvd_gcd (dvd_refl (a n)) hdiv
    have hpos : 1 < (3 * (n + a n) + 2).minFac :=
      (Nat.minFac_prime (by omega)).one_lt
    exact (ne_of_gt hpos) (heq.trans (Nat.dvd_one.mp hone))
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261303.main := by
  intro hPrime hComposite
  have invariant (n : ℕ) (hn : 5 ≤ n) :
      (3 * (n + a n) + 2).Prime ∨ (3 * (n + a n) + 2).minFac ≤ a n := by
    induction n, hn using Nat.le_induction with
    | base => exact Or.inl (by decide)
    | succ n hn ih =>
      have hn' : 0 < n := by omega
      by_cases ha : a n = 0
      · rw [reset hn' ha]
        have hC : 3 * (n + 1 + (3 * n + 2)) + 2 = 4 * (3 * n + 2) + 3 := by omega
        rw [hC]
        by_cases hp : (4 * (3 * n + 2) + 3).Prime
        · exact Or.inl hp
        · exact Or.inr (reset_bound (by omega) hp)
      · have ha' : 0 < a n := Nat.pos_of_ne_zero ha
        by_cases hg : Nat.gcd (a n) (3 * n + 2) = 1
        · have haNext := countdown hn' ha'
          rw [hg] at haNext
          have hC : 3 * (n + 1 + a (n + 1)) + 2 = 3 * (n + a n) + 2 := by omega
          rw [hC]
          rcases ih with hp | hbound
          · exact Or.inl hp
          · rw [haNext]
            exact Or.inr (unit_preserves hg hbound)
        · by_cases hp : (3 * (n + 1 + a (n + 1)) + 2).Prime
          · exact Or.inl hp
          · right
            by_cases hd : (Nat.gcd (a n) (3 * n + 2)).Prime
            · exact hPrime n hn ha' hd hp
            · have hgPos := Nat.gcd_pos_of_pos_left (3 * n + 2) ha'
              exact hComposite n hn ha' (by omega) hd hp
  intro n hn ha
  by_cases hn' : 5 ≤ n
  · have h := invariant n hn'
    rw [ha, Nat.add_zero] at h
    rcases h with hp | hfac
    · exact hp
    · exact False.elim ((Nat.not_le_of_lt (Nat.minFac_pos (3 * n + 2))) hfac)
  · have h : n = 3 ∨ n = 4 := by omega
    rcases h with rfl | rfl
    · exact False.elim ((by decide : a 3 ≠ 0) ha)
    · exact False.elim ((by decide : a 4 ≠ 0) ha)

end OMA.R_oeis_a261303_R1
