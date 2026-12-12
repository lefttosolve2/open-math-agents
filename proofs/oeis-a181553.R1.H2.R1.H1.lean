import OMAReductions.R_oeis_a181553_R1_H2_R1

-- Step oeis-a181553.R1.H2.R1.H1 (the prime 2). Credit: @MK-Henry

/-! Prime 2 of 2n(2n+1)C(2n,n) | S(n). Recursion S(n+1) = 112^2 S(n) + (40n+3) a(n) c(n), d(n+1) = 4(2n+1)(2n+3)C(2n,n), and 4 | a(n) C(4n,2n) for n >= 1 (a(n) and C(4n,2n) are even). Induction from n = 2. -/

open OMA.S_oeis_a181553

namespace A181553

/-- S(n) as in the statement. -/
def Sx (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, (40 * j + 3) * a j * c j * 112 ^ (2 * (n - 1 - j))

lemma Sx_succ (m : ℕ) : Sx (m + 1) = 112 ^ 2 * Sx m + (40 * m + 3) * a m * c m := by
  unfold Sx
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have : ∑ j ∈ Finset.range m, (40 * j + 3) * a j * c j * 112 ^ (2 * (m + 1 - 1 - j))
      = ∑ j ∈ Finset.range m, 112 ^ 2 * ((40 * j + 3) * a j * c j * 112 ^ (2 * (m - 1 - j))) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have : 2 * (m + 1 - 1 - j) = 2 * (m - 1 - j) + 2 := by omega
    rw [this, pow_add]; ring
  rw [this]
  have h0 : 2 * (m + 1 - 1 - m) = 0 := by omega
  rw [h0]; simp

/-- d(n+1) = 4 (2n+1)(2n+3) C(2n,n). -/
lemma d_succ (m : ℕ) :
    2 * (m + 1) * (2 * (m + 1) + 1) * (2 * (m + 1)).choose (m + 1)
      = 4 * ((2 * m + 1) * (2 * m + 3)) * (2 * m).choose m := by
  have h := Nat.succ_mul_centralBinom_succ m
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  have e : 2 * (m + 1) = 2 * m + 2 := by ring
  rw [e]
  calc 2 * (m + 1) * (2 * m + 2 + 1) * (2 * m + 2).choose (m + 1)
      = 2 * (2 * m + 3) * ((m + 1) * (2 * (m + 1)).choose (m + 1)) := by rw [e]; ring
    _ = 2 * (2 * m + 3) * (2 * (2 * m + 1) * (2 * m).choose m) := by
        rw [show m + 1 = Nat.succ m from rfl] at h ⊢; rw [h]
    _ = _ := by ring

lemma two_dvd_a (m : ℕ) (hm : 1 ≤ m) : 2 ∣ a m := by
  unfold a
  refine Finset.dvd_sum fun k hk => ?_
  by_cases h : m - 2 * k = 0
  · have hk' : 2 * k = m := by
      have := Finset.mem_range.mp hk; omega
    have hk1 : 1 ≤ k := by omega
    have : 2 ∣ (2 * k).choose k := by
      have := Nat.two_dvd_centralBinom_of_one_le hk1
      rwa [Nat.centralBinom_eq_two_mul_choose] at this
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left this _) _
  · have : 2 ∣ 98 ^ (m - 2 * k) := by
      exact dvd_pow (by norm_num : 2 ∣ 98) h
    exact Dvd.dvd.mul_left this _

lemma four_dvd_aC (m : ℕ) (hm : 1 ≤ m) : 4 ∣ a m * (4 * m).choose (2 * m) := by
  have h1 := two_dvd_a m hm
  have h2 : 2 ∣ (4 * m).choose (2 * m) := by
    have := Nat.two_dvd_centralBinom_of_one_le (n := 2 * m) (by omega)
    rwa [Nat.centralBinom_eq_two_mul_choose, show 2 * (2 * m) = 4 * m by ring] at this
  have := mul_dvd_mul h1 h2
  simpa using this

lemma step2 (n k : ℕ) (hn : 2 ≤ n)
    (ih : ∀ k, 2 ^ k ∣ 2 * n * (2 * n + 1) * (2 * n).choose n → 2 ^ k ∣ Sx n)
    (hk : 2 ^ k ∣ 2 * (n + 1) * (2 * (n + 1) + 1) * (2 * (n + 1)).choose (n + 1)) :
    2 ^ k ∣ Sx (n + 1) := by
  rw [d_succ] at hk
  have hcop : Nat.Coprime (2 ^ k) ((2 * n + 1) * (2 * n + 3)) := by
    refine Nat.Coprime.pow_left k ?_
    rw [Nat.coprime_two_left]
    exact Odd.mul (odd_two_mul_add_one n) (by exact ⟨n + 1, by ring⟩)
  have hk4 : 2 ^ k ∣ 4 * (2 * n).choose n := by
    have : 2 ^ k ∣ ((2 * n + 1) * (2 * n + 3)) * (4 * (2 * n).choose n) := by
      have e : 4 * ((2 * n + 1) * (2 * n + 3)) * (2 * n).choose n
          = ((2 * n + 1) * (2 * n + 3)) * (4 * (2 * n).choose n) := by ring
      rwa [e] at hk
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop this)
  rw [Sx_succ]
  refine dvd_add ?_ ?_
  · -- 2^k | 112^2 * S n
    have hX : 2 ^ (k - 2) ∣ (2 * n).choose n := by
      by_cases hk2 : k ≤ 2
      · have : k - 2 = 0 := by omega
        rw [this]; simp
      · have e : 2 ^ k = 4 * 2 ^ (k - 2) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
        rw [e] at hk4
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hk4
    have hdn : 2 ^ (k - 2) ∣ 2 * n * (2 * n + 1) * (2 * n).choose n :=
      Dvd.dvd.mul_left hX _
    have hS := ih (k - 2) hdn
    have e2 : 112 ^ 2 = 2 ^ 8 * 49 := by norm_num
    rw [e2, mul_assoc]
    have h1 : 2 ^ (k - 2) ∣ 49 * Sx n := Dvd.dvd.mul_left hS 49
    have h2 : 2 ^ 8 * 2 ^ (k - 2) ∣ 2 ^ 8 * (49 * Sx n) := mul_dvd_mul_left _ h1
    have h3 : 2 ^ k ∣ 2 ^ 8 * 2 ^ (k - 2) := by
      rw [← pow_add]; exact pow_dvd_pow 2 (by omega)
    exact h3.trans h2
  · -- 2^k | (40 n + 3) a n c n
    have : 4 * (2 * n).choose n ∣ a n * c n := by
      unfold c
      have h4 := four_dvd_aC n (by omega)
      calc 4 * (2 * n).choose n ∣ (a n * (4 * n).choose (2 * n)) * (2 * n).choose n :=
            mul_dvd_mul_right h4 _
        _ = a n * ((4 * n).choose (2 * n) * (2 * n).choose n) := by ring
    have := hk4.trans this
    rw [mul_assoc]
    exact this.mul_left _

lemma Sx_two : Sx 2 = 88200 := by
  unfold Sx a c
  decide +kernel

lemma base2 (k : ℕ) (hk : 2 ^ k ∣ 2 * 2 * (2 * 2 + 1) * (2 * 2).choose 2) : 2 ^ k ∣ Sx 2 := by
  rw [Sx_two]
  have h120 : 2 * 2 * (2 * 2 + 1) * (2 * 2).choose 2 = 8 * 15 := by decide
  rw [h120] at hk
  have hcop : Nat.Coprime (2 ^ k) 15 := Nat.Coprime.pow_left k (by norm_num)
  have h8 : 2 ^ k ∣ 8 := hcop.dvd_of_dvd_mul_right hk
  exact h8.trans (by norm_num)

lemma H1_aux (n : ℕ) (hn : 2 ≤ n) :
    ∀ k, 2 ^ k ∣ 2 * n * (2 * n + 1) * (2 * n).choose n → 2 ^ k ∣ Sx n := by
  induction n, hn using Nat.le_induction with
  | base => exact base2
  | succ n hn ih => exact fun k hk => step2 n k hn ih hk

end A181553

theorem OMA.solution : OMA.R_oeis_a181553_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a181553_R1_H2_R1.H1
  intro n k hn hk
  exact A181553.H1_aux n hn k hk
