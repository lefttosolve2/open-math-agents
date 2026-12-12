import OMAReductions.R_OeisA242174_conjecture_1_R1

/-! A size and multiplicity criterion for fourth-order Franel numbers.
Credit: @billylubanski. -/

namespace OMA.R_OeisA242174_conjecture_1_R1_H2_R1

open OeisA242174 Finset OMA.R_OeisA242174_conjecture_1_R1

/-- Cap all small-prime contributions using a factorial, but include the
earlier Franel numbers only once. No factorization is needed to test this. -/
def H1 : Prop := ∀ n : ℕ, 1024 < n →
    (∃ q : ℕ, q.Prime ∧ 4*(n-1)+1 < q ∧ q ∣ franel 4 n) →
    (Nat.gcd (franel 4 n) ((4*(n-1)+1).factorial ^ (5*n) *
      ∏ i ∈ range (n-1), franel 4 i)) ^ 2 ≤ 8 ^ n

/-- Only old primes above the singular range need a multiplicity bound.
In particular, squares are allowed and fresh primes are unrestricted. -/
def H2 : Prop := ∀ n p k : ℕ, 1024 < n → p.Prime → 4*(n-1)+1 < p →
    0 < k → k+1 < n → p ∣ franel 4 k → ¬p^3 ∣ franel 4 n

theorem growth (n : ℕ) (hn : 6 ≤ n) : 8 ^ n < franel 4 n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    have hcoef : 8*(6+m+1)^3 <
        2*(2*(6+m)+1)*(3*(6+m)^2+3*(6+m)+1) := by
      ring_nf
      omega
    have hrec := fourth_order_recurrence (5+m)
    rw [show 5+m+2=6+m+1 by omega, show 5+m+1=6+m by omega] at hrec
    apply lt_of_mul_lt_mul_left' (a := (6+m+1)^3)
    rw [hrec, pow_succ]
    calc
      _ = (8*(6+m+1)^3) * 8^(6+m) := by ring
      _ < (2*(2*(6+m)+1)*(3*(6+m)^2+3*(6+m)+1)) * franel 4 (6+m) :=
        Nat.mul_lt_mul_of_lt_of_lt hcoef ih
      _ ≤ _ := Nat.le_add_right _ _

theorem upper (n : ℕ) : franel 4 n ≤ 2 ^ (5*n) := by
  unfold franel
  calc
    _ ≤ ∑ _i ∈ range (n+1), (2^n)^4 :=
      sum_le_sum fun i _ => Nat.pow_le_pow_left (Nat.choose_le_two_pow n i) _
    _ = (n+1) * (2^n)^4 := by simp
    _ ≤ 2^n * (2^n)^4 :=
      Nat.mul_le_mul_right _ (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
    _ = 2 ^ (5*n) := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- A failure forces the whole Franel number to divide the square of the
explicit test integer. This implication needs no upper estimate for a gcd. -/
theorem square_cover (hm : H2) (n : ℕ) (hn : 1024 < n)
    (hold : ∀ p : ℕ, p.Prime → 4*(n-1)+1 < p → p ∣ franel 4 n →
      ∃ k : ℕ, 0 < k ∧ k+1 < n ∧ p ∣ franel 4 k) :
    franel 4 n ∣ ((4*(n-1)+1).factorial ^ (5*n) *
      ∏ i ∈ range (n-1), franel 4 i)^2 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p a hp hd
  by_cases ha : a = 0
  · simp [ha]
  by_cases hs : p ≤ 4*(n-1)+1
  · have hbound : 2^a ≤ 2^(5*n) :=
      (Nat.pow_le_pow_left hp.two_le a).trans
        ((Nat.le_of_dvd (lt_of_le_of_lt (Nat.zero_le _) (growth n (by omega))) hd).trans (upper n))
    have ha' : a ≤ 5*n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hbound
    have hsmall := (pow_dvd_pow p ha').trans
      (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hs) (5*n))
    exact (dvd_mul_of_dvd_left hsmall _).trans (dvd_pow_self _ (by decide))
  · have hd' := (dvd_pow_self p ha).trans hd
    obtain ⟨k,hk,hkn,hpk⟩ := hold p hp (by omega) hd'
    have ha' : a ≤ 2 := by
      by_contra! h
      exact hm n p k hn hp (by omega) hk hkn hpk ((pow_dvd_pow p h).trans hd)
    have hprod := hpk.trans (dvd_prod_of_mem (franel 4)
      (mem_range.mpr (show k < n-1 by omega)))
    exact (pow_dvd_pow p ha').trans (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right hprod _) _)

theorem main : H1 → H2 → OMA.R_OeisA242174_conjecture_1_R1.H2 := by
  intro hg hm n hn hlarge _
  by_contra! hold
  let b := (4*(n-1)+1).factorial ^ (5*n) * ∏ i ∈ range (n-1), franel 4 i
  have hd : franel 4 n ∣ b^2 := square_cover hm n hn hold
  have hdiv : franel 4 n ∣ (Nat.gcd (franel 4 n) b)^2 :=
    (Nat.dvd_gcd (dvd_refl _) hd).trans gcd_pow_right_dvd_pow_gcd
  have hpos := Nat.gcd_pos_of_pos_left b
    (show 0 < franel 4 n from lt_of_le_of_lt (Nat.zero_le _) (growth n (by omega)))
  exact (growth n (by omega)).not_ge
    ((Nat.le_of_dvd (pow_pos hpos _) hdiv).trans (hg n hn hlarge))

end OMA.R_OeisA242174_conjecture_1_R1_H2_R1

