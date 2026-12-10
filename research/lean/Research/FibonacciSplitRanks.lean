import Research.FibonacciInertPayments

namespace FibonacciSplitRanks

open FibonacciRecipientPacking FibonacciInertPayments

private theorem fib_from_two_roots {K : Type*} [CommRing K] (a b : K)
    (ha : a^2=a+1) (hb : b^2=b+1) (n : ℕ) :
    (a-b)*(n.fib : K) = a^n-b^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h k =>
    rw [Nat.fib_add_two,Nat.cast_add,mul_add,h,k,pow_add a n 2,pow_add b n 2,ha,hb]
    ring

/-- For a split prime, the two distinct roots of the Fibonacci polynomial lie
in the prime field, so their powers agree at the predecessor of the prime. -/
theorem split_dvd_fib_predecessor {q : ℕ} (prime : q.Prime) (odd : 2 < q)
    (split : q%5=1 ∨ q%5=4) : q ∣ (q-1).fib := by
  let : Fact q.Prime := ⟨prime⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have nz (a : ℕ) (ap : a.Prime) (ne : a≠q) : (a : ZMod q) ≠ 0 := by
    intro z
    exact ne ((Nat.prime_dvd_prime_iff_eq prime ap).mp ((ZMod.natCast_eq_zero_iff ..).mp z)).symm
  have two : (2 : ZMod q) ≠ 0 := nz 2 (by decide) (by omega)
  have five : (5 : ZMod q) ≠ 0 := nz 5 (by decide) (by omega)
  have symbol : legendreSym q 5=1 := by
    rw [show (5:ℤ)=(5:ℕ) by norm_num,
      legendreSym.quadratic_reciprocity_one_mod_four (by decide : 5%4=1) (by omega),
      legendreSym.mod 5 q]
    rcases split with h|h <;> rw [←Int.natCast_mod,h] <;> norm_num
  obtain ⟨s,hs⟩ := (legendreSym.eq_one_iff' q (a:=5) five).mp symbol
  have s2 : s^2=5 := by simpa [pow_two] using hs.symm
  let a := (1+s)/2
  let b := (1-s)/2
  have ha : a^2=a+1 := by dsimp [a]; field_simp; linear_combination s2
  have hb : b^2=b+1 := by dsimp [b]; field_simp; linear_combination s2
  have an : a≠0 := by intro z; simp [z] at ha
  have bn : b≠0 := by intro z; simp [z] at hb
  have diff : a-b=s := by dsimp [a,b]; field_simp; ring
  have sn : s≠0 := by intro z; simp [z] at s2; exact five s2.symm
  have h := fib_from_two_roots a b ha hb (q-1)
  rw [diff,ZMod.pow_card_sub_one_eq_one an,ZMod.pow_card_sub_one_eq_one bn,sub_self] at h
  exact (ZMod.natCast_eq_zero_iff ..).mp ((mul_eq_zero.mp h).resolve_left sn)

/-- Every odd prime divisor at an odd Fibonacci index is one modulo four. -/
theorem odd_index_prime_mod_four {q r : ℕ} (prime : q.Prime) (big : 2<q) (odd : Odd r)
    (dv : q ∣ r.fib) : q%4=1 := by
  let : Fact q.Prime := ⟨prime⟩
  obtain ⟨k,rfl⟩ := odd
  have hs := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime
    (Nat.fib_two_mul_add_one k) (Nat.fib_coprime_fib_succ k).symm
  have nonthree := ZMod.exists_sq_eq_neg_one_iff.mp (ZMod.isSquare_neg_one_of_dvd dv hs)
  have h := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
  omega

/-- For a split prime of odd exact rank, four times its rank divides the
prime's predecessor. -/
theorem four_mul_odd_split_rank_dvd {q r : ℕ} (prime : q.Prime) (big : 2<q)
    (split : q%5=1 ∨ q%5=4) (odd : Odd r) (rank : PrimitiveAt q r) : 4*r ∣ q-1 := by
  have hf := odd_index_prime_mod_four prime big odd rank.2.1
  have cop : Nat.Coprime 4 r := by simpa using odd.coprime_two_left.pow_left 2
  exact cop.mul_dvd_of_dvd_of_dvd (by omega)
    (rank_dvd_index rank (split_dvd_fib_predecessor prime big split) (by omega))

/-- An odd split rank divides the predecessor after removing any power of two
that divides it, in particular its full two-primary factor. -/
theorem odd_split_rank_dvd_div_two_pow {q r : ℕ} (prime : q.Prime) (big : 2<q)
    (split : q%5=1 ∨ q%5=4) (odd : Odd r) (rank : PrimitiveAt q r)
    {e : ℕ} (two : 2^e ∣ q-1) : r ∣ (q-1)/2^e := by
  apply (Nat.dvd_div_iff_mul_dvd two).mpr
  exact (odd.coprime_two_left.pow_left e).mul_dvd_of_dvd_of_dvd two
    (rank_dvd_index rank (split_dvd_fib_predecessor prime big split) (by omega))

end FibonacciSplitRanks
