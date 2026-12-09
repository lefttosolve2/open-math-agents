import Research.CubefullPolynomialValues

/-! Cubefull neighbors of odd prime powers. The polynomial difference bound controls
all primes except the exponent. Lifting the exponent controls this last prime. -/

open Finset Polynomial
namespace CubeCheck

private theorem high_from_lift {p u z : ℕ} (prime : p.Prime) (pos : 0<u) (nz : 0<z)
    (full : Cubefull z) (dvd : p ∣ z) (lift : padicValNat p z = padicValNat p u+1) : p^2 ∣ u := by
  have : Fact p.Prime := ⟨prime⟩
  have high := (padicValNat_dvd_iff_le nz.ne').mp (full p (Nat.mem_primeFactors.mpr ⟨prime,dvd,nz.ne'⟩))
  apply (padicValNat_dvd_iff_le pos.ne').mpr
  omega

/-- A cubefull predecessor of an odd prime power forces the base minus one
to be cubefull or a square of the exponent times a cubefull integer. -/
theorem odd_prime_power_predecessor_base {a p : ℕ} (ha : 1<a) (prime : p.Prime) (odd : Odd p)
    (full : Cubefull (a^p-1)) : Cubefull (a-1) ∨ ∃ v, 0<v ∧ a-1=p^2*v ∧ Cubefull v := by
  have : Fact p.Prime := ⟨prime⟩
  have apos : 1<a^p := one_lt_pow₀ ha prime.ne_zero
  have az : (1:ℤ)<(a:ℤ)^p := by exact_mod_cast apos
  have absorb : ((a:ℤ)^p-1).natAbs = a^p-1 := by
    rw [← Nat.cast_pow,← Int.natCast_pred_of_pos (by omega : 0<a^p)]
    rfl
  have base : ((a:ℤ)-1).natAbs = a-1 := by
    rw [← Int.natCast_pred_of_pos (by omega : 0<a)]; rfl
  have scaled := cubefull_input_of_polynomial_difference ((X:ℤ[X])^p) 1 a
    (by simpa using az.ne') (by simpa [absorb] using full)
  simp [Polynomial.derivative_X_pow,base] at scaled
  apply cubefull_or_square_mul_of_scaled prime (by omega) scaled
  intro d
  have nc : ¬p ∣ a := by
    intro b
    have eq : a-(a-1)=1 := by omega
    exact prime.not_dvd_one (eq ▸ Nat.dvd_sub b d)
  have dvd : p ∣ a^p-1 := d.trans (by simpa using Nat.sub_dvd_pow_sub_pow a 1 p)
  have lift := padicValNat.pow_sub_pow odd (y:=1) ha d nc (n:=p) prime.ne_zero
  exact high_from_lift prime (by omega) (by omega) full dvd (by simpa [padicValNat_self] using lift)

/-- The same alternatives hold for the base plus one above an odd prime power. -/
theorem odd_prime_power_successor_base {a p : ℕ} (ha : 1<a) (prime : p.Prime) (odd : Odd p)
    (full : Cubefull (a^p+1)) : Cubefull (a+1) ∨ ∃ v, 0<v ∧ a+1=p^2*v ∧ Cubefull v := by
  have : Fact p.Prime := ⟨prime⟩
  have neg : (-1:ℤ)^p = -1 := odd.neg_one_pow
  have zpos : (0:ℤ)<(a:ℤ)^p := pow_pos (by omega) _
  have deriv : ((p:ℤ)*(-1)^(p-1)).natAbs = p := by rw [Int.natAbs_mul,Int.natAbs_pow]; simp
  have addabs (m : ℕ) : ((m:ℤ)+1).natAbs = m+1 := by rw [← Int.natCast_succ]; rfl
  have powerabs : ((a:ℤ)^p+1).natAbs = a^p+1 := by rw [← Nat.cast_pow]; exact addabs _
  have scaled := cubefull_input_of_polynomial_difference ((X:ℤ[X])^p) (-1) a
    (by simp [neg]; omega) (by simpa [neg,sub_neg_eq_add,powerabs] using full)
  simp [Polynomial.derivative_X_pow,deriv,sub_neg_eq_add,addabs] at scaled
  apply cubefull_or_square_mul_of_scaled prime (by omega) scaled
  intro d
  have nc : ¬p ∣ a := fun b => prime.not_dvd_one ((Nat.dvd_add_iff_right b).mpr d)
  have dvd : p ∣ a^p+1 := d.trans (by simpa using odd.nat_add_dvd_pow_add_pow a 1)
  have lift := padicValNat.pow_add_pow odd (x:=a) (y:=1) d nc odd
  exact high_from_lift prime (by omega) (by omega) full dvd (by simpa [padicValNat_self] using lift)

/-- Uniform in the odd prime exponent p: at most 30*T bases between 2 and
T^3 have a cubefull neighbor of their p-th power. -/
theorem odd_prime_power_neighbor_count {p : ℕ} (prime : p.Prime) (odd : Odd p)
    (T : ℕ) (hT : 0<T) (S : Finset ℕ) (valid : ∀ a ∈ S, 2≤a ∧ a≤T^3 ∧
      (Cubefull (a^p-1) ∨ Cubefull (a^p+1))) : S.card ≤ 30*T := by
  have h : 3 ≤ p := by have := prime.two_le; obtain ⟨k,hk⟩ := odd; omega
  apply shifted_cubefull_count T (p^2) hT (by nlinarith) S
  intro a ha
  obtain ⟨lo,hi,side⟩ := valid a ha
  refine ⟨lo,hi,?_⟩
  rcases side with below | above
  · exact ⟨a-1,Or.inl rfl,odd_prime_power_predecessor_base lo prime odd below⟩
  · exact ⟨a+1,Or.inr rfl,odd_prime_power_successor_base lo prime odd above⟩

end CubeCheck
#print axioms CubeCheck.odd_prime_power_predecessor_base
#print axioms CubeCheck.odd_prime_power_successor_base

#print axioms CubeCheck.odd_prime_power_neighbor_count
