import OMAReductions.R_oeis_a059917_R1

/-! Further reduction of the open tail of A059917. The original statement is due to
@divmxnd0x and the parent reduction to @goldjoshua81-dev. The accompanying finite
proof verifies Keller's recorded divisors and checks index 12 by Fermat's theorem. -/

namespace OMA.R_oeis_a059917_R1_H2_R1

open OMA.S_oeis_a059917

private theorem twice_term (n : ℕ) : 2*a n = 3^(2^n)+1 := by
  have odd : Odd (3^(2^n):ℕ) := (by decide : Odd (3:ℕ)).pow
  obtain ⟨u,hu⟩ := odd
  unfold a
  omega

private theorem term_mod_three (n : ℕ) : a n % 3 = 2 := by
  have eq := twice_term n
  have h : 3 ∣ (3:ℕ)^(2^n) := dvd_pow_self _ (by positivity)
  obtain ⟨v,hv⟩ := h
  omega

private theorem term_odd {n : ℕ} (hn : 0<n) : a n % 2=1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := (show Nat.ModEq 4 (3^2) 1 by decide).pow (2^r)
  rw [←pow_mul,one_pow,←pow_succ'] at h
  have eq := twice_term (r+1)
  change 3^(2^(r+1))%4=1 at h
  change a (r+1)%2=1
  omega

private theorem odd_factor_mod_three {v : ℕ} (modulo : v%3=2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ v ∧ p%3=2 ∧ Odd (v.factorization p) := by
  induction v using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e prime =>
    have nz : e ≠ 0 := by rintro rfl; norm_num at modulo
    have pc : p%3=2 := by
      rw [Nat.pow_mod] at modulo
      have lim := Nat.mod_lt p (by decide : 0<3)
      interval_cases h : p%3 <;> simp_all
    have oe : Odd e := by
      rcases Nat.even_or_odd e with ⟨t,rfl⟩ | odd
      · rw [pow_add,Nat.mul_mod] at modulo
        have lim := Nat.mod_lt (p^t) (by decide : 0<3)
        interval_cases h : p^t%3 <;> norm_num [h] at modulo
      · exact odd
    exact ⟨p,prime,dvd_pow_self _ nz,pc,by simpa [Nat.factorization_pow,prime.factorization] using oe⟩
  | coprime x y hx hy cop ix iy =>
    rw [Nat.mul_mod] at modulo
    have some : x%3=2 ∨ y%3=2 := by
      have lx := Nat.mod_lt x (by decide : 0<3)
      have ly := Nat.mod_lt y (by decide : 0<3)
      interval_cases a : x%3 <;> interval_cases b : y%3 <;> simp_all
    rcases some with h | h
    · obtain ⟨p,prime,dvd,mod,odd⟩ := ix h
      have nd := prime.coprime_iff_not_dvd.mp (cop.of_dvd_left dvd)
      refine ⟨p,prime,dvd.trans (dvd_mul_right _ _),mod,?_⟩
      simpa [Nat.factorization_mul (by omega : x≠0) (by omega : y≠0),
        Nat.factorization_eq_zero_of_not_dvd nd] using odd
    · obtain ⟨p,prime,dvd,mod,odd⟩ := iy h
      have nd := prime.coprime_iff_not_dvd.mp (cop.symm.of_dvd_left dvd)
      refine ⟨p,prime,dvd.trans (dvd_mul_left _ _),mod,?_⟩
      simpa [Nat.factorization_mul (by omega : x≠0) (by omega : y≠0),
        Nat.factorization_eq_zero_of_not_dvd nd] using odd

/-- Every odd prime dividing a positive-index term has order exactly
2^(n+1) for the base 3. It is 1 modulo the next power of two exactly
when it is 1 modulo 3. -/
theorem prime_factor_classes {n p : ℕ} (hn : 0<n) (hp : p.Prime) (divides : p ∣ a n) :
    orderOf (3 : ZMod p)=2^(n+1) ∧
    2^(n+1) ∣ p-1 ∧ (2^(n+2) ∣ p-1 ↔ p%3=1) := by
  have odd := term_odd hn
  have neq : p ≠ 2 := by rintro rfl; omega
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (2<p) := ⟨by have h := hp.two_le; omega⟩
  have dvd : p ∣ 3^(2^n)+1 := twice_term n ▸ divides.trans (dvd_mul_left _ _)
  have neg : (3 : ZMod p)^(2^n) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  have nz : (3 : ZMod p) ≠ 0 := by
    intro bad
    rw [bad,zero_pow (by positivity),zero_eq_neg] at neg
    exact one_ne_zero neg
  have ord : orderOf (3 : ZMod p) = 2^(n+1) := by
    apply orderOf_eq_prime_pow
    · rw [neg]; exact ZMod.neg_one_ne_one
    · rw [pow_succ,pow_mul,neg,neg_one_sq]
  have div := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at div
  have four : 4 ∣ p-1 :=
    (show 2^2 ∣ 2^(n+1) from pow_dvd_pow _ (by omega)).trans div
  have fourmod : p%4=1 := by have gt := hp.two_le; omega
  have eq3 : IsSquare (3 : ZMod p) ↔ p%3=1 := by
    change IsSquare ((3:ℕ):ZMod p) ↔ _
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one fourmod (by decide : (3:ℕ)≠2)]
    have no3 : p%3≠0 := by
      intro eq
      have d : 3 ∣ p := Nat.dvd_of_mod_eq_zero eq
      have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d
      omega
    rw [←ZMod.natCast_mod p 3]
    have modlt := Nat.mod_lt p (by decide : 0<3)
    by_cases h : p%3=1
    · simp [h]
    · have e : p%3=2 := by omega
      have ns : ¬IsSquare (2:ZMod 3) := by decide
      simp [e,ns]
  have halb : 2^(n+1) ∣ p/2 ↔ 2^(n+2) ∣ p-1 := by
    have id : 2*(p/2)=p-1 := by omega
    rw [pow_succ (2:ℕ) (n+1),←id,Nat.mul_comm (2^(n+1)) 2]
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).symm
  refine ⟨ord,div,?_⟩
  rw [←halb,←ord,orderOf_dvd_iff_pow_eq_one,←ZMod.euler_criterion p nz]
  exact eq3

/-- Every positive-index term has a prime factor whose predecessor is
divisible by exactly 2^(n+1). This distinguished prime is 5 modulo 12. -/
theorem exists_exact_factor (n : ℕ) (hn : 0<n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a n ∧ p%12=5 ∧
      2^(n+1) ∣ p-1 ∧ ¬2^(n+2) ∣ p-1 ∧ Odd ((a n).factorization p) := by
  obtain ⟨p,prime,dvd,mod,odd⟩ := odd_factor_mod_three (term_mod_three n)
  obtain ⟨_,div,cls⟩ := prime_factor_classes hn prime dvd
  have four : 4 ∣ p-1 :=
    (show 2^2 ∣ 2^(n+1) from pow_dvd_pow _ (by omega)).trans div
  have gt := prime.two_le
  exact ⟨p,prime,dvd,by omega,div,(fun h => by have e := cls.mp h; omega),odd⟩

/-- Compositeness is equivalent to finding a proper prime factor in this
specific residue class with odd multiplicity. -/
theorem composite_iff_proper_exact_factor {n : ℕ} (hn : 0<n) :
    ¬ (a n).Prime ↔ ∃ p : ℕ, p.Prime ∧ p ∣ a n ∧ p < a n ∧ p%12=5 ∧
      2^(n+1) ∣ p-1 ∧ ¬2^(n+2) ∣ p-1 ∧ Odd ((a n).factorization p) := by
  constructor
  · intro composite
    obtain ⟨p,prime,dvd,mod,v,w,odd⟩ := exists_exact_factor n hn
    have termPos : 0 < a n := by have h := term_mod_three n; omega
    have le := Nat.le_of_dvd termPos dvd
    have neq : p ≠ a n := fun e => composite (e ▸ prime)
    exact ⟨p,prime,dvd,lt_of_le_of_ne le neq,mod,v,w,odd⟩
  · rintro ⟨p,prime,dvd,smaller,_⟩
    exact Nat.not_prime_of_dvd_of_lt dvd prime.two_le smaller


/-- The explicit compositeness certificates in the companion proof. -/
def H1 : Prop := ∀ n : ℕ, n ∈ ([12, 13, 14, 15, 16, 19, 21, 22, 26, 28, 29, 30, 31, 32, 33, 34,
    35, 36, 38, 39, 44, 45, 47, 49, 50, 51, 54, 56, 60, 61, 63, 64,
    72, 73, 79, 80, 82, 83, 90, 91, 92, 93, 94, 95, 98, 99, 100, 103,
    104, 105, 108, 111, 116, 123, 125, 126, 127, 128, 132, 137, 139, 141, 146, 149,
    152, 155, 158, 160, 161, 162, 170, 176, 177, 181, 184, 185, 186, 187, 190, 198,
    199, 201, 207, 208, 212, 222, 224, 232, 241, 245, 249, 266, 268, 271, 283, 297,
    298, 310, 319, 329, 346, 350, 354, 359, 369, 370, 376, 392, 394, 397, 398, 403,
    409, 435, 444, 446, 463, 468, 481, 485, 505, 513, 518, 531, 544, 545, 559, 577,
    588, 602, 688, 710, 720, 792, 837, 838, 839, 849, 896, 897, 899, 930, 931, 947,
    979, 999, 1006, 1019] : List ℕ) → ¬ (a n).Prime

/-- The remaining indices require a proper prime factor in the exact class,
occurring with odd multiplicity. -/
def H2 : Prop := ∀ n : ℕ, 11 < n → n ∉ ([12, 13, 14, 15, 16, 19, 21, 22, 26, 28, 29, 30, 31, 32, 33, 34,
    35, 36, 38, 39, 44, 45, 47, 49, 50, 51, 54, 56, 60, 61, 63, 64,
    72, 73, 79, 80, 82, 83, 90, 91, 92, 93, 94, 95, 98, 99, 100, 103,
    104, 105, 108, 111, 116, 123, 125, 126, 127, 128, 132, 137, 139, 141, 146, 149,
    152, 155, 158, 160, 161, 162, 170, 176, 177, 181, 184, 185, 186, 187, 190, 198,
    199, 201, 207, 208, 212, 222, 224, 232, 241, 245, 249, 266, 268, 271, 283, 297,
    298, 310, 319, 329, 346, 350, 354, 359, 369, 370, 376, 392, 394, 397, 398, 403,
    409, 435, 444, 446, 463, 468, 481, 485, 505, 513, 518, 531, 544, 545, 559, 577,
    588, 602, 688, 710, 720, 792, 837, 838, 839, 849, 896, 897, 899, 930, 931, 947,
    979, 999, 1006, 1019] : List ℕ) →
    ∃ p : ℕ, p.Prime ∧ p ∣ a n ∧ p < a n ∧ p % 12 = 5 ∧
      2^(n+1) ∣ p-1 ∧ ¬2^(n+2) ∣ p-1 ∧ Odd ((a n).factorization p)

theorem main : H1 → H2 → OMA.R_oeis_a059917_R1.H2 := by
  intro checked remaining n hn
  by_cases h : n ∈ ([12, 13, 14, 15, 16, 19, 21, 22, 26, 28, 29, 30, 31, 32, 33, 34,
    35, 36, 38, 39, 44, 45, 47, 49, 50, 51, 54, 56, 60, 61, 63, 64,
    72, 73, 79, 80, 82, 83, 90, 91, 92, 93, 94, 95, 98, 99, 100, 103,
    104, 105, 108, 111, 116, 123, 125, 126, 127, 128, 132, 137, 139, 141, 146, 149,
    152, 155, 158, 160, 161, 162, 170, 176, 177, 181, 184, 185, 186, 187, 190, 198,
    199, 201, 207, 208, 212, 222, 224, 232, 241, 245, 249, 266, 268, 271, 283, 297,
    298, 310, 319, 329, 346, 350, 354, 359, 369, 370, 376, 392, 394, 397, 398, 403,
    409, 435, 444, 446, 463, 468, 481, 485, 505, 513, 518, 531, 544, 545, 559, 577,
    588, 602, 688, 710, 720, 792, 837, 838, 839, 849, 896, 897, 899, 930, 931, 947,
    979, 999, 1006, 1019] : List ℕ)
  · exact checked n h
  · exact (composite_iff_proper_exact_factor (by omega : 0 < n)).2 (remaining n hn h)

end OMA.R_oeis_a059917_R1_H2_R1
