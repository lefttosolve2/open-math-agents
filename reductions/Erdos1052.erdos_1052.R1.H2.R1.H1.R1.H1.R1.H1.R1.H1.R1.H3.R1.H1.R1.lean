import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-! At level 20, the divisibility conditions 7, 9, 11, 13 and 15 on the
exponent each force a prime divisor of 2^m+1 whose successor chain consumes
an odd prime twice. The remaining bound only concerns exponents avoiding all five. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
open Finset

private theorem iter_mod (b p k : ℕ) :
    (fun r => r ^ 2 % p)^[k] (b % p) = b ^ (2 ^ k) % p := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

private theorem seed {d p m : ℕ}
    (h : (fun r => r ^ 2 % p)^[20] ((2^d) % p) + 1 = p)
    (hc : Nat.Coprime d (2^20)) (hd : d ∣ m) (hm : m % 2097152 = 1048576) : p ∣ 2^m+1 := by
  rw [iter_mod, ← pow_mul] at h
  have hs : p ∣ 2^(d*2^20)+1 := by
    have eqn := Nat.div_add_mod (2^(d*2^20)) p
    refine ⟨2^(d*2^20)/p+1, ?_⟩
    rw [mul_add, mul_one]
    omega
  let t := m / 2097152
  have ht : m = 2^20 * (2*t+1) := by
    have eqn := Nat.div_add_mod m 2097152
    change m = 1048576 * (2*(m/2097152)+1)
    omega
  rw [ht] at hd
  obtain ⟨k,hk⟩ := hc.dvd_mul_left.mp hd
  have odd : Odd (d*k) := ⟨t,hk.symm⟩
  have expEq : m = (d*2^20)*k := by rw [ht,hk]; ring
  apply hs.trans
  rw [expEq, pow_mul 2 (d*2^20) k]
  simpa only [one_pow] using
    (Nat.odd_mul.mp odd).2.nat_add_dvd_pow_add_pow (2^(d*2^20)) 1

private theorem prime_201704079361 : Nat.Prime 201704079361 := by
  refine lucas_primality 201704079361 (37 : ZMod 201704079361) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 201704079361 - 1 = [2^23, 3^1, 5^1, 7^1, 229^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 229 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
private theorem prime_25127 : Nat.Prime 25127 := by
  refine lucas_primality 25127 (5 : ZMod 25127) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 25127 - 1 = [2^1, 17^1, 739^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 739 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
private theorem prime_126539573 : Nat.Prime 126539573 := by
  refine lucas_primality 126539573 (2 : ZMod 126539573) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 126539573 - 1 = [2^2, 1259^1, 25127^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 1259 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 25127 := (Nat.prime_dvd_prime_iff_eq hq prime_25127).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
private theorem prime_1084521185281 : Nat.Prime 1084521185281 := by
  refine lucas_primality 1084521185281 (11 : ZMod 1084521185281) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 1084521185281 - 1 = [2^23, 3^2, 5^1, 13^2, 17^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
private theorem prime_269783 : Nat.Prime 269783 := by
  refine lucas_primality 269783 (5 : ZMod 269783) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 269783 - 1 = [2^1, 43^1, 3137^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 3137 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
private theorem prime_14655691693 : Nat.Prime 14655691693 := by
  refine lucas_primality 14655691693 (5 : ZMod 14655691693) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 14655691693 - 1 = [2^2, 3^3, 503^1, 269783^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 503 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 269783 := (Nat.prime_dvd_prime_iff_eq hq prime_269783).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
private theorem prime_4361813 : Nat.Prime 4361813 := by
  refine lucas_primality 4361813 (2 : ZMod 4361813) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 4361813 - 1 = [2^2, 7^1, 13^1, 23^1, 521^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 521 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
private theorem prime_1046835121 : Nat.Prime 1046835121 := by
  refine lucas_primality 1046835121 (7 : ZMod 1046835121) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 1046835121 - 1 = [2^4, 3^1, 5^1, 4361813^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 4361813 := (Nat.prime_dvd_prime_iff_eq hq prime_4361813).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
private theorem prime_645922817 : Nat.Prime 645922817 := by
  refine lucas_primality 645922817 (3 : ZMod 645922817) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 645922817 - 1 = [2^23, 7^1, 11^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
private theorem prime_35884601 : Nat.Prime 35884601 := by
  refine lucas_primality 35884601 (3 : ZMod 35884601) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 35884601 - 1 = [2^3, 5^2, 23^1, 29^1, 269^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 29 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 269 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
private theorem prime_153353 : Nat.Prime 153353 := by
  refine lucas_primality 153353 (3 : ZMod 153353) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 153353 - 1 = [2^3, 29^1, 661^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 29 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 661 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
private theorem prime_163577857 : Nat.Prime 163577857 := by
  refine lucas_primality 163577857 (23 : ZMod 163577857) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 163577857 - 1 = [2^22, 3^1, 13^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
private theorem prime_81788929 : Nat.Prime 81788929 := by
  refine lucas_primality 81788929 (7 : ZMod 81788929) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 81788929 - 1 = [2^21, 3^1, 13^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
private theorem prime_174019 : Nat.Prime 174019 := by
  refine lucas_primality 174019 (2 : ZMod 174019) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 174019 - 1 = [2^1, 3^1, 13^1, 23^1, 97^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 97 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
private theorem prime_108905103361 : Nat.Prime 108905103361 := by
  refine lucas_primality 108905103361 (13 : ZMod 108905103361) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 108905103361 - 1 = [2^22, 3^2, 5^1, 577^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have eq : q = 577 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    3 ∣ padicValNat 2 n → n.factorization 3 = 5 → padicValNat 2 n % 2^21 = 2^20 →
    (∀ d ∈ ({7,9,11,13,15} : Finset ℕ), ¬ d ∣ padicValNat 2 n) → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    ¬ 3 ∣ padicValNat 2 n → n.factorization 3 = 5 → padicValNat 2 n % 2^21 = 2^20 →
    (∀ d ∈ ({7,9,11,13,15} : Finset ℕ), ¬ d ∣ padicValNat 2 n) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, fun n h hiff he hm => ?_⟩
  suffices avoid : ∀ d ∈ ({7,9,11,13,15} : Finset ℕ), ¬ d ∣ padicValNat 2 n by
    by_cases h3 : 3 ∣ padicValNat 2 n
    · exact (hA n h hiff h3 he hm avoid).trans (le_max_left _ _)
    · exact (hB n h hiff h3 he hm avoid).trans (le_max_right _ _)
  have hn0 : n ≠ 0 := h.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun htwo =>
      hr3 ((hiff r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr htwo⟩)
    omega
  have three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  obtain ⟨hP, balance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h three (by decide) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at balance
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^5 → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    simpa only [Finset.mem_singleton] using (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
  obtain ⟨S1,S2,S3,_,_,_,_,S8⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.UnitaryFermatLevels.facts hP hK balance
  intro d hd hdiv
  change padicValNat 2 n % 2097152 = 1048576 at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · have member201704079361 := S2 201704079361 prime_201704079361 (by decide) (by decide) (seed (d := 7) (by decide +kernel) (by decide) hdiv hm)
    have member797 := S1 797 (by norm_num) (by decide) (by decide) 201704079361 member201704079361 (by decide)
    have member126539573 := S1 126539573 prime_126539573 (by decide) (by decide) 201704079361 member201704079361 (by decide)
    exact (by decide : 797 ≠ 126539573) (S3 7 (by norm_num) (by decide) (by decide) 797 member797 126539573 member126539573 (by decide) (by decide))
  · have member1084521185281 := S2 1084521185281 prime_1084521185281 (by decide) (by decide) (seed (d := 9) (by decide +kernel) (by decide) hdiv hm)
    have member14655691693 := S1 14655691693 prime_14655691693 (by decide) (by decide) 1084521185281 member1084521185281 (by decide)
    have member1046835121 := S1 1046835121 prime_1046835121 (by decide) (by decide) 14655691693 member14655691693 (by decide)
    have member199 := S1 199 (by norm_num) (by decide) (by decide) 1046835121 member1046835121 (by decide)
    have member37 := S1 37 (by norm_num) (by decide) (by decide) 1084521185281 member1084521185281 (by decide)
    have member19 := S1 19 (by norm_num) (by decide) (by decide) 37 member37 (by decide)
    exact (by decide : 199 ≠ 19) (S3 5 (by norm_num) (by decide) (by decide) 199 member199 19 member19 (by decide) (by decide))
  · have member645922817 := S2 645922817 prime_645922817 (by decide) (by decide) (seed (d := 11) (by decide +kernel) (by decide) hdiv hm)
    have member35884601 := S1 35884601 prime_35884601 (by decide) (by decide) 645922817 member645922817 (by decide)
    have member153353 := S1 153353 prime_153353 (by decide) (by decide) 35884601 member35884601 (by decide)
    exact S8 61 (by norm_num) (by decide) (by decide) (by decide) 153353 member153353 (by decide)
  · have member163577857 := S2 163577857 prime_163577857 (by decide) (by decide) (seed (d := 13) (by decide +kernel) (by decide) hdiv hm)
    have member81788929 := S1 81788929 prime_81788929 (by decide) (by decide) 163577857 member163577857 (by decide)
    have member174019 := S1 174019 prime_174019 (by decide) (by decide) 81788929 member81788929 (by decide)
    exact (by decide : 174019 ≠ 81788929) (S3 5 (by norm_num) (by decide) (by decide) 174019 member174019 81788929 member81788929 (by decide) (by decide))
  · have member108905103361 := S2 108905103361 prime_108905103361 (by decide) (by decide) (seed (d := 15) (by decide +kernel) (by decide) hdiv hm)
    have member257 := S1 257 (by norm_num) (by decide) (by decide) 108905103361 member108905103361 (by decide)
    have member43 := S1 43 (by norm_num) (by decide) (by decide) 257 member257 (by decide)
    exact (by decide : 43 ≠ 108905103361) (S3 11 (by norm_num) (by decide) (by decide) 43 member43 108905103361 member108905103361 (by decide) (by decide))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
