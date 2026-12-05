import OMAReductions.R_OeisA245212_conjecture_R2_H2_R1_H3_R1_H1_R1

/-! Rank three. An odd `m` with exactly three prime factors and `2*φ(m) < m` has prime factors `3`, `5` and `q`
with `q` one of `7`, `11`, `13`: writing the primes as `A+1 < B+1 < C+1`, the inequality
`2*A*B*C < (A+1)*(B+1)*(C+1)` forces `A = 2`, `B = 4`, `C < 15`. For `m = 3^a * 5^b * q^c` all three functions in
the equation are multiplicative, and on a prime power `p^k` they have closed forms:
`(p-1)^2 * ∑ i ≤ k, p^i*(i+1) = p^(k+1)*((p-1)*k+p-2) + 1`, `(p-1) * σ(p^k) + 1 = p^(k+1)`,
`p * (p^k*(k+1)) = p^(k+1)*(k+1)`. Clearing denominators turns `a(m) = σ(m)` into one explicit equation in the
exponents `a`, `b`, `c` for each `q`; these three equations are the leaves. The bound on the number of divisors
`(a+1)*(b+1)*(c+1)` is kept; the bound on `m` itself is dropped. -/
namespace OMA.R_OeisA245212_conjecture_R2_H2_R1_H3_R1_H1_R1_H1_R1
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem clS (u k : ℕ) : (u+1) * ∑ i ∈ range (k+1), (u+2)^i + 1 = (u+2)^(k+1) := by
  induction k with
  | zero => rw [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  | succ k ih => rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]; ring

theorem clW (u k : ℕ) :
    (u+1)^2 * ∑ i ∈ range (k+1), (u+2)^i*(i+1) = (u+2)^(k+1)*((u+1)*k+u) + 1 := by
  induction k with
  | zero => rw [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- The equation for the three prime powers, cleared of denominators. -/
theorem toLeaf (u a b c W1 W2 W3 S1 S2 S3 : ℕ)
    (w1 : 4 * W1 = 3^(a+1)*(2*a+1)+1) (w2 : 16 * W2 = 5^(b+1)*(4*b+3)+1)
    (w3 : (u+1)^2 * W3 = (u+2)^(c+1)*((u+1)*c+u)+1)
    (s1 : 2 * S1 + 1 = 3^(a+1)) (s2 : 4 * S2 + 1 = 5^(b+1)) (s3 : (u+1) * S3 + 1 = (u+2)^(c+1))
    (h : W1*(W2*W3) + S1*(S2*S3) = 2*(3^a*(a+1)*(5^b*(b+1)*((u+2)^c*(c+1))))) :
    15*(u+2)*((3^(a+1)*(2*a+1)+1)*(5^(b+1)*(4*b+3)+1)*((u+2)^(c+1)*((u+1)*c+u)+1)
      + 8*(u+1)*((3^(a+1)-1)*(5^(b+1)-1)*((u+2)^(c+1)-1)))
    = 128*(u+1)^2*(3^(a+1)*5^(b+1)*(u+2)^(c+1)*((a+1)*(b+1)*(c+1))) := by
  rw [← w1, ← w2, ← w3, Nat.sub_eq_of_eq_add s1.symm, Nat.sub_eq_of_eq_add s2.symm,
    Nat.sub_eq_of_eq_add s3.symm]
  calc 15*(u+2)*(4*W1*(16*W2)*((u+1)^2*W3) + 8*(u+1)*(2*S1*(4*S2)*((u+1)*S3)))
      = 960*(u+2)*(u+1)^2*(W1*(W2*W3) + S1*(S2*S3)) := by ring
    _ = 960*(u+2)*(u+1)^2*(2*(3^a*(a+1)*(5^b*(b+1)*((u+2)^c*(c+1))))) := by rw [h]
    _ = 128*(u+1)^2*(3^(a+1)*5^(b+1)*(u+2)^(c+1)*((a+1)*(b+1)*(c+1))) := by ring

theorem evN (p k : ℕ) (hp : p.Prime) :
    (ArithmeticFunction.id.pmul (σ 0)) (p^k) = p^k*(k+1) := by
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.id_apply, sigma_zero_apply_prime_pow hp]

theorem evW (p k : ℕ) (hp : p.Prime) :
    ((ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta) (p^k)
      = ∑ i ∈ range (k+1), p^i*(i+1) := by
  rw [OMA.R_OeisA245212_conjecture_R2_H2_R1_H3_R1_H1_R1.Wev, Nat.sum_divisors_prime_pow hp]
  exact Finset.sum_congr rfl fun i _ => by rw [sigma_zero_apply_prime_pow hp]

/-- A multiplicative function on a number whose primes are `3`, `5` and `u+2`. -/
theorem mprodN (f : ArithmeticFunction ℕ) (hf : f.IsMultiplicative) (m u : ℕ) (hm : m ≠ 0)
    (hS : m.primeFactors = {3, 5, u+2}) (hu : 3 < u) :
    f m = f (3^(m.factorization 3)) * (f (5^(m.factorization 5))
      * f ((u+2)^(m.factorization (u+2)))) := by
  have n1 : 3 ∉ ({5, u+2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have n2 : 5 ∉ ({u+2} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  rw [hf.multiplicative_factorization f hm, Nat.prod_factorization_eq_prod_primeFactors, hS,
    Finset.prod_insert n1, Finset.prod_insert n2, Finset.prod_singleton]

/-- A solution with primes `3`, `5`, `u+2` gives a solution of the explicit equation in the exponents. -/
theorem leafeq (m u : ℕ) (hq : (u+2).Prime) (hu : 3 < u) (hS : m.primeFactors = {3, 5, u+2})
    (heq : OeisA245212.a m = (σ 1 m : ℤ)) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ m.divisors.card = (a+1)*(b+1)*(c+1) ∧
      15*(u+2)*((3^(a+1)*(2*a+1)+1)*(5^(b+1)*(4*b+3)+1)*((u+2)^(c+1)*((u+1)*c+u)+1)
        + 8*(u+1)*((3^(a+1)-1)*(5^(b+1)-1)*((u+2)^(c+1)-1)))
      = 128*(u+1)^2*(3^(a+1)*5^(b+1)*(u+2)^(c+1)*((a+1)*(b+1)*(c+1))) := by
  have m3 : 3 ∈ m.primeFactors := by rw [hS]; simp
  have m5 : 5 ∈ m.primeFactors := by rw [hS]; simp
  have mq : u+2 ∈ m.primeFactors := by rw [hS]; simp
  have hm : m ≠ 0 := (Nat.mem_primeFactors.mp m3).2.2
  have key := OMA.R_OeisA245212_conjecture_R2_H2_R1_H3_R1.a_eq m hm
  rw [heq] at key
  have keyN : ((ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta) m + σ 1 m
      = 2 * ((ArithmeticFunction.id.pmul (σ 0)) m) := by
    rw [OMA.R_OeisA245212_conjecture_R2_H2_R1_H3_R1_H1_R1.Wev, ArithmeticFunction.pmul_apply,
      ArithmeticFunction.id_apply]
    have h : ((∑ d ∈ m.divisors, d * σ 0 d : ℕ) : ℤ) + (σ 1 m : ℤ)
        = 2 * ((m:ℤ) * (σ 0 m : ℤ)) := by linarith
    exact_mod_cast h
  rw [mprodN _ OMA.R_OeisA245212_conjecture_R2_H2_R1_H3_R1_H1_R1.Wmult m u hm hS hu,
    mprodN (σ 1) isMultiplicative_sigma m u hm hS hu,
    mprodN (ArithmeticFunction.id.pmul (σ 0)) (isMultiplicative_id.pmul isMultiplicative_sigma)
      m u hm hS hu,
    evW 3 _ Nat.prime_three, evW 5 _ Nat.prime_five, evW _ _ hq,
    sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow Nat.prime_five,
    sigma_one_apply_prime_pow hq,
    evN 3 _ Nat.prime_three, evN 5 _ Nat.prime_five, evN _ _ hq] at keyN
  refine ⟨m.factorization 3, m.factorization 5, m.factorization (u+2),
    Nat.prime_three.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors m3),
    Nat.prime_five.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors m5),
    hq.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors mq), ?_, ?_⟩
  · rw [← sigma_zero_apply, mprodN (σ 0) isMultiplicative_sigma m u hm hS hu,
      sigma_zero_apply_prime_pow Nat.prime_three, sigma_zero_apply_prime_pow Nat.prime_five,
      sigma_zero_apply_prime_pow hq, mul_assoc]
  · exact toLeaf u _ _ _ _ _ _ _ _ _ (clW 1 _) (clW 3 _) (clW u _) (clS 1 _) (clS 3 _)
      (clS u _) keyN

/-- From `2*φ(m) < m` to the product over the primes of `m`. -/
theorem ratio3 (m : ℕ) (h : 2 * m.totient < m) :
    2 * ∏ p ∈ m.primeFactors, (p-1) < ∏ p ∈ m.primeFactors, p := by
  have key := Nat.totient_mul_prod_primeFactors m
  by_contra hc
  push_neg at hc
  have h1 : m.totient * ∏ p ∈ m.primeFactors, p
      ≤ m.totient * (2 * ∏ p ∈ m.primeFactors, (p-1)) := Nat.mul_le_mul_left _ hc
  have hpos : 0 < ∏ p ∈ m.primeFactors, (p-1) :=
    Finset.prod_pos fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
  have h3 := Nat.mul_lt_mul_of_pos_right h hpos
  linarith

theorem sorted3 (x y z : ℕ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ ({x, y, z} : Finset ℕ) = {a, b, c} := by
  rcases Nat.lt_or_gt_of_ne hxy with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hyz with h3 | h3
  all_goals first
    | exact ⟨x, y, z, by omega, by omega, rfl⟩
    | exact ⟨x, z, y, by omega, by omega,
        by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    | exact ⟨y, x, z, by omega, by omega,
        by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    | exact ⟨y, z, x, by omega, by omega,
        by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    | exact ⟨z, x, y, by omega, by omega,
        by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    | exact ⟨z, y, x, by omega, by omega,
        by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩

/-- Three even numbers `2 ≤ A < B < C` with `2*A*B*C < (A+1)*(B+1)*(C+1)`. -/
theorem cls (A B C : ℕ) (hA : 2 ≤ A) (hAB : A < B) (hBC : B < C)
    (eA : A % 2 = 0) (eB : B % 2 = 0) (eC : C % 2 = 0)
    (h : 2*(A*(B*C)) < (A+1)*((B+1)*(C+1))) : A = 2 ∧ B = 4 ∧ C < 15 := by
  have h2 : A = 2 := by
    by_contra hne
    obtain ⟨i, rfl⟩ : ∃ i, A = 4 + i := ⟨A - 4, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, B = 6 + j := ⟨B - 6, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, C = 8 + k := ⟨C - 8, by omega⟩
    nlinarith [Nat.zero_le (i*j), Nat.zero_le (i*k), Nat.zero_le (j*k), Nat.zero_le (i*j*k)]
  subst h2
  have h4 : B = 4 := by
    by_contra hne
    obtain ⟨j, rfl⟩ : ∃ j, B = 6 + j := ⟨B - 6, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, C = 8 + k := ⟨C - 8, by omega⟩
    nlinarith [Nat.zero_le (j*k)]
  subst h4
  exact ⟨rfl, rfl, by omega⟩

/-- The primes of an odd `m` of rank three with `2*φ(m) < m` are `3`, `5` and one of `7`, `11`, `13`. -/
theorem primes3 (m : ℕ) (odd : Odd m) (phi : 2 * m.totient < m)
    (rank : m.primeFactors.card = 3) :
    m.primeFactors = {3, 5, 7} ∨ m.primeFactors = {3, 5, 11} ∨ m.primeFactors = {3, 5, 13} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Finset.card_eq_three.mp rank
  obtain ⟨a, b, c, hab, hbc, hS2⟩ := sorted3 x y z hxy hxz hyz
  rw [hS2] at hS
  have hr := ratio3 m phi
  have n1 : a ∉ ({b, c} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have n2 : b ∉ ({c} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  simp only [hS, Finset.prod_insert n1, Finset.prod_insert n2, Finset.prod_singleton] at hr
  have mem : ∀ p ∈ m.primeFactors, p.Prime ∧ p % 2 = 1 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp,
      Nat.odd_iff.mp (odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))⟩
  rw [hS] at mem
  obtain ⟨pa, oa⟩ := mem a (by simp)
  obtain ⟨pb, ob⟩ := mem b (by simp)
  obtain ⟨pc, oc⟩ := mem c (by simp)
  have a2 := pa.two_le
  obtain ⟨A, rfl⟩ : ∃ A, a = A + 1 := ⟨a - 1, by omega⟩
  obtain ⟨B, rfl⟩ : ∃ B, b = B + 1 := ⟨b - 1, by omega⟩
  obtain ⟨C, rfl⟩ : ∃ C, c = C + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hr
  obtain ⟨rfl, rfl, hC⟩ := cls A B C (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hr
  have hc : C = 6 ∨ C = 8 ∨ C = 10 ∨ C = 12 ∨ C = 14 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · left; exact hS
  · exact absurd pc (by norm_num)
  · right; left; exact hS
  · right; right; exact hS
  · exact absurd pc (by norm_num)

/-- Exponent equation for `m = 3^a * 5^b * 7^c`, with the same bound on the number of divisors as before. -/
def H1 : Prop :=
  let cost := Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>1)
    (fun _ f u=>2*(u+1)*f (2*(u+1)^2))
  let fixed := Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>1) (fun i f x=>
    let u:=f x; let b:=2*u*x*2^i+2
    2*u+(x^(i+1)*(b^2)^(i+1))*cost (i+1) (x*(b*(x*b)+1)^(i+1)))
  let envelope (j x : ℕ) := ∑i∈range (j+1),fixed i x
  let poly (j x : ℕ) := let u:=2*envelope j x; 2*u+2*u*(2*envelope j (x+2*u))
  let cut (j D : ℕ) := let a:=poly j 1+1; let d:=poly j 2
                         a*(16*(d*D+1)^2+2*(a*D)+6)^d
  let length (r : ℕ) :=
    let j:=(3*r+4)^(2*r+1)
    let e:=(r+2)*j+r
    let h:=12*e+4
    let s:=128+2*r*2^r+(2^(16*(e+2)^2+8)+(16*128^e)^2)+2+16*(h*j+2)^2
    s+cut (r+1) (2*e+1+h*j*r)+(s+2^270+16*140^2)+cut (r+1) (1+h*j*r)
  let w : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta
  let budget (A r : ℕ) := Nat.rec 1 (fun i z=>max (2*z) ((2+2*A*2^i*z)^(i+1))) r
  let threshold (A S r : ℕ) := budget A r*(2*A*r*2^r+2*S)
  let step (h r : ℕ) :=
    let A:=w h; let H:=2*(h*σ 0 h); let e:=threshold A (σ 1 h) r
    h*(max (e+1) (r*H*(σ 1 h+1)/(H-A))+1)^e
  let two (B : ℕ) :=
    let C:=2*B^3+1; let P:=2*C*(C+4)
    let scalar:=16*(C+C+1)
    let Z:=P^4+scalar+C+2*C*P+2
    let expo:=4*C*Z+2*(C+C*Z^2)
    let scale:=max scalar ((2*(4*C+C))^2)
    let multiplier:=2*P*(C+C)*(C*P+1)
    let loose:=2*C+4*C*P+max 784 (64*(scale*multiplier^6))
    4*(B*max 1 (max (Z^expo) (P^loose)))^7
  let next (B r : ℕ) :=
    let C:=2*B^3+1
    let e:=threshold C C r
    B*(max (e+1) (r*C*(C+1))+1)^e
  let small := ∑k∈range 256,
    (two (2^k) + 4*((range (step (2^k) 3+1)).sup (fun h=>step h 2))^7 +
      two (next (next (2^k) 4) 3))
  ∀ a b c:ℕ, 0<a → 0<b → 0<c → (a+1)*(b+1)*(c+1) ≤ (length 3)^3+small →
    105*((3^(a+1)*(2*a+1)+1)*(5^(b+1)*(4*b+3)+1)*(7^(c+1)*(6*c+5)+1)
      +48*((3^(a+1)-1)*(5^(b+1)-1)*(7^(c+1)-1)))
    ≠ 4608*(3^(a+1)*5^(b+1)*7^(c+1)*((a+1)*(b+1)*(c+1)))

/-- Exponent equation for `m = 3^a * 5^b * 11^c`, with the same bound on the number of divisors as before. -/
def H2 : Prop :=
  let cost := Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>1)
    (fun _ f u=>2*(u+1)*f (2*(u+1)^2))
  let fixed := Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>1) (fun i f x=>
    let u:=f x; let b:=2*u*x*2^i+2
    2*u+(x^(i+1)*(b^2)^(i+1))*cost (i+1) (x*(b*(x*b)+1)^(i+1)))
  let envelope (j x : ℕ) := ∑i∈range (j+1),fixed i x
  let poly (j x : ℕ) := let u:=2*envelope j x; 2*u+2*u*(2*envelope j (x+2*u))
  let cut (j D : ℕ) := let a:=poly j 1+1; let d:=poly j 2
                         a*(16*(d*D+1)^2+2*(a*D)+6)^d
  let length (r : ℕ) :=
    let j:=(3*r+4)^(2*r+1)
    let e:=(r+2)*j+r
    let h:=12*e+4
    let s:=128+2*r*2^r+(2^(16*(e+2)^2+8)+(16*128^e)^2)+2+16*(h*j+2)^2
    s+cut (r+1) (2*e+1+h*j*r)+(s+2^270+16*140^2)+cut (r+1) (1+h*j*r)
  let w : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta
  let budget (A r : ℕ) := Nat.rec 1 (fun i z=>max (2*z) ((2+2*A*2^i*z)^(i+1))) r
  let threshold (A S r : ℕ) := budget A r*(2*A*r*2^r+2*S)
  let step (h r : ℕ) :=
    let A:=w h; let H:=2*(h*σ 0 h); let e:=threshold A (σ 1 h) r
    h*(max (e+1) (r*H*(σ 1 h+1)/(H-A))+1)^e
  let two (B : ℕ) :=
    let C:=2*B^3+1; let P:=2*C*(C+4)
    let scalar:=16*(C+C+1)
    let Z:=P^4+scalar+C+2*C*P+2
    let expo:=4*C*Z+2*(C+C*Z^2)
    let scale:=max scalar ((2*(4*C+C))^2)
    let multiplier:=2*P*(C+C)*(C*P+1)
    let loose:=2*C+4*C*P+max 784 (64*(scale*multiplier^6))
    4*(B*max 1 (max (Z^expo) (P^loose)))^7
  let next (B r : ℕ) :=
    let C:=2*B^3+1
    let e:=threshold C C r
    B*(max (e+1) (r*C*(C+1))+1)^e
  let small := ∑k∈range 256,
    (two (2^k) + 4*((range (step (2^k) 3+1)).sup (fun h=>step h 2))^7 +
      two (next (next (2^k) 4) 3))
  ∀ a b c:ℕ, 0<a → 0<b → 0<c → (a+1)*(b+1)*(c+1) ≤ (length 3)^3+small →
    165*((3^(a+1)*(2*a+1)+1)*(5^(b+1)*(4*b+3)+1)*(11^(c+1)*(10*c+9)+1)
      +80*((3^(a+1)-1)*(5^(b+1)-1)*(11^(c+1)-1)))
    ≠ 12800*(3^(a+1)*5^(b+1)*11^(c+1)*((a+1)*(b+1)*(c+1)))

/-- Exponent equation for `m = 3^a * 5^b * 13^c`, with the same bound on the number of divisors as before. -/
def H3 : Prop :=
  let cost := Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>1)
    (fun _ f u=>2*(u+1)*f (2*(u+1)^2))
  let fixed := Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>1) (fun i f x=>
    let u:=f x; let b:=2*u*x*2^i+2
    2*u+(x^(i+1)*(b^2)^(i+1))*cost (i+1) (x*(b*(x*b)+1)^(i+1)))
  let envelope (j x : ℕ) := ∑i∈range (j+1),fixed i x
  let poly (j x : ℕ) := let u:=2*envelope j x; 2*u+2*u*(2*envelope j (x+2*u))
  let cut (j D : ℕ) := let a:=poly j 1+1; let d:=poly j 2
                         a*(16*(d*D+1)^2+2*(a*D)+6)^d
  let length (r : ℕ) :=
    let j:=(3*r+4)^(2*r+1)
    let e:=(r+2)*j+r
    let h:=12*e+4
    let s:=128+2*r*2^r+(2^(16*(e+2)^2+8)+(16*128^e)^2)+2+16*(h*j+2)^2
    s+cut (r+1) (2*e+1+h*j*r)+(s+2^270+16*140^2)+cut (r+1) (1+h*j*r)
  let w : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta
  let budget (A r : ℕ) := Nat.rec 1 (fun i z=>max (2*z) ((2+2*A*2^i*z)^(i+1))) r
  let threshold (A S r : ℕ) := budget A r*(2*A*r*2^r+2*S)
  let step (h r : ℕ) :=
    let A:=w h; let H:=2*(h*σ 0 h); let e:=threshold A (σ 1 h) r
    h*(max (e+1) (r*H*(σ 1 h+1)/(H-A))+1)^e
  let two (B : ℕ) :=
    let C:=2*B^3+1; let P:=2*C*(C+4)
    let scalar:=16*(C+C+1)
    let Z:=P^4+scalar+C+2*C*P+2
    let expo:=4*C*Z+2*(C+C*Z^2)
    let scale:=max scalar ((2*(4*C+C))^2)
    let multiplier:=2*P*(C+C)*(C*P+1)
    let loose:=2*C+4*C*P+max 784 (64*(scale*multiplier^6))
    4*(B*max 1 (max (Z^expo) (P^loose)))^7
  let next (B r : ℕ) :=
    let C:=2*B^3+1
    let e:=threshold C C r
    B*(max (e+1) (r*C*(C+1))+1)^e
  let small := ∑k∈range 256,
    (two (2^k) + 4*((range (step (2^k) 3+1)).sup (fun h=>step h 2))^7 +
      two (next (next (2^k) 4) 3))
  ∀ a b c:ℕ, 0<a → 0<b → 0<c → (a+1)*(b+1)*(c+1) ≤ (length 3)^3+small →
    195*((3^(a+1)*(2*a+1)+1)*(5^(b+1)*(4*b+3)+1)*(13^(c+1)*(12*c+11)+1)
      +96*((3^(a+1)-1)*(5^(b+1)-1)*(13^(c+1)-1)))
    ≠ 18432*(3^(a+1)*5^(b+1)*13^(c+1)*((a+1)*(b+1)*(c+1)))

theorem main : H1 → H2 → H3 → OMA.R_OeisA245212_conjecture_R2_H2_R1_H3_R1_H1_R1.H1 := by
  intro h7 h11 h13 t ht m hm odd phi rank count heq
  rcases primes3 m odd phi rank with hS | hS | hS
  · obtain ⟨a, b, c, ha, hb, hc, hd, he⟩ := leafeq m 5 (by norm_num) (by norm_num) hS heq
    exact h7 a b c ha hb hc ((hd.symm.trans count).le.trans ht) he
  · obtain ⟨a, b, c, ha, hb, hc, hd, he⟩ := leafeq m 9 (by norm_num) (by norm_num) hS heq
    exact h11 a b c ha hb hc ((hd.symm.trans count).le.trans ht) he
  · obtain ⟨a, b, c, ha, hb, hc, hd, he⟩ := leafeq m 11 (by norm_num) (by norm_num) hS heq
    exact h13 a b c ha hb hc ((hd.symm.trans count).le.trans ht) he

end OMA.R_OeisA245212_conjecture_R2_H2_R1_H3_R1_H1_R1_H1_R1
