import OMAReductions.R_oeis_a388012_R3

-- Credit: @magnusbjorklof

open ArithmeticFunction Finset
namespace AbundancyCertificates

-- Divisor injection from @DevinWatson, PR #112765, adapted to a divisibility hypothesis.
-- Source: https://github.com/DevinWatson/open-math-agents/blob/c09e1189c1eee73803d8be653f2f285897245e71/reductions/oeis-a388012.R1.lean
private theorem monotone_bound {D n : ℕ} (dv : D ∣ n) (hn : 0<n) :
    sigma 1 D*n ≤ sigma 1 n*D := by
  obtain ⟨c,rfl⟩ := dv
  have pos := Nat.pos_of_mul_pos_left hn
  have left : sigma 1 D*c ≤ sigma 1 (D*c) := by
    rw [sigma_one_apply,sigma_one_apply,sum_mul]
    rw [← sum_image (f := fun x => x) (g := fun j : ℕ => j*c)
      (by intro a _ b _ eq; exact Nat.eq_of_mul_eq_mul_right pos eq)]
    apply sum_le_sum_of_subset
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors he) c,hn.ne'⟩
  nlinarith only [Nat.mul_le_mul_right D left]

private theorem forced {s d q : ℕ} (s3 : 3 ∣ s) (hs : s≠0)
    (eq : 3*sigma 1 (s^2)=5*s^2) (qp : q.Prime) (big : 5<q)
    (per : (3:ZMod q)^d=1) (div : d ∣ 2*s.factorization 3+1) : q ∣ s := by
  let : Fact q.Prime := ⟨qp⟩
  let n := 2*s.factorization 3+1
  obtain ⟨t,ht⟩ := div
  have po : (3:ZMod q)^n=1 := by dsimp [n]; rw [ht,pow_mul,per,one_pow]
  have gm := geom_sum_mul (3:ZMod q) n
  rw [po,sub_self] at gm
  have ne : (3:ZMod q)-1 ≠ 0 := by
    have nd := Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<q)
    have two := mt (ZMod.natCast_eq_zero_iff 2 q).mp nd
    convert two using 1; norm_num
  have z := (mul_eq_zero.mp gm).resolve_right ne
  have qg : q ∣ ∑ i ∈ range n, 3^i := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sum]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using z
  have comp : (∑ i ∈ range n, 3^i) ∣ sigma 1 (s^2) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hs)]
    simp only [Nat.primeFactors_pow s (by decide : (2:ℕ)≠0),Nat.factorization_pow,
      Finsupp.smul_apply,nsmul_eq_mul,mul_one]
    exact dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,s3,hs⟩)
  have rhs : q ∣ 5*s^2 := eq ▸ dvd_mul_of_dvd_right (qg.trans comp) 3
  exact qp.dvd_of_dvd_pow ((qp.dvd_mul.mp rhs).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) big))

private def exponent (q : ℕ) := if q=3 then 8 else 2

private theorem certificate {s d : ℕ} (s3 : 3 ∣ s) (hs : s≠0)
    (eq : 3*sigma 1 (s^2)=5*s^2) (T : Finset ℕ) (large : 9 ≤ d)
    (pr : ∀ q ∈ T, q.Prime ∧ (q=3 ∨ (5<q ∧ (3:ZMod q)^d=1)))
    (ab : 5*(∏ q ∈ T, q^exponent q) <
      3*(∏ q ∈ T, ∑ i ∈ range (exponent q+1), q^i)) :
    ¬ d ∣ 2*s.factorization 3+1 := by
  intro dv
  let f (q : ℕ) := q^exponent q
  have pair : ∀ x ∈ T, ∀ y ∈ T, x≠y → (f x).Coprime (f y) := fun x hx y hy ne =>
    Nat.coprime_pow_primes _ _ (pr x hx).1 (pr y hy).1 ne
  have each (q : ℕ) (hq : q ∈ T) : f q ∣ s^2 := by
    rcases (pr q hq).2 with rfl | ⟨big,per⟩
    · have lo := Nat.le_of_dvd (by omega) dv
      have sub := (Nat.prime_three.pow_dvd_iff_le_factorization hs).mpr
        (by omega : 4 ≤ s.factorization 3)
      change 3^8 ∣ s^2
      simpa only [← pow_mul] using pow_dvd_pow_of_dvd sub 2
    · have hit := forced s3 hs eq (pr q hq).1 big per dv
      simpa only [f,exponent,if_neg (by omega : q≠3)] using pow_dvd_pow_of_dvd hit 2
  have whole : (∏ q ∈ T, f q) ∣ s^2 := by
    apply Finset.prod_dvd_of_isRelPrime
    · exact fun x hx y hy ne => Nat.coprime_iff_isRelPrime.mp (pair x hx y hy ne)
    · exact each
  have left := monotone_bound whole (pow_pos (Nat.pos_of_ne_zero hs) 2)
  have formula : sigma 1 (∏ q ∈ T, f q) = ∏ q ∈ T, ∑ i ∈ range (exponent q+1), q^i := by
    rw [ArithmeticFunction.IsMultiplicative.map_prod f isMultiplicative_sigma T pair]
    exact prod_congr rfl fun q hq => sigma_one_apply_prime_pow (pr q hq).1
  rw [← formula] at ab
  change 5*(∏ q ∈ T, f q) < 3*sigma 1 (∏ q ∈ T, f q) at ab
  nlinarith only [Nat.mul_lt_mul_of_pos_right ab (pow_pos (Nat.pos_of_ne_zero hs) 2),
    Nat.mul_le_mul_left 3 left,congrArg (· * (∏ q ∈ T, f q)) eq]

private def period : ℕ → ℕ
  | 11 => 5
  | 13 => 3
  | 23 => 11
  | 47 => 23
  | 59 => 29
  | 71 => 35
  | 83 => 41
  | 107 => 53
  | 109 => 27
  | 131 => 65
  | 167 => 83
  | 179 => 89
  | 191 => 95
  | 227 => 113
  | 229 => 57
  | 251 => 125
  | 263 => 131
  | 277 => 69
  | 311 => 155
  | 313 => 39
  | 347 => 173
  | 431 => 43
  | 433 => 27
  | 683 => 31
  | 709 => 177
  | 733 => 183
  | 757 => 9
  | 1091 => 109
  | 1093 => 7
  | 1213 => 303
  | 1223 => 47
  | 1237 => 309
  | 1583 => 113
  | 1597 => 19
  | _ => 1

private def rows : List (ℕ × Finset ℕ) := [
  (15, {3, 11, 13}),
  (33, {3, 13, 23}),
  (35, {3, 11, 71}),
  (55, {3, 11, 23}),
  (115, {3, 11, 47}),
  (145, {3, 11, 59}),
  (205, {3, 11, 83}),
  (207, {3, 13, 47, 277, 757}),
  (483, {3, 13, 47, 277, 1093}),
  (783, {3, 13, 59, 109}),
  (897, {3, 13, 47, 277, 313}),
  (1235, {3, 11, 131, 191}),
  (1311, {3, 13, 47, 229}),
  (1625, {3, 11, 131, 251}),
  (2001, {3, 13, 47, 59}),
  (2015, {3, 11, 131, 311}),
  (2139, {3, 13, 47, 277, 683}),
  (2829, {3, 13, 47, 83}),
  (2967, {3, 13, 47, 277, 431}),
  (3243, {3, 13, 47, 277, 1223}),
  (3445, {3, 11, 107, 131}),
  (3567, {3, 13, 59, 83}),
  (3657, {3, 13, 47, 107}),
  (4071, {3, 13, 47, 277, 709}),
  (4209, {3, 13, 47, 277, 733}),
  (4611, {3, 13, 59, 107}),
  (5035, {3, 11, 107, 191}),
  (5395, {3, 11, 131, 167}),
  (5727, {3, 13, 47, 167}),
  (5785, {3, 11, 131, 179}),
  (6141, {3, 13, 47, 179}),
  (6625, {3, 11, 107, 251}),
  (6969, {3, 13, 47, 277, 1213}),
  (7107, {3, 13, 47, 277, 1237}),
  (7345, {3, 11, 131, 227}),
  (7521, {3, 13, 47, 277, 1091}),
  (7749, {3, 13, 83, 109, 433, 757, 1093}),
  (7797, {3, 13, 47, 227}),
  (7885, {3, 11, 167, 191}),
  (8215, {3, 11, 107, 311}),
  (8455, {3, 11, 179, 191, 1597}),
  (8515, {3, 11, 131, 263}),
  (9039, {3, 13, 47, 263, 277}),
  (10735, {3, 11, 191, 227, 1583, 1597}),
  (11395, {3, 11, 107, 431}),
  (11937, {3, 13, 47, 277, 347})]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem checks : ∀ row ∈ rows,
    9 ≤ row.1 ∧ (∀ q ∈ row.2, q.Prime ∧ (q=3 ∨ (5<q ∧ period q ∣ row.1 ∧ (3:ZMod q)^(period q)=1))) ∧
    5*(∏ q ∈ row.2, q^exponent q) <
      3*(∏ q ∈ row.2, ∑ i ∈ range (exponent q+1), q^i) := by decide

theorem exclusions {s : ℕ} (s3 : 3 ∣ s) (hs : s≠0) (eq : 3*sigma 1 (s^2)=5*s^2) :
    ∀ d ∈ ([15, 33, 35, 55, 115, 145, 205, 207, 483, 783, 897, 1235, 1311, 1625, 2001, 2015, 2139, 2829, 2967, 3243, 3445, 3567, 3657, 4071, 4209, 4611, 5035, 5395, 5727, 5785, 6141, 6625, 6969, 7107, 7345, 7521, 7749, 7797, 7885, 8215, 8455, 8515, 9039, 10735, 11395, 11937] : List ℕ), ¬ d ∣ 2*s.factorization 3+1 := by
  intro d hd
  have member : d ∈ rows.map Prod.fst := hd
  obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp member
  obtain ⟨a,b,c⟩ := checks row hrow
  apply certificate s3 hs eq row.2 a _ c
  intro q hq
  obtain ⟨prime,other⟩ := b q hq
  refine ⟨prime,other.imp_right ?_⟩
  rintro ⟨big,⟨u,hu⟩,per⟩
  exact ⟨big,by rw [hu,pow_mul,per,one_pow]⟩

end AbundancyCertificates

theorem OMA.solution : OMA.R_oeis_a388012_R3.H2 := by
  intro s s3 nz eq
  exact AbundancyCertificates.exclusions s3 nz eq
