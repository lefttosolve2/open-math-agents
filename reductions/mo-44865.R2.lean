import OMAStatements.S_mo_44865
import Mathlib.NumberTheory.Chebyshev

/-!
A divisor-product record cannot have primes q < r with v_r(n) at least v_q(n)+2.
Moving one copy of r to q gives a competitor with more divisors. A least-common-multiple
bound, mandatory prime factors, and eight explicit comparisons eliminate every such inversion.
The two remaining cases distinguish monotone exponents from inversions of exactly one.
-/

namespace OMA.R_mo_44865_R2

open OMA.S_mo_44865

def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  (∀ q r : ℕ, q.Prime → r.Prime → q < r → n.factorization r ≤ n.factorization q) →
  IsFullyComposite n → IsLargelyComposite n

def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
  (∀ q r : ℕ, q.Prime → r.Prime → q < r → n.factorization r ≤ n.factorization q + 1) →
  (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ n.factorization r = n.factorization q + 1) →
  IsFullyComposite n → IsLargelyComposite n

section Assembly

-- uses note #580064
theorem divisorProductSquared (n : ℕ) : p n ^ 2 = n ^ d n := by
  unfold p d
  calc
    (∏ j ∈ n.divisors, j) ^ 2 =
        (∏ j ∈ n.divisors, j) * (∏ j ∈ n.divisors, n / j) := by
          rw [pow_two]
          exact congrArg ((∏ j ∈ n.divisors, j) * ·) (Nat.prod_div_divisors n id).symm
    _ = ∏ j ∈ n.divisors, j * (n / j) := Finset.prod_mul_distrib.symm
    _ = ∏ _j ∈ n.divisors, n := by
          apply Finset.prod_congr rfl
          intro j hj
          exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hj)
    _ = n ^ n.divisors.card := by simp

theorem countRecordGivesProductRecord {n : ℕ} (hn : 1 ≤ n)
    (h : IsLargelyComposite n) : IsFullyComposite n := by
  intro m hm hmn
  have hs : p m ^ 2 ≤ p n ^ 2 := by
    rw [divisorProductSquared, divisorProductSquared]
    exact (Nat.pow_le_pow_left hmn.le (d m)).trans
      (Nat.pow_le_pow_right hn (h m hm hmn))
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hs

theorem multipleNear {m n : ℕ} (hm : 0 < m) (hmn : m < n) (h : ¬ m ∣ n) :
    ∃ t, m ∣ t ∧ 0 < t ∧ t < n ∧ n < 2 * t := by
  let t := m * (n / m)
  have hq : 1 ≤ n / m := Nat.div_pos hmn.le hm
  have hmt : m ≤ t := by simpa [t] using Nat.mul_le_mul_left m hq
  have hsum : n % m + t = n := Nat.mod_add_div n m
  have hrem := Nat.mod_lt n hm
  have hne : n % m ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
  exact ⟨t, ⟨n / m, rfl⟩, by omega, by omega, by omega⟩

theorem productRecordGap {m n e : ℕ} (hn : IsFullyComposite n)
    (hm : 0 < m) (hmn : m < n) (hlo : d n < e) (hhi : e ≤ d m) :
    n ^ (e - d n) < 2 ^ e := by
  have hnd : ¬ m ∣ n := by
    intro h
    have hd : d m ≤ d n := Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) h)
    omega
  obtain ⟨t, hmt, ht, htn, hhalf⟩ := multipleNear hm hmn hnd
  have hcount : d m ≤ d t := Finset.card_le_card (Nat.divisors_subset_of_dvd ht.ne' hmt)
  have hpow : t ^ e ≤ n ^ d n := calc
    t ^ e ≤ t ^ d t := Nat.pow_le_pow_right ht (hhi.trans hcount)
    _ = p t ^ 2 := (divisorProductSquared t).symm
    _ ≤ p n ^ 2 := Nat.pow_le_pow_left (hn t ht htn) 2
    _ = n ^ d n := divisorProductSquared n
  have hcmp : n ^ (e - d n) * n ^ d n < 2 ^ e * n ^ d n := calc
    n ^ (e - d n) * n ^ d n = n ^ e := by rw [← pow_add, Nat.sub_add_cancel hlo.le]
    _ < (2 * t) ^ e := Nat.pow_lt_pow_left hhalf (by omega)
    _ = 2 ^ e * t ^ e := mul_pow _ _ _
    _ ≤ 2 ^ e * n ^ d n := Nat.mul_le_mul_left _ hpow
  exact Nat.lt_of_mul_lt_mul_right hcmp

-- uses note #580352
theorem divisorCountRatio {m n k : ℕ} (hsize : 2 ^ k ≤ n)
    (hn : IsFullyComposite n) (hm : 0 < m) (hmn : m < n) (hd : d n < d m) :
    k * (d m - d n) < d m := by
  by_contra! h
  have hcap : 2 ^ d m ≤ n ^ (d m - d n) := calc
    2 ^ d m ≤ 2 ^ (k * (d m - d n)) := Nat.pow_le_pow_right (by decide) h
    _ = (2 ^ k) ^ (d m - d n) := pow_mul _ _ _
    _ ≤ n ^ (d m - d n) := Nat.pow_le_pow_left hsize _
  exact (productRecordGap hn hm hmn hd le_rfl).not_ge hcap

theorem countOfPrimePower {prime : ℕ} (hp : prime.Prime) (e : ℕ) :
    d (prime ^ e) = e + 1 := by
  unfold d
  rw [← ArithmeticFunction.sigma_zero_apply]
  exact ArithmeticFunction.sigma_zero_apply_prime_pow hp

-- uses note #581562
private theorem missing_gap {n prime q k i level : ℕ} (hn : IsFullyComposite n) (hn0 : n ≠ 0)
    (hsize : 2^level ≤ n) (hp : prime.Prime) (hq : q.Prime) (hmiss : ¬ q ∣ n)
    (hi : n.factorization prime = k+i) (enough : k ≤ i) (hlt : q < prime ^ k) :
    level * (i+1-k) < 2*(i+1) := by
  let u := ordCompl[prime] n
  have hu : 0 < u := Nat.ordCompl_pos prime hn0
  have hpu : prime.Coprime u := Nat.coprime_ordCompl hp hn0
  have hnfac : prime ^ (k + i) * u = n := by
    simpa [u, hi, Nat.add_comm] using Nat.ordProj_mul_ordCompl_eq_self n prime
  let c := prime ^ i * u
  have hc : 0 < c := Nat.mul_pos (pow_pos hp.pos _) hu
  have hpc : prime ^ k * c = n := by simpa [c, pow_add, mul_assoc] using hnfac
  have hcd : c ∣ n := hpc ▸ dvd_mul_left c (prime ^ k)
  have hqc : q.Coprime c := hq.coprime_iff_not_dvd.mpr fun hz => hmiss (hz.trans hcd)
  have dc : d c = (i + 1) * d u := by
    calc
      d c = d (prime ^ i) * d u := (hpu.pow_left _).card_divisors_mul
      _ = _ := by rw [countOfPrimePower hp]
  have dn : d n = (k + i + 1) * d u := by
    calc
      d n = d (prime ^ (k + i) * u) := congrArg d hnfac.symm
      _ = d (prime ^ (k + i)) * d u := (hpu.pow_left _).card_divisors_mul
      _ = _ := by rw [countOfPrimePower hp]
  have dq : d q = 2 := by simpa using countOfPrimePower hq 1
  have dm : d (q * c) = (2 * (i + 1)) * d u := by
    calc
      d (q * c) = d q * d c := hqc.card_divisors_mul
      _ = _ := by rw [dq, dc, mul_assoc]
  have du : 0 < d u := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hu.ne'⟩
  have more : d n < d (q * c) := by
    rw [dn, dm]
    exact Nat.mul_lt_mul_of_pos_right (by omega) du
  have less : q * c < n := hpc ▸ Nat.mul_lt_mul_of_pos_right hlt hc
  have bound := divisorCountRatio hsize hn (Nat.mul_pos hq.pos hc) less more
  have delta : d (q*c)-d n = (i+1-k)*d u := by
    rw [dm, dn, ← Nat.sub_mul, show 2*(i+1)-(k+i+1) = i+1-k by omega]
  rw [delta, dm, ← Nat.mul_assoc] at bound
  exact Nat.lt_of_mul_lt_mul_right bound

private theorem missingPrimeBoundsExponents {n prime q k : ℕ} (hn : IsFullyComposite n) (hsize : 16 ≤ n)
    (hp : prime.Prime) (hq : q.Prime) (hmiss : ¬ q ∣ n) (hk : 1 ≤ k) (hlt : q < prime^k) :
    n.factorization prime + 1 < 3*k := by
  by_contra! high
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show k ≤ n.factorization prime by omega)
  have ratio := missing_gap (level := 4) hn (by omega) hsize hp hq hmiss hi (by omega) hlt
  omega

private theorem mandatory_prime {n r s k : ℕ} (record : IsFullyComposite n) (positive : 0 < n)
    (hr : r.Prime) (hs : s.Prime) (power : 2^(n.factorization r+2) ≤ n)
    (twice : 2*k ≤ n.factorization r) (small : s < r^k) : s ∣ n := by
  by_contra absent
  obtain ⟨extra, exp⟩ := Nat.exists_eq_add_of_le twice
  have part : n.factorization r = k+(k+extra) := by omega
  have ratio := missing_gap record positive.ne' power hr hs absent part (by omega) small
  rw [show k+extra+1-k = extra+1 by omega, exp] at ratio
  have reverse : 2*(k+extra+1) ≤ (2*k+extra+2)*(extra+1) := calc
    _ ≤ 2*(k+extra+1) + extra*(2*k+extra+1) := Nat.le_add_right ..
    _ = _ := by ring
  omega

private theorem two_prime_count {q r tail : ℕ} (hq : q.Prime) (hr : r.Prime) (lt : q < r)
    (qt : q.Coprime tail) (rt : r.Coprime tail) (a b : ℕ) :
    d (r^b * (q^a * tail)) = ((b+1)*(a+1)) * d tail := by
  have rq := (Nat.coprime_primes hr hq).mpr lt.ne'
  have copr : r.Coprime (q^a * tail) := Nat.coprime_mul_iff_right.mpr ⟨rq.pow_right _, rt⟩
  calc
    _ = d (r^b) * d (q^a*tail) := (copr.pow_left _).card_divisors_mul
    _ = _ := by rw [show d (q^a*tail) = d (q^a) * d tail from (qt.pow_left _).card_divisors_mul,
      countOfPrimePower hr, countOfPrimePower hq, Nat.mul_assoc]

private theorem direct_gap {n m q r level : ℕ} (positive : 1 ≤ n) (record : IsFullyComposite n)
    (mpos : 0 < m) (smaller : m < n) (more : d n < d m) (levelPos : 1 ≤ level)
    (weighted : d m ≤ level*(d m-d n)) (exchange : m*r = n*q) : n*q^level ≤ r^level := by
  by_contra! strict
  have dominance : n^(level-1)*r^level < m^level*r^level := calc
    _ < n^(level-1)*(n*q^level) := Nat.mul_lt_mul_of_pos_left strict (pow_pos positive _)
    _ = n^level*q^level := by rw [← Nat.mul_assoc, ← pow_succ, Nat.sub_add_cancel levelPos]
    _ = _ := by rw [← mul_pow, ← exchange, mul_pow]
  have comparison := Nat.lt_of_mul_lt_mul_right dominance
  have score : m^(d m) ≤ n^(d n) := by
    rw [← divisorProductSquared, ← divisorProductSquared]
    exact Nat.pow_le_pow_left (record m mpos smaller) _
  have algebra : level*d n + level*(d m-d n) = d m+(level-1)*d m := calc
    _ = level*d m := by rw [← Nat.mul_add, Nat.add_sub_of_le more.le]
    _ = _ := by nth_rw 1 [← Nat.sub_add_cancel levelPos]; ring
  have lower : level*d n ≤ (level-1)*d m := by omega
  have left := Nat.pow_lt_pow_left comparison (show d m ≠ 0 by omega)
  have right := Nat.pow_le_pow_left score level
  rw [← pow_mul, ← pow_mul] at left
  rw [← pow_mul, ← pow_mul, Nat.mul_comm (d m) level, Nat.mul_comm (d n) level] at right
  exact (not_lt_of_ge (right.trans (Nat.pow_le_pow_right positive lower))) left

theorem inversion_bounds {n q r : ℕ} (positive : 1 ≤ n) (record : IsFullyComposite n)
    (hq : q.Prime) (hr : r.Prime) (lt : q < r) (gap : n.factorization q + 2 ≤ n.factorization r) :
    let level := (n.factorization q+2)^2
    n < 2^level ∧ n*q^level ≤ r^level := by
  let a := n.factorization q
  obtain ⟨extra, high⟩ := Nat.exists_eq_add_of_le gap
  let e := a+1+extra
  have er : n.factorization r = e+1 := by dsimp [e, a]; omega
  let u := ordCompl[r] n
  have hu : 0 < u := Nat.ordCompl_pos r (by omega)
  have ru : r.Coprime u := Nat.coprime_ordCompl hr (by omega)
  have fac : r^(e+1)*u = n := by rw [← er]; exact Nat.ordProj_mul_ordCompl_eq_self n r
  have aq : u.factorization q = a := by
    have h := congrArg (fun v : ℕ => v.factorization q) fac
    simpa [Nat.factorization_mul (pow_ne_zero _ hr.ne_zero) hu.ne', hr.factorization_pow, lt.ne, lt.ne', a] using h
  let tail := ordCompl[q] u
  have ht : 0 < tail := Nat.ordCompl_pos q hu.ne'
  have qt : q.Coprime tail := Nat.coprime_ordCompl hq hu.ne'
  have rt : r.Coprime tail := hr.coprime_iff_not_dvd.mpr fun h =>
    (hr.coprime_iff_not_dvd.mp ru) (h.trans (Nat.ordCompl_dvd u q))
  have qu : q^a*tail = u := by rw [← aq]; exact Nat.ordProj_mul_ordCompl_eq_self u q
  let m := r^e * (q^(a+1)*tail)
  have smaller : m < n := calc
    m = q*(r^e*(q^a*tail)) := by dsimp [m]; rw [pow_succ]; ring
    _ < r*(r^e*(q^a*tail)) := Nat.mul_lt_mul_of_pos_right lt (Nat.mul_pos (pow_pos hr.pos _) (Nat.mul_pos (pow_pos hq.pos _) ht))
    _ = n := by rw [qu, ← fac, pow_succ]; ring
  have dn : d n = ((e+2)*(a+1))*d tail := by
    rw [← fac, ← qu]; exact two_prime_count hq hr lt qt rt a (e+1)
  have dm : d m = ((e+1)*(a+2))*d tail := two_prime_count hq hr lt qt rt (a+1) e
  have coeff : (e+1)*(a+2) = (e+2)*(a+1) + (extra+1) := by dsimp [e]; ring
  have diff : d m = d n + (extra+1)*d tail := by rw [dm, dn, coeff]; ring
  have countPos : 0 < d tail := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr ht.ne'⟩
  have more : d n < d m := by rw [diff]; exact Nat.lt_add_of_pos_right (by positivity)
  have mpos : 0 < m := Nat.mul_pos (pow_pos hr.pos _) (Nat.mul_pos (pow_pos hq.pos _) ht)
  have reverse : (e+1)*(a+2) ≤ (a+2)^2*(extra+1) := calc
    _ ≤ (e+1)*(a+2) + (a+2)*(a+1)*extra := Nat.le_add_right ..
    _ = _ := by dsimp [e]; ring
  have weighted : d m ≤ (a+2)^2*(d m-d n) := by
    rw [show d m-d n = (extra+1)*d tail by omega, dm, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right (d tail) reverse
  constructor
  · by_contra! size
    exact (not_lt_of_ge weighted) (divisorCountRatio size record mpos smaller more)
  · apply direct_gap positive record mpos smaller more (show 0 < (a+2)^2 by positivity) weighted
    rw [← fac, ← qu]; simp only [m, pow_succ]; ring

private theorem lcm_cover {n t : ℕ} (hn : 0 < n)
    (cover : ∀ s : ℕ, s.Prime → s ≤ 2^t → s ∣ n) : Nat.lcmUpto (2^t) ∣ n^t := by
  apply (Nat.factorization_le_iff_dvd (Nat.lcmUpto_ne_zero _) (pow_ne_zero _ hn.ne')).mp
  intro s
  by_cases prime : s.Prime
  · rw [Nat.factorization_lcmUpto _ prime, Nat.factorization_pow]
    change s.log (2^t) ≤ t * n.factorization s
    by_cases within : s ≤ 2^t
    · have factor := prime.factorization_pos_of_dvd hn.ne' (cover s prime within)
      have compare := (Nat.pow_le_pow_left prime.two_le (s.log (2^t))).trans (Nat.pow_log_le_self s (pow_ne_zero t (by decide : 2 ≠ 0)))
      have logarithm := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp compare
      exact logarithm.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left t factor)
    · simp [Nat.log_of_lt (lt_of_not_ge within)]
  · simp [Nat.factorization_eq_zero_of_not_prime _ prime]

private theorem cover_size {n t bound : ℕ} (positive : 1 ≤ n) (cap : n ≤ 2^bound)
    (cover : ∀ s : ℕ, s.Prime → s ≤ 2^t → s ∣ n) : 2^t ≤ t+1+bound*t := by
  have common := Nat.le_of_dvd (pow_pos positive t) (lcm_cover positive cover)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ (2^t+1)*Nat.lcmUpto (2^t) := Chebyshev.two_pow_le_mul_lcmUpto _
    _ ≤ 2^(t+1)*n^t := Nat.mul_le_mul (by rw [pow_succ]; have := Nat.two_pow_pos t; omega) common
    _ ≤ 2^(t+1)*(2^bound)^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)
    _ = _ := by rw [← pow_mul, ← pow_add]

private theorem cube_lt_power (t : ℕ) (ht : 16 ≤ t) : 10*(t+2)^3 < 2^t := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction extra with
  | zero => decide
  | succ extra ih =>
    calc
      10*(16+(extra+1)+2)^3 ≤ 10*(16+(extra+1)+2)^3 + 10*(extra^3+51*extra^2+861*extra+4805) := Nat.le_add_right ..
      _ = 10*(16+extra+2)^3*2 := by ring
      _ < 2^(16+extra)*2 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ = 2^(16+(extra+1)) := by rw [← pow_succ]; congr 1

theorem strong_inversion_cutoff {n q r : ℕ} (positive : 1 ≤ n) (record : IsFullyComposite n)
    (hq : q.Prime) (hr : r.Prime) (lt : q < r) (gap : n.factorization q + 2 ≤ n.factorization r) :
    n < 2^2601 := by
  let a := n.factorization q
  have localBound : n < 2^((a+2)^2) := (inversion_bounds positive record hq hr lt gap).1
  by_contra! large
  have high : 50 ≤ a := by
    by_contra! small
    have square : (a+2)^2 ≤ 2601 := Nat.pow_le_pow_left (show a+2 ≤ 51 by omega) 2
    have cap := Nat.pow_le_pow_right (by decide : 0 < 2) square
    omega
  let t := (a+1)/3-1
  have tmin : 16 ≤ t := by dsimp [t]; omega
  have kmax : 3*(t+1) ≤ a+1 := by dsimp [t]; omega
  have amax : a+2 ≤ 3*(t+2) := by dsimp [t]; omega
  have large16 : 16 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 4 ≤ 2601)).trans large
  have cover (s : ℕ) (hs : s.Prime) (upto : s ≤ 2^t) : s ∣ n := by
    by_contra absent
    have near : s < q^(t+1) := calc
      s ≤ 2^t := upto
      _ < 2^(t+1) := Nat.pow_lt_pow_right (by decide) (by omega)
      _ ≤ q^(t+1) := Nat.pow_le_pow_left hq.two_le _
    have missing := missingPrimeBoundsExponents record large16 hq hs absent (by omega : 1 ≤ t+1) near
    change a+1 < 3*(t+1) at missing
    omega
  have exponential := cover_size positive localBound.le cover
  have polynomial : t+1+(a+2)^2*t ≤ 10*(t+2)^3 := calc
    _ ≤ t+1+(3*(t+2))^2*t := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left amax _)) _
    _ ≤ t+1+(3*(t+2))^2*t + (t^3+24*t^2+83*t+79) := Nat.le_add_right ..
    _ = _ := by ring
  exact (cube_lt_power t tmin).not_ge (exponential.trans polynomial)

private theorem enough_power {n r : ℕ} (positive : 1 ≤ n) (large : 3 ≤ r)
    (many : 4 ≤ n.factorization r) : 2^(n.factorization r+2) ≤ n := by
  obtain ⟨extra, eqn⟩ := Nat.exists_eq_add_of_le many
  calc
    _ = 2^(4+2)*2^extra := by rw [← pow_add, eqn]; congr 1; omega
    _ ≤ 3^4*3^extra := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
    _ = 3^(n.factorization r) := by rw [eqn, pow_add]
    _ ≤ r^(n.factorization r) := Nat.pow_le_pow_left large _
    _ ≤ n := Nat.le_of_dvd positive (Nat.ordProj_dvd n r)

private theorem primorial_required {n r k limit : ℕ} (positive : 1 ≤ n) (record : IsFullyComposite n)
    (hr : r.Prime) (large : 3 ≤ r) (many : 4 ≤ n.factorization r) (twice : 2*k ≤ n.factorization r)
    (range : limit < r^k) : primorial limit ∣ n := by
  rw [← Nat.prod_primeFactors_of_squarefree (squarefree_primorial limit),
    Nat.prod_primeFactors_dvd_iff (by omega : n ≠ 0), primeFactors_primorial]
  intro s hs
  obtain ⟨bound, prime⟩ := Nat.mem_primesLE.mp hs
  exact Nat.mem_primeFactors.mpr ⟨prime, mandatory_prime record positive hr prime (enough_power positive large many) twice (bound.trans_lt range), by omega⟩

set_option maxRecDepth 20000 in
private theorem primorial_bounds : 2^441 ≤ primorial 350 ∧ 2^121 ≤ primorial 124 ∧ 2^81 ≤ primorial 80 := by
  decide +kernel

theorem inverted_lower_exponent {n q r : ℕ} (positive : 1 ≤ n) (record : IsFullyComposite n)
    (hq : q.Prime) (hr : r.Prime) (lt : q < r) (gap : n.factorization q + 2 ≤ n.factorization r) :
    n.factorization q ≤ 5 := by
  let a := n.factorization q
  have initial := strong_inversion_cutoff positive record hq hr lt gap
  have localBound := (inversion_bounds positive record hq hr lt gap).1
  have three : 3 ≤ r := by have := hq.two_le; omega
  have lower : a+2 ≤ n.factorization r := gap
  have powerCap (cutoff : ℕ) (cap : a < cutoff) : n < 2^((cutoff+1)^2) :=
    localBound.trans_le (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (show a+2 ≤ cutoff+1 by omega) _))
  have drop (bound limit k cutoff : ℕ) (prior : n < 2^bound) (cert : 2^bound ≤ primorial limit)
      (range : limit < 3^k) (start : 4 ≤ cutoff+2) (twice : 2*k ≤ cutoff+2) : a < cutoff := by
    by_contra! large
    have included := primorial_required positive record hr three (by omega) (show 2*k ≤ n.factorization r by omega)
      (range.trans_le (Nat.pow_le_pow_left three _))
    exact prior.not_ge (cert.trans (Nat.le_of_dvd positive included))
  have coarse : a < 20 := by
    by_contra! high
    have many : 4 ≤ n.factorization r := by omega
    have power := enough_power positive three many
    have twice : 2*11 ≤ n.factorization r := by omega
    have cover (s : ℕ) (hs : s.Prime) (upto : s ≤ 2^17) : s ∣ n :=
      mandatory_prime record positive hr hs power twice (upto.trans_lt ((by decide : 2^17 < 3^11).trans_le (Nat.pow_le_pow_left three _)))
    exact (by decide : ¬2^17 ≤ 17+1+2601*17) (cover_size positive initial.le cover)
  have first := drop 441 350 6 10 (powerCap 20 coarse) primorial_bounds.1 (by decide) (by decide) (by decide)
  have second := drop 121 124 5 8 (powerCap 10 first) primorial_bounds.2.1 (by decide) (by decide) (by decide)
  have third := drop 81 80 4 6 (powerCap 8 second) primorial_bounds.2.2 (by decide) (by decide) (by decide)
  exact Nat.le_of_lt_succ third

private theorem ratio_extend {n q r a b : ℕ} (ratio : n*q^a ≤ r^a) (order : q ≤ r) (exps : a ≤ b) : n*q^b ≤ r^b := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le exps
  rw [pow_add, pow_add, ← Nat.mul_assoc]
  exact Nat.mul_le_mul ratio (Nat.pow_le_pow_left order _)

private theorem proper_multiple {m n : ℕ} (pos : 1 ≤ n) (divides : m ∣ n) (unequal : n ≠ m) : 2*m ≤ n := by
  obtain ⟨k, hk⟩ := divides
  have kpos : k ≠ 0 := by intro h; simp [h] at hk; omega
  have knot : k ≠ 1 := by intro h; exact unequal (by simpa [h] using hk)
  rw [hk, Nat.mul_comm m k]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem inverted_lower_at_most_one {n q r : ℕ} (positive : 1 ≤ n) (record : IsFullyComposite n)
    (hq : q.Prime) (hr : r.Prime) (lt : q < r) (gap : n.factorization q + 2 ≤ n.factorization r) :
    n.factorization q ≤ 1 := by
  let a := n.factorization q
  have ordered : a+2 ≤ n.factorization r := gap
  have a5 : a ≤ 5 := inverted_lower_exponent positive record hq hr lt gap
  obtain ⟨bound, ratio⟩ := inversion_bounds positive record hq hr lt gap
  have powerCap (b : ℕ) (hb : a ≤ b) : n < 2^((b+2)^2) :=
    bound.trans_le (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (show a+2 ≤ b+2 by omega) _))
  have r3 : 3 ≤ r := by have := hq.two_le; omega
  by_cases larger : 5 ≤ r
  · have a3 : a ≤ 3 := by
      by_contra! high
      have supported := primorial_required positive record hr r3 (by omega) (show 2*3 ≤ n.factorization r by omega)
        (lt_of_lt_of_le (by decide : 124 < 5^3) (Nat.pow_le_pow_left larger _))
      have cap := powerCap 5 a5
      exact cap.not_ge ((by decide +kernel : 2^49 ≤ primorial 124).trans (Nat.le_of_dvd positive supported))
    change a ≤ 1
    by_contra! high
    have supported := primorial_required positive record hr r3 (by omega) (show 2*2 ≤ n.factorization r by omega)
      (lt_of_lt_of_le (by decide : 24 < 5^2) (Nat.pow_le_pow_left larger _))
    exact (powerCap 3 a3).not_ge ((by decide +kernel : 2^25 ≤ primorial 24).trans (Nat.le_of_dvd positive supported))
  · have notFour : r ≠ 4 := by intro h; subst r; norm_num at hr
    have rEq : r = 3 := by omega
    have qEq : q = 2 := by have := hq.two_le; omega
    subst r; subst q
    have a3 : a ≤ 3 := by
      by_contra! high
      have supported := primorial_required positive record hr r3 (by omega) (show 2*3 ≤ n.factorization 3 by omega) (by decide : 26 < 3^3)
      have highPower := (hr.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mpr (show 6 ≤ n.factorization 3 by omega)
      have different : n ≠ primorial 26 := fun eqn => (by decide +kernel : ¬3^6 ∣ primorial 26) (eqn ▸ highPower)
      have threshold := proper_multiple positive supported different
      have expanded := ratio_extend ratio (by decide) (Nat.pow_le_pow_left (show a+2 ≤ 7 by omega) 2)
      have impossible : 3^49 < n*2^49 := (by decide +kernel : 3^49 < 2*primorial 26*2^49).trans_le (Nat.mul_le_mul_right _ threshold)
      exact impossible.not_ge expanded
    change a ≤ 1
    by_contra! high
    have supported := primorial_required positive record hr r3 (by omega) (show 2*2 ≤ n.factorization 3 by omega) (by decide : 8 < 3^2)
    have impossible (v : ℕ) (given : a = v)
        (cert : 3^((v+2)^2) < ((2^v).lcm (3^(v+2))).lcm (primorial 8) * 2^((v+2)^2)) : False := by
      have twoPow := (hq.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mpr (show v ≤ n.factorization 2 from given.ge)
      have threePow := (hr.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mpr (show v+2 ≤ n.factorization 3 by omega)
      have lower := Nat.le_of_dvd positive (Nat.lcm_dvd (Nat.lcm_dvd twoPow threePow) supported)
      have reverse := cert.trans_le (Nat.mul_le_mul_right _ lower)
      have comparable : n*2^((a+2)^2) ≤ 3^((a+2)^2) := ratio
      rw [given] at comparable
      exact reverse.not_ge comparable
    rcases (show a=2 ∨ a=3 by omega) with h | h
    · exact impossible 2 h (by decide +kernel)
    · exact impossible 3 h (by decide +kernel)

private theorem small_witnesses {n : ℕ}
    (hit : n=9 ∨ n=54 ∨ n=162 ∨ n=250 ∨ n=270 ∨ n=375 ∨ n=378 ∨ n=486) : ¬IsFullyComposite n := by
  intro record
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel : p 9 < p 8).not_ge (record 8 (by decide) (by decide))
  · exact (by decide +kernel : p 54 < p 48).not_ge (record 48 (by decide) (by decide))
  · exact (by decide +kernel : p 162 < p 120).not_ge (record 120 (by decide) (by decide))
  · exact (by decide +kernel : p 250 < p 240).not_ge (record 240 (by decide) (by decide))
  · exact (by decide +kernel : p 270 < p 240).not_ge (record 240 (by decide) (by decide))
  · exact (by decide +kernel : p 375 < p 360).not_ge (record 360 (by decide) (by decide))
  · exact (by decide +kernel : p 378 < p 360).not_ge (record 360 (by decide) (by decide))
  · exact (by decide +kernel : p 486 < p 480).not_ge (record 480 (by decide) (by decide))

private theorem tiny_candidates {n : ℕ} (positive : 1 ≤ n) (small : n < 512)
    (shape : (54 ∣ n ∧ ¬4 ∣ n) ∨ (250 ∣ n ∧ ¬4 ∣ n) ∨ 375 ∣ n) :
    n=9 ∨ n=54 ∨ n=162 ∨ n=250 ∨ n=270 ∨ n=375 ∨ n=378 ∨ n=486 := by
  rcases shape with ⟨⟨k, rfl⟩, nonsquare⟩ | ⟨⟨k, rfl⟩, nonsquare⟩ | ⟨k, rfl⟩
  · have limit : k ≤ 9 := by omega
    interval_cases k <;> norm_num at *
  · have limit : k ≤ 2 := by omega
    interval_cases k <;> norm_num at *
  · have value : k = 1 := by omega
    simp [value]

set_option maxHeartbeats 400000 in
theorem record_exponent_order {n : ℕ} (positive : 1 ≤ n) (record : IsFullyComposite n) :
    ∀ q r : ℕ, q.Prime → r.Prime → q < r → n.factorization r ≤ n.factorization q+1 := by
  intro q r hq hr lt
  by_contra! fail
  have gap : n.factorization q+2 ≤ n.factorization r := by omega
  have tiny := inverted_lower_at_most_one positive record hq hr lt gap
  have bound := (inversion_bounds positive record hq hr lt gap).1
  have qtwo := hq.two_le
  have rthree : 3 ≤ r := by omega
  have hz : n ≠ 0 := by omega
  apply (small_witnesses (n := n) ?_) record
  by_cases absent : n.factorization q = 0
  · have small : n < 16 := by simpa [absent] using bound
    have div := (hr.pow_dvd_iff_le_factorization hz).mpr (show 2 ≤ n.factorization r by omega)
    have le := Nat.le_of_dvd positive div
    have forced : r = 3 := by
      by_contra h
      have ge := Nat.pow_le_pow_left (show 4 ≤ r by omega) 2
      omega
    subst r
    have dm : 9 ∣ n := div
    exact Or.inl (by omega)
  · have single : n.factorization q = 1 := by omega
    have small : n < 512 := by simpa [single] using bound
    have dq : q ∣ n := by simpa using (hq.pow_dvd_iff_le_factorization hz).mpr (show 1 ≤ n.factorization q by omega)
    have powr := (hr.pow_dvd_iff_le_factorization hz).mpr (show 3 ≤ n.factorization r by omega)
    have together : q*r^3 ∣ n := (((Nat.coprime_primes hq hr).mpr lt.ne).pow_right _).mul_dvd_of_dvd_of_dvd dq powr
    have nonsquare : ¬q^2 ∣ n := fun h => by have := (hq.pow_dvd_iff_le_factorization hz).mp h; omega
    have le := Nat.le_of_dvd positive together
    have notSix : r ≠ 6 := by intro eqn; subst r; norm_num at hr
    have notFour : r ≠ 4 := by intro eqn; subst r; norm_num at hr
    have choices : r=3 ∨ r=5 := by
      by_contra! never
      have ge := Nat.mul_le_mul qtwo (Nat.pow_le_pow_left (show 7 ≤ r by omega) 3)
      omega
    rcases choices with three | five
    · subst r
      have two : q=2 := by omega
      subst q
      have div : 54 ∣ n := together
      have notFourDiv : ¬4 ∣ n := nonsquare
      exact tiny_candidates positive small (Or.inl ⟨div, notFourDiv⟩)
    · subst r
      have notFourQ : q ≠ 4 := by intro eqn; subst q; norm_num at hq
      rcases (show q = 2 ∨ q = 3 by omega) with two | three
      · subst q
        have div : 250 ∣ n := together
        have notFourDiv : ¬4 ∣ n := nonsquare
        exact tiny_candidates positive small (Or.inr (Or.inl ⟨div, notFourDiv⟩))
      · subst q
        have div : 375 ∣ n := together
        exact tiny_candidates positive small (Or.inr (Or.inr div))

theorem main : H1 → H2 → type_of% @OMA.S_mo_44865.main := by
  intro monotone inverted n positive
  constructor
  · intro record
    have almost := record_exponent_order positive record
    by_cases profile : ∀ q r : ℕ, q.Prime → r.Prime → q < r → n.factorization r ≤ n.factorization q
    · exact monotone n positive profile record
    · push Not at profile
      obtain ⟨q, r, hq, hr, lt, gap⟩ := profile
      have upper := almost q r hq hr lt
      exact inverted n positive almost ⟨q, r, hq, hr, lt, by omega⟩ record
  · exact countRecordGivesProductRecord positive

end Assembly

end OMA.R_mo_44865_R2
