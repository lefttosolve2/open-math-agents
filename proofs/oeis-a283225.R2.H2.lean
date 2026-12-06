import OMAReductions.R_oeis_a283225_R2

/-! The reverse CRT implication follows at every prime from a coarse
two-prime interval. Mathlib's explicit Chebyshev estimates provide the large
intervals and a prime chain handles the rest. Counting the exceptional
starts in square bands also proves summability of their reciprocals.
The endpoint certificates use binary modular exponentiation from the A018188
and A341541 proofs. The maximal gap data are reported at
https://pzktupel.de/RecordGaps/GAP01.php . -/

namespace OMA.A283225Sharp

namespace GapChebyshev
open Real Finset Nat
open scoped Chebyshev

theorem log_sqrt_bound {z : ℝ} (hz : 1048576 ≤ z) : 32 * log z ≤ √z := by
  have zp : 0 < z := by linarith
  have root : 1024 ≤ √z := (le_sqrt (by norm_num) zp.le).mpr (by nlinarith)
  have positive : 0 < √z/1024 := by positivity
  have l := log_le_sub_one_of_pos positive
  have base : log (1024:ℝ) ≤ 10 := by
    rw [show (1024:ℝ) = 2^10 by norm_num,Real.log_pow]
    norm_num1
    linarith [Real.log_two_lt_d9]
  rw [log_div (by positivity) (by norm_num),log_sqrt zp.le] at l
  linarith

/-- More than one prime lies between x and 5x/2, uniformly once x is at least
a million. The explicit error term is small enough at this scale. -/
theorem theta_gain (x : ℝ) (hx : 1000000 ≤ x) :
    Chebyshev.theta x + log (5*x/2) < Chebyshev.theta (5*x/2) := by
  let y := 5*x/2
  have hy : 1048576 ≤ y := by dsimp [y];linarith
  have yp : 0 < y := by linarith
  have low := Chebyshev.theta_ge' (x := y) (by linarith)
  have high := Chebyshev.theta_le_log4_mul_x (x := x) (by linarith)
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at high
  norm_num1 at high
  have ls := log_sqrt_bound hy
  have root : 1024 ≤ √y := (le_sqrt (by norm_num) yp.le).mpr (by nlinarith)
  have smaller : log (y+2) ≤ 2*log y := by
    have h : y+2 ≤ y^2 := by nlinarith [sq_nonneg (y-2)]
    simpa [Real.log_pow] using Real.log_le_log (show 0 < y+2 by linarith) h
  have err := mul_le_mul_of_nonneg_left ls (Real.sqrt_nonneg y)
  have rs := Real.sq_sqrt yp.le
  have scale := mul_le_mul_of_nonneg_left root (Real.sqrt_nonneg y)
  have l2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have lead := mul_le_mul_of_nonneg_left l2 (show 0 ≤ x/2-1 by linarith)
  change Chebyshev.theta x + log y < Chebyshev.theta y
  have yx : y = 5*x/2 := rfl
  nlinarith [show (y-1)*Real.log 2 - 2*Real.log 2*x = (x/2-1)*Real.log 2 by rw [yx];ring]

theorem two_of_theta {n m : ℕ} (hnm : n ≤ m) (hm : 1 ≤ m)
    (gain : Chebyshev.theta (n:ℝ) + Real.log m < Chebyshev.theta (m:ℝ)) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ n < u ∧ u < v ∧ v ≤ m := by
  let S := primesLE m \ primesLE n
  have sub : primesLE n ⊆ primesLE m := fun p hp =>
    mem_primesLE.mpr ⟨(mem_primesLE.mp hp).1.trans hnm,(mem_primesLE.mp hp).2⟩
  have split : (∑ p ∈ S, Real.log (p:ℝ)) + Chebyshev.theta n = Chebyshev.theta m := by
    rw [Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log]
    exact Finset.sum_sdiff sub
  have member {p : ℕ} (hp : p ∈ S) : p.Prime ∧ n < p ∧ p ≤ m := by
    obtain ⟨yes,no⟩ := mem_sdiff.mp hp
    obtain ⟨ub,prime⟩ := mem_primesLE.mp yes
    exact ⟨prime,lt_of_not_ge (fun h => no (mem_primesLE.mpr ⟨h,prime⟩)),ub⟩
  have card : 1 < S.card := by
    by_contra! few
    have le : (∑ p ∈ S, Real.log (p:ℝ)) ≤ ∑ _p ∈ S, Real.log (m:ℝ) :=
      Finset.sum_le_sum fun p hp => Real.log_le_log (by exact_mod_cast (member hp).1.pos)
        (by exact_mod_cast (member hp).2.2)
    have c : (S.card:ℝ) ≤ 1 := by exact_mod_cast few
    simp [nsmul_eq_mul] at le
    have ln := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
    nlinarith [mul_le_mul_of_nonneg_right c ln]
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp card
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨u,v,(member hu).1,(member hv).1,(member hu).2.1,h,(member hv).2.2⟩
  · exact ⟨v,u,(member hv).1,(member hu).1,(member hv).2.1,h,(member hu).2.2⟩

theorem coarse_pair (n : ℕ) (hn : 1000000 ≤ n) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ n < u ∧ u < v ∧ 2*v ≤ 5*n := by
  let y := 5*(n:ℝ)/2
  let m := ⌊y⌋₊
  have nle : n ≤ m := Nat.le_floor (by dsimp [y]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have mpos : 1 ≤ m := by omega
  have ym : (m:ℝ) ≤ y := Nat.floor_le (by dsimp [y];positivity)
  have gain := theta_gain n (by exact_mod_cast hn)
  change Chebyshev.theta n + Real.log y < Chebyshev.theta y at gain
  rw [Chebyshev.theta_eq_theta_coe_floor y] at gain
  have logle : Real.log (m:ℝ) ≤ Real.log y := Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) ym
  obtain ⟨u,v,hu,hv,nu,uv,vm⟩ := two_of_theta nle mpos (by linarith)
  refine ⟨u,v,hu,hv,nu,uv,?_⟩
  have hvy := (show (v:ℝ) ≤ m by exact_mod_cast vm).trans ym
  dsimp [y] at hvy
  exact_mod_cast (show 2*(v:ℝ) ≤ 5*n by linarith)

set_option maxRecDepth 10000 in
/-- A short chain of explicit prime pairs covers the remaining range. -/
theorem coarse_all (n : ℕ) (hn : 2 ≤ n) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ n < u ∧ u < v ∧ 2*v ≤ 5*n := by
  by_cases big : 1000000 ≤ n
  · exact coarse_pair n big
  by_cases left2 : n < 3
  · exact ⟨3,5,by norm_num,by norm_num,left2,by decide,by omega⟩
  by_cases left3 : n < 5
  · exact ⟨5,7,by norm_num,by norm_num,left3,by decide,by omega⟩
  by_cases left5 : n < 7
  · exact ⟨7,11,by norm_num,by norm_num,left5,by decide,by omega⟩
  by_cases left7 : n < 13
  · exact ⟨13,17,by norm_num,by norm_num,left7,by decide,by omega⟩
  by_cases left13 : n < 29
  · exact ⟨29,31,by norm_num,by norm_num,left13,by decide,by omega⟩
  by_cases left29 : n < 67
  · exact ⟨67,71,by norm_num,by norm_num,left29,by decide,by omega⟩
  by_cases left67 : n < 163
  · exact ⟨163,167,by norm_num,by norm_num,left67,by decide,by omega⟩
  by_cases left163 : n < 397
  · exact ⟨397,401,by norm_num,by norm_num,left163,by decide,by omega⟩
  by_cases left397 : n < 983
  · exact ⟨983,991,by norm_num,by norm_num,left397,by decide,by omega⟩
  by_cases left983 : n < 2441
  · exact ⟨2441,2447,by norm_num,by norm_num,left983,by decide,by omega⟩
  by_cases left2441 : n < 6091
  · exact ⟨6091,6101,by norm_num,by norm_num,left2441,by decide,by omega⟩
  by_cases left6091 : n < 15217
  · exact ⟨15217,15227,by norm_num,by norm_num,left6091,by decide,by omega⟩
  by_cases left15217 : n < 38011
  · exact ⟨38011,38039,by norm_num,by norm_num,left15217,by decide,by omega⟩
  by_cases left38011 : n < 95021
  · exact ⟨95021,95027,by norm_num,by norm_num,left38011,by decide,by omega⟩
  by_cases left95021 : n < 237509
  · exact ⟨237509,237547,by norm_num,by norm_num,left95021,by decide,by omega⟩
  by_cases left237509 : n < 593711
  · exact ⟨593711,593767,by norm_num,by norm_num,left237509,by decide,by omega⟩
  by_cases left593711 : n < 1484243
  · exact ⟨1484243,1484257,by norm_num,by norm_num,left593711,by decide,by omega⟩
  omega

/-- At every prime, the two square residues differ exactly when the
two-step gap reaches the square root. -/
theorem prime_pointwise (i : ℕ) :
    let p := Nat.nth Nat.Prime i
    let q := Nat.nth Nat.Prime (i+2)
    p^2%q = q^2%p ↔ (q-p)^2 < p := by
  let p := Nat.nth Nat.Prime i
  let q := Nat.nth Nat.Prime (i+2)
  have pp : p.Prime := Nat.prime_nth_prime _
  have pq : q.Prime := Nat.prime_nth_prime _
  have lt : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  obtain ⟨u,v,pu,pv,hu,uv,upper⟩ := coarse_all p pp.two_le
  have qv : q ≤ v := OMA.A283225Gap.second_le pu pv hu uv
  apply OMA.A283225Gap.same_iff_short lt.le ((Nat.coprime_primes pp pq).mpr lt.ne)
  let d := q-p
  have diff : p+d=q := Nat.add_sub_of_le lt.le
  have ratio : 2*d ≤ 3*p := by omega
  have one := Nat.mul_le_mul_right d ratio
  have two := Nat.mul_le_mul_right p ratio
  change d^2 < p*q
  rw [←diff]
  nlinarith [Nat.mul_pos pp.pos pp.pos]

end GapChebyshev

namespace GapSeries
open Finset OMA.A283225Gap

def exceptional (i : ℕ) : Prop := let p := Nat.nth Nat.Prime i
  let q := Nat.nth Nat.Prime (i+2)
  p^2%q ≠ q^2%p

theorem weighted_band (S : Finset ℕ) (t : ℕ)
    (spec : ∀ i ∈ S, (Nat.nth Nat.Prime i).sqrt = t ∧ exceptional i) :
    ∑ i ∈ S, 1 / (Nat.nth Nat.Prime i : ℝ) ≤ 4 * (1/(t:ℝ)^2) := by
  have count := four_between_squares S t (fun i hi => by
    obtain ⟨eq,bad⟩ := spec i hi
    refine ⟨?_,?_,bad⟩
    · rw [←eq,sq];exact Nat.sqrt_le _
    · rw [←eq,sq];exact Nat.lt_succ_sqrt _)
  have w (i : ℕ) (hi : i ∈ S) : 1 / (Nat.nth Nat.Prime i : ℝ) ≤ 1/(t:ℝ)^2 := by
    have hp := Nat.prime_nth_prime i
    have h0 : 0 < t := by
      rw [←(spec i hi).1]
      apply Nat.le_sqrt.mpr
      have := hp.two_le
      omega
    have ht : t^2 ≤ Nat.nth Nat.Prime i := by rw [←(spec i hi).1,sq];exact Nat.sqrt_le _
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast ht)
  calc
    _ ≤ ∑ _i ∈ S, 1/(t:ℝ)^2 := sum_le_sum w
    _ = (S.card:ℝ)*(1/(t:ℝ)^2) := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

open Classical in
theorem reciprocal_summable :
    Summable (fun i => if exceptional i then 1/(Nat.nth Nat.Prime i : ℝ) else 0) := by
  classical
  let box (i : ℕ) := (Nat.nth Nat.Prime i).sqrt
  have ps : Summable (fun t : ℕ => 1/(t:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  refine summable_of_sum_le (c := 4*∑' t : ℕ, 1/(t:ℝ)^2) (fun n => by change 0 ≤ (if exceptional n then _ else 0); split <;> positivity) ?_
  intro S
  let T := S.filter exceptional
  have re : ∑ i ∈ S, (if exceptional i then 1/(Nat.nth Nat.Prime i : ℝ) else 0) =
      ∑ i ∈ T, 1/(Nat.nth Nat.Prime i : ℝ) := by classical simp [T,Finset.sum_filter]
  rw [re,← Finset.sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem box hi)]
  calc
    _ ≤ ∑ t ∈ T.image box, 4*(1/(t:ℝ)^2) := by
      apply sum_le_sum
      intro t _
      apply weighted_band _ t
      intro i hi
      obtain ⟨hT,eq⟩ := mem_filter.mp hi
      exact ⟨eq,(mem_filter.mp hT).2⟩
    _ = 4*∑ t ∈ T.image box, 1/(t:ℝ)^2 := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (ps.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)

end GapSeries

namespace GapEndpoint
open OMA.R_oeis_a283225_R2 OMA.A283225Gap

/-- Binary modular exponentiation with a bound on the number of digits. -/
private def modPow (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | t + 1, a, k =>
    let b := modPow p t (a * a % p) (k / 2)
    if k == 0 then 1 % p else if k % 2 == 0 then b else a * b % p

-- adapted from `cast_modPow` in oeis-a341541.lean
private lemma cast_modPow (p t a k : ℕ) (hk : k < 2 ^ t) :
    (modPow p t a k : ZMod p) = (a : ZMod p) ^ k := by
  induction t generalizing a k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, modPow, ZMod.natCast_mod]
  | succ t ih =>
    rw [pow_succ] at hk
    by_cases h0 : k = 0
    · simp [h0, modPow, ZMod.natCast_mod]
    have hhalf := ih (a * a % p) (k / 2) (by omega)
    have hpow : k = 2 * (k / 2) + k % 2 := by omega
    have hrec : (modPow p t (a * a % p) (k / 2) : ZMod p) =
        (a : ZMod p) ^ (2 * (k / 2)) := by
      rw [hhalf, pow_mul]
      simp [ZMod.natCast_mod, pow_two]
    conv_rhs => rw [hpow, pow_add]
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h <;>
      simp [modPow, h0, h, hrec, ZMod.natCast_mod, mul_comm]

private def powerIsOne (p a k : ℕ) : Bool :=
  modPow p 74 a k % p == 1 % p

-- adapted from `test_iff` in oeis-a341541.lean
private lemma powerIsOne_iff (p a k : ℕ) (hk : k < 2 ^ 74) :
    powerIsOne p a k = true ↔ (a : ZMod p) ^ k = 1 := by
  rw [← cast_modPow p 74 a k hk]
  simpa only [powerIsOne, beq_iff_eq, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff' (modPow p 74 a k) 1 p).symm

private def rowOK (p a : ℕ) (f : List ℕ) : Bool :=
  (p < 2^74) && (f.prod == p-1) && powerIsOne p a (p-1) &&
    f.all fun q => !(powerIsOne p a ((p-1)/q))

private theorem certify (p a : ℕ) (f : List ℕ) (hp : ∀ q ∈ f, Nat.Prime q)
    (ok : rowOK p a f = true) : p.Prime := by
  simp only [rowOK,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨lim,prod⟩,full⟩,checks⟩ := ok
  apply lucas_primality p (a : ZMod p) ((powerIsOne_iff _ _ _ (by omega)).mp full)
  intro q hq hd he
  have inside := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    (fun z hz => Nat.prime_iff.mp (hp z hz)) (show q ∣ f.prod by rwa [prod])
  have test := (powerIsOne_iff p a ((p-1)/q) ((Nat.div_le_self _ _).trans_lt (by omega))).mpr he
  rw [checks q inside] at test
  contradiction

private theorem prime144500000012020240933 : Nat.Prime 144500000012020240933 := by
  apply certify 144500000012020240933 2 [2, 2, 3, 17, 23, 223, 1597, 2503, 5689, 6073]
  · norm_num [List.forall_mem_cons]
  · decide +kernel

private theorem prime144500000012020407863 : Nat.Prime 144500000012020407863 := by
  apply certify 144500000012020407863 5 [2, 71, 397, 587, 1151, 1151, 1723, 1913]
  · norm_num [List.forall_mem_cons]
  · decide +kernel

/-- Assuming the reported maximum single gap below 1.445·10^20, every
exception below the first certified endpoint belongs to the OEIS table.
The two primality certificates cover the boundary even when the middle
prime in the triple crosses the end of the exhaustive computation. -/
theorem checked_record_extension (finite : H1) (sharp : H2)
    (record : ∀ i, Nat.nth Nat.Prime i < 144500000000000000000 →
      Nat.nth Nat.Prime (i+1) ≤ Nat.nth Nat.Prime i+1854)
    (i : ℕ) (upper : Nat.nth Nat.Prime i < 144500000012020240933)
    (bad : (Nat.nth Nat.Prime i)^2 % Nat.nth Nat.Prime (i+2) ≠
      (Nat.nth Nat.Prime (i+2))^2 % Nat.nth Nat.Prime i) :
    Nat.nth Nat.Prime i ∈ ({2,3,5,7,11,13,17,19,23,29,31,43,47,53,59,61,73,79,83,89,
      109,113,137,139,199,211,241,283,293,313,317,523,1321,1327} : Finset ℕ) := by
  by_cases low : Nat.nth Nat.Prime i+1854 < 144500000000000000000
  · exact from_gap_table finite sharp (by decide) record i low bad
  have lo : 144499999999999998146 ≤ Nat.nth Nat.Prime i := by omega
  have interval : (144500000012020407863-144499999999999998146)^2 < 144499999999999998146 := by decide
  have win := (Nat.pow_le_pow_left (Nat.sub_le_sub_left lo 144500000012020407863) 2).trans_lt (interval.trans_le lo)
  exact (bad (equal_of_pair prime144500000012020240933 prime144500000012020407863 upper (by decide) win)).elim

end GapEndpoint

namespace GapDisjoint
open Finset OMA.A283225Gap GapSeries

theorem before_second {i : ℕ} (bad : exceptional i) :
    let p := Nat.nth Nat.Prime i
    let q := Nat.nth Nat.Prime (i+2)
    (p:ℝ)+Real.sqrt p < q ∧ p+p.sqrt < q := by
  let p := Nat.nth Nat.Prime i
  let q := Nat.nth Nat.Prime (i+2)
  have pq : p ≤ q := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  have large : p ≤ (q-p)^2 := le_of_not_gt (fun h => bad (equal_of_short pq h))
  have strict := lt_of_le_of_ne large (prime_not_square _ _ (Nat.prime_nth_prime i))
  have dpos : 0 < q-p := Nat.sub_pos_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega))
  have realGap : Real.sqrt p < ((q-p : ℕ):ℝ) :=
    (Real.sqrt_lt' (by exact_mod_cast dpos)).mpr (by exact_mod_cast strict)
  rw [Nat.cast_sub pq] at realGap
  have natGap : p.sqrt < q-p := Nat.sqrt_lt.mpr (by simpa [sq] using strict)
  change (p:ℝ)+Real.sqrt p < q ∧ p+p.sqrt < q
  exact ⟨by linarith,by omega⟩

theorem at_most_one_prime {i : ℕ} (bad : exceptional i) :
    let p := Nat.nth Nat.Prime i
    ((Ioc p (p+p.sqrt)).filter Nat.Prime).card ≤ 1 := by
  let p := Nat.nth Nat.Prime i
  have h := (before_second bad).2
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,px⟩ := mem_filter.mp hx
  obtain ⟨hy,py⟩ := mem_filter.mp hy
  obtain ⟨lx,ux⟩ := mem_Ioc.mp hx
  obtain ⟨ly,uy⟩ := mem_Ioc.mp hy
  rcases lt_trichotomy x y with lt|eq|gt
  · have := second_le px py lx lt
    omega
  · exact eq
  · have := second_le py px ly gt
    omega

/-- An inequality for disjoint closed deficient windows transfers to all
unequal-residue starting primes with loss at most two. For fixed ε>0 the
published Theorem 3.2 of Järviniemi gives K = C X^(0.07+ε) for sufficiently
large X. Each window has at most one prime and therefore satisfies that
theorem's deficiency threshold. See https://arxiv.org/abs/2212.10965 . -/
theorem disjoint_bound_transfer (X : ℕ) (K : ℝ)
    (bound : ∀ P : Finset ℕ,
      (∀ p ∈ P, X ≤ p ∧ p ≤ 2*X ∧ ((Ioc p (p+p.sqrt)).filter Nat.Prime).card ≤ 1) →
      (∀ p ∈ P, ∀ q ∈ P, p < q → (p:ℝ)+Real.sqrt p < q) → (P.card : ℝ) ≤ K)
    (S : Finset ℕ) (spec : ∀ i ∈ S, X ≤ Nat.nth Nat.Prime i ∧ Nat.nth Nat.Prime i ≤ 2*X ∧ exceptional i) :
    (S.card : ℝ) ≤ 2*K := by
  classical
  let a := Nat.nth Nat.Prime
  have mono : StrictMono a := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have one (r : ℕ) : ((S.filter (fun i => i%2=r)).card : ℝ) ≤ K := by
    let T := S.filter (fun i => i%2=r)
    have ok := bound (T.image a) (by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      have h := spec i (mem_filter.mp hi).1
      exact ⟨h.1,h.2.1,at_most_one_prime h.2.2⟩) (by
      intro p hp q hq lt
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
      obtain ⟨hS,ri⟩ := mem_filter.mp hi
      obtain ⟨_,rj⟩ := mem_filter.mp hj
      have ij : i < j := mono.lt_iff_lt.mp lt
      have jump : a (i+2) ≤ a j := mono.monotone (by omega)
      exact ((before_second (spec i hS).2.2).1).trans_le (by exact_mod_cast jump))
    simpa [Finset.card_image_of_injective _ mono.injective,T] using ok
  have count := Finset.card_filter_add_card_filter_not (s := S) (p := fun i => i%2=0)
  have odd : S.filter (fun i => ¬i%2=0) = S.filter (fun i => i%2=1) := by
    ext i
    have parity : (¬ i%2=0) ↔ i%2=1 := by omega
    simp only [mem_filter,parity]
  rw [odd] at count
  have cast := congrArg (fun m : ℕ => (m:ℝ)) count
  push_cast at cast
  linarith [one 0,one 1]

end GapDisjoint

namespace GapRelative
open Real Finset Filter GapSeries GapChebyshev OMA.A283225Gap

/-- A coarse explicit lower bound for the prime counting function. -/
theorem pi_lower (n : ℕ) (hn : 1048576 ≤ n) :
    (n:ℝ)/4 ≤ (n.primeCounting:ℝ) * log n := by
  let x : ℝ := n
  have hx : 1048576 ≤ x := by dsimp [x]; exact_mod_cast hn
  have xp : 0 < x := by linarith
  have lg : 0 < log x := Real.log_pos (by linarith)
  have low := (div_le_iff₀ lg).mp (Chebyshev.pi_ge n)
  have smaller : log (x+1) ≤ 2*log x := by
    have h : x+1 ≤ x^2 := by nlinarith [sq_nonneg (x-2)]
    simpa [Real.log_pow] using Real.log_le_log (show 0 < x+1 by linarith) h
  have root : √x ≤ x := (sqrt_le_iff).mpr ⟨xp.le, by nlinarith [sq_nonneg (x-2)]⟩
  have l2 : (1/2:ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  change x*log 2-log (x+1) ≤ (n.primeCounting:ℝ)*log x at low
  change x/4 ≤ (n.primeCounting:ℝ)*log x
  linarith [mul_le_mul_of_nonneg_left l2 xp.le,log_sqrt_bound hx]

open Classical in
/-- The proportion of exceptional primes among all primes tends to zero. -/
theorem relative_density_zero :
    Tendsto (fun n : ℕ => ((((range (n+1)).filter (fun i =>
      Nat.nth Nat.Prime i ≤ n ∧ exceptional i)).card : ℝ)/(n.primeCounting:ℝ))) atTop (nhds 0) := by
  classical
  let count (n : ℕ) := (((range (n+1)).filter (fun i => Nat.nth Nat.Prime i ≤ n ∧ exceptional i)).card : ℝ)
  change Tendsto (fun n => count n / (n.primeCounting:ℝ)) atTop (nhds 0)
  have small := (isLittleO_log_rpow_atTop (show 0 < (1/2:ℝ) by norm_num)).tendsto_div_nhds_zero
  have limit : Tendsto (fun n : ℕ => 16*(log n/√(n:ℝ))) atTop (nhds 0) := by
    simpa [Function.comp_def,Real.sqrt_eq_rpow] using
      (small.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 16
  apply squeeze_zero' (g := fun n : ℕ => 16*(log n/√(n:ℝ))) _ _ limit
  · exact Eventually.of_forall fun _ => by dsimp [count]; positivity
  filter_upwards [eventually_ge_atTop 1048576] with n hn
  let x : ℝ := n
  have hx : 1048576 ≤ x := by dsimp [x]; exact_mod_cast hn
  have xp : 0 < x := by linarith
  have rp : 0 < √x := Real.sqrt_pos.mpr xp
  have pop : 0 < (n.primeCounting:ℝ) := by
    have h := pi_lower n hn
    change x/4 ≤ (n.primeCounting:ℝ)*log x at h
    exact pos_of_mul_pos_left (lt_of_lt_of_le (by positivity : 0 < x/4) h) (Real.log_nonneg (by linarith))
  have count_le : count n ≤ 4*√x := by
    have b := initial_count ((range (n+1)).filter (fun i => Nat.nth Nat.Prime i ≤ n ∧ exceptional i)) n
      (fun i hi => (mem_filter.mp hi).2)
    have r : (n.sqrt:ℝ) ≤ √x := (Real.le_sqrt (by positivity) xp.le).mpr
      (by dsimp only [x]; exact_mod_cast (show n.sqrt^2 ≤ n by simpa [sq] using Nat.sqrt_le n))
    have b' : count n ≤ 4*(n.sqrt:ℝ) := by dsimp only [count]; exact_mod_cast b
    linarith
  change count n/(n.primeCounting:ℝ) ≤ 16*(log x/√x)
  have h := mul_le_mul_of_nonneg_right count_le rp.le
  have low := pi_lower n hn
  change x/4 ≤ (n.primeCounting:ℝ)*log x at low
  calc
    _ ≤ (16*log x)/√x := (div_le_div_iff₀ pop rp).mpr (by nlinarith [Real.sq_sqrt xp.le])
    _ = _ := by ring

end GapRelative

end OMA.A283225Sharp

theorem OMA.solution : OMA.R_oeis_a283225_R2.H2 :=
  OMA.A283225Sharp.GapChebyshev.prime_pointwise
