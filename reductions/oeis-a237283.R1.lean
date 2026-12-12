import OMAStatements.S_oeis_a237283

-- Reduction oeis-a237283.R1 of the second Sun conjecture at A237253.
-- Credit: @Aranduil

/-!
For n up to 10000 we certify the entire assertion. No table of primes
is trusted. The integer with a bit at every b-th position is a geometric
series. For each small prime d, a similar geometric series marks all
composites divisible by d starting at twice d. The same sieve with
stride one supplies the small primes. In base B = 2^b the surviving
digits are now the prime indicators. Reducing the low p digits modulo
B-1 counts the primes below p exactly since B-1 exceeds the sieve bound.
Thus we can look up ranks backwards even for the three nested primes.
A union of bit shifts verifies all the requested sums at once.

For the infinite range, use blocks D <= n < 8D with D = 10000*8^j.
Take k in a shorter interval 1..L, L = 9500*4^j. The two inputs are
a lower count in the moving length L windows of the nested support and
an aggregate eighth moment bound on a centered cross-correlation.
Neither is established for arbitrary j. The choice of scales leaves
room for square-root fluctuations with a loss of the eighth root of D.
-/

namespace OMA.R_oeis_a237283_R1
open OMA.S_oeis_a237283


/-- The geometric series with stride d. -/
lemma geom (d n : ℕ) (hd : 0 < d) :
    (2^(d*(n+1))-1)/(2^d-1) = 1 + 2^d * ((2^(d*n)-1)/(2^d-1)) := by
  have hp : 1 < 2^d := Nat.one_lt_pow hd.ne' (by decide)
  have he (k : ℕ) : (2^d-1) ∣ 2^(d*k)-1 := by
    rw [pow_mul]
    simpa using Nat.sub_dvd_pow_sub_pow (2^d) 1 k
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^d-1 by omega)
  rw [Nat.mul_div_cancel' (he (n+1)),Nat.mul_add (2^d-1),mul_one,mul_left_comm _ (2^d),
    Nat.mul_div_cancel' (he n),Nat.mul_succ,pow_add]
  have hx : 0 < 2^(d*n) := by positivity
  rw [Nat.mul_sub_left_distrib,mul_one,mul_comm (2^d)]
  have := Nat.mul_le_mul_right (2^d) hx
  omega

lemma spaced (d n j : ℕ) (hd : 0 < d) (hj : j < d*n) :
    ((2^(d*n)-1)/(2^d-1)).testBit j = true ↔ d ∣ j := by
  induction n generalizing j with
  | zero => simp at hj
  | succ n ih =>
    rw [geom d n hd]
    by_cases h : j < d
    · have hmod : (1 + 2^d * ((2^(d*n)-1)/(2^d-1))) % 2^d = 1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.one_lt_pow hd.ne' (by decide))]
      have hz := congrArg (fun m : ℕ => m.testBit j) hmod
      simp only [Nat.testBit_mod_two_pow,h,decide_true,Bool.true_and] at hz
      rw [hz,show (1:ℕ) = 2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq]
      constructor
      · rintro rfl; exact dvd_zero d
      · intro hdj
        by_contra hn
        exact (Nat.not_le_of_lt h) (Nat.le_of_dvd (by omega) hdj)
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      rw [Nat.add_comm d i,Nat.testBit_add,Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (Nat.one_lt_pow hd.ne' (by decide)),zero_add]
      rw [Nat.mul_succ] at hj
      rw [ih i (by omega),Nat.dvd_add_left (dvd_refl d)]

lemma mark (b d n j : ℕ) (hb : 0 < b) (hd : 2 ≤ d) (hj : j < n) :
    (((2^(b*d*(n/d+1))-1)/(2^(b*d)-1)) <<< (b*(2*d))).testBit (b*j) = true ↔
      d ∣ j ∧ d < j := by
  have hdn := Nat.div_add_mod n d
  have hrem := Nat.mod_lt n (by omega : 0 < d)
  have hbound : b*(j-2*d) < b*d*(n/d+1) := by
    rw [mul_assoc, Nat.mul_succ]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hb
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    ← Nat.mul_sub_left_distrib,spaced _ _ _ (by positivity) hbound,
    Nat.mul_dvd_mul_iff_left hb]
  constructor
  · rintro ⟨hle,hp⟩
    have h2 := Nat.le_of_mul_le_mul_left hle hb
    exact ⟨(Nat.dvd_sub_iff_left h2 (dvd_mul_left d 2)).mp hp,by omega⟩
  · rintro ⟨hdj,hlt⟩
    have hle : 2*d ≤ j := by
      obtain ⟨t,rfl⟩ := hdj
      by_cases h : 2 ≤ t
      · rw [mul_comm];exact Nat.mul_le_mul_left _ h
      interval_cases t <;> simp at hlt
    exact ⟨Nat.mul_le_mul_left b hle, Nat.dvd_sub hdj (dvd_mul_left d 2)⟩

lemma marks (b n j : ℕ) (hb : 0 < b) (hj : j < n) (l : List ℕ)
    (hl : ∀ d ∈ l, 2 ≤ d) :
    (l.foldr (fun d v : ℕ => v |||
      (((2^(b*d*(n/d+1))-1)/(2^(b*d)-1)) <<< (b*(2*d)))) 0).testBit (b*j) = true ↔
      ∃ d ∈ l, d ∣ j ∧ d < j := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,
      mark b d n j hb (hl d (by simp)) hj, ih (fun m hm => hl m (by simp [hm]))]
    simp [or_comm]

set_option maxHeartbeats 800000 in
lemma sieve (b n s : ℕ) (hb : 0 < b) (hs : n ≤ s*s) (l : List ℕ)
    (hl : ∀ d ∈ l, 2 ≤ d) (hpall : ∀ d < s, d.Prime → d ∈ l) :
    let a := (2^(b*n)-1)/(2^b-1)
    let z := l.foldr (fun d v : ℕ => v |||
      (((2^(b*d*(n/d+1))-1)/(2^(b*d)-1)) <<< (b*(2*d)))) 0
    let x := a &&& (a ^^^ (z ||| 1 ||| 2^b))
    ∀ i < b*n, x.testBit i = true ↔ ∃ j, i = b*j ∧ j.Prime := by
  intro a z x i hi
  by_cases hd : b ∣ i
  · obtain ⟨j,rfl⟩ := hd
    have hj := Nat.lt_of_mul_lt_mul_left hi
    have ha : a.testBit (b*j) = true := (spaced b n _ hb hi).mpr (dvd_mul_right _ _)
    have hz : z.testBit (b*j) = true ↔ ∃ d ∈ l, d ∣ j ∧ d < j :=
      marks b n j hb hj l hl
    have h1 : (1:ℕ).testBit (b*j) = decide (j = 0) := by
      rw [show (1:ℕ) = 2^0 by rfl,Nat.testBit_two_pow]
      simp [hb.ne',eq_comm]
    have h2 : (2^b : ℕ).testBit (b*j) = decide (j = 1) := by
      rw [Nat.testBit_two_pow]
      have he : b = b*j ↔ j = 1 := by
        constructor
        · intro h
          apply Nat.eq_of_mul_eq_mul_left hb
          rwa [mul_one,eq_comm]
        · intro h;rw [h,mul_one]
      simp [he]
    have hx : x.testBit (b*j) = true ↔
        ¬ (∃ d ∈ l, d ∣ j ∧ d < j) ∧ j ≠ 0 ∧ j ≠ 1 := by
      unfold x
      rw [Nat.testBit_and,ha,Nat.testBit_xor,ha,Nat.testBit_or,Nat.testBit_or,h1,h2]
      rw [← hz]
      cases h : z.testBit (b*j) <;> simp
    rw [hx]
    constructor
    · rintro ⟨h,h0,h1⟩
      refine ⟨j,rfl,?_⟩
      by_contra hp
      have ha := Nat.minFac_sq_le_self (by omega : 0 < j) hp
      have hd := (Nat.minFac_prime h1).two_le
      have hub : j.minFac < s := by nlinarith
      exact h ⟨_,hpall _ hub (Nat.minFac_prime h1),Nat.minFac_dvd j,by nlinarith⟩
    · rintro ⟨k,hk,hp⟩
      obtain rfl := Nat.eq_of_mul_eq_mul_left hb hk
      refine ⟨?_,hp.ne_zero,hp.ne_one⟩
      rintro ⟨d,hm,hdiv,hlt⟩
      have hd := hl d hm
      have := (Nat.prime_def_lt.mp hp).2 d hlt hdiv
      omega
  · have ha : a.testBit i = false := Bool.eq_false_iff.mpr (mt (spaced b n i hb hi).mp hd)
    simp only [x,Nat.testBit_and,ha,Bool.false_and,Bool.false_eq_true,false_iff]
    rintro ⟨j,rfl,_⟩
    exact hd (dvd_mul_right _ _)

lemma lane (x b n : ℕ) (hb : 0 < b)
    (hx : ∀ i < b*n, x.testBit i = true ↔ ∃ j, i = b*j ∧ j.Prime)
    (k : ℕ) (hk : k < n) :
    x / (2^b)^k % (2^b) = if k.Prime then 1 else 0 := by
  rw [← pow_mul]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases hi : i < b
  · have hh : i+b*k < b*n := by
      have := Nat.mul_le_mul_left b hk
      rw [Nat.mul_succ] at this
      omega
    rw [decide_eq_true hi,Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [hx _ hh]
    have aux (j : ℕ) (h : i+b*k = b*j) : i = 0 ∧ k = j := by
      have hl := Nat.le_of_mul_le_mul_left (show b*k ≤ b*j by omega) hb
      have hu : j ≤ k := by
        by_contra! hlt
        have := Nat.mul_le_mul_left b hlt
        rw [Nat.mul_succ] at this
        omega
      obtain rfl : k = j := by omega
      exact ⟨by omega,rfl⟩
    constructor
    · rintro ⟨j,he,hp⟩
      obtain ⟨rfl,rfl⟩ := aux j he
      simp [hp]
    · intro h
      by_cases hp : k.Prime
      · rw [if_pos hp,show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq] at h
        exact ⟨k,by rw [←h,zero_add],hp⟩
      · simp [hp] at h
  · rw [decide_eq_false hi,Bool.false_and]
    symm
    apply Nat.testBit_lt_two_pow
    have := Nat.one_lt_pow (by omega : i ≠ 0) (by decide : 1 < 2)
    split <;> omega

lemma packed_rank (x b n : ℕ) (hb : 0 < b) (hs : n < 2^b - 1)
    (hx : ∀ i < b*n, x.testBit i = true ↔ ∃ j, i = b*j ∧ j.Prime)
    (k : ℕ) (hk : k ≤ n) :
    (x % 2^(b*k)) % (2^b-1) = Nat.count Nat.Prime k := by
  let B := 2^b
  have he : x % B^k ≡ Nat.count Nat.Prime k [MOD B-1] := by
    induction k with
    | zero => simp [Nat.ModEq, Nat.mod_one]
    | succ k ih =>
      rw [Nat.mod_pow_succ,Nat.count_succ]
      have h := lane x b n hb hx k hk
      change x / B^k % B = _ at h
      rw [h]
      have ho : B ≡ 1 [MOD B-1] := Nat.modEq_sub (by change 1 ≤ 2^b; omega)
      have hh := ho.pow k
      rw [one_pow] at hh
      refine (ih (by omega)).add ?_
      simpa only [one_mul] using hh.mul_right (if k.Prime then 1 else 0)
  rw [pow_mul]
  exact Eq.trans he (Nat.mod_eq_of_lt ((Nat.count_le Nat.Prime).trans_lt (hk.trans_lt hs)))

lemma selected (x b n : ℕ) (hb : 0 < b) (hs : n < 2^b - 1)
    (hx : ∀ i < b*n, x.testBit i = true ↔ ∃ j, i = b*j ∧ j.Prime)
    (p : ℕ) (hp : p < n) (hv : x.testBit (b*p) = true) :
    prime ((x % 2^(b*p)) % (2^b-1) + 1) = p ∧ p.Prime := by
  obtain ⟨j,hj,hpr⟩ := (hx (b*p) (Nat.mul_lt_mul_of_pos_left hp hb)).mp hv
  obtain rfl := Nat.eq_of_mul_eq_mul_left hb hj
  rw [packed_rank x b n hb hs hx p hp.le]
  exact ⟨Nat.nth_count hpr,hpr⟩

/-- A second use of the same sieve keeps only the prime strides. -/
lemma double_sieve (b n s t : ℕ) (hb : 0 < b) (hs : n ≤ s*s) (ht : s ≤ t*t) :
    let root := (2^s - 1) &&& ((2^s-1) ^^^
      ((List.range' 2 t).foldr (fun d v : ℕ => v |||
        (((2^(d*(s/d+1))-1)/(2^d-1)) <<< (2*d))) 0 ||| 1 ||| 2))
    let l := (List.range' 2 s).filter root.testBit
    let a := (2^(b*n)-1)/(2^b-1)
    let z := l.foldr (fun d v : ℕ => v |||
      (((2^(b*d*(n/d+1))-1)/(2^(b*d)-1)) <<< (b*(2*d)))) 0
    let x := a &&& (a ^^^ (z ||| 1 ||| 2^b))
    ∀ i < b*n, x.testBit i = true ↔ ∃ j, i = b*j ∧ j.Prime := by
  intro root l
  have mem (d v : ℕ) (hv : d < v) (hp : d.Prime) : d ∈ List.range' 2 v := by
    have := hp.two_le
    exact List.mem_range'.mpr ⟨d-2,by omega,by omega⟩
  have bd (v d : ℕ) (h : d ∈ List.range' 2 v) : 2 ≤ d := by
    obtain ⟨i,_,rfl⟩ := List.mem_range'.mp h
    omega
  apply sieve b n s hb hs l (fun d h => bd _ _ (List.mem_filter.mp h).1)
  intro d hd hp
  refine List.mem_filter.mpr ⟨mem _ _ hd hp,?_⟩
  have hr := sieve 1 s t (by decide) ht (List.range' 2 t) (bd t) (fun d => mem d t)
  simpa only [one_mul, pow_one, Nat.reduceSub, Nat.div_one] using
    (hr d (by simpa using hd)).mpr ⟨d,(one_mul d).symm,hp⟩

lemma translate (l : List ℕ) (f : ℕ → ℕ) (x i : ℕ) :
    (l.foldr (fun j v => v ||| (x <<< f j)) 0).testBit i = true ↔
      ∃ j ∈ l, f j ≤ i ∧ x.testBit (i-f j) = true := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq]
    simp [or_comm,ge_iff_le]

lemma cover (a c : List ℕ) (f g : ℕ → ℕ) (N : ℕ)
    (ha : ∀ p ∈ a, 0 < f p ∧ (prime (f p) + 2).Prime)
    (hc : ∀ r ∈ c, 0 < g r ∧ (prime (prime (prime (g r))) - 2).Prime)
    (hv : let x := a.foldr (fun p v => v ||| (1 <<< f p)) 0
          let y := c.foldr (fun r v => v ||| (x <<< g r)) 0
          ((y ||| (2^23-1)) &&& (2^(N+1)-1)) = 2^(N+1)-1)
    (n : ℕ) (hn : 22 < n) (hu : n ≤ N) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧
      (prime k + 2).Prime ∧ (prime (prime (prime m)) - 2).Prime := by
  have hh := congrArg (fun w : ℕ => w.testBit n) hv
  have hs : ¬ n < 23 := by omega
  have hu' : n < N+1 := by omega
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    hs,hu',decide_true,decide_false,Bool.or_false,Bool.and_true] at hh
  rw [translate] at hh
  obtain ⟨r,hr,hg,hx⟩ := hh
  rw [translate] at hx
  obtain ⟨p,hp,hf,he⟩ := hx
  have hz : n - g r - f p = 0 := by
    rw [show (1:ℕ) = 2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq] at he
    exact he.symm
  exact ⟨f p,g r,(ha p hp).1,(hc r hr).1,by omega,(ha p hp).2,(hc r hr).2⟩

lemma band {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

set_option maxHeartbeats 800000 in
lemma check_pairs (x b n : ℕ) (hb : 0 < b) (hs : n < 2^b - 1)
    (hx : ∀ i < b*n, x.testBit i = true ↔ ∃ j, i = b*j ∧ j.Prime)
    (a c : List ℕ) (N : ℕ)
    (check : let good := fun p : ℕ => decide (p < n) && x.testBit (b*p)
             let f := fun p : ℕ => (x % 2^(b*p)) % (2^b-1) + 1
             let g := fun p => f (f (f p))
             let k := a.foldr (fun p v => v ||| (1 <<< f p)) 0
             let t := c.foldr (fun r v => v ||| (k <<< g r)) 0
             (a.all (fun p => good p && good (p+2)) &&
               c.all (fun r => good r && good (r-2) && good (f r) && good (f (f r))) &&
               (((t ||| (2^23-1)) &&& (2^(N+1)-1)) == 2^(N+1)-1)) = true)
    (y : ℕ) (hy : 22 < y) (hu : y ≤ N) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ y = k + m ∧
      (prime k + 2).Prime ∧ (prime (prime (prime m)) - 2).Prime := by
  let f := fun p : ℕ => (x % 2^(b*p)) % (2^b-1) + 1
  let good := fun p : ℕ => decide (p < n) && x.testBit (b*p)
  have gen (p : ℕ) (hp : good p = true) : prime (f p) = p ∧ p.Prime := by
    obtain ⟨hl,ht⟩ := band hp
    exact selected x b n hb hs hx p (of_decide_eq_true hl) ht
  obtain ⟨hp,hq⟩ := band check
  obtain ⟨ha,hc⟩ := band hp
  refine cover a c f (fun p => f (f (f p))) N ?_ ?_ (eq_of_beq hq) y hy hu
  · intro p h
    obtain ⟨hp,ht⟩ := band (List.all_eq_true.mp ha p h)
    refine ⟨Nat.succ_pos _,?_⟩
    rw [(gen p hp).1]
    exact (gen (p+2) ht).2
  · intro r h
    obtain ⟨hk,ht⟩ := band (List.all_eq_true.mp hc r h)
    obtain ⟨hrr,hr⟩ := band hk
    obtain ⟨h0,h1⟩ := band hrr
    refine ⟨Nat.succ_pos _,?_⟩
    rw [(gen _ ht).1,(gen _ hr).1,(gen _ h0).1]
    exact (gen _ h1).2

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem initial (y : ℕ) (hy : 22 < y) (hu : y ≤ 10000) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ y = k + m ∧
      (prime k + 2).Prime ∧ (prime (prime (prime m)) - 2).Prime := by
  refine check_pairs _ 20 675000 (by decide) (by decide)
    (double_sieve 20 675000 822 29 (by decide) (by decide) (by decide))
    [101,4967,7547,13337,19697,23369,27239,32909,36791,44027,49937,56921,60089,67271,70619,77687,81929,87011,93557,311,15269,52067,95231,25169,41609,78779,6689,55331,65717,18119,29669,88661,1481,45821,8597,37547,76157,63311,47351,85199,16061,67757,94847,35279,11057,56531,74159,95801,27917,59627,197,87221,7877,49277,22109,1319,17747,33809,60659,71711,79691,38669,53087,96179,25601,80747,42221,1061,8231,94649,85619,45119,57899,70571,12251,33347,96587,809,14627,21557,74099,36341,85427,67217,1607,9419,28751,46439,96797,6269,14447,22481,30869,52181,64919,18311,39839,82757,93239,68111,56267,84389,98297,44267,89669,26711,32939,75401,5,65927,1619,53267,9011,38567,49031,76421,16649,60899,89819,179,5849,29567,41387,77261,96329,20021,69491,9437,56039,16229,23537,32141,44087,64451,80909,86291,137,11069,21059,41981,52859,89597,2711,72101,63389,97169,14249,27059,39341,49547,87179,6959,31121,60761,76541,95087,15329,24107,45137,67427,82037,821,22859,32297,53609,59441,87719,33767,37571,70001,95987,2789,6449,35507,46679,78437,3,18917,48539,88799,97379,11831,25301,26879,40847,55217,58439,71387,76001,659,19139,40637,63647,71471,80231,4229,12041,45341,49919,69029,83399,92177,97547,9281,17207,33329,51419,64661,347,9431,17597,73607,95789,1277,31769,36011,41141,42407,48869,55817,63839,80681,98711,4019,7127,21017,27281,58787,84857,99719,461,15971,31151,74411,94307,11,5879,9461,24371,34511,42461,50891,71549,79811,431,7307,15581,18047,22637,23561,28349,52289,57269,65447,81371,87251,88811,97367,4547,10529,32801,34031,58391,68279,80447,80471,90071,93701,239,617,21647,27539,42569,46049,46817,55439,57791,71261,72671,92861,96821,98321,1667,2141,9767,11171,28307,50129,58229,65699,77267,78977,97607,100799,4649,9719,11117,16361,16901,21599,26111,38459,39239,52541,56477,61469,84347,86351,17,227,5639,22277,30011,33587,41759,42281,45587,64301,72251,73061,74609,76649,83639,86111,87587,90527,521,599,3929,4517,9341,10937,17291,28277,34499,35591,43577,48479,51341,54419,58109,59357,62969,65729,75167,84221,91151,93761,94949,97001,102077,29,149,7457,8969,12539,14081,17657,18059,21191,27791,31511,36779,39827,44621,47807,49331,49409,51239,56909,64577,64877,71327,82721,95957,97859,41,71,281,827,1019,1151,1871,4337,9239,12917,14867,20981,23669,23687,26729,27581,28547,33071,37811,49667,50261,57191,63029,63689,65519,67139,68447,68711,85667,87557,88337,89897,94439]
    [5,31,1063,1153,3001,3259,4273,4549,5869,6661,8221,9859,20773,20899,22093,28573,43651,52711,54013,57193,63391,68821,81931,85093,91081,97843,102679,103069,111271,119551,121609,132949,146989,157771,160483,166669,167119,169009,181501,184489,192583,193813,199039,205663,235891,254041,257689,265249,311569,318211,351751,383101,389563,390193,397303,406633,419599,429139,431869,436483,440683,454579,487651,492619,499129,514639,517459,521179,522829,553099,563041,588649,588949,604651,616393,618349,621241,632329,674761] 10000 ?_ y hy hu
  decide +kernel


/-- In a block with scale D count the nested upper twin indices among the L
arguments immediately below n. Only the nested-prime sequence occurs here. -/
def H1 : Prop :=
  ∀ j : ℕ, let D := 10000 * 8^j
           let L := 9500 * 4^j
           let T := fun m => if (prime (prime (prime m)) - 2).Prime then 1 else (0 : ℕ)
           ∀ n ∈ Finset.Ico D (8*D), 550*3^j ≤ ∑ k ∈ Finset.Icc 1 L, T (n-k)

/-- Aggregate eighth-moment bound for a centered correlation.
For fixed j there is one inequality, independent of the target index.
A is the number of lower twins at the first L prime indices.
R compares L times the correlation with the product of the two counts. -/
def H2 : Prop :=
  ∀ j : ℕ, let D := 10000 * 8^j
           let L := 9500 * 4^j
           let S := Finset.Icc 1 L
           let U := fun k => if (prime k + 2).Prime then 1 else (0 : ℕ)
           let T := fun m => if (prime (prime (prime m)) - 2).Prime then 1 else (0 : ℕ)
           let A := ∑ k ∈ S, U k
           let R := fun n => Nat.dist (L * ∑ k ∈ S, U k * T (n-k)) (A * ∑ k ∈ S, T (n-k))
           (∑ n ∈ Finset.Ico D (8*D), (R n)^8) < (A * (550*3^j))^8

lemma block (n : ℕ) (hn : 10000 ≤ n) :
    ∃ j : ℕ, n ∈ Finset.Ico (10000*8^j) (8*(10000*8^j)) := by
  have he : ∃ j : ℕ, n < 10000 * 8^j := by
    have := Nat.lt_two_pow_self (n := n)
    exact ⟨n, by have := Nat.pow_le_pow_left (by decide : 2 ≤ 8) n;omega⟩
  let k := Nat.find he
  have hs : n < 10000*8^k := Nat.find_spec he
  have hk : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega,pow_zero] at hs
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have ht := Nat.find_min he (show j < k by omega)
  rw [hj,pow_succ] at hs
  exact ⟨j,Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩

lemma bound (j n L : ℕ) (S I : Finset ℕ) (U T : ℕ → ℕ)
    (hn : n ∈ I)
    (h1 : 550*3^j ≤ ∑ k ∈ S, T (n-k))
    (h2 : let A := ∑ k ∈ S, U k
          let R := fun y => Nat.dist (L * ∑ k ∈ S, U k * T (y-k)) (A * ∑ k ∈ S, T (y-k))
          (∑ y ∈ I, (R y)^8) < (A * (550*3^j))^8) :
    ∃ k ∈ S, U k * T (n-k) ≠ 0 := by
  let A := ∑ k ∈ S, U k
  let R := fun y => Nat.dist (L * ∑ k ∈ S, U k * T (y-k)) (A * ∑ k ∈ S, T (y-k))
  have hs : (R n)^8 < (A * (550*3^j))^8 :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun y => (R y)^8)
      (fun _ _ => Nat.zero_le _) hn) h2
  by_contra! h
  have hh : R n = A * ∑ k ∈ S, T (n-k) := by
    unfold R
    rw [Finset.sum_eq_zero h,mul_zero,Nat.dist_zero_left]
  rw [hh] at hs
  exact (not_lt_of_ge (Nat.pow_le_pow_left (Nat.mul_le_mul_left A h1) 8)) hs

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237283.main := by
  intro h1 h2 n hn
  by_cases hb : n ≤ 10000
  · exact initial n hn hb
  obtain ⟨j,hj⟩ := block n (by omega)
  let L : ℕ := 9500*4^j
  let U := fun k => if (prime k + 2).Prime then 1 else (0 : ℕ)
  let T := fun m => if (prime (prime (prime m)) - 2).Prime then 1 else (0 : ℕ)
  obtain ⟨k,hk,h⟩ := bound j n L (Finset.Icc 1 L) _ U T hj (h1 j n hj) (h2 j)
  obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hk
  have hl : L < n := by
    have := Nat.pow_le_pow_left (by decide : 4 ≤ 8) j
    have := (Finset.mem_Ico.mp hj).1
    have : 0 < 8^j := by positivity
    unfold L
    omega
  refine ⟨k,n-k,hk1,by omega,by omega,?_,?_⟩
  · by_contra hp
    simp [U,hp] at h
  · by_contra hp
    simp [T,hp] at h

end OMA.R_oeis_a237283_R1
