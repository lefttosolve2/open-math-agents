import OMAReductions.R_OeisA167918_conjecture1_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Count

/-!
# Proof of step `OeisA167918.conjecture1.R1.H1` (the checked range)

The single witness `n = 2940` serves every `M ≤ 2940`.

* `P 2940 = 26801` and `P 2941 = 26813`, so `S 2940 = 53614`.
* `P 5463 = 53611` and `P 5464 = 53617`, so `S 5463 = 107228 = 2 * S 2940`.
* `S` is strictly increasing on indices `≥ 1` (the primes are infinite, so `Nat.nth Nat.Prime` is
  strictly monotone). Hence every `k` with `2940 < k < 5463` has `S 2940 < S k < 2 * S 2940`, so
  `S 2940` does not divide `S k`, and `a 2940 = 5463` by the definition of `a` as an infimum.

The four values of `Nat.nth Nat.Prime` come from `Nat.nth_count` and the prime counts
`Nat.count Nat.Prime 26801 = 2939`, `… 26813 = 2940`, `… 53611 = 5462`, `… 53617 = 5463`.
These counts are evaluated by the kernel with `decide +kernel`, in eight segments; every recursive
function it evaluates is a `Nat.rec` on a length, a halving depth or a fuel argument (plus the
structural `Nat.factorial` for the constant `232!`). The primality test used there is proved
equivalent to `Nat.Prime` below `232 * 232 = 53824`:
for `n ≤ 232` it is plain trial division, and for `232 < n ≤ 53824` it runs Euclid's algorithm
(with fuel, proved equal to `Nat.gcd`) on `n` and `232!` and checks that the result is `1`;
a composite `n` in that range has its least prime factor `≤ 232`, which divides `232!`, while a
prime `n > 232` is coprime to `232!`.
-/

namespace OMA.A167918C1H1

/-- Trial division: `tdv n k d` is `true` iff no `m` with `d ≤ m < d + k` and `m * m ≤ n`
divides `n`. -/
noncomputable def tdv (n : ℕ) (k : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih d => decide (n < d * d) || (decide (n % d ≠ 0) && ih (d + 1))) k

theorem tdv_iff (n : ℕ) (k : ℕ) : ∀ d, tdv n k d = true ↔
    ∀ m, d ≤ m → m < d + k → m * m ≤ n → n % m ≠ 0 := by
  induction k with
  | zero =>
    intro d
    constructor
    · intro _ m h1 h2
      exfalso
      omega
    · intro _
      rfl
  | succ k ih =>
    intro d
    show (decide (n < d * d) || (decide (n % d ≠ 0) && tdv n k (d + 1))) = true ↔ _
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨h1, h2⟩) m hdm hmk hmn
      · exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul hdm hdm)) (Nat.not_lt.mpr hmn)
      · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
        · exact h1
        · exact h2 m hlt (by omega) hmn
    · intro h
      by_cases hd : n < d * d
      · exact Or.inl hd
      · right
        exact ⟨h d (Nat.le_refl d) (by omega) (Nat.not_lt.mp hd),
          fun m hm1 hm2 hm3 => h m (by omega) (by omega) hm3⟩

theorem tdv_prime (n : ℕ) : (Nat.ble 2 n && tdv n n 2) = true ↔ Nat.Prime n := by
  rw [Nat.prime_def_le_sqrt, Bool.and_eq_true, Nat.ble_eq, tdv_iff]
  apply and_congr_right
  intro h2
  constructor
  · intro h m hm hms hdvd
    have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
    exact h m hm (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_self m) hmm) (by omega)) hmm
      (Nat.mod_eq_zero_of_dvd hdvd)
  · intro h m hm _ hmm hmod
    exact h m hm (Nat.le_sqrt.mpr hmm) (Nat.dvd_of_mod_eq_zero hmod)

/-- Euclid's algorithm with fuel `k`; it computes `Nat.gcd m n` whenever `m < k`
(see `gcdF_eq`), since the first argument strictly decreases at every step. -/
noncomputable def gcdF (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ n => n)
    (fun _ ih m n => cond (Nat.beq m 0) n (ih (Nat.mod n m) m)) k

theorem gcdF_eq (k : ℕ) : ∀ m n, m < k → gcdF k m n = Nat.gcd m n := by
  induction k with
  | zero =>
    intro m n h
    exact absurd h (Nat.not_lt_zero m)
  | succ k ih =>
    intro m n h
    show cond (Nat.beq m 0) n (gcdF k (Nat.mod n m) m) = Nat.gcd m n
    cases hm : Nat.beq m 0 with
    | true =>
      rw [Nat.beq_eq] at hm
      subst hm
      rw [cond_true, Nat.gcd_zero_left]
    | false =>
      have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hm
      have hlt : n % m < m := Nat.mod_lt n (Nat.pos_of_ne_zero hm0)
      show gcdF k (n % m) m = Nat.gcd m n
      rw [ih (n % m) m (by omega), ← Nat.gcd_rec]

/-- `232!`, written out. -/
def F232 : ℕ := 415798210832770977015571637026261943061848522604312624113370066788694260962277358924812122018540899189453160012306216996159585953169430580992217533416996218355769692228520181107693452987433346106108354577759088747652027298991897698378108675855550345084116012553381493679397220592936761668902813894894999677516082875409398242248834435266509874044408860014177472808390130551065070522666947759308800000000000000000000000000000000000000000000000000000000

theorem F232_eq : F232 = Nat.factorial 232 := by decide +kernel

/-- Primality test, correct for `n ≤ 53824 = 232 * 232` (see `isPrimeB_iff`). -/
noncomputable def isPrimeB (n : ℕ) : Bool :=
  Nat.ble 2 n && cond (Nat.ble n 232) (tdv n n 2) (Nat.beq (gcdF (n + 1) n F232) 1)

theorem isPrimeB_iff (n : ℕ) (hn : n ≤ 53824) : isPrimeB n = true ↔ Nat.Prime n := by
  unfold isPrimeB
  cases hb : Nat.ble n 232 with
  | true => exact tdv_prime n
  | false =>
    have h232 : ¬ n ≤ 232 := fun h => by
      rw [Nat.ble_eq_true_of_le h] at hb
      exact Bool.noConfusion hb
    show (Nat.ble 2 n && Nat.beq (gcdF (n + 1) n F232) 1) = true ↔ Nat.Prime n
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, gcdF_eq (n + 1) n F232 (Nat.lt_succ_self n),
      F232_eq]
    constructor
    · rintro ⟨h2, hg⟩
      by_contra hnp
      have hmf := Nat.minFac_sq_le_self (by omega) hnp
      rw [sq] at hmf
      have hle : Nat.minFac n ≤ 232 := by
        by_contra h
        have h' : 233 ≤ Nat.minFac n := by omega
        have := Nat.le_trans (Nat.mul_le_mul h' h') hmf
        omega
      have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial (Nat.minFac_pos n) hle)
      rw [hg, Nat.dvd_one, Nat.minFac_eq_one_iff] at hd
      omega
    · intro hp
      refine ⟨hp.two_le, ?_⟩
      have hnd : ¬ n ∣ Nat.factorial 232 := by
        rw [hp.dvd_factorial]
        exact h232
      exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd

theorem ite_eq_cond (m : ℕ) (hm : m ≤ 53824) :
    (if Nat.Prime m then 1 else 0) = cond (isPrimeB m) 1 0 := by
  cases h : isPrimeB m with
  | false =>
    have hp : ¬ Nat.Prime m := fun hp => by
      rw [(isPrimeB_iff m hm).mpr hp] at h
      exact Bool.noConfusion h
    rw [if_neg hp]
    rfl
  | true =>
    rw [if_pos ((isPrimeB_iff m hm).mp h)]
    rfl

/-- Number of `m` with `a ≤ m < a + len` and `isPrimeB m`, by linear recursion on `len`. -/
noncomputable def cntP (a : ℕ) (len : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => acc + cond (isPrimeB (a + k)) 1 0) len

theorem count_eq (a : ℕ) (len : ℕ) (h : a + len ≤ 53825) :
    Nat.count Nat.Prime (a + len) = Nat.count Nat.Prime a + cntP a len := by
  induction len with
  | zero => rfl
  | succ k ih =>
    have hs : cntP a (k + 1) = cntP a k + cond (isPrimeB (a + k)) 1 0 := rfl
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega), hs, ite_eq_cond (a + k) (by omega),
      Nat.add_assoc]

/-- Number of `m` with `a ≤ m < a + 2 ^ k` and `isPrimeB m`, by halving (depth `k`). -/
noncomputable def cntT (a : ℕ) (k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun b => cond (isPrimeB b) 1 0)
    (fun j ih b => ih b + ih (b + 2 ^ j)) k a

theorem count_eqT (k : ℕ) : ∀ a, a + 2 ^ k ≤ 53825 →
    Nat.count Nat.Prime (a + 2 ^ k) = Nat.count Nat.Prime a + cntT a k := by
  induction k with
  | zero =>
    intro a h
    have hs : cntT a 0 = cond (isPrimeB a) 1 0 := rfl
    rw [pow_zero, Nat.count_succ, hs, ite_eq_cond a (by omega)]
  | succ j ih =>
    intro a h
    have hs : cntT a (j + 1) = cntT a j + cntT (a + 2 ^ j) j := rfl
    have hp : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; omega
    have hpos : 0 < 2 ^ j := pow_pos (by norm_num) j
    rw [hp] at h
    rw [hs, hp, ← Nat.add_assoc a (2 ^ j) (2 ^ j), ih (a + 2 ^ j) (by omega), ih a (by omega),
      Nat.add_assoc]

theorem stepT {a k c x b y : ℕ} (hx : Nat.count Nat.Prime a = x) (hc : cntT a k = c)
    (hb : a + 2 ^ k = b) (hy : x + c = y) (hbd : b ≤ 53825) : Nat.count Nat.Prime b = y := by
  subst hb hy
  rw [count_eqT k a hbd, hx, hc]

theorem stepP {a len c x b y : ℕ} (hx : Nat.count Nat.Prime a = x) (hc : cntP a len = c)
    (hb : a + len = b) (hy : x + c = y) (hbd : b ≤ 53825) : Nat.count Nat.Prime b = y := by
  subst hb hy
  rw [count_eq a len hbd, hx, hc]

theorem seg0 : cntT 0 14 = 1900 := by decide +kernel

theorem cnt16384 : Nat.count Nat.Prime 16384 = 1900 :=
  stepT (Nat.count_zero _) seg0 rfl rfl (by norm_num)

theorem seg1 : cntT 16384 13 = 825 := by decide +kernel

theorem cnt24576 : Nat.count Nat.Prime 24576 = 2725 :=
  stepT cnt16384 seg1 rfl rfl (by norm_num)

theorem seg2 : cntP 24576 2225 = 214 := by decide +kernel

theorem cnt26801 : Nat.count Nat.Prime 26801 = 2939 :=
  stepP cnt24576 seg2 rfl rfl (by norm_num)

theorem seg3 : cntP 26801 12 = 1 := by decide +kernel

theorem cnt26813 : Nat.count Nat.Prime 26813 = 2940 :=
  stepP cnt26801 seg3 rfl rfl (by norm_num)

theorem seg4 : cntT 26813 14 = 1570 := by decide +kernel

theorem cnt43197 : Nat.count Nat.Prime 43197 = 4510 :=
  stepT cnt26813 seg4 rfl rfl (by norm_num)

theorem seg5 : cntT 43197 13 = 746 := by decide +kernel

theorem cnt51389 : Nat.count Nat.Prime 51389 = 5256 :=
  stepT cnt43197 seg5 rfl rfl (by norm_num)

theorem seg6 : cntP 51389 2222 = 206 := by decide +kernel

theorem cnt53611 : Nat.count Nat.Prime 53611 = 5462 :=
  stepP cnt51389 seg6 rfl rfl (by norm_num)

theorem seg7 : cntP 53611 6 = 1 := by decide +kernel

theorem cnt53617 : Nat.count Nat.Prime 53617 = 5463 :=
  stepP cnt53611 seg7 rfl rfl (by norm_num)

theorem prime_of (n : ℕ) (hn : n ≤ 53824) (h : isPrimeB n = true) : Nat.Prime n :=
  (isPrimeB_iff n hn).mp h

theorem nth_of {n i : ℕ} (hc : Nat.count Nat.Prime n = i) (hp : Nat.Prime n) :
    Nat.nth Nat.Prime i = n := by
  rw [← hc]
  exact Nat.nth_count hp

theorem P2940 : OeisA167918.P 2940 = 26801 :=
  nth_of cnt26801 (prime_of 26801 (by norm_num) (by decide +kernel))

theorem P2941 : OeisA167918.P 2941 = 26813 :=
  nth_of cnt26813 (prime_of 26813 (by norm_num) (by decide +kernel))

theorem P5463 : OeisA167918.P 5463 = 53611 :=
  nth_of cnt53611 (prime_of 53611 (by norm_num) (by decide +kernel))

theorem P5464 : OeisA167918.P 5464 = 53617 :=
  nth_of cnt53617 (prime_of 53617 (by norm_num) (by decide +kernel))

theorem S2940 : OeisA167918.S 2940 = 53614 := by
  show OeisA167918.P 2940 + OeisA167918.P 2941 = 53614
  rw [P2940, P2941]

theorem S5463 : OeisA167918.S 5463 = 107228 := by
  show OeisA167918.P 5463 + OeisA167918.P 5464 = 107228
  rw [P5463, P5464]

theorem P_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : OeisA167918.P i < OeisA167918.P j := by
  show Nat.nth Nat.Prime (i - 1) < Nat.nth Nat.Prime (j - 1)
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (show i - 1 < j - 1 by omega)

theorem S_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : OeisA167918.S i < OeisA167918.S j := by
  show OeisA167918.P i + OeisA167918.P (i + 1) < OeisA167918.P j + OeisA167918.P (j + 1)
  exact Nat.add_lt_add (P_lt hi hij) (P_lt (by omega) (by omega))

theorem a2940 : OeisA167918.a 2940 = 5463 := by
  have hl : IsLeast { k : ℕ | k > 2940 ∧ OeisA167918.S 2940 ∣ OeisA167918.S k } 5463 := by
    constructor
    · simp only [Set.mem_ofPred_eq]
      refine ⟨by norm_num, ?_⟩
      rw [S2940, S5463]
      exact ⟨2, by norm_num⟩
    · intro k hk
      simp only [Set.mem_ofPred_eq] at hk
      obtain ⟨hk1, hk2⟩ := hk
      by_contra hk
      rw [not_le] at hk
      have h1 : OeisA167918.S 2940 < OeisA167918.S k := S_lt (by norm_num) hk1
      have h2 : OeisA167918.S k < OeisA167918.S 5463 := S_lt (by omega) hk
      rw [S2940] at h1 hk2
      rw [S5463] at h2
      obtain ⟨c, hc⟩ := hk2
      rw [hc] at h1 h2
      omega
  have ha : OeisA167918.a 2940 =
      sInf { k : ℕ | k > 2940 ∧ OeisA167918.S 2940 ∣ OeisA167918.S k } := by
    unfold OeisA167918.a
    exact if_neg (by norm_num)
  rw [ha, hl.csInf_eq]

end OMA.A167918C1H1

theorem OMA.solution : OMA.R_OeisA167918_conjecture1_R1.H1 := by
  intro M hM
  refine ⟨2940, hM, by norm_num, by norm_num, ?_⟩
  rw [OMA.A167918C1H1.a2940, OMA.A167918C1H1.S5463, OMA.A167918C1H1.S2940]
