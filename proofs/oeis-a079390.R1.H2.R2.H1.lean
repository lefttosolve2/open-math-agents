import OMAReductions.R_oeis_a079390_R1_H2_R2

/-!
# Finite verification of odd record positions in A079390

An earlier twin start p certifies the whole interval up to D whenever
D(D+2)² ≤ (p(p+2))². We chain overlapping intervals using Lucas certificates,
then large-order certificates in ZMod and a quadratic algebra. Finally we
check the five possible least factors near the cube root of P(P+2) for
P = 40883037 · 2^23456 - 1.
-/

open OMA.S_oeis_a079390 OMA.R_oeis_a079390_R1_H2_R2

namespace OMA.A079390Finite

private def OddRecordsThrough (B : ℕ) : Prop :=
  ∀ n, 2 < n → n ≤ B → n % 2 = 1 →
    (∀ m, 1 ≤ m → m < n → a m < a n) → n.Prime ∧ (n + 2).Prime

/-- Extend the prefix using one certified pair. -/
private theorem extendBound {p B D : ℕ} (hB : OddRecordsThrough B)
    (hp : 2 < p) (hpB : p ≤ B) (hl : p.Prime) (hr : (p + 2).Prime)
    (hD : D * (D + 2) ^ 2 ≤ (p * (p + 2)) ^ 2) : OddRecordsThrough D := by
  intro n hn hnD ho hrec
  by_cases hnB : n ≤ B
  · exact hB n hn hnB ho hrec
  by_contra hnt
  have hle : n * (n + 2) ^ 2 ≤ D * (D + 2) ^ 2 :=
    Nat.mul_le_mul hnD (Nat.pow_le_pow_left (Nat.add_le_add_right hnD 2) 2)
  exact (not_lt_of_ge (hle.trans hD))
    (earlierTwinBoundOfRecord hn ho hnt hp (hpB.trans_lt (lt_of_not_ge hnB)) hl hr hrec)

private theorem oddRecordsThroughEleven : OddRecordsThrough 11 := by
  intro n hn hB hodd hrecord
  interval_cases n <;> (try norm_num at hodd) <;> norm_num
  all_goals
    have h := hrecord 5 (by decide) (by decide)
    norm_num [a] at h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- Overlapping intervals certified by nine twin pairs cover every odd position up to 10^9. -/
private theorem oddRecordsThroughBillion : OddRecordsThrough 1000000000 := by
  refine extendBound (p := 6000101) (B := 812490009) ?_ (by decide) (by decide)
    (by norm_num) (by norm_num) (by decide)
  refine extendBound (p := 4812419) (B := 4813303) ?_ (by decide) (by decide)
    (by norm_num) (by norm_num) (by decide)
  refine extendBound (p := 102761) (B := 102819) ?_ (by decide) (by decide)
    (by norm_num) (by norm_num) (by decide)
  refine extendBound (p := 5741) (B := 5744) ?_ (by decide) (by decide)
    (by norm_num) (by norm_num) (by decide)
  refine extendBound (p := 659) (B := 711) ?_ (by decide) (by decide)
    (by norm_num) (by norm_num) (by decide)
  refine extendBound (p := 137) (B := 143) ?_ (by decide) (by decide)
    (by norm_num) (by norm_num) (by decide)
  refine extendBound (p := 41) (B := 45) ?_ (by decide) (by decide)
    (by norm_num) (by norm_num) (by decide)
  refine extendBound (p := 17) (B := 25) ?_ (by decide) (by decide)
    (by norm_num) (by norm_num) (by decide)
  exact extendBound (p := 11) oddRecordsThroughEleven (by decide) (by decide)
    (by norm_num) (by norm_num) (by decide)

private theorem primeListFactor {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hpr : ∀ p ∈ fs, p.Prime) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => simp [hq.not_dvd_one] at hd
  | cons p rest ih =>
    rcases hq.dvd_mul.mp (by simpa using hd) with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hpr p (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hpr r (List.mem_cons_of_mem p hr)) h))

private theorem primeCertificate (p g : ℕ) (fs : List ℕ)
    (hfac : fs.prod = p - 1) (hpr : ∀ q ∈ fs, q.Prime)
    (hfull : (g : ZMod p) ^ (p - 1) = 1)
    (hproper : ∀ q ∈ fs, (g : ZMod p) ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) hfull
  intro q hq hd
  exact hproper q (primeListFactor hq fs hpr (hfac.symm ▸ hd))

/- The following Lucas certificates list a base and the complete factorization of `p - 1`.
   Modular exponentiation in `reduce_mod_char` checks each certificate in the kernel. -/

private theorem prime249749947 : Nat.Prime 249749947 := by
  refine primeCertificate 249749947 3 [2, 3, 3, 3, 19, 243421] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

private theorem prime998999789 : Nat.Prime 998999789 := by
  refine primeCertificate 998999789 2 [2, 2, 249749947] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> (first | exact prime249749947 | norm_num)
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

private theorem prime998999791 : Nat.Prime 998999791 := by
  refine primeCertificate 998999791 12 [2, 3, 5, 3251, 10243] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

private theorem prime997999999847 : Nat.Prime 997999999847 := by
  refine primeCertificate 997999999847 5 [2, 43, 71, 139, 271, 4339] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

private theorem prime815359477 : Nat.Prime 815359477 := by
  refine primeCertificate 815359477 2 [2, 2, 3, 23, 29, 101869] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
private theorem prime997999999849 : Nat.Prime 997999999849 := by
  refine primeCertificate 997999999849 11 [2, 2, 2, 3, 3, 17, 815359477] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> (first | exact prime815359477 | norm_num)
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

private theorem prime44568149 : Nat.Prime 44568149 := by
  refine primeCertificate 44568149 2 [2, 2, 19, 41, 14303] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

private theorem prime9959999999995319 : Nat.Prime 9959999999995319 := by
  refine primeCertificate 9959999999995319 7 [2, 7, 13, 23, 197, 271, 44568149] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> (first | exact prime44568149 | norm_num)
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

private theorem prime30869719 : Nat.Prime 30869719 := by
  refine primeCertificate 30869719 3 [2, 3, 11, 19, 103, 239] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

private theorem prime9959999999995321 : Nat.Prime 9959999999995321 := by
  refine primeCertificate 9959999999995321 14 [2, 2, 2, 3, 5, 11, 244429, 30869719] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> (first | exact prime30869719 | norm_num)
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

/-- Three more certified twin pairs extend the verified interval to `10^21`. -/
private theorem oddRecordsThroughSextillion : OddRecordsThrough (10 ^ 21) := by
  refine extendBound (p := 9959999999995319) (B := 9959999999995319) ?_ (by decide) (by decide)
    prime9959999999995319 prime9959999999995321 (by decide)
  refine extendBound (p := 997999999847) (B := 997999999847) ?_ (by decide) (by decide)
    prime997999999847 prime997999999849 (by decide)
  exact extendBound (p := 998999789) oddRecordsThroughBillion (by decide) (by decide)
    prime998999789 prime998999791 (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime59434324199 : Nat.Prime 59434324199 := by
  refine primeCertificate 59434324199 17 [2, 43, 21773, 31741] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime814963453416689 : Nat.Prime 814963453416689 := by
  refine primeCertificate 814963453416689 3 [2, 2, 2, 2, 857, 59434324199] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime59434324199⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime899999999999999997017 : Nat.Prime 899999999999999997017 := by
  refine primeCertificate 899999999999999997017 3 [2, 2, 2, 31, 61, 73, 814963453416689] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime814963453416689⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime69077773 : Nat.Prime 69077773 := by
  refine primeCertificate 69077773 2 [2, 2, 3, 3, 3, 3, 213203] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime2013893394043 : Nat.Prime 2013893394043 := by
  refine primeCertificate 2013893394043 2 [2, 3, 43, 113, 69077773] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime69077773⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime3191489361702127649 : Nat.Prime 3191489361702127649 := by
  refine primeCertificate 3191489361702127649 3 [2, 2, 2, 2, 2, 49523, 2013893394043] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime2013893394043⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime899999999999999997019 : Nat.Prime 899999999999999997019 := by
  refine primeCertificate 899999999999999997019 3 [2, 3, 47, 3191489361702127649] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime3191489361702127649⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime2437657 : Nat.Prime 2437657 := by
  refine primeCertificate 2437657 5 [2, 2, 2, 3, 13, 13, 601] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime2845811 : Nat.Prime 2845811 := by
  refine primeCertificate 2845811 6 [2, 5, 11, 41, 631] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime22766489 : Nat.Prime 22766489 := by
  refine primeCertificate 22766489 3 [2, 2, 2, 2845811] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime2845811⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime45532979 : Nat.Prime 45532979 := by
  refine primeCertificate 45532979 2 [2, 22766489] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, prime22766489⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime7999999999999999999999999391 : Nat.Prime 7999999999999999999999999391 := by
  refine primeCertificate 7999999999999999999999999391 13 [2, 5, 53, 181, 14369, 52289, 2437657, 45532979] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime2437657, prime45532979⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime32387720901931 : Nat.Prime 32387720901931 := by
  refine primeCertificate 32387720901931 3 [2, 3, 3, 3, 5, 227, 5297, 99761] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime906856185254069 : Nat.Prime 906856185254069 := by
  refine primeCertificate 906856185254069 2 [2, 2, 7, 32387720901931] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime32387720901931⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime4211093705257129381643 : Nat.Prime 4211093705257129381643 := by
  refine primeCertificate 4211093705257129381643 2 [2, 7, 17, 109, 179, 906856185254069] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime906856185254069⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime7999999999999999999999999393 : Nat.Prime 7999999999999999999999999393 := by
  refine primeCertificate 7999999999999999999999999393 10 [2, 2, 2, 2, 2, 3, 7, 11, 257, 4211093705257129381643] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime4211093705257129381643⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime42909483989 : Nat.Prime 42909483989 := by
  refine primeCertificate 42909483989 2 [2, 2, 7, 3011, 508961] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime171452869457 : Nat.Prime 171452869457 := by
  refine primeCertificate 171452869457 3 [2, 2, 2, 2, 11, 11699, 83269] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime109903754128388313833 : Nat.Prime 109903754128388313833 := by
  refine primeCertificate 109903754128388313833 3 [2, 2, 2, 17, 29, 162529, 171452869457] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime171452869457⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime273522975929978118161925601750547 : Nat.Prime 273522975929978118161925601750547 := by
  refine primeCertificate 273522975929978118161925601750547 2 [2, 29, 42909483989, 109903754128388313833] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, prime42909483989, prime109903754128388313833⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime9999999999999999999999999999999998321 : Nat.Prime 9999999999999999999999999999999998321 := by
  refine primeCertificate 9999999999999999999999999999999998321 3 [2, 2, 2, 2, 5, 457, 273522975929978118161925601750547] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime273522975929978118161925601750547⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime6237251 : Nat.Prime 6237251 := by
  refine primeCertificate 6237251 2 [2, 5, 5, 5, 61, 409] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime12474503 : Nat.Prime 12474503 := by
  refine primeCertificate 12474503 5 [2, 6237251] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, prime6237251⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime477263359 : Nat.Prime 477263359 := by
  refine primeCertificate 477263359 6 [2, 3, 3, 11, 13, 157, 1181] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime41999175593 : Nat.Prime 41999175593 := by
  refine primeCertificate 41999175593 3 [2, 2, 2, 11, 477263359] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime477263359⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime11526214522512916139 : Nat.Prime 11526214522512916139 := by
  refine primeCertificate 11526214522512916139 2 [2, 11, 12474503, 41999175593] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, prime12474503, prime41999175593⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime27017439049049258211084690037 : Nat.Prime 27017439049049258211084690037 := by
  refine primeCertificate 27017439049049258211084690037 2 [2, 2, 3, 157, 271, 4591, 11526214522512916139] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime11526214522512916139⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime9999999999999999999999999999999998323 : Nat.Prime 9999999999999999999999999999999998323 := by
  refine primeCertificate 9999999999999999999999999999999998323 2 [2, 3, 2693, 22907, 27017439049049258211084690037] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime27017439049049258211084690037⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

private theorem oddRecordsThroughTenPow49 : OddRecordsThrough (10 ^ 49) := by
  refine extendBound (p := 9999999999999999999999999999999998321) (B := 9999999999999999999999999999999998321) ?_ (by decide) (by decide)
    prime9999999999999999999999999999999998321 prime9999999999999999999999999999999998323 (by decide)
  refine extendBound (p := 7999999999999999999999999391) (B := 7999999999999999999999999391) ?_ (by decide) (by decide)
    prime7999999999999999999999999391 prime7999999999999999999999999393 (by decide)
  exact extendBound (p := 899999999999999997017) oddRecordsThroughSextillion (by decide) (by decide)
    prime899999999999999997017 prime899999999999999997019 (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime34769227 : Nat.Prime 34769227 := by
  refine primeCertificate 34769227 5 [2, 3, 911, 6361] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime2642461253 : Nat.Prime 2642461253 := by
  refine primeCertificate 2642461253 2 [2, 2, 19, 34769227] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime34769227⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime15854767519 : Nat.Prime 15854767519 := by
  refine primeCertificate 15854767519 3 [2, 3, 2642461253] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, prime2642461253⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime5959423 : Nat.Prime 5959423 := by
  refine primeCertificate 5959423 10 [2, 3, 3, 7, 47297] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime685131024619 : Nat.Prime 685131024619 := by
  refine primeCertificate 685131024619 2 [2, 3, 3, 3, 2129, 5959423] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime5959423⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1437757 : Nat.Prime 1437757 := by
  refine primeCertificate 1437757 6 [2, 2, 3, 119813] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime2808131332804361 : Nat.Prime 2808131332804361 := by
  refine primeCertificate 2808131332804361 13 [2, 2, 2, 5, 89, 139, 3947, 1437757] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime1437757⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime8999999999999999999999999999999999999999999899367 : Nat.Prime 8999999999999999999999999999999999999999999899367 := by
  refine primeCertificate 8999999999999999999999999999999999999999999899367 5 [2, 7, 43, 47, 53, 151, 1303, 15854767519, 685131024619, 2808131332804361] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime15854767519, prime685131024619, prime2808131332804361⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime21483149 : Nat.Prime 21483149 := by
  refine primeCertificate 21483149 2 [2, 2, 19, 67, 4219] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime4867651900421 : Nat.Prime 4867651900421 := by
  refine primeCertificate 4867651900421 2 [2, 2, 5, 11329, 21483149] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime21483149⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime6831491 : Nat.Prime 6831491 := by
  refine primeCertificate 6831491 2 [2, 5, 683149] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime3448957 : Nat.Prime 3448957 := by
  refine primeCertificate 3448957 5 [2, 2, 3, 7, 19, 2161] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime690343233121 : Nat.Prime 690343233121 := by
  refine primeCertificate 690343233121 14 [2, 2, 2, 2, 2, 3, 3, 5, 139, 3448957] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime3448957⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime62336532432766757841095969 : Nat.Prime 62336532432766757841095969 := by
  refine primeCertificate 62336532432766757841095969 3 [2, 2, 2, 2, 2, 59, 7001, 6831491, 690343233121] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime6831491, prime690343233121⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1765977386070912233278548790423222367163181 : Nat.Prime 1765977386070912233278548790423222367163181 := by
  refine primeCertificate 1765977386070912233278548790423222367163181 7 [2, 2, 3, 5, 97, 4867651900421, 62336532432766757841095969] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime4867651900421, prime62336532432766757841095969⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime8999999999999999999999999999999999999999999899369 : Nat.Prime 8999999999999999999999999999999999999999999899369 := by
  refine primeCertificate 8999999999999999999999999999999999999999999899369 7 [2, 2, 2, 3, 17, 12491, 1765977386070912233278548790423222367163181] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime1765977386070912233278548790423222367163181⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

private theorem oddRecordsThroughTenPow65 : OddRecordsThrough (10 ^ 65) := by
  exact extendBound (p := 8999999999999999999999999999999999999999999899367) oddRecordsThroughTenPow49 (by decide) (by decide)
    prime8999999999999999999999999999999999999999999899367 prime8999999999999999999999999999999999999999999899369 (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime47549100607 : Nat.Prime 47549100607 := by
  refine primeCertificate 47549100607 3 [2, 3, 7, 17, 151, 441029] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime25374361 : Nat.Prime 25374361 := by
  refine primeCertificate 25374361 19 [2, 2, 2, 3, 5, 11, 47, 409] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime152246167 : Nat.Prime 152246167 := by
  refine primeCertificate 152246167 3 [2, 3, 25374361] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, prime25374361⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime140478853 : Nat.Prime 140478853 := by
  refine primeCertificate 140478853 14 [2, 2, 3, 61, 191911] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime39154799153 : Nat.Prime 39154799153 := by
  refine primeCertificate 39154799153 5 [2, 2, 2, 2, 7, 29, 419, 28771] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime14535044896681 : Nat.Prime 14535044896681 := by
  refine primeCertificate 14535044896681 47 [2, 2, 2, 3, 3, 5, 7, 7, 11, 2297, 32611] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime3730898132923979496431369639964071398709 : Nat.Prime 3730898132923979496431369639964071398709 := by
  refine primeCertificate 3730898132923979496431369639964071398709 2 [2, 2, 19, 157, 3911, 140478853, 39154799153, 14535044896681] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime140478853, prime39154799153, prime14535044896681⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime236597535103404611070102295951929823218075574650795203 : Nat.Prime 236597535103404611070102295951929823218075574650795203 := by
  refine primeCertificate 236597535103404611070102295951929823218075574650795203 2 [2, 17, 12251, 152246167, 3730898132923979496431369639964071398709] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime152246167, prime3730898132923979496431369639964071398709⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime89999999999999999999999999999999999999999999999999999999999905769 : Nat.Prime 89999999999999999999999999999999999999999999999999999999999905769 := by
  refine primeCertificate 89999999999999999999999999999999999999999999999999999999999905769 3 [2, 2, 2, 47549100607, 236597535103404611070102295951929823218075574650795203] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime47549100607, prime236597535103404611070102295951929823218075574650795203⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime4297621 : Nat.Prime 4297621 := by
  refine primeCertificate 4297621 18 [2, 2, 3, 5, 41, 1747] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime2210059 : Nat.Prime 2210059 := by
  refine primeCertificate 2210059 3 [2, 3, 3, 3, 40927] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime92822479 : Nat.Prime 92822479 := by
  refine primeCertificate 92822479 3 [2, 3, 7, 2210059] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime2210059⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime371289917 : Nat.Prime 371289917 := by
  refine primeCertificate 371289917 2 [2, 2, 92822479] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, prime92822479⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime400993110361 : Nat.Prime 400993110361 := by
  refine primeCertificate 400993110361 11 [2, 2, 2, 3, 3, 3, 5, 371289917] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime371289917⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime4202479 : Nat.Prime 4202479 := by
  refine primeCertificate 4202479 6 [2, 3, 3, 7, 33353] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime54047303 : Nat.Prime 54047303 := by
  refine primeCertificate 54047303 5 [2, 43, 73, 8609] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime2522027 : Nat.Prime 2522027 := by
  refine primeCertificate 2522027 2 [2, 13, 97001] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1207209189616389371 : Nat.Prime 1207209189616389371 := by
  refine primeCertificate 1207209189616389371 2 [2, 5, 167, 2087, 137339, 2522027] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime2522027⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime15906266022452097714389642493032807362573 : Nat.Prime 15906266022452097714389642493032807362573 := by
  refine primeCertificate 15906266022452097714389642493032807362573 2 [2, 2, 3, 3, 11, 263, 557, 4202479, 54047303, 1207209189616389371] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime4202479, prime54047303, prime1207209189616389371⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime89999999999999999999999999999999999999999999999999999999999905771 : Nat.Prime 89999999999999999999999999999999999999999999999999999999999905771 := by
  refine primeCertificate 89999999999999999999999999999999999999999999999999999999999905771 2 [2, 3, 3, 5, 191, 191, 4297621, 400993110361, 15906266022452097714389642493032807362573] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime4297621, prime400993110361, prime15906266022452097714389642493032807362573⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

private theorem oddRecordsThroughTenPow86 : OddRecordsThrough (10 ^ 86) := by
  exact extendBound (p := 89999999999999999999999999999999999999999999999999999999999905769) oddRecordsThroughTenPow65 (by decide) (by decide)
    prime89999999999999999999999999999999999999999999999999999999999905769 prime89999999999999999999999999999999999999999999999999999999999905771 (by decide)

private theorem primeDvdFactorPowers {q : ℕ} (hq : q.Prime) (fs : List (ℕ × ℕ))
    (hpr : ∀ f ∈ fs, f.1.Prime) (hd : q ∣ (fs.map fun f => f.1 ^ f.2).prod) :
    ∃ f ∈ fs, q = f.1 := by
  induction fs with
  | nil => simp [hq.not_dvd_one] at hd
  | cons f rest ih =>
    rcases hq.dvd_mul.mp (by simpa using hd) with h | h
    · exact ⟨f, by simp, (Nat.prime_dvd_prime_iff_eq hq (hpr f (by simp))).mp
        (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨g, hg, hqg⟩ := ih (fun g hg => hpr g (List.mem_cons_of_mem f hg)) h
      exact ⟨g, List.mem_cons_of_mem f hg, hqg⟩

/-- Lucas certificate with repeated factors encoded by exponents. -/
private theorem primePowerCertificate (p g : ℕ) (fs : List (ℕ × ℕ))
    (hfac : (fs.map fun f => f.1 ^ f.2).prod = p - 1) (hpr : ∀ f ∈ fs, f.1.Prime)
    (hfull : (g : ZMod p) ^ (p - 1) = 1)
    (hproper : ∀ f ∈ fs, (g : ZMod p) ^ ((p - 1) / f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) hfull
  intro q hq hd
  obtain ⟨f, hf, rfl⟩ := primeDvdFactorPowers hq fs hpr (hfac.symm ▸ hd)
  exact hproper f hf

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime3513481 : Nat.Prime 3513481 := by
  refine primePowerCertificate 3513481 17 [(2, 3), (3, 1), (5, 1), (19, 1), (23, 1), (67, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime10473391 : Nat.Prime 10473391 := by
  refine primePowerCertificate 10473391 3 [(2, 1), (3, 2), (5, 1), (116371, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime2045730013 : Nat.Prime 2045730013 := by
  refine primePowerCertificate 2045730013 2 [(2, 2), (3, 1), (1747, 1), (97583, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime21078090976126058146418441 : Nat.Prime 21078090976126058146418441 := by
  refine primePowerCertificate 21078090976126058146418441 3 [(2, 3), (5, 1), (7, 1), (3513481, 1), (10473391, 1), (2045730013, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime3513481, prime10473391, prime2045730013⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1760287 : Nat.Prime 1760287 := by
  refine primePowerCertificate 1760287 3 [(2, 1), (3, 1), (11, 1), (149, 1), (179, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime90903549348725425765141971718789151 : Nat.Prime 90903549348725425765141971718789151 := by
  refine primePowerCertificate 90903549348725425765141971718789151 7 [(2, 1), (5, 2), (7, 2), (1760287, 1), (21078090976126058146418441, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime1760287, prime21078090976126058146418441⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime127765067 : Nat.Prime 127765067 := by
  refine primePowerCertificate 127765067 5 [(2, 1), (11, 1), (13, 1), (446731, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime2996488902854049279971617692540105867388134187 : Nat.Prime 2996488902854049279971617692540105867388134187 := by
  refine primePowerCertificate 2996488902854049279971617692540105867388134187 3 [(2, 1), (3, 1), (43, 1), (127765067, 1), (90903549348725425765141971718789151, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime127765067, prime90903549348725425765141971718789151⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime89729405595764169633094383061933445671109402181882033505947828824240103806856840871937 : Nat.Prime 89729405595764169633094383061933445671109402181882033505947828824240103806856840871937 := by
  refine primePowerCertificate 89729405595764169633094383061933445671109402181882033505947828824240103806856840871937 3 [(2, 131), (11, 1), (2996488902854049279971617692540105867388134187, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, prime2996488902854049279971617692540105867388134187⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime2664029 : Nat.Prime 2664029 := by
  refine primePowerCertificate 2664029 2 [(2, 2), (19, 1), (35053, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime21312233 : Nat.Prime 21312233 := by
  refine primePowerCertificate 21312233 3 [(2, 3), (2664029, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, prime2664029⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime60705163 : Nat.Prime 60705163 := by
  refine primePowerCertificate 60705163 2 [(2, 1), (3, 2), (7, 1), (481787, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime607051631 : Nat.Prime 607051631 := by
  refine primePowerCertificate 607051631 14 [(2, 1), (5, 1), (60705163, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, prime60705163⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime94439906343451285139 : Nat.Prime 94439906343451285139 := by
  refine primePowerCertificate 94439906343451285139 2 [(2, 1), (103349, 1), (752651, 1), (607051631, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime607051631⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime31165169093338924095871 : Nat.Prime 31165169093338924095871 := by
  refine primePowerCertificate 31165169093338924095871 11 [(2, 1), (3, 1), (5, 1), (11, 1), (94439906343451285139, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime94439906343451285139⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime12855071277958626088913061823 : Nat.Prime 12855071277958626088913061823 := by
  refine primePowerCertificate 12855071277958626088913061823 5 [(2, 1), (3, 1), (7, 2), (23, 1), (61, 1), (31165169093338924095871, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime31165169093338924095871⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1052137747 : Nat.Prime 1052137747 := by
  refine primePowerCertificate 1052137747 2 [(2, 1), (3, 2), (11, 1), (941, 1), (5647, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime89729405595764169633094383061933445671109402181882033505947828824240103806856840871939 : Nat.Prime 89729405595764169633094383061933445671109402181882033505947828824240103806856840871939 := by
  refine primePowerCertificate 89729405595764169633094383061933445671109402181882033505947828824240103806856840871939 2 [(2, 1), (3, 84), (13, 1), (21312233, 1), (1052137747, 1), (12855071277958626088913061823, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime21312233, prime1052137747, prime12855071277958626088913061823⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

private theorem oddRecordsThroughTenPow114 : OddRecordsThrough (10 ^ 114) := by
  exact extendBound (p := 89729405595764169633094383061933445671109402181882033505947828824240103806856840871937) oddRecordsThroughTenPow86 (by decide) (by decide)
    prime89729405595764169633094383061933445671109402181882033505947828824240103806856840871937 prime89729405595764169633094383061933445671109402181882033505947828824240103806856840871939 (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1235497 : Nat.Prime 1235497 := by
  refine primePowerCertificate 1235497 5 [(2, 3), (3, 1), (51479, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime3430006539353 : Nat.Prime 3430006539353 := by
  refine primePowerCertificate 3430006539353 3 [(2, 3), (163, 1), (2129, 1), (1235497, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime1235497⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1099767340747434349787441 : Nat.Prime 1099767340747434349787441 := by
  refine primePowerCertificate 1099767340747434349787441 3 [(2, 4), (5, 1), (7, 1), (31, 1), (47, 1), (392969, 1), (3430006539353, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime3430006539353⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime3146707 : Nat.Prime 3146707 := by
  refine primePowerCertificate 3146707 2 [(2, 1), (3, 2), (59, 1), (2963, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime45774831637 : Nat.Prime 45774831637 := by
  refine primePowerCertificate 45774831637 7 [(2, 2), (3, 2), (47, 1), (59, 1), (61, 1), (7517, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime457748316371 : Nat.Prime 457748316371 := by
  refine primePowerCertificate 457748316371 2 [(2, 1), (5, 1), (45774831637, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, prime45774831637⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime247776151318100845504260734082914246835790742479 : Nat.Prime 247776151318100845504260734082914246835790742479 := by
  refine primePowerCertificate 247776151318100845504260734082914246835790742479 3 [(2, 1), (3, 1), (131, 1), (199, 1), (3146707, 1), (457748316371, 1), (1099767340747434349787441, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime3146707, prime457748316371, prime1099767340747434349787441⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime191109719 : Nat.Prime 191109719 := by
  refine primePowerCertificate 191109719 11 [(2, 1), (1289, 1), (74131, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem primeTwinForTenPow151 : Nat.Prime
    882083823942929007367495810024365336774287301235751256817162680975315315324134559673595115095571646684933176426497 := by
  refine primePowerCertificate 882083823942929007367495810024365336774287301235751256817162680975315315324134559673595115095571646684933176426497 3 [(2, 177), (47, 1), (2069, 1), (191109719, 1), (247776151318100845504260734082914246835790742479, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime191109719, prime247776151318100845504260734082914246835790742479⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1205932789 : Nat.Prime 1205932789 := by
  refine primePowerCertificate 1205932789 2 [(2, 2), (3, 2), (79, 1), (424027, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime2218916331761 : Nat.Prime 2218916331761 := by
  refine primePowerCertificate 2218916331761 11 [(2, 4), (5, 1), (23, 1), (1205932789, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime1205932789⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime266269959811321 : Nat.Prime 266269959811321 := by
  refine primePowerCertificate 266269959811321 13 [(2, 3), (3, 1), (5, 1), (2218916331761, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime2218916331761⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime3914572427 : Nat.Prime 3914572427 := by
  refine primePowerCertificate 3914572427 2 [(2, 1), (401, 1), (643, 1), (7591, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime18265058291153279 : Nat.Prime 18265058291153279 := by
  refine primePowerCertificate 18265058291153279 7 [(2, 1), (11, 1), (89, 1), (2383, 1), (3914572427, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime3914572427⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime2334692613642529970494512742871897951 : Nat.Prime 2334692613642529970494512742871897951 := by
  refine primePowerCertificate 2334692613642529970494512742871897951 7 [(2, 1), (5, 2), (9601, 1), (266269959811321, 1), (18265058291153279, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime266269959811321, prime18265058291153279⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime3374617 : Nat.Prime 3374617 := by
  refine primePowerCertificate 3374617 5 [(2, 3), (3, 1), (7, 1), (53, 1), (379, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime13498469 : Nat.Prime 13498469 := by
  refine primePowerCertificate 13498469 2 [(2, 2), (3374617, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, prime3374617⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime87235080021301970644326417998212876402806217542015663571 : Nat.Prime 87235080021301970644326417998212876402806217542015663571 := by
  refine primePowerCertificate 87235080021301970644326417998212876402806217542015663571 3 [(2, 1), (3, 1), (5, 1), (7, 1), (53, 1), (1721, 1), (144511, 1), (13498469, 1), (2334692613642529970494512742871897951, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime13498469, prime2334692613642529970494512742871897951⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem primeTwinPlusTwoForTenPow151 : Nat.Prime
    882083823942929007367495810024365336774287301235751256817162680975315315324134559673595115095571646684933176426499 := by
  refine primePowerCertificate 882083823942929007367495810024365336774287301235751256817162680975315315324134559673595115095571646684933176426499 7 [(2, 1), (3, 114), (7, 1), (293, 1), (87235080021301970644326417998212876402806217542015663571, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime87235080021301970644326417998212876402806217542015663571⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime9935257 : Nat.Prime 9935257 := by
  refine primePowerCertificate 9935257 5 [(2, 3), (3, 1), (503, 1), (823, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime28613540161 : Nat.Prime 28613540161 := by
  refine primePowerCertificate 28613540161 11 [(2, 6), (3, 2), (5, 1), (9935257, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime9935257⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1294303 : Nat.Prime 1294303 := by
  refine primePowerCertificate 1294303 3 [(2, 1), (3, 1), (23, 1), (83, 1), (113, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime49965273013 : Nat.Prime 49965273013 := by
  refine primePowerCertificate 49965273013 2 [(2, 2), (3, 1), (3217, 1), (1294303, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime1294303⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1011553 : Nat.Prime 1011553 := by
  refine primePowerCertificate 1011553 10 [(2, 5), (3, 1), (41, 1), (257, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime10115531 : Nat.Prime 10115531 := by
  refine primePowerCertificate 10115531 2 [(2, 1), (5, 1), (1011553, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, prime1011553⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime38297400367 : Nat.Prime 38297400367 := by
  refine primePowerCertificate 38297400367 3 [(2, 1), (3, 1), (631, 1), (10115531, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime10115531⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1302111612479 : Nat.Prime 1302111612479 := by
  refine primePowerCertificate 1302111612479 13 [(2, 1), (17, 1), (38297400367, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, prime38297400367⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1263803 : Nat.Prime 1263803 := by
  refine primePowerCertificate 1263803 2 [(2, 1), (631901, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime7979424657461 : Nat.Prime 7979424657461 := by
  refine primePowerCertificate 7979424657461 2 [(2, 2), (5, 1), (315691, 1), (1263803, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime1263803⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime31847407 : Nat.Prime 31847407 := by
  refine primePowerCertificate 31847407 3 [(2, 1), (3, 1), (41, 1), (129461, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime11846279981791 : Nat.Prime 11846279981791 := by
  refine primePowerCertificate 11846279981791 3 [(2, 1), (3, 2), (5, 1), (4133, 1), (31847407, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime31847407⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime71077679890747 : Nat.Prime 71077679890747 := by
  refine primePowerCertificate 71077679890747 2 [(2, 1), (3, 1), (11846279981791, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, prime11846279981791⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime966198226443447937028288301629 : Nat.Prime 966198226443447937028288301629 := by
  refine primePowerCertificate 966198226443447937028288301629 2 [(2, 2), (347, 1), (1409, 1), (8681, 1), (800687, 1), (71077679890747, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime71077679890747⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1932396452886895874056576603259 : Nat.Prime 1932396452886895874056576603259 := by
  refine primePowerCertificate 1932396452886895874056576603259 2 [(2, 1), (966198226443447937028288301629, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, prime966198226443447937028288301629⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1013224448799248293174245506810619780388414469341437541135889727738731 : Nat.Prime 1013224448799248293174245506810619780388414469341437541135889727738731 := by
  refine primePowerCertificate 1013224448799248293174245506810619780388414469341437541135889727738731 6 [(2, 1), (5, 1), (101, 1), (49965273013, 1), (1302111612479, 1), (7979424657461, 1), (1932396452886895874056576603259, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime49965273013, prime1302111612479, prime7979424657461, prime1932396452886895874056576603259⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem primeTwinForTenPow202 : Nat.Prime
    73634961964261184181529045892637446421031123324720675820212508710955294432807172963364660042306182001114846846461792218008213239954784512519836425781249 := by
  refine primePowerCertificate 73634961964261184181529045892637446421031123324720675820212508710955294432807172963364660042306182001114846846461792218008213239954784512519836425781249 3 [(2, 236), (23, 1), (28613540161, 1), (1013224448799248293174245506810619780388414469341437541135889727738731, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, prime28613540161, prime1013224448799248293174245506810619780388414469341437541135889727738731⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime10564643 : Nat.Prime 10564643 := by
  refine primePowerCertificate 10564643 2 [(2, 1), (11, 1), (29, 2), (571, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime97883273 : Nat.Prime 97883273 := by
  refine primePowerCertificate 97883273 3 [(2, 3), (2393, 1), (5113, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime2863577 : Nat.Prime 2863577 := by
  refine primePowerCertificate 2863577 3 [(2, 3), (29, 1), (12343, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime8397962674769 : Nat.Prime 8397962674769 := by
  refine primePowerCertificate 8397962674769 3 [(2, 4), (631, 1), (2789, 1), (298247, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime48271489454572213 : Nat.Prime 48271489454572213 := by
  refine primePowerCertificate 48271489454572213 2 [(2, 2), (3, 1), (479, 1), (8397962674769, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime8397962674769⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime30816248647476481324680825337 : Nat.Prime 30816248647476481324680825337 := by
  refine primePowerCertificate 30816248647476481324680825337 5 [(2, 3), (3, 1), (7, 1), (1327, 1), (2863577, 1), (48271489454572213, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime2863577, prime48271489454572213⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime560165379781871191974555521284200527 : Nat.Prime 560165379781871191974555521284200527 := by
  refine primePowerCertificate 560165379781871191974555521284200527 5 [(2, 1), (379, 1), (23981, 1), (30816248647476481324680825337, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime30816248647476481324680825337⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime19226089226654867922763453784524350395785101573237846102788441009767 : Nat.Prime 19226089226654867922763453784524350395785101573237846102788441009767 := by
  refine primePowerCertificate 19226089226654867922763453784524350395785101573237846102788441009767 5 [(2, 1), (3, 1), (89, 1), (389, 1), (203227, 1), (786211, 1), (10564643, 1), (97883273, 1), (560165379781871191974555521284200527, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime10564643, prime97883273, prime560165379781871191974555521284200527⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem primeTwinPlusTwoForTenPow202 : Nat.Prime
    73634961964261184181529045892637446421031123324720675820212508710955294432807172963364660042306182001114846846461792218008213239954784512519836425781251 := by
  refine primePowerCertificate 73634961964261184181529045892637446421031123324720675820212508710955294432807172963364660042306182001114846846461792218008213239954784512519836425781251 2 [(2, 1), (3, 75), (5, 55), (31, 2), (179, 1), (233, 1), (283, 1), (19226089226654867922763453784524350395785101573237846102788441009767, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime19226089226654867922763453784524350395785101573237846102788441009767⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1844827 : Nat.Prime 1844827 := by
  refine primePowerCertificate 1844827 3 [(2, 1), (3, 1), (307471, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1689861533 : Nat.Prime 1689861533 := by
  refine primePowerCertificate 1689861533 2 [(2, 2), (229, 1), (1844827, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, prime1844827⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime61435541 : Nat.Prime 61435541 := by
  refine primePowerCertificate 61435541 2 [(2, 2), (5, 1), (37, 1), (61, 1), (1361, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1059148726841 : Nat.Prime 1059148726841 := by
  refine primePowerCertificate 1059148726841 3 [(2, 3), (5, 1), (431, 1), (61435541, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime61435541⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime21743611 : Nat.Prime 21743611 := by
  refine primePowerCertificate 21743611 2 [(2, 1), (3, 1), (5, 1), (7, 1), (47, 1), (2203, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1522052771 : Nat.Prime 1522052771 := by
  refine primePowerCertificate 1522052771 2 [(2, 1), (5, 1), (7, 1), (21743611, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime21743611⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1033777 : Nat.Prime 1033777 := by
  refine primePowerCertificate 1033777 5 [(2, 4), (3, 3), (2393, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime6727820717 : Nat.Prime 6727820717 := by
  refine primePowerCertificate 6727820717 2 [(2, 2), (1627, 1), (1033777, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, prime1033777⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1144657 : Nat.Prime 1144657 := by
  refine primePowerCertificate 1144657 7 [(2, 4), (3, 2), (7949, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime52654223 : Nat.Prime 52654223 := by
  refine primePowerCertificate 52654223 5 [(2, 1), (23, 1), (1144657, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, prime1144657⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime105308447 : Nat.Prime 105308447 := by
  refine primePowerCertificate 105308447 5 [(2, 1), (52654223, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, prime52654223⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime245368681511 : Nat.Prime 245368681511 := by
  refine primePowerCertificate 245368681511 7 [(2, 1), (5, 1), (233, 1), (105308447, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime105308447⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime540799503899 : Nat.Prime 540799503899 := by
  refine primePowerCertificate 540799503899 2 [(2, 1), (3697, 1), (4289, 1), (17053, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime12105521087032126511 : Nat.Prime 12105521087032126511 := by
  refine primePowerCertificate 12105521087032126511 7 [(2, 1), (5, 1), (757, 1), (2957, 1), (540799503899, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime540799503899⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime12049731249479325267323619684703666510468409460378555521 : Nat.Prime 12049731249479325267323619684703666510468409460378555521 := by
  refine primePowerCertificate 12049731249479325267323619684703666510468409460378555521 6 [(2, 7), (5, 1), (619, 1), (1522052771, 1), (6727820717, 1), (245368681511, 1), (12105521087032126511, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime1522052771, prime6727820717, prime245368681511, prime12105521087032126511⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem primeTwinForThreeTimesTenPow202 : Nat.Prime
    79868525542943783724512293614321222332103946725194366970165891196022730966534966086510546305519931926167262846461792218008213239954784512519836425781249 := by
  refine primePowerCertificate 79868525542943783724512293614321222332103946725194366970165891196022730966534966086510546305519931926167262846461792218008213239954784512519836425781249 3 [(2, 244), (131, 1), (1689861533, 1), (1059148726841, 1), (12049731249479325267323619684703666510468409460378555521, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, prime1689861533, prime1059148726841, prime12049731249479325267323619684703666510468409460378555521⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime22689379 : Nat.Prime 22689379 := by
  refine primePowerCertificate 22689379 2 [(2, 1), (3, 2), (83, 1), (15187, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime49567549 : Nat.Prime 49567549 := by
  refine primePowerCertificate 49567549 6 [(2, 2), (3, 1), (223, 1), (18523, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1933471 : Nat.Prime 1933471 := by
  refine primePowerCertificate 1933471 3 [(2, 1), (3, 4), (5, 1), (7, 1), (11, 1), (31, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime61445708381 : Nat.Prime 61445708381 := by
  refine primePowerCertificate 61445708381 2 [(2, 2), (5, 1), (7, 1), (227, 1), (1933471, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime1933471⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime122891416763 : Nat.Prime 122891416763 := by
  refine primePowerCertificate 122891416763 2 [(2, 1), (61445708381, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, prime61445708381⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime1271521 : Nat.Prime 1271521 := by
  refine primePowerCertificate 1271521 7 [(2, 5), (3, 2), (5, 1), (883, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime274648537 : Nat.Prime 274648537 := by
  refine primePowerCertificate 274648537 5 [(2, 3), (3, 3), (1271521, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, prime1271521⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime7158121513 : Nat.Prime 7158121513 := by
  refine primePowerCertificate 7158121513 5 [(2, 3), (3, 1), (6763, 1), (44101, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime858974581561 : Nat.Prime 858974581561 := by
  refine primePowerCertificate 858974581561 7 [(2, 3), (3, 1), (5, 1), (7158121513, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, prime7158121513⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime136087949871101 : Nat.Prime 136087949871101 := by
  refine primePowerCertificate 136087949871101 2 [(2, 2), (5, 2), (23, 1), (166157, 1), (356101, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime93126907836053792183737 : Nat.Prime 93126907836053792183737 := by
  refine primePowerCertificate 93126907836053792183737 5 [(2, 3), (3, 3), (11, 1), (179, 1), (1609, 1), (136087949871101, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime136087949871101⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime219701380328528337785004996513321527129824091 : Nat.Prime 219701380328528337785004996513321527129824091 := by
  refine primePowerCertificate 219701380328528337785004996513321527129824091 2 [(2, 1), (5, 1), (274648537, 1), (858974581561, 1), (93126907836053792183737, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, prime274648537, prime858974581561, prime93126907836053792183737⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem primeTwinPlusTwoForThreeTimesTenPow202 : Nat.Prime
    79868525542943783724512293614321222332103946725194366970165891196022730966534966086510546305519931926167262846461792218008213239954784512519836425781251 := by
  refine primePowerCertificate 79868525542943783724512293614321222332103946725194366970165891196022730966534966086510546305519931926167262846461792218008213239954784512519836425781251 7 [(2, 1), (3, 85), (5, 45), (7, 2), (13, 1), (199, 1), (10163, 1), (22689379, 1), (49567549, 1), (122891416763, 1), (219701380328528337785004996513321527129824091, 1)] (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime22689379, prime49567549, prime122891416763, prime219701380328528337785004996513321527129824091⟩
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> reduce_mod_char <;> decide

/-- A unit of order F modulo every prime divisor forces the least
prime divisor to exceed F. The inverse witnesses certify the order. -/
private theorem primePartialPowerCertificate (n g F : ℕ) (fs : List (ℕ × ℕ))
    (hn : 1 < n) (hfac : (fs.map fun f => f.1 ^ f.2).prod = F) (hlarge : n < F ^ 2)
    (hpr : ∀ f ∈ fs, f.1.Prime)
    (hfull : (g : ZMod n) ^ F = 1)
    (hproper : ∀ f ∈ fs, ∃ u : ZMod n,
      ((g : ZMod n) ^ (F / f.1) - 1) * u = 1) : n.Prime := by
  by_contra hc
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hfpos : 0 < F := by
    by_contra! hz
    have he : F = 0 := by omega
    change n < F ^ 2 at hlarge
    rw [he] at hlarge
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  let red := ZMod.castHom (Nat.minFac_dvd n : p ∣ n) (ZMod p)
  let a := red (g : ZMod n)
  have ha : a ^ F = 1 := by
    change red (g : ZMod n) ^ F = 1
    rw [← map_pow, show (g : ZMod n) ^ F = 1 from hfull, map_one]
  have hnz : a ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : F ≠ 0)] at ha
    exact zero_ne_one ha
  have horder : orderOf a = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hfpos ha
    intro q hq hqd heq
    obtain ⟨f, hf, rfl⟩ := primeDvdFactorPowers hq fs hpr (hfac.symm ▸ hqd)
    obtain ⟨u, hu⟩ := hproper f hf
    have hmap := congrArg red hu
    simp only [map_mul, map_sub, map_pow, map_one] at hmap
    change (a ^ (F / f.1) - 1) * red u = 1 at hmap
    rw [heq, sub_self, zero_mul] at hmap
    exact zero_ne_one hmap
  have hd : F ∣ p - 1 := by
    rw [← horder]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnz)
  have hf : F ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hd
  have hs : F ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn' : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
  exact (not_lt_of_ge (hs.trans hn')) hlarge

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem primeTwinForTenPow269 : Nat.Prime
    26563744167399474648479827021006385943271680568351262487838635463983389221574680328770776139273501753657713149650247068727050963365455364472316761834798223697726017542561688815765245621130669252566581249 := by
  refine primePartialPowerCertificate 26563744167399474648479827021006385943271680568351262487838635463983389221574680328770776139273501753657713149650247068727050963365455364472316761834798223697726017542561688815765245621130669252566581249
    10279104631995796376679478706667136222513061400637515376973245153431380122062992958721095702661508058458990318619538194289301338448253013911710871021087867693738191474575073772266680107635999909847629631
    217762524076742873049521167313020824906467840616608421956332882120051932507085399417032785381291982848 [(2, 110), (7, 5), (17, 5), (19, 6), (23, 5), (29, 8), (37, 8), (41, 3), (61, 8)]
    (by decide) (by decide +kernel) (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨13281872083699737324239913510503192971635840284175631243919317731991694610787340164385388069636750876828856574825123534363525481682727682236158380917399111848863008771280844407882622810565334626283290624, by reduce_mod_char⟩,
      ⟨2755783126973974059834710016659578309416731895262027957650875737347834076212517272364490248095992758677047501784771054101290055084571344915477630617697052557527629406486106145280327888359686195766560993, by reduce_mod_char⟩,
      ⟨255556045235273073522879915823062153183065379350244763881934911371893902646509233659281792166269242470670380581310054351631062262401297990519839738954087783774047191160943161547567573742598035533700142, by reduce_mod_char⟩,
      ⟨12271558486378839786394102953258331912988729467980932125601497368505577219515929003929845276672894096257648075554296912780551594685486218585366963776730994189448176780337561477472212833995130544188731050, by reduce_mod_char⟩,
      ⟨14409894037014396609212064050914604074854804994068196479975837925839251381213505256558332703914304398468253476170609274590623299628969528883424175384544615874541121387242567210249550517994120387799389305, by reduce_mod_char⟩,
      ⟨20051614071240896799825875224637408541063681834598164882239815851789042693118711389015056286390477179497047752065168056814651830875818008398785816781224888155605339433464428884755120755612167096630442175, by reduce_mod_char⟩,
      ⟨18610896502892850149427509695149290727348431769395562643359805609108651498158541875856431727109633222361266919415823724664750036378770048207733182745992713093755592186572919450720211287705954338483910084, by reduce_mod_char⟩,
      ⟨24625965388983344267233136844759589025884876948784007885370691444230011270589480991728550782060603761160874808932146251773202764247385807389028538634493302423988036761541508482159754831684373895640622168, by reduce_mod_char⟩,
      ⟨13706069707187262335170266754023199672424827906283980944787913620804748021227329901995194009078842751089043960263865598000086743300204769264980026888132701267894279502100060502018227425093956021830804254, by reduce_mod_char⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem primeTwinPlusTwoForTenPow269 : Nat.Prime
    26563744167399474648479827021006385943271680568351262487838635463983389221574680328770776139273501753657713149650247068727050963365455364472316761834798223697726017542561688815765245621130669252566581251 := by
  refine primePartialPowerCertificate 26563744167399474648479827021006385943271680568351262487838635463983389221574680328770776139273501753657713149650247068727050963365455364472316761834798223697726017542561688815765245621130669252566581251
    19851681403699050402372310935185113124153207722199624201378456139913925573865734545781156483121645595287903605681007056317411668985108155571937000697472150615718829756409537451787809303746645241956212967
    432276874910672905570034590216298210397946103831582467550816361047662914957648151031139765089886313125 [(3, 63), (5, 4), (11, 2), (13, 10), (31, 5), (43, 3), (47, 8), (53, 6), (59, 11)]
    (by decide) (by decide +kernel) (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨2387742370015706807019540963015664646163844624644752442820014899257362194797420587067996949603221444671070304267290827130814337263814875900654561364412695742993571369491138174772336392280158121355806917, by reduce_mod_char⟩,
      ⟨9261378246126862879435115575844985546809248629857838235732900672067170780795811421787620277807555891215809965745283554631503422038798390014893499067471997077967588078783033395736654834036637266040988150, by reduce_mod_char⟩,
      ⟨22567984899104492076400816068665906446331011193829714071244660295385417534673724447972876228166196030708238722071321530850306064276834257246328223403257349896122905381721589372884063526557090211512561966, by reduce_mod_char⟩,
      ⟨19902675951551544118000277690653969128991480278383090508306323044183506840618321454253965259031809444744055732844334764350998351929764264503765217021493325754953631785011744945524180299410758114201318503, by reduce_mod_char⟩,
      ⟨3638537324712537832200723996583855804557953264056818236657741452160636187830243407834428798724994603713605258499187167507441830455218223595615292959218824861856973633565679157889920287906975589808828756, by reduce_mod_char⟩,
      ⟨15384278082115618315125120438880639804219869646043460493363917335910278196450968539659928313476111205376542287529824255639303210547169652674523594209578159331913863291010631023915744339118847247864831372, by reduce_mod_char⟩,
      ⟨3038197546453033270646491353848149229742355028956639191191654943762475618207576439723315724780990793530515799232125708533246993572052342622988310200599341354211342900572141592130375620307256677034265247, by reduce_mod_char⟩,
      ⟨10250328069281889108125800399528846614584936377359737073773412451513330240077540584729409438900389558188136834511615644636638685262451713013906951967840481632534421514650455988098946645677842783340235279, by reduce_mod_char⟩,
      ⟨25936006933482032947158346388273673365090149691904567491239265102703267108565727832971138222819252049321796381503521465759525623280352794684502029600298429853981721545882769342972729300670812038563290915, by reduce_mod_char⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem primeTwinForTenPow358 : Nat.Prime
    67214516860138618050313079864862179870918085776141395192732645596122176937821186256261828331470747806799326176322770102724346303939338417800705501305679095066960197843642364404181578187098252741638065271019167182800257296343117923745568607535973792363284284183305781249 := by
  refine primePartialPowerCertificate 67214516860138618050313079864862179870918085776141395192732645596122176937821186256261828331470747806799326176322770102724346303939338417800705501305679095066960197843642364404181578187098252741638065271019167182800257296343117923745568607535973792363284284183305781249
    19553528436526568244118410686776723525106691169085648505315660336042057429651278157547482028163875966807495546751704063137358958968347889609981635377513487278641080184533616626983146694399866769371928027403961321826777360778702562820076402764157999294290079705569041893
    478491249098709576871750716804469395404142279932336116652552423385860033986806756715595838187598305662493113831038834008083679707922432 [(2, 303), (7, 4), (11, 6), (13, 3), (17, 3), (29, 1), (43, 6), (47, 4), (59, 5)]
    (by decide) (by decide +kernel) (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨33607258430069309025156539932431089935459042888070697596366322798061088468910593128130914165735373903399663088161385051362173151969669208900352750652839547533480098921821182202090789093549126370819032635509583591400128648171558961872784303767986896181642142091652890624, by reduce_mod_char⟩,
      ⟨49398631877971203906243397648040998432849489479105654754555273044300097915036465644414234650651781128765494389080732488849776337589816630168503658759565040972069362711355101117436104513584948663281558348555066625423999441657640375498535498356994746671326584508032325357, by reduce_mod_char⟩,
      ⟨42791481572260590413890568187028867864234244458087067203394480754861301498262273314049856051147321790807242194685767633078049463909426200086078289027417238917315021095479026193064863285629724261634583906352943996213997460935857462166808655759737420833970343773743875611, by reduce_mod_char⟩,
      ⟨50099902548848583009478088874474885043948936091915885695695242399159443674998717831380340200230326220925678138696995829350081853214684443241382102577683144801165067052300492849756953155074929397236357060140893309591017532571358856692322453151720181764660199569123213172, by reduce_mod_char⟩,
      ⟨58575866743967373963972073075974393296743763069829466325228509218582000304475609912114550952117367401500491993001306877625527028425825012031291831160755926759970737307207000276569310511689082958177774510673898236163596312511257439113729778652913780403440764037620709536, by reduce_mod_char⟩,
      ⟨28543770150399071163090234391991577171138901601899456354984483393399832641428271902446904223188936795730592914208666452421615959440503953527021708753532374444621576882391155993148822596806878282490264812409592869421628292865901593194173671945307549134157463166193242952, by reduce_mod_char⟩,
      ⟨29771258800804289405940737945508824384131191620136475507183861153992708265396583488674211050829561902133502623208176906321874749505638271470097047130126465420085450816573882921522142178077809998369548958541515162130719340228269670473121878706890732215808545337973272850, by reduce_mod_char⟩,
      ⟨65459572673761100704049230872734004061090353990153525965271160770482220717035214621096888280098669236724422320163266955373237375274028720782999350887065227330031067327163787049308316030101179715641213269741756046138475527432814704475785983285978787540498156711569698519, by reduce_mod_char⟩,
      ⟨4901126525960522854704233476808589013034745934784275721732826596557426806755351455923094664938136758844807503502202307876782089991159636877940607410077062661358937326384476468998091297521690796862445561018718349535667049619311944296128367525545836153048275783561071571, by reduce_mod_char⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem primeTwinPlusTwoForTenPow358 : Nat.Prime
    67214516860138618050313079864862179870918085776141395192732645596122176937821186256261828331470747806799326176322770102724346303939338417800705501305679095066960197843642364404181578187098252741638065271019167182800257296343117923745568607535973792363284284183305781251 := by
  refine primePartialPowerCertificate 67214516860138618050313079864862179870918085776141395192732645596122176937821186256261828331470747806799326176322770102724346303939338417800705501305679095066960197843642364404181578187098252741638065271019167182800257296343117923745568607535973792363284284183305781251
    38805012549568277248962214187386426508512942203325034322558150835452148930976043867055410595483109941752813323375486113918856213779059998448289618373101530234875552935091275947827915963973238314074206900546429455439939197362961643551886717018127921001788454627055137375
    530251605078567402505196890200272254889783377055246830757771225583766976365634984967647585571538058811645114308811983073411584489765625 [(3, 116), (5, 7), (19, 10), (23, 3), (31, 7), (37, 6), (41, 7), (53, 5), (61, 10)]
    (by decide) (by decide +kernel) (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨65357675922817610026021408635460310039835131168289063784205714527683081853011012444183970168587456609793675933780371536941682857151904304401396775493581368663955165561865306113430628149110247999548368000330729947220211399332406167538231731927752753820073242095704640369, by reduce_mod_char⟩,
      ⟨62694715788936497766772030619384336663117971285047403825306852250114392591269045430675814613071855354544854661186114507152202886122949307299644625139370250788641779405140750217854441303883934664342628216754513133539740725123720745459811225082059375840873099471186278192, by reduce_mod_char⟩,
      ⟨11229898424011055988250593450621400552072406494073111835128189539893762099473248805459663385242762655218672157963670878720727981900430000591330864695821335001174899927369925090157977879755437457139893977393313431194250164552505026797068093798396360838514304878127705605, by reduce_mod_char⟩,
      ⟨43959137237915521901116400724904604482815216360864146532088867306754378940060373795714103851926322314480340800320034323349566954361121717109458997946947250524704815833287418966789202769034355012848492828808631055121035074082578815329694534794193264810551115680618262484, by reduce_mod_char⟩,
      ⟨6253747327342205859621382886518776351726399193310876187371718804989759522085867527329505299115399823519069940842506484798432684767288096870851990299626580753607943602482437499330313604868719076769693399776966229194220878998719180034816827311884115847542062360407062423, by reduce_mod_char⟩,
      ⟨38209087978705417018497954015158370306632073630518568094997579474621763105680789026754041614458979538241280292971361596379382813180479963518983184039699603236163053021131937888413940102056058202064365417403752250214675096883385473801394544344878632682550317151934331199, by reduce_mod_char⟩,
      ⟨26451483848065355608168254416008512839398757483066782695475033677487143347782717174865809356294285789820748096245955561388722711739849198346958438277548603683619986964434015483019640883425450030229397312367730726683651615325301778377879614213245426675214471244626891652, by reduce_mod_char⟩,
      ⟨35703450285146791933042301163322497063061819571287603997692862542990123986410303535584097405467602383816621421423628236302285170753321566475042001706153425340953101994858159122702356133336761880016354308818689473387666128017934784820268861273750839937875873490276368183, by reduce_mod_char⟩,
      ⟨24551691051433325577572913548460753238069242573196711164964919353475379260246925153767701643669133895804499904757500595895949976479980617553702531272158945109093548226614454366219949928092486225931310936499160547162703147949426982986799901512646923164734683793779651708, by reduce_mod_char⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem primeTwinForTenPow477 : Nat.Prime
    8432532475403638159447480249038795996113973560782854265417657511921998383072186081602909490594338428762184689680029647282367166343051600692202863842755520949114106287272124834050656531790882021106658421710059015688092271674482032201459617469182140576253258332279834438723850634257902551995733417342784555979828800403574949845176293712416633739024929545781249 := by
  refine primePartialPowerCertificate 8432532475403638159447480249038795996113973560782854265417657511921998383072186081602909490594338428762184689680029647282367166343051600692202863842755520949114106287272124834050656531790882021106658421710059015688092271674482032201459617469182140576253258332279834438723850634257902551995733417342784555979828800403574949845176293712416633739024929545781249
    6044722449816720053244179768544711750706913050159648987617195431552269487421451014514643233062805986499599833796248302604300867148853430857246447461314084459327662919233895212441557184163215876007276426414013523431157304117730812695814210007028932062543032088444489293417440297581152109902561274664018055996791529761228465860142980889718646525045322797696285
    152175974332641759745381702636119629411366240684958581263647190432584995495840433508188278744295470768784077351910292362571219937957320893754433836274103322854463835539953808310272 [(2, 394), (11, 2), (17, 2), (19, 1), (29, 7), (41, 13), (43, 4), (47, 7), (59, 3)]
    (by decide) (by decide +kernel) (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨4216266237701819079723740124519397998056986780391427132708828755960999191536093040801454745297169214381092344840014823641183583171525800346101431921377760474557053143636062417025328265895441010553329210855029507844046135837241016100729808734591070288126629166139917219361925317128951275997866708671392277989914400201787474922588146856208316869512464772890624, by reduce_mod_char⟩,
      ⟨7852838767584476477605383845254778903274046630682821412246204984551269328103299990720455169763173525645488565566977304880490002073555877013340428967348738457943311589013443439571954647792665928616094258527034773277505239100559221505556521161592572913331968015673249687543739878931090626606450710459073886186804399034414982041652328113882096335925277907759051, by reduce_mod_char⟩,
      ⟨3862715496035690237001423322250592088791103894968777206588566241777784773471987707119280363805945941325737482539334441355420047968716586117695776769537867607315024491165114145456066416219883920750650604686888522170792232279610697061787193828289118382055279934774423602572891840582679751725574560706351023338632227239387293166343985063970980198332534825107752, by reduce_mod_char⟩,
      ⟨5916510590134950915294094260087549272553196100102119329547129417214019923784974749732898577500192614723042176226522057150728150026549128507222587587651334279455135422582281822554834301017785445266923577201311684624760810011525657139057967639778397128421225537763498063206225037346520789184545714977825299965199779227823101211872203946504269506796851867016382, by reduce_mod_char⟩,
      ⟨2722941366113635666066179270988629337908884352702471383673551631390830983214355494070713395634283140740893291387407428353216534400599718408704677998058274572609174360040342419794115151528503038136475173519079240300229051470240846584493637146713630660453611427747244928882568981477482362106511981647218114445297253313207616691376298961889634156986826809982006, by reduce_mod_char⟩,
      ⟨2291117354837621581428832787776599086027669692888793678648741086296236536326696194702619852156466119086814988858950089032411236880409548365641963098180050454808842406240571563820773510199111063839029249544231678250769661764873860518367037380918757251748901749266438728026914817516633438764041813943583150244524927596820373592033128051187909903567720166860272, by reduce_mod_char⟩,
      ⟨6843914696271543432490612630164628364653988832057998069736176687110495283239464019479621773518047985145679462140378614450527354293882696564883845244468123506607088759850445193212977905073426630804400083231467745532387225921560852520863702187891841028937436011224721539262426639984482864473761900676947879387232099792249539023027714234876966408773363888988523, by reduce_mod_char⟩,
      ⟨3736410054881967937699693630848177518688043204511658907181134490854878429778998288550420927936061018481590637679820573390477511144251243979361024553212878174277248767340911162640366820751119894340274174984733023757822923474179792961639831376754226208034919339323102345811790100990120834409220892405234101214295672433492752056083335949023655307972457277182251, by reduce_mod_char⟩,
      ⟨6800073418573784051165056296373418366775188886255940330003204551091784701681045396689881285634239856710516792669941809394898613852993469128491373426287887803503407742030254102143921613103360977321520001381214174007784980653411083083181433944391827048098970336919039241126680330825510894952901604441731113500553282823107574107239501234271235136668402447643863, by reduce_mod_char⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem primeTwinPlusTwoForTenPow477 : Nat.Prime
    8432532475403638159447480249038795996113973560782854265417657511921998383072186081602909490594338428762184689680029647282367166343051600692202863842755520949114106287272124834050656531790882021106658421710059015688092271674482032201459617469182140576253258332279834438723850634257902551995733417342784555979828800403574949845176293712416633739024929545781251 := by
  refine primePartialPowerCertificate 8432532475403638159447480249038795996113973560782854265417657511921998383072186081602909490594338428762184689680029647282367166343051600692202863842755520949114106287272124834050656531790882021106658421710059015688092271674482032201459617469182140576253258332279834438723850634257902551995733417342784555979828800403574949845176293712416633739024929545781251
    6254335814654606475997101081300256616026205413934219152667707916475708704891368030426176979906743434644856804976408830150971462064579771997903793543263000051717260787878169881060395003233965657134015079396186556462767782415436539447219594452630511386202250612248432676617508423151112218367708725642438722813428343522953811792805437979420906577004287613914930
    250757212980253759640778687609048254819723186653901801573263608347554909375485227125709474593680322996697085231670222828342989048994174689700339724847326048995067499749808145078125 [(3, 215), (5, 7), (7, 8), (13, 8), (23, 9), (31, 6), (37, 9), (53, 8), (61, 4)]
    (by decide) (by decide +kernel) (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨3880254771034219810516416139374910399808120186188027912946728503732104770707020482104638255437712686709184338788112361164273949102865014960915347142639912047823284362632481176405176657153652096629667058974909548648943448127155221852987412265212289768491094818580369831002506833931180506477146054761704449382322287359092899950681422688327121452111624638994204, by reduce_mod_char⟩,
      ⟨5070268297575030711555946531802362588118435490027621143225922819573186626428223689861891506584065299721340171917799124222774748974428730664755883835414336836130775227416510369678295893230287627582152104055493629371831832993292539551075286838779791749141424177522185926214765940728338761759118985248882256105349284910916055537181785217864080799636567899073542, by reduce_mod_char⟩,
      ⟨345296624830166225390589326146918011295577438564264931787560824260911971870564243957458739588270297360525036373612310936410418592670272020693398011133427762581032919133137629814287341410464035552657973035136709925943251568102691494641775908418634704330915485586365493882765880476481122628693247585413353154894333862829331897339373956931723039471249825284914, by reduce_mod_char⟩,
      ⟨6570109617474510054234040666307251601218860277916737551236927631661266463149562236513835702784568830069744910247282454202410331792335291639310201226111622045815907552153792774568160226142660194387848815090922002205992602504033075710980999179216741439579097368880119879929371242802784239393672378259028442292658033218980795494810902743284432990598124846711746, by reduce_mod_char⟩,
      ⟨6542541406595996599035299347662925306594661677409067125660739558695354230949837379243038342958592190826781765571587502162215053934252634656188510661953944973475402885613919627484549375989342384547066031946492362106562265596750421268842517192769900767720240114808517178474506781285108275852109473626684442059919709559070976089023684748998772057760086880499684, by reduce_mod_char⟩,
      ⟨2263369049707820008599434269227596279896496800484218943140889380007285997023188229961200397969810726890201058316707335610544649740217483511193339199319156571787094608385175678480456485314413958452499704711466404745494803008922968561610254231171768108465956778459338175053957047822426180756623771869773858028961486456382137333860533932453019872583702301035622, by reduce_mod_char⟩,
      ⟨2368625675681888002395556704435304515544645526099873949045018858732290806169294683406650066974374622151384690264870343884058521223116352382513986308458914480017440032047142043599720185228283835540892737713417147126478147592317049560905187003851948332286146381530281898865015574755226876463102173375347034317842703962101043397763997123814642560266162554990371, by reduce_mod_char⟩,
      ⟨6190044122173112487352994761038777985632190895572259609304783185439485235971862865620765848960613840807058262300176767477560271739461365871670529974980126524113899288864870783224803522865521316172473494713205937625847087599847360414010347132350479230470108657435114006182618155029418943383178437164173752813288149806970858022754427979236928210277288490533204, by reduce_mod_char⟩,
      ⟨7940289170416529654309993270763230471273330226308795021985798523904960384107916484765449199455240693975995911807647153188428570224779345988331502096715626285470241516083665877320672738202740980222471985908035834457277952236997414470537855738878475173839158306573772779882226939140917225366641976872627352650184273094322674561271489491699185027123131949396768, by reduce_mod_char⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem primeTwinForTenPow635 : Nat.Prime
    917628594057041548967164403237605773980667657900683134155985308961367042716978163598865388129266277342600765304259908747114751250854306046301761224861273491668539159239093336957977878874284802779410234922485384986823722522095144340492463164195713053604488282250773854801130079630368848434067300962647441028639764674744385212503239390171924938671168105015914766299491922916815606642060653383307860461670119914848833904993333427899914540396770330851090844526411639303836425781249 := by
  refine primePartialPowerCertificate 917628594057041548967164403237605773980667657900683134155985308961367042716978163598865388129266277342600765304259908747114751250854306046301761224861273491668539159239093336957977878874284802779410234922485384986823722522095144340492463164195713053604488282250773854801130079630368848434067300962647441028639764674744385212503239390171924938671168105015914766299491922916815606642060653383307860461670119914848833904993333427899914540396770330851090844526411639303836425781249
    834771577228730284129549609706787880961046541791351414494247395336365344102464884287241867155603958318357545492937478245883548159226657802884486856168127229949741103080285064134998756224435744957529461610215835528882595043674404910856687139603719228628364491643557207610206927261167003283646298176965067943888150340577375857770903431106186908686219968439748866569602238938718741790693756900878811028771955094753521535483930413183213053625994778509039433097651677969278748142561
    55788213468336695096945217753139790346092607629921219026799820682673752783743314652058337738408941696876648507996802526826366355627991211705282417551797978715812702852372426592871631604799512189980457398411040732575398987609812021708587008 [(2, 594), (7, 7), (23, 6), (31, 5), (37, 6), (41, 6), (43, 2), (59, 2), (61, 7)]
    (by decide) (by decide +kernel) (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨458814297028520774483582201618802886990333828950341567077992654480683521358489081799432694064633138671300382652129954373557375625427153023150880612430636745834269579619546668478988939437142401389705117461242692493411861261047572170246231582097856526802244141125386927400565039815184424217033650481323720514319882337372192606251619695085962469335584052507957383149745961458407803321030326691653930230835059957424416952496666713949957270198385165425545422263205819651918212890624, by reduce_mod_char⟩,
      ⟨118734554533666119473108973046058305134785894079271998417093814681815190127188890112122967209071175384624163789566200095148097245804365766356317073565424891627805565199475952776184936919276691896324233063349426283956294235777121794242211236840537107387959586766448220759807062882916333751727864940321277362129924869890910888608602731225013741738366446225288103674938784075875092806386110776123004098101713810588962614954543944926498522968087966733803474540101600433460840349771, by reduce_mod_char⟩,
      ⟨909137107149596390451960514261510626850552489805482665537351340688055797338451545667875881284047302437789058074805561883014500044170112347271674375665982765442485977477218482295883077445176920066346737253843528682020107236855746831224321386275038106859105034604353052298581626304378376407954620482157241413776985412177677132986230924149958095865422218215891191037859482979989478520138484240203099643769064228612561847629952354849759866776125028689304841516914814934470090237600, by reduce_mod_char⟩,
      ⟨838221898640925992934906852518162416370956129735762681927221499511851334133348512589425372627381108834205540741602089951670543117615723935411951249634419561040098693986953093395595708838495305469517542544009415388210333219304518852624087218385913736501690706016867217418781175069664748668104398164036822732776788749947109035959164344091761663740408974511832513787264601803025049926815281333118333948648536407534820854900095075606146104931028926428212636865320050733344909567511, by reduce_mod_char⟩,
      ⟨609835441155095986266774474687670998967941592174927276313413982132812212678988152678673221297229060354484129025510831017651713513747072262168097293689080184857995286956919049560054493744866761168862393964615325345170429044761525364295804966766033707086832082753773460927498112340609113885295620740261930956002250549279094358975099992967348118022827246394027655658200751958543748083173922264134065808666426867099241863435162981978852528696493132453826850892934856570213847598222, by reduce_mod_char⟩,
      ⟨428944526972872007522656283813386846876602485550933015803714693065628036362279452160363037488318562601133609467154566441656870079947087249167228372834607432327344298193581963931078196616531999184763805257841827551723461010900426098297539063380301023146592290296085476334928017149614062494473282364702585399447237051101185531489575172237426319263536136775753137061111466519173710912239440992591348289438232824109462251138641101543596726114608506487159614169602595808875941762873, by reduce_mod_char⟩,
      ⟨8230396736789359056057089585483378732095913723507756352674682267820616795521987641660500966297759951579987568575075127097812898619329440681539396354508479717410802417631102342062137077575935836232990183558374390725410221539726934692420373289436417880811252695582573632132668231068136313886760600151774852136936622129177120998504093063274117975508694156780333119458851899237422804816478640397224073512215528707104307058311338512294198509327931723170821984607135471032168134655, by reduce_mod_char⟩,
      ⟨689396261235970417026406831730256744925096875765869621193321980818948188445767988476676087532150314871684959451735405907997703830665617722100147025699322566129810971595132586195040711342021050126725255988195373954484369039445185564258252398751454875725189474630221318383584596810294960369413727348982682919937271750379719323464260345780748584327575851850073671499518506825461243144845570236066345217950513209966836995786311822514369264661380423460094850853327959850238957157786, by reduce_mod_char⟩,
      ⟨816323274323603831375066170613578789058296860932561892998721124023400665527185497621228770561586254024404574587737245815815603005739334855184764032822388882583735857023266618670224049618308356519486378030626243587914608412335681750377325490401120958642763557204654984456864861526902844719351518045147293878364211443728543253386894498937829439568552232358258278860321425234121141258880508471321891287141175459770625103558197088822889377189547461484294982067133633475171370553447, by reduce_mod_char⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem primeTwinPlusTwoForTenPow635 : Nat.Prime
    917628594057041548967164403237605773980667657900683134155985308961367042716978163598865388129266277342600765304259908747114751250854306046301761224861273491668539159239093336957977878874284802779410234922485384986823722522095144340492463164195713053604488282250773854801130079630368848434067300962647441028639764674744385212503239390171924938671168105015914766299491922916815606642060653383307860461670119914848833904993333427899914540396770330851090844526411639303836425781251 := by
  refine primePartialPowerCertificate 917628594057041548967164403237605773980667657900683134155985308961367042716978163598865388129266277342600765304259908747114751250854306046301761224861273491668539159239093336957977878874284802779410234922485384986823722522095144340492463164195713053604488282250773854801130079630368848434067300962647441028639764674744385212503239390171924938671168105015914766299491922916815606642060653383307860461670119914848833904993333427899914540396770330851090844526411639303836425781251
    135148170090862717975816814134863138105856269173627865755535801025723458517561158720812297304452985027783887933758956329493366203648215838029303951761721303809203917022537519499197900992534579639097928888343211221376059751255969655594470692920313913304852075930242182800594067855917510971757060121352216157510533523149394812404696604789601989649226353631005857001748864642761786048592919962819720732040554586928237750795221078401943012651297542082095566408341653987743215347503
    34799527384819707843810429668477771432293029417595510195957140567025082933111902023613309664708815991881393382930593706684851372093511665389374551944802996715667243590873228185521194039759410494061194467400267043823208910143171107080078125 [(3, 292), (5, 11), (11, 8), (13, 10), (17, 12), (19, 12), (29, 9), (47, 10), (53, 7)]
    (by decide) (by decide +kernel) (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨894294831389022523563343889289819265865405517605489387419973939336373777873816423575945358051649648239748831819997566457434155963458683940200442553172407562739216782005380359659062976725352054740988167857428197084741618042180269657980517236688628299278834356427764980782604576536994544034537826623300029363513475798918163884667588667270490623947168488553740936095023502297472192837145310067334845258463011049316168018497711945282629210198668481771331073380013035404478754998398, by reduce_mod_char⟩,
      ⟨515582220063380484970069821649395979224600311460955593195089875174943857653454302131172228783820607070759372380880889276337342607764110555752322479965434075508190207129868685514979174771086625567715139550641698881340596410585573224925341096054991116346815525975402240327941417304727475040164739400753918870735500066630435993880399456585772101580913794570539496362063559185780603918279170100235124000301182912483048893657571661497760295351172233215192558618610846394655563843546, by reduce_mod_char⟩,
      ⟨639486788827616015525957451185117999956480344511767049993736943416695539016907597273181945548451329474134640004899633526572902312607766429983193200976100663701434809823589482957104735929598615688800460421163586310006648419524465415159128673531209111094200057829238984869675090365810612856514836379033339930806621903848426172651090136969280850668251499876626808689621094760078820677906686786204643285094513749859099829971413842087701908089713962319965729875455241834467697909321, by reduce_mod_char⟩,
      ⟨240941348854937988641236430581347728558294910922330035304961740755472540450907691080659531459232160610894487266742877535168888011323629881744652190414660740701406863946883464380390122247312238343381129304259316219942139111036701742859792213645762602644948207777979715505637194099223067484546109819368871892436139126835491502480885089060209659495875983381000450801873436912057429862408180903849293043435253353864858777371421246241029849716486232885124816912288273149219521836984, by reduce_mod_char⟩,
      ⟨791783251406472242892616111054765390359677617171461616537359531036010632636529611847815945069393122095847847094956419430260544153573434175938082334387814605894328277291585033407963206658992743934937703050835306648395553733991306822815089712632400467841966772990564765809829742115096390713680031801735745764070616570537388036372461583840613378165217442796352991678455105093597163544086929847950059401208671947718916134658924456664293513580495714868992754157639935412837907844999, by reduce_mod_char⟩,
      ⟨792962480547225656659252216168516513029789224849676883007096433836675295876912292497961820059493247115841710452901877762584542630484757744290250256214338238262351447599314606483362243989261951252580282422131391329304903408050210757908590953056322745150474263468988676721055658769536198669126261859410042341273236964013033027062785197967542772687065888617035237099620157865896608328902929832774516809492841986490170949519856418235784424734990848334298969319050996268337086110197, by reduce_mod_char⟩,
      ⟨876806464606478878529158156026158903060475319069813789155779462470613932966135304657148471912242854977033828841444021544908232477969965845419394491890018310758209987141898077218597160335108050463941203676916898614544140310083168996728676153064539936422262745394588391472204492830970926594366321941523108489026527630864079235274667548981993873226355916845798486631574864647075231893771638815340509134225612217159075503915221068007256375637502800995505368602585714304596313024478, by reduce_mod_char⟩,
      ⟨857395967855788902879682258340584541473979194082695152785560799582348490315358540108623322722664512810184342850747463602839583976590509999290109493903056379174528579446966982488249769960608669893173701676626241162595213309251563616878286829952470058823153637186640877071990945935419398053606073677033887456442765811850244511263249609399998326271821465770810610233047248247719840575595175219825489570794870446667563416579214547767609284827740555118311431894368615712610486650854, by reduce_mod_char⟩,
      ⟨360807588729194865545367251434953648411220861123488480093466918167019314377862812057344052766737597125511689272528271363300479175694079939266784258719715196174175346971280179663299450423492908219709533639218978711104571004675574148194321525689787108308128128187769808145139657928130122361355115066323886679231746447159444746945624694814978873694840737900621807562799120125628144993940082991090586596938822945628007480096727100305232246218541758593659435269781976269153587468222, by reduce_mod_char⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem primeTwinForTenPow846 : Nat.Prime
    76082603140157138429308036461787036187092252320878309841322768855286436177666726793327063455776676212202502273493566325141097888488701963127032744833442465071665306674996938556812731298753132286916141141286946029976113929898761735857730355305707436434071318260888631230319300100155278620543971876670195638300573465176758403876995914131663464470769224763268413943576044832894319416034381689116886866129770123940782505144314270855521596589796944367991120614875693766390730224970274383174631742015149910024288594632025574691485670837196213143942285367055028005511296688689159404222072196688193061015762096870645760589936638256616201781249 := by
  refine primePartialPowerCertificate 76082603140157138429308036461787036187092252320878309841322768855286436177666726793327063455776676212202502273493566325141097888488701963127032744833442465071665306674996938556812731298753132286916141141286946029976113929898761735857730355305707436434071318260888631230319300100155278620543971876670195638300573465176758403876995914131663464470769224763268413943576044832894319416034381689116886866129770123940782505144314270855521596589796944367991120614875693766390730224970274383174631742015149910024288594632025574691485670837196213143942285367055028005511296688689159404222072196688193061015762096870645760589936638256616201781249
    67284709495174165677739149658987820810472207551529454469891318631642899316714911062235444749537987298128853880601685789509642763679007077832444720197876233023333307607192194755004381341979809316660454973969226765255075062882092731498697873348912661308964461312731290862143698069834046812452850461831391752468367854860901667761441568798220562047910597023739960627063046359610403472266006367959351398163545269384762449330530963402000606672352607511641147441767805103629205936107270466279455075079279758461882382870535918471583874056074132384623600454196351756013420027543295157588589430034148212796376090052684210648066121935247576087024
    348693912465459346581560586372803161125288418304406486478991725050083067382983778793782537770187723557791789839797572510113224691736843526360756852428320278263451750299448467688400846247194904251282096173191284622812733741293433248831539818909639569706808309196126357183564610244859865103728077957811675536390239551488 [(2, 576), (7, 12), (11, 15), (13, 14), (19, 12), (29, 13), (31, 15), (37, 20), (43, 9)]
    (by decide) (by decide +kernel) (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨38041301570078569214654018230893518093546126160439154920661384427643218088833363396663531727888338106101251136746783162570548944244350981563516372416721232535832653337498469278406365649376566143458070570643473014988056964949380867928865177652853718217035659130444315615159650050077639310271985938335097819150286732588379201938497957065831732235384612381634206971788022416447159708017190844558443433064885061970391252572157135427760798294898472183995560307437846883195365112485137191587315871007574955012144297316012787345742835418598106571971142683527514002755648344344579702111036098344096530507881048435322880294968319128308100890624, by reduce_mod_char⟩,
      ⟨23283642290302132723166519900402364965330974065591774662866647374717103096473525309112260071630928424621446344700617675515418483911307850152943059040992115469271605894249114306576888349195875536158683725189521630498662607859981113990101744607147331308305611352362301818996278958730326153370515281474125806455650935131671847034292303798256494404135987807793929389749205847828609447115470589187857977888451958014345731832809956039204687774732700037000030013386647965911637839058226658791552265095100262913549410627291897335022661071631668762598207409781193030615082273176335507711393259157263054265058763139130153269220261351592286358958, by reduce_mod_char⟩,
      ⟨75547825237472323455321430293285929733426639043866560289316225079981838358293203964345093902787355452126089397096514471167040257945383932213831912513514675481522899642819189483653901558328364963873870897844829416007714983219991336273447261230057928306482744769462302490822715088134811729999955168475694224667397306875664030352434709659488850217870588930214237328205016125411763876188278126774505228585735658601693561314568543581933484929566548976810116223934712184355714197407906315673044214361730408532998005842285201254966583508871834450253234872674813738192339267018668104729816437965086220339790837354673261869639070590175675263996, by reduce_mod_char⟩,
      ⟨12561939264446600610655827306616441439383219901463946578908824945821454755447064788929218019558454294604150938530131118657384898618148381861533763020424472454754948798642847779150442749302069000360102776523326529150032934285826205050976276029851147202602922197448347083741672602273336476504410680456815368004182918519141789766885016711632399927070743153016430862157362246909238191398378593820124369106350197463181559036448215424279420701465260600157235410729653822119945139629546393544848721840196028480134306508474861925358251887399520358219879760915080383770125866980233882557965260990807769637554252389202168704152622684287728170236, by reduce_mod_char⟩,
      ⟨14265573090688238436332977754135734864481423028024083748811117699814038315954049958276172482292868704458626317473294193740461517714142034360856736255838058036085158943971220418271529319557053028268472897203162276054344708942073219263456845049779130918201786543702153648817030015796818953428958680951350164444472963541550202677508046054312724327316985152808736042824884296453011319500150523057053266500584189506897348679881973655527711858962925398480363205432350156041189736074581623186507739778791462897824497773886478620150737673587998041790805600160091546825693407175777868420368915687566515457452640686004931031417980025574949072249, by reduce_mod_char⟩,
      ⟨15709795688540491503670083978551526735848873508130728583673670372237276435518451897045121208387585125385293387343564808979516042317154667706897843226474711663599329224084864652975330558446627501845235236494199108756599556932596147282591414934566599439163532368603987652038021731122641261965000348603361797465328585324381961017756264839854293451507171107441982951914097159134293365730629045924271643235735579642147080166746988155283632851693508320433088583944561812193334612139929856518395278777077001121950569545053572814863970638218950848292189452617746743177890983471941103530044061036316297395074893776257849214084270072972958507765, by reduce_mod_char⟩,
      ⟨60152621786348275209032678583354624618289815321759493438240261507335622439408882231215573746730158513907737273996137037762224445835752753377701373295449326320588792728108819335604658939583562611264097619596387808301463005673319040860713106069537333412036667094881323918840324999002784103835462769529343432795539252685367690892896241876316263588752244873045939042006817096436043293553165947121783386176695985301599725556059848191594276727349833684133425011340232128404461843873256491429543050015492034350374487106113327943081543099325899386044726444689939863399922305569958513829921130855247579347677014690242730858040138390400790705824, by reduce_mod_char⟩,
      ⟨58168843689022634935357452557664910961537677491049917290496984965062105220268417036719912127240153505547516731853238459857992363950476534147771297809620559680468581746625691736439529663223166583690053784905136375825562487116841046998684264198117738443219186066250537988008955372563603447560395559192830268068987346857120217768518878530439503192788466899291839296327784903464591708332387270808715654502470435154632924312567574396055905039257868767619468820974082169812900026190025165093877240039797369080837977261264300308153391967836299976397112064374670310133686036873646349214879868557424464057829212589269206691245667821327684723141, by reduce_mod_char⟩,
      ⟨51312914715453962831031460402886034307299169876330883320591453823653936853583440725215114891373730911673770791526507635542490348788014767595250781866036445805711049868628524860018338105919048181301690643853184385239116482038059420834633967530557144898854015842017942160076224433918586943755857611022182968359999380798150073130088392065988892178468679570965482495202589186526883840979870746738165414986782456554151418577562153481669332586554204566904750115920070683886492045699020803467506440719045045394494925901560821963195844319261870297087456039105478876871859443632248973889994088326095825790691487877212882650037905430533622649375, by reduce_mod_char⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem primeTwinPlusTwoForTenPow846 : Nat.Prime
    76082603140157138429308036461787036187092252320878309841322768855286436177666726793327063455776676212202502273493566325141097888488701963127032744833442465071665306674996938556812731298753132286916141141286946029976113929898761735857730355305707436434071318260888631230319300100155278620543971876670195638300573465176758403876995914131663464470769224763268413943576044832894319416034381689116886866129770123940782505144314270855521596589796944367991120614875693766390730224970274383174631742015149910024288594632025574691485670837196213143942285367055028005511296688689159404222072196688193061015762096870645760589936638256616201781251 := by
  refine primePartialPowerCertificate 76082603140157138429308036461787036187092252320878309841322768855286436177666726793327063455776676212202502273493566325141097888488701963127032744833442465071665306674996938556812731298753132286916141141286946029976113929898761735857730355305707436434071318260888631230319300100155278620543971876670195638300573465176758403876995914131663464470769224763268413943576044832894319416034381689116886866129770123940782505144314270855521596589796944367991120614875693766390730224970274383174631742015149910024288594632025574691485670837196213143942285367055028005511296688689159404222072196688193061015762096870645760589936638256616201781251
    75600202272519936937185469552711763253348122623457158233241317110557322497116353845178571863236612894164440321952632900997297775592635165545196080664259291441608321707252844681480198037881814642643540820002213344091835236630907054053865553894049040888196611233221794848824259706274641875647872233596740165167361567165098549368423980534358327725667794060244849665154641846377242401560581542819132276484075302184913808021420504202356984478801918382382576173126922258147637685851843826062707148208230064662482727404184094147811929617034557300487811986422405566281461154615560952771408989183002311080260505479951912330575370578708114191927
    402774069298019525216453744758196364064339642426599933959491479581172557678537078890931101489756646194709634725233706804463939976891519185810863755289368895834332313989298394701762630941132127281415416290171544765192971908512852378598316737451463788037956593159853440932488377225405139706626779029172842076327100515625 [(3, 443), (5, 6), (17, 6), (23, 11), (41, 6), (47, 7), (53, 6), (59, 17), (61, 10)]
    (by decide) (by decide +kernel) (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨5323783489619324892800447074218930175933262306621347182014227386726136512382676805043649883821782894295488858745692286409072363955422491454532782526714202815903256045599144220071729108712612914023682257803430983124985713316601304455460878701149499255219001456574075161582810058099580991576320753625792210245953129840402357089804902902392966523532036557537608530643657023816196305592753444031713023716152517703988290144001948070499680566186768054530556526562738861616979159568765485240980587621303097510316091904397493860603805936953216679988540875388737439147524927450381657669775078664790517184430944052376004550159675471706424835902, by reduce_mod_char⟩,
      ⟨72788219551650842262228871499115192245492873834184420386665038592507278276397976814707050159471625164586575002234491898004506760071216621373276140414456236267933657946436643797327665887966771701532317640996572327374759667398797216314324391318123327935849673313256044361330231975995999061972806917132407151461117032705494597706893548419721862075750695227685687215765864710719108077292555811872190120484641690097207885462041451795841503767049085114862021958025505103432688862233892974236301842151212280450670169444948909784702123580067026939379390685846705687073594722102128316055771855765834573285450033700255937132917106249890776206342, by reduce_mod_char⟩,
      ⟨71439811027851989953825073115330899497848411968132672811041362274666645333984031927626260185697057125675492984860813760615003233141350991221018189831032659244489158919914755953254786694094505442593882503571152989972865599078551104307161562165110393330891128319820809824121105794776335733937433646181564566865907140196036857071340638835068030294365453487265166989992452520178909852528457003155233602180710116126744391688499996047958828657155467140530200235141062736985260218004055550665463457324093102700028184860838899890013799450638488835165435095411163326223237419658920339847041331639907260779814350527947907935325923545625476558749, by reduce_mod_char⟩,
      ⟨19252771762884784431536218267418824990413083692587111193579369122301789501326647812988365601569286877113393586849158173454830169670749700243102970816271271906336136427411213906706094064968249068470733154539632095847014643912036203882615610800778955822198630977463883220687417651946520376865077411282426520817931266243080385301954943038363049612186340730724457330411011276991692753936089720505932336876118201867240418460888847566790447198322484875385526138653331321606812066533774344478184544873303573702089856448125533686061631958490911524554675882028420091656681429540542180773196087581184219908979127129129664104391566675667437261499, by reduce_mod_char⟩,
      ⟨75359784817581133887679138563202069827538409778084204297988156828246405801235699669594370244947592219695031942061550401889638692434801481330348204007209967123837623918533690470592652831842768449996173745872189669702025960642222133765756018039133822872813283798659545146824964701292347348581746177268725506895465496111234017430499592502976354284079501617668031721894784931626429736778889604879339468756215003283734093831542393028361587278641646000615007077210701490857946968499833150499355668055444989089473288876071072182727574837124078781914056944045007354444160302238899459749624780163311412721566786191301531647522544789239777464834, by reduce_mod_char⟩,
      ⟨21808177996784350672617506774071796593280023972138671382724081991723011360139345091497506989740613308551112700250770330206249903230786137891386172526155776576476886463000339575566472998343887747073036572537853115153256902250703045942416452182547294698164073267191166593738639177277246748451622444575614875053650575981287409160201563554972273313201717789368474332293914243296894205318983859400040094067057745930152020935146717770982933017089965577218163171493831034662354513712422500882274770515375416250193470389224615253589332667720977723155938687013371392133100421163135595039861464046925664773779627648554504903220962154387833490134, by reduce_mod_char⟩,
      ⟨61425962833538632107998066558641567878314792866222282657302828232199288643147823936551211493735122580952869478384432861449558689884794133826081823014253930239311066957946548380980630003688336193306855200265171931251212320289242074075725748000306528539577557570722572063305728244770438467232446145609912724250750341012221232472264311200474068374535607566732901375372645326786486517618038396883477878831356786139247021511317889370013152654964066595725489720046530908150760380580756022688238135628211082078132016251123159612432357655775925668528687248486482744234595062502826931506368031948717875465888022100103959638373755430402773590843, by reduce_mod_char⟩,
      ⟨61447309791100896670942519949231378766288075390805944749721686386307887568453184804047788175908565887103029426493138390013714305222160433565402486534090663247791044270497939955231353067046644045639061870653680726884523197995400127932026810663336284810103114980481825401287342540005466143452478318214874144835319981672222768759785146960426801569492624576974844773171229786513370805111621497747519954387996106415961360172858783140069529611193410341673528215988679914574298986597031514339057948606465401887923678615959148455614691195966050726611118084009810049923843132775569440704640854584784823945525402442430056011304270343448581516912, by reduce_mod_char⟩,
      ⟨68957678996787751578590778397554015642673893946584923117804767850103875588759458771721495457819776225616391155746910243776394890014519278281239645073895729357861175706238230698486810040768628562299551817753863870115495577526274894762430079349861097970700067067327096651509834998336854231302938765593131654913537934836703740702830734177877363625055901180242103181769323811168382132742315803722961609996902200122890389352545575047986469166058713493835207281047146013401289534519734322053470506584853717825940371956246576959327508068821859349450994053193563757662748532700763351208127755134582334489960785784319121034866628255796895999727, by reduce_mod_char⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem primeTwinForTenPow1127 : Nat.Prime
    688294576708573375908006556792581675677589409940646238673134327685404720298348457061658486398888073131383225097616544321622762268527942271571604719175863412477223073702949736186662366580161588053729951729240882741102562239651618678296747029150245410850780715854872286768930296426506387759233356032389919059097758945536135236863598190357624821264227112033474963730989025211542705089374949171887125239638614553860962299747526769895525008787390315549518068690202782590979522434850833280934408397084873470155953267956155734136151027134045242236493825308493527747788592509635031421785968970476394092781525785680500937151594225774410783259555771018532597607536365708057169045915552506674155584207432457122122017620436733729836364381928386802983810244799802405826063735468847351456588738847179874993595273654961797146629860505503519035077832348425781249 := by
  refine primePartialPowerCertificate 688294576708573375908006556792581675677589409940646238673134327685404720298348457061658486398888073131383225097616544321622762268527942271571604719175863412477223073702949736186662366580161588053729951729240882741102562239651618678296747029150245410850780715854872286768930296426506387759233356032389919059097758945536135236863598190357624821264227112033474963730989025211542705089374949171887125239638614553860962299747526769895525008787390315549518068690202782590979522434850833280934408397084873470155953267956155734136151027134045242236493825308493527747788592509635031421785968970476394092781525785680500937151594225774410783259555771018532597607536365708057169045915552506674155584207432457122122017620436733729836364381928386802983810244799802405826063735468847351456588738847179874993595273654961797146629860505503519035077832348425781249
    187887259549444434053924116655676104535014016528615278258817173607977819850683384103580569905568433664689353393402647622287641406601558182580677068707683088913612463951615793773447957827916669673710031761618318781553218745146476585582084509681066661705526829186825901011926058430834350236057100760445411896472558788884502376816553706932328328612873933859808789735041264476203758066514010433137190009344789292518599866792865075629103983444850572345107879233238566739790010836493251023941527196284291386849261618599924920385485989425646233879088993458460970067309688473177154505873088703541897227660082719704891742356265919983482965223791923967645343969753137296102890375245277327878688241111632457847514159282613378393602272227019810972264684026471588943192691964383872458279460471603665951314374482746856851798991048751300345098278226143170530354
    1979202692064395094965745695183712581216237970252214169973165948115060319190653660746639755346044233345616768085459869493383201361624475147651435835974363596968876957392647477527143803071226748704726690083423397414682532856751510957916375599986025618114776802817007898630983752762030933165683692373887447608836736114412699503834030821765902203764334650152874846378978831232772785209618429720577386926740040554532822071640064 [(2, 798), (7, 15), (11, 18), (37, 16), (41, 17), (47, 15), (53, 12), (59, 13), (61, 17)]
    (by decide) (by decide +kernel) (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨344147288354286687954003278396290837838794704970323119336567163842702360149174228530829243199444036565691612548808272160811381134263971135785802359587931706238611536851474868093331183290080794026864975864620441370551281119825809339148373514575122705425390357927436143384465148213253193879616678016194959529548879472768067618431799095178812410632113556016737481865494512605771352544687474585943562619819307276930481149873763384947762504393695157774759034345101391295489761217425416640467204198542436735077976633978077867068075513567022621118246912654246763873894296254817515710892984485238197046390762892840250468575797112887205391629777885509266298803768182854028584522957776253337077792103716228561061008810218366864918182190964193401491905122399901202913031867734423675728294369423589937496797636827480898573314930252751759517538916174212890624, by reduce_mod_char⟩,
      ⟨332121563642281169151282792064050407355709861095243597100068769773895315397656288504150409030083008480915273970875177638160633113295315255534963664519608263856666432229507159897737347578577575090149690023141176516600780198450675368632193284661316063481075984861723916324332142321190507816106177071294918161736250258898837959065599412724697338730884503301694504836136597243896262160644305670753771301645013629015458963881802684549967272504560450876457627970996840898473182528903780511653593045593466977080496492708389845494569966622112492862906218057823713700020180713745231926626007689674935942498472271590208300861303842326524743017835642659766466677098765705191109751609871709505857729965948600233244247602505416969428126509142357994424803075724999414809922567136256596911195629992599389411687056775833202348634262230364866710794562628937438403, by reduce_mod_char⟩,
      ⟨459839441905112858760688821513144954102609771881353602331895664999902943129695697625239051588376553790029624673438679196903271246932265404338166394684817954481762594461178698329528014532685524985982364843480909941428621200302300847966995431107226348472664746245938896772063248691411598702639740019033071002502557785010888014596359022181578999833904889822650903944939644691416909592808559205201929610042750539189387923560468557818790120971744758882402997151394076133187424760757502992287477156479674172075742437836723289038690295585560790266365300558936980934976064692716309911285521357678181634406609184660471205091505794173972350202037389821877941248512843472262578891725882358707861544130919758578410915390620498659142334631692358086062921219174200467141982518959358787389833719789852838427762187403584430826190969434420439556713434437710749036, by reduce_mod_char⟩,
      ⟨37140544515659204480732785410652069973810431592984802109144630092634347798552801175642420222132074853348577311506431206427249029875263838843751569697145555632711984896162038274947219763078705098527032382139810687057478140580698346242026235192070972394061700500239774029304516108476747899272212924646787763152623786928886780293596142267618586063049228064252187920860025597797369212906546213424695209457603140441754519146093157015164112044807711872331670841192473101362227172809482606536401878654185178021112234618330416171001604175029278498710067203415299036199089455268568249955056082494072981784101182333851809376669734900501581080670121827325883030337225640273324330803159191147275296466742993248422327552852158679467297973749221135428492129386197567558106203487009636698561728731965129036263305536751158513438926283842474462869228184815749611, by reduce_mod_char⟩,
      ⟨656041054055380424936555553847322108802092188594173532255189530873493977352969315606004323206850200323962039364809780771467791783050365395083338314659666989252586576074787283572496676292864988718482702054996769846780730638573251967048067803365108010431551451246396661003515554850494716008006145165182039458602187974866950597573437193705025167602382720178655927190145454926919839431880065882879834461273080471178276577512374640215087185066642151763446852112315263438006059201802733232793868896841458688462802639549366841901952371152477981882122999925739706264481072581195067257601361060855110147837156785614401033060109265773426599009147388598630092536749984924398339716086236878818934014009565261219244004676062134913044371460041836272032395619605718894329361007999126582994237690607035061512724609159755836256155913836983339984047039429037623358, by reduce_mod_char⟩,
      ⟨624151831635996085896706971390599633428027592393537017165838252295517233642287211538685505041412377292224018308049207339793237084798788531975392826207560073076489853050906367967928408260343958717813871838853022796183338220917149942667898224379639485180233894445181114667875646612232268111611721811786084033887168681669003692839678905992685988064386386955469914438353462742753137060289792413028400559623707732152069526943953110088466978793911020685767424228127685380559277878608067542133346156641863893756719747401389973529735481417983480756258763743595982101090913244309259186580163723488464670128124523878288657590031055908621847492566564105717662468473172586212347855679850119759415584200759392810845531235185584965691275076378374414936143345986184181824102277131933299978913911026151599057732283440928675554985234457466418551974169049643024716, by reduce_mod_char⟩,
      ⟨425840522842680334034153499513843969666384237934609073109116456691263575132863455209984607074636602873608575875801227214174799776445798802826246389932676148455567101994731207100929537567521729559148052046051213714120322657608493589788090470436037957253528727340701206264427669677276191786493525706728455568977271446682440530332238894059352236836114985815313796257657228692143355863934925728438613845859165879192350816867584342989927778109089632667533224697511890881672454170451271312523000100070735950332584427191978348133008094054552722471343909521027677705062417147038463057530731027487798694258846567626506774793327099506147780933924369589638516124479628150232611859042894465449777689059938794031859393301377100180956234152589465581052222103410362845508503602466527469562392006406066659637337210967638133423000418241740751039321681651112956447, by reduce_mod_char⟩,
      ⟨192701300007245236725742510683971382698172071802495243446581642188012843277200353468897722303295570621368582978627136061792384852616767670803224873688347074179220613080986931178295204448080878034711070720216068596890153567449310536180383823584196264339558102322598795238038397896375871118196933747521435582580234214090734525452750156586071749390657555277049258368443790542448937008897195668279166969928204892737240952223145427130465371168587874515367857025148903839217909590692994847449628634699024866335714915964556412098228886838084209306626236765316555877592818301121493152599112751579483016288980615670709910009839248271077937181358595617685456801345605101171995193177466735328496886813334756720903689647605303213791178330391431912141580958156703871403001147450480963579895894951426708517788311555641643775220068665571499276150146749563895583, by reduce_mod_char⟩,
      ⟨239026001813505682398675865018960938255619747513363977749670256117225046342648912095575114300408344710992291379428216344620215647106251458999027635260976079614553401613321694773485244684603029903770121000841913210303467749434648807198930650482291459325616470635589248159566274261008338832634048426843327798921101751396255000277574792451241433393404921707476654051602651567827652314228993742658145820708125956471866664193999226677571731289700628446093241913344578032227446532029454890262968416802722030550180194133560417552728817323541370192581896510226908100484982991113867060733425860721833489834412179134701549360170579927836636583601747128274260876566465962311947025356714448463609174815893712863474775207026983954005027101485201709283072462651598721886159730731028747607540053722233241920261596242289552923686523886761045617849335426722667565, by reduce_mod_char⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem primeTwinPlusTwoForTenPow1127 : Nat.Prime
    688294576708573375908006556792581675677589409940646238673134327685404720298348457061658486398888073131383225097616544321622762268527942271571604719175863412477223073702949736186662366580161588053729951729240882741102562239651618678296747029150245410850780715854872286768930296426506387759233356032389919059097758945536135236863598190357624821264227112033474963730989025211542705089374949171887125239638614553860962299747526769895525008787390315549518068690202782590979522434850833280934408397084873470155953267956155734136151027134045242236493825308493527747788592509635031421785968970476394092781525785680500937151594225774410783259555771018532597607536365708057169045915552506674155584207432457122122017620436733729836364381928386802983810244799802405826063735468847351456588738847179874993595273654961797146629860505503519035077832348425781251 := by
  refine primePartialPowerCertificate 688294576708573375908006556792581675677589409940646238673134327685404720298348457061658486398888073131383225097616544321622762268527942271571604719175863412477223073702949736186662366580161588053729951729240882741102562239651618678296747029150245410850780715854872286768930296426506387759233356032389919059097758945536135236863598190357624821264227112033474963730989025211542705089374949171887125239638614553860962299747526769895525008787390315549518068690202782590979522434850833280934408397084873470155953267956155734136151027134045242236493825308493527747788592509635031421785968970476394092781525785680500937151594225774410783259555771018532597607536365708057169045915552506674155584207432457122122017620436733729836364381928386802983810244799802405826063735468847351456588738847179874993595273654961797146629860505503519035077832348425781251
    363052793304836254591974969726867247029722346677346593546485732524032625652073978569390504499937510036143709103000254526623183875753088918527762108426340174289700651102227628522966133560962102636751118603110652648551044184944682490052351058288333377492292252828221785204358597081418692654283409170616574957845019821935495626937570603583055297533857386454663037279573889800504492248802434269902016997667505654882481362662597609504349010497393107941573939116433438830490064269911892688423370747668613817872071375823442077575445409793671543385511635031573700205265767422697338307566684380547798467751598891363583396802815022240090659225283869469397928452965320304518430139372217072488392167454049054977132713671562272997182747083908849729083701857086059473619354665686392045291514773795152639363586177117227912803565808626347957060044527822278829212
    1403082487690754115723805753832081111464139053477318873606790483537193388265141388190684727856585041596990739717459206453334409684262131408882332432701998789420453737689517866968666541279470146903638701605103866189085228998569173088956111550214808835264619417188272846811447399359688185259993422584867970281984777211575167065246275255051351002130294389301472245562970807783317771765595566427167712428447417664743955892578125 [(3, 716), (5, 9), (13, 9), (17, 2), (19, 7), (23, 7), (29, 9), (31, 11), (43, 9)]
    (by decide) (by decide +kernel) (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨150155910033256689964813713067758840312655450980146292876970198995545727462471360676763321045563543392553901764765631983318450377827282376071825647064584779125055049570339661017906248558593794215783776384905065684650853609543023903598054513032913233239266711748656854620228765544285304178982510463666146837525190336644722060279185951320657864905781492635819556269916421034645608734562762828447874163427536560997085331900162706906899964333905361573576397031972940874266137348264774405796439847340665315282390710693103916794295008924983843174911856947198277138948113263745355218621989163708155443438599657550250968697638976956851690298884681332728690713232635522231412894182495565238786221936469539101748267892835838185357807450109560466087907093765609636941534440399201528860454964958095204052761125429864799716225937000727941487620932356050022149, by reduce_mod_char⟩,
      ⟨428956224871336102325392332502193584205715421194212131304599982750092873000828752072301318515397147134284545072272832119700257349901480039762673366045856721463868656988462996807202682505437729140663810776879006454107721130742538827694605694777573897379163798308824741989544396963906885756772955932396537879617403871685752838401562321971539572445641443236961390673563411739980413428761566387301574380476408253788633267076271962384507544571442956778088744903293406909267936768745152963048720070082236224199822176886786817375030995227214992346956084650887431196964347242817689929653375084397773968837228422965639862485624445781092790358910761125547287253344755136306263613517087775698321933454114697242849690768039559962585349746614543809648081193698181212053716079832955425605252071118074786350479085376833820228288914409874498521482300739110082619, by reduce_mod_char⟩,
      ⟨387994036714833184971659185332021281782224888344018133956432733670374429723616594834822605389116985377059776286939280859795027654204479752859196949289927081748889733144580833716780647635596582844876821851431050330776005806071366529402304344309564811377251353618524800737259561332313085815091252802590357063069082127497839017975146109464893421245494687279262612352818902500351377243534455750480083403859667862661125533563167870813024886676214907342745113034432945789033103746279768359209555322566306717719621956088559963524145627520187914630857714842951339342494467238441038220090650136462372921403314066797214229817419966762566896353207669700333727436217878958936686193756187865162424874560493271151343833081986038822357762744044198182640991713962822443439764046383739484545711595521059366937081759015287488186978011979994541812006588810264977462, by reduce_mod_char⟩,
      ⟨21502210592501969214016422355632637655050999705679107640999824761113351416631346239433418838268538242475653589137900022728673294944790531808928454193031367691647495664998920485187159507746744882584484046461184348852532927661819275804876408226848231730848696383988979163086348784607991793406249698681374698056011479289863797466338811301297593732153933932263667908833121473990820992097747546456503926883358551262474284822683699846551153644940647703207361380338145991684824780778431588022337603094058969370986082210461593993691659507210589984025491060886331422536600042054526933877912140477569224150527951718746589041839272786134787847711282963282679890285872455568545797750733043530054715263100698353969376934222387232881706185907464459497732198480336116072224016144145179197609568275118376070646878602370493786123880899541055714043489479602410414, by reduce_mod_char⟩,
      ⟨265222063799945905347695500658418405396338940026020347016388968723569935539629362059966570345930899579523897829437013606918916613770073458954645584671122801592493025898938287493173786650501553677684382665032329656110424350489964916284500446848139456342525620147552729480556492742572067804696654522959243644408005218966454506105316069441285164904682451251724920937430708507700349292806306693591516782576644567096358509794850174649745384769756954713018102447917942128011143210820262442840261816314815564517049672468279625071646641287253146876309217326594766160258051215118796529975133883503021425407742595796205634584214289681213319031559099266970938050661221587480654165872526311257753802931951252532061528979829257059121052974216860017932323851963957808223744787884148526039273009896178553011222815490874451911896708293350794324356814228523424592, by reduce_mod_char⟩,
      ⟨352067535764888814974441358065435289579138169529828466421522735194943679304841903377693896284332710716496709829279013462565002734259050877060456536938118610218573701366282112727435912592581757882992193642115096050622520957868672135547761185733974184015103743287966498272249465582196379398257892573457171825347547444978413180353125637676605134005775217813625734807614564146741369546150068645636473965315466567311215320260643332424055105422154422643847293084271405835836401333204452488962511824057318350913828938161266849243823395870823601281544139110678323035181105007852542567448773366364346331956096385456950793443948260272114605583724996462138932429086487480224548027997107461411035254396035165965428734820808582490106105915963010585317926502453152205660657695228062943938238310046237596967912308144255536635920124981240665489107759338857415711, by reduce_mod_char⟩,
      ⟨466883509646774169919507356163653854015728220223508565260361371973333932996552654322500091960875141193883503500297395245708423320991220987615791311812781226195514494183355527565635451940273741519658558584181650774021604275187147152871724214077179744836783460446910852819552369046335147403483228567567898713469557683310018879640106298375309243133122655491200092216534222423735398463929012085590975379564483934735503747359732698851248355486680520986727960904259990206181976897137193439550849099027702027126706749023422985878492158754204742882693170064725957438793422628189138442701603834083118943115623407876900447489126470374398498815284633927624752017089006074404948627099632946664778034698945735296868093486211364306254360883766059126485132399903147514519774708690533287317445834501269744172172509044431290115544296835752901019085872883626252749, by reduce_mod_char⟩,
      ⟨560711891019152903722169285509608158874628452916679718747233886406355486784777105469850982986543123753601498083519948541684812157275835977002454600376376263956380094131345653054410249191173942636708304212267348902982018168945549348684096423786117273226201026469986291600758346549366418231364674819296800695056198227654116421639689709987257738614292391513867629435326149704089564330065829229437485772205273106770547616144080447577075975758998158842228398451259629373677822655903680137358158082689344991457654847137829344084763936355604706150565957263428436841590234746894673202767174695403317251774476534106184523396202557194989999389882040633494100265494354745492322378087924696149894405732958341909920989426167699623809883611141327000524892165352308291860221062450820289226448899445803725796179287771504445075761647514467770902600931784034122058, by reduce_mod_char⟩,
      ⟨582429128786374912946983159994825586389366710041503715951747384071615897492913197034597857988866306327095627446266091840785779856765565648805343593737700765319644445159219042049392021105388286629967635416785754833728143995891135929993709127862441514935225410773885114194192505601238637591650558565042506547579505132423062047131874925300741123902732837262535076300474719672386879654537150849460504412184284395556024539844258860279887575410171881051111278322549837664492680774915177230951958379914249063991347682296802753399435073003809523156971732491069335221062852552482749760250660375317700010315470820636036026492366280718195593405643251653369060012794030841804765583141510053245943999956170736294431198166260694781182403257978071830384962046438037773243773665674541591260401228027629951373931289250716130760783119052121158140200507706531899628, by reduce_mod_char⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem primeTwinForTenPow1502 : Nat.Prime
    62632607648434196018438875651859966351372030867490924364390094276791224095569605684649397123249103103324155836625709153723048862791851387724686509910278864883902581535897072211205476437918477904365133319146524995776324777002317507025092087543826725970532863531287373780275958091953600715483904872808494141023672694374273766731603930620324575189304632807916681676984447152290611818982348049074636800611421728626598489615253434403176568204468110570123362182074631639300485878546775564029415009672051497679283529839362936601370132854185021115174467546015354436471909111077043792977516151987741858139439872998678162417600370714327938046114382136440908656844290488476426155195908823515339228829899842554335122556993028058693668498664668528872193673800064912026679667666243556640925318272850972835552500192746292005905863653891893469669347363010111573308652941144155159844257251248007235354715783904048901406601098369412440179897737695765029820152009574619898829806139911140701683655842288899485874927695458778326909418298454042080774203866318082592166770075830555478389334813830267121530515291293715671601067392352512519836425781249 := by
  refine primePartialPowerCertificate 62632607648434196018438875651859966351372030867490924364390094276791224095569605684649397123249103103324155836625709153723048862791851387724686509910278864883902581535897072211205476437918477904365133319146524995776324777002317507025092087543826725970532863531287373780275958091953600715483904872808494141023672694374273766731603930620324575189304632807916681676984447152290611818982348049074636800611421728626598489615253434403176568204468110570123362182074631639300485878546775564029415009672051497679283529839362936601370132854185021115174467546015354436471909111077043792977516151987741858139439872998678162417600370714327938046114382136440908656844290488476426155195908823515339228829899842554335122556993028058693668498664668528872193673800064912026679667666243556640925318272850972835552500192746292005905863653891893469669347363010111573308652941144155159844257251248007235354715783904048901406601098369412440179897737695765029820152009574619898829806139911140701683655842288899485874927695458778326909418298454042080774203866318082592166770075830555478389334813830267121530515291293715671601067392352512519836425781249
    54336871134824554728778208147354846636793424436176401533416604022872880304328462076090239939910176418193015772386118759268312388545023046960719480998725856295083209720778135170689655776675782514694562190333442960573965314576058685854479027845160628592838049570148598509541803761529930404003819596063969373433118826638213967641005468429360776722720197589820397415650568600190990471983099578409589558832573162545988127473852459137761824528616445197890552304564748506533842170003958266617585907801052687132957621419434155197163321698580356473804612649211977147948841621096581165084341293445874670093027557505584267631344089631640228715272284282379879643255727354872077757365459957294625940188113861000144558130066660334716722880520268586278811656368316933365380385603870037065415824418262367960538564909549454532457525192669173184445271916811751837254267844017636674222547046870618963387591391957449121715183243948350762546522939996350176323901496211369679182957545578594234007242931013038952639978716008147977120490518852209085549649766194028865967219137111155939937745895317318864871619328620805720389058591153886469454808886980
    460416997482919663554168541775379228965041591398114574966783858943122698442776613259836136118395424902726227050731431713742748469303863388226732112974746002538361922562614509485338390876513700486318592453481014302995669503300013897485750435904203631634108627310866151610604628490367930922338748267013605021623703528020118988637116127920436810150635267331543764696558218345526454548381776781938939272633118515026913496904807592318469096826783876151387669874258995695704610011289510186128145926345720084097336997064795947467423831158901491492178082719521843512868864 [(2, 1291), (11, 10), (19, 10), (23, 15), (29, 26), (31, 9), (41, 20), (47, 11), (53, 17)]
    (by decide) (by decide +kernel) (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨31316303824217098009219437825929983175686015433745462182195047138395612047784802842324698561624551551662077918312854576861524431395925693862343254955139432441951290767948536105602738218959238952182566659573262497888162388501158753512546043771913362985266431765643686890137979045976800357741952436404247070511836347187136883365801965310162287594652316403958340838492223576145305909491174024537318400305710864313299244807626717201588284102234055285061681091037315819650242939273387782014707504836025748839641764919681468300685066427092510557587233773007677218235954555538521896488758075993870929069719936499339081208800185357163969023057191068220454328422145244238213077597954411757669614414949921277167561278496514029346834249332334264436096836900032456013339833833121778320462659136425486417776250096373146002952931826945946734834673681505055786654326470572077579922128625624003617677357891952024450703300549184706220089948868847882514910076004787309949414903069955570350841827921144449742937463847729389163454709149227021040387101933159041296083385037915277739194667406915133560765257645646857835800533696176256259918212890624, by reduce_mod_char⟩,
      ⟨46433057378114293076145781338317903722980389594157833286698305695472113889576650067843487674178276159683089146545986017251755068750611416481306890475599393981558702698404258654386745893522583252578823066972272860426049599628603727841714774553311294574805127414595891451939577354632528157859276243861183518635428645654858974522043903321331769945609589727672472253417409362636802793814727872721528315269807326147646623560361188035693006262079691344959948455823341327602300860605425190185651842019258220782940637348232495313464559651973266306360756085062884684621175813116809350034985301630947632425833026572494297819975124181953389619455402442174761992555779483144235000490081588807480023065123644231287641580976312117552162303805326669113657278544868111280454456334568610548559167727509786726116399354855873580968887725916264138996993542491142014618838887804730955051025118833428087298133761819145263293910938691284147750206057993721375163131686243163906929249824030149265461409067114692996490646371491794932551847724333406063739667631664507166795783225396568018047494673754678632952834265383680383853103289720259733915804035797, by reduce_mod_char⟩,
      ⟨4508535704183127358068505550870270644733474353458905379616311349000926548407365828964249163089995189341868185866972132817421796057919621890644899235042147287043276403903803022490373262494571074048075368680928200076826661566188155442050870914276025741666100865101986385772981406862085485469130882213643710867540046705774202294094693554473021858487260186521888991044307492360182521244658245388449508811502194711319969366323742706521931299749732057748093572099035294703519471412283717088575123509240593047791296547985425733423416675662465206569487053523839862376451659433227817284735736292517690854971261046188461436300448844604084932973516553337104080509994774538407899852878776815608225453992393172548666781895862722759332731652089460751437575391612031840323869189434146889145512768852020322299357649768168463261018337361880574654486139402186380980017882282254052807866560762231532508480153919901137596643417044407463252173722529996748091563725485238032777939449980080406030844118008018224338412155802598895459179880898754237213529568951401295350675955411935709539424881098330690628428179157567039028735552455675760579637840821, by reduce_mod_char⟩,
      ⟨35696941231479243996136706372929561940027215562818218290104813291226627938637996471612669092260340730825638216415905419577087994319318976783256479623991338847398293843468848371230851847165435057991506612707377775673725430048010101328618950877841643041590098899214915369180664937515416311965820673949639024082384497711101224271919236547623629515851322230029253935328734700687149270306768666303660913800134545464121872316273947785360213609201739518929101557193514470475174259872664603767569985746593188890585717862293232967962593195567468419181855735855451628615600783691814636878831125790205042180128377566989502507537442702693962357907675713558619773523744695506549763627124862796861946374454425117795536241752630524083136974954046574240286074953390342682952026131241833128210923612035794909195294192790210082754695459087914824795824184583692159096681240786884717851032813704729385506931777378262501567304301460843001879145426881732660169392239183140824471462900660573110397213104411775685333704059980318315418792216995880304150969129854555377174593239030247238410374222170916410685967415283832943122016052710753549552427762558, by reduce_mod_char⟩,
      ⟨15762736460524217159116061379327047847095584384340941815170595608233430538818248947470681153464237707106670941010361596010197733356035966776797685956517622446355329339433244060732527930623615639588051410854918087725491169512371959914129381801151178522307733529761789792557030463615675854654628099028027682064573746538731892514411856490110551503991263807385225017286214938289301577957938673444879119344501001786297444377718421511678813365128152610472230062171772826604142653832096772104179357094025642117978842924643937071909656398071665502370299839094521975441894604568411848176000586640321704885757785280427219621265014880470652348447480398894656358810842434653422282709231509896776195207486323718923875723286136746833010713402186195652534242694718628396953507316995215804029926622671909365166210295358309175439261062916412142089482583514532974512302326418645387863326547173521051443103310500625360747918144815469520482050904921139645299536820204776811929305483536047789294218232161824793020520391694488425401018759128108918371892265989655578253154681121632283651209485546799910049481174815186057796571541783685132658754516658, by reduce_mod_char⟩,
      ⟨18095462272006821130017819217218376000199905121879377247655815006437944992476939693674545337200429661611256674716262630300592357863861054854956486720687701260586124875040667869842087620587103579694131588147100132701588720768922345829644350090388606138989616274628591992031876302157529515649492210720520332367363433650388329227037895743189198600252286886302827295965928551286600471338455693764172279741276992021517381358715715197491136747219235678254986125877217385262015829450418970112119212556865278265925827242050216709937844542968024644121147084170080021346385915986683914100743032304423438799705356548968767337832339684964928362064897003664452431296672591541591474979621392809326757348289672076719232655516880560283453001925544509014507136900393892916051310821451405177393066165849069650823132333800266123485542697277227054927493336902601829135785348304008480613631654982678329761554208288770239936446076821485882552519408232664403402355564794192628477210459880801086959257590513971894774146030669156619569881962409497617331198360764959625061964372481708378572922842835181848247952588250199736354602035247365288683320684322, by reduce_mod_char⟩,
      ⟨5565182298221861346533164533925132200494821009101782940335531492567181791552824500117994817046173866132117562286899904315746396671838212329754165317000402625379480145874561683192988086993517179987560251067622118072701804773072458249852874428685337245637408736756956332316543482338951940862335545987717109636078222754996716932854888908144113614694663104508981412353096549284510186777762100916063532746206034159682557377485425380264207749369692980013971619566980602814569586683531316132725463009819345524147757212037905798562412554064368344214088591004198667251021541639333016230475391431770905729118699651271805362977795021189706708892126244408144325431384909263806389186249022471606739063192107826611599894913947874920534166657361790357933618402958536495532431266691003812947363803389908774784550550725753324856917154317672204221891927332533231052950692629348614200590329846757667138694177389259395507323318776000148533528570702343461669765683214929345312963334862253020198227332598821647600426049208737019634449779810258892152128041518301915532848452081272445661144342043088813970545588370243975720386806188606476680709147064, by reduce_mod_char⟩,
      ⟨47910396593028589358399428698728385299465265195804692133963134742970037155240095306574847114541550370753220137615957961027328892372172270759631925123296852102332308737981488484963393045792338012728431512436104932463102829030318897760271167591642819232269669801119636007798028808819749896987432957630583838549162063967151097908602986085068569679474507396645788895428272567840883751526807566669355796827737273503199514570924256386455116818005826807051957075259719628366938809807382694199296427577671078212374286358936049723982262929085347608634857835449854485154856171967816912967007667276925106501710229069837638542678882863201535274739545049970925403162317553453158614126620937916002910025629584049020062913868305781315300666023213849535619969553924265762407320855629999697553615791826499298505449908795818580101374344030204667468655714129340356690623949947248060791533454126418736609197570355355715710089680271099575681322565094732741266785633950702953251540475912603729998017127739718511015758994232616370526974849452366960209570565190079061473757002440991907543622158347275447394436176976588037950617627941299850049775133977, by reduce_mod_char⟩,
      ⟨47816958076489750100071540465073415854601927197449021422556355143194421564715267560235316211583865528353126778806767956140099363575259979438636944167116197312123440938591592404807876509058146614657091844059814072805547524039712895409383763885717962370449115442610668420282785386566500521016896742207992845733886736184027488385986501442832377462610368217093866647747306546361985038749063557911074894111018860911855996834205169920155867193086391081773150093058322260668727228551788130343475677594404695655161721734392205295404820753293461521801370665813452954964512629759575660325767131113297289563502110073872932524089281385934354326459648137115720398130490361066162316555320895204189722075749135950465518626070533987377437089071336877382596088585182453227485134195451268837798995985681980330000450611411539590526605546875915316172416047045380738318486559889313353991573178002398992925026921935149091037087332971575521662791853924481008298803218857495655856905064931706972713404083671478584897175345749535325725336421870275123565805970066014748225253594165397301283468656511779475072630398478555606074436678188143647939964955762, by reduce_mod_char⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem primeTwinPlusTwoForTenPow1502 : Nat.Prime
    62632607648434196018438875651859966351372030867490924364390094276791224095569605684649397123249103103324155836625709153723048862791851387724686509910278864883902581535897072211205476437918477904365133319146524995776324777002317507025092087543826725970532863531287373780275958091953600715483904872808494141023672694374273766731603930620324575189304632807916681676984447152290611818982348049074636800611421728626598489615253434403176568204468110570123362182074631639300485878546775564029415009672051497679283529839362936601370132854185021115174467546015354436471909111077043792977516151987741858139439872998678162417600370714327938046114382136440908656844290488476426155195908823515339228829899842554335122556993028058693668498664668528872193673800064912026679667666243556640925318272850972835552500192746292005905863653891893469669347363010111573308652941144155159844257251248007235354715783904048901406601098369412440179897737695765029820152009574619898829806139911140701683655842288899485874927695458778326909418298454042080774203866318082592166770075830555478389334813830267121530515291293715671601067392352512519836425781251 := by
  refine primePartialPowerCertificate 62632607648434196018438875651859966351372030867490924364390094276791224095569605684649397123249103103324155836625709153723048862791851387724686509910278864883902581535897072211205476437918477904365133319146524995776324777002317507025092087543826725970532863531287373780275958091953600715483904872808494141023672694374273766731603930620324575189304632807916681676984447152290611818982348049074636800611421728626598489615253434403176568204468110570123362182074631639300485878546775564029415009672051497679283529839362936601370132854185021115174467546015354436471909111077043792977516151987741858139439872998678162417600370714327938046114382136440908656844290488476426155195908823515339228829899842554335122556993028058693668498664668528872193673800064912026679667666243556640925318272850972835552500192746292005905863653891893469669347363010111573308652941144155159844257251248007235354715783904048901406601098369412440179897737695765029820152009574619898829806139911140701683655842288899485874927695458778326909418298454042080774203866318082592166770075830555478389334813830267121530515291293715671601067392352512519836425781251
    16510637220882298986167941571659808370164731997720523471949101804327473575395679581560399437013810125400561668850963556237981655648965526924976009911264856256781699188303388618996716960889144261811004196019018585029999786696304584087567470865691850630026803131214493563394152239954023391039707682390292692003272646972833124022824104374827371230151747055357066127416073697552991359619772224006892978015001400787426875705624825847093462688273420412059072822552855060235086776831560384013441247768917649385943992090946573226502583879471464866537901212833794397262133095813032713481782662208462413506070252425990903663208069632260637342505846605574898610888209455825753830916814958107255757966526973552980426589077835165642277457951401049793635367798115664628284093502708885666004358257669673219160479519258248265071367672533927461839726056023317392446669534032089475762900431789714053501193144477954981873666866232550768917157863503752052472182949408050740728861654077087005419317913259678596503007749034978722483815903215613870219551502474487988383609246615580762004688459574102817941920201281633653334549489308801746581823668304
    522667868613994787587379064721462753893334545129948832987734603566231295193842931261876306874966575687849988604869930639003693265571419102594989770939219252334660072563745248177497944977112822700928314190782316908189023856433414832715890360047623514350775220853476973417483126006655436624209977399813229603034402628660026650584757921229899615002663554103169213954505674324806523136748121438937133074957092038258894123063778269385297348059145141742743230925758014975476706517280155286386840103292514449801932185981527468948885030355255761329622775733715057373046875 [(3, 837), (5, 18), (7, 16), (13, 13), (17, 14), (37, 16), (43, 14), (59, 22), (61, 11)]
    (by decide) (by decide +kernel) (by decide) ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor <;> norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨11066979644498250481401461078916753413783978936889967778192706648654179835961424837971131266839410522008474754480414703343350820172270232636686609858216577650857502221115077048448528366318354028446005846742668795920163010787796722954920536423575727000380192235122157057134048574182037499599385703747228787345187413959618340123298242616815565182355275675577144931031364607416054056413889223659777040847707602811996458350893005573285120500199148206925749827976951086516189002624370543841817702074144175681642746922722332607159313674842191713677039796979039416744854874436317857977791712134270181672499747954887098658005680378842384005461150457649138262391163043756838573526374568231487014152202535121651063918015932521619237844261245446434530002940588088240047597863173227972067795047203256743409360215335609764936341755996673769238828150775617745224896808083430389062799545819552878865725837677440832410542233210833076812621877803813558074829402009487705557770768679200264541580880504333050486031489218405154244400434232019886639897300767726471563525758012138042307910110006192335559198371331518535430961855819569782429449074600, by reduce_mod_char⟩,
      ⟨45114871395400762130724231845123574269069598828836465234503997036744887273747884765455844728546242667111424140342449868648273612727391340383221120863577631858118404214259444730089579995896027429589554978802169491747901641139816834732689605409229941299907571614461478626404734725313707878691423988608429342695672962284008595841803825430862420521924182997043706083173457011434410092741735675309252016531520969404584745284846065734957216803765777385659273648723263633693854397039007624104455444029018288357350733027976630998429163456118278618330482578908074463515544317175017750517847852075135042820661884803496599071870520617570342637650885772033679498490515553481431674698884239735733193263690315559875112941187907891068581348832431137223673311304107679292884544637355643719146616181927670180647120037284481854255981102935848774884091787036110738082674249013178552271935276171205154223143707437635700847056685204485544967996830872251353567648435970686322680009672508628894758472616339104850560513754975435768829991243807660338127462423659749375628559863789241705975850102578007520311789833860809949324863033963935324187694793608, by reduce_mod_char⟩,
      ⟨35912968192371801915690730238054625029447612382695070519645529363731703536400663848649158344433065422304669448700121071810383115071066122452747359786278759862542596297083747170100209863849014890449646973278153254001710840530449995648257715583419021644407277665825722436654838247909414701587243193790586107599449336836257387856062030641900195149924228137943493143112309192280330372136019506353871439771808442581528379193469983840322766924067088816876965942526484547069778487267232674455532341856849233823158976709041860976390899918316454510367430643784988072232674222706070355675215031586588490695799968025219363438717222175241060632776115054010465871567762786744777151448258870738437195977530020948748138441480257624918908190975029363229269158999536325979851150189448729317867205253545308057680394927772721830841403663667202520778120720660680931265172108488953266178703371487452374280488115267598777562785662732546001438096349133638968473938365154263419924019515735344432121219794725672317488188523433950737058453524431486249058560454631453153371537028243530169585627090345698690535319627376690086103557019529324582919962636375, by reduce_mod_char⟩,
      ⟨54870914728692760881151207379280003616797595070909642819390498723463385053083589746185686582786220560673483123632476854194300888037399704385741994529494465485330152991556513978434860349828544857680092931728474130757402618653396961537145469595215525947846631564775421254735995239115162123680051378331188894575830185803382867801851264625698044188336262951989294163999798864763915129927307066062288303882826319648289075222091149471472156641910308992944485484223373659514152142468661301144691652154905995535190217573021609104163972778850589270538261250139546464335905119496941839485724659163679501776689252223029998863801988671043945260343572621673248858719887203723010885098352043927475277498816492309348689039058735854407155923761475526059357190467096603681799072027084956415020229833767459826826833105504324653571713450594922236839675496785372011708749730820349683889996068768194137078630188041655050032612662533141360066295181342111630784632003889814279598984357044538378802621029477125774836406220293950371357317971609656344540025056104259915070914684990308811278991261914214555750591888195397184988018969456592674108116249748, by reduce_mod_char⟩,
      ⟨539478277929678607922004492279544778718044946409109857209767904828786000608475506788482355580514928512623947506672738462096158292569221491905946025107964111291753139721745831550875144727463648503216415287053562786493104618311959962403197148321576513820347525779596122375068036497315193373616109396005165429029330897195810804074450925454774046985188285541086689209747698820457407710517274837419973888534156769790724269688125912460756668445593943787830872319211786358596650177504027460863529337668750351852974956346296597118573597788816686731331633546447259959855681575451599256987753404086166310106696626388584692895626684723833655774857355621039582746422280968554747450933612604641764975947843343520690322312481921802014388233134825685410749095674669825675948659245413009420428399775945706933549397001252807303214277025431469760545403097055915667776809725603171878431109911724392802511584020262493034558550758794938379761175982627010140648478422771886863779912957403764060574428811867400674542012328528159825962022136995597906129182832435235057356697375610670365403988770719825233080253189608625206064824133488371907986704454, by reduce_mod_char⟩,
      ⟨55936076120915923589144183492784221737460006978216070205577898320417501515115595467463105797511378747759262779965494563386134907576399899110964033997222903664186817462748452816245080134640519662476406488668390421464199233770844256553936437397805110748321286445764756986766406855930526905626650884318756366040325064963810419261934291010491948791557480342064651655586144017870417742955011874814783135417011167876667694656838232300095434549385532428552614981344451948131774229382318684615730527170216804374929959612464218508160904543072049559035490114422150158018798893803184626687049275374468833389688315898588591586306466051158791459129113167489022827851493182085767473449102186088227273221725154878254952601564941383381031844778737942576970151237260616288368292516595491898623684499146654592123167283020844664500498033186445777121066992973134227821193864249686132356836779299890074203005063801471820228232567123158002616275230054335369684815735619226717268147165086115920003331223315352598433000937316962133809570868778228002491014040266281461967993371722098419946192659843705437589628757517711761166409661402557004278707487009, by reduce_mod_char⟩,
      ⟨62454705536819811554249173636028347564173702526361344378074137045296604562384501347335427146493268470590814186722072521970571180022427108926913095424729229041918558626112661633433932677744337796594748102867395824826655450271979383430634961537400700732999784302961532264997149389202809594919603214462623583482816829431758560701417017044601538230459324009012300649776199957197291759044327901336427645081956343132064849400167597148875422595669953894945182942909553003704417055751486575133931043727200736653255243387936174321529239957013528619867537701689129641585837196971461481925904087652822498273996743398947233559063137602743063517539803019824541966126971894309211811806154814426157216878664665890161199528910135147720807157058421716169074299974806916775077379655199941595229082803161125101237912606721439890757536440565620893242074681459838428920433574814281354218284128809557927792481734483761909563268159403661367159732765003303288767352672519881891790060204039810679570979116333399611286396051968076903502370605345388938566529918178436780991454157103660049522230760126596504817309387755712527776620755010865974069797125791, by reduce_mod_char⟩,
      ⟨15688905219297567044794299492274007589765817165138033630573558697141880538868369531588904647067509585627073377391804232164604977947088469070421754381694976764336360871369237329713605668606820873534852157156163938198104083614217192561230255572614713774072208782835831990982420983793722071124393322286831768175889374742126170804327892837249177855355635861721570706507338736290417086396167940156833969343947362206180349986160025953876677587882269942076213911533833342875532987371866568599063290298300028965098029000128456511233132045021807220078291797282628486865179527222507864667696426270021921317741101840626524302379679550766784661973629254887995628803278393361322624220554357830776692500284585272321279597543019397436897779663258532043206999936777051406579427595999210069940672270740698844673505431442429923389597756444717505565526932236865980931128533902180134546090102644652405667810852618689442285445831214541929429151101960450978994929679364772639686199593516961889502014842248196515007770257232229282018964050037832884119662579190044542839254926486629388429449503450884048192464177053438050309313503500712278101784088152, by reduce_mod_char⟩,
      ⟨2822745296167924796186234106745886305680612029060239743287255839897824648942911569252099597620421184248623533280998439268193738763941233939399027730670795070211486051270325861373267456615068871329723020736375119507235987908594747063105874032829057949189544889758259169476554301019461884858085457747515148902537885449858057934026935840903989533432729590869747471594696747804899784068809325122838819657020891227339888418243920415289435163945970445132304187658422850003567519636673071422342260315806553400761610656165483656972919322123519991329703841724043786153055223196327199908343953885191510818642704425334858929372807420393784006408402670949262528355433275933688565409670894966011748403561020125471225577469836573155808183732494424276117504145991823158098120563932339118917079490073116136962306894444318152696310768681227837228095415051822739199389627850980724907720240408218235577546871116506645610850027084721537965839607563489184538520746141982320931035974543835894800972448284510927389186772995306293149959474972756345337059430290573595469357618587492478295099392044859167515157688141812631048057426586689782181539135885, by reduce_mod_char⟩⟩

section

open QuadraticAlgebra

private def quadReduce {n p D : ℕ} (hd : p ∣ n) :
    QuadraticAlgebra (ZMod n) (D : ZMod n) 0 →+*
      QuadraticAlgebra (ZMod p) (D : ZMod p) 0 :=
  let f := ZMod.castHom hd (ZMod p)
  { toFun := fun z => ⟨f z.re, f z.im⟩
    map_zero' := by ext <;> simp
    map_one' := by ext <;> simp
    map_add' := by intros; ext <;> simp
    map_mul' := by intros; ext <;> simp }

private theorem quadFrobenius {p D : ℕ} [Fact p.Prime] (hodd : p % 2 = 1)
    (hD : (D : ZMod p) ≠ 0) (z : QuadraticAlgebra (ZMod p) (D : ZMod p) 0) :
    z ^ p = z ∨ z ^ p = star z := by
  let A := QuadraticAlgebra (ZMod p) (D : ZMod p) 0
  let C : ZMod p →+* A := algebraMap _ _
  let t : A := QuadraticAlgebra.omega
  let k := p / 2
  have hks : k * 2 = p - 1 := by omega
  have hs : t ^ 2 = C (D : ZMod p) := by
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]; rfl
  have ht : t ^ p = C ((D : ZMod p) ^ k) * t := by
    calc
      t ^ p = t ^ (2 * k + 1) := congrArg (fun j : ℕ => t ^ j) (by dsimp [k]; omega)
      _ = _ := by rw [pow_succ, pow_mul, hs, map_pow]
  have hDk : ((D : ZMod p) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, hks, ZMod.pow_card_sub_one_eq_one hD]
  have he : z = C z.re + C z.im * t := by
    ext <;> simp [C, t, A]
  let : CharP A p := charP_of_injective_ringHom (f := C) QuadraticAlgebra.algebraMap_injective p
  have hz : z ^ p = C z.re + C z.im * (C ((D : ZMod p) ^ k) * t) := by
    conv_lhs => rw [he]
    rw [add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card, ht]
  rcases sq_eq_one_iff.mp hDk with hk1 | hkn
  · left
    rw [hz, hk1, map_one, one_mul, ← he]
  · right
    rw [hz, hkn, map_neg, map_one]
    ext <;> simp [C, t, A]

private theorem primeQuadraticOrderCertificate (n D F : ℕ) (fs : List (ℕ × ℕ))
    (u : QuadraticAlgebra (ZMod n) (D : ZMod n) 0)
    (hn : 1 < n) (hnodd : n % 2 = 1) (hD : IsUnit (D : ZMod n))
    (hfac : (fs.map fun f => f.1 ^ f.2).prod = F) (hlarge : n < (F - 1) ^ 2)
    (hpr : ∀ f ∈ fs, f.1.Prime) (hnorm : u.norm = 1) (hfull : u ^ F = 1)
    (hproper : ∀ f ∈ fs, ∃ v : ZMod n,
      ((u ^ (F / f.1)).re - 1) * v = 1) : n.Prime := by
  by_contra hc
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 : 2 ≤ p := hp.two_le
  have hfpos : 0 < F := by
    by_contra! hf
    have : F - 1 = 0 := by omega
    simp [this] at hlarge
  have hodd := hp.eq_two_or_odd.resolve_left fun he => by
    have hd := (Nat.minFac_eq_two_iff n).mp he
    omega
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom (Nat.minFac_dvd n : p ∣ n) (ZMod p)
  let red := quadReduce (D := D) (Nat.minFac_dvd n : p ∣ n)
  let z := red u
  have hD' : (D : ZMod p) ≠ 0 := by
    have hm := hD.map f
    rw [map_natCast] at hm
    exact hm.ne_zero
  have hred (w : QuadraticAlgebra (ZMod n) (D : ZMod n) 0) : (red w).re = f w.re := rfl
  have hredIm (w : QuadraticAlgebra (ZMod n) (D : ZMod n) 0) : (red w).im = f w.im := rfl
  have hz : z ^ F = 1 := by
    change red u ^ F = 1
    rw [← map_pow, hfull, map_one]
  have hnz : z.norm = 1 := by
    have he := congrArg f hnorm
    simp only [QuadraticAlgebra.norm_def, zero_mul, add_zero, map_sub, map_mul,
      map_natCast, map_one] at he ⊢
    simpa only [z, hred, hredIm, pow_two] using he
  have horder : orderOf z = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hfpos hz
    intro q hq hqd he
    obtain ⟨g, hg, rfl⟩ := primeDvdFactorPowers hq fs hpr (hfac.symm ▸ hqd)
    obtain ⟨v, hv⟩ := hproper g hg
    have hm := congrArg f hv
    simp only [map_mul, map_sub, map_one, ← hred] at hm
    rw [map_pow, ← show z = red u from rfl, he, QuadraticAlgebra.re_one,
      sub_self, zero_mul] at hm
    exact zero_ne_one hm
  have hstar : z * star z = 1 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hnz, map_one]
  have hbound : F - 1 ≤ p := by
    rcases quadFrobenius hodd hD' z with hplain | hconj
    · have he : z ^ (p - 1) * z = z := by
        rw [← pow_succ, show p - 1 + 1 = p by omega, hplain]
      have hinv : IsUnit z := IsUnit.of_mul_eq_one _ hstar
      have hpow : z ^ (p - 1) = 1 := hinv.mul_right_cancel (by simpa only [one_mul] using he)
      have hd : F ∣ p - 1 := horder ▸ orderOf_dvd_of_pow_eq_one hpow
      have hle := Nat.le_of_dvd (by omega : 0 < p - 1) hd
      omega
    · have hpow : z ^ (p + 1) = 1 := by rw [pow_succ', hconj, hstar]
      have hd : F ∣ p + 1 := horder ▸ orderOf_dvd_of_pow_eq_one hpow
      have hle := Nat.le_of_dvd (by omega : 0 < p + 1) hd
      omega
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hbound 2).trans
    (Nat.minFac_sq_le_self (by omega) hc))) hlarge

/-- Binary powering makes the certificate equations reducible in the kernel. -/
private def certificatePow {M : Type*} [Monoid M] (u : M) (e : ℕ) : M :=
  Nat.binaryRec 1 (fun b _ x => if b then x * x * u else x * x) e

private theorem certificatePow_eq {M : Type*} [Monoid M] (u : M) (e : ℕ) :
    certificatePow u e = u ^ e := by
  induction e using Nat.binaryRec with
  | zero => simp [certificatePow]
  | bit b n ih =>
    unfold certificatePow at *
    rw [Nat.binaryRec_eq b n (Or.inl (by simp)), ih]
    cases b <;> simp [Nat.bit, two_mul, pow_add]

/-- Evaluate b^e in blocks of 128. The identity e = 128 * (e / 128) + e % 128
keeps both exponents small when Lean unfolds the modulus of a certificate. -/
private def powInBlocks (b e : ℕ) : ℕ :=
  (b ^ 128) ^ (e / 128) * b ^ (e % 128)

/-- The twin start used to check the next prefix. -/
private def twinForTenPow1900 : ℕ := 519912 * powInBlocks 10 1420 - 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinForTenPow1900 : twinForTenPow1900.Prime := by
  let n := twinForTenPow1900
  let u : QuadraticAlgebra (ZMod n) 13 0 := ⟨3741325233516012571339755437218417749426311968102209235567890399386295045086590219719153841449253589100551206554866682891617369665902530202800742837403168374939337561401047926019125209955229375177912673065240135611806068593141468001592181202906191702725386824286069424526057939518490199501957878638171038461655191617886413992284584744118962187054461100887573656069724360080601910484448694446969673873167440783134499991477401244914271610314082546846355278862338140742496835319448883422069299265070054565187872689710294689725330821730039550902702474213307578938111281410228500328424533549609899369880875196061096023049472713187614848150360489022927803010267246372432285758701382196563414050080555034460746156640078589083038470789750514209898779736484109611347421239658932936063570577880455604631925944773706457093074548722602767897608389232676661113472940314213833687459387964019385729621021403916238855939212966163727312313605616083885212354180468295358687808293922037973561548840097808444809614121099910177275649555866261413983207794705151104259144721461823367909767900350248432819104488506153714544583587371733482194853235269130665884376828573579331812263096520894596756852263856133412321758194563459841728084972001904648334090138273256468574861637091405478627931965765848291438384561734406573059599939376549268975688076409886761137239100365368737538400158660702244740620275377132123586645694056168067657154984764818530539419, 4617043062328872151893305606336367116172244047215164358754061687443603396752473323346162200800209998288920411046567113145816807944088271377656410229718228727061163125225540616875603049178448978822005605596821319935019234742437153566265778124058785899137069054024135689518967227973501013045751522096881210967954034567780295041463872625134579018301752822399414709082085840369680272876789874709440959986890862737327110639012641454818752584234149698402852637593871686738206353483662776649389979558336370943030859991418793867327040560104087526328706501290483893385932303578973946014424896992977943694710181974147926714303270162160411100339344207477569455823495536023955227299214472854237870294060143907366118662121777042087595310446411729570402590578566669695735849648253649082616344209968405829878864870427071783904916066893215481168477645015513046233003086723938070183569338244037363543727418659426068942840158340358828346370518872503023910447450896940974235682374903827990030708376050957307099935920384528528490461981199234023416202056987725770085243829896105319605549233724906669481008802842107517999720946021137599416479283384670087540724162230113192238340374003272302203619435979833251938157288051250831302406512984172602531485891625273101540098014408429528070936383416351527159312653345254129765591251515296146712613164953932776990898479619975810825292036693741587048434090056860366490433756482444298066309186655188441293890⟩
  let v : QuadraticAlgebra (ZMod n) 13 0 := ⟨5052570680628408895512690440756003708577995792760334365526618123410087460103151799753980701668932627381677770249384408227574293392882958203045188612197848598562667000566731864619997793264776445323181312194648776538178153272794083658042294861912317199797405524629941341613095346132806242003767934915711111034956625351983563762735058079344357187452426639431827088701156737189851524645244185258843407439434908151725153927475334820846943684009018238322558284007456695955714671049154085889580413665218593607891784105864807542290986618818780080398109486436708026849703996601174486613089741248091229503520758389549059381123647770853216326954608915680262245393892945285782103647131357466134730364622734713198708954137660655800346907494917595491259588320279854007368815215330651388475079213782295980630212525181086905468067209514426069716271643150549727596417392596690404489256359472171191908217482349877931207584794268585959925819164188867603784492390201151706226578032408786721537830716854401592169768860308608691173727447597835813625497174191185688333981423918139111155736233618100746096853163318724554649492422153301346182126045529228041658104246671730895240575328978534507466993353735669699354619547099643056912670103694797970325224422796479896184405500304868658864282067633990902192924935955256844357909809875497765464137956802530097496586771309988501638706989625739823447939444722961229722878740939081602995125241787264691247318, 4489505617840478562217955355491011145291608605850802988698097196698745693687633399428640696953814082835892903143019126580051060295611213324321779264216490624309077212335040551546423616609180044026172033512078347114462302484195053312144772080831365411920880883814423947532282328739846767652833274286568371897208879515076117807399374439985333712698265267490164203301716971029967434840442544484590942214045635934898855595212361191374214386261774748972663588136485398912615137911566923028667255778223692224600824231147635394911198138909892468496608376401706164478680070187076282868257118122590260499950504677716485857128319851773503065034271835060551649863406417045373970349310547948952944356821993450245593271321731446909133395745151742723321208738702371718727292398364721618483010738533090352806911671356274801977348338564068423007021799369384661217988511789403342355291154140958993655395549262096283311051441903704335695131513859730659268207678472186001423354428272286656983619050113270361118460571193805703595055777949920143157579083814165145518646212679108285890549327452788410541075796067027494802858590212978463054362059741627984640219928150477937578449396751527292034756189165913231587678942388391034930471987749681355629157343158179987968885737645357048606005829140164850106963490440400199651876210141411043602181137718337756314606328729521390676091218713504551994476754701241938401736565389518762872988895602080756183155⟩
  have hpower : u ^ (5 ^ 1024 / 5) = v := by
    rw [← certificatePow_eq]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  refine primeQuadraticOrderCertificate n 13 (5 ^ 1024) [(5, 1024)] u
    (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact IsUnit.of_mul_eq_one (3199458461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461538461 : ZMod n) (by decide +kernel)
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 5)
  · show u.norm = 1
    decide +kernel
  · rw [show (5 : ℕ) ^ 1024 = (5 ^ 1024 / 5) * 5 by decide +kernel, pow_mul, hpower]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨3236711455497272883589847647395197033137603365791732507578705501271930031917478560196815438664853898094657783800492473417940565285693633437563849110241721121149866399546614508304001765388178843741454950244280978769457477381764733073566164110470146240162075580296046926709523723093755006396985652067431111172034699718413148989811953536524514250038058688454538329039074610248118780283804651792925274048452073478619876858019732143322445052792785409341953372794034643235428263160676731288335669067825125113686572715308153966167210704944975935681512410850633578520236802719060410709528207001527016397183393288360752495101081783317426938436312867455790203684885643771374317082294914027092215708301812229441032836689871475359722474004065923606992329343776116794104947827735478889219936628974163215495829979855130475625546232388459144226982685479560217922866085922647676408594912422263046473426014120097655033932164585131232059344668648905916972406087839078635018737574072970622769735426516478726264184911753113047061018041921731349099602260647051449332814860865488711075411013105519403122517469345020356280406062277358923054299163576617566673516602662615283807539736817172394026405317011464240516304362320285554469863917044161623739820461762816083052475599756105072908574345892807278245660051235794524513672152099601787628689634557975922002730582952009198689034408299408141241648444221631016221697007248734717603899806570188247002143, by decide +kernel⟩

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinPlusTwoForTenPow1900 : (twinForTenPow1900 + 2).Prime := by
  let n := twinForTenPow1900 + 2
  let g : ℕ := 911238936146838137957791103014072687084368886222598763759131566823273963008278056112500690586077696125348628668678759892413890450026484524526780469554055199754911033731925564834064568467513494070913321213409686353470683189254272120563392374587335427838935929957479445791830550242552729062186120807000053988683627029470842380032479671733817205475744927644835683652180088856705577432303785159937069511177091613947952494342061227524371588290830645309353032103664383356275175443380555364987691459514999173411890209804402980525819382732836180185121700059704397598315711253279355939702483063508275839426896731360892786844198211372254208672853124384835244479215249418574036842822835859763597001576314178129612938704432408757513451906300456357320925261784602772053883634023055545687802093785252700586987593498180198228364592106325881625638365656345975121371746402506824397223133291234379627378974577782138852576780143183880517244617767082911910283970341760416197198599619798971253881641170377116513198818788220751872413135814072698466711233778563060403356138030830886124024069585562391774156743884393251619446148096525151934627459487847144770299349026124115001596810901609033271879634079650217588882143432743774348421232672304452338259936945263601639755163330543012936517016155502653190636015980871647663445699560092155150084502219119156134408905017093071519376545948687993101710680889012578211943404371969218571946128408684001585350
  let v : ZMod n := 1661859546674287563335625509235515473268311505834686864979795847836771438474391848053686696645018893255332564532049183978848778386835761864251708617040354282878091284351301793227499362107257728106379085758214577218658381014880100177013659193090400868405375110117112311083567773082616023083204715119546847683695366816687523985854719264034379319732419531400751316393861759902324047665485847015067488962147534799558169021967361862131324656722504351647132629710137581441159161233905294249222477637576332719497500068776141726600212765307468402802003081601939629436060047616537457792267924463556676313004316030746992372879644532561766735011440594333059123458034842880767981086527337690387865043333336059414660718388965225655973729893680825836804141610187533775087168263953651466218816363526568014041307329405429336465604414049789806583085222736590436705930194217052952452621472109741140099161365355612804735384229504245068764672013071844995172937750118594285647212300284775433534319005172638482197436751498988232956778381522210993131010198181528535404746963195771707580815135416856044743761639160459494936622428678461566844519712848428678017637329723205441809657130648327219348697848777007133447382816744269537750164368074462575209159420933941668745488953391717128130676873627502949550052597297254075382764267826535878574285855975392408021909454109488801271461576236284685468991863484931394160645659965028100334253217139532076974104
  have hpower : (g : ZMod n) ^ (5 ^ 1024 / 5) = v := by
    rw [← certificatePow_eq]
    decide +kernel
  refine primePartialPowerCertificate n g (5 ^ 1024) [(5, 1024)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 5)
  · rw [show (5 : ℕ) ^ 1024 = (5 ^ 1024 / 5) * 5 by decide +kernel, pow_mul, hpower]
    decide +kernel
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨4760734706196846880366028752899994548135087486638852423471741351759571632217817527803333042897605960429550850478799451166539245540435942968026714903641261871772714963385577915832223370170043012253102123248762693846632122220804503401446893605122186427199680714875625248986529207731340584017897612621232445609500412479756580253083577943606289034511779170556529397371231719109545250134448560045417206741025888996179614012262140756843140234050061109356940653585838528608345708472174560030008485500834738261103921276296167302228588229506568930161226287378541567908242341426562704933625740689891258037523810720862763549540194083457259480049663442280606074677146185350982179901199594588837158362104385628878472578918266979986098651167706949276032029262495059835891815635968705464084843325780161487957751339592672243782223317698224542761259424788457922017142320121268621699591351239325807279856450564837088570003797503978512867088189219721612387132520596441036304057384865894701214386236922388698884475536198256438889467839267130256538406317844069020354744221394325408488669915801841434174685015846903862069691402730431353119856948746796525804384600401185788008756997438796964937790176500440359280422573928093590651078515237819498232736160892554530064383894101262363091239664393218546194970286723708071369996325013547843232353659673538964181829875948043061823585589763191439410767058007250581689434273087973297084725176185201600531827, by decide +kernel⟩

/-- The two signs were found by sieving the odd multiples of three in `k * 2^5050 ± 1`. -/
private def twinForTenPow2035 : ℕ := 5215287 * powInBlocks 2 5050 - 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinForTenPow2035 : twinForTenPow2035.Prime := by
  let n := twinForTenPow2035
  let u : QuadraticAlgebra (ZMod n) 5 0 := ⟨529032931309379060517605181464973775427322317646926527505864124516478072192964809617719314466813264694444705386335435489424663944964421059219650262738198850633601409202205287084579756931520155672254467219486797410394035491370778428532913146846463337151096873160408627116081790000427151309248716946943146894757114758746732645353156371221382558644571158095593627228833197357466650536341956773818488034782853027198511778753009628127918700901091735167669024436645262966149532213369834076330331003297978124561340518837910363788094450822640259818179125913701781387382787398139797794920491894661522134072646217682710147688151929547850026698804582974457797457699742740714281853019216343800362427423642630907348660398844011297406480072407810202153133887355303119973452703582132936596117505450563206672027040995532494638355844856525640986872216290516171601616178186318737586553530645463464265700613475095879968020144626283826344928207047074662050710717625037390267824788909432901891512728155319679382707402059399181664623014220874512054780438923430815375513646686377473769377579906960406789070004806312322796018012726173972457145131779953853808994999049727112707022313944395384415029749044466566699886283206775273280191900269677942875845800068013173101020053899007812656861985425839151822929129461919817537778719265679912555437998983106283868553596351550368811590049304166775579659667552241020802708946470165717908760378359479843315984686974873427179227493422311517700938897095563341206940424124050851080732293010274037227563856741535000, 691671947564310540170213493429217524527275062864899237093585101607603842941496510156878368714951096369376265187585907511672179130466134176686066319473102258088386043692841249679932105205587326974007282589778894301169605006613936135621818604241737368512765095414211469787259183084362769155734790811066384147249193515671995838502295150042669623547227398456124461043410522777521985789867078202705079940180413611589599524703173744468469179136856517200435876617607968472882240748063051544686874571764780806038674530541528808319385192043587529359119739876315257422490347204011429746622632106336460015605139394432460781614142147002864269718323343868121648502256611597790847274473890501528587541635008928404048419714016563810617217010077345009571341750360993460968182852443683891014701598995062669679847654193556017141978577206542782154884247688313246139196782039220329988095277398076378812572525797570033864347515484633657817327247736915549017547568653715330397990650758891261025510972295531119205979764348418576923033779115532544672182554952983446186026273064740804471383321054707861514071600889544766822983809088949749003856627978867194309064036454674106207240786852907531800851094729237902336333608610076142071006113989254311224570145770020396223719512925201590319553548862108752533003904333199882173978446041626361482011566382767526775346424270612797219429002372765127179015292885309155651096818641862543947710656290834478942506615754976802402388125313855347745082337013650784510118985839517362561867815268687079578645213401786152⟩
  let v : QuadraticAlgebra (ZMod n) 5 0 := -1
  have hpower : u ^ (2 ^ 2538 / 2) = v := by
    rw [← certificatePow_eq]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  refine primeQuadraticOrderCertificate n 5 (2 ^ 2538) [(2, 2538)] u
    (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact IsUnit.of_mul_eq_one (331754106483805266848492860791803887229479257685527752476788559032164369812951091217241008442367894665240519433715823122418745246810210726753189157869039794384068242884189936796241758014124451760472619100079015845676339866991869740654460762422026637644077485186127956303492615351107326341533872636316886060791359161756009852349820602368006908664902839781183573567838365858958958817705959659738620564495846576526766431712654012426932299725493852381743062701498059508882735248125351244114350248569095996956905096114052965089517055846720939696542773153452493222593399526142277017198441098798196495344028861552177789601333490442378195192998908009671763079767760764129831745519058728348909526927747253473895055045718486248118589384923480123201581244494667934396172848724989281388815133298046603378974732820795519163431542534314366186867897666283555023124166353704086887010682989334895590301169692750377448563393392030794654685293544442596889542710359853845817033392985596838258947863430613159394777552515055389760578574161699562876926213501601615473241820417609223866387686999716613843881863450951774809646888376983695655544384651089040416507111615264294995172224442251518777306235986288352543180084310347295917820808771021264729057882862566325762196579140829830917970506836763868709358074369055053572449726532748019869815215629512195468244013290970192349257644501076262979623917095146633234097441701260881940210520395746188380400945445012610567820260129881016563574985049911928792890740088971708362557718787516001304641415828157235 : ZMod n) (by decide +kernel)
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 2)
  · show u.norm = 1
    decide +kernel
  · rw [show (2 : ℕ) ^ 2538 = (2 ^ 2538 / 2) * 2 by decide +kernel, pow_mul, hpower]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨(((n - 1) / 2 : ℕ) : ZMod n), by decide +kernel⟩

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinPlusTwoForTenPow2035 : (twinForTenPow2035 + 2).Prime := by
  let n := twinForTenPow2035 + 2
  let g : ℕ := 307753440914612118402102017328267203793462927373167793525596889758189097040590449792889068533617912155267731125786708345313755786159284913134720050697817786062353196224475231963139557556373333101933976352304363587611015333518406218419473112752124852714303723543525639890446372406826583363733209670564942836953233870662111202325175080443224911573495945781882493813371719405187753925039453490151790045233802749529069530634535317360351807793994447729115325376868484516724980841020747322144401190826757695250035257809512865365591350167206053267359687770307383966166598342804991335502595436672258999573926730876363737217283186685757197461033562715840034762112380621111123392197550531421179241681327717133315083136573441631344904988632648560210039561935882078321040169055208315431299423997999271977186616934128580472038649924464386738572463141307974413216067555491785900622980195412744511326623324603896351737133622705724491606786952236242017039197153551881990647722502733661942020270592809689758999953135201643886379494513621189234222614554394683788956154256047039596251721069840678054938161674861884558054326014305604772369416191411869860520099059261938034752202046004370324338616798343525348850876098119493055061341476394446186244534282347785942616458739216582662052804340536952374647388368968107009787401445148092605571404298916499030472309090346027971859888358867380905942511014386567471265071139978924885610789596882480915437441843637218360356927998140747776690807871693624908818147016030979758343798633300432074786419944829946
  let v : ZMod n := -1
  have hpower : (g : ZMod n) ^ (2 ^ 2538 / 2) = v := by
    rw [← certificatePow_eq]
    decide +kernel
  refine primePartialPowerCertificate n g (2 ^ 2538) [(2, 2538)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 2)
  · rw [show (2 : ℕ) ^ 2538 = (2 ^ 2538 / 2) * 2 by decide +kernel, pow_mul, hpower]
    decide +kernel
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨(((n - 1) / 2 : ℕ) : ZMod n), by decide +kernel⟩

/-- The historical twin start due to Atkin and Rickert. -/
private def twinForTenPow2670 : ℕ := 260497545 * powInBlocks 2 6625 - 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinForTenPow2670 : twinForTenPow2670.Prime := by
  let n := twinForTenPow2670
  let u : QuadraticAlgebra (ZMod n) 23 0 := ⟨29801323364999340613836067799094134737361303976295999745303955373738447685567305946343093768355356522637190159330479469445328691087732946517989077416949635990839951165165881078147703824989629920183981566561095332539308621823238421339565349650259456179980384603273677389214023287741877437180694154407116567949142532515939934309219227045347382847418559133628949873041468462100723253794318068977259751356244047195281502654020628830533938775390641375222305657846692448292394309081620306258427370176473299045061284431591059655278972748653796814365855291453154896862982476898018941696614356712427004353275731794716116270085346124064641874966245310394626868060046115574865374849122466058215430144974197571556212782017940734053516900056467486823417870020959476891509134891288189928638728340517885607959203202596883497876637599596340722973141247859720641658586179325184981558977510957741347139980546305747031189440717069463640159893723162745393576302775725616140887119793198635836727791628104880290024026223719138591744908565817896071738505604757365692792376816502968207637160926366317976987088868368545254754372805039731176743157587256704854137235924767824007955424173014533553899654179350380349180489866094593131895860960326305065837175294844291108541151917500284786428871765701175786314380151827423327239889907760738533525563133480344655490868576989103635122842092175094637199614848952955532879257996697355416011743439708250443653722676833645175902239949210967062830927845672545457805053322513977225762508117982239022931527163092495786205948911439141638173893531810245014202066815494377416965107802449214583739729059828025792704670230811672173873440296443426807660098341309278143502759446842212063690542292765442761312022747809023333040621494306379144587343306146632063548806799530538799045785085745364541139204776622653723290465038284084089175433141687627612002059702871422002998884999087957701387697581203252965782272438988078731792824881755311833467500942324393329716945064092989875662370450576854531177634, 51853177230578964987101502742098965333204307421526332368791670166652412432117658023365926539172451956895323031485529419922129186454613856688102458733201056039651331833370160006293102713751754964636032664194426600882156633967952099270219295975305671215861451866365340622455229113213858945878098486118959179415354779090563605347179629885468238698562105303056756051577104942633380772432522423745506814501356622436747832617192549985908323699015872584777236852778899744163331728491822481569825577650455855587242884868509677359275861215434297310372366255453817740671166880756042348405640213174056205574417275717779851970362742899722190983925625779926111051542207169167695977137976405946494892561818117806988796577700857503241065244706785816485244221768789259697262212302231092418774927461739005713649211353053642647388903387120505702926076909632243128966936634957097005303234585463629247619154225713292908480257982852059262399107505099728045214211843243829769528705037084554536023449105960820255500563438996753199380614271730273503923108028226618116466578882434127024046406415670008468877243543760644795213251534747639848170500799537784312522847233672617294970550379515613083566641494014766858900676943306349742958645111562756018436272752082467801283043046192996641700254465534412006774637735046621061129035883026665907383013732859481601175398321190955443307072020346893281868419511571434033868525840028138961026952799781773580754312906426389428399286322025104250962709473527211003305769988335145526670330528945238416900564562669032513415963022032401538289192681306350499187307292251663016445406215624706576268534469640359462611692266068618577704405022276960253992781855942074493737404045297914438588361509473281066729347733511159779992093792185880644974559214494787689812856570306205429191336393515852687900128154970306201678350373216384894774994251764053800241045013196492552252245115341449967315775004408125709098881240112181342523952916707372947360204069639804005439857159339377372178329024940695879293999⟩
  let v : QuadraticAlgebra (ZMod n) 23 0 := -1
  have hpower : u ^ (2 ^ 3328 / 2) = v := by
    rw [← certificatePow_eq]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  refine primeQuadraticOrderCertificate n 23 (2 ^ 3328) [(2, 3328)] u
    (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact IsUnit.of_mul_eq_one (23866958205692229947719017250482667207241603557788383096375914242299028514653176327647444004465013244497690635238460124020962430790106922352694585476547314922179450453831928089888675272502218131250480892723327101383464690923001376322152181269773504422245000932398027893061476371390295886837691218481871267439212381337577097924385438529917638269387158461972145689914312899495794390379829584476494496399419968739796794020273502279757240606228573771744137877445031057590483231388120253056809435105932594001393616064848380057290842943131794570280316250644746645596626574932176142534759473742559673409602069445382214851863896864579984692130394806335159516190392877363000728788573214460906412032769460123829847997475112926992561594011485172087933488664258952599095012471697504544566330993584496794624011911708138686405418412578098436222136583282732293495050044236270499207024064936801746655911573895312520905298471161719325301111686781026306602847280059140806259446794411839702927457590813705401384298192027504837998479522494707496750661571292032206128923057634796962272375710897284189028552732335366428773629907883038523842399530371010697933132046478042918823524863674251056924117795130243468685017125347927270668611369052265603026280294076971746494007984528176219761250712389169878408442164297279199337766582148206918946043607814598160669209314308580095321508450587312414667519923480363648317507052069818899947170761597534583579515301379033778690652693419681831648288353354379066683912701315971510542809445261316776520882787645438625793879603668495149289973500526189554888470117916229580254614419540879976467769725670426460043725815919840205018476997704131579311597926743664843829346496627285029691430165773342551632246303859221822609299523083879208914068992014551213429438494280224107620642231113334460625231060671677128118647055497379822844517048960362296664376454537603724352552766895809004242673298432851270752840031128558660271026375714829107390745950329534785924160298388736300842928617648411031178017 : ZMod n) (by decide +kernel)
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 2)
  · show u.norm = 1
    decide +kernel
  · rw [show (2 : ℕ) ^ 3328 = (2 ^ 3328 / 2) * 2 by decide +kernel, pow_mul, hpower]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨(((n - 1) / 2 : ℕ) : ZMod n), by decide +kernel⟩

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinPlusTwoForTenPow2670 : (twinForTenPow2670 + 2).Prime := by
  let n := twinForTenPow2670 + 2
  let g : ℕ := 19345938606279026656654088823638113381599812793818582184801731498143007170001212087267550755269648867902975090595846719100661672849514368803168020124031641880876572330071018463789818142987857803049849417821926995911001219130408709639488266691382930036101753484478149516530632350643026492499755597392576550553965235022119671644318124126048585159826548757662363929395995060705649454079034106320144500460732262398907481732038857266443470089992285114198226661551207090101546088916167612855684935895808547699421349240143713159200152592297444674148718711106175608589714886500469747968337381181108349229867142161645430409260726049949044425920751160153066928891290467723567896669054431369941656494675390820711382644911369438036670515247671378904731918547611597379683418173959605606638166756154948368211260000900038635653176215618941111639441409202525010882521988125577005029087772931794698336086010289149236505337995741729768008137300631109919191053861048312408576374175436048417583094127446886912589766489921021817462641751206202785066907657826043974822172649604782512919492594669476944348595189040804179317576753740241693677434469732235720315172105266339406056284593620859186545739686793803647215002797358473526079705536122309390496762585823334837402884173271361655691710246944520049317560791594119389658398190311300825099871162872380689451188364188344137978903469204168913400708496098029831864554019589173956598732230796915339257337261033728853473140764152904840197448731295029373243878176410546237563584531915271951483312935062080095533149905231110038301977567560530460642692929080964357915167870354410199325570478727743924472084497100220080947436916084533146264364364453326638303203709493479225021441513174340465232324485094842821002316588385585350481867465014624461388750152479906788587910760335944357564171924791580793361862615444953048001064683382196953386826215418088043533669122015129051634589680360394444702618313376111046573937968551930855454762863594201539119006947873439800607229236146652291912821
  let v : ZMod n := -1
  have hpower : (g : ZMod n) ^ (2 ^ 3328 / 2) = v := by
    rw [← certificatePow_eq]
    decide +kernel
  refine primePartialPowerCertificate n g (2 ^ 3328) [(2, 3328)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 2)
  · rw [show (2 : ℕ) ^ 3328 = (2 ^ 3328 / 2) * 2 by decide +kernel, pow_mul, hpower]
    decide +kernel
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨(((n - 1) / 2 : ℕ) : ZMod n), by decide +kernel⟩

/-- The historical twin start due to Dubner. -/
private def twinForTenPow3425 : ℕ := 459 * powInBlocks 2 8529 - 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinForTenPow3425 : twinForTenPow3425.Prime := by
  let n := twinForTenPow3425
  let u : QuadraticAlgebra (ZMod n) 5 0 := ⟨82232340855624798308119988909668517336722390472536340389287363588417134647199024758805886233658956251446959710552461278912195461525978918233333234302297937344477547840837318811164899427782986893262344474364605843401181909280980819642500795628660352488308031252729243529241236655135655281464502455072721358982935201532863069014232467884753602667979036432200769741686939223288428938788212836673556456225003858801132433762196005746110910165533739147934412932146765943920996585755498156805581570500413072221079752681264152279218194989435221263091629339449606694376607559557865528851822431056838563858086394191910407474399704329104942596394960688168684272131052018831241375862821240659466124509436938844816488839103406166362214676373229239966456542016798959317334937591389327593967968805614279621203008182067415762110907975223339266803556224833928052813348987866177977764706988377844790629688413276654489004816260534984795726322792645534072817127387777724089617784207707071152114953202505732118124798416672283221907067735291254695716747756073874017167247814820326110351197081850981427004060853637001858558173546300522410087937688036613938433318131295591750551014944509775035968015447686381183838802972699801065637213982238281893376634347116184277701580123335228715124557946939751010028656756441309770398331518416917814548013157670214783051230067335897364665190859262154088235725983257607745352841641256462234935202859831620311903044650044605968684055461079208718900007151891030480652359722883217957153219836223171624324984093695124780047851856374542030503339825659520803773361179765432706548308382509271034764844670737765720065605338444331877761366008183789365948356710126631021294488941330556921276922311519149693712166495760434569948682809712500717012292668745723341280233762756257255948408082434533059708620382842113276093720917968695624023141674876497776984347374680846454344887397203376983867159729188564427041236911254809773664457412747199967503701760829639581735711709307056774109326720887189942163824380570539028148455714471123564856919775170389544920033537813279592240134070308017516137484508085246982325904204483307694688899359499968260458787250173928399393370569986354954209550156113305369246965228552149077822448482334109291409632547206337393963265671159182490793825351143448152803885542068303051665178027489635692222750430413683910806581125535063194031617559825947619142469448663155170134821123294433428820837580021190835750781394801786568127506638017262453237047794442335024208165685562980480823765450561096082399158221106097275675786439924856062314964582624085, 95377371024166774341168679354249270417891323718770869899271999342010645036242645508570327997356981062503871106950605517985477361109642121036907447265638347808410825054763590399968256486078391777367449400871134174099077123184133273004066662176714327924203369577796732063192968642801400773979602586691365104582292123592971711005637790031826293445376115908756876852136949729260056025409610433126133164257752128655992786983905105977752074788340234989837110811334125183135001143317593535191378908824667252657828419208113998791826443151997024367158112304461741890465107640886372029284008163154926025640985951286180293920232300889716969039680669237122906411692787714827695927672903318746981841483544849632003494233435032072357842978213341461008173324249014834682472564646927957303874555537625900926097235692476019858548769550589491503551586098047767659034800326984224304906949004309114600434238429438647136185436666015899814231319034673461072004049493291327353503967198322544212098106095032264568569478988003409116641906824913418827260939490588288812546928592858331036146538341073090143927647058443474752333169911977447171205159474953463942949710361092413221426882894582072448379101158200400681045763199664667537278380030590457600174476521274642108331467650042206394449679719650228878525850434163126260689197277207131185081816784789007997204688129257691799404117478402326665841803547410664418828416302068003887335951739984159427154468513532799805913580791036702298809114476802313604358497796934781518060497702125643583284878810712498465444230877277762464169251003982781570819962770850648658138094281844161524584742382009582155225418421216064127643306175424310419724282043555457758868006493125860071446648240710048087306643585297455610706059650596542760864283138805665328015778402058505687625717025748967914055619249791489226194034559732783671797221594817987994994583004534473634915855568740677127216658566722244729679047796390112874399235915278623890017090417241360144614512611915599909500924889307292141371339573027373425504087200162702421626265707350142734794116147839404893771624352661143553670506170100310204680103147566745727930044964113226548884662429420628063564622582791090476527452259993985669628565625654448708925796598977822853405235910704141967254441225979337821020851791200265596308430967107006931862135953359156648600420140565474395099689647417357319755861426423141556091942761991387417253197182381665841833955356442686183928303791223852175647749510266369443751012134931973598955349692123802368048558068286916050580893240329174576315357316135824585209044830136211⟩
  let v : QuadraticAlgebra (ZMod n) 5 0 := -1
  have hpower : u ^ (2 ^ 4270 / 2) = v := by
    rw [← certificatePow_eq]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  refine primeQuadraticOrderCertificate n 5 (2 ^ 4270) [(2, 4270)] u
    (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact IsUnit.of_mul_eq_one (56066790371168383635206375228175897094555250684675890676469679085904374050670862393906954327820015042110660244859955684039675622066250997447952850135608165335566618164387532476509636404170881526380976367606286931513169005114895710509411630094413816529595272350544703408971361829133804047847344233500931673095598641484239523107204197165860706275846162370478084001911490980776644182003033472270242676988318475855721971144138084427336599180333586336325069763404484292387242755337432237255852721091919793491622807296102653466987354294598494547082192997825600410296657363675995305129300730721848403550489234086776654747487271067161576482128418133410536805610290709659400649353091838845001408141629841754424555730981952215580731774222067313259864933362934986629130174108823599636287978918818618621772909550061622796822096138529702596165331047127794303095935565697978090903700393812435795091213109894113573105907977003118524240357162240895694947682506615574660680729715193930220527282639723909215132079022867272551217745745813069701214610862292724109394870506848384291814846881124387331795788093116793848568667132287501990737358105207252084360217967639892961427629749058016162465713415381254562818876889392179108027307948144559465050208320798671213374353559892744724285429551481769018630038332552149234729443064637241811585028035843108943279748450085874043598747610256714148033948783125023514700458085803636802424006010321099993287721180057956456501001666081636310832761291081251631023092987160509183267609583149677494257010800233992789061422808717828232339076074428809461877576994070343927506847899522878798438975206772327277161181108403269820705866031349580492744097538301381429066004716328047297583876343207153012421530909589973053075488288830852128359783116502703277423910990040153349766108828057335226329739291919371313589312892639894780415061946666598661350125731935209435063548890376371934314255247834718194823891872535749270102382631280687209108148560815673016299823949740872917826564407626969947987224883737290534183761682870212539677950485752954391489067737481248173868656194867657166487798922735410376106794287145609995002726321759875928895961197544653621719526246696485344048815989190905152218224348761856310012995821131511049871855560332594899536914089269987331416309047468835578340758554109635595862726795414762193958632702274835679727476585605298366578398538850145992678698301737791322167570832300027034935460798391764236525587358849876568852246456265965881220695554687932014477887802085082592239112367646961995655878964965194234501685621426678251967957962011443 : ZMod n) (by decide +kernel)
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 2)
  · show u.norm = 1
    decide +kernel
  · rw [show (2 : ℕ) ^ 4270 = (2 ^ 4270 / 2) * 2 by decide +kernel, pow_mul, hpower]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨(((n - 1) / 2 : ℕ) : ZMod n), by decide +kernel⟩

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinPlusTwoForTenPow3425 : (twinForTenPow3425 + 2).Prime := by
  let n := twinForTenPow3425 + 2
  let g : ℕ := 21604829680410240109946933416309145128421794153354997022862469973804464191253606715024687652035157749416133684429775319702418856989096191337311537857526640215088518158527656531166001142964133002051494840779223223361622745639304049831963403473635800983179713012492446006348312164379508963554282720164538594945780235361428035865770059189189907975782970556215318231569883294477778688089013688753066989944783280250225178191848742709119818057824012080893355147779509051967035689107401771011819171471783132854452077715761483113318106415388036441864781641660970448379673517186055960486985074189752124738911675279881995243787342311559021821924410988540974022825655314519931242523315504193417048850052442117274156035205288224186449181428052365677533633341683602033364633586836356194390542959500308780781475938888072682152440971786331472940222554477041478021909528755607688043842643513984695482073100105677343366881177584500000950769103194824057677162191260284798726651331897524128679335124093853124532148568660012965254467886985922019081854154689917733262988283291374121158971299838378453754282967325815431261291762790665729214260162479445045757717579324114018014235028798404215925460424155122018826512894481487910540154846837450364813384567391769081281236259027457903360938373087769543318249119010138464348809239406415307549031796326947887553257206114621889586723152622367329609568489009647282573421270680052573311314918985249488252817671599261421486084176243698317499756934757392706105657098462911646687784345104588189895489562650553751549771474016839126544226482662636055661489162883986231154545255448561684703362775123130794769105353018792955878446312700670482138742012567813863894945581316866301074799397643854974140013227077593147272293962908570958922823205708426052399851767003577239662567229726581558275725731090802517633792458219320544304296571791918726182552260894240555386073946396589043000098049134649363889130575334918575745194736354959950161983087632894858316542445167236294306938544600147332544565621383637421229075457564727169951079604192816082970739767693447583525072613875178520640912232340176627311330045406031703843310803246386923633243556553215979159836363143998400951139166620535347544988180887691593752531719054887285207676776503232728817747546547933257149326942826151950092483135897461927961234880066615582741790454614789619399233272802767745698825152342617395581936380013985045777733285891876329283570095238501611024875620359311299283120147544843214419341911319053814826219093609449828113781155659823010313137254505077957636877074218017407937879836331273
  let v : ZMod n := -1
  have hpower : (g : ZMod n) ^ (2 ^ 4270 / 2) = v := by
    rw [← certificatePow_eq]
    decide +kernel
  refine primePartialPowerCertificate n g (2 ^ 4270) [(2, 4270)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 2)
  · rw [show (2 : ℕ) ^ 4270 = (2 ^ 4270 / 2) * 2 by decide +kernel, pow_mul, hpower]
    decide +kernel
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨(((n - 1) / 2 : ℕ) : ZMod n), by decide +kernel⟩

/-- The historical twin start due to Brown, Noll, Parady, Smith, Smith and Zarantonello. -/
private def twinForTenPow4517 : ℕ := 1706595 * powInBlocks 2 11235 - 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinForTenPow4517 : twinForTenPow4517.Prime := by
  let n := twinForTenPow4517
  let u : QuadraticAlgebra (ZMod n) 7 0 := ⟨16541736922928585939362072726325448159239555584123493996284975502828573589942006979747554845431811424261857745981670295637274259165980945233431237923651773314379825185306659906909666142612077124487559664422482133859617310802064361892695239982563111388118327399616339303772944066799803476381225559371684720544275972013376056419442472292142806212276550862659011403377710511034900171547603609557524199310908292882467118272645171680780373001369982705859958506040176868144952169156188595619509429431735954405385852458180068489521398625436432822293421857867392753976089332793437381043699369186114151886520540762766330197478402186178197469558952012664608459641604137610653216893193029180752229271126563649715024939684923673063024283670013312405324984415866119696945641833131462890498378218171089798751699536752937836124936869627322441421350778362267282731082131738469845763173010438498018204190388276641811250475725682408964972134416316807759549479263587293992550298631730108018911835783503926003879252671248363249600501709162127702314519255868592985837951341216699962321749664332485600556849453416590999393719797830489224949329938110411958255351188739664881024676988869367127310576796682852409236857006674119288175824093324073108659156104010482067023197476650956513739711297338102135837935056690347177081319861420977708146369773516321463972217023473706228347854661974395325456258000565987898413124036848389580841896682565304852852662251329150107110999906553630871502145209571348241171026996655409809383616888425954442625013818763194948880844011265449688864600218629163395699038788450274467769596745897266560307551558845279351224450331771298845362033611805430335636288121440725792745174408586064860889628766301434295405253715649564288803056406450587636143221122473765784130485148468458615779790138011821330424084095057625919907398162288684555690200047186130631626407998824085591205241254792095141139323912180826785391943237827577221129601920753702067120824319277491731893238340927050463342992488993750466904493312139790545257378993246035164148525897282733829920101446936912743557152970734392076284297416420431411008200322960703541599556303795384672499490302569350303962792630160891958464888965979766029827239775135882972489277711148937475318732108159587760860732013619211706035474882717288717597749717377365421946262402205722009176172384681383124337990248598891203728828439822217524162366808517840621943438221180850259330596520717201194301097016328437930367295251645695582420675077287774968724583756356571904541752086026160714815562612559407642716660336266332471453215399557688933141860773274109626237572555924470573820256933339131461808554889786724013218631049745467307501382529366664056335130186728857711900949543994548985780924376615416361915111624562419136282680071066219923098588280399664236927683335844390977780112299237141006926808231111084472816607739345480248904259075940522418363453473918952807067169256392576991462673235611680340073942216170747918993321709379425168619722593095044486394030314396640477293830360234886171768904928828950666689850712651556785685135632205757999664770112997318016714704710960509788990135497576296559523544631562522931690041913654650907528090413237341802996176344510020252388066617925804183291155987650100770584079105232254586613068016295355323039598668331428204028059335692840131652146139618242654922539916254335079173684872935817444146128166472784339524, 19717489402028881233828776942012628116462522453722754244028922798447566964413670710565972673144696298661832875250645908230168190196317481782490059234388942300284239694316175693373978158777970911752786381548033853872197095757980483646593713638220714024976147065340296493429934723689313348188042301566323414623820469022266300830511722411928870652371210581285161191915040317483208699602177358078339306968972853203955439026495227226902696917215946173377650638621804329792862474250894299485231541153061827767159045573069028077544961902978160850073266398605656636208829852920978903536154804093711176329507736956177526031720232018564359674919861996014691610990922485969932598067236989025761293011624235411879478335353055379486712215030153317768673665802550216690592409540879729472668590006621441717360843808863569501273235293304113830805596814914104006150203013161512575477187966267554140167542111089321439506864785122848519116070446983688105896468779829090144794083462282528149717078649967165416782378951338968648697760918798827292874044227985130071050323583788491652699606977805653482675499313745603894776929599573789674085328842958651356188916903290300342216507842570175016263837501034029943133442602419577358405051968026863514727477917240617141887146921155467007030028113888826418694533845615109689248716376805553799943530259902559893832266719320297389092470644612689139030126034685650210301924063355880105820545969809697889277767270031467597212248461441612223696120878226368682776373571527440679110711485331800173293292886007979934520510709177751629072704198308050876608093305607817528878774964605269106731003241799056613523741678758800516706114465130805775361688502175599046110937635773053593086623012652624323951002893370343283098587521651924037438440402751426080294545769345903612814955765856969881735090400236046911565102184814642113268306411753694226124539243180019264599912667925981659436476801965770749126662680102340236408639577959816478952227722885389251980291359281264072379715019761309449635956261732352742917162119584479283287788840114864354354814201651179437807289762688228184871006060138602165538560431593093391878902183788940035939606120105844980426343259598051000770998773114411778864818878446355914776286546966102437003432655335788880381940605025928864887139816749981618609348745450758972474077189515353636698516413142847126395835993772751161160542683843071793222121254966512314275261295462034435957403278876140772316452757306987279751645485197859371572562052735141465447976973510838842354441486208887044117163353679266701473163354332355663598381146207808725280144017638248067850752956628270650817307405273265961043035221520152353082010662822016975570309422541597535489242050100741451439660707803143605872154646388551872785431614839363617833883880640367352312520861608220828107321560452679545179980609487786579278838128470829803127206994143223337383702455372633711259682142558129657211357180993246844931794022243508520043073203115058433054388337701428692088648500942949920068200531014854223418501658736134090446641363746065746635471141222748745732443305420787051099658477718283160383318773127752327328658555310811873570512319806444826129445400025639847682507232735587531460836054805026305467858797194022438863199089087699733734843720117545730587221535809391157891583380358495086295611616703645813568774556410637118019706832004134248318330047716392806716153971496819105992904⟩
  let v : QuadraticAlgebra (ZMod n) 7 0 := -1
  have hpower : u ^ (2 ^ 5629 / 2) = v := by
    rw [← certificatePow_eq]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  refine primeQuadraticOrderCertificate n 7 (2 ^ 5629) [(2, 5629)] u
    (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact IsUnit.of_mul_eq_one (17265730752480107420449933648371017206364520252212888938175277539623687549399244179981076057415359917765541762644235046069806573644053840152807807816024544591998469597457529814554040900036503216763163708338360453441376829786185178782832390739515205174843739680568463414676229245218031712889983819869032011386424858211460114996150090158644687870529721283443780981110139716876786662104148001048481955016063377492917700575582037108982234955589408444493595030846832760709738461916656564131927773142444389766234132173997209163201561879330733194606286585665547592203231704337305479019287315747231759335368625767625359230955983394040044222144139225613669507857597149474003104470069369713054410642801487715251124610568012520371320491709321576739542938091803261311371301744697375797894540279258702782808094939363766196766093103305398084231024313694847289600896235324896054089621322339962298600806248805762995344962309519902490974619036542023497161891302567056809382130169599142087950175288082469205662389615292587436141020133844595046902943788461961362485078821227142108000241778639956957175366550006442648298502515124639227794987637649007108146879002441941064929347703993758326196968908924391871450745785146624116531513866057680492922063155498607014100339223612537110689967596105217473992373953579882957961919844712632157520453057068000620524863816550584504596101316572693418656998294157641388248702202449961030873237087910810351981174993682674450000190615333965710000711217150798070268585090242378763795846013437057538445053354484313971060569603662486715307079958340669764096226853718510519865549720002988723841795247219399195810145684035288326543437385137793936687847066810880438245264380768121897154701757797624448081339674750485755586050924067186176189126100045350611848497080406428604109579623744690128215141597607045634506237520212000853995321378634425971224156263798909470814208094073522715676886805795621313371081572732324946522287139823227848612911058970065383729458096416432213815156012690659590040815239616995212213850718947549194393962539704944106547436219504243700992933535480160856929326231801506355515213309528513163242736624656217697460019165168455246528118154620582146638856481461644663164470461245592946967093968114874612609346036692983363052890478826909590995470248572799553156356416050725924830850682553052485838091922722508604167865324221918942194610032283746353547615881213412602860664231105107810385592451035321362052768751496937881196950518705027569507628717087476672767317186443364805100314094383771067282143139980460778630950201366410125950473265540519954665677592393394309996919935526867902476143419778474631092889626530565890175032832439435741438977296331603337966766761122370260974876658705638922040694812453068438696745550328360754155001102670030135874998884891886014854214712411000576590924396219135849381960978698134523395212527401816475242940987092141245534515431060787253196742346843871191326525274241519310989473821199587630334543681202466384691216626472712029975806304498745724087617101176716455370522059084863643939666184835228742977312188011627319116152457556848016412349848253811646992356468210088035306895545402037789178077676831160362449201580693036876960770325236623839252657053668677296715401824805623580878888762663256858732285220672997159293969875859119206671680879190125507644799675758610117248449626618149890699241167296962786149857213829574034905965 : ZMod n) (by decide +kernel)
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 2)
  · show u.norm = 1
    decide +kernel
  · rw [show (2 : ℕ) ^ 5629 = (2 ^ 5629 / 2) * 2 by decide +kernel, pow_mul, hpower]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨(((n - 1) / 2 : ℕ) : ZMod n), by decide +kernel⟩

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinPlusTwoForTenPow4517 : (twinForTenPow4517 + 2).Prime := by
  let n := twinForTenPow4517 + 2
  let g : ℕ := 4394172174256154251799933243816998665654851792563181172324243027621901398101169023852409919773066407819172361798200158868894873502419536999456265402469917091027421650953776925037645076045992762108511345967035590222567286974625602724234399890838690373674677209251340741019975383491116191058065439825667981232499775599638258064095684413616041019543429062098307465362829678979983230454464346573772736834992288301615701622165785407200794900920726608083786806957839429709426791826005952784639497246368612518036609626582991229918616866566620597723370674316969511541863897696503525779806121503747208781705569620353626023296409369419745329276088317607059746453945375554517605080585488803945770136557030261653768291273304845819734374933184103261151828055772008083363430810357485858376630482819447674590829113952350028695751415054012246585797980289287516768793621032573046949787895370199671019412781646688263574546614364814276916876172488966759806202800370747005189181448868140296268602134563498476739964555802047739623250163894080789473052098848316047869971671101096470905493936497134707764101319090185032670257053087972314283501946594585859101462811045212108388459670295659404240725126990552534409991368902406822046087279558099928806131133630293707699706737446865741325297131815140576163643080014725745357203954219858108445248049239440832908345110983713461340675808656719255883512520341097350675108511745962129433527993286613965395906998442174991219644641133515786650434639970135607757652239412052852268492952775441138243987739261057961380021504729898427802633058027048098711624725321379972821918406711167328824300038469142075243841033242705173725528426054367889572352864518789811048002183213684645448207051823400510017339495558391230479600697887630044996841469481677334170570352075090051265879161399852040172216087769917128934352516868581816504515721607506727396808898683801217222433748860981526128082091270011976609795757119427695245717686269428698279210940511889585530336612463110220262919673450679383564949165158416483748766533209055330455953996545883941204812549005489829024652319037545480089844626601998132437659611420872966958058804405081813920772456031506524503036653462834446944299532636723893823844975992963186055413713918132440747809908331638315313054636456003514723654716453246234637767978127783623478180342918041874078343177592783593204038887122299503358773596309893514557187886374468802307118847654581903333369298303729092378726825423013921094603697476298963539847631239388650121295787873673477916708190171268595150831146918241105251014306793904055842180814393912569905137211447827909181293591230290043637608603433958313357296718056898858060454892529768272201330903771477691135357319814933445984341812230081774522463952200294912169866830364491383903092803989729517355348332500532795915328391627728168886916418398280390691928242537351816763409514452591541289175711491778968492855470008899584580683525455096617522597335076774892364560226756241444517737643332396776449558617503502025550773744307560910666895825736009829409845561150498779608158965032932280404787861036425234090573262977373372242162069374111263903697469617424778241016465564349169047192178417905132357858591122516420435179611366531505000307709846954490036265328288558250426630477243931179276832733368220173305008252588641537167807108151903694257364376019851764725502358542698259668139526630775456230532322851444865242226
  let v : ZMod n := -1
  have hpower : (g : ZMod n) ^ (2 ^ 5629 / 2) = v := by
    rw [← certificatePow_eq]
    decide +kernel
  refine primePartialPowerCertificate n g (2 ^ 5629) [(2, 5629)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 2)
  · rw [show (2 : ℕ) ^ 5629 = (2 ^ 5629 / 2) * 2 by decide +kernel, pow_mul, hpower]
    decide +kernel
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨(((n - 1) / 2 : ℕ) : ZMod n), by decide +kernel⟩

/-- The historical twin start due to Dubner. -/
private def twinForTenPow5372 : ℕ := 1692923232 * powInBlocks 10 4020 - 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinForTenPow5372 : twinForTenPow5372.Prime := by
  let n := twinForTenPow5372
  let u : QuadraticAlgebra (ZMod n) 19 0 := ⟨1382702844941921386650174286652915249749288130427974981952197408706507168563521691480268779012901177855828919294173098730614342652652912127340942048854612417154716262050391980982617071573430105504943950076865894175289000296815772279612159897726801407196413488829956426117341727884043803324057887830222117607511809286414047730524293137170394116683053032632488046139970757086234339360070698324316603902456946988001507848948763655681154489826308224000144251178230723019329866096753529719617341573514570922281294438050086814391837583061687841259292285382723251139664159687755628766473864126049963793020234189861020378629698431039149992287032349751348707134690916451467643200570461948992133562820668603333763771813486299718397234290398542591109403315457432358092037181030355184984103463850628414954619728625218765005514459619405921758207204603862046129032302985238023762880910640562005800599358591507411260847584658348916914970070502751006975514609479942398294942610021093965159409430756425135839676786774154003459695506762514367928982476846754620974951313272804251635293892975341760290759235686183361625134583142056882302396060869582082524905616914747287520928188237008669414240717481818675243584614903390304238585762280316207984023313554234106596478845053335783245082313650423492352894164031291101672606668254195840050340002113890688201111710962284290324679539451311088191170006056869845244623747214411089580661785869320625841854106682240796008327656627272223320393708708643400421506984591681705941143973866992526530861006675564239954455247391654045716619033035302898403572740291047131680890609752479435549374789135057800155225328047529044198634168467855515114581405508868878622079329868468886251932993305183065660457557993868330013476907627183108040919809158721793518747736878016449451784691595960575580165470669530825651088617257204140797030753213411442342954828537302643058326306416218733872945735032416973867008441886716693498826697910995471781357669308964969631019192674917858587966907204484309000897282257726698386002739319705586925340948527683936680522674050715758431848165480539340504123030043222025711639672730600281105036270807770556621842680186526717290293460638598515277562307905151384051879487179278225525289484100264770693766569139626988250512883207605924477030924837206563811065496771574430823473158101968424473403435025298344698302956376601513415985747361826876759133659146600218114208733605473454436264861826238436267829766620234826312129516840494440132748949752197499569904408626307225405574405660120337784451214358829604302853736173711736884355368552453535290548948468609122030629559596723138891113489314919568645476246496315963572593949254712728559654876819195359394860592199213688141738339820175193798368827480494185306150884984142290243549036543548623170368446532335567985811104544987813071306364816337011322475579127260315733872407353347534412897218401072410186682530729490662909930933631191940746195765569007508791453945317832654356801101590230142260773478694384362809153542925352066904516444477325978334868186440701897498307378154412394767226785150166225013229989685700563369983068862076988036029695943168879557679157740140562765612729351438626195191835222969361657738067004028881236445473299006284559389007588808887780882695067880038588711724626589979742164737861935542176649190481323637303472380378086938801154127534978476004718297271608920021826617555435019726297449200140937980201522527869254552433392112121249421541879302690405404715130137692493329527796432102614935517091857008694515203369040455374272364143691965443927536076654883182231203430313380696547399568732287870451110638628019963567429191761298165147297809341622219137964182314480787177178485617559670547468877141443206731827254482077177636866328273111448451219298241581444699205312049176335938669821275548732605757841988279870582695668353151963963738168976319859898195683695008221201070109578372263375127581982013782231537086555955735874313024610097894794486760729769404088024091721762569448359213770298710223898294230632494358864407113722163, 1333934654601767093762373830513111698324821883493469225714540408176432590924502159609629522111055739155272738093058064280500901895909427906933341525989555911017930080664601347839577005551908378914381318289088841715638716176515762712336997372515550056656325917703632526581262434105073046823766621172236441889545987849524529545057851336378932998625502226582574498440811342585004476654522432444419837658533204587424701194938780235566002245873833802382229494449755766949185066502941858458200427453590938931770238814072414204479157860651708663672072668211897399745986999191002325359067568630138262801335648609324128217356280339792134031711291918251175533431666210094988747683127547020771330710223593251738995888310524686810374765835921307224463817173795131259475519019985397392417709066052811121135359827154764242327165625574415554128575108446111046974169791111246908185583573513418505728451573251926602256035035362383870179599869686081793534720397007955553301401009450285397416067648057816586237442408633345451280567553840263235726905219252466063900351598376809873527606352230930154003792084899941437805516768266953525660646999517764965625433689708359957561256750316094255285405961514109305026866495598273176974169547822440711828300708733035967292453848866717035734726632002525529456139572895922187518149099462100457660498732599869421185460846422214960570035055355144115253929408024431705409082149479283351647667110641337940531059522289725544664548470857872884503361389340964315363027988725193380276706281384971360834316719484612001659912307588909971823447043067697709054987462307683637650404718359457164019130060967091368340303279738815705111452022896181931736504996177351156771757449750873650874455478748669654133637627417178916499608283629995182112773619218489739113012141992266628797909565259482550997636472233263167220573090419798315777828124044087404281117157783235752869311828417289563692987343030572640640140588123293594930248725724978036065215476126709555418750952234495800321664422159564704872477994094020366949731530820382400852253441951134735776468500968147178562291675890796865032024868709853720539938835432183598030220078485899651684227080718318089180098077333828494639803180200630922812480851765553225969430550493917333424960895412105644911687667319102379713229036622386073827087877726320536957667414344392108803600856089299158149120629088437759067484225638372692573893626655569311092470336016924809128341436668874962670439447089679732534851762568990479642906917990310970714153185408782731747985899419590081227810529263454367920985605811598941345373700854880579264552170985981764870486899345220828009554292228178997965206777695250196101140395762379885069456182899402785900587202229391771538370560905357419200850112051615697118632372085695895222577302526294497425647927390270356187992139731373204316460789634528546493118496924976057070513333908842168476790448506206346080479042673347235868143612804417721908527120234091853597911454371763426777959702144664438597256361944565520258600100023979193084693494811885723974672168906332467132700772198264652453173687592490244217844508679661547109239538214440292799793111484881964767436962637175271333256225085125037524956816512907377775712095292945753866519621114740552144527964511471111624897003709411589292248909245914497216915491343834458460721412739068307860092857655142800090215422981989419814845387843976648874447764789191877035791437829154109049100829261232560921674131847937114570961952946427524670845923358641547915248138191583115797471779527131492069263381704795740880678546608379762700303706782175876839565686974913440773907536419427017036447499200881017409054619077173627661720351503475465157384926388513754747865713964972710858486036705301006992881430425138493317417479196959995833415126175752861782186642400296902745662455033560125600808615560987757996411697790995650967385999532962499974978644058289885561240467348867208481758983709641444154135198945405868473785459095520537571676067321392850965371299324792436765471627876745930671175307899585844334818020588697290⟩
  let v : QuadraticAlgebra (ZMod n) 19 0 := (⟨455090198763336858748869075598410696362202654400029179713909382846889780628139004357070147011087575525545014399876988100580670744481404986686046660632957867842674785571088373732443963198587924800628851029428680620518445605054257136736826756763263920924683304153473178190706392597290402531363464200094679497021561360894681050185838334198723431846576718074744282273701400397616017028194018921206483506629278782305976490324579162495567773169422771305046630350235917811878715147047810825632706671949758515758584352646442572639169551011137449633985448444125989577214070888313860849917332687390793606612411573782703939125050951370952321148689120323414426206554656814347381219680935396600739256833898007539975217822504872612533787133557319551191982610700694830591053336976388312262725063498331608123791762705023948843086778559433846724345926652305108925588000540413856959193128569072822853082381534006196268334514326237598831077482645260620658981933775887769336672788573744119683573963843863635968861409233560373846584705119671174284270929236068104480168811011493157968116421659327308038490677372762501869617381668392614835593735164903120446473810291694336351189519025583775241943631073784146097713049843171052214206907342037483576940168019598167456034777018708359659474780441470720808908246123364833105629248628549262211388207249041810238826235457963637272243158540242120562196797109808479721254788962113723967139602347411561040180025062961778183944979226355370408451856922186619658547525107560004583065358199807683413565497615812399582860509049118129556125327645128407047012948505428246671671493788731321029626908149701251149879597435817513451163062452346989322678129354335731841981126698073725607370452177374729151667687469935496625925625582751522108130533398070777316691015541186693391527459757004466051033688997536133828387184523718258725310909085890032431419432491880738115015344136116558153532293485504252212102798113365359098419306691925067245796187414174063320390302634459017589814580316530135400004016124115663922683642886755234442433033191467950931876700537560690800091116019901105555899506370310694543061331033556680841997416622310441159075252893282452970201254281697910941237363674369830212255428251263180622890867728348203491722473882559590531351150070611255661532311949280679565560116993788992027633126733894661104181517429433276635260081292719444957968792332886238259222262458304186364662717350766210251618353276880387647185893716089496532736793006512206151786815924947877088161473584688727773841218412105187735792402451208832697729809965872208925897999020480321912740780122310292950881157459853016993578097225357923356633226271488522048655402284294902176847328843424893930179033693321237028570181759220065044768128428010377710483887068503402027592606629462534292624425885384203695230236499978601055774097762423233486548128691231437874735192731939864938131811345645026221897713487535819525877206072593946443715511686087353876567067506015243721371337603145778198609019013324936801027057089260704913296084103824663481190154806798698208044578845650833947702040169526538288950629658531221331342160519537512498743040196793358331848780354567593946504845147075004946964523475770997817840438675402904143582859595572392752597829795092616380112969653904336898694721438016543734740627265127864744920771439797761592100179376852278227685817054220989577763007776182932459254949587551371622073525698291762923424166571627237370332646897722726389798179296532694197255260799152112362378704344955135663659987018602939555116861957672037561327138138193525390745045088098689552398769318775600043532027922975294958537888854530699357073132616909673079505246577500572118986082522472897086751711782399742543980024437171715792961010054625051152383788534877674830008318158534517634068221597594962363252760989695762603348363715412537440624887226233639251257283892297720892825216385374609860024611256536562195714984676390478101276285225912838163055308066397533020231025817833965480800936730036807172235290957604595410815615890180516494726570755244564, 1631221148374985766528635352015205617422749042346665840058298668449237425157349697111101005963766232093154654507265037370500831903332873024850154214204033559991803099391324773818604983042882519609603019578290305644983590021354589906956347780601970171350356040968444646851188646503650338287043526342012528800394348282706633892892930591180667304767933682311754465489626420602883345133151987675529945828108515702842685769079952245391856306921222379384384647664808285485898171577835430437965233847506450553860646887024079438814824955537851015881740772247665264886558979527008949584880596337001896720798571353933172655486339976597947237769139845641633392992513853018046731953408964788458364170948137687868743069933631772157780365253743514965161167844502283865722485494594554906847278346646416248709308063447560036797197111799166194580385015329154153848718588598467108114644542769616702456024392220888566671345373891713005067592978531679532847686515645421521045466998405613106103958538609183641474438112658817890169621364643199621826438523781461723243184070516078191019842051643404255522352298760466316115470850311923647447068796956102017473375656746915639984079044797736824435493564137227418797872983442160175493606102322281309832826337765828258649723502611663021851727855898732407152403067912502763102298005587422657220739025702579700856576197135118577179167415381959048444487271282359628259480145895140142909740917646481383924578954681636273987616670971232486378088441000451627480884097798069320620383937578264561530143522910495121191093525230151116579389690413495996496201918034935788086727943556509277874020598991853252157483239591761259608307962950224913017730113647470818234519625236616686116049269414662181169301488205482676408183727484880911326038351532403127577140043063516230909558159122568117025756551048085429303066798019909015460729941468155063881237428584665983984733254332563467088728029126244860733151569486740689133570810461936094988668490835333863853647316068788262409077640495679620716850595604378463949467947027024908328849124147255770476129567699202098002169924110804903533939419272577201547878996904605593457967851816287980123515675192036807543395479713352768196861043715735734286967747316765260812533366868195383660928476648306975109645114639672387661192301408554744484723807610018058677163840018250751756252413984652842539811847748944275592197502501906936229116625250513431601169609963920227692381348420027404025095243908101421995509186510567496257759230537905177640561825010802432927354193678142941024834980824373440838062481171752181593594109716743285710893336417713607465021866607027820233397307234163688705035443145322649132787508678051839341329080730226006690543596405154893513105424303331293553681065886239441549769125042695231487711514306435918170714813597356754180845318799100917176496790308297693564864828814263239635130283959253288104411990381220909390384294097598449856455259319264888024490397515264381319672733626600295221807249676337044677667439803780994518329095761682719728747011664966152051840815608458266170788598723344075068575429838412504613472732035708227502557452284021448270529023109321634256971696587558724990055459854135240249507549562103863850035859772451411661294822527239930868136144754535457967247156076375790588013504302827698975057959094825536230833422497644793429520695674613706986603374423391957335895670416534397476142411732649415136881118857899519654907504762953516220193016685693732449512070424377935004650549786284872387011017656642444562230855934155821323231981426816371653983190260133726945148374477641927095245353332112571621197611754722680705708902231925507968754384803195010184148544564972881331015683018576197763268843579137736062740113334774010050989874363608306752226902979719067927105854232232803018052454401405833708786478371387560160169641296231593610402852504233920932487903171639027556650138471391877771814652132480847282768733982316091340023165807563972327988238274890146704277344299450464259471530779096766964983801523660745578570518579695719974808196999590490⟩ : QuadraticAlgebra (ZMod n) 19 0)
  have hpower : u ^ (5 ^ 2900 / 5) = v := by
    rw [← certificatePow_eq]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  refine primeQuadraticOrderCertificate n 19 (5 ^ 2900) [(5, 2900)] u
    (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact IsUnit.of_mul_eq_one (1603822009263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157894736842105263157 : ZMod n) (by decide +kernel)
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 5)
  · show u.norm = 1
    decide +kernel
  · rw [show (5 : ℕ) ^ 2900 = (5 ^ 2900 / 5) * 5 by decide +kernel, pow_mul, hpower]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨651681780189330513000904739521271442910237876479976656228872493722488175497488796514343882391129939579563988480098409519535463404414876010651162671493633705725860171543129301014044829441129660159496919176457055503585243515956594290610538594589388863260253356677221457447434885922167677974909228639924256402382750911284255159851329332641021254522738625540204574181038879681907186377444784863034813194696576974155218807740336670003545781464461782955962695719811265750497027882361751339493834662440193187393132517882845941888664359191090040292811641244699208338228743289348911320066133850087365114710070740973836848699959238903238143081048703741268459034756274548522095024255251682719408594532881593968019825741996101909972970293154144359046413911439444135527157330418889350189819949201334713500966589835980840925530577152452922620523258678155912859529599567668914432645497144741741717534094772795042985332388539009920935138013883791503472814452979289784530661769141004704253140828924909091224910872613151700922732235904263060572583256611145516415864951190805473625506862672538153569207458101789998504306094665285908131525011868077503642820951766644530919048384779532979806445095140972683121829560125463158228634474126370013138447865584321466035172178385033312272420175646823423352873403101308133515496601097160590230889434200766551808939011633629090182205473167806303550242562312153216222996168830309020826288318122070751167855979949630577452844016618915703673238514462250704273161979913951996333547713440153853269147601907350080333711592760705496355099737883897274362389641195657402662662804969014943176298473480238999080096322051345989239069550038122408541857496516531414526415098641541019514103638258100216678665850024051602699259499533798782313495573281543378146647187567050645286778032194396427159173048801971092937290252381025393019751272731287974054864454006495409507987724691106753477174165211596598230317761509307712721264554646459946203363050068660749343687757892432785928148335746775891679996787100707468861853085690595812446053573446825639254498639569951447359927107184079115555280394903751444365550935173154655326402066702151647072739797685374037623838996574641671247010109060504135830195657398989455501687305817321437206622020893952327574919079943510995470774150440575456347551906404968806377893498612884271116654786056453378691791934965824444033624966133691009392622190033356650908269826119387031798705317378495689882251285027128402773810565594790235078570547260041698329470821132249017780927025270315849811366078039032933841816152027302232859281600783615742469807375902151765639295074032117586405137522219713661314693418982809182361075678172564078258522136925260084855856773045343010377143854592623947964185497257591697831612890345197278377925914696429972565900459291692637043815810800017119155380721790061413210761497047014849700211845814448108049494550923483979022481829209971344379298235141924842845027590651130116898746345995187805022902929917483377441112784789340050559178354328591436069363132716940269215047876154561041433564336923479332841838367864378769368839496273175022934926271584369990001005567842565313334520975716345924842796123882339996042428381219383201745727649059677676685133712323542085797921736163925906895909624276876530481044222849586765012207498187897708204063382848161790726319856498518177417851346356623208337789593779053654032596040329958902702341179441366589661260666742698210103733882481821818888161456562773844642195791360678310110097036524035891469072010385117648355906510433862369950938289489445179687403963929521048358080984544979519965174377661619764033169688916375440514341493906472261536395802737999542304811133982021682330598630574080205964815980450262627365631191956299959078092969172097860135993345473172385892745422721924030109397791208243389917321309027669970047500090219013088598994172886161823285739826891700312111980310994770750243428012258887617518978971819269729469555753546881973583815179345732827615359250615970554262211767233916323671347507287855586804218743395804347, by decide +kernel⟩

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinPlusTwoForTenPow5372 : (twinForTenPow5372 + 2).Prime := by
  let n := twinForTenPow5372 + 2
  let g : ℕ := 1558798481337472346067739839056555707903519417065777220975215209078030185422290439566980173993413357643081273644324694517012093169835943549882589827775665235195295826833187985904508849112710166828750511581332860347255410308314810726663261495548071161479685119461566488544169147565677069150892769018103373274447280867280125318231244045563388924888818313483053500911069214999380743599512460452546889650513084134929966658005067113149042395075863890584723962241055934215780423455985875096842065513432522132260374129242055422270196886247227913163858147450827796900139906620685449926944730269691574865253450407494095020498275010583882165412307091995818919670876853376622971201377207768003154745407396108250868198276394888739774755896409655799982051893979043501716533495180937946664165220943434181570201003141873846251836772356949824371600487381550219459454247867002069993545530158568249578419550695833307744192902898434535681488273236591919951542536005506724211236859054096444004483738445135241414203892612210437964190177174044360352434823757457798794082766152262946076241266114667846790632727132618158412256965203324514415912638232203705949432053531970157927496725432222925045846652785369894866453031886364206817665021903198530489666598229924236807123902939097973801054475389104587290172571579297281334344002296820982891820820483498123677494940833051246305519426913122777214332687873321347528551519849894675513383012048391188153155807631437595231737844318800501386596324060155980938509478317053150263622806585037314012772777404493829078984342868321408669087777455964003846238520440068007019597201818553471229396757020298673556669042111605437982751584943238458714284297757751825653880874523942963443339671078444839744569834052820957176573084293468823757263456011612777241500389190519799743222243777714635638004081454478203404924498185236651250963262285231031450687330481894809397403011648583895329300574788725469239220364561453240153969842281517799541063727741160269929729443017336935040448390417149635843339446828276508177580336946459647015376517202611022272416374514152845423075979405477182060511575843484332806047018337431505202883167498991955116932713343240014049707972384297920756259877893778996109708125318510177754265207404574580159621002516903534162622043204704082923514234052988302082778716720921438693393227914886728049872001935447178498543362264971016207156046682281921705475304119645068492668873813057027863366830364436397648144122145764365913696022543354348017159532098139179933447439494933738573543006515428385024417678144582086227884001589587665078627314528510433197746932187159798152317786775671209716280724720478004786542092477321855692223761307183610429224799715336666279143058819506956487768654655379353243846141256956458202435828941703681308739478526267641681979785163007103404258907881397863920483474323475375430165008900051923301622732023013209269023586133971484006354020240518894958644453234138147450836564687141155689473727031569219744481726637964166885107933083728823029085691632169544527494301995081777418245794031835910147794675320338371236631911468484086248361160096865845532132210561854283699300927542071062190586581527428628960541434662575603950348393359195375738183617392482189662272898077832959575241321002161974516657769353567871792746123711697198407048997901814745324041017331682686722450143380597987598693204156255333150005595291532181242503093059289364058167015138502637400371976542377122335480828351954392988102169107124165485525118689233813917663542562137451539460037284496768652875390244760897108956725071544196005176254750474647449017434714461429168436345133022586547116040686916294076646201890422822169451646292521028419379141188155869203650300562012156575889974822958474397132138356678977115267790272698917320677565401678217782266716758451430515696266568525227337899613291992224595346062012557010508389714769149447912841364571412971493784239303496184328606478247583725658943357028921296240055119332412934259383607846644747918978887524362986757997756077274675108348057269352671286199171811672663
  let v : ZMod n := 520445380207501488985127472969558302854613413900273021769802973025626936593109415353373229452826289306413114253986680314927508738371969831905426912351883708647954172455167810351790358789153737011299510670436036705892815191036220385181572603465069871556334103624987739628748879670103650458019840907338201145394343482321175591067414140232492289950903147998116752161035563352443179427158633404580142539201711958675853142590681735379946479481456780814669149496232387872681069631117727082082593736509735297776054268302825707288382750467828823199588578420278371373909548278161276009908593097397192423912826926840469991847745444489474740602862766286638255651506718323010218115596254574995692113240484714797368413289957668981027034532575636734116080715950820167392924332802799786118177770758831405007507614864308919781018318776109589804183562226207229463969804993625732803800525155401687475906701230222349273404796177021612965244461780073080045881206069317684629470250289301930764046568597545887069982714381187379384200418182839841509378020028022761493909685683672584138342211992439108250734476450764246098506177398540188867360211826469928344858451017074160166283727533585411049410571090220266077266565229813105449235958954466081299007362291550926664218691606758363581322299509396511290563193335642593867989343645036078763771836496326106448789285248038928030399152954932950518445187490236582689155899942650444600085467028088515538593628356595660680119003381604323340326585294608610242527043476234169879588646619896870132408395317136909868951810660365191819532048787452553876920904590875609292253500454363662531365379661043723863556223076257057028127829927622082052708942107357996413279010853880855447277746104226820251095024254839476302550802117962205453552044728787763650641698232519532938571140462931352299056930044556396879931735012531316151191290460810759405656936436130497572797083669370563771387262098444345214863411422174532314665868731270643310073486869846214980351525455762608260914426266644840601005926490278131047281761479995682730091250488833184669638588821245854435629820333712031354052255433238653600208490755411121535519704274028582648353488463415836965318489917723202409178481256876438058335165365730490368628580851021046844995438794044650336983584033219781449200453637309246712860952392746056819918293599612697682109891170963157409750060112085182616012453717667529746537915105806849964485355199236391239659764997029508698739568644233099684357332467540476458889132310369702099701726189649848411310322347738895128786103031729139853609550016789337522230006875532238205453049045703994607882332218962846466077085181074224873573834128483273580555067347218275859006381064223900808103941020854551007261282381363347881575594599384471370037203125036481962711340614165991739502238724022707734769234270735345607484311360962280050064862175326743660319952722173141746854567921581875236670534575751127869441082193376557088855624865434607873934615870025649256105988138653906692378955278134660608346314403280347465751262046919576600071423138266964325795302734035846165570064816389958122263431046717372808050762606169039515103912363860081731194035760847227631796071309082769999001584471861687684104850833131225055790285287350357634625938300576901226577903604852756520975832394938932969617295480888684798911506567366073912406397523377760485486169269789953205580333064014245398296245170885376137773048485424617667587562532020554136139599376453459774669306059066105519146785102449899929342037442825171560011639391499052973257440199455921898394801184195702594171673494009520835137603438668460470169544381702983198186815101071313887300752008654219989815266677407344618220741154930573980642017941899392528679797256664901106061842192970209430362280880855951116242227858622223593382592880502972151084228665045890519140532193522835301006113490865589632019256377633484250066305304280151622051605065347312361781120110920337561504229561588191705977154363347689798988013287849742193048646447851085623010520181803923828449802345371083597476690879201904
  have hpower : (g : ZMod n) ^ (5 ^ 2900 / 5) = v := by
    rw [← certificatePow_eq]
    decide +kernel
  refine primePartialPowerCertificate n g (5 ^ 2900) [(5, 2900)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 5)
  · rw [show (5 : ℕ) ^ 2900 = (5 ^ 2900 / 5) * 5 by decide +kernel, pow_mul, hpower]
    decide +kernel
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨1652380395653213208448351737535633582922413131130227746867821010633481928174580439659084550198156671259215233930025345759514210325068110709667296807750457856511209882025697497740728968361038439995783930359006367193148527226704552027715205561363231504703874476134916778182465804321862942490198194432500582700739336013682126264390215313552296408683190222231900790248698586498873644104325846258760857076510704149091543570963467093379215036036842540410492966196893666008908259208191217151673303869207037534826574992718324640351012486810515881156170807424382776644617568932247794920941306654387625469074495552113563493825082892289962369918334299345713923761321559518060240151609156007918988024095197687535932963839888413524076110884394375444471055293327665557278886292552709020878810377086302287631377600045164587419482120649653814860138308417953304285547662771119383363923486945333979801393952717838310241238964652170596041248875809705565337092853054266722916976867450550921646444486594094131207930270755369716931415635400292882563977846740206606215972548437237753148077128083130812166765376040193831963259011912738191263610398865797187806006581875268330050946797677875664651083677716482702549482902921471289650719637382049992370244226684041204944243529636070281704510219081112572540491928028129049169480969928688474315781097851784608978564441314185646129303434865290294895057823850914132567022179265094630478851536362699038493040091573578885162437923263239631388761125782373257014404851863614386367830026063616801018181445215594063723916322123746468390128844622553424082463620092454129961892909907807111240618205520315914674829899516729790612666388909295311785059578576469558770701279743587519234179380583468648801589036697543986130885052456187292305742827345179271551049662439134015372400377723079937284216101957407821717434102140872156601125006041390570119509871253492057314305118177539725223434219296570859381350278856691169481692469762405139846617556620352141879067402490615906589568641265400672681790998883272970844854995831233492307400263798586272395263506868175664483377252055615833109717709651820774085383648602185843503647824780378052135925183108789025243220704198390177416643263574797676202499961027183351867693261645902682050385766381896644977198961767400187519424111464439297870345983587077734272288400723349054027782368846453258440886526541765555173115409164545671038024692324540423713559778643418847556543999918787482824701648946598523219570039938232727498025386559414195359993649001315228918988230216516547671568962881940226698416897108792925746402245339762019263790978469695793701436909795825220472561527648834084015679640151785732485152224049281746055074675820021742902351274671544802885179514853479734469352140921673161165414974194243487424335771866712092261021938912326828799391060361197722391493171873998702916238823833623302443721721853163155320827235156810464100534201957482105170138624943078560199113288985421262116672649119029282687182771147685108281076496927150602281294306896250183849763803557456136815940534713099230987230084543748652596012447461866698987972787681615864482520224427499402030511900166513902717071946574523482933020396435365925701243243908215741142600598111239815852490788218530658353792268820480575735821912296410475774787051289011721594203407896391614260047307083820263543056792469775459126900993488305089824608438168015146263432840051392682315683706497911581515990869280743395752321792362051443385131364515566233473143280523933354263070145673972786063784620563831277307298361611906910951756769341772625683424542195042104050846472815109600794396535247413897529120373374050743154425751434221706299693169569198158072224728812601143470799462144967345942999531707859848544201131954677744402369840685669516362631224185868994438939197308705553268184123057675363647436620518929883569865380330424975269698119240782968289365994203802604464676813390783712472264354455771477705607619980461394895584894648079615121376080189992717460510466311275974212202105995881613842051281232636331419967525799471137, by decide +kernel⟩

/-- The historical twin start due to Forbes. -/
private def twinForTenPow6161 : ℕ := 6797727 * powInBlocks 2 15328 - 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinForTenPow6161 : twinForTenPow6161.Prime := by
  let n := twinForTenPow6161
  let u : QuadraticAlgebra (ZMod n) 7 0 := ⟨1723728157797709777130128825803447240285845526094421869170120982710558331911966263448764202003983493699664810613884848754244623686512420144667948570040923042293557650441956008936007692834835345773060514167559200739492494497405905603067941421690503584144641412006701936114867624052758111576170053103407651241728253890155814859842051399944946613067707865446437093788725438029784529702202617970822405804302773003985875574357905617570249201117291468529379977804796133291591456868693700648925429462835764110823308359842735578858475271038242381622453567727083389084934583179893549548756102257086244637312034967209991965255178881919043777789690283328160337248093101675628363934897068070616083424357107315755357098900086380443889658676226922219102523742871414032044484350649734576131429770626788915085889844245721544749588102406098029705315054832601083071796759481228912297962148062283450275393566527857537080245888460060710023129984374671067523043512157972724835783539287975392644343792524217418818683904313544408653357395590659662731854660606161728911614260164011740911308780068491962670352955408589703257012845579313909399267202725877734662462301148536246405265146551346259455999516586764164249106685330337265353290674791050702507328232515166853750076830375597807814969029114813557679555361810047569194876954391264609793371879657783238595586290766540185426424187697090923754634589979803275372699384557333884235095835349978967809948113694445949530931219783252539095599210614385509201829051625128922587365126295744330361159386916854985901583167628543012432521689503536570322803155932335303176052078590314839995798397757187500954000889261293194626441860065998156145277634550410703347070473737600173157792441184909947429354441355263004707325658360181184809442307419448701274292248460416937900585875087379794413898628525781809813858173261233672644915330108272747953157231532184317135887301082212799887871147545973573714367647623945419672321482571878872246697066346201881258412066339503076880096014575876511825979165092592536543968606437659245301627385536676494404471511174739374220800228929084423678427621599161939201106527383292694842684844178844987982197644264745820965168786031713378467600625377217929538348986487580104218601077981348965357585076688696293223517901813225243086439217637156410500397409124624670938293782739530363023377433549153720068051956186702866029342928068416501220095869915730571618559109208981816033613526593392772371585183794656965393514466240781759808717335953892580511576776213002192449419783671458652807376751925881514081677724841221356990362760672147056507022816438089966385152820278711864549394626747257850917340691550379894493714928257135025905306062413274218931343593875520425527733125724834156417557377280023058534987303797205207967129266940267915320112447813498369107452138095529808438301327170921908051156333990581126740511134125252879994824395337733874672306980981582704210423452119240729233331747441504493886409781339368626642987933176827077530190251833880277621194199183301357756181211936416348212504335431579751566737308807311083594620175641658355984400154042627746502565074748891699371219513060683296823429430548312028974701990415320715405403580609742844305714510645577853996828188520908741432014143801143071747181509895131090657787766693613443018989535605128288932739179435462578469511344332385579957460196787167754271898070993223029423085623823012234863198163369329267243252476944000323617379993205907523665452843126124320239673302939369480593652842472231544936399175032593364388807176471162241971856381312307551381942384506464372408950930953884935241395650263877312005953829997402024269858078264413866304000164938569211699243735635564231382912533387437618064475713757773129163617530085990932380277520948546649089746559350381652010405690872155486624846334568000040586700296472705054775120698529371351246479828542198613153844741750320252831351747354938693077472702221059922497181079659481699711467352351912937061155976593047584080245259128828755777579764963587846655936034891484940333152046164378434333493863513986292525937653320747091505477512826887868832239515469869082973054167724240114889610370247588850619144744198237390137393309493627570865159107427176110607621025758254338312283649035843631356703208043966767748879270638831739135558410331957652270315127572441946925697773362075424129822093789048102124845166030907953601894209724427825274200661730457119999327139935176603206151253873263584575737854580482149483043853052046473664561704743478787138983035382859766253500020679322297027197931609036986077997924431513918655292066100793662685053636887917048917687077479603577408522419934929, 5963373092377252944495262863638975913560018638876160920555406374460575412955810690956328600056989059156494253524256765536236775667985353163884511877047999076613378709327841700769868741452274988964623092625500207833205185391050462258036607255278863678974767664642540707427421903231471334225923766368283569609290279671441384591019922074367267894371917979510758672976694065133460504086714589058951280368608447456581062692434441050713786940608745982536217818927015160614307416135211737194908272338115431829088277378754704638422524290329309196281137642150491747955113070019101295923902423214227946730040191330725738771848145460513272159925912375487489468349746400279860471818925329924731544919994693898989057949091507919662641083188799301455578893532552595590000025196360322273041086521268039039150408109194411297643686959247418775706766227109929679122967003381262842550377940441326007893412222063607429934406252674749130749974629365533252963177858894384906875012264334227355089677476155464442337382035265874009982301796609387761505360548419301003842926097215657822541441669033907410615555602111332839134254688193152446568956258561498617023033462184189433992538467461147460526890889607720510500565652566870243762587184467916173822077537497804785623396267988136260697012275737110802890167006977981333837251425565187217552774091682247615573099986445678699329906428997686297095257261328913765110831103969880084269405552550638500997480114260415022602934820361085281252505043546227808662880141177787743457822699645439980245245692931278163818862742015948949594655634284522615079316414479361495079997897073791455494418673887803727413696038539318080060371378543649039484200486919473267315681299595796614173305397234633014259665720580196300738736669101362395709836898721034374767497616545188021258313156627492149046572706617721806966531717575287584491042727019915871477412946991179792836123354465399442542736511642925901653610003814624382585098357234233156840170030772002336162527814890530203800590807464560535184446530315035012200393452276764945423173861667273783140464002944587459536380268995240004568415918963810144590643451029889675011329363177733419482681971922010265003333922514792932844386182842361077235297244626515960795430565878781289410171324877331528990225258536133806051899599493622161832741385705832001809808560042454823967000788882606268019618456446477551073435964863284901137549220530634911079284050542723940761549585303673427308068871956072694570055911807297771589123886993618198038783886022035755344765715995449291959132945523496246943322833843932121519499723270893385791688307531779419508851319028902380858789451246761649201550999785397249921338508923422031423987681771730477125907753071267307759017490486839375950793096074385598261205643953716530140531546613149575284794149102003338921843944789539141242112744815509228411633315703851411022297798328121952136687145635375791630452784349263193383611553849849191841529369762344627140425613690031668232854495753807901379881630536065933960679821188074335922488446184646778099693065786454260569213671815186768776183672207502776304650672371875204901897260893010668699715225141653638997082316058400169977932777213809173437704921610828555730556089850525331306984958407029115798127432492099731413022474115537406695233276351943386536431558056142718175449342365094788871344305278799685336460740025341024635442355200506887296370178791738893776804824667668525824838178214501011411229054098119856498413285614897095039549039360127570858725803906640058547735367250001382537847081876846615205386580549348418240714522660632220151000817876992836901937469467758944001739290077160368077619507694643378172798687352535907414415364473937642660920694253532584617353223767655081649794335106716275762675553079764348215008816515933985572399693040592347000196555449323411019478056780603567291466888766787129663783940502654963311414294319854941941568947864634227206862924900448286483052964290302385748910161385260197406588391463386203236491601533306675340676006026749084852435029744416523819612625442864608923063889447780619901350360802891748968079936849905890749376757462371060934136389342501295695502731104941007611395394436395033256961712289966664968984642745968938762220213357489386903528625522611936837455919476614927123327334829830321078753178568686960777238933724359777546778642967334053718160197334758528957136979206117264383029361310730527140807966197092549553725275470112667819308053446501148912277854119602939231143940915281458402650292296003773145600030403715481251293516626753949932243130970890228974395578583743620830281039312407794079759045450281808517669061888047615376283686261824⟩
  let v : QuadraticAlgebra (ZMod n) 7 0 := -1
  have hpower : u ^ (2 ^ 7677 / 2) = v := by
    rw [← certificatePow_eq]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  refine primeQuadraticOrderCertificate n 7 (2 ^ 7677) [(2, 7677)] u
    (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact IsUnit.of_mul_eq_one (7481853858252415673481406826917333051350873671892961708960713577924604533897292578100077416944111927001723985534922362930201601677624778242810247452671107159610123037612458451090389290302623541230571115127221268525542983795325051693634433732434524640630122748625786032231267133156613159605917590902577278661576150272929865222304223066305454083096580197189117619407851477846637430049607731661540303848502763486095490730049057367572917962401637312985597939621948148665108226227962614535628577222837740777795200780516461688333459386783095791176698377336944582187373734780850293777759998039307036331646131823822221126756627788986358551540730517483997862726056225931108467065318619933178197847471135119634820911802727521117136881202680680123274679427786993710943932895930515137441089287701868408346401935721237526072571166994559819722563703955427288675020296213769279219666473642082231524666130720415340056055881245796885870235915678138985671319187757807381124940214150787366296218420500363025413207107591014481741198362417192933926759739152744048551026286781453267502475931887094439706003964336857493014322451486526092978202213079815139547969181140469236507323219275747174769577753153851499033481094772350450222561447034234942298841282560752175722195766630434561983900996769394795261767600837781643711426142818045652530780985645328362869776037474682163575375584164619183900102575899367119146330366540349735194927308827171281689388858658921009264742761801651294187756689587277876399051617861965468469578389464765039679096002639765868844162745565472797921841580364535834961621153695930679178536286538206090001018848610543777081926153451728724940383522435810944314905224162261876860936993110055591778999891118310231724269455225659601440889544985906743546669129823117704147976922687864889923893696956940274924256011633149603016914634308717987065155466194671090108346054960258989005908975758135080637009106837470018701923344134323353332216318821637335433966207535398167220582913879388147230988442636626471828334453215287416961382405285845352322943074393350460147545741077685520939942586946449944582991671040905089717776455989048624521708278429363848377899900825665268014121460935218138084855443815534237954739687450077487102345031560805411904939807117399430138940785220697659542531946775754993576570918787365621894915628609056970916759502173088679464612406909410288386511510022628990969786838555602919354766152661186511595796455089179546566271756387563283328158133365221800586791443391071814137357849035798978390099716169423805466413690280177238777960208570890636430489443938305859836237089085589672176716539053137229007491287998500446616258700056783184546720506195457378367161497787107770428838155977334942073232271377538338948619865648490347360865481739012234399085787420987777915756791301340623394163757519022737047100432881488114089011320401020909530899515738286108117657530616116830389340740104250987406667576348487552867978930262279147272506108723874720998259159579279425153986274846922961293568652685971514779613000158920658835231428735812981486751142118894251550755319293389452001697517443368031195844226549670083782891620040116043815512086129095361419203149656444738389508144643255559907297746206571736853825819544289820462469440594428789711158019879927370457888426585083538963314538100333652805012690159883878310475035868560268191844460391878897269854013218369084969741953338748871889929049402061227455318618555216732682774444270824799126829062771798291850208597613120800984527516273365389915214986629575015055356600522576798767289817677449419275869920215582670725387103762698075899450009511875635691728409743408610657931756472706124671832053831206780501734503150638435810659540934579736543371917605775115606305691783079316270682510940375381652105072325792713314922845361804836689672585613686206926380002101250995916366382078844264274334849017303696428891842665028704320144778175832250546965669295985413762103069841797529163781712884373443725013494171487207828208525391434116377036321983925481849880073152327566516200941852111273171536053607959752261740074514609393349296814899407635946592203106393441910658328486645764437747974086216667158521278464984817001338126424514710925153931594920615408697379704903967936003134407000314024329074938758188005266436593592272377601447328376921878916341995003743135610466113137226125144885070541813453106435630090520539683143967898969982911396968502368612061115056877178327404063357178438114547013572339215508983310678484254613478762587213709204011725540580207605157380125553513604529096730821161411778564229386952325845834585392170308744082013571183258038781598748578580322516617508 : ZMod n) (by decide +kernel)
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 2)
  · show u.norm = 1
    decide +kernel
  · rw [show (2 : ℕ) ^ 7677 = (2 ^ 7677 / 2) * 2 by decide +kernel, pow_mul, hpower]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨(((n - 1) / 2 : ℕ) : ZMod n), by decide +kernel⟩

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinPlusTwoForTenPow6161 : (twinForTenPow6161 + 2).Prime := by
  let n := twinForTenPow6161 + 2
  let g : ℕ := 9314264406955679756285051106293160938222514821308205257256492948418199228086610933314781698124612217661594751943433738563995020568525423374593945224973822220576868327026241328614098666549056893097963020335571350535930642077727186067308177851244436077715676456877404525016969343549573321568740548041926985123897483741799284465463013474734328853638755473830799405741928059558581939161664883789915545769270769688684236300858615856340309614601468912251520227576751202104200512822123691532303828289500191497569023389161616356197945807192139549454109518194848150587349764138610997749128299770544906880787348830352839663418749640991639187736918271811371746116377754155186750835848718836218736009577786238399278782429769693792668470294795258517550611357314775819596095365415943501892678641831803352301916367793675659616985484257179101937210715244212268960936116373527183143536756815126069293471550476760332043058852628637918879905552726943135632585923704360073106013665465576899623379380249304904299922120804536369070101731689109583776175637554706750890313552004754729527769633356349795496101017752051791688733843388553794821706848653167884937179746840162741473077105590526631388321100831152145211029062359896664296126549787044609289675220240979739486269860251409324713829375284797666297501519225363130044126368408514787219223923657540737646944593693792761344783466305669525537034296399006898015385939383938004663186637675077381674137852889638339594657045165043071542822170122801384614539909405739493274359056838593474378935771415004161712028771489581328099325027372097867724842019652778272915645052799376003532976482031991853568565494584420609848387369796631341562688344840160782044930304941987738234408060989616218359670670456598979531592878154297365204949414126364178024411094106407661516933185909641631193113948186144455128440648847955336952790471182906581087940472980361345263744676645607173101508376714711554766391987719813973315550708792647665043834236309051519555709289582926006550040035262628519386571190920753325597128914466343113949812587594983630888909963579596747205933950755226689019715622868971721960126435942708618135524971060704126459662565074857375168880572557624602562018668567451759877774297356718474607142862418048411100289893579951096039035933542931341574523654769607892935857140569217518339907665746848484107695415046335214609407958750525668663628597386433701290200081206410225829056444154990699342177229542714058128379004953489082164769368562831959363368958529801079269255087879879659373744259832970866419274217485159810884660277494265364850663383699149869845741022991750957691690345297669965407532650710036502403844332559344332163565546539277112119162573107867084919984837530801195208484948810832149129067574387434731891830583727189990753379198003755501054433873816482605047027740087292933676945589690524649644574028869102307613328042029103207479568940008132874710323055826102248488558108396408298366215866721768752194838975887684561126022818830015186306099206512260711045641489106256651965289486643813080501448703858281716672556770883667075103755416048780664211479021194607625817688229301279499080497707962762118168742437844336472229716556371991161335202377593617566244002210252973425020405734816625592537669260523751857366819046028188811000040599175079268340744519595229618235961115827883569373652625739640197028615724812566464447138467400926071957758570099424856465467114986997892859521574308138077806470401357638592957195928229757323891497085321798688553550774461066787577056435750770349565400582091122357002708802251994360273770461276261482492494582998036999720371041327323060840025945968299492715410407164688132442748457729382951221340382768673570373758294293760109280374944263952930880551127736201666670514014841850731471670131851542484485555158072236803956456430966081385256733259819410963943587066777815172436083785487386688781930323226080684109446098028970075531957562690636461971226940148586375290433528828347868508261739679018841928457799067764298057088095183282514075206726938124377067604531557236648675308048939172622231736842304793135094939065050692167268875018116417596159235573907259360863044320089169990348694921933564862792527349324091288352100529507891246059570567162435759888259130013735465210536105575288213377278685753857680418312279342926934436866862038737323869860408849869273673206382582347244397563815085370861466206150409214175768031177344108600897418701473659742364747346050714000349589493423383752211918240096261562437096785891312234599703886620877009636301731783097396401718272890235674880692970812101001603909075871038550843483017114864298327250645719029227311462882444086
  let v : ZMod n := -1
  have hpower : (g : ZMod n) ^ (2 ^ 7677 / 2) = v := by
    rw [← certificatePow_eq]
    decide +kernel
  refine primePartialPowerCertificate n g (2 ^ 7677) [(2, 7677)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 2)
  · rw [show (2 : ℕ) ^ 7677 = (2 ^ 7677 / 2) * 2 by decide +kernel, pow_mul, hpower]
    decide +kernel
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨(((n - 1) / 2 : ℕ) : ZMod n), by decide +kernel⟩

/-- The historical twin start due to Indlekofer and Járai. -/
private def twinForTenPow6575 : ℕ := 697053813 * powInBlocks 2 16352 - 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinForTenPow6575 : twinForTenPow6575.Prime := by
  let n := twinForTenPow6575
  let u : QuadraticAlgebra (ZMod n) 5 0 := ⟨28517624738924149268424617349792616711502493363028354207741839975987563863856252356543653140771634609176230837807612107753332286279827673719015092283578342201014207994529513157812131703906092156406153668749118166463859884746723049033568677628825749813840623330699504932418681958123080446392678755579323224982210274263730671611120098665239545457522869998871295057633806604847140450883351241684862265505046746876457248504622649599214053843894888152941347942008237773771868310768506317361122353677674134710581480386002346772608782367625476048060016223563103624944277535660080715076644280659504799544822733816961586296978586196430432170277182356102967697011490414277065340061837078145670926584052128994316964075337420955590607305103322872219906046285049427246432162876599987397265030217526268907162377286477793566913341863815849497337109087439754304837980677277472136606088786628382036095210542041593666869297982876461223794177749341060281151643988712884454802734562520547834046062648310749939145328458279061010534065860223210745272169828623269995557663097196753399669449330724973789002385257509427124944334754468035468936982337053222542055250244869895015732747816688010550380345273586472775241877760942806241119663795902318214504687255354903665986015030992825960519513186639770583535215747547814033919412284411744374122685427697425222059463361293090163992206417399773733989898504180804693652209261317444730817536182384166152908578115170941737936886154820411616622016228933361975662776727775042144692816027535627080714800885510391497429606610972929256140093388639712217020917207860211560358756042983750320788266603473265568139686849108008517395466436105766372034948680621343097114655543875451746118894128572971486982839127835013899593736207339107858491054847390225364119336605256613483839868570948636980619285582405584943878241429077171379268711960748609190675157052083963838468515179551621212186391363266398093290879058334662221322586296597207235526100831653043140547775634608170343941787687876757064450718484260501004482260585813604990325275858255236736774481389809650115955015053162146678030356009262840577349687239702583482015291175429985371870519898341446962806432733786584685351290459692882878155997950059388174950551961952884330902412581072851738167474190687790203635030579716257049492953476070286833948421270079070983903545519920585559474864881669716860380534237323624603741865057493674590317478650623156756087018823205979375987421981980963240024051044029081528228849210382027751122986671555333343733404820193838560705385305558089581787799671442837888020578300430887103593922379587015592853922183613018363167393504216721756400063753706603357751037208273412843203052291256944509511610678727853227033787558134752276441893616313962111112111699577708849713540451929304226146292498868478413491209663755989181243334697836275616551223422732149233080419999152582076102698692133989626278666738103178127044988242638953568140995076411442776821838272943854430949718569568341463573240589636502305145290062872014517093875191011154213829279210789983591736917934758157573321527373814610877986641125332850148849133510469168323948983160289983738777379162370670082281428215596555338732932622974357250869001567756499635092781620603966593134882917260703118611728447131602184118076406104534798789248246763491011251670541101245588340976489173742920401610272934882833414210312354449915101377311575392057990404293131966998563413592063135830086420655910446170690597091330497428167537291212212111009389280478841382299952502738895022386949643856217278883004690415947086248848259440982081376512894917128139145236641662925232197107188658564701663038294470511425948142243009729669836548190001342491090195294874958959157603722492224977696038190702173411068559470863737222201872870392225414215567587348320483306768900973629312193387531315779363135508950149960815378365497779440008284744247470143823276467469532049023672294384428245755072883847126870988769665747021395090485100602526323422657539413345825174144248986639419214578662041234329859322348621965267718421284379472384706538530504719371183066228267343088191383885725020796215824970502955321720509452110477573681721266998036660765158021248256771647412216822180385939089457161223704903103306836352081860512747295324401462674033759355953190919863104488494450876889855148980782653826935505536485716281385641563092320466483846832340733822903570588172530611601255205183364157155964738269633368053558606670270318061002913795591013586864180943927788386596524360213753775729396984402417399278068033656395118516468226693510619692774982354064139527726444263506364535944138427393215904805857976653285578310285992099865660041457180704186740004219785407941404537105393340861688467505247679681881703632631381906372448715012650439659077821766241430967339495099626156101524724635667242565119495623576747541911652683146287755712464199332081912215082408082994500181841452036219041098934800604279845232807686809817514500324, 5244791597877935882182316660796804902433379120871346510996357297548454264685313988707462693313655369678048273660443622521916365270446177333394478715860171795549940304768918329255621638569250031784363491568308908119587886242700570386887279399341479108963408782185816888438978196972738432584544538106023456776247871713074369881754926552827887755486185997572570966944503430773153498787193677339229757345109521197157268150788507787381484881965238763972353694631167676019146940203226435117780660395229584701792788652137420732258593642815199463013780837077873283073964849603097282478450167190674318979154862591307090207385584792871762436653741127695647741397161215173574976548518307768778790731497048528583860900804719352436396014661358384482409500074669096066116341084092859851851060910651587802829563368370771737335387728048653953575574775582474095708725375374134086183191749252768298313688728828809791656454741571406146115106241505890776575480133060657521953176163362714105091697260818126128520945929936974807872828459486022529353248905735996352062062579155459164528311323385770015755604595139606159724794774396154970175793880957891199000592769296354592866649652708713180847496399937221107557205851919589894373099502144884977030561029011778010802860332213398447355221822125660024442708702918447956199287779726224777787134242906300985576073623738900046598852294865067630380727470797684066364051510612481946633167283021670700000608503529173993229232173430008217341457795205674139353424312460887298543710301435389776904646799691824070214480451459994720124319261656926619152216340748198593228595079063904684925152052416776797829251184063691752703599411813291037990790833201720318033986197581445741945363144977214870297773235787607517113123046022219153230757293212317057929754304732105739432990507013902859399682909050944134724059034059041773500610971442391897164386761239573158660445521216564666813873696627467155945531063200884897555181493806308118332722609464480997718576842866192745724010519265449965808614573497708907560067058930300984580760276241131198392041128266046219373889577051368293127731509956473665624516663656415808566991143147476615568192338951432957142456098185457118093651563880670716819705529641147295126264531299891184086250020065247126564771020601428380085547645186155229577165497096710577709443556768139593427868295037431354614564063447345875273974050934332038525042824778017966362239251250662700839502449093715095507710268631460444277066513345975258892532193238908157825521934873682897723961208360724788364822454620950269846637593469700089117738115549603229459490756959726171902239190520685155606973266349155804518247442277822414942440938944058511589624892260976571298826868902858160140847704582237597079143559759171454519506361770924549757137119347849130055078148845809785330425329582639681506676807737499659499375207880528848953916022070454029733132911113886259626599161883897048417323525435091423092125904517608726757986536007046191242820013964676834204391677136535710430495814475618400616144268855782172634058281378004142917508841440501644452825834095357919640456821090725355780631770921360650444324356909070237132038802500257990176115721404118532302138983757837645133326466107594663334797861683765564868807452084451169756968129390594250624263504343320793596276745656377044909493684886654283996887969051619497211311034936142550649486754809946408966926026879072446684058480721853421399022905275740705884627340930414401686765008045137227757654092902550958118431954560944926689949333547626836896740901863959328884181298687372456375020151682466530399901401256664437921390783506699102302329905456922985673821102069516438257106932286391532640561825663640894807809963058350594831712961612553120927473936308141766818915196475110428138261667366703905434657713614063462511158621571915425044230652223150188735855561260981195232773397439129654929270485855780703535779534703281188547552215501054712169157967141710840655662027315898026696539292711364626350107777051876052948552480387803687394380126290674131138032425696598725385120552194344572066710432227837751687122994108979320873630861712659637486295261598046524141990849421338559457347438187628086106562575252932963362118443286659227215148650379907806290874173195599236177415567331457417070389830869905575534731820520808681518211416313190915800529631648063264779122624684472955712835154316537789718100247127532279380092412455871080962773244983137443638237032793795203757527060119935591492236196572424154772068006146452365578628454126258993351132632490389840688188789102565673241775351409113315074958479687562724517005294848883625570985223953294959303899034581110750876401562876387929160447105803200754473008207121181316477868093609998375307099147976311063071372418944759576623706275804488846062697113373937181057759810584964146230647818038918043928592879781647886562264171281740097177104078747925399134775272608663266577177692873746696209132883018115488796537683637565471⟩
  let v : QuadraticAlgebra (ZMod n) 5 0 := -1
  have hpower : u ^ (2 ^ 8193 / 2) = v := by
    rw [← certificatePow_eq]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  refine primeQuadraticOrderCertificate n 5 (2 ^ 8193) [(2, 8193)] u
    (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact IsUnit.of_mul_eq_one (77235221423669736737175733840685785104506529882104542108612457984102721525846505178238446106128279072469045597498339620530681984959817072424088961048206562537331111645173798445098493757994176847616015578907794602919451879905277988382622009533468236266769162867422048915356103363900498839888705707859075985385144543244664623711226595910090193107293106639773707508436818438350343387460798933247778387103133728138880679584056916489551910510695376893539776878183621462566501970700167062606546696410701122046337785413485496136912577858993226056605688279108903812909949662134844774158535475623991966543601388113409470832206561712192069175088607737097634323406666136003534267893345994845294464620983358139038874124359285928185702234074190783844593019952205198265362614263592083343860507970487952864869729403579071192524821902070372422241502979050870192638571819231538176203332121426807443943197073440796267993190484383480802956225739154893824938709772058176670505674856093853290128732956523213868619534054612217076338875532393524172910892338444231245166575051682680747291332004530811092408526737257425130493248006164123076398795325325689950103495346552162807920404564998614520627044444320643208388719376754908203383163614657132199390090235069561338884144183266645529477897652621371043695873237688627041358019605439370009339452215440817303196884998557979638251366983016702204328106383748089194311151864700171606527849897828601646839170351643277508504484439444787356262795923870218657864258323719071458694570054546494642894768022453052019192251722680865744951470178798601851783455540886484956056491776457547285024098650737869411473882191820239248209660067807093245511046954155589488424512921756800997520285585287864628766183620771855013108789133920880243474592960770385846149403100267079907051626155950613075800305570219000350485778120480096950466697708384454331402956601349289651732603498532862314853924951806395725036983333758619049513164395155636462911662123104791381083798960063968680250395368770463627966033380587979204619508299872382635663320166908495847029020458299461579096999596168594567324824849052259057176715644010380358895265642485377927568321537307454502698527172166784632867331715293187403752680364842210008411310221563959117053537543705279340320066407430843031533113904358512451040245085956848841351564221518699767467871754665517193767504695582011810752897511957006483743209702225666672109579569911203101040361664125918755836695293506884939937546570234561901532627152091837990308158469538720633595418391052579714049033325413172186454735400111768192220936877294158844571550114974395211377290690909845493191032803823315110093000792582871741356157885719964425673546881601578916177860946505849046521513989755031819957701194680862800808554230525557278435463926984042530143303047579170616541858118218119464832693161772923680925833814817554221582297842904038237474925870172955641667191201498288395388952544887366519945237651527193768198957645978611156958547372986694028674748314697547485723439290247107486812114044325548374474501339176569521305600762548503772674952573994583061019572193225255790467800636285290986179072606881185512003532792287091168557355072959394584235598361727933013964970426967584871305243660724657220531401022963959558291396502248591507672976602893791220859527917892433511592670476991240727509048740459343634800658577455660643130471438305998038973618515486729432382378542688485444528749561089058762232882260944078451021638563099271328089768330984588265841949950452071860736724171799139311604523365703095149694583053851308404710221481771602737353806396198723441733829452011715148768286128460858830946551989872005912825817133713980691421355174190304639385831930970092734469121786132893896813677128142956297217694082699653575744862274444528927539420336674488699854442684647280758255550013842006334562098203468092861199544048192011981821815670979161891603695364467153860984786114751249972230477905894413237402752698493942649209709616246536378348318594166728261901734730568716914924432220876401601731255841233108340770849327749145529385850184973665091951636001631444080170855210970711596550645897438781598100564568668598675694429944348380021141392987524028283141626777662803236152999722294530297175324757617715692039516811506598708752020409335219786460176581177730621181945509649001749168922066639997461805614567447579781964408446474880595612031054134077218825756444557583855131062766463468490914383630304878784899058418372458411969170378589145460491882789096265545434036092586296085502258757879450230219515356669830749025539708706517374171578492595110013801803089496735931635249770747450435388718673364767013345318369345332022829594458029627914185330966136870045476302082599479728567833416584442921397172481347535463211765658706887428384034731855222652356391108398502558526381472560050579132822317398859989465632629806221662567773543213886183342764933703694223813582223443816224561857011281514148687204111046882099 : ZMod n) (by decide +kernel)
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 2)
  · show u.norm = 1
    decide +kernel
  · rw [show (2 : ℕ) ^ 8193 = (2 ^ 8193 / 2) * 2 by decide +kernel, pow_mul, hpower]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨(((n - 1) / 2 : ℕ) : ZMod n), by decide +kernel⟩

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinPlusTwoForTenPow6575 : (twinForTenPow6575 + 2).Prime := by
  let n := twinForTenPow6575 + 2
  let g : ℕ := 67068035121331102481827619799739493928438235532282793343985774651165349564212769325946872066079532443108317684976034523048359171858584949934577709097619439186127205634916142918641943600279466038807583640362210094630955858539754713238237440914126767612063751795933020803742404046246935334222297613494915590200520379476434326325835484355521585804993479013450588869594723631405606711259920116727670215895826262528589951520356089552935699845083819366035583254740947299876193138877774302125192638088113910858601335381201550432156644848168961823019194552605999879506313136193161813097946329903716068205334415908611828878735142538271787077221872597362815724145977368912698526446472556130460567686806890266313631607197164508404491774830217751937706748606443862264082118976949342098791852669932290035497224966078142960642061061474662809715564683662522383006716082094393583802097099651450591610545973584601504855716397446798159504338982864985381096337578996334488583217483620851277355372146922732398595721343261267184513448536452598507494936319491676379638462023844673806486570899119913044620658647516136357666608394350535075724133186041795419490478026010097422949941907315683966803843288593506448233027283173904584555344195479769508367672588782992324089962100953851210726102086581366052383491084332100198799101219086545592274725913525288902668809993924125034460786729615077592043284635440180500420411190008015791060525119827496954434583931087016426611961517045556379460874058060471788290485494217423820321399109486249489972238601712448123220687589139714432010241050032997018852013352467184805539856615967729430425650188686225428610049196639395024782183293811955557180644532285726396931522866992064113660348984485644145990527171490601358487964236728460013851190806617527588461121121177480272956793713542244553678056802326774342373102762290115289393915097179224322557518609470242195391057197172838873854286620637534127707800354188794535424550806863737766151007179055123801024395211713171279540755746860997858187898493870360089941781751995992924598458832306358440543023960552577581189274089922063594507505697079662684426316068042448663714929314238628207982099447254185580120403942318647728886332697645441206768629664790909892988829483058995006929364933526230723725150503980583394657684160038644416196258883051036390956471825695462213236000603840432277518161006747957230705289604755728327829248249242004137024133391217140501238337462668488904180866158130415855090164698413399115881554577643918387037945891555726913795957543814997686821964907137654294511334241913259519772488349115838861357190726000492619837262144492478437858275334475928730799009116860112316074040441353781318534315878326248732134286336334979211548477836251524763162549657663756042266303035476822103379373511305056680266922747039616417851994172663714627700948389986184810182329230013122749831856133287037760000318894735187909542554519341572387770601102918549640732030926748417012449252440771082400717502993976469556156706269487549527896132683618247877819693695894060013833121673743717452209751043697965814286387607160892002999746131779687826268183602315476318032314516797133862766243770201274648493267835168016037476130995143474839106267430417983319818380088145735943349276957344430967960556469474965438134424074097544145625507520854524465857938588671111855794458346296375007857683260256092797609143012859374909633138087692590635873780588421574386926226865121598196821159129764163529522249584056953245464096017400394355003873326461793310804863924549712740976192390023065373005883355564430034186699108696935452199736650273516660202148320603154956977937247428879117494757320208590337550893524786335146175876886237634286683832720434946217895694425411556400365385191567213178490829177544283267841721365560841281892022374639557801724018379351888103696849445459149928260150010850799045466914814470650801051318207971616637904945359180890330318362193608267482541772880230242743665352944826864333478526215204021379831360365869164280409419841749134140675483014568990962382956062056453033959078259643282977941050538656633665346783954415446817168549350855662695824997084296934830863220485309307093633314042365114720530767429225459860229242712425537008169075548798378760119101664739324495286597895751402648494666652955061820431173335007106354502466003068699913101071344790214835242318122762314392727663553388335081426252771717537443683664580279868325233916040106348210927805650414919257555888950215537274867292809356585581636426946495218612256440224846139313374068684847823122857523107831100074085379426643016303585177187151940843664490726260993336038027221216176163968077971929528441758068803453918121929435157603864466513744047477629360037576612573429604322815499388305907089554243999242103870989221575934269549954632032150129559277935624691440496290228868239298237925410842796512623433370709106146863920499584292563110986162053428066432160270972016173060590544532395727125552532419508413
  let v : ZMod n := -1
  have hpower : (g : ZMod n) ^ (2 ^ 8193 / 2) = v := by
    rw [← certificatePow_eq]
    decide +kernel
  refine primePartialPowerCertificate n g (2 ^ 8193) [(2, 8193)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 2)
  · rw [show (2 : ℕ) ^ 8193 = (2 ^ 8193 / 2) * 2 by decide +kernel, pow_mul, hpower]
    decide +kernel
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨(((n - 1) / 2 : ℕ) : ZMod n), by decide +kernel⟩

/-- The historical twin start due to Boivin and Gallot. -/
private def twinForTenPow8045 : ℕ := 709425 * powInBlocks 2 20025 - 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinForTenPow8045 : twinForTenPow8045.Prime := by
  let n := twinForTenPow8045
  let u : QuadraticAlgebra (ZMod n) 7 0 := ⟨5912270440974085820162768424554405218964964655309181272391280671013042507147099936551822135158956454390653436534800708466757090100014788262512578009200977516166297860416784551668706671284089581397945203657264704133788486379789188792246861587772498631148465014463111817085949280277604309932520157188384839368879506535862627106198456490444442087749882766123144813736303094852417232997125548786270656643060310766747601892915742620119875853773107620615801702021810892238933250482574673169358980860936619960387794877012831280591925367520836476400744519568637999747228854979177996575068640591981284205608229262039998201734950927149841761728967408885779957997347673012095776652045455921354607524477620250664888581849458589911176946540020740296551457814923866175936593866394493146065734704855554514636587595400870740727428283324193096716565831506552095584724542988567106806776421090074354701987098133243581338620979181881652163817723416711121977649572153126177321719176276551741286079669401577870249468049338387293322245478494237540544200774722059708120871224793913888717914524237903582143331769898330975772068386411818463628733301797023706799734046145637717556016197846050784033849739192564906120259044494964364345987269666062076593717648273151513888102417717398221066617244451000285673994998344080384583618748648187731985265637117216839015672359657975254851941088945913760269332493552339999906192613967910412691435527591020898236307970052548054637530715114701028981940768494451121583721750781350647905415633162954505766829750133871178827106338640948492172119047553994940998868128082761910293593293006264426365561118059997135183570355410966899366332418335668401246393769252908937001129997222983636903410165492410452474788640659438615289237290753033210308315601139553315511127089227677557827061521295552764759340707503829197823539644881338048658466232356733964302745853342884404479124347240693076017536608481582939364216216073756928833245934006406461293639138794442234677095963209311885082402374105011936208309186063986659126818607457256732748192069703327944603278593674266710801431905903109177310423078802281429413338930323222889557164806037385046439425068141626764532890363233273611138947901016466471560751756576481436066423815696619337976930814958637550662873564606158834751933532349508267970456140317362757260966886106319016240538920822799881252714787030963212420642432800870895063948568606509430110266073809360653409426596428165140820664837153921957074491667151733878041974169180481956891512217819765230186566734590308486872303402867209821576532890176285398366887155533797023396120277989448284434881020850182695014714531058108294004165928038214794361890029043093962847562697141539218943869368803788753078821374939634099611092991794001411352433194931731887463220657501124758235470500459991511501514018574575269487118917319793372480402609093883781601483745171030906687066648876751389318052094197489421904925745497493066008173654644398312954973682080273256015353993209145314621791333095779342616463558966109324349533917145670149740327682670082127915517256770479605444716241202836231868668812029532348570682490140446713185595455460821543047867477498989033984885745655443922026556618459157761851144759098165606800453907673173914608187110562498374140018664283995195187575337446578420099362245363127489963224682865220561693200393599597720755360829572541135386386738189806240318149418022481216667218614110001475647933881335260722893139113358176696255768780407561930277430708757741458473682117874540128461469987570854622823961349942940761908654220940665190939821361638925271973346280931224108911136843419157719542649953129350154421785941354581406362906430596356870850094498899318923042826365679722083373138255444477337792655659741146435232788127479806845325488590574507828026395036454209868943525035110584660178514922910650481048094385173715949110955803083056356291306966803304222953868585716412003119566635291906380047239975383935126172916629921599102976388059654122702390638453523647453532232844689284081271419555908831969523798536808184279505368675010195575865837649508662167493744404871657251113684699190722313326678832648866446004228302266770957040767177549710468284310317693594556316251415211056406506076944268408388015391230564357842081491525143651474936857557631314773133984857448234620193956441039910796011116736761033507647254355053217750943256692996123571779647043003778016197892824274306315021530860581565289218729272441566712234146803892266011198144374212906631241551807649030383844242236136968793958469399501951335923723518577776695517086861760020032134391589738793394989914028487623450656428028536786153039842332480884833299199830609873785356139166612710372277115427258665728308420586217716399304048663013340180866603622160702791234803933197658000056505236335871715816017777653635933558874099373962092297925549121366853719860288751381958177191654076724761799440012275104735723095527112916621959695523005932061532701776216494008444278466731063733723555622507525201065628541962475357955686678709806485037759461404006627866515288686875714821337254775230310333816552193549176412197499659351193796759632880598860823382537979245481688050606595274405935658300732528311220136947187894951995513153984780404091081541840819115276093313499248018833061452053332656289693984743435603825905414552771959383461104557029432371061887749469118279772625078208545250211433891052230022766496556994055698203058775128986350184434877005547793506726996894754002152924594395488154612452398902804957048561980312038929657088083748483212792325051590368420837309325407082257363099180892455130864328370924626633827367327779342824341167026539134202527638222740300095147468277682611083926956041965924739445780714030066024082870462314183926652048336304042994226594924785449285032553449638706694127553144984830746788073659637317415543209994556790584942270350339953575135361555134184508625494983754449050262135140430343623629820028721138854495458580066722074273948556358943726691770149202058073889139737339232660553862024653730130198220301423692461361151242925203340466, 4683356969681769840038042912798212791342183163331232734343717181939364039112827005675690853855642759212116426138216054711801968870976796885492868520176242878467590163853206834450733993812027785399045431228155167484324262608711688116722231153840888413508569603654279234193982670528392051522554204856216658666338982586758562398597013912778037195955038399995180076604433675538189056700853693623314504316214245157767536226639477884964739507606454358161979339694519423822224332800302247230231600080202327724193751117535443141801080518974881607182797423578605575717754738221961085094592212781974008125430013728996748117767363404155338704340599294648567170657133612046980539651732163834251080733174853102419218557768755461434332142594518740818578013488183002889800504917298641925905007542791260276465861879977078131769306387485498813213051157028228078051752229346748280280978949009450603295883235751613099703947835599452692842658687263110750140652021241350978258368154150425622932226327739338709449908840846774322265587356753093363149650674357059645538419237715376316223013346842097649738408759354283899597057625569742327661864821367195458688229421036989468764067613038775266964871882949698884495157128609655185844535757932491792233996701650926620380367396669338453844249774476795230913399618266409596795563932979070946443729983725679147412999605220270955929266046342064706567238020868251684753582966725380751596917381768859568938342608714812488480518416284867014334233541502323663385568527845283309525170804355335769651306089242837943965229371707654344098563017664360156051807933605221666429500118873692555157087767376201192380042141927800931073830632227037769595727258131765377084449070534080084456483461359866783645601969682106571546652470570888939276525900639340763590455870703713509550989281005211928332915353267739028186486239606204102478261614412797286734123731525237769243793006491773810315273134177783421979303066276035879132622636717119025867741747601423540839156377180994261413337250786099531838272547038664550427458533074351708887356326609407310348168437958575466598426929293302550735692373359285109780893009560031616620842026489475445287229451295413972895535411422775046349491740130858372494416853842673736281034996279857260736190143599481620473846050447718657001435403934752865587365225861732491701903479129257696442630404907529110668042597669874630018545724944791457690679652291668631495114815377732493334673286431865957343724966696874903605869789548379086288494773021897607374173279107878355919950309449695264743851305726600799842377682634292885559572733290984679946731196536358255183069963928069801894842595132325043205934935327867448011736133898472106650649285934815860329544786738102731615098014583834966774176949023124588191826194397031447647991239180897091814084789168814947956822937910226141214019592868543487047779168986972608423005301486348913230106337065343098026897783579988593643622957487933536723447842487297533159033735066694135835805957856559047609281418523954304248917103213097404120267425953451628953396708047348347442815627942577492456486447792052573339795257491173357579815458538358500205955128994120604159379618393469238204970914179430251120912876413230366955015968592821363557962216002769085100177644911256771516914704677203475939817109849293875885368284538154007411643020269617935165314836113111294692117657022016710394806398662928162348984733916002967829986152473654304643243181437681299731926178865144805154058392261920554354295608923711744145920672727643075330891656529461765760435886434143948886367495522019454308575556722583295532156490190858882043332474393284215327672054346126760680881634377839682509364520730040165121063903107540286715446962538690261656935151595086905729314873071811031628090640212813535198478995008979630948728586002346235936904463522044283727667819403453798879981111879266592139078881814512182771204905987849504834982772674387256214781535074721395883822094423021103477406438879129540644998406787156865648765768510350832422991420033811526408321064669968476567583809971057024811088698231549101123906370359818718092109189299536542819423173909272013891854303439910447072745730538192911132793487795678619026744277277138210339754844489072245385142086609825391171094973910376081130264471948050250951207846833147911379239666926633271598106239477175536851517510867180223824640676442696775406497099460692639974113494058687855750536828750501864985654743407071210850637039458942270831135295304509897065811170414591882698979862509810269511450856056524120852846058687079338517627996072522581347693675260127949921173091858778311711175993236178715662540673843276063117092629737976788995862221403762003980494345591125916065776642428361627934499011078587555792842988154976021539330799597849041628581624823677452961287585475324091429834844375688988787481029615636626320760707125451723705959850962900837202971614705886723947553270545350767759138120343192179251962054515441712150279566085836392604003645905980115075535633479933702727184252124498198179397666391310964853874246915244831642132510362941803145108379250127758424475920351815706176647034014198520543048920366138804615834597363722583391182838327352242564161867427863722619468476904956316576804713498683454991655872935121800816649512153695333018259418442529376718825648031070276019159444368098580099470861025341969824707917975519778996187038112480784149355774812438065709847405851854238638893107058351062996964419375957901218346032288359090655067135409321864303072147793235787112620760809942127477127875452790690046679046532451071024274806177659848744659151650893506429084092171606560439947881491662630332390857291864680378046910753422922733838656034093822840440257473837186918055205530395142429353122904761284011468834367031620197540558606870036576829754910046327849722930020262666374406292268754772301070635548536455483145136600659859916969039306627176978555791189520437119556398024208773466014141580939953168642988707463986295847580580255704668268584189059939262399140091724425630352616465815701926773047081537167030127715116093185395775⟩
  let v : QuadraticAlgebra (ZMod n) 7 0 := -1
  have hpower : u ^ (2 ^ 10024 / 2) = v := by
    rw [← certificatePow_eq]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  refine primeQuadraticOrderCertificate n 7 (2 ^ 10024) [(2, 10024)] u
    (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact IsUnit.of_mul_eq_one (4060624912846109647890533527116063588731327000621958637752196515194584882830439357594062569388883565368748467773587112013713256352108402361728955955203399099769791906410224878377226801301022161007323492137136962502001502332112733404689535008339708296526631346332084083772212779936180676804326470187633089040678564425299352060961121849528091255089110966669709064967337502056139739319971817978999183276977013203738744818561345132357898850799463912652288921561522059058282227465899523135568553779516917115980549738889344148995583953490819219042278223314686681160448197295209290151557539554938438179102440075759835203388432726934495606478173467766999397191811881010564395697143176031576558187121223769181494942017623302047025678004759940670018301407845419764135920324976606509129869591997291410223201606386374064060108700107263164301624000296342151920442551419073183430360210626319438796573774199342391715858712900374314079301551889902451156802658185783226480658337876909657152911467175544378971205645118901645503997925031197248248958370066042867188717241500123832145408527456662909652582335428917812223055875322937921934935731320445653274309706017681619058160146901356816799293804677443662109238062182211535151567219493612971393619611551527785707593517995611535803487602287189517468640569820072724827988652944747067085658263616003817320549207358832104101687415825586834432913837944840235920598949662207511578770751487637908039405342616850294828022759419756472333121643250135788785234304543337012868948516136758410292899722317897674032432351345587849008954985924990822405295842957273947714907807637262180210922710651274190998638539347334581953178865323186492739327197603940754734886205340937868119388115475973477216862293496873713580219809586188767191404294904107927226514940291968368763064603143470674190955202995860430038074765981278609195311579689654860283802593352785338061866945530541890752661134738944813157248325853949245553433722764344256270897277452731133318608355794250315441204881675351049894319701338805765558227114316750478682700719145548216415442430956166574274076176532185274614363637717480611675890610883614313844402741813916995418822944925131895235381511124235534759893802083046738645426784542064830387290337314499036720299075328774558121849305883277444760070698531610111843148676714852920675933430855200397228242650119986539723440136292214394641157533784055672230574615688609315814185597482185725686403177028556504991304778347353532195988682440566394363545003921230048822360099111207575512753833413905208658662900696568780749881166106316346707850419466944205372031427395174273954190467660633251579000362711838248208606428615796501016440163467945136526642645604724917128974436347521496704986068287180723938262842057515478351220349716451256621436988440854621129481123325221151834431886931169213821371918606958907527419582316535441534668872367027755564762625660257239376110302207287157578884831836673848995787040059173656248248294256867347131988355825879241050194815932483498251815450027654480327729516673588887593743627831555225307318371365119050648448012499030069465602309617371621693374761587960677976082496360316222358161527432550883625888176839209433038028366829484993989090574306689901598663589585582806533968186193482370271376528104760592075157944336076715793014367728144422428858560849751049247884191600250730299465567823515965562791885950707630088217940031737618624300128114441780143745388154989243559234613865711229051796808135911787022545966328965492810736692738941055411421088646689138454877501857833556993672630171458743070528732970901820130513528216448066521256158720763300748344255486078231134079116273732228475749232454273342814588565942369331732005322749273989257022350018979773297840227608196363548679607139389648208062765532645104077417856200481827309159189826406121841294227805372458336280276553663978403554164615121226611174142356394791344476207725990629333688756542038800376524831865635002912207358726021836365121982938384714877444903129972555427676960683434802544102435497961713275327391566844100038140232759919250101214986772855126624068791599520733760948428584335414771629171603879214095940261161711154523326611351109878006909619553989951102620414260887460555090481361767963342027582201762760742647684901828350624224921905489595180676832032838967437609288048692726319970334907011014030493641358129043972465818620020069985200258092369671419182055209419263656612639856924585226862002047689705258521667509375676636941711430322106124032181708968483727228818732111118195294873402497696572890911822275569998777055612628888679461088354627648565516378831445057745025544152523294914348281055788548332190343991687550758571879529635335631513015752305329997311333201244463273949650411652288811222744569744193120349223968702030185938105015054441042477557785853019753121422675126964993663543269324285267178846729178896657210357861456583913724922098798330505786817298391818293415526600287462528057505456185936912776201388359762841277976449292265355273188707758718260319999703567000572842276286194253005285949789112120167431819812656043847570048956960387277816426400680327759654480206181491497020337971177526216311163249188099609183370214153497479335751448598819395184598802887377676232473239070472712049490942336476582874131845612377123418067745779006970675882514002235257857579176138115904629477276175051172958730430319812550789955595010838914683541238881489814556112886920948996948009001275544218101997339869312804957365107145784926815216570901672182887137083738715195312781550931613227372988527390501412018433645900054519030143112716637835685769528578235389270846948328431971263281264987480547138311636994328014039010712419835420638437778590741613813025308317079959149880135848687489694355026617619921699038040463071665759522388056350392102094789671137344965975081306000428739457426788390570507568940737821287002833813077441864258174637593632124947173477459087459315525923287213495003693921396817598995390155957065565673502587635119750559690897815484472803989999828666733692665985168772907019836743911031252114 : ZMod n) (by decide +kernel)
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 2)
  · show u.norm = 1
    decide +kernel
  · rw [show (2 : ℕ) ^ 10024 = (2 ^ 10024 / 2) * 2 by decide +kernel, pow_mul, hpower]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨(((n - 1) / 2 : ℕ) : ZMod n), by decide +kernel⟩

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinPlusTwoForTenPow8045 : (twinForTenPow8045 + 2).Prime := by
  let n := twinForTenPow8045 + 2
  let g : ℕ := 5945815013628509440054788854776271537374745886348133279791239655062213235542836092130923164212316450979245038542232306171952681360297737967417353376565831189301472625614455070263042746679895439493059153726160091763221872153696941609416702005127699911202993053340976196931055626250334963072049621458385370215890863366742691821197605070611104687664598471037043271665748895737462338776279705027568410978313028075463836667365297907684091978782427611970683158263634922725166883824388233504787792091346326996964721584970795144025482199291499140715239786944667077505707632804503442391329254678169006613097283334495518356692162060412648702484920165225400359991637331977201827789938383169587728940619292530814720895008216655026074536306836446659737054578859396067467929916223864337848353410661282113023258644894376361042170945781619579753911380813214872519328604763107623304244342746651182629904881820122795493237520871837100093875716874709638742681985555559612312105659774801203995861924487858237090526766886984707009793708472448293150148938743679022579358351803448931240812152829423313738863379509013322578796597916511321495781308948246565655951604678028192404592983480007183391059982260138785645623751080016922605671922974849707192247762972732690148565957693035626953407473996120927753139608468317309726163622278510289471100937581969988079790740189401112366539825123106432242511014329744291382486970552466576252762438195997007357250024247725055755706281362357760423210384328146823246041073221419310172244815439805456062063158796887563279945569423870634394024248108136904673234666953745985816616789198404180581337175139985764666099584482376252865778325066673168297952535411258876706231570160863014536728463595505934855642636813189907248876373589487153406131032350780646999680614587564100494005991468264216875473406107452707435435555818630153341429721994101969327135545833556298227248165249439908373373764834644676161494213504145463230754293002597510001580348273393588337862266006549880065867188498576637721652897018504400583750696240449294414418550282064521993450042633728938317164752942763090276864733563331376362343909004232580648251431079802850295404063907332763473616586748641964094801685088440904730821712473076890338159581977555742272195874200058239244802633683078769467849823568917082169395207217953123626294581120880218732033366130446087099399494027255158488723781600892611546126554502540678982273304425388314233397790730302116525958667335929123011491788006151258763378470416784781104520693751691793050119186307358852644880235160995344542157064233379473844514572622684901095960257967312985706856881666345819218390542692548567510413853063510155130575079075783051029773655456992533393480349156373794104538664098644023995504716654877617903589576904410565935892973224773195447192891423979781022017485655295485263463819923067241190659355622338728753387912276965994636842630907680743479584392054741304001339376955307497713340753194992159439517653415907785884006254997739728526287815378191263547565367518078720488532613274795836522164465839081946992020057416294942620318243946205218148067357534813738502630266494925051634951910139327192243234777333672699651593518783102755963764562170188378762932590774725917356403728794673936349041830224143532857800450550836664262881059416964002041150365807404849409008789914485765961058277744487351308366642513756480732282005698935230194890872213960294833705198062989737970357168876882379216505521589380052585756296075435445334255888761759087834147307823188460899744178017709121055490056631757203109309174686554338907948709685724028866931204662960378936579488580084274558983527111791462982725559871544379921996636330132502650900362679363838699159393456530394444419437167496909285561905121449661983972460010082418301951732755389853184578864942072758583235006479025449470299107201065094288848525945360299710932015263308129379707815402022566168016282163658913523535536602287071004349652218938238419148549375293070423625481066251872351266107534305948682959991734181616475975913303259864095578271150387620137047445866215431312059213558164595328652387343658526461281384691059781709643280829601012251567180058274949784148257833265471252411801703022914715384414596830895779239790345807272950832591317319203278948528700094036884193204475704120161989403079672122850347161293047474681430296308662901313789584406770346163779759030942767909507092258166739426535300572562861678096529736397513203047664766196612823977406776786949015746147896015093225545557281573540073105508549868593162655929008182305543415332362721479005109172294394152203758190165468164791688125588449761294276341422927403192591372033995308383447153872951375028337378011858533567715003987929090757569941864968347435745865061691594677906334324331801499600424352348133986682595040721002492744863652910879858721386621235159700949536022117016373470816757830720210599083267350743413600338693415351216191125114447754765783689673494386270379916431096865504580554063047539124890125548016684757516772436542888714086452243827650280981856200769464467020555397604465752904101142354087126333853354795496829580876250093594861343312239917991591229772447257403692120716570091722721326071725647799513137562185931200279327208215130873766632573413167527764236304247590452997532804914536437026498018416055051636723800355475563649513415184295086152009077128549730534346254425002320431136533264710574591911540803938140207415678238439376999410502560951254227326751354221628130522030488998478356792981213519838888157656064823739059144689774976230694417310014626801716880744393333832207631471379109681326009053155415546022052827390270055359586008354770784622956847790101072204165768524983173837255896756266118476596578642597535588582924190015906184380466847194743228727102779153077427929480385933294827800688629450067621799169753956238262510019205261662421377787362088917446159864288350594549957483624970585100903946739540201772753878760756986678646923344300959884163078807105372605920548374980170947697928611676748040674243505192575126360533746960158312372402848362976717669
  let v : ZMod n := -1
  have hpower : (g : ZMod n) ^ (2 ^ 10024 / 2) = v := by
    rw [← certificatePow_eq]
    decide +kernel
  refine primePartialPowerCertificate n g (2 ^ 10024) [(2, 10024)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 2)
  · rw [show (2 : ℕ) ^ 10024 = (2 ^ 10024 / 2) * 2 by decide +kernel, pow_mul, hpower]
    decide +kernel
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨(((n - 1) / 2 : ℕ) : ZMod n), by decide +kernel⟩

/-- The historical twin start due to Lifchitz. -/
private def twinForTenPow9424 : ℕ := 40883037 * powInBlocks 2 23456 - 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinForTenPow9424 : twinForTenPow9424.Prime := by
  let n := twinForTenPow9424
  let u : QuadraticAlgebra (ZMod n) 7 0 := ⟨3274521817123727791216493598929476104019592416119725637670438453131630579194496131357289704163032706424211594103970564071144602657157404435125748337948789199636048704637035178161752280527711503612529294174263389633947972626015080002782689373011800561069724779735182978387573268792336792688690972460067360027137829053572325007826053733607877520365982959239182282275216115839129978514405261289820056703944473686841503594605239886038120654732971903322232322740682828255278332952349359036125693527751040965620397368142520837040017040725439856269634538903769855695905245918034232455449297971076365500121164362903927794036698861373446044239640417642404350236736872519488379569820380201678835301454975986393239154627533018600219571986563242170816646410656498042555615973198109116600718272285455671692166210679117051706876049752756505736922783318265417239397801135449143267544171031221879057704957168873732524846691694249176108922542547825983420291005816109251561835372441111097864946699705614115721180460670300677737708548492874604913428463117465252866823000183578540523703237296550774295920616721568161560514283457830107092494847134103091057939844216163076340591873897082430673747353849692026745841566219755177465644308591455465745169972285648937177984867875645198268682261971089242662865731186719208163715580025809841651297498955580384267952550436038097797789987289093150448667288105438614323081408539519370241437503735262326559271244351544187363328719294126318809326013350275372305150577233060526599345809192294464880558245065683674212200717544086943140923348929860305089332098172099528731842259077626715977664766751277096263925607384291988651160159196407736937217306783152672995899527026868636146870356839746838187352413994631070815239348409324811705259024748892700237264031767050719934185463337971493773013701905882818170607063084055749292803598646728098986702745539649596889374871963072834134914822006517320680615740247496413775998951204815180903238062564332555013452703091065747338940639277803566291650497844189503603505082802597968547537523204186132517078955740931392985692469165159540299356708216687508932412887667421335819560027753195970439174723257280976476108102247223703714635999162842509140187981390791070678504441112138663650528121929474030165694423795784464944930111083251813843228468919086479321458908916472108062149701163200294799635291620101582006634304613442542143903311444687008734880886020886347028535547297756232226842882271345426825994235606518606532135138917491861668085280476063731489735932558298588010288221147628709801476761242822185788162315767734094061266965541608675961230962070363197009957466222458396233937389355386874828779536415647102599076159622320639544795629757018958770653871746190313395281480844780674162935811509932492232559217146166881511432414455043843163941717869483950125304746109022967686931048878749849215975537866246220578704660298922132558670831102826235862221608065158710270794278199777404113697265662081610488901643577707743121872010886393396964271687960542047034250395857474351349203279654791888942462815494880445410372374068515676437648599462508469365462158395195222098293949619737255329201939918959797036105284152135762969454628316353216547171405135359081408146781439912943312279337561627118861590363024772980952601831850396899242606827867579549785445585198936760776142778439519640588129045398385609718566798237971303250789953083196382924607369130604783930993896984284400464614516253835536113608322888537406436656195414707029668596451215294988467466285550091561827480322635140910077734348052461341408872001367938866295622871683784580628465073979625750233331968666889957083463442568577595718037337980242717029772366941306341763221272138946991611179189742496096779874913448295816988182131839620369291102248559071967644214859560388485740595161460169171074166183276377419312056872695796346952577596802256351591346899338499893244248199711683445781304637837410927128515860534719965450667743555078077950578575185687059607387785195503963052300588524302592298646224410632704310199234059818143417480874374431663643510288600935169772177515537222312934886401969017486905666555937304163168850122249528988688493186167400171751134156600256275011698382804468091118823076504189653960085102229380693825653312113584145441554235539686664923001826549613833026436504483215462255147060057234425327370268160552598624684347061250285412219094245747941468853904307302048036382821058797110587959878402813419125765584354898999615426117499416640302389658885116994810616842681478382669358244871593526715467826172145316101608045294080522479427532073726446380811490333059225545437405465832896569121860045823542810183053659208955878570585279203285087642638827598743579621468499845580420196870881367862602383526392339993904496922120224642990166741099807849998344363852930753856255503981062210683209076039485668647100532309153018243492288097936453116404699697453344252628285022287381931073930883807707500564765741601875392020512863298894292637454197549273781356885962567018805557709588886271921539155961228060702697594301175047031405219576678986036091927510222226850661152744915789720952690088322480574796359814117845628313050591528332266563771553210395705241779296130446658089056469374183699144508225026464450520760352984602742357452589381080079709666242884905259245569456257640484855115491412128229204091530112359039340538268512596971114238519615290247504854830637526506232525992255091518878244996766625667174259379925848379324714913031375695486526937879631113441406911879707353269908941507239773707907771014791915838475803312348293316522102864429013785601760448923943419049249789344985661471566391016589726209890581804449609108873919375234614165919725046420690968022131544008452513686215008729375894009975383548535683598847642337087083755955064999953613716610834363503903255298290758209663883725547638008826178597110681083815421202362566813691021209295478385237429069665187955305843514189406335537416511236606812068546455530702706426678623216679871864079170934531814971325538178530560820024804701309214216019149618069149232775538979309207249862092993659984200303599002606396601810283079804234945738692409123183307513888116563399853188370223429420182060798152688405007506962615855736687329155232496316741698142849654369191022209203340855176242957059802677854936052922574190437663191236195921194456497038113909535746138090933369935375460937218262541048729474195067003478605420737467547710202755273715698201382906719437061033691663316712188283150947727474254750648737433497670714516960234002372389220284938037950693046080136865799653120879818834597356139850641282309681845839155173259277956233875742685467299183422885519706774735955821727857059516180035908363416208165450104179274031444063988606838764398189559404006285411594717400487426111572585116302596533105519624542488971608119463806723461493570248286276274268855035688649340157627763093287473249298367434547662950869122453769580236245855325718063981257817888774740029197804686402738890035219244490436577385873198618096613657886427306746700600694886901812302462124609205358558368320353653685273505454306, 105352020494958465649922911474940772926274721402382133919415431787505918862211156154808602113994114960699057936485157132581682451610272395534673377532088653146385866716777718271488790737202604936109374785049337403523528049104090500988770467874278409236728490118645394543358941397002962665748556907932677080755742799135709971182911084196603639299135037015008390178693224647851325767567837182080522279290485361304601914768624094396760207004785987616214943660413169578451892489193921176264038510939941428611783370847170327441140547664740249356693193172223109484927911519867860539179939691041045203872014478718633562070261236392426773985471824396536783912401145457610651054771514177517943893899415655080124953903874293808495603707867349588782618202648624609167363239437019117682007309458626464225847562708637519414199572200951920592456432223580809457838183013601390536882411580313767498912348464683148015590933795409461366051824413623941374994158507632912425530465903181021218565385210319186841543928220544546049301083617550169531899114681161423694936860931139349529453290726249907065066488171282039504983854904679122572325483715620931459234736004426840526186755135012516575424109577739056742937061510764852989522838214990884318242547028708783280526523962389573422891601123699665318199469841143376072930649239688167151943590292145660769329347359612709583397412331513503905699406637726865388383579564834611211440448061914389258568972544244908687466271029117901640082963063717592543380481537377173722642563546882540272484332054010830827488316145540178939777960859727340099886418831361027675445179155748043143507496795750062792909219400576038240468314128285915999963868846158685651372374376313836058863953962693019785859629660278256947081875340753928051490972988042455037646361612879020304823286162304072374939445253573183904900316337047648157650471578248875253438643161251199927403059398676949650294910839176086840869161832401536885064695200188246671884289861623790544838112626598439975739836427653940043666536562149086085180398547848261098000554493640872943716433888824993241873586767110477076960029509523331902275419796626901387923969153734811595371586645454331424361270985125921160502804300927238064675454005674877740533679404282961712497520543025787552960052056350103973331573499363521445210591381958594188328652309195488625128254389527525344288090933977747805713846569672659484412181209320590427257248213649948886821469323878391071212412455729885612362345544222298302986164344407605173052278683464442002429023242714131081303307161710360831644932155249798172026527320075212266644368941507623806117317853360050845394407253454586788780992016567402257893028741728616773006756017348947912777303875820929899237218982592186349959269858384804893093469100383368794010074164879335530842567719940997535454312844444629845783808382644457825713651596923342300012715796343059583802204003477237276114837893267205330375420655035840717126305362599257812567102392936752016199344837646026412882789365976533411864858252551715336779629437481160274638847971432154237639342536475233054029655145728092149823026967893524649243298125862749452853075287058470805109170980576296709725298639135429979279628830993274491812120295230357328794650395340109355779718229070079892461062782922910875850413980692203325999323604903772158472960193702459402709131898609685515371750814142242786813408677729358732938443384064109120500276288462296600034543536077736595962165548014030472196407036181390599891684413606693780225830560718485096885270978001784523578418711784455533286794032153777938878018662536997448283824095720545042508356842506663748616916447354904267238884808934311195241367317892773009892017500636593470217582825058089241280986717611592529875510184379071374461357005028042897229940898466289751094757853819477231682083145508870003429379036056331205939192872797486092478600763634062625147840580473126716306035863535687402739687263170721458636246296405927027990728801402233983923549146444850393305000155913054458936576028900067837569664401529083929529675815188276988789275994365360846202244757890011350115663107404570480177218162977544521520003776511267047384336188948245754812931457692603635548862018522196934714293325433915305806387621341054754230769216045666153791442740822560733059476780974409354293036647691895738814420227800056837659651779116035020833344999398007593664815354032069454341928626672209834136371695907236195767381752788187345589097317447531887261339873674645123414414855435858486613155060716706724537356061593130424096970617578355301794140562096607820005209073925231983836288709837286730025734864398437922657218514063041157619859681057051885131631162917119922678740573263930024594517999431373950367002748149721320122526814958627279503763416284176743444411666132683493368159629092242093904575344439801898286893490065577910700062112440525991973982789341585204066977236406500576647333063764003037587035553807947570329262047854389166863503595878722634619056233502133528869399297785658114073986733613070452557105122617687940625353810563302668240248349783250347450546322678304447106709108723371065512546474149733224551741800610282889156972816953408842874909234572394465985412613081996490430316167501845587241900552596514270594210135906081916617487437387817033633390860369960358752928528512883211882564005681440937582093314767169460880305204330709980009993848378435873238273876173788652955286580782542949366457227294811229267332804575717634135588858280797321422617666748001958140508517051391402034426194088780562476972426403885268707140261206261880929410856030194431395644591080253980720596455022770880394426604063399190046191819536832416585527622545724782140890603781471539125065226454059019704209902848672277206991274945543185186785869523414138256833065189253236697446110704749837069706900151814331516203552354880609798143119951110599651235578919531473286843134063340735673682788025264243201356214905911093052481255879728291380183354694995341192064864643373261363441050901524414170903149136220348694333846347825851140341645157123495367682543334209487706064741677939642580350788268215700655041362308580604978454748432302414578484030892650967001721812745847448684603944944946102935569176872833536550839248800441124148885126002562274033303876789326907138589026741111468828344077688551898487686389564301960985168594400148715263891756559684760259800301190133316051976865233075973263097147223399631574369863847882909086215672522690771871256595224199310587037247165978781161645106819686843053882604393814818764648463398434694482232397974926966174234154716622873867120906961583460617389735746906040220099820328148070035628793722119834518395479405190244227273162262909795033996765354185030292068765613249903320814238929665753132378699716590058816275327713927482857451171315945806329967713513676320280651953653471603911307985883147127906916805348076307432275943019243231571426172395243362320736775689778402562856343734595337434583951015541455551586326241538051647471139607417375199680572183780646168502000969215631973196608272943004578964720302970114458137588780778190836686611864111711658315665042⟩
  let v : QuadraticAlgebra (ZMod n) 7 0 := -1
  have hpower : u ^ (2 ^ 11743 / 2) = v := by
    rw [← certificatePow_eq]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  refine primeQuadraticOrderCertificate n 7 (2 ^ 11743) [(2, 11743)] u
    (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact IsUnit.of_mul_eq_one (1596410806530499940464010475546714768648806449437136899276518287260072278911359198966179057943440488903854785311636781495153697174801841820464204796002785157587466765659019854692129956243213479576854165613568996942766351861846056458847208887307793235149813783311675113653231663873103855303392242708145997071160945846299555751398634622250379195215949567603321659131808645514943646180638454485328822040088633601802029771905853527994553892578571404437858181274867466893744551319483741776794253045926151650224549231221035425988023120051519891407792489452743256218976877089385593682963201574507190717885061447069264943839138345654826732351467115533474748397496065172409593993512252514843565002181104847520130657894723472824459750697369644309414105446239598261451769656057970990380940328897979124718422790427014251123216529704466334804786348717243178687439836353111230583491534386773908758613588149778826390601371078756482786494965206704095439214296964754209786447098800636931870119342940454103088266529154300271680733163959397753830128196932494544515751259409996061453702665381219373793675370192862396179451973066786678212107018721275915550826573802203627372958161618529793574540351392990383468529911234588285075042930319547753341834038334259511803147953476041852562450737877429753842481941853050704566088432405795767867774249375168484701461778647108675945836131906518161476287784651580413173886669743435455092540609854811389459879340880189190998792558168259688719690727634544024824612990722671419062267791427871058487581881812646183599435452258376731730975888806589561726625635029585950044034509538832309954581720049079701121686162890881430821933197071670582034935318029765897964937430614581340727136693105535970373412949837795635646238970743903898920362917127623949707077162424843211906630264949979367700419707515997672248692525638296591541810009900739409725936825126290679787959904863742984399184346575823351519511607151920273717078762669363033050968937550796266701359479127592308185728811390730553240510198857538016987622841940020966223992695806799482843210128894518026385256677720700400138713525627072190077233205438128040320434733582726883713497339548537154848292976051600010699078777989486064616149313177081168111592398021721727696048769392084106459912743446072466327403710853284577589085303242112508813422093695694221934040860336723290559172167815178563011567730076136242579866032271966325857338074407306832887032617243706381704735888378501496295645650798640893199400110693730061196426402967885211124723636897946719166595357754819956949516566084016225756552772309434385322897682603287421724498626669990227311601043781970026968830281916673073626537018518142110035530344902388158347386633753584747395361819723011378059667342197659798344250238517629510420310706787017746657699756465390045824065637356850571963781531064467946064591817591232267161571269452154205846350009954045887592427670015134796235977656964861466513506265439799409002412543201406834515588246446804572393714634329116104922011581140783363526951887124131134058391052077531811397214353678850677250590737918323890576088076543039644970461496397007691701663561574805269391244210429801165927722197685510060871492453827162990669339324050048326409054982738820132668149569365373525722372549637656824507631867384333607132684217367138571582490785850440365784294526050183808025492839349378841087361685811648049164111597855298054634654668380412804338399729063269665153107203824550222480859625104289276227445999573159210107435696235271260403709952970309603043763710879198043769842807742130234571992906897630701360117179451457883260295868282735785669047299865819035617344409023392992083864919733411725017324393371568337962184653937437412077057142710260779968516426554232638863748277620582905947535456347664636116519105761860037279209903906303848081923008878490412035492487069871925332409206493378170057098754222797229589769561624775246090430009653283533001432480738034641093027940998201647398089996981349879384538957703824237368311387968126276632441602337036385154078997643224626879746668920709747269213043766217910543076830785319633135105884817422544155737016084324234880534590790597618777436437760273214451041867289185411912519481570252028570049860897081493094085446949243211761394006511347107445049125385842369249227812572969384591028364544116733377684893411290763046963457221774832801819152071113715076759330726022533674078285580738724044378288300994806946073676627652288492299932749072293066109619681210630255600195980163758781311051006943649991267191311776824012982534000372774442534497663078952317983622846028784679278180815709498081073797455469165396004436708295523784858935858741513813138594302530166848268546784121169004664039032517504154518078314925101676706286670269414965357976932227138556696342359646169496450582991118875125582065461387038283770950499656035089396965772041951977101149682075269558534949877773955598734223156930199466292967062049767165238401746484428423846335276301607882521477952336169571174721539173830175587904624902040197390273110148054655000286625502331546340768899407157191808884647750200760653809709570156235768949750277999205314894909904191981150462347072301281934095133906378802584218422913328026214251144867364949778870127991343247484736940568327154806975196015765406902051281676367331006767702072212158530763200435956501516238059702425154791388478580293324752839262914811761056968559898997362431750926145110179430513714776492155716716934928808602062711111559261269060754482105503135407716833154783038426942303271245269553282149966074803586658248638706256982378958870725251937928617037599013143402242561408436172992119550508443376761553285839164791709238400887928218733508535786909695413273606334164172577952322614549809851458357669111069189728556615314754922537658571552717418793852069892950058999169630366567390310349496245061436851207711532934694813534189906050601228306839284978231125122384751448591998136807413123709066618566920700825010804196987818265831381882327473188267917638174776883324101272782371434125172122691271196887338612537309097919686247250241174848232910423231675484244517570764626526531560971952972084490676215578357182223515599817395091125583842183477050320941247472837765243761332316771261894240855898963324249841679707417408167239402765491506551771127823405646252648275220830355302501709741606560647696099949238355215267592859771973111810454789200600267958495210164324134219975690124249662303025594784776248623704043352735869148824353761214419997956504120411295171156569689497002619091461608020409661711113489689296143357660797136479670513304766634394001093437929036058398915544837396486441982933550643618292574237316667145343095400627129473009837279341674645926479041549271889456948923902551936945456672040324530281721895152275703699453178215699901813309028754753587721810292308141558390405359421762017507998126092462104390591298723583105024311055023321548941306416665536142974409056122092877858630558499022339842292031190539414562507170749260239500667384885633322596505365555067107367574761498856112492538861444388589660724498424780597960585215168029842 : ZMod n) (by decide +kernel)
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 2)
  · show u.norm = 1
    decide +kernel
  · rw [show (2 : ℕ) ^ 11743 = (2 ^ 11743 / 2) * 2 by decide +kernel, pow_mul, hpower]
    exact QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel)
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨(((n - 1) / 2 : ℕ) : ZMod n), by decide +kernel⟩

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem primeTwinPlusTwoForTenPow9424 : (twinForTenPow9424 + 2).Prime := by
  let n := twinForTenPow9424 + 2
  let g : ℕ := 3326107773340114417340307082192043553280976764303302942107866276993809706713069567874900081039246216906694637620972423914051798182494253668037728017215263223329566388045871121489371291376781272659441704505591268687112918309290200515096098861031471509119627030565772220493661233598591151046079467992381782113396692251482760647763483907170256610853805223205770336345485907218844039042369413479531730072607540783523822860991669168938725518694715114742349940067260105748214642700532361032310004330256024911882360415131926949833466756398204693270472725905966988173742609627800406445740878736385412208537848519918322950370003752266378655606580316775467763108044313657913936981324674635607426296793787736702472025448937129239468481302982734515144168508526452027401706241680760592918382257376282943052584625594516035344764546696185352761327312442117030096238539653005503308837141665658103115482824019253320314611250551217163274937305704712772498213307207534117251424704373831491551434404274234564995057931175644930629760629904862497564308245469575911675220168756253690703023540253131332016552711970538312843323562700750277316246072002268248685149119437527077084049899993296231297324832135674836381660017510992275261768035320065306588488738259967761618253544158816845658830531912559043524109206959666745534441214114339343185532240856222146383086579849152599499092961151683793325940361582855182675990224865779154617273188277599581051560766902983021106826795301085788797087256879041249329281783287016684374414408766282192999514435872108323394082863076628902323538622566686894927118072405917339115031971475441335314403001194338474356003946384459566490013740685112632062471496727878342178063191525830216585320572117559748742640724339861598906661308181008409628754335921084648436020541296628978744602356900080641369302466597908258587256657899055674967152801604536270324981288948352173856968246198907257160095231648823441291339021986138888573621289298597268277293045111596879051086094179990112688284356005092671167307266736514417230691928450436324465195332208891406787885801682233109717325700490557991472396194046320637605910382470382908099882446318477924854004607766951764427155504269112725174180174207164036749705625104045182791227637847484093139018354786971692404100532025926663271894289992482386510315450565337571497043742501293907716007223004350632258343956143355881370695004703204363063382864775530379773422861406982659989929162265699324726770567171583477832522126081236783430914216013119002322871475272982062966561215233276420507330969104841360581862990398328003427498813165569907868784476733986681187659997064504316368581441256180722445024765780935796516043752692992577655419869739026248445679360144988652077063989096373216942021484371397276584055129960114701416268321241906444478914384016375645931218453424212718968548656001358232273911375380021191999012543623324462198189986022925433624024753968329339676205329095023353380008721773336855612138707064334537106606875158467548107441257008874484086539999758651081352424925732792831103247425139068402303581805754517806632965363429009255776864956137301401789700677879583492013822233158065999886096159943190907077777311297785015875071796263231646973689211709285494203483020115854955269900393402356180755673817238902263660492170330573154185975640218578769314788920340931487324192048635292018950930092858490726314717550445117504361999497166031494961969819492630093852911618972218647420391197983292750615694501882725005129396615573185265922669452161347209322150550219564013505816185079086951873009724422365921077085135498575058704449532336842959128162666203641567717324867654934328510395684822566064752209299935120676770686023388318353129279710246238041697690576705243581026891746943417508572878225675591650423010976239405781710145004242841920050520393821860718576258072560296535282183839016282221784419804412020464381387849803291053286237954081937788749865989158176496298490298230002703455011548234241311783842719862989359810593993631459801999322139253919480738068547266236957072090804853002004264039712812378087494758684617881168322658334872368501179019186200624461121367770352929675108915530186022818439331863807597115505659861464306638865452229944384655877591721053315662942423101446601550336935309260098471714381492683832874095733872713316563180882077424790800131898537270569074135519970742797636388896465724283270937981406828784961051245825992898808428111372704315421621238051726964114842069313355529668080844011765459314097040870600144931729606030296066854955904587584698684448164268949735453922662952844446661163623195996384113789478713451770794405234526438260231023280591106138235011733639203815600056589954796383184660166786644536691541774972994421831083278095025241126640757875622249215726534502089544306195762891241771095117296637720741263561566821562582333459307771370430070804691108310179459100482970428004635656676665802399468301263025521720290911996579969129092250306702061544439724968767930557211532826688766533233044813722812965176126640964686797363298747880554083318558905157810177844811876116772642262990404177103513167413251276819864580399630220986081091273342465186341594953127061434431554037667524020762289360060708244301233455360673607146847114163037266025474947141107631289830551325055673543242501891477910972985769391578655062485733206116678763355996167620682748235089611226421955132974978430922242360657072304772478588581573604276533118988965092706613897025467429195785954624677233387365234935369036933819719647127659586470903261844847162375852200004662574635490321044766379004477496803566144245497317773330124994507761649320553551027288086788466579026215204306614858781259626924291613939035852213571244886541138027425109354944362642914509816849447006065278056002714192735483419575408431320103731181361283793618850248349707390748510897446339108766709005791866538175196554215093333782465678680501743014353984578378935808985831073846566112430509389562381464243858060939667159353235967193892814103470470940938567829247836541102401306913991416137457335585662499293843356393376752521765659398581698386325242290481836056101273510045567623717068882151781616593485823670570625005462899699634469374184742004529633087261001749401074183615110477231956195217547646497924863804255817033799807224433668807671015362300887140140952760666913632900368357440193979871898574017599352579363870422531819191705597654472249921825677104722897431729816184519615812697908677235700497511482090357366204054924766891377318601912014310759493977613575149731450080109948508125655304121429641832807552546769708638546585982280504929628531171664911187865093264270852565173237751096151307553094674768696399540237789247540560637292978916154919454562187087560568905449554033237996253592025891165185683150073662614465185250573288556744812196994271031650594220080787086087624995203104211249242867278979067218242848859232419060108860799050958559800031790908763762288208089878370926994493456334289245075744193830299873119557186092686311607696146765553035565129115167245966601677302888374901400367432748639854395856232111540716470685246012372455136355
  let v : ZMod n := -1
  have hpower : (g : ZMod n) ^ (2 ^ 11743 / 2) = v := by
    rw [← certificatePow_eq]
    decide +kernel
  refine primePartialPowerCertificate n g (2 ^ 11743) [(2, 11743)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
  · simpa only [List.mem_singleton, forall_eq] using (by decide : Nat.Prime 2)
  · rw [show (2 : ℕ) ^ 11743 = (2 ^ 11743 / 2) * 2 by decide +kernel, pow_mul, hpower]
    decide +kernel
  · simp only [List.mem_singleton, forall_eq]
    rw [hpower]
    exact ⟨(((n - 1) / 2 : ℕ) : ZMod n), by decide +kernel⟩

end

private theorem extendAtStart {p D : ℕ} (hl : p.Prime) (hr : (p + 2).Prime)
    (hp : 2 < p) (hD : D * (D + 2) ^ 2 ≤ (p * (p + 2)) ^ 2)
    (h : OddRecordsThrough p) : OddRecordsThrough D :=
  extendBound h hp le_rfl hl hr hD

set_option maxRecDepth 35000 in
set_option maxHeartbeats 8000000 in
/-- Chain the certificates by reaching the start of each successive pair. -/
private theorem oddRecordsThroughLastStart : OddRecordsThrough twinForTenPow9424 := by
  refine extendAtStart primeTwinForTenPow8045 primeTwinPlusTwoForTenPow8045
    (by decide +kernel) (by decide +kernel) ?_
  refine extendAtStart primeTwinForTenPow6575 primeTwinPlusTwoForTenPow6575
    (by decide +kernel) (by decide +kernel) ?_
  refine extendAtStart primeTwinForTenPow6161 primeTwinPlusTwoForTenPow6161
    (by decide +kernel) (by decide +kernel) ?_
  refine extendAtStart primeTwinForTenPow5372 primeTwinPlusTwoForTenPow5372
    (by decide +kernel) (by decide +kernel) ?_
  refine extendAtStart primeTwinForTenPow4517 primeTwinPlusTwoForTenPow4517
    (by decide +kernel) (by decide +kernel) ?_
  refine extendAtStart primeTwinForTenPow3425 primeTwinPlusTwoForTenPow3425
    (by decide +kernel) (by decide +kernel) ?_
  refine extendAtStart primeTwinForTenPow2670 primeTwinPlusTwoForTenPow2670
    (by decide +kernel) (by decide +kernel) ?_
  refine extendAtStart primeTwinForTenPow2035 primeTwinPlusTwoForTenPow2035
    (by decide +kernel) (by decide +kernel) ?_
  refine extendAtStart primeTwinForTenPow1900 primeTwinPlusTwoForTenPow1900
    (by decide +kernel) (by decide +kernel) ?_
  refine extendAtStart primeTwinForTenPow1502 primeTwinPlusTwoForTenPow1502
    (by decide +kernel) (by decide +kernel) ?_
  refine extendAtStart primeTwinForTenPow1127 primeTwinPlusTwoForTenPow1127
    (by decide +kernel) (by decide +kernel) ?_
  refine extendAtStart primeTwinForTenPow846 primeTwinPlusTwoForTenPow846
    (by decide +kernel) (by decide +kernel) ?_
  refine extendAtStart primeTwinForTenPow635 primeTwinPlusTwoForTenPow635
    (by decide +kernel) (by decide +kernel) ?_
  refine extendAtStart primeTwinForTenPow477 primeTwinPlusTwoForTenPow477
    (by decide +kernel) (by decide +kernel) ?_
  refine extendAtStart primeTwinForTenPow358 primeTwinPlusTwoForTenPow358
    (by decide +kernel) (by decide +kernel) ?_
  refine extendAtStart primeTwinForTenPow269 primeTwinPlusTwoForTenPow269
    (by decide +kernel) (by decide +kernel) ?_
  refine extendAtStart primeTwinForThreeTimesTenPow202 primeTwinPlusTwoForThreeTimesTenPow202
    (by decide +kernel) (by decide +kernel) ?_
  refine extendAtStart primeTwinForTenPow202 primeTwinPlusTwoForTenPow202
    (by decide +kernel) (by decide +kernel) ?_
  exact extendBound oddRecordsThroughTenPow114 (by decide) (by decide)
    primeTwinForTenPow151 primeTwinPlusTwoForTenPow151 (by decide +kernel)

/-- If `p` starts an earlier twin pair, every prime divisor `d` of either
endpoint of an odd record must satisfy `p*(p+2) < d*(n+2)`. -/
theorem divisorLowerBoundOfOddRecord {p n d : ℕ} (hp : 2 < p) (hpn : p < n)
    (hl : p.Prime) (hr : (p + 2).Prime) (ho : n % 2 = 1)
    (hd : d.Prime) (hdiv : d ∣ n ∨ d ∣ n + 2)
    (hrec : ∀ m, 1 ≤ m → m < n → a m < a n) : p * (p + 2) < d * (n + 2) := by
  have hleft := Nat.minFac_le (show 0 < n by omega)
  have hright := Nat.minFac_le (show 0 < n + 2 by omega)
  have hle : n.minFac * (n + 2).minFac ≤ d * (n + 2) := by
    rcases hdiv with h | h
    · exact Nat.mul_le_mul (Nat.minFac_le_of_dvd hd.two_le h) hright
    · rw [Nat.mul_comm d]
      exact Nat.mul_le_mul (hleft.trans (by omega)) (Nat.minFac_le_of_dvd hd.two_le h)
  have hlt := hrec p (by omega) hpn
  rw [twinScore hp hl hr, Nat.mul_assoc, oddScore ho] at hlt
  omega

/-- If the prime-factor interval is empty of primes, an earlier twin certifies
all records through the right endpoint. This needs no restriction on the
number of prime factors of a composite endpoint. -/
theorem noNonTwinRecordInPrimeFactorWindow {p B n : ℕ} (hp : 2 < p)
    (hl : p.Prime) (hr : (p + 2).Prime)
    (hwindow : ∀ d, p * (p + 2) / (B + 2) < d → d ≤ (B + 2).sqrt → ¬ d.Prime)
    (hpn : p < n) (hnB : n ≤ B) (ho : n % 2 = 1)
    (hrec : ∀ m, 1 ≤ m → m < n → a m < a n) : n.Prime ∧ (n + 2).Prime := by
  have notComposite {x : ℕ} (hx : x = n ∨ x = n + 2) (hc : ¬ x.Prime) : False := by
    have hxB : x ≤ B + 2 := hx.elim (fun h => by omega) (fun h => by omega)
    have hx1 : 1 < x := hx.elim (fun h => by omega) (fun h => by omega)
    have hd := Nat.minFac_prime (show x ≠ 1 by omega)
    have hdvd := Nat.minFac_dvd x
    have hdiv : x.minFac ∣ n ∨ x.minFac ∣ n + 2 :=
      hx.elim (fun h => Or.inl (h ▸ hdvd)) (fun h => Or.inr (h ▸ hdvd))
    have hlt := divisorLowerBoundOfOddRecord hp hpn hl hr ho hd hdiv hrec
    have hlo : p * (p + 2) / (B + 2) < x.minFac := (Nat.div_lt_iff_lt_mul (by omega)).2
      (hlt.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right hnB 2)))
    have hhi := Nat.le_sqrt'.2 ((Nat.minFac_sq_le_self (by omega) hc).trans hxB)
    exact hwindow x.minFac hlo hhi hd
  exact ⟨by_contra (notComposite (Or.inl rfl)), by_contra (notComposite (Or.inr rfl))⟩

/-- Only y-2 through y+2 can be a least factor. They have divisors
2, 13, 2, 3 and 2 respectively. -/
private theorem excludeFive {p y : ℕ} (hy : 16 < y)
    (hquot : p * (p + 2) / ((y + 2) ^ 2 - 2 + 2) + 1 = y - 2)
    (hd : 2 ∣ y - 2 ∧ 13 ∣ y - 2 + 1 ∧ 2 ∣ y - 2 + 2 ∧
      3 ∣ y - 2 + 3 ∧ 2 ∣ y - 2 + 4) :
    let B := (y + 2) ^ 2 - 2
    ∀ d, p * (p + 2) / (B + 2) < d → d ≤ (B + 2).sqrt → ¬ d.Prime := by
  intro B d hlo hhi hprime
  have hs : 2 ≤ (y + 2) ^ 2 := by nlinarith
  have hSqrt : (B + 2).sqrt = y + 2 := by
    rw [show B + 2 = (y + 2) ^ 2 from Nat.sub_add_cancel hs, Nat.sqrt_eq']
  have hlo' : y - 2 ≤ d := hquot ▸ (Nat.succ_le_of_lt hlo)
  rw [hSqrt] at hhi
  have hdiv : 2 ∣ d ∨ 13 ∣ d ∨ 3 ∣ d := by
    rcases hd with ⟨h0, h1, h2, h3, h4⟩
    have hcases : d = y - 2 ∨ d = y - 2 + 1 ∨ d = y - 2 + 2 ∨
        d = y - 2 + 3 ∨ d = y - 2 + 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> tauto
  rcases hdiv with h | h | h
  · have := (hprime.dvd_iff_eq (by decide : 2 ≠ 1)).mp h
    omega
  · have := (hprime.dvd_iff_eq (by decide : 13 ≠ 1)).mp h
    omega
  · have := (hprime.dvd_iff_eq (by decide : 3 ≠ 1)).mp h
    omega

end OMA.A079390Finite

open OMA.A079390Finite in
set_option maxRecDepth 35000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a079390_R1_H2_R2.H1 := by
  intro n hn hnB ho hrec
  by_cases hold : n ≤ twinForTenPow9424
  · exact oddRecordsThroughLastStart n hn hold ho hrec
  let y : ℕ := 240296601979813283495385201787835851838543232662828683551954849895557723353713722071179535240057674734845834401937619750451706693750986438114871279392832606028758742408551623207600866348940578470129661930878535860891687444970687921255307087535359802839573731507738667178165051998442623030298912538048424451570157011476656360608241711102775572027623392605623337219660530624489029687293936874515874084239513294322682037628561402382027160483088273467993507510816155261512366196062986662385033543221020424226944714948221988915851178171333126447773217032005804232412119665460231263944941483795537093757247135612956412660928930133335224571812534164680886027787716699727770639737349712457932613580091059853144360577163837441018504954117676638463655554932315168568500680215427599507245682386890614329582792231878138238310693801263256294406230978690928216974084354941242350684304063266270322373388036999064490224268394980527457784543076531625133885925029082807232032738274856702179617799780104008900534766553073469375167305275195890925840834996949173742655519994200043845930619543765546628166381003060663483968852927558841608391660001538049239866515973491437484013462581436033039401949474428319145467253462952100786820426513305138736751510319804027702685490837000909111317128583631463026588910292045212401211216553229100017544045436433332521042741724285423830314891212798487850360802703760122782765605721785041475707202196784299575888899542047907953121782676248213914655175134530667410815568217026165777956074519065514588286027878329870015682825892841730535543490216820140761921009956426055844142451154730404867218538240954081637443654073567777460780033337378922541714000019275312295246126915407840943844396363468473421971630009199794870512345969730272016850031048023877911025594231691660229838618520421811620830087591660825592582967854331309733446074167762651446869004655306039648027240188181276126183315946454791600063762429075994931047463170837951736826154436384640065529687750458059506555992574316171622233658718436226850681678656119118508317495893154835909520270048590303445036105285603787293461826372143836525886902093718602684599895026443891054207437399430770171410716374806686126967776552501582127271873271508780248075147859019277556856922589039020476063581044056609435006073096678923262462061466833128470603635615413585548559623882546169820977588357693153467954579789295156841829027541366205019395098198296427088891396668083743286741029789736908315837830695711871295839817864326584268387554128830948855287213749009295810557994678963354196619196275067521577740019688353331461174691727063664624633516169490232139743133445205373610862118035814919669703092771115752276732249148461704081700586967368324820198157643556732676531292684350326798160516531992544141631851709695986440325011092664501621290531512189270513479301354201834939216782548809227678427949710514999997468857914858913667349047752368999658416762709597765257275685814862607409897258692124841579049497704202020008225014751093225925248964566993006420482717355083590257766014149376099987646183927691186614720102288309263203009562250604752238750232920873651657665178535587065842687157987641845587042570500583986159000918416667050994937785119561893759237149921755615787823923573999970360364318362790530482926081817253512851795508747705736085687967412527226472818305007068878438230846834509982426044488934974495090087302080692842357409422118151133211947507998197004293414597175040180424815908875896473686264403948536112597920153909638422081005415776660967457416764707251835793670632253757541175942467656617122789790396921118269420392987123620987514786324623553700857117909525883367037214105964613706185399974164366974978916540526400282263844739069254501951964741785815192751381353089165184517664143896643763609457878977724910749184546075522436495773267044311136184797266301588216793407631035013050200722155225534703493324606202725633603279981258388396097703693911224058202037123856867927022938240492257800727325130093349933326246194337548108001852804673226925516524738428097586294924771976211556011125640774035153934150347882995346942267531636376649192846787508890289599800919344211731620276592290580306522802153475798286888641464247901792010812585216899891393863341025322736578967835966088235976623105886810704955400952712036202086987482346673128059882504890727183701908314344853220020080464611603173834334002662501368759359328389733611022954858289443983365173243334602557224093878393288703441074844684059559495009053773422227227958108328702526526098945419928325164428377433237180201353536817536118463168146634047009402627666648591910401631903155023052296699844196326752407467701708820693268379286241075493768502887939107324984991019182348166700983203630188580
  let B := (y + 2) ^ 2 - 2
  have hy : Nat.nthRoot 3 ((40883037 * 2 ^ 23456 - 1) * (40883037 * 2 ^ 23456 + 1)) = y := by
    have h1 : y ^ 3 ≤ (40883037 * 2 ^ 23456 - 1) * (40883037 * 2 ^ 23456 + 1) := by decide +kernel
    have h2 : (40883037 * 2 ^ 23456 - 1) * (40883037 * 2 ^ 23456 + 1) < (y + 1) ^ 3 := by decide +kernel
    exact Nat.nthRoot_eq_of_le_of_lt h1 h2
  rw [hy] at hnB
  exact noNonTwinRecordInPrimeFactorWindow (p := twinForTenPow9424) (B := B)
    (by decide +kernel) primeTwinForTenPow9424 primeTwinPlusTwoForTenPow9424
    (excludeFive (y := y) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (lt_of_not_ge hold) hnB ho hrec
