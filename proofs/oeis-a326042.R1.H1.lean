import OMAReductions.R_oeis_a326042_R1
import Mathlib

-- Step oeis-a326042.R1.H1: a(n) = n has no solution with 2 <= n <= 5000.

namespace OMA.A326042H1

open OMA.S_oeis_a326042

/-!
Plan. `A003961` and `A064989` are completely multiplicative on positive integers, and shifting the primes of
`A064989 s` back up gives a divisor of `s` (`shift_dvd`). So a fixed point `a n = n` forces
`A003961 n ∣ sigma 1 (A003961 n)` (`fix_dvd`). For `2 ≤ n ≤ 5000` the kernel computes `A003961 n` (`Tc`, by
smallest divisors and a search for the next prime, both checked at run time by the trial-division test `pb`)
and the divisor sum (`sig`, pairing `d` with `n / d`), and finds that the division never comes out even.
-/

theorem T_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : A003961 (x * y) = A003961 x * A003961 y := by
  unfold A003961
  rw [Nat.factorization_mul hx hy]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem A_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : A064989 (x * y) = A064989 x * A064989 y := by
  unfold A064989
  rw [Nat.factorization_mul hx hy]
  refine Finsupp.prod_add_index' (fun p => ?_) (fun p e1 e2 => ?_)
  · split_ifs <;> simp
  · split_ifs <;> simp [pow_add]

theorem T_one : A003961 1 = 1 := by simp [A003961]

theorem A_one : A064989 1 = 1 := by simp [A064989]

theorem T_prime {p : ℕ} (hp : p.Prime) :
    A003961 p = Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) := by
  unfold A003961
  rw [Nat.Prime.factorization hp, Finsupp.prod_single_index
    (h := fun p e => Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ^ e) (pow_zero _), pow_one]

theorem A_prime {p : ℕ} (hp : p.Prime) :
    A064989 p = if p = 2 then 1 else Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1) := by
  unfold A064989
  rw [Nat.Prime.factorization hp, Finsupp.prod_single_index
    (h := fun p e => if p = 2 then 1 else Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1) ^ e) (by simp), pow_one]

theorem T_ne_zero (n : ℕ) : A003961 n ≠ 0 := by
  unfold A003961
  rw [Finsupp.prod_ne_zero_iff]
  intro p _
  exact pow_ne_zero _ (Nat.prime_nth_prime _).ne_zero

theorem shift_dvd (s : ℕ) : s ≠ 0 → A064989 s ≠ 0 ∧ A003961 (A064989 s) ∣ s := by
  refine Nat.recOnMul ?_ ?_ ?_ ?_ s
  · intro h; exact absurd rfl h
  · intro _; rw [A_one, T_one]; exact ⟨one_ne_zero, dvd_rfl⟩
  · intro p hp _
    rw [A_prime hp]
    by_cases h2 : p = 2
    · rw [if_pos h2, T_one]; exact ⟨one_ne_zero, one_dvd _⟩
    · rw [if_neg h2]
      have hr : (Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)).Prime := Nat.prime_nth_prime _
      refine ⟨hr.ne_zero, ?_⟩
      have hc : 0 < Nat.count Nat.Prime p := by
        have h3 : Nat.count Nat.Prime (2 + 1) = Nat.count Nat.Prime 2 + 1 := by
          rw [Nat.count_succ, if_pos Nat.prime_two]
        have hm := Nat.count_monotone Nat.Prime (show 2 + 1 ≤ p by have := hp.two_le; omega)
        omega
      rw [T_prime hr, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime, Nat.sub_add_cancel hc,
        Nat.nth_count hp]
  · intro x y ihx ihy hxy
    have hx : x ≠ 0 := fun h => hxy (by rw [h, Nat.zero_mul])
    have hy : y ≠ 0 := fun h => hxy (by rw [h, Nat.mul_zero])
    obtain ⟨hx1, hx2⟩ := ihx hx
    obtain ⟨hy1, hy2⟩ := ihy hy
    rw [A_mul hx hy, T_mul hx1 hy1]
    exact ⟨Nat.mul_ne_zero hx1 hy1, Nat.mul_dvd_mul hx2 hy2⟩

theorem fix_dvd {n : ℕ} (h : a n = n) :
    A003961 n ∣ ArithmeticFunction.sigma 1 (A003961 n) := by
  by_cases hs : ArithmeticFunction.sigma 1 (A003961 n) = 0
  · rw [hs]; exact dvd_zero _
  · have h1 := (shift_dvd _ hs).2
    unfold a at h
    rwa [h] at h1

theorem nth_succ_count {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p + 1 ≤ q)
    (hno : ∀ j, p + 1 ≤ j → j < q → ¬ j.Prime) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q := by
  have h1 : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime p + 1 := by
    rw [Nat.count_succ, if_pos hp]
  have h2 : ∀ d, p + 1 + d ≤ q → Nat.count Nat.Prime (p + 1 + d) = Nat.count Nat.Prime (p + 1) := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro h
      rw [← Nat.add_assoc, Nat.count_succ, if_neg (hno _ (by omega) (by omega)), Nat.add_zero,
        ih (by omega)]
  have h3 := h2 (q - (p + 1)) (by omega)
  rw [Nat.add_sub_cancel' hpq] at h3
  rw [← h1, ← h3, Nat.nth_count hq]

/-- Trial division up to 71; decides primality below `72 * 72`. -/
def pb (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 72).all fun m => decide (m < 2) || decide (p < m * m) || decide (p % m ≠ 0)

theorem pb_iff (p : ℕ) (hp : p < 5184) : pb p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  unfold pb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms hd => ?_⟩
    have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
    have hm72 : m < 72 := by nlinarith
    rcases h m hm72 with (h | h) | h
    · omega
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m _ => ?_⟩
    by_cases h1 : m < 2
    · exact Or.inl (Or.inl h1)
    · by_cases h3 : p < m * m
      · exact Or.inl (Or.inr h3)
      · exact Or.inr fun hmod =>
          h m (by omega) (Nat.le_sqrt.mpr (by omega)) (Nat.dvd_of_mod_eq_zero hmod)

/-- Search upward from `m` for a number passing `pb`. -/
def nxs : ℕ → ℕ → ℕ
  | 0, m => m
  | f + 1, m => if pb m = true then m else nxs f (m + 1)

theorem nxs_spec : ∀ f m, (nxs f m).Prime → nxs f m < 5184 →
    m ≤ nxs f m ∧ ∀ j, m ≤ j → j < nxs f m → ¬ j.Prime := by
  intro f
  induction f with
  | zero => intro m _ _; unfold nxs; exact ⟨le_rfl, fun j h1 h2 => by omega⟩
  | succ f ih =>
    intro m hpr hlt
    unfold nxs at hpr hlt ⊢
    by_cases hb : pb m = true
    · rw [if_pos hb]; exact ⟨le_rfl, fun j h1 h2 => by omega⟩
    · rw [if_neg hb] at hpr hlt ⊢
      obtain ⟨h1, h2⟩ := ih (m + 1) hpr hlt
      refine ⟨by omega, fun j hj1 hj2 => ?_⟩
      by_cases hjm : j = m
      · rw [hjm]; exact fun hpm => hb ((pb_iff m (by omega)).mpr hpm)
      · exact h2 j (by omega) hj2

/-- Smallest divisor from `d` on (the number itself once `d * d` passes it). -/
def sdx : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => n
  | f + 1, d, n => if n % d = 0 then d else if n < d * d then n else sdx f (d + 1) n

def sd (n : ℕ) : ℕ := sdx 72 2 n

/-- Run-time validation of the two searches at `n`. -/
def good (n : ℕ) : Bool :=
  decide (n ≤ 1) || (pb (sd n) && decide (n % sd n = 0) && pb (nxs 40 (sd n + 1)) &&
    decide (nxs 40 (sd n + 1) < 5184) && decide (sd n < 5184))

/-- `A003961 n`, computed with fuel. -/
def Tc : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, n => if n ≤ 1 then 1 else nxs 40 (sd n + 1) * Tc f (n / sd n)

theorem Tc_eq : ∀ f n, n ≤ f → 1 ≤ n → (∀ m, 1 ≤ m → m ≤ n → good m = true) →
    Tc f n = A003961 n := by
  intro f
  induction f with
  | zero => intro n h1 h2 _; omega
  | succ f ih =>
    intro n hnf hn hg
    unfold Tc
    by_cases h1 : n ≤ 1
    · rw [if_pos h1]
      have : n = 1 := by omega
      rw [this, T_one]
    · rw [if_neg h1]
      have hgn := hg n hn le_rfl
      unfold good at hgn
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hgn
      rcases hgn with hgn | ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩
      · exact absurd hgn h1
      · have hp : (sd n).Prime := (pb_iff _ g5).mp g1
        have hq : (nxs 40 (sd n + 1)).Prime := (pb_iff _ g4).mp g3
        obtain ⟨s1, s2⟩ := nxs_spec 40 (sd n + 1) hq g4
        have hdvd : sd n ∣ n := Nat.dvd_of_mod_eq_zero g2
        have hmul : sd n * (n / sd n) = n := Nat.mul_div_cancel' hdvd
        have hp2 := hp.two_le
        have hk1 : 1 ≤ n / sd n := by
          rcases Nat.eq_zero_or_pos (n / sd n) with h0 | h0
          · rw [h0, Nat.mul_zero] at hmul; omega
          · exact h0
        have hk2 : n / sd n < n := by nlinarith
        have hih := ih (n / sd n) (by omega) hk1 (fun m hm1 hm2 => hg m hm1 (by omega))
        rw [hih, ← nth_succ_count hp hq s1 s2, ← T_prime hp, ← T_mul hp.ne_zero (by omega), hmul]

def g (n d : ℕ) : ℕ := if d * d = n then d else if d * d < n then d + n / d else 0

def sig (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sig n k + (if n % (k + 1) = 0 then g n (k + 1) else 0)

theorem sig_eq (n k : ℕ) : sig n k = ∑ d ∈ Finset.Icc 1 k, if d ∣ n then g n d else 0 := by
  induction k with
  | zero => simp [sig]
  | succ k ih =>
    rw [sig, ih, Finset.sum_Icc_succ_top (by omega)]
    simp only [Nat.dvd_iff_mod_eq_zero]

theorem g_split (n d : ℕ) (hd : d ∈ n.divisors) :
    g n d = (if d * d ≤ n then d else 0) + (if n < (n / d) * (n / d) then n / d else 0) := by
  have hn : n ≠ 0 := (Nat.mem_divisors.mp hd).2
  obtain ⟨e, rfl⟩ := (Nat.mem_divisors.mp hd).1
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  unfold g
  have f1 : d * d = d * e ↔ d = e := ⟨fun h => Nat.eq_of_mul_eq_mul_left hd0 h, fun h => by rw [h]⟩
  have f2 : d * d < d * e ↔ d < e :=
    ⟨fun h => by by_contra hc; have hc := Nat.le_of_not_lt hc; nlinarith, fun h => by nlinarith⟩
  have f3 : d * d ≤ d * e ↔ d ≤ e :=
    ⟨fun h => by by_contra hc; have hc := Nat.lt_of_not_le hc; nlinarith, fun h => by nlinarith⟩
  have f4 : d * e < e * e ↔ d < e :=
    ⟨fun h => by by_contra hc; have hc := Nat.le_of_not_lt hc; nlinarith, fun h => by nlinarith⟩
  simp only [Nat.mul_div_cancel_left e hd0, f1, f2, f3, f4]
  split_ifs <;> omega

theorem sum_g (n : ℕ) : ∑ d ∈ n.divisors, g n d = ∑ d ∈ n.divisors, d := by
  have h2 := Nat.sum_div_divisors n (fun x => if n < x * x then x else 0)
  beta_reduce at h2
  rw [Finset.sum_congr rfl (g_split n), Finset.sum_add_distrib, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> omega

theorem sigma_eq_sig (n k : ℕ) (hn : 0 < n) (hk : n ≤ k * k) :
    ArithmeticFunction.sigma 1 n = sig n k := by
  rw [ArithmeticFunction.sigma_one_apply, ← sum_g, sig_eq, ← Finset.sum_filter]
  symm
  apply Finset.sum_subset
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    exact Nat.mem_divisors.mpr ⟨hd.2, by omega⟩
  · intro d hd hnd
    have hdn := (Nat.mem_divisors.mp hd).1
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hkd : k < d := by
      by_contra hc
      exact hnd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, by omega⟩, hdn⟩)
    have hlt : n < d * d := by nlinarith
    unfold g
    rw [if_neg (by omega), if_neg (by omega)]

/-- The divisor-sum bound: the least of 100, 320, 1000 whose square reaches `t`. -/
def kb (t : ℕ) : ℕ := if t ≤ 10000 then 100 else if t ≤ 102400 then 320 else 1000

def chk (n : ℕ) : Bool :=
  good n && decide (Tc n n ≤ 1000000) && decide (sig (Tc n n) (kb (Tc n n)) % Tc n n ≠ 0)

def allok (lo len : ℕ) : Bool := (List.range len).all fun i => chk (lo + i)

theorem blk (lo len : ℕ) (h : allok lo len = true) (n : ℕ) (h1 : lo ≤ n) (h2 : n < lo + len) :
    chk n = true := by
  have h3 := List.all_eq_true.mp h (n - lo) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_cancel' h1] at h3

def c0 : PLift (allok 2 50 = true) := ⟨by decide +kernel⟩
def c1 : PLift (allok 52 50 = true) := ⟨by decide +kernel⟩
def c2 : PLift (allok 102 50 = true) := ⟨by decide +kernel⟩
def c3 : PLift (allok 152 50 = true) := ⟨by decide +kernel⟩
def c4 : PLift (allok 202 50 = true) := ⟨by decide +kernel⟩
def c5 : PLift (allok 252 50 = true) := ⟨by decide +kernel⟩
def c6 : PLift (allok 302 50 = true) := ⟨by decide +kernel⟩
def c7 : PLift (allok 352 50 = true) := ⟨by decide +kernel⟩
def c8 : PLift (allok 402 50 = true) := ⟨by decide +kernel⟩
def c9 : PLift (allok 452 50 = true) := ⟨by decide +kernel⟩
def c10 : PLift (allok 502 50 = true) := ⟨by decide +kernel⟩
def c11 : PLift (allok 552 50 = true) := ⟨by decide +kernel⟩
def c12 : PLift (allok 602 50 = true) := ⟨by decide +kernel⟩
def c13 : PLift (allok 652 50 = true) := ⟨by decide +kernel⟩
def c14 : PLift (allok 702 50 = true) := ⟨by decide +kernel⟩
def c15 : PLift (allok 752 50 = true) := ⟨by decide +kernel⟩
def c16 : PLift (allok 802 50 = true) := ⟨by decide +kernel⟩
def c17 : PLift (allok 852 50 = true) := ⟨by decide +kernel⟩
def c18 : PLift (allok 902 50 = true) := ⟨by decide +kernel⟩
def c19 : PLift (allok 952 50 = true) := ⟨by decide +kernel⟩
def c20 : PLift (allok 1002 50 = true) := ⟨by decide +kernel⟩
def c21 : PLift (allok 1052 50 = true) := ⟨by decide +kernel⟩
def c22 : PLift (allok 1102 50 = true) := ⟨by decide +kernel⟩
def c23 : PLift (allok 1152 50 = true) := ⟨by decide +kernel⟩
def c24 : PLift (allok 1202 50 = true) := ⟨by decide +kernel⟩
def c25 : PLift (allok 1252 50 = true) := ⟨by decide +kernel⟩
def c26 : PLift (allok 1302 50 = true) := ⟨by decide +kernel⟩
def c27 : PLift (allok 1352 50 = true) := ⟨by decide +kernel⟩
def c28 : PLift (allok 1402 50 = true) := ⟨by decide +kernel⟩
def c29 : PLift (allok 1452 50 = true) := ⟨by decide +kernel⟩
def c30 : PLift (allok 1502 50 = true) := ⟨by decide +kernel⟩
def c31 : PLift (allok 1552 50 = true) := ⟨by decide +kernel⟩
def c32 : PLift (allok 1602 50 = true) := ⟨by decide +kernel⟩
def c33 : PLift (allok 1652 50 = true) := ⟨by decide +kernel⟩
def c34 : PLift (allok 1702 50 = true) := ⟨by decide +kernel⟩
def c35 : PLift (allok 1752 50 = true) := ⟨by decide +kernel⟩
def c36 : PLift (allok 1802 50 = true) := ⟨by decide +kernel⟩
def c37 : PLift (allok 1852 50 = true) := ⟨by decide +kernel⟩
def c38 : PLift (allok 1902 50 = true) := ⟨by decide +kernel⟩
def c39 : PLift (allok 1952 50 = true) := ⟨by decide +kernel⟩
def c40 : PLift (allok 2002 50 = true) := ⟨by decide +kernel⟩
def c41 : PLift (allok 2052 50 = true) := ⟨by decide +kernel⟩
def c42 : PLift (allok 2102 50 = true) := ⟨by decide +kernel⟩
def c43 : PLift (allok 2152 50 = true) := ⟨by decide +kernel⟩
def c44 : PLift (allok 2202 50 = true) := ⟨by decide +kernel⟩
def c45 : PLift (allok 2252 50 = true) := ⟨by decide +kernel⟩
def c46 : PLift (allok 2302 50 = true) := ⟨by decide +kernel⟩
def c47 : PLift (allok 2352 50 = true) := ⟨by decide +kernel⟩
def c48 : PLift (allok 2402 50 = true) := ⟨by decide +kernel⟩
def c49 : PLift (allok 2452 50 = true) := ⟨by decide +kernel⟩
def c50 : PLift (allok 2502 50 = true) := ⟨by decide +kernel⟩
def c51 : PLift (allok 2552 50 = true) := ⟨by decide +kernel⟩
def c52 : PLift (allok 2602 50 = true) := ⟨by decide +kernel⟩
def c53 : PLift (allok 2652 50 = true) := ⟨by decide +kernel⟩
def c54 : PLift (allok 2702 50 = true) := ⟨by decide +kernel⟩
def c55 : PLift (allok 2752 50 = true) := ⟨by decide +kernel⟩
def c56 : PLift (allok 2802 50 = true) := ⟨by decide +kernel⟩
def c57 : PLift (allok 2852 50 = true) := ⟨by decide +kernel⟩
def c58 : PLift (allok 2902 50 = true) := ⟨by decide +kernel⟩
def c59 : PLift (allok 2952 50 = true) := ⟨by decide +kernel⟩
def c60 : PLift (allok 3002 50 = true) := ⟨by decide +kernel⟩
def c61 : PLift (allok 3052 50 = true) := ⟨by decide +kernel⟩
def c62 : PLift (allok 3102 50 = true) := ⟨by decide +kernel⟩
def c63 : PLift (allok 3152 50 = true) := ⟨by decide +kernel⟩
def c64 : PLift (allok 3202 50 = true) := ⟨by decide +kernel⟩
def c65 : PLift (allok 3252 50 = true) := ⟨by decide +kernel⟩
def c66 : PLift (allok 3302 50 = true) := ⟨by decide +kernel⟩
def c67 : PLift (allok 3352 50 = true) := ⟨by decide +kernel⟩
def c68 : PLift (allok 3402 50 = true) := ⟨by decide +kernel⟩
def c69 : PLift (allok 3452 50 = true) := ⟨by decide +kernel⟩
def c70 : PLift (allok 3502 50 = true) := ⟨by decide +kernel⟩
def c71 : PLift (allok 3552 50 = true) := ⟨by decide +kernel⟩
def c72 : PLift (allok 3602 50 = true) := ⟨by decide +kernel⟩
def c73 : PLift (allok 3652 50 = true) := ⟨by decide +kernel⟩
def c74 : PLift (allok 3702 50 = true) := ⟨by decide +kernel⟩
def c75 : PLift (allok 3752 50 = true) := ⟨by decide +kernel⟩
def c76 : PLift (allok 3802 50 = true) := ⟨by decide +kernel⟩
def c77 : PLift (allok 3852 50 = true) := ⟨by decide +kernel⟩
def c78 : PLift (allok 3902 50 = true) := ⟨by decide +kernel⟩
def c79 : PLift (allok 3952 50 = true) := ⟨by decide +kernel⟩
def c80 : PLift (allok 4002 50 = true) := ⟨by decide +kernel⟩
def c81 : PLift (allok 4052 50 = true) := ⟨by decide +kernel⟩
def c82 : PLift (allok 4102 50 = true) := ⟨by decide +kernel⟩
def c83 : PLift (allok 4152 50 = true) := ⟨by decide +kernel⟩
def c84 : PLift (allok 4202 50 = true) := ⟨by decide +kernel⟩
def c85 : PLift (allok 4252 50 = true) := ⟨by decide +kernel⟩
def c86 : PLift (allok 4302 50 = true) := ⟨by decide +kernel⟩
def c87 : PLift (allok 4352 50 = true) := ⟨by decide +kernel⟩
def c88 : PLift (allok 4402 50 = true) := ⟨by decide +kernel⟩
def c89 : PLift (allok 4452 50 = true) := ⟨by decide +kernel⟩
def c90 : PLift (allok 4502 50 = true) := ⟨by decide +kernel⟩
def c91 : PLift (allok 4552 50 = true) := ⟨by decide +kernel⟩
def c92 : PLift (allok 4602 50 = true) := ⟨by decide +kernel⟩
def c93 : PLift (allok 4652 50 = true) := ⟨by decide +kernel⟩
def c94 : PLift (allok 4702 50 = true) := ⟨by decide +kernel⟩
def c95 : PLift (allok 4752 50 = true) := ⟨by decide +kernel⟩
def c96 : PLift (allok 4802 50 = true) := ⟨by decide +kernel⟩
def c97 : PLift (allok 4852 50 = true) := ⟨by decide +kernel⟩
def c98 : PLift (allok 4902 50 = true) := ⟨by decide +kernel⟩
def c99 : PLift (allok 4952 50 = true) := ⟨by decide +kernel⟩

theorem grp0 (m : ℕ) (h1 : 2 ≤ m) (h2 : m < 502) : chk m = true := by
  have hc : (2 ≤ m ∧ m < 52) ∨ (52 ≤ m ∧ m < 102) ∨ (102 ≤ m ∧ m < 152) ∨ (152 ≤ m ∧ m < 202) ∨ (202 ≤ m ∧ m < 252) ∨ (252 ≤ m ∧ m < 302) ∨ (302 ≤ m ∧ m < 352) ∨ (352 ≤ m ∧ m < 402) ∨ (402 ≤ m ∧ m < 452) ∨ (452 ≤ m ∧ m < 502) := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h
  · exact blk 2 50 c0.down m (by omega) (by omega)
  · exact blk 52 50 c1.down m (by omega) (by omega)
  · exact blk 102 50 c2.down m (by omega) (by omega)
  · exact blk 152 50 c3.down m (by omega) (by omega)
  · exact blk 202 50 c4.down m (by omega) (by omega)
  · exact blk 252 50 c5.down m (by omega) (by omega)
  · exact blk 302 50 c6.down m (by omega) (by omega)
  · exact blk 352 50 c7.down m (by omega) (by omega)
  · exact blk 402 50 c8.down m (by omega) (by omega)
  · exact blk 452 50 c9.down m (by omega) (by omega)

theorem grp1 (m : ℕ) (h1 : 502 ≤ m) (h2 : m < 1002) : chk m = true := by
  have hc : (502 ≤ m ∧ m < 552) ∨ (552 ≤ m ∧ m < 602) ∨ (602 ≤ m ∧ m < 652) ∨ (652 ≤ m ∧ m < 702) ∨ (702 ≤ m ∧ m < 752) ∨ (752 ≤ m ∧ m < 802) ∨ (802 ≤ m ∧ m < 852) ∨ (852 ≤ m ∧ m < 902) ∨ (902 ≤ m ∧ m < 952) ∨ (952 ≤ m ∧ m < 1002) := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h
  · exact blk 502 50 c10.down m (by omega) (by omega)
  · exact blk 552 50 c11.down m (by omega) (by omega)
  · exact blk 602 50 c12.down m (by omega) (by omega)
  · exact blk 652 50 c13.down m (by omega) (by omega)
  · exact blk 702 50 c14.down m (by omega) (by omega)
  · exact blk 752 50 c15.down m (by omega) (by omega)
  · exact blk 802 50 c16.down m (by omega) (by omega)
  · exact blk 852 50 c17.down m (by omega) (by omega)
  · exact blk 902 50 c18.down m (by omega) (by omega)
  · exact blk 952 50 c19.down m (by omega) (by omega)

theorem grp2 (m : ℕ) (h1 : 1002 ≤ m) (h2 : m < 1502) : chk m = true := by
  have hc : (1002 ≤ m ∧ m < 1052) ∨ (1052 ≤ m ∧ m < 1102) ∨ (1102 ≤ m ∧ m < 1152) ∨ (1152 ≤ m ∧ m < 1202) ∨ (1202 ≤ m ∧ m < 1252) ∨ (1252 ≤ m ∧ m < 1302) ∨ (1302 ≤ m ∧ m < 1352) ∨ (1352 ≤ m ∧ m < 1402) ∨ (1402 ≤ m ∧ m < 1452) ∨ (1452 ≤ m ∧ m < 1502) := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h
  · exact blk 1002 50 c20.down m (by omega) (by omega)
  · exact blk 1052 50 c21.down m (by omega) (by omega)
  · exact blk 1102 50 c22.down m (by omega) (by omega)
  · exact blk 1152 50 c23.down m (by omega) (by omega)
  · exact blk 1202 50 c24.down m (by omega) (by omega)
  · exact blk 1252 50 c25.down m (by omega) (by omega)
  · exact blk 1302 50 c26.down m (by omega) (by omega)
  · exact blk 1352 50 c27.down m (by omega) (by omega)
  · exact blk 1402 50 c28.down m (by omega) (by omega)
  · exact blk 1452 50 c29.down m (by omega) (by omega)

theorem grp3 (m : ℕ) (h1 : 1502 ≤ m) (h2 : m < 2002) : chk m = true := by
  have hc : (1502 ≤ m ∧ m < 1552) ∨ (1552 ≤ m ∧ m < 1602) ∨ (1602 ≤ m ∧ m < 1652) ∨ (1652 ≤ m ∧ m < 1702) ∨ (1702 ≤ m ∧ m < 1752) ∨ (1752 ≤ m ∧ m < 1802) ∨ (1802 ≤ m ∧ m < 1852) ∨ (1852 ≤ m ∧ m < 1902) ∨ (1902 ≤ m ∧ m < 1952) ∨ (1952 ≤ m ∧ m < 2002) := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h
  · exact blk 1502 50 c30.down m (by omega) (by omega)
  · exact blk 1552 50 c31.down m (by omega) (by omega)
  · exact blk 1602 50 c32.down m (by omega) (by omega)
  · exact blk 1652 50 c33.down m (by omega) (by omega)
  · exact blk 1702 50 c34.down m (by omega) (by omega)
  · exact blk 1752 50 c35.down m (by omega) (by omega)
  · exact blk 1802 50 c36.down m (by omega) (by omega)
  · exact blk 1852 50 c37.down m (by omega) (by omega)
  · exact blk 1902 50 c38.down m (by omega) (by omega)
  · exact blk 1952 50 c39.down m (by omega) (by omega)

theorem grp4 (m : ℕ) (h1 : 2002 ≤ m) (h2 : m < 2502) : chk m = true := by
  have hc : (2002 ≤ m ∧ m < 2052) ∨ (2052 ≤ m ∧ m < 2102) ∨ (2102 ≤ m ∧ m < 2152) ∨ (2152 ≤ m ∧ m < 2202) ∨ (2202 ≤ m ∧ m < 2252) ∨ (2252 ≤ m ∧ m < 2302) ∨ (2302 ≤ m ∧ m < 2352) ∨ (2352 ≤ m ∧ m < 2402) ∨ (2402 ≤ m ∧ m < 2452) ∨ (2452 ≤ m ∧ m < 2502) := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h
  · exact blk 2002 50 c40.down m (by omega) (by omega)
  · exact blk 2052 50 c41.down m (by omega) (by omega)
  · exact blk 2102 50 c42.down m (by omega) (by omega)
  · exact blk 2152 50 c43.down m (by omega) (by omega)
  · exact blk 2202 50 c44.down m (by omega) (by omega)
  · exact blk 2252 50 c45.down m (by omega) (by omega)
  · exact blk 2302 50 c46.down m (by omega) (by omega)
  · exact blk 2352 50 c47.down m (by omega) (by omega)
  · exact blk 2402 50 c48.down m (by omega) (by omega)
  · exact blk 2452 50 c49.down m (by omega) (by omega)

theorem grp5 (m : ℕ) (h1 : 2502 ≤ m) (h2 : m < 3002) : chk m = true := by
  have hc : (2502 ≤ m ∧ m < 2552) ∨ (2552 ≤ m ∧ m < 2602) ∨ (2602 ≤ m ∧ m < 2652) ∨ (2652 ≤ m ∧ m < 2702) ∨ (2702 ≤ m ∧ m < 2752) ∨ (2752 ≤ m ∧ m < 2802) ∨ (2802 ≤ m ∧ m < 2852) ∨ (2852 ≤ m ∧ m < 2902) ∨ (2902 ≤ m ∧ m < 2952) ∨ (2952 ≤ m ∧ m < 3002) := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h
  · exact blk 2502 50 c50.down m (by omega) (by omega)
  · exact blk 2552 50 c51.down m (by omega) (by omega)
  · exact blk 2602 50 c52.down m (by omega) (by omega)
  · exact blk 2652 50 c53.down m (by omega) (by omega)
  · exact blk 2702 50 c54.down m (by omega) (by omega)
  · exact blk 2752 50 c55.down m (by omega) (by omega)
  · exact blk 2802 50 c56.down m (by omega) (by omega)
  · exact blk 2852 50 c57.down m (by omega) (by omega)
  · exact blk 2902 50 c58.down m (by omega) (by omega)
  · exact blk 2952 50 c59.down m (by omega) (by omega)

theorem grp6 (m : ℕ) (h1 : 3002 ≤ m) (h2 : m < 3502) : chk m = true := by
  have hc : (3002 ≤ m ∧ m < 3052) ∨ (3052 ≤ m ∧ m < 3102) ∨ (3102 ≤ m ∧ m < 3152) ∨ (3152 ≤ m ∧ m < 3202) ∨ (3202 ≤ m ∧ m < 3252) ∨ (3252 ≤ m ∧ m < 3302) ∨ (3302 ≤ m ∧ m < 3352) ∨ (3352 ≤ m ∧ m < 3402) ∨ (3402 ≤ m ∧ m < 3452) ∨ (3452 ≤ m ∧ m < 3502) := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h
  · exact blk 3002 50 c60.down m (by omega) (by omega)
  · exact blk 3052 50 c61.down m (by omega) (by omega)
  · exact blk 3102 50 c62.down m (by omega) (by omega)
  · exact blk 3152 50 c63.down m (by omega) (by omega)
  · exact blk 3202 50 c64.down m (by omega) (by omega)
  · exact blk 3252 50 c65.down m (by omega) (by omega)
  · exact blk 3302 50 c66.down m (by omega) (by omega)
  · exact blk 3352 50 c67.down m (by omega) (by omega)
  · exact blk 3402 50 c68.down m (by omega) (by omega)
  · exact blk 3452 50 c69.down m (by omega) (by omega)

theorem grp7 (m : ℕ) (h1 : 3502 ≤ m) (h2 : m < 4002) : chk m = true := by
  have hc : (3502 ≤ m ∧ m < 3552) ∨ (3552 ≤ m ∧ m < 3602) ∨ (3602 ≤ m ∧ m < 3652) ∨ (3652 ≤ m ∧ m < 3702) ∨ (3702 ≤ m ∧ m < 3752) ∨ (3752 ≤ m ∧ m < 3802) ∨ (3802 ≤ m ∧ m < 3852) ∨ (3852 ≤ m ∧ m < 3902) ∨ (3902 ≤ m ∧ m < 3952) ∨ (3952 ≤ m ∧ m < 4002) := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h
  · exact blk 3502 50 c70.down m (by omega) (by omega)
  · exact blk 3552 50 c71.down m (by omega) (by omega)
  · exact blk 3602 50 c72.down m (by omega) (by omega)
  · exact blk 3652 50 c73.down m (by omega) (by omega)
  · exact blk 3702 50 c74.down m (by omega) (by omega)
  · exact blk 3752 50 c75.down m (by omega) (by omega)
  · exact blk 3802 50 c76.down m (by omega) (by omega)
  · exact blk 3852 50 c77.down m (by omega) (by omega)
  · exact blk 3902 50 c78.down m (by omega) (by omega)
  · exact blk 3952 50 c79.down m (by omega) (by omega)

theorem grp8 (m : ℕ) (h1 : 4002 ≤ m) (h2 : m < 4502) : chk m = true := by
  have hc : (4002 ≤ m ∧ m < 4052) ∨ (4052 ≤ m ∧ m < 4102) ∨ (4102 ≤ m ∧ m < 4152) ∨ (4152 ≤ m ∧ m < 4202) ∨ (4202 ≤ m ∧ m < 4252) ∨ (4252 ≤ m ∧ m < 4302) ∨ (4302 ≤ m ∧ m < 4352) ∨ (4352 ≤ m ∧ m < 4402) ∨ (4402 ≤ m ∧ m < 4452) ∨ (4452 ≤ m ∧ m < 4502) := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h
  · exact blk 4002 50 c80.down m (by omega) (by omega)
  · exact blk 4052 50 c81.down m (by omega) (by omega)
  · exact blk 4102 50 c82.down m (by omega) (by omega)
  · exact blk 4152 50 c83.down m (by omega) (by omega)
  · exact blk 4202 50 c84.down m (by omega) (by omega)
  · exact blk 4252 50 c85.down m (by omega) (by omega)
  · exact blk 4302 50 c86.down m (by omega) (by omega)
  · exact blk 4352 50 c87.down m (by omega) (by omega)
  · exact blk 4402 50 c88.down m (by omega) (by omega)
  · exact blk 4452 50 c89.down m (by omega) (by omega)

theorem grp9 (m : ℕ) (h1 : 4502 ≤ m) (h2 : m < 5002) : chk m = true := by
  have hc : (4502 ≤ m ∧ m < 4552) ∨ (4552 ≤ m ∧ m < 4602) ∨ (4602 ≤ m ∧ m < 4652) ∨ (4652 ≤ m ∧ m < 4702) ∨ (4702 ≤ m ∧ m < 4752) ∨ (4752 ≤ m ∧ m < 4802) ∨ (4802 ≤ m ∧ m < 4852) ∨ (4852 ≤ m ∧ m < 4902) ∨ (4902 ≤ m ∧ m < 4952) ∨ (4952 ≤ m ∧ m < 5002) := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h
  · exact blk 4502 50 c90.down m (by omega) (by omega)
  · exact blk 4552 50 c91.down m (by omega) (by omega)
  · exact blk 4602 50 c92.down m (by omega) (by omega)
  · exact blk 4652 50 c93.down m (by omega) (by omega)
  · exact blk 4702 50 c94.down m (by omega) (by omega)
  · exact blk 4752 50 c95.down m (by omega) (by omega)
  · exact blk 4802 50 c96.down m (by omega) (by omega)
  · exact blk 4852 50 c97.down m (by omega) (by omega)
  · exact blk 4902 50 c98.down m (by omega) (by omega)
  · exact blk 4952 50 c99.down m (by omega) (by omega)

theorem all_chk (m : ℕ) (h1 : 2 ≤ m) (h2 : m ≤ 5001) : chk m = true := by
  have hc : (2 ≤ m ∧ m < 502) ∨ (502 ≤ m ∧ m < 1002) ∨ (1002 ≤ m ∧ m < 1502) ∨ (1502 ≤ m ∧ m < 2002) ∨ (2002 ≤ m ∧ m < 2502) ∨ (2502 ≤ m ∧ m < 3002) ∨ (3002 ≤ m ∧ m < 3502) ∨ (3502 ≤ m ∧ m < 4002) ∨ (4002 ≤ m ∧ m < 4502) ∨ (4502 ≤ m ∧ m < 5002) := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h
  · exact grp0 m (by omega) (by omega)
  · exact grp1 m (by omega) (by omega)
  · exact grp2 m (by omega) (by omega)
  · exact grp3 m (by omega) (by omega)
  · exact grp4 m (by omega) (by omega)
  · exact grp5 m (by omega) (by omega)
  · exact grp6 m (by omega) (by omega)
  · exact grp7 m (by omega) (by omega)
  · exact grp8 m (by omega) (by omega)
  · exact grp9 m (by omega) (by omega)

theorem fin : ∀ n : ℕ, 1 ≤ n → n ≤ 5001 → a n = n → n = 1 := by
  intro n h1 h2 hfix
  by_contra hne
  have hgood : ∀ m, 1 ≤ m → m ≤ n → good m = true := by
    intro m hm1 hm2
    by_cases hm : m = 1
    · rw [hm]; decide
    · have := all_chk m (by omega) (by omega)
      unfold chk at this
      simp only [Bool.and_eq_true] at this
      exact this.1.1
  have hc := all_chk n (by omega) h2
  unfold chk at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨-, hle⟩, hmod⟩ := hc
  rw [Tc_eq n n le_rfl h1 hgood] at hle hmod
  have hpos : 0 < A003961 n := Nat.pos_of_ne_zero (T_ne_zero n)
  have hk : A003961 n ≤ kb (A003961 n) * kb (A003961 n) := by
    unfold kb
    split_ifs <;> omega
  have hdvd := fix_dvd hfix
  rw [sigma_eq_sig _ _ hpos hk] at hdvd
  exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

end OMA.A326042H1

theorem OMA.solution : OMA.R_oeis_a326042_R1.H1 :=
  fun n h1 h2 => OMA.A326042H1.fin n h1 (by omega)
