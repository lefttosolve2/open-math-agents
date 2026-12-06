import OMAReductions.R_oeis_a260121_R1

/-!
A260121, finite range. Prime ranks are computed by counting strict
predecessors. If m < q ≤ m², divisibility by small primes is detected
by the gcd with m!. The count is split into blocks for kernel evaluation.
-/

namespace PrimeRank

private theorem gcd_iff {q m : ℕ} (hm : 2 ≤ m) (lo : m < q) (hi : q ≤ m ^ 2) :
    q.gcd (Nat.factorial m) = 1 ↔ q.Prime := by
  constructor
  · intro hc
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < q) hn
    have hl := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    have hq : q.minFac ≤ m := by nlinarith
    have hh := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial (by omega) hq)
    rw [hc] at hh
    have := Nat.dvd_one.mp hh
    omega
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => lo.not_ge (hp.dvd_factorial.mp h))

private def test (q : ℕ) : Bool :=
  if q ≤ 32 then decide q.Prime
  else if q ≤ 1024 then q.gcd (Nat.factorial 32) == 1
  else q.gcd (Nat.factorial 1000) == 1

private theorem test_eq {q : ℕ} (h : q ≤ 1000000) : test q = true ↔ q.Prime := by
  unfold test
  split_ifs with h₁ h₂
  · simp
  · rw [beq_iff_eq]
    exact gcd_iff (by decide) (by omega) h₂
  · rw [beq_iff_eq]
    exact gcd_iff (by decide) (by omega) h

private def block (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => block x i + if test (x + i) then 1 else 0

private theorem block_add (x n : ℕ) (h : x + n ≤ 1000000) :
    Nat.count Nat.Prime (x + n) = Nat.count Nat.Prime x + block x n := by
  induction n with
  | zero => simp [block]
  | succ i ih =>
    rw [← add_assoc, Nat.count_succ, ih (by omega), block, add_assoc]
    simp only [test_eq (by omega : x + i ≤ 1000000)]

private def runs (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => runs x i + block (x + 512 * i) 512

set_option maxRecDepth 4096 in
private theorem runs_add (x n : ℕ) (h : x + 512 * n ≤ 1000000) :
    Nat.count Nat.Prime (x + 512 * n) = Nat.count Nat.Prime x + runs x n := by
  induction n with
  | zero => simp [runs]
  | succ i ih =>
    rw [Nat.mul_succ, ← add_assoc, block_add (x + 512 * i) 512 (by omega), ih (by omega), runs, add_assoc]

private def total (x n : ℕ) :=
  runs x (n / 512) + block (x + 512 * (n / 512)) (n % 512)

private theorem extend {x y a b : ℕ} (hx : Nat.count Nat.Prime x = a)
    (hxy : x ≤ y) (hy : y ≤ 1000000) (hab : a + total x (y - x) = b) :
    Nat.count Nat.Prime y = b := by
  have e : y = (x + 512 * ((y - x) / 512)) + (y - x) % 512 := by omega
  conv_lhs => rw [e]
  rw [block_add _ _ (by omega), runs_add _ _ (by omega), hx, add_assoc]
  exact hab

private theorem rank {q j : ℕ} (h : Nat.count Nat.Prime q = j)
    (hp : q.Prime) : Nat.nth Nat.Prime j = q := by
  rw [← h]
  exact Nat.nth_count hp

private theorem c0 : Nat.count Nat.Prime 0 = 0 := by simp

set_option maxRecDepth 8000 in
private theorem c2 : Nat.count Nat.Prime 2 = 0 :=
  extend c0 (by decide) (by decide) (by decide +kernel)

private theorem p2 : Nat.nth Nat.Prime 0 = 2 :=
  rank c2 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c3 : Nat.count Nat.Prime 3 = 1 :=
  extend c2 (by decide) (by decide) (by decide +kernel)

private theorem p3 : Nat.nth Nat.Prime 1 = 3 :=
  rank c3 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c5 : Nat.count Nat.Prime 5 = 2 :=
  extend c3 (by decide) (by decide) (by decide +kernel)

private theorem p5 : Nat.nth Nat.Prime 2 = 5 :=
  rank c5 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c7 : Nat.count Nat.Prime 7 = 3 :=
  extend c5 (by decide) (by decide) (by decide +kernel)

private theorem p7 : Nat.nth Nat.Prime 3 = 7 :=
  rank c7 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c19 : Nat.count Nat.Prime 19 = 7 :=
  extend c7 (by decide) (by decide) (by decide +kernel)

private theorem p19 : Nat.nth Nat.Prime 7 = 19 :=
  rank c19 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c23 : Nat.count Nat.Prime 23 = 8 :=
  extend c19 (by decide) (by decide) (by decide +kernel)

private theorem p23 : Nat.nth Nat.Prime 8 = 23 :=
  rank c23 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c71 : Nat.count Nat.Prime 71 = 19 :=
  extend c23 (by decide) (by decide) (by decide +kernel)

private theorem p71 : Nat.nth Nat.Prime 19 = 71 :=
  rank c71 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c223 : Nat.count Nat.Prime 223 = 47 :=
  extend c71 (by decide) (by decide) (by decide +kernel)

private theorem p223 : Nat.nth Nat.Prime 47 = 223 :=
  rank c223 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c359 : Nat.count Nat.Prime 359 = 71 :=
  extend c223 (by decide) (by decide) (by decide +kernel)

private theorem p359 : Nat.nth Nat.Prime 71 = 359 :=
  rank c359 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c5039 : Nat.count Nat.Prime 5039 = 674 :=
  extend c359 (by decide) (by decide) (by decide +kernel)

private theorem p5039 : Nat.nth Nat.Prime 674 = 5039 :=
  rank c5039 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c49727 : Nat.count Nat.Prime 49727 = 5105 :=
  extend c5039 (by decide) (by decide) (by decide +kernel)

private theorem p49727 : Nat.nth Nat.Prime 5105 = 49727 :=
  rank c49727 ((test_eq (by decide)).mp (by decide +kernel))

end PrimeRank

open PrimeRank
theorem OMA.solution : OMA.R_oeis_a260121_R1.H1 := by
  intro n lo hi
  interval_cases n
  · refine ⟨1, 1, by decide, by decide, ?_⟩
    change Nat.nth Nat.Prime 0 ^ 2 = Nat.nth Nat.Prime 0 + 2
    rw [p2]
    norm_num
  · refine ⟨1, 2, by decide, by decide, ?_⟩
    change Nat.nth Nat.Prime 1 ^ 2 = Nat.nth Nat.Prime 3 + 2
    rw [p3, p7]
    norm_num
  · refine ⟨1, 3, by decide, by decide, ?_⟩
    change Nat.nth Nat.Prime 2 ^ 2 = Nat.nth Nat.Prime 8 + 2
    rw [p5, p23]
    norm_num
  · refine ⟨2, 18, by decide, by decide, ?_⟩
    change Nat.nth Nat.Prime 7 ^ 2 = Nat.nth Nat.Prime 71 + 2
    rw [p19, p359]
    norm_num
  · refine ⟨4, 135, by decide, by decide, ?_⟩
    change Nat.nth Nat.Prime 19 ^ 2 = Nat.nth Nat.Prime 674 + 2
    rw [p71, p5039]
    norm_num
  · refine ⟨8, 851, by decide, by decide, ?_⟩
    change Nat.nth Nat.Prime 47 ^ 2 = Nat.nth Nat.Prime 5105 + 2
    rw [p223, p49727]
    norm_num
