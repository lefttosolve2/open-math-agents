import OMAStatements.S_oeis_a222566

/-!
A finite certificate gives each prime below 32687 an outgoing choice at
most 32687. Thus the entire initial interval belongs to one component.
Above that interval, consecutive primes are adjacent whenever the
reflected number is prime. In particular, twin-prime gaps need no further
reachability argument.
-/

namespace OMA.R_oeis_a222566_R1

open OMA.S_oeis_a222566

private def cap : ℕ := 32687

private def blocker : ℕ := 36362187312343308237908191978622497844074801684595067807218795663968119832564672550353604998289613062149318532287769329350456815925726000644523337334285978306103163294146384971986648048091326497552386466930424881860855684345291680413833226169665212441092813294256787492335190489473168179200000000000000000000000000000000000000000000

private theorem blocker_eq : blocker = Nat.factorial 181 := by decide +kernel

private def primeTest (n : ℕ) : Bool :=
  if n ≤ 181 then decide n.Prime else n.gcd blocker == 1

private theorem primeTest_complete {n : ℕ} (h : n.Prime) : primeTest n = true := by
  unfold primeTest
  split_ifs with hs
  · exact decide_eq_true h
  · have hcop := h.coprime_factorial_of_lt (by omega : 181 < n)
    simpa only [blocker_eq, beq_iff_eq] using hcop

private theorem primeTest_sound {n : ℕ} (hn : n ≤ cap) (ht : primeTest n = true) : n.Prime := by
  unfold primeTest at ht
  split_ifs at ht with hs
  · exact of_decide_eq_true ht
  · by_contra hnp
    have hfac := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hn' : n ≤ 32687 := hn
    have hsmall : n.minFac ≤ 181 := by
      by_contra! hbig
      have hmul := Nat.mul_le_mul (show 182 ≤ n.minFac by omega) (show 182 ≤ n.minFac by omega)
      nlinarith only [hmul, hfac, hn']
    have hd : n.minFac ∣ blocker := by
      rw [blocker_eq]
      exact Nat.dvd_factorial (Nat.minFac_pos _) hsmall
    have hdiv := Nat.dvd_gcd (Nat.minFac_dvd n) hd
    rw [show n.gcd blocker = 1 by simpa using ht] at hdiv
    have := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
    have h_one := Nat.dvd_one.mp hdiv
    omega

private def checkEdge (p d : ℕ) : Bool :=
  decide (0 < d ∧ p + d ≤ cap) && primeTest (p + d) && primeTest (p + 2 - d)

private theorem checkEdge_sound {p d : ℕ} (h : checkEdge p d = true) :
    ∃ q, q.Prime ∧ p < q ∧ (2 * (p + 1) - q).Prime ∧ q ≤ cap := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hb, hq⟩ := Bool.and_eq_true_iff.mp h₁
  obtain ⟨hd, hcap⟩ : 0 < d ∧ p + d ≤ cap := of_decide_eq_true hb
  have hr : p + 2 - d = 2 * (p + 1) - (p + d) := by omega
  exact ⟨p + d, primeTest_sound hcap hq, by omega,
    hr ▸ primeTest_sound (by omega) h₂, hcap⟩

private def scan (p : ℕ) : ℕ → List ℕ → Bool
  | 0, ds => ds.isEmpty
  | k + 1, ds =>
    if primeTest p then
      match ds with
      | [] => false
      | d :: tail => checkEdge p d && scan (p + 1) k tail
    else scan (p + 1) k ds

private theorem scan_sound {k p n : ℕ} {ds : List ℕ} (h : scan p k ds = true)
    (hlo : p ≤ n) (hhi : n < p + k) (hn : n.Prime) :
    ∃ q, q.Prime ∧ n < q ∧ (2 * (n + 1) - q).Prime ∧ q ≤ cap := by
  induction k generalizing p ds with
  | zero => omega
  | succ k ih =>
    rw [scan.eq_def] at h
    dsimp only at h
    by_cases hp : primeTest p = true
    · rw [if_pos hp] at h
      cases ds with
      | nil => contradiction
      | cons d ds =>
        obtain ⟨he, hs⟩ := Bool.and_eq_true_iff.mp h
        by_cases heq : n = p
        · subst n
          exact checkEdge_sound he
        · exact ih hs (by omega) (by omega)
    · rw [if_neg hp] at h
      have heq : n ≠ p := fun e => hp (e ▸ primeTest_complete hn)
      exact ih h (by omega) (by omega)

private def ExistsEdge (p : ℕ) : Prop :=
  ∃ q, q.Prime ∧ p < q ∧ (2 * (p + 1) - q).Prime ∧ q ≤ cap

set_option maxRecDepth 10000 in
private theorem blk0 {p : ℕ} (hlo : 0 ≤ p) (hhi : p < 256) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 0) (k := 256) (ds := [1, 2, 2, 4, 2, 4, 2, 4, 6, 2, 10, 10, 2, 4, 6, 8,
      2, 10, 16, 2, 16, 10, 6, 8, 10, 2, 4, 2, 4, 14, 22, 6,
      2, 10, 2, 16, 10, 16, 6, 8, 2, 10, 2, 4, 2, 28, 16, 28,
      2, 4, 6, 2, 10, 12]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk1 {p : ℕ} (hlo : 256 ≤ p) (hhi : p < 512) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 256) (k := 256) (ds := [20, 8, 2, 10, 16, 2, 28, 14, 40, 2, 4, 36, 16, 22, 2, 4,
      6, 8, 16, 16, 22, 6, 8, 46, 20, 10, 2, 22, 2, 16, 10, 6,
      8, 10, 2, 4, 12, 20, 22, 30, 10, 6, 12]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk2 {p : ℕ} (hlo : 512 ≤ p) (hhi : p < 768) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 512) (k := 256) (ds := [2, 34, 22, 40, 12, 8, 2, 16, 10, 12, 8, 2, 16, 10, 28, 2,
      22, 16, 2, 4, 6, 8, 2, 16, 28, 6, 8, 10, 26, 10, 20, 46,
      76, 22, 18, 10, 16, 12]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk3 {p : ℕ} (hlo : 768 ≤ p) (hhi : p < 1024) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 768) (k := 256) (ds := [28, 14, 70, 12, 2, 16, 2, 4, 2, 10, 14, 28, 2, 4, 44, 52,
      2, 4, 32, 22, 26, 10, 12, 10, 6, 20, 14, 16, 6, 32, 8, 22,
      16, 40, 6, 2, 10]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk4 {p : ℕ} (hlo : 1024 ≤ p) (hhi : p < 1280) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 1024) (k := 256) (ds := [2, 16, 10, 2, 40, 2, 34, 22, 76, 2, 4, 6, 14, 8, 70, 28,
      22, 2, 64, 68, 10, 12, 26, 8, 16, 64, 6, 8, 2, 46, 22, 28,
      24, 2, 4]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk5 {p : ℕ} (hlo : 1280 ≤ p) (hhi : p < 1536) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 1280) (k := 256) (ds := [6, 2, 10, 10, 2, 4, 12, 2, 40, 40, 62, 42, 8, 100, 28, 30,
      16, 2, 4, 6, 8, 40, 2, 28, 22, 22, 2, 4, 2, 4, 6, 12,
      20, 26, 22]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk6 {p : ℕ} (hlo : 1536 ≤ p) (hhi : p < 1792) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 1536) (k := 256) (ds := [58, 52, 6, 8, 16, 30, 22, 14, 16, 6, 2, 4, 6, 2, 16, 10,
      20, 40, 46, 2, 52, 28, 2, 34, 12, 2, 88, 14, 46, 40, 34, 28,
      46, 64, 2, 58]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk7 {p : ℕ} (hlo : 1792 ≤ p) (hhi : p < 2048) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 1792) (k := 256) (ds := [70, 12, 24, 46, 26, 16, 22, 2, 4, 2, 10, 12, 30, 42, 36, 2,
      46, 2, 22, 24, 8, 10, 46, 2, 4, 8, 16, 22, 2, 34, 14]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk8 {p : ℕ} (hlo : 2048 ≤ p) (hhi : p < 2304) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 2048) (k := 256) (ds := [16, 26, 18, 2, 4, 2, 10, 12, 2, 16, 2, 22, 70, 2, 64, 26,
      52, 28, 64, 6, 8, 16, 2, 4, 8, 16, 2, 4, 8, 16, 22, 58,
      12]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk9 {p : ℕ} (hlo : 2304 ≤ p) (hhi : p < 2560) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 2304) (k := 256) (ds := [2, 40, 24, 2, 10, 10, 6, 20, 22, 22, 2, 28, 10, 6, 12, 30,
      20, 14, 22, 6, 12, 14, 10, 58, 62, 28, 100, 12, 10, 6, 2, 106,
      100]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk10 {p : ℕ} (hlo : 2560 ≤ p) (hhi : p < 2816) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 2560) (k := 256) (ds := [30, 2, 16, 54, 40, 66, 14, 16, 2, 4, 8, 16, 16, 28, 2, 4,
      6, 8, 22, 2, 16, 10, 2, 22, 12, 40, 14, 70, 12, 2, 52, 22,
      2, 16]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk11 {p : ℕ} (hlo : 2816 ≤ p) (hhi : p < 3072) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 2816) (k := 256) (ds := [18, 46, 6, 8, 10, 22, 26, 24, 10, 12, 54, 8, 10, 12, 14, 16,
      6, 8, 2, 70, 2, 40, 12, 22, 14, 82, 20, 40, 22, 70]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk12 {p : ℕ} (hlo : 3072 ≤ p) (hhi : p < 3328) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 3072) (k := 256) (ds := [40, 6, 30, 28, 2, 82, 30, 28, 2, 34, 142, 22, 12, 14, 8, 82,
      32, 22, 2, 4, 2, 40, 52, 2, 46, 52, 16, 70, 6]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk13 {p : ℕ} (hlo : 3328 ≤ p) (hhi : p < 3584) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 3328) (k := 256) (ds := [2, 76, 16, 26, 2, 106, 2, 16, 2, 22, 50, 44, 28, 18, 10, 2,
      4, 2, 22, 26, 34, 22, 106, 2, 4, 6, 2, 16, 10, 2, 22, 46,
      2, 94]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk14 {p : ℕ} (hlo : 3584 ≤ p) (hhi : p < 3840) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 3584) (k := 256) (ds := [14, 16, 58, 6, 8, 40, 22, 28, 18, 2, 4, 20, 70, 22, 26, 10,
      20, 52, 34, 22, 36, 2, 10, 14, 28, 6, 44, 2, 28, 14]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk15 {p : ℕ} (hlo : 3840 ≤ p) (hhi : p < 4096) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 3840) (k := 256) (ds := [16, 2, 58, 14, 46, 30, 28, 106, 6, 2, 4, 6, 2, 16, 64, 20,
      22, 24, 2, 4, 6, 8, 2, 106, 22, 2, 40, 70, 18, 32, 2, 46]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk16 {p : ℕ} (hlo : 4096 ≤ p) (hhi : p < 4352) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 4096) (k := 256) (ds := [28, 22, 2, 4, 6, 14, 64, 2, 70, 40, 70, 60, 2, 10, 2, 22,
      2, 16, 36, 2, 10, 2, 16, 14, 8, 40, 46, 2, 52, 14]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk17 {p : ℕ} (hlo : 4352 ≤ p) (hhi : p < 4608) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 4352) (k := 256) (ds := [100, 28, 18, 30, 26, 14, 2, 28, 22, 76, 6, 36, 18, 2, 34, 14,
      16, 34, 2, 4, 44, 2, 34, 82, 76, 38, 46, 52, 88]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk18 {p : ℕ} (hlo : 4608 ≤ p) (hhi : p < 4864) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 4608) (k := 256) (ds := [100, 2, 4, 6, 2, 70, 16, 16, 18, 24, 30, 26, 2, 76, 58, 56,
      32, 28, 34, 2, 4, 6, 2, 16, 64, 60, 40, 70]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk19 {p : ℕ} (hlo : 4864 ≤ p) (hhi : p < 5120) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 4864) (k := 256) (ds := [60, 66, 14, 16, 22, 12, 2, 4, 6, 8, 16, 16, 2, 4, 38, 16,
      28, 82, 6, 2, 10, 2, 16, 20, 30, 22, 70, 6, 12, 2, 52, 166,
      34, 34]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk20 {p : ℕ} (hlo : 5120 ≤ p) (hhi : p < 5376) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 5120) (k := 256) (ds := [42, 36, 22, 26, 10, 20, 100, 22, 76, 2, 4, 42, 36, 78, 2, 22,
      26, 44, 14, 28, 54, 40, 30]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk21 {p : ℕ} (hlo : 5376 ≤ p) (hhi : p < 5632) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 5376) (k := 256) (ds := [32, 56, 14, 8, 10, 28, 2, 22, 40, 40, 2, 28, 34, 30, 2, 4,
      36, 2, 4, 66, 2, 52, 46, 26, 82, 88, 70, 18, 10, 62, 34]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk22 {p : ℕ} (hlo : 5632 ≤ p) (hhi : p < 5888) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 5632) (k := 256) (ds := [2, 52, 10, 2, 4, 2, 10, 14, 28, 22, 44, 10, 30, 26, 46, 2,
      106, 34, 64, 44, 10, 12, 60, 8, 22, 16, 28, 6, 2, 10, 10, 6,
      2, 10, 2, 16]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk23 {p : ℕ} (hlo : 5888 ≤ p) (hhi : p < 6144) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 5888) (k := 256) (ds := [30, 24, 58, 26, 14, 28, 30, 50, 22, 26, 24, 10, 58, 6, 26, 22,
      28, 34, 2, 40, 12, 86, 10, 2, 88, 54]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk24 {p : ℕ} (hlo : 6144 ≤ p) (hhi : p < 6400) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 6144) (k := 256) (ds := [22, 34, 24, 2, 4, 8, 10, 46, 26, 28, 52, 12, 8, 2, 16, 10,
      12, 2, 16, 12, 20, 14, 8, 16, 16, 26, 2, 160, 82, 16, 70, 32,
      76]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk25 {p : ℕ} (hlo : 6400 ≤ p) (hhi : p < 6656) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 6400) (k := 256) (ds := [70, 142, 2, 100, 22, 48, 10, 72, 32, 40, 190, 2, 106, 14, 2, 10,
      226, 92, 20, 46, 40, 166, 36]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk26 {p : ℕ} (hlo : 6656 ≤ p) (hhi : p < 6912) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 6656) (k := 256) (ds := [2, 100, 16, 22, 2, 112, 2, 16, 10, 18, 46, 66, 2, 28, 2, 22,
      2, 34, 24, 34, 2, 4, 8, 16, 26, 8, 2, 40, 16, 18, 10, 6]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk27 {p : ℕ} (hlo : 6912 ≤ p) (hhi : p < 7168) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 6912) (k := 256) (ds := [50, 2, 34, 2, 16, 10, 6, 20, 8, 10, 16, 12, 14, 8, 16, 40,
      26, 46, 52, 24, 26, 42, 66, 2, 22, 26, 34]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk28 {p : ℕ} (hlo : 7168 ≤ p) (hhi : p < 7424) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 7168) (k := 256) (ds := [52, 60, 18, 22, 2, 94, 10, 18, 10, 244, 6, 44, 38, 52, 2, 124,
      112, 2, 124, 2, 100, 64, 64, 106, 70]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk29 {p : ℕ} (hlo : 7424 ≤ p) (hhi : p < 7680) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 7424) (k := 256) (ds := [18, 36, 2, 28, 22, 6, 2, 10, 24, 10, 12, 18, 8, 10, 6, 2,
      10, 2, 16, 16, 6, 8, 2, 16, 46, 32, 82, 34, 6, 68, 22, 26]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk30 {p : ℕ} (hlo : 7680 ≤ p) (hhi : p < 7936) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 7680) (k := 256) (ds := [10, 16, 12, 28, 14, 76, 34, 26, 16, 64, 2, 34, 34, 36, 60, 84,
      38, 26, 14, 16, 34, 2, 4, 18, 26, 26, 14, 10, 16]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk31 {p : ℕ} (hlo : 7936 ≤ p) (hhi : p < 8192) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 7936) (k := 256) (ds := [12, 2, 130, 46, 46, 2, 76, 70, 30, 16, 22, 12, 30, 2, 4, 8,
      10, 12, 30, 24, 32, 70, 52, 50, 58, 46]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk32 {p : ℕ} (hlo : 8192 ≤ p) (hhi : p < 8448) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 8192) (k := 256) (ds := [64, 2, 52, 2, 4, 6, 26, 28, 28, 38, 142, 2, 4, 56, 76, 46,
      34, 184, 68, 8, 10, 2, 148, 124, 6, 2, 70, 58, 20]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk33 {p : ℕ} (hlo : 8448 ≤ p) (hhi : p < 8704) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 8448) (k := 256) (ds := [40, 46, 36, 14, 22, 16, 2, 4, 84, 64, 36, 46, 2, 28, 14, 124,
      2, 34, 100, 22, 18, 8, 16, 56, 10, 6, 8]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk34 {p : ℕ} (hlo : 8704 ≤ p) (hhi : p < 8960) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 8704) (k := 256) (ds := [40, 34, 22, 52, 46, 6, 36, 8, 22, 28, 24, 58, 30, 2, 16, 30,
      2, 10, 12, 2, 4, 20, 82, 58, 76, 70, 68, 10, 12]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk35 {p : ℕ} (hlo : 8960 ≤ p) (hhi : p < 9216) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 8960) (k := 256) (ds := [36, 2, 40, 2, 40, 202, 2, 16, 20, 2, 16, 10, 32, 70, 82, 106,
      52, 100, 76, 36, 142, 100, 12, 14, 22, 16, 28, 6, 12]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk36 {p : ℕ} (hlo : 9216 ≤ p) (hhi : p < 9472) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 9216) (k := 256) (ds := [20, 30, 2, 16, 20, 142, 2, 28, 18, 30, 94, 14, 82, 2, 34, 28,
      32, 36, 22, 22, 28, 18, 2, 10, 2, 4, 2, 22, 2, 4, 6]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk37 {p : ℕ} (hlo : 9472 ≤ p) (hhi : p < 9728) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 9472) (k := 256) (ds := [38, 18, 20, 36, 22, 12, 14, 8, 76, 62, 42, 142, 64, 70, 6, 2,
      46, 106, 28, 130, 2, 160, 30, 22, 2, 46]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk38 {p : ℕ} (hlo : 9728 ≤ p) (hhi : p < 9984) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 9728) (k := 256) (ds := [16, 52, 6, 18, 2, 22, 106, 46, 12, 14, 22, 16, 28, 6, 12, 20,
      2, 28, 16, 46, 86, 136, 22, 18, 2, 10, 126, 112, 40, 34]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk39 {p : ℕ} (hlo : 9984 ≤ p) (hhi : p < 10240) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 9984) (k := 256) (ds := [2, 70, 2, 100, 90, 2, 10, 12, 2, 58, 34, 36, 22, 36, 2, 10,
      12, 10, 6, 8, 16, 42, 18, 32, 44]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk40 {p : ℕ} (hlo : 10240 ≤ p) (hhi : p < 10496) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 10240) (k := 256) (ds := [94, 6, 78, 8, 22, 2, 16, 24, 2, 34, 44, 10, 2, 4, 6, 14,
      70, 58, 36, 58, 2, 4, 44, 154, 2, 4, 36, 22, 12]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk41 {p : ℕ} (hlo : 10496 ≤ p) (hhi : p < 10752) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 10496) (k := 256) (ds := [2, 112, 16, 2, 70, 30, 40, 24, 10, 6, 20, 14, 40, 20, 28, 40,
      52, 76, 42, 22, 42, 2, 22, 16, 118, 6, 32]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk42 {p : ℕ} (hlo : 10752 ≤ p) (hhi : p < 11008) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 10752) (k := 256) (ds := [46, 82, 50, 10, 48, 52, 100, 12, 8, 2, 196, 16, 26, 2, 46, 46,
      28, 2, 88, 98, 22, 84, 8, 16, 286, 56]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk43 {p : ℕ} (hlo : 11008 ≤ p) (hhi : p < 11264) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 11008) (k := 256) (ds := [42, 22, 2, 34, 2, 16, 196, 6, 24, 46, 2, 52, 40, 64, 2, 160,
      2, 4, 20, 82, 38, 82, 68, 10, 16, 12]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk44 {p : ℕ} (hlo : 11264 ≤ p) (hhi : p < 11520) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 11264) (k := 256) (ds := [14, 8, 112, 22, 40, 76, 62, 70, 2, 94, 42, 16, 44, 48, 60, 14,
      46, 46, 50, 22, 26, 14, 2, 142, 52, 16, 30]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk45 {p : ℕ} (hlo : 11520 ≤ p) (hhi : p < 11776) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 11520) (k := 256) (ds := [106, 2, 70, 54, 10, 106, 20, 40, 36, 48, 42, 22, 50, 10, 2, 82,
      2, 64, 52, 46]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk46 {p : ℕ} (hlo : 11776 ≤ p) (hhi : p < 12032) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 11776) (k := 256) (ds := [2, 4, 6, 12, 20, 20, 8, 10, 40, 2, 34, 28, 34, 30, 22, 12,
      38, 14, 16, 6, 8, 2, 40, 16, 22, 2, 40, 30, 20, 100, 26]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk47 {p : ℕ} (hlo : 12032 ≤ p) (hhi : p < 12288) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 12032) (k := 256) (ds := [70, 2, 58, 64, 2, 34, 130, 6, 2, 4, 6, 24, 96, 8, 40, 2,
      64, 42, 8, 16, 26, 2, 40, 2, 16, 14, 8, 52, 20]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk48 {p : ℕ} (hlo : 12288 ≤ p) (hhi : p < 12544) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 12288) (k := 256) (ds := [40, 22, 24, 50, 94, 26, 28, 2, 34, 46, 12, 64, 24, 76, 58, 60,
      40, 22, 18, 8, 10, 6, 20, 8, 16, 22, 12, 2, 70]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk49 {p : ℕ} (hlo : 12544 ≤ p) (hhi : p < 12800) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 12544) (k := 256) (ds := [22, 16, 32, 76, 58, 22, 112, 2, 46, 52, 262, 6, 12, 18, 84, 26,
      32, 46, 208, 26, 70, 52, 48, 280, 154, 40, 30, 10]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk50 {p : ℕ} (hlo : 12800 ≤ p) (hhi : p < 13056) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 12800) (k := 256) (ds := [12, 2, 136, 88, 52, 46, 70, 6, 8, 10, 6, 2, 4, 18, 26, 14,
      8, 16, 34, 22, 18, 2, 4, 2, 28, 76, 6, 66, 14]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk51 {p : ℕ} (hlo : 13056 ≤ p) (hhi : p < 13312) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 13056) (k := 256) (ds := [58, 58, 52, 6, 12, 30, 20, 40, 26, 58, 14, 46, 52, 34, 30, 2,
      94, 12, 26, 10, 32, 220, 76, 40, 148]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk52 {p : ℕ} (hlo : 13312 ≤ p) (hhi : p < 13568) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 13312) (k := 256) (ds := [18, 70, 6, 2, 28, 30, 16, 2, 64, 46, 52, 42, 22, 12, 42, 14,
      8, 10, 12, 14, 64, 68, 16, 134, 46]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk53 {p : ℕ} (hlo : 13568 ≤ p) (hhi : p < 13824) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 13568) (k := 256) (ds := [42, 106, 22, 78, 8, 52, 16, 32, 22, 2, 70, 10, 2, 4, 12, 2,
      190, 2, 28, 22, 30, 2, 4, 36, 26, 10, 42, 52]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk54 {p : ℕ} (hlo : 13824 ≤ p) (hhi : p < 14080) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 13824) (k := 256) (ds := [2, 52, 36, 20, 34, 2, 4, 126, 2, 4, 6, 8, 10, 2, 34, 34,
      62, 2, 34, 2, 46, 22, 24, 20, 26, 16]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk55 {p : ℕ} (hlo : 14080 ≤ p) (hhi : p < 14336) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 14080) (k := 256) (ds := [2, 4, 56, 52, 64, 94, 6, 18, 274, 20, 46, 36, 166, 38, 2, 76,
      40, 118, 24, 2, 4, 80]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk56 {p : ℕ} (hlo : 14336 ≤ p) (hhi : p < 14592) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 14336) (k := 256) (ds := [286, 22, 50, 2, 22, 160, 40, 12, 100, 14, 106, 52, 2, 40, 76, 58,
      30, 16, 18, 16, 6, 8, 2, 10, 70, 2, 28, 2]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk57 {p : ℕ} (hlo : 14592 ≤ p) (hhi : p < 14848) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 14592) (k := 256) (ds := [34, 32, 2, 4, 6, 14, 16, 26, 14, 16, 18, 46, 6, 8, 10, 16,
      6, 12, 14, 8, 16, 26, 34, 14, 16, 18, 10, 16, 12, 24]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk58 {p : ℕ} (hlo : 14848 ≤ p) (hhi : p < 15104) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 14848) (k := 256) (ds := [40, 2, 28, 12, 10, 6, 32, 28, 40, 12, 10, 6, 12, 14, 34, 64,
      36, 76, 24, 46, 58, 6, 8, 10, 20]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk59 {p : ℕ} (hlo : 15104 ≤ p) (hhi : p < 15360) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 15104) (k := 256) (ds := [32, 16, 42, 2, 10, 12, 26, 14, 40, 34, 28, 46, 36, 8, 136, 28,
      6, 2, 112, 10, 2, 154, 14, 22, 16, 58, 2, 46, 52, 2]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk60 {p : ℕ} (hlo : 15360 ≤ p) (hhi : p < 15616) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 15360) (k := 256) (ds := [100, 88, 6, 8, 10, 12, 14, 16, 28, 18, 10, 12, 26, 24, 34, 72,
      16, 32, 100, 56, 10, 12, 2, 58, 130, 40]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk61 {p : ℕ} (hlo : 15616 ≤ p) (hhi : p < 15872) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 15616) (k := 256) (ds := [52, 12, 2, 4, 2, 22, 22, 100, 12, 52, 44, 46, 2, 4, 2, 10,
      12, 26, 20, 14, 16, 6, 12, 14, 8, 70, 58, 64]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk62 {p : ℕ} (hlo : 15872 ≤ p) (hhi : p < 16128) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 15872) (k := 256) (ds := [82, 6, 2, 82, 22, 100, 148, 40, 36, 130, 42, 2, 88, 70, 32, 50,
      28, 136, 2, 4, 2, 4, 14, 16, 6, 30, 8, 16, 56]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk63 {p : ℕ} (hlo : 16128 ≤ p) (hhi : p < 16384) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 16128) (k := 256) (ds := [2, 46, 46, 2, 4, 56, 32, 8, 2, 130, 112, 66, 52, 46, 80, 20,
      16, 22, 12, 2, 64, 52, 166]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk64 {p : ℕ} (hlo : 16384 ≤ p) (hhi : p < 16640) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 16384) (k := 256) (ds := [196, 70, 6, 60, 14, 100, 2, 28, 52, 6, 42, 68, 28, 38, 20, 8,
      70, 40, 46, 58, 42, 14, 2, 16]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk65 {p : ℕ} (hlo : 16640 ≤ p) (hhi : p < 16896) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 16640) (k := 256) (ds := [2, 22, 106, 12, 18, 2, 208, 172, 44, 58, 70, 76, 70, 24, 42, 72,
      66, 2, 70, 58, 30, 10, 6, 12]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk66 {p : ℕ} (hlo : 16896 ≤ p) (hhi : p < 17152) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 16896) (k := 256) (ds := [2, 34, 22, 100, 6, 50, 44, 64, 2, 40, 46, 106, 82, 12, 2, 4,
      8, 142, 70, 154, 46, 66, 8, 10, 20, 84, 22]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk67 {p : ℕ} (hlo : 17152 ≤ p) (hhi : p < 17408) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 17152) (k := 256) (ds := [24, 226, 26, 2, 100, 88, 2, 22, 26, 52, 70, 2, 178, 94, 160, 6,
      90, 8, 10, 26, 28, 196, 34, 2, 4, 8, 16]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk68 {p : ℕ} (hlo : 17408 ≤ p) (hhi : p < 17664) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 17408) (k := 256) (ds := [2, 70, 40, 28, 34, 52, 6, 12, 8, 2, 106, 22, 118, 32, 58, 76,
      88, 6, 2, 100, 2, 28, 14, 46, 30, 2, 88]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk69 {p : ℕ} (hlo : 17664 ≤ p) (hhi : p < 17920) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 17664) (k := 256) (ds := [12, 2, 106, 40, 34, 18, 10, 2, 142, 280, 24, 2, 46, 20, 82, 2,
      52, 70, 28, 76, 12, 54, 2, 10]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk70 {p : ℕ} (hlo : 17920 ≤ p) (hhi : p < 18176) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 17920) (k := 256) (ds := [2, 16, 10, 18, 2, 22, 16, 70, 6, 2, 52, 28, 2, 4, 2, 10,
      2, 16, 20, 30, 22, 2, 136, 142, 2, 16, 26, 20, 22]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk71 {p : ℕ} (hlo : 18176 ≤ p) (hhi : p < 18432) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 18176) (k := 256) (ds := [52, 60, 52, 22, 70, 34, 40, 18, 2, 4, 30, 18, 2, 22, 52, 22,
      2, 28, 24, 30, 14, 136, 62, 124, 46, 32, 14, 16]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk72 {p : ℕ} (hlo : 18432 ≤ p) (hhi : p < 18688) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 18432) (k := 256) (ds := [106, 100, 18, 10, 46, 20, 22, 94, 134, 76, 2, 64, 2, 130, 34, 214,
      6, 78, 96, 136, 70, 86, 64]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk73 {p : ℕ} (hlo : 18688 ≤ p) (hhi : p < 18944) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 18688) (k := 256) (ds := [22, 12, 36, 30, 42, 14, 8, 16, 96, 16, 46, 6, 56, 140, 58, 78,
      114, 2, 4, 2, 82]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk74 {p : ℕ} (hlo : 18944 ≤ p) (hhi : p < 19200) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 18944) (k := 256) (ds := [32, 14, 28, 22, 30, 64, 56, 20, 120, 22, 70, 6, 2, 82, 52, 36,
      2, 22, 80, 44, 2, 28]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk75 {p : ℕ} (hlo : 19200 ≤ p) (hhi : p < 19456) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 19200) (k := 256) (ds := [52, 2, 76, 40, 70, 82, 40, 30, 106, 16, 84, 72, 10, 54, 46, 56,
      2, 10, 16, 12, 14, 16, 2, 4, 2, 4, 8, 16, 16]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk76 {p : ℕ} (hlo : 19456 ≤ p) (hhi : p < 19712) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 19456) (k := 256) (ds := [12, 8, 2, 70, 76, 58, 64, 40, 46, 130, 2, 118, 24, 18, 32, 20,
      14, 130, 136, 52, 66, 112, 106, 2, 40, 30]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk77 {p : ℕ} (hlo : 19712 ≤ p) (hhi : p < 19968) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 19712) (k := 256) (ds := [10, 12, 14, 2, 184, 34, 14, 16, 68, 40, 76, 70, 2, 94, 14, 100,
      106, 2, 100, 24, 8, 10, 12, 14, 2, 16]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk78 {p : ℕ} (hlo : 19968 ≤ p) (hhi : p < 20224) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 19968) (k := 256) (ds := [38, 18, 2, 4, 26, 40, 2, 28, 34, 70, 56, 44, 52, 28, 82, 112,
      64, 6, 24, 14, 154, 2, 28, 16, 28, 6, 36, 30, 78]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk79 {p : ℕ} (hlo : 20224 ≤ p) (hhi : p < 20480) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 20224) (k := 256) (ds := [2, 16, 20, 62, 88, 40, 30, 76, 6, 8, 16, 22, 58, 2, 34, 24,
      22, 6, 8, 76, 20, 76, 2, 34, 2, 4]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk80 {p : ℕ} (hlo : 20480 ≤ p) (hhi : p < 20736) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 20480) (k := 256) (ds := [116, 2, 34, 196, 94, 68, 2, 76, 154, 46, 94, 70, 36, 2, 166, 54,
      72, 14, 46, 2, 28, 16]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk81 {p : ℕ} (hlo : 20736 ≤ p) (hhi : p < 20992) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 20736) (k := 256) (ds := [28, 2, 4, 6, 12, 2, 16, 18, 2, 40, 80, 106, 26, 8, 10, 2,
      4, 18, 26, 10, 20, 70, 22, 18, 2, 106]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk82 {p : ℕ} (hlo : 20992 ≤ p) (hhi : p < 21248) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 20992) (k := 256) (ds := [22, 2, 4, 2, 4, 8, 70, 2, 40, 280, 32, 42, 42, 22, 40, 6,
      8, 70, 16, 22, 12, 40, 2, 184, 106, 102, 42, 22]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk83 {p : ℕ} (hlo : 21248 ≤ p) (hhi : p < 21504) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 21248) (k := 256) (ds := [44, 100, 58, 88, 2, 4, 56, 60, 30, 2, 4, 8, 10, 22, 6, 12,
      14, 34, 36, 76, 70, 2, 28, 100, 14]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk84 {p : ℕ} (hlo : 21504 ≤ p) (hhi : p < 21760) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 21504) (k := 256) (ds := [52, 2, 34, 28, 2, 4, 6, 8, 10, 2, 22, 2, 16, 2, 4, 30,
      2, 34, 52, 28, 68, 56, 14, 46, 2, 28, 16, 46]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk85 {p : ℕ} (hlo : 21760 ≤ p) (hhi : p < 22016) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 21760) (k := 256) (ds := [32, 48, 16, 64, 18, 46, 20, 2, 22, 12, 22, 48, 10, 12, 36, 32,
      68, 76, 34, 52, 36, 82, 70, 28, 18]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk86 {p : ℕ} (hlo : 22016 ≤ p) (hhi : p < 22272) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 22016) (k := 256) (ds := [52, 6, 2, 28, 16, 28, 6, 36, 14, 2, 16, 2, 22, 34, 64, 24,
      82, 76, 2, 70, 100, 58, 36, 42, 56, 14, 2]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk87 {p : ℕ} (hlo : 22272 ≤ p) (hhi : p < 22528) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 22272) (k := 256) (ds := [4, 2, 4, 8, 16, 46, 36, 38, 48, 2, 22, 16, 50, 50, 44, 68,
      100, 166, 58, 62, 2, 88, 70, 30]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk88 {p : ℕ} (hlo : 22528 ≤ p) (hhi : p < 22784) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 22528) (k := 256) (ds := [166, 2, 76, 70, 160, 2, 64, 66, 2, 190, 2, 4, 8, 40, 28, 12,
      50, 2, 10, 12, 10, 6, 12, 2, 46, 26, 92, 10, 34]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk89 {p : ℕ} (hlo : 22784 ≤ p) (hhi : p < 23040) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 22784) (k := 256) (ds := [20, 70, 6, 36, 48, 2, 10, 66, 96, 42, 56, 16, 80, 68, 2, 58,
      38, 34, 68, 10, 46, 6, 2, 10, 2]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk90 {p : ℕ} (hlo : 23040 ≤ p) (hhi : p < 23296) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 23040) (k := 256) (ds := [16, 28, 2, 4, 8, 10, 62, 30, 44, 56, 70, 46, 30, 112, 16, 104,
      82, 2, 88, 112, 70, 166, 70, 12, 2, 4]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk91 {p : ℕ} (hlo : 23296 ≤ p) (hhi : p < 23552) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 23296) (k := 256) (ds := [30, 16, 12, 120, 24, 30, 90, 2, 46, 32, 80, 16, 50, 14, 58, 40,
      52, 36, 2, 10, 12]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk92 {p : ℕ} (hlo : 23552 ≤ p) (hhi : p < 23808) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 23552) (k := 256) (ds := [10, 2, 4, 32, 22, 34, 34, 6, 18, 64, 2, 4, 36, 56, 2, 70,
      10, 2, 58, 34, 2, 4, 6, 8, 196, 22, 28, 24, 30]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk93 {p : ℕ} (hlo : 23808 ≤ p) (hhi : p < 24064) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 23808) (k := 256) (ds := [14, 8, 82, 2, 46, 172, 40, 6, 8, 70, 16, 82, 2, 82, 40, 52,
      50, 100, 100, 12, 14, 22, 16, 64, 6, 54, 64, 22, 190]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk94 {p : ℕ} (hlo : 24064 ≤ p) (hhi : p < 24320) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 24064) (k := 256) (ds := [12, 30, 8, 16, 16, 34, 2, 4, 8, 16, 64, 32, 46, 34, 2, 70,
      176, 26, 28, 52, 12, 70, 30, 36, 90]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk95 {p : ℕ} (hlo : 24320 ≤ p) (hhi : p < 24576) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 24320) (k := 256) (ds := [50, 22, 32, 2, 46, 64, 22, 36, 8, 2, 52, 34, 26, 58, 36, 70,
      28, 38, 10, 20, 18, 76, 20, 22]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk96 {p : ℕ} (hlo : 24576 ≤ p) (hhi : p < 24832) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 24576) (k := 256) (ds := [78, 20, 54, 40, 38, 62, 20, 8, 160, 226, 40, 76, 18, 88, 92, 172,
      28, 52, 12, 30]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk97 {p : ℕ} (hlo : 24832 ≤ p) (hhi : p < 25088) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 24832) (k := 256) (ds := [76, 166, 72, 94, 112, 82, 400, 2, 4, 48, 28, 36, 46, 6, 2, 10,
      24, 44, 2, 4, 50, 70, 38, 76]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk98 {p : ℕ} (hlo : 25088 ≤ p) (hhi : p < 25344) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 25088) (k := 256) (ds := [66, 16, 46, 6, 42, 22, 238, 176, 2, 76, 64, 64, 124, 78, 10, 124,
      6, 8, 340, 2, 4, 2, 58, 22, 34, 6]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk99 {p : ℕ} (hlo : 25344 ≤ p) (hhi : p < 25600) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 25344) (k := 256) (ds := [8, 10, 216, 18, 20, 2, 46, 16, 18, 10, 16, 6, 8, 2, 106, 54,
      130, 20, 22, 2, 4, 6, 12]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk100 {p : ℕ} (hlo : 25600 ≤ p) (hhi : p < 25856) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 25600) (k := 256) (ds := [2, 64, 34, 22, 34, 40, 24, 16, 12, 74, 14, 106, 38, 16, 68, 100,
      16, 82, 86, 70, 48, 2, 40, 22, 72, 2, 148]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk101 {p : ℕ} (hlo : 25856 ≤ p) (hhi : p < 26112) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 25856) (k := 256) (ds := [22, 298, 24, 16, 26, 32, 2, 88, 238, 26, 160, 28, 40, 2, 4, 116,
      172, 20, 112, 100, 58, 88, 72, 190, 2]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk102 {p : ℕ} (hlo : 26112 ≤ p) (hhi : p < 26368) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 26112) (k := 256) (ds := [184, 22, 30, 36, 10, 12, 26, 44, 14, 34, 28, 40, 12, 2, 16, 2,
      4, 42, 28, 50, 48, 22, 26, 32, 10, 42]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk103 {p : ℕ} (hlo : 26368 ≤ p) (hhi : p < 26624) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 26368) (k := 256) (ds := [16, 50, 24, 8, 10, 20, 8, 166, 22, 52, 30, 22, 12, 76, 72, 26,
      52, 70, 66, 18, 36, 86]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk104 {p : ℕ} (hlo : 26624 ≤ p) (hhi : p < 26880) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 26624) (k := 256) (ds := [56, 8, 46, 22, 24, 2, 4, 6, 8, 2, 10, 2, 4, 6, 8, 2,
      46, 22, 24, 56, 56, 20, 78, 40, 58, 40, 12, 2, 16, 2]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk105 {p : ℕ} (hlo : 26880 ≤ p) (hhi : p < 27136) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 26880) (k := 256) (ds := [22, 2, 34, 24, 30, 26, 46, 2, 28, 34, 30, 30, 68, 20, 26, 46,
      34, 2, 46, 10, 124, 120, 16, 88, 2, 34, 52]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk106 {p : ℕ} (hlo : 27136 ≤ p) (hhi : p < 27392) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 27136) (k := 256) (ds := [36, 74, 50, 56, 70, 2, 166, 76, 22, 166, 172, 2, 46, 30, 32, 100,
      166, 40]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk107 {p : ℕ} (hlo : 27392 ≤ p) (hhi : p < 27648) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 27392) (k := 256) (ds := [220, 2, 130, 22, 6, 12, 90, 22, 2, 46, 40, 30, 2, 22, 2, 106,
      66, 2, 34, 62, 36, 16, 120]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk108 {p : ℕ} (hlo : 27648 ≤ p) (hhi : p < 27904) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 27648) (k := 256) (ds := [38, 28, 2, 46, 46, 50, 34, 2, 4, 6, 2, 16, 16, 6, 26, 14,
      2, 16, 10, 6, 8, 10, 124, 20, 46, 50, 34, 48, 52]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk109 {p : ℕ} (hlo : 27904 ≤ p) (hhi : p < 28160) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 27904) (k := 256) (ds := [2, 28, 2, 4, 6, 8, 22, 16, 18, 232, 50, 38, 82, 50, 100, 40,
      40, 82, 142, 2, 82, 2, 166, 28, 30]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk110 {p : ℕ} (hlo : 28160 ≤ p) (hhi : p < 28416) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 28160) (k := 256) (ds := [56, 2, 166, 106, 182, 10, 48, 2, 4, 6, 8, 10, 2, 100, 32, 2,
      142, 106, 46, 96, 2, 106]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk111 {p : ℕ} (hlo : 28416 ≤ p) (hhi : p < 28672) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 28416) (k := 256) (ds := [112, 6, 8, 16, 36, 16, 48, 38, 106, 20, 22, 6, 2, 10, 12, 2,
      34, 40, 52, 52, 46, 12, 2, 76, 22, 12, 14, 8, 40, 2, 34, 28]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk112 {p : ℕ} (hlo : 28672 ≤ p) (hhi : p < 28928) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 28672) (k := 256) (ds := [130, 56, 8, 82, 28, 88, 2, 106, 58, 22, 160, 24, 202, 166, 26, 22,
      28, 68, 166, 30, 22, 32, 40, 106, 136]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk113 {p : ℕ} (hlo : 28928 ≤ p) (hhi : p < 29184) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 28928) (k := 256) (ds := [76, 30, 62, 48, 50, 10, 2, 4, 6, 26, 244, 38, 46, 142, 24, 2,
      70, 10, 20, 26, 40, 28, 28]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk114 {p : ℕ} (hlo : 29184 ≤ p) (hhi : p < 29440) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 29184) (k := 256) (ds := [40, 30, 2, 88, 22, 12, 44, 46, 28, 46, 30, 8, 16, 60, 66, 8,
      16, 26, 46, 2, 64, 2, 100, 12, 14, 8, 16]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk115 {p : ℕ} (hlo : 29440 ≤ p) (hhi : p < 29696) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 29440) (k := 256) (ds := [58, 116, 64, 48, 30, 46, 6, 96, 2, 4, 8, 52, 136, 34, 112, 94,
      36, 76, 54, 2, 250, 154]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk116 {p : ℕ} (hlo : 29696 ≤ p) (hhi : p < 29952) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 29696) (k := 256) (ds := [36, 96, 20, 84, 2, 310, 30, 16, 18, 46, 36, 16, 148, 6, 8, 2,
      46, 130, 6, 56, 82]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk117 {p : ℕ} (hlo : 29952 ≤ p) (hhi : p < 30208) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 29952) (k := 256) (ds := [88, 64, 70, 2, 148, 18, 66, 32, 26, 2, 22, 40, 16, 52, 6, 18,
      64, 2, 22, 26, 34, 22, 160, 62, 8]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk118 {p : ℕ} (hlo : 30208 ≤ p) (hhi : p < 30464) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 30208) (k := 256) (ds := [286, 166, 82, 94, 64, 2, 70, 26, 16, 118, 28, 18, 50, 42, 22, 2,
      100, 64, 40, 66, 20]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk119 {p : ℕ} (hlo : 30464 ≤ p) (hhi : p < 30720) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 30464) (k := 256) (ds := [2, 22, 2, 4, 32, 20, 22, 64, 92, 124, 2, 112, 112, 38, 40, 172,
      196, 58, 232, 36, 30, 14, 10, 148, 6, 44]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk120 {p : ℕ} (hlo : 30720 ≤ p) (hhi : p < 30976) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 30720) (k := 256) (ds := [526, 46, 76, 68, 70, 48, 8, 262, 22, 2, 40, 2, 16, 10, 2, 22,
      12, 44, 20, 40, 46, 72, 70, 42]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk121 {p : ℕ} (hlo : 30976 ≤ p) (hhi : p < 31232) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 30976) (k := 256) (ds := [42, 36, 38, 44, 58, 100, 40, 88, 52, 2, 70, 30, 2, 148, 20, 130,
      2, 184, 22, 100, 2, 64, 70, 44, 28, 36, 40]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk122 {p : ℕ} (hlo : 31232 ≤ p) (hhi : p < 31488) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 31232) (k := 256) (ds := [16, 2, 4, 6, 8, 10, 6, 30, 50, 2, 16, 10, 58, 20, 22, 110,
      10, 2, 4, 72, 74, 172, 86]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk123 {p : ℕ} (hlo : 31488 ≤ p) (hhi : p < 31744) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 31488) (k := 256) (ds := [22, 2, 4, 30, 16, 2, 4, 36, 100, 28, 18, 56, 36, 22, 44, 8,
      10, 58, 20, 40, 52, 2, 4, 2, 64, 76]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk124 {p : ℕ} (hlo : 31744 ≤ p) (hhi : p < 32000) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 31744) (k := 256) (ds := [66, 2, 22, 24, 50, 90, 2, 34, 14, 154, 144, 100, 50, 52, 106, 18,
      10, 12]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk125 {p : ℕ} (hlo : 32000 ≤ p) (hhi : p < 32256) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 32000) (k := 256) (ds := [24, 20, 2, 22, 26, 2, 4, 6, 8, 22, 16, 28, 18, 2, 22, 2,
      46, 44, 16, 68, 2, 130, 106, 24, 76, 66, 70]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk126 {p : ℕ} (hlo : 32256 ≤ p) (hhi : p < 32512) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 32256) (k := 256) (ds := [46, 60, 2, 4, 6, 12, 2, 4, 26, 22, 28, 52, 6, 2, 10, 52,
      20, 22, 2, 94, 44, 50, 2, 64, 40, 52, 70, 76, 76, 30]) (by decide +kernel) hlo hhi hp

set_option maxRecDepth 10000 in
private theorem blk127 {p : ℕ} (hlo : 32512 ≤ p) (hhi : p < 32687) (hp : p.Prime) : ExistsEdge p :=
  scan_sound (p := 32512) (k := 175) (ds := [2, 4, 32, 2, 58, 10, 6, 8, 16, 18, 2, 10, 12, 14, 40, 34]) (by decide +kernel) hlo hhi hp

set_option maxHeartbeats 4000000 in
private theorem finite_edges {p : ℕ} (hp : p.Prime) (hcap : p < cap) : ExistsEdge p := by
  have hcap' : p < 32687 := hcap
  let j := p / 256
  have hj : j < 128 := by dsimp [j]; omega
  have hlo : 256 * j ≤ p := by dsimp [j]; omega
  have hhi : p < 256 * j + 256 := by dsimp [j]; omega
  clear_value j
  interval_cases j
  · exact blk0 hlo hhi hp
  · exact blk1 hlo hhi hp
  · exact blk2 hlo hhi hp
  · exact blk3 hlo hhi hp
  · exact blk4 hlo hhi hp
  · exact blk5 hlo hhi hp
  · exact blk6 hlo hhi hp
  · exact blk7 hlo hhi hp
  · exact blk8 hlo hhi hp
  · exact blk9 hlo hhi hp
  · exact blk10 hlo hhi hp
  · exact blk11 hlo hhi hp
  · exact blk12 hlo hhi hp
  · exact blk13 hlo hhi hp
  · exact blk14 hlo hhi hp
  · exact blk15 hlo hhi hp
  · exact blk16 hlo hhi hp
  · exact blk17 hlo hhi hp
  · exact blk18 hlo hhi hp
  · exact blk19 hlo hhi hp
  · exact blk20 hlo hhi hp
  · exact blk21 hlo hhi hp
  · exact blk22 hlo hhi hp
  · exact blk23 hlo hhi hp
  · exact blk24 hlo hhi hp
  · exact blk25 hlo hhi hp
  · exact blk26 hlo hhi hp
  · exact blk27 hlo hhi hp
  · exact blk28 hlo hhi hp
  · exact blk29 hlo hhi hp
  · exact blk30 hlo hhi hp
  · exact blk31 hlo hhi hp
  · exact blk32 hlo hhi hp
  · exact blk33 hlo hhi hp
  · exact blk34 hlo hhi hp
  · exact blk35 hlo hhi hp
  · exact blk36 hlo hhi hp
  · exact blk37 hlo hhi hp
  · exact blk38 hlo hhi hp
  · exact blk39 hlo hhi hp
  · exact blk40 hlo hhi hp
  · exact blk41 hlo hhi hp
  · exact blk42 hlo hhi hp
  · exact blk43 hlo hhi hp
  · exact blk44 hlo hhi hp
  · exact blk45 hlo hhi hp
  · exact blk46 hlo hhi hp
  · exact blk47 hlo hhi hp
  · exact blk48 hlo hhi hp
  · exact blk49 hlo hhi hp
  · exact blk50 hlo hhi hp
  · exact blk51 hlo hhi hp
  · exact blk52 hlo hhi hp
  · exact blk53 hlo hhi hp
  · exact blk54 hlo hhi hp
  · exact blk55 hlo hhi hp
  · exact blk56 hlo hhi hp
  · exact blk57 hlo hhi hp
  · exact blk58 hlo hhi hp
  · exact blk59 hlo hhi hp
  · exact blk60 hlo hhi hp
  · exact blk61 hlo hhi hp
  · exact blk62 hlo hhi hp
  · exact blk63 hlo hhi hp
  · exact blk64 hlo hhi hp
  · exact blk65 hlo hhi hp
  · exact blk66 hlo hhi hp
  · exact blk67 hlo hhi hp
  · exact blk68 hlo hhi hp
  · exact blk69 hlo hhi hp
  · exact blk70 hlo hhi hp
  · exact blk71 hlo hhi hp
  · exact blk72 hlo hhi hp
  · exact blk73 hlo hhi hp
  · exact blk74 hlo hhi hp
  · exact blk75 hlo hhi hp
  · exact blk76 hlo hhi hp
  · exact blk77 hlo hhi hp
  · exact blk78 hlo hhi hp
  · exact blk79 hlo hhi hp
  · exact blk80 hlo hhi hp
  · exact blk81 hlo hhi hp
  · exact blk82 hlo hhi hp
  · exact blk83 hlo hhi hp
  · exact blk84 hlo hhi hp
  · exact blk85 hlo hhi hp
  · exact blk86 hlo hhi hp
  · exact blk87 hlo hhi hp
  · exact blk88 hlo hhi hp
  · exact blk89 hlo hhi hp
  · exact blk90 hlo hhi hp
  · exact blk91 hlo hhi hp
  · exact blk92 hlo hhi hp
  · exact blk93 hlo hhi hp
  · exact blk94 hlo hhi hp
  · exact blk95 hlo hhi hp
  · exact blk96 hlo hhi hp
  · exact blk97 hlo hhi hp
  · exact blk98 hlo hhi hp
  · exact blk99 hlo hhi hp
  · exact blk100 hlo hhi hp
  · exact blk101 hlo hhi hp
  · exact blk102 hlo hhi hp
  · exact blk103 hlo hhi hp
  · exact blk104 hlo hhi hp
  · exact blk105 hlo hhi hp
  · exact blk106 hlo hhi hp
  · exact blk107 hlo hhi hp
  · exact blk108 hlo hhi hp
  · exact blk109 hlo hhi hp
  · exact blk110 hlo hhi hp
  · exact blk111 hlo hhi hp
  · exact blk112 hlo hhi hp
  · exact blk113 hlo hhi hp
  · exact blk114 hlo hhi hp
  · exact blk115 hlo hhi hp
  · exact blk116 hlo hhi hp
  · exact blk117 hlo hhi hp
  · exact blk118 hlo hhi hp
  · exact blk119 hlo hhi hp
  · exact blk120 hlo hhi hp
  · exact blk121 hlo hhi hp
  · exact blk122 hlo hhi hp
  · exact blk123 hlo hhi hp
  · exact blk124 hlo hhi hp
  · exact blk125 hlo hhi hp
  · exact blk126 hlo hhi hp
  · exact blk127 hlo hcap' hp

private theorem outgoing {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hmirror : (2 * (p + 1) - q).Prime) :
    (g p).Prime ∧ p < g p ∧ g p ≤ q ∧ G.Adj p (g p) := by
  let S : Set ℕ := {r | r.Prime ∧ p < r ∧ (2 * (p + 1) - r).Prime}
  have hqS : q ∈ S := ⟨hq, hpq, hmirror⟩
  have hg : g p ∈ S := Nat.sInf_mem ⟨q, hqS⟩
  obtain ⟨hgP, hpg, hreflect⟩ := hg
  exact ⟨hgP, hpg, Nat.sInf_le hqS,
    ⟨Nat.ne_of_lt hpg, Or.inl ⟨hp, hgP, rfl⟩⟩⟩

/-- Every prime at most 32687 reaches the same vertex. -/
theorem finite_reachable {p : ℕ} (hp : p.Prime) (hle : p ≤ cap) : G.Reachable p cap := by
  have h (k : ℕ) : ∀ p, cap - p = k → p.Prime → p ≤ cap → G.Reachable p cap := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p hk hp hpB
      by_cases he : p = cap
      · subst p
        exact SimpleGraph.Reachable.refl _
      · obtain ⟨q, hq, hlt, hmirror, hqB⟩ := finite_edges hp (by omega)
        obtain ⟨hg, hpg, hgq, he⟩ := outgoing hp hq hlt hmirror
        exact he.reachable.trans (ih (cap - g p) (by omega) (g p) rfl hg (hgq.trans hqB))
  exact h _ p rfl hp hle

private def Consecutive (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r, p < r → r < q → ¬r.Prime

private theorem consecutive_edge {p q : ℕ} (hc : Consecutive p q)
    (href : (2 * (p + 1) - q).Prime) : G.Reachable p q := by
  obtain ⟨hp, hq, hlt, hnone⟩ := hc
  obtain ⟨hg, hpg, hle, he⟩ := outgoing hp hq hlt href
  have heq : g p = q := by
    by_contra h
    exact hnone (g p) hpg (by omega) hg
  exact heq ▸ he.reachable

/-- Large consecutive cousin primes whose reflection is composite. -/
def H1 : Prop := ∀ p q : ℕ, cap ≤ p → Consecutive p q → q = p + 4 →
  ¬(2 * (p + 1) - q).Prime → G.Reachable p q

/-- Large consecutive primes at distance at least six whose reflection is nonprime. -/
def H2 : Prop := ∀ p q : ℕ, cap ≤ p → Consecutive p q → p + 6 ≤ q →
  ¬(2 * (p + 1) - q).Prime → G.Reachable p q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a222566.main := by
  intro h₁ h₂
  have hcapP : cap.Prime := primeTest_sound (n := cap) le_rfl (by decide +kernel)
  have hmain (q : ℕ) : q.Prime → G.Reachable q cap := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro hq
      by_cases hb : q ≤ cap
      · exact finite_reachable hq hb
      let p := Nat.findGreatest Nat.Prime (q - 1)
      have hB : cap ≤ p := Nat.le_findGreatest (by omega) hcapP
      have hp : p.Prime := Nat.findGreatest_spec (by omega) hcapP
      have hlt : p < q := (Nat.findGreatest_le _).trans_lt (by omega)
      have hnone (r : ℕ) (hpr : p < r) (hrq : r < q) : ¬r.Prime := by
        intro hr
        have hrp : r ≤ p := Nat.le_findGreatest (by omega) hr
        omega
      have hc : Consecutive p q := ⟨hp, hq, hlt, hnone⟩
      have hpq : G.Reachable p q := by
        by_cases href : (2 * (p + 1) - q).Prime
        · exact consecutive_edge hc href
        have hBn : 2 < cap := by decide
        obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
        obtain ⟨b, hb'⟩ := hq.odd_of_ne_two (by omega)
        have htwo : q ≠ p + 2 := by
          intro he
          exact href (by rw [he, show 2 * (p + 1) - (p + 2) = p by omega]; exact hp)
        by_cases hfour : q = p + 4
        · exact h₁ p q hB hc hfour href
        · exact h₂ p q hB hc (by omega) href
      exact hpq.symm.trans (ih p hlt hp)
  intro p q hp hq
  exact (hmain p hp).trans (hmain q hq).symm

end OMA.R_oeis_a222566_R1
