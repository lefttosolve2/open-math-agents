import OMAReductions.R_oeis_a225128_R1

-- Parent proof proofs/oeis-a225128.lean by @Mapika reused below (OMA.solution renamed OMA.reusedParent).
/-! A full proof of the registered reciprocal coefficient limit for the primes congruent to 3 modulo 4. The arithmetic estimate uses finite real character sums and the ordinary Chebyshev bound. The analytic estimate certifies a finite multiplier, divides out the negative real zero and controls the inverse by absolute sums of coefficients. -/
/-!
Clark Kimberling proposed the limits in 2013. Robert Leshner already excluded
the quoted decimals for the reduced integer numerators (#55273). This file
proves the registered limit for the rational inverse coefficients.
Flajolet's Backhouse calculation and Sarvesh Kapre's inverse-nonprime and
Thue–Morse proofs (#75158, #48306) are related dominant-root calculations.
The explicit prime estimates of Bennett, Martin, O'Bryant and Rechnitzer
already imply the needed arithmetic bound. Here it is derived inside Lean.
The factorial bounds also appear in Steven Enamakel and Medulla's Erdős 238
proof (#2570). The original statements and their authors are in the registration.
-/

namespace PrimeReciprocal.Transfer
open PowerSeries Filter
noncomputable section

def H1 : Prop :=
  let P : PowerSeries ℚ := PowerSeries.mk fun n => (OMA.S_oeis_a225128.q n : ℚ)
  ∃ L : ℝ, -1.370819406 < L ∧ L ≤ -1.370819405 ∧ ∃ D : PowerSeries ℝ,
    (1 - X) * D = rescale L⁻¹ (PowerSeries.map (Rat.castHom ℝ) P) ∧
    Summable (fun n => ‖coeff n D‖)

end
end PrimeReciprocal.Transfer
/-! Enumerating the zero-based prime prefix -/

namespace PrimeReciprocal
theorem enumeration_prefix (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    (List.range (Nat.count p N)).map (Nat.nth p) = (List.range N).filter (fun n => decide (p n)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ,List.range_succ (n:=n), List.filter_append]
    by_cases h : p n
    · simp [h,List.range_succ,ih,Nat.nth_count h]
    · simp [h,ih]

def primeTest (q n : ℕ) : Bool := decide (n%q=q-1) && decide n.Prime

theorem prefix_get (q N : ℕ) (seq : ℕ → ℕ) (seq_eq : seq = Nat.nth (fun n => n.Prime ∧ n%q=q-1))
    (xs : List ℕ) (data_eq : (List.range N).filter (primeTest q) = xs)
    {i : ℕ} (hi : i < xs.length) : seq i = xs[i] := by
  let p := fun n : ℕ => n.Prime ∧ n%q=q-1
  have alg : (fun n => decide (p n)) = primeTest q := by
    funext n
    simp [primeTest,p,Bool.and_comm]
  have e := enumeration_prefix p N
  rw [alg,data_eq] at e
  obtain h : i < (List.range (Nat.count p N)).length := by simpa [←e] using hi
  have v := List.getElem_of_eq e (i:=i) (by simpa using h)
  simpa [seq_eq,p] using v
end PrimeReciprocal
/-! Correctness of finite trial division -/
namespace PrimeReciprocal

def trial (n : ℕ) : Bool := decide (1<n) && (List.range 99).all
  (fun i => decide (n=i+2) || decide (n%(i+2)≠0))

theorem trial_iff {n : ℕ} (hn : n < 10000) : trial n = true ↔ n.Prime := by
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨h,hall⟩
    by_contra hnot
    have sq := Nat.minFac_sq_le_self (by omega : 0<n) hnot
    have hmin := Nat.minFac_prime (by omega : n≠1)
    have low := hmin.two_le
    have hi : n.minFac < 101 := by nlinarith [sq_nonneg ((n.minFac : ℤ)-100)]
    have s := hall (n.minFac-2) (by omega)
    rw [show n.minFac-2+2=n.minFac by omega] at s
    rcases s with e|bad
    · exact hnot (e ▸ hmin)
    · exact bad (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro h
    refine ⟨h.one_lt,?_⟩
    intro i _
    by_contra! bad
    rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero bad.2) with e|e <;> omega

def sieve (q n : ℕ) : Bool := decide (n%q=q-1) && trial n
theorem filter_sieve (q N : ℕ) (hN : N ≤ 10000) :
    (List.range N).filter (primeTest q) = (List.range N).filter (sieve q) := by
  apply List.filter_congr
  intro n hn
  have h : n<10000 := (List.mem_range.mp hn).trans_le hN
  have eqb : trial n = decide n.Prime := Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using trial_iff h)
  simp only [sieve,primeTest,eqb]
end PrimeReciprocal
/-! Exact finite prime table and its match with Nat.nth -/

namespace PrimeReciprocal

namespace Mod4

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_150 : List ℕ := [3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_150_eq : (List.range' 0 150).filter (sieve 4) = p0_150 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p150_301 : List ℕ := [151, 163, 167, 179, 191, 199, 211, 223, 227, 239, 251, 263, 271, 283]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p150_301_eq : (List.range' 150 151).filter (sieve 4) = p150_301 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_301 := p0_150 ++ p150_301

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_301_eq : (List.range' 0 301).filter (sieve 4) = p0_301 := by
  have join := List.range'_append_1 (s:=0) (m:=150) (n:=151)
  change (List.range' 0 (150+151)).filter _ = _
  rw [← join,List.filter_append,p0_150_eq,p150_301_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p301_451 : List ℕ := [307, 311, 331, 347, 359, 367, 379, 383, 419, 431, 439, 443]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p301_451_eq : (List.range' 301 150).filter (sieve 4) = p301_451 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p451_602 : List ℕ := [463, 467, 479, 487, 491, 499, 503, 523, 547, 563, 571, 587, 599]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p451_602_eq : (List.range' 451 151).filter (sieve 4) = p451_602 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p301_602 := p301_451 ++ p451_602

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p301_602_eq : (List.range' 301 301).filter (sieve 4) = p301_602 := by
  have join := List.range'_append_1 (s:=301) (m:=150) (n:=151)
  change (List.range' 301 (150+151)).filter _ = _
  rw [← join,List.filter_append,p301_451_eq,p451_602_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_602 := p0_301 ++ p301_602

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_602_eq : (List.range' 0 602).filter (sieve 4) = p0_602 := by
  have join := List.range'_append_1 (s:=0) (m:=301) (n:=301)
  change (List.range' 0 (301+301)).filter _ = _
  rw [← join,List.filter_append,p0_301_eq,p301_602_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p602_752 : List ℕ := [607, 619, 631, 643, 647, 659, 683, 691, 719, 727, 739, 743, 751]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p602_752_eq : (List.range' 602 150).filter (sieve 4) = p602_752 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p752_903 : List ℕ := [787, 811, 823, 827, 839, 859, 863, 883, 887]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p752_903_eq : (List.range' 752 151).filter (sieve 4) = p752_903 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p602_903 := p602_752 ++ p752_903

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p602_903_eq : (List.range' 602 301).filter (sieve 4) = p602_903 := by
  have join := List.range'_append_1 (s:=602) (m:=150) (n:=151)
  change (List.range' 602 (150+151)).filter _ = _
  rw [← join,List.filter_append,p602_752_eq,p752_903_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p903_1054 : List ℕ := [907, 911, 919, 947, 967, 971, 983, 991, 1019, 1031, 1039, 1051]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p903_1054_eq : (List.range' 903 151).filter (sieve 4) = p903_1054 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1054_1205 : List ℕ := [1063, 1087, 1091, 1103, 1123, 1151, 1163, 1171, 1187]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1054_1205_eq : (List.range' 1054 151).filter (sieve 4) = p1054_1205 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p903_1205 := p903_1054 ++ p1054_1205

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p903_1205_eq : (List.range' 903 302).filter (sieve 4) = p903_1205 := by
  have join := List.range'_append_1 (s:=903) (m:=151) (n:=151)
  change (List.range' 903 (151+151)).filter _ = _
  rw [← join,List.filter_append,p903_1054_eq,p1054_1205_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p602_1205 := p602_903 ++ p903_1205

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p602_1205_eq : (List.range' 602 603).filter (sieve 4) = p602_1205 := by
  have join := List.range'_append_1 (s:=602) (m:=301) (n:=302)
  change (List.range' 602 (301+302)).filter _ = _
  rw [← join,List.filter_append,p602_903_eq,p903_1205_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_1205 := p0_602 ++ p602_1205

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_1205_eq : (List.range' 0 1205).filter (sieve 4) = p0_1205 := by
  have join := List.range'_append_1 (s:=0) (m:=602) (n:=603)
  change (List.range' 0 (602+603)).filter _ = _
  rw [← join,List.filter_append,p0_602_eq,p602_1205_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1205_1355 : List ℕ := [1223, 1231, 1259, 1279, 1283, 1291, 1303, 1307, 1319, 1327]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1205_1355_eq : (List.range' 1205 150).filter (sieve 4) = p1205_1355 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1355_1506 : List ℕ := [1367, 1399, 1423, 1427, 1439, 1447, 1451, 1459, 1471, 1483, 1487, 1499]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1355_1506_eq : (List.range' 1355 151).filter (sieve 4) = p1355_1506 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1205_1506 := p1205_1355 ++ p1355_1506

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1205_1506_eq : (List.range' 1205 301).filter (sieve 4) = p1205_1506 := by
  have join := List.range'_append_1 (s:=1205) (m:=150) (n:=151)
  change (List.range' 1205 (150+151)).filter _ = _
  rw [← join,List.filter_append,p1205_1355_eq,p1355_1506_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1506_1657 : List ℕ := [1511, 1523, 1531, 1543, 1559, 1567, 1571, 1579, 1583, 1607, 1619, 1627]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1506_1657_eq : (List.range' 1506 151).filter (sieve 4) = p1506_1657 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1657_1808 : List ℕ := [1663, 1667, 1699, 1723, 1747, 1759, 1783, 1787]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1657_1808_eq : (List.range' 1657 151).filter (sieve 4) = p1657_1808 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1506_1808 := p1506_1657 ++ p1657_1808

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1506_1808_eq : (List.range' 1506 302).filter (sieve 4) = p1506_1808 := by
  have join := List.range'_append_1 (s:=1506) (m:=151) (n:=151)
  change (List.range' 1506 (151+151)).filter _ = _
  rw [← join,List.filter_append,p1506_1657_eq,p1657_1808_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1205_1808 := p1205_1506 ++ p1506_1808

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1205_1808_eq : (List.range' 1205 603).filter (sieve 4) = p1205_1808 := by
  have join := List.range'_append_1 (s:=1205) (m:=301) (n:=302)
  change (List.range' 1205 (301+302)).filter _ = _
  rw [← join,List.filter_append,p1205_1506_eq,p1506_1808_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1808_1958 : List ℕ := [1811, 1823, 1831, 1847, 1867, 1871, 1879, 1907, 1931, 1951]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1808_1958_eq : (List.range' 1808 150).filter (sieve 4) = p1808_1958 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1958_2109 : List ℕ := [1979, 1987, 1999, 2003, 2011, 2027, 2039, 2063, 2083, 2087, 2099]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1958_2109_eq : (List.range' 1958 151).filter (sieve 4) = p1958_2109 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1808_2109 := p1808_1958 ++ p1958_2109

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1808_2109_eq : (List.range' 1808 301).filter (sieve 4) = p1808_2109 := by
  have join := List.range'_append_1 (s:=1808) (m:=150) (n:=151)
  change (List.range' 1808 (150+151)).filter _ = _
  rw [← join,List.filter_append,p1808_1958_eq,p1958_2109_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2109_2260 : List ℕ := [2111, 2131, 2143, 2179, 2203, 2207, 2239, 2243, 2251]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2109_2260_eq : (List.range' 2109 151).filter (sieve 4) = p2109_2260 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2260_2411 : List ℕ := [2267, 2287, 2311, 2339, 2347, 2351, 2371, 2383, 2399]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2260_2411_eq : (List.range' 2260 151).filter (sieve 4) = p2260_2411 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2109_2411 := p2109_2260 ++ p2260_2411

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2109_2411_eq : (List.range' 2109 302).filter (sieve 4) = p2109_2411 := by
  have join := List.range'_append_1 (s:=2109) (m:=151) (n:=151)
  change (List.range' 2109 (151+151)).filter _ = _
  rw [← join,List.filter_append,p2109_2260_eq,p2260_2411_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1808_2411 := p1808_2109 ++ p2109_2411

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1808_2411_eq : (List.range' 1808 603).filter (sieve 4) = p1808_2411 := by
  have join := List.range'_append_1 (s:=1808) (m:=301) (n:=302)
  change (List.range' 1808 (301+302)).filter _ = _
  rw [← join,List.filter_append,p1808_2109_eq,p2109_2411_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1205_2411 := p1205_1808 ++ p1808_2411

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1205_2411_eq : (List.range' 1205 1206).filter (sieve 4) = p1205_2411 := by
  have join := List.range'_append_1 (s:=1205) (m:=603) (n:=603)
  change (List.range' 1205 (603+603)).filter _ = _
  rw [← join,List.filter_append,p1205_1808_eq,p1808_2411_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_2411 := p0_1205 ++ p1205_2411

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_2411_eq : (List.range' 0 2411).filter (sieve 4) = p0_2411 := by
  have join := List.range'_append_1 (s:=0) (m:=1205) (n:=1206)
  change (List.range' 0 (1205+1206)).filter _ = _
  rw [← join,List.filter_append,p0_1205_eq,p1205_2411_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2411_2561 : List ℕ := [2411, 2423, 2447, 2459, 2467, 2503, 2531, 2539, 2543, 2551]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2411_2561_eq : (List.range' 2411 150).filter (sieve 4) = p2411_2561 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2561_2712 : List ℕ := [2579, 2591, 2647, 2659, 2663, 2671, 2683, 2687, 2699, 2707, 2711]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2561_2712_eq : (List.range' 2561 151).filter (sieve 4) = p2561_2712 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2411_2712 := p2411_2561 ++ p2561_2712

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2411_2712_eq : (List.range' 2411 301).filter (sieve 4) = p2411_2712 := by
  have join := List.range'_append_1 (s:=2411) (m:=150) (n:=151)
  change (List.range' 2411 (150+151)).filter _ = _
  rw [← join,List.filter_append,p2411_2561_eq,p2561_2712_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2712_2862 : List ℕ := [2719, 2731, 2767, 2791, 2803, 2819, 2843, 2851]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2712_2862_eq : (List.range' 2712 150).filter (sieve 4) = p2712_2862 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2862_3013 : List ℕ := [2879, 2887, 2903, 2927, 2939, 2963, 2971, 2999, 3011]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2862_3013_eq : (List.range' 2862 151).filter (sieve 4) = p2862_3013 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2712_3013 := p2712_2862 ++ p2862_3013

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2712_3013_eq : (List.range' 2712 301).filter (sieve 4) = p2712_3013 := by
  have join := List.range'_append_1 (s:=2712) (m:=150) (n:=151)
  change (List.range' 2712 (150+151)).filter _ = _
  rw [← join,List.filter_append,p2712_2862_eq,p2862_3013_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2411_3013 := p2411_2712 ++ p2712_3013

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2411_3013_eq : (List.range' 2411 602).filter (sieve 4) = p2411_3013 := by
  have join := List.range'_append_1 (s:=2411) (m:=301) (n:=301)
  change (List.range' 2411 (301+301)).filter _ = _
  rw [← join,List.filter_append,p2411_2712_eq,p2712_3013_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3013_3163 : List ℕ := [3019, 3023, 3067, 3079, 3083, 3119]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3013_3163_eq : (List.range' 3013 150).filter (sieve 4) = p3013_3163 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3163_3314 : List ℕ := [3163, 3167, 3187, 3191, 3203, 3251, 3259, 3271, 3299, 3307]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3163_3314_eq : (List.range' 3163 151).filter (sieve 4) = p3163_3314 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3013_3314 := p3013_3163 ++ p3163_3314

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3013_3314_eq : (List.range' 3013 301).filter (sieve 4) = p3013_3314 := by
  have join := List.range'_append_1 (s:=3013) (m:=150) (n:=151)
  change (List.range' 3013 (150+151)).filter _ = _
  rw [← join,List.filter_append,p3013_3163_eq,p3163_3314_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3314_3465 : List ℕ := [3319, 3323, 3331, 3343, 3347, 3359, 3371, 3391, 3407, 3463]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3314_3465_eq : (List.range' 3314 151).filter (sieve 4) = p3314_3465 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3465_3616 : List ℕ := [3467, 3491, 3499, 3511, 3527, 3539, 3547, 3559, 3571, 3583, 3607]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3465_3616_eq : (List.range' 3465 151).filter (sieve 4) = p3465_3616 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3314_3616 := p3314_3465 ++ p3465_3616

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3314_3616_eq : (List.range' 3314 302).filter (sieve 4) = p3314_3616 := by
  have join := List.range'_append_1 (s:=3314) (m:=151) (n:=151)
  change (List.range' 3314 (151+151)).filter _ = _
  rw [← join,List.filter_append,p3314_3465_eq,p3465_3616_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3013_3616 := p3013_3314 ++ p3314_3616

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3013_3616_eq : (List.range' 3013 603).filter (sieve 4) = p3013_3616 := by
  have join := List.range'_append_1 (s:=3013) (m:=301) (n:=302)
  change (List.range' 3013 (301+302)).filter _ = _
  rw [← join,List.filter_append,p3013_3314_eq,p3314_3616_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2411_3616 := p2411_3013 ++ p3013_3616

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2411_3616_eq : (List.range' 2411 1205).filter (sieve 4) = p2411_3616 := by
  have join := List.range'_append_1 (s:=2411) (m:=602) (n:=603)
  change (List.range' 2411 (602+603)).filter _ = _
  rw [← join,List.filter_append,p2411_3013_eq,p3013_3616_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3616_3766 : List ℕ := [3623, 3631, 3643, 3659, 3671, 3691, 3719, 3727, 3739]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3616_3766_eq : (List.range' 3616 150).filter (sieve 4) = p3616_3766 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3766_3917 : List ℕ := [3767, 3779, 3803, 3823, 3847, 3851, 3863, 3907, 3911]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3766_3917_eq : (List.range' 3766 151).filter (sieve 4) = p3766_3917 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3616_3917 := p3616_3766 ++ p3766_3917

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3616_3917_eq : (List.range' 3616 301).filter (sieve 4) = p3616_3917 := by
  have join := List.range'_append_1 (s:=3616) (m:=150) (n:=151)
  change (List.range' 3616 (150+151)).filter _ = _
  rw [← join,List.filter_append,p3616_3766_eq,p3766_3917_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3917_4068 : List ℕ := [3919, 3923, 3931, 3943, 3947, 3967, 4003, 4007, 4019, 4027, 4051]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3917_4068_eq : (List.range' 3917 151).filter (sieve 4) = p3917_4068 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4068_4219 : List ℕ := [4079, 4091, 4099, 4111, 4127, 4139, 4159, 4211]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4068_4219_eq : (List.range' 4068 151).filter (sieve 4) = p4068_4219 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3917_4219 := p3917_4068 ++ p4068_4219

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3917_4219_eq : (List.range' 3917 302).filter (sieve 4) = p3917_4219 := by
  have join := List.range'_append_1 (s:=3917) (m:=151) (n:=151)
  change (List.range' 3917 (151+151)).filter _ = _
  rw [← join,List.filter_append,p3917_4068_eq,p4068_4219_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3616_4219 := p3616_3917 ++ p3917_4219

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3616_4219_eq : (List.range' 3616 603).filter (sieve 4) = p3616_4219 := by
  have join := List.range'_append_1 (s:=3616) (m:=301) (n:=302)
  change (List.range' 3616 (301+302)).filter _ = _
  rw [← join,List.filter_append,p3616_3917_eq,p3917_4219_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4219_4369 : List ℕ := [4219, 4231, 4243, 4259, 4271, 4283, 4327, 4339, 4363]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4219_4369_eq : (List.range' 4219 150).filter (sieve 4) = p4219_4369 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4369_4520 : List ℕ := [4391, 4423, 4447, 4451, 4463, 4483, 4507, 4519]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4369_4520_eq : (List.range' 4369 151).filter (sieve 4) = p4369_4520 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4219_4520 := p4219_4369 ++ p4369_4520

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4219_4520_eq : (List.range' 4219 301).filter (sieve 4) = p4219_4520 := by
  have join := List.range'_append_1 (s:=4219) (m:=150) (n:=151)
  change (List.range' 4219 (150+151)).filter _ = _
  rw [← join,List.filter_append,p4219_4369_eq,p4369_4520_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4520_4671 : List ℕ := [4523, 4547, 4567, 4583, 4591, 4603, 4639, 4643, 4651, 4663]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4520_4671_eq : (List.range' 4520 151).filter (sieve 4) = p4520_4671 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4671_4822 : List ℕ := [4679, 4691, 4703, 4723, 4751, 4759, 4783, 4787, 4799]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4671_4822_eq : (List.range' 4671 151).filter (sieve 4) = p4671_4822 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4520_4822 := p4520_4671 ++ p4671_4822

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4520_4822_eq : (List.range' 4520 302).filter (sieve 4) = p4520_4822 := by
  have join := List.range'_append_1 (s:=4520) (m:=151) (n:=151)
  change (List.range' 4520 (151+151)).filter _ = _
  rw [← join,List.filter_append,p4520_4671_eq,p4671_4822_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4219_4822 := p4219_4520 ++ p4520_4822

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4219_4822_eq : (List.range' 4219 603).filter (sieve 4) = p4219_4822 := by
  have join := List.range'_append_1 (s:=4219) (m:=301) (n:=302)
  change (List.range' 4219 (301+302)).filter _ = _
  rw [← join,List.filter_append,p4219_4520_eq,p4520_4822_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3616_4822 := p3616_4219 ++ p4219_4822

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3616_4822_eq : (List.range' 3616 1206).filter (sieve 4) = p3616_4822 := by
  have join := List.range'_append_1 (s:=3616) (m:=603) (n:=603)
  change (List.range' 3616 (603+603)).filter _ = _
  rw [← join,List.filter_append,p3616_4219_eq,p4219_4822_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2411_4822 := p2411_3616 ++ p3616_4822

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2411_4822_eq : (List.range' 2411 2411).filter (sieve 4) = p2411_4822 := by
  have join := List.range'_append_1 (s:=2411) (m:=1205) (n:=1206)
  change (List.range' 2411 (1205+1206)).filter _ = _
  rw [← join,List.filter_append,p2411_3616_eq,p3616_4822_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_4822 := p0_2411 ++ p2411_4822

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_4822_eq : (List.range' 0 4822).filter (sieve 4) = p0_4822 := by
  have join := List.range'_append_1 (s:=0) (m:=2411) (n:=2411)
  change (List.range' 0 (2411+2411)).filter _ = _
  rw [← join,List.filter_append,p0_2411_eq,p2411_4822_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4822_4972 : List ℕ := [4831, 4871, 4903, 4919, 4931, 4943, 4951, 4967]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4822_4972_eq : (List.range' 4822 150).filter (sieve 4) = p4822_4972 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4972_5123 : List ℕ := [4987, 4999, 5003, 5011, 5023, 5039, 5051, 5059, 5087, 5099, 5107, 5119]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4972_5123_eq : (List.range' 4972 151).filter (sieve 4) = p4972_5123 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4822_5123 := p4822_4972 ++ p4972_5123

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4822_5123_eq : (List.range' 4822 301).filter (sieve 4) = p4822_5123 := by
  have join := List.range'_append_1 (s:=4822) (m:=150) (n:=151)
  change (List.range' 4822 (150+151)).filter _ = _
  rw [← join,List.filter_append,p4822_4972_eq,p4972_5123_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5123_5273 : List ℕ := [5147, 5167, 5171, 5179, 5227, 5231]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5123_5273_eq : (List.range' 5123 150).filter (sieve 4) = p5123_5273 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5273_5424 : List ℕ := [5279, 5303, 5323, 5347, 5351, 5387, 5399, 5407, 5419]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5273_5424_eq : (List.range' 5273 151).filter (sieve 4) = p5273_5424 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5123_5424 := p5123_5273 ++ p5273_5424

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5123_5424_eq : (List.range' 5123 301).filter (sieve 4) = p5123_5424 := by
  have join := List.range'_append_1 (s:=5123) (m:=150) (n:=151)
  change (List.range' 5123 (150+151)).filter _ = _
  rw [← join,List.filter_append,p5123_5273_eq,p5273_5424_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4822_5424 := p4822_5123 ++ p5123_5424

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4822_5424_eq : (List.range' 4822 602).filter (sieve 4) = p4822_5424 := by
  have join := List.range'_append_1 (s:=4822) (m:=301) (n:=301)
  change (List.range' 4822 (301+301)).filter _ = _
  rw [← join,List.filter_append,p4822_5123_eq,p5123_5424_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5424_5574 : List ℕ := [5431, 5443, 5471, 5479, 5483, 5503, 5507, 5519, 5527, 5531, 5563]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5424_5574_eq : (List.range' 5424 150).filter (sieve 4) = p5424_5574 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5574_5725 : List ℕ := [5591, 5623, 5639, 5647, 5651, 5659, 5683, 5711]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5574_5725_eq : (List.range' 5574 151).filter (sieve 4) = p5574_5725 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5424_5725 := p5424_5574 ++ p5574_5725

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5424_5725_eq : (List.range' 5424 301).filter (sieve 4) = p5424_5725 := by
  have join := List.range'_append_1 (s:=5424) (m:=150) (n:=151)
  change (List.range' 5424 (150+151)).filter _ = _
  rw [← join,List.filter_append,p5424_5574_eq,p5574_5725_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5725_5876 : List ℕ := [5743, 5779, 5783, 5791, 5807, 5827, 5839, 5843, 5851, 5867]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5725_5876_eq : (List.range' 5725 151).filter (sieve 4) = p5725_5876 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5876_6027 : List ℕ := [5879, 5903, 5923, 5927, 5939, 5987, 6007, 6011]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5876_6027_eq : (List.range' 5876 151).filter (sieve 4) = p5876_6027 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5725_6027 := p5725_5876 ++ p5876_6027

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5725_6027_eq : (List.range' 5725 302).filter (sieve 4) = p5725_6027 := by
  have join := List.range'_append_1 (s:=5725) (m:=151) (n:=151)
  change (List.range' 5725 (151+151)).filter _ = _
  rw [← join,List.filter_append,p5725_5876_eq,p5876_6027_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5424_6027 := p5424_5725 ++ p5725_6027

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5424_6027_eq : (List.range' 5424 603).filter (sieve 4) = p5424_6027 := by
  have join := List.range'_append_1 (s:=5424) (m:=301) (n:=302)
  change (List.range' 5424 (301+302)).filter _ = _
  rw [← join,List.filter_append,p5424_5725_eq,p5725_6027_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4822_6027 := p4822_5424 ++ p5424_6027

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4822_6027_eq : (List.range' 4822 1205).filter (sieve 4) = p4822_6027 := by
  have join := List.range'_append_1 (s:=4822) (m:=602) (n:=603)
  change (List.range' 4822 (602+603)).filter _ = _
  rw [← join,List.filter_append,p4822_5424_eq,p5424_6027_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6027_6177 : List ℕ := [6043, 6047, 6067, 6079, 6091, 6131, 6143, 6151, 6163]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6027_6177_eq : (List.range' 6027 150).filter (sieve 4) = p6027_6177 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6177_6328 : List ℕ := [6199, 6203, 6211, 6247, 6263, 6271, 6287, 6299, 6311, 6323]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6177_6328_eq : (List.range' 6177 151).filter (sieve 4) = p6177_6328 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6027_6328 := p6027_6177 ++ p6177_6328

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6027_6328_eq : (List.range' 6027 301).filter (sieve 4) = p6027_6328 := by
  have join := List.range'_append_1 (s:=6027) (m:=150) (n:=151)
  change (List.range' 6027 (150+151)).filter _ = _
  rw [← join,List.filter_append,p6027_6177_eq,p6177_6328_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6328_6479 : List ℕ := [6343, 6359, 6367, 6379, 6427, 6451]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6328_6479_eq : (List.range' 6328 151).filter (sieve 4) = p6328_6479 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6479_6630 : List ℕ := [6491, 6547, 6551, 6563, 6571, 6599, 6607, 6619]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6479_6630_eq : (List.range' 6479 151).filter (sieve 4) = p6479_6630 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6328_6630 := p6328_6479 ++ p6479_6630

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6328_6630_eq : (List.range' 6328 302).filter (sieve 4) = p6328_6630 := by
  have join := List.range'_append_1 (s:=6328) (m:=151) (n:=151)
  change (List.range' 6328 (151+151)).filter _ = _
  rw [← join,List.filter_append,p6328_6479_eq,p6479_6630_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6027_6630 := p6027_6328 ++ p6328_6630

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6027_6630_eq : (List.range' 6027 603).filter (sieve 4) = p6027_6630 := by
  have join := List.range'_append_1 (s:=6027) (m:=301) (n:=302)
  change (List.range' 6027 (301+302)).filter _ = _
  rw [← join,List.filter_append,p6027_6328_eq,p6328_6630_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6630_6780 : List ℕ := [6659, 6679, 6691, 6703, 6719, 6763, 6779]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6630_6780_eq : (List.range' 6630 150).filter (sieve 4) = p6630_6780 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6780_6931 : List ℕ := [6791, 6803, 6823, 6827, 6863, 6871, 6883, 6899, 6907, 6911]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6780_6931_eq : (List.range' 6780 151).filter (sieve 4) = p6780_6931 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6630_6931 := p6630_6780 ++ p6780_6931

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6630_6931_eq : (List.range' 6630 301).filter (sieve 4) = p6630_6931 := by
  have join := List.range'_append_1 (s:=6630) (m:=150) (n:=151)
  change (List.range' 6630 (150+151)).filter _ = _
  rw [← join,List.filter_append,p6630_6780_eq,p6780_6931_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6931_7082 : List ℕ := [6947, 6959, 6967, 6971, 6983, 6991, 7019, 7027, 7039, 7043, 7079]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6931_7082_eq : (List.range' 6931 151).filter (sieve 4) = p6931_7082 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7082_7233 : List ℕ := [7103, 7127, 7151, 7159, 7187, 7207, 7211, 7219]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7082_7233_eq : (List.range' 7082 151).filter (sieve 4) = p7082_7233 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6931_7233 := p6931_7082 ++ p7082_7233

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6931_7233_eq : (List.range' 6931 302).filter (sieve 4) = p6931_7233 := by
  have join := List.range'_append_1 (s:=6931) (m:=151) (n:=151)
  change (List.range' 6931 (151+151)).filter _ = _
  rw [← join,List.filter_append,p6931_7082_eq,p7082_7233_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6630_7233 := p6630_6931 ++ p6931_7233

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6630_7233_eq : (List.range' 6630 603).filter (sieve 4) = p6630_7233 := by
  have join := List.range'_append_1 (s:=6630) (m:=301) (n:=302)
  change (List.range' 6630 (301+302)).filter _ = _
  rw [← join,List.filter_append,p6630_6931_eq,p6931_7233_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6027_7233 := p6027_6630 ++ p6630_7233

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6027_7233_eq : (List.range' 6027 1206).filter (sieve 4) = p6027_7233 := by
  have join := List.range'_append_1 (s:=6027) (m:=603) (n:=603)
  change (List.range' 6027 (603+603)).filter _ = _
  rw [← join,List.filter_append,p6027_6630_eq,p6630_7233_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4822_7233 := p4822_6027 ++ p6027_7233

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4822_7233_eq : (List.range' 4822 2411).filter (sieve 4) = p4822_7233 := by
  have join := List.range'_append_1 (s:=4822) (m:=1205) (n:=1206)
  change (List.range' 4822 (1205+1206)).filter _ = _
  rw [← join,List.filter_append,p4822_6027_eq,p6027_7233_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7233_7383 : List ℕ := [7243, 7247, 7283, 7307, 7331, 7351]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7233_7383_eq : (List.range' 7233 150).filter (sieve 4) = p7233_7383 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7383_7534 : List ℕ := [7411, 7451, 7459, 7487, 7499, 7507, 7523]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7383_7534_eq : (List.range' 7383 151).filter (sieve 4) = p7383_7534 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7233_7534 := p7233_7383 ++ p7383_7534

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7233_7534_eq : (List.range' 7233 301).filter (sieve 4) = p7233_7534 := by
  have join := List.range'_append_1 (s:=7233) (m:=150) (n:=151)
  change (List.range' 7233 (150+151)).filter _ = _
  rw [← join,List.filter_append,p7233_7383_eq,p7383_7534_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7534_7684 : List ℕ := [7547, 7559, 7583, 7591, 7603, 7607, 7639, 7643]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7534_7684_eq : (List.range' 7534 150).filter (sieve 4) = p7534_7684 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7684_7835 : List ℕ := [7687, 7691, 7699, 7703, 7723, 7727, 7759, 7823]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7684_7835_eq : (List.range' 7684 151).filter (sieve 4) = p7684_7835 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7534_7835 := p7534_7684 ++ p7684_7835

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7534_7835_eq : (List.range' 7534 301).filter (sieve 4) = p7534_7835 := by
  have join := List.range'_append_1 (s:=7534) (m:=150) (n:=151)
  change (List.range' 7534 (150+151)).filter _ = _
  rw [← join,List.filter_append,p7534_7684_eq,p7684_7835_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7233_7835 := p7233_7534 ++ p7534_7835

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7233_7835_eq : (List.range' 7233 602).filter (sieve 4) = p7233_7835 := by
  have join := List.range'_append_1 (s:=7233) (m:=301) (n:=301)
  change (List.range' 7233 (301+301)).filter _ = _
  rw [← join,List.filter_append,p7233_7534_eq,p7534_7835_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7835_7985 : List ℕ := [7867, 7879, 7883, 7907, 7919, 7927, 7951, 7963]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7835_7985_eq : (List.range' 7835 150).filter (sieve 4) = p7835_7985 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7985_8136 : List ℕ := [8011, 8039, 8059, 8087, 8111, 8123]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7985_8136_eq : (List.range' 7985 151).filter (sieve 4) = p7985_8136 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7835_8136 := p7835_7985 ++ p7985_8136

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7835_8136_eq : (List.range' 7835 301).filter (sieve 4) = p7835_8136 := by
  have join := List.range'_append_1 (s:=7835) (m:=150) (n:=151)
  change (List.range' 7835 (150+151)).filter _ = _
  rw [← join,List.filter_append,p7835_7985_eq,p7985_8136_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8136_8287 : List ℕ := [8147, 8167, 8171, 8179, 8191, 8219, 8231, 8243, 8263]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8136_8287_eq : (List.range' 8136 151).filter (sieve 4) = p8136_8287 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8287_8438 : List ℕ := [8287, 8291, 8311, 8363, 8387, 8419, 8423, 8431]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8287_8438_eq : (List.range' 8287 151).filter (sieve 4) = p8287_8438 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8136_8438 := p8136_8287 ++ p8287_8438

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8136_8438_eq : (List.range' 8136 302).filter (sieve 4) = p8136_8438 := by
  have join := List.range'_append_1 (s:=8136) (m:=151) (n:=151)
  change (List.range' 8136 (151+151)).filter _ = _
  rw [← join,List.filter_append,p8136_8287_eq,p8287_8438_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7835_8438 := p7835_8136 ++ p8136_8438

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7835_8438_eq : (List.range' 7835 603).filter (sieve 4) = p7835_8438 := by
  have join := List.range'_append_1 (s:=7835) (m:=301) (n:=302)
  change (List.range' 7835 (301+302)).filter _ = _
  rw [← join,List.filter_append,p7835_8136_eq,p8136_8438_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7233_8438 := p7233_7835 ++ p7835_8438

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7233_8438_eq : (List.range' 7233 1205).filter (sieve 4) = p7233_8438 := by
  have join := List.range'_append_1 (s:=7233) (m:=602) (n:=603)
  change (List.range' 7233 (602+603)).filter _ = _
  rw [← join,List.filter_append,p7233_7835_eq,p7835_8438_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8438_8588 : List ℕ := [8443, 8447, 8467, 8527, 8539, 8543, 8563]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8438_8588_eq : (List.range' 8438 150).filter (sieve 4) = p8438_8588 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8588_8739 : List ℕ := [8599, 8623, 8627, 8647, 8663, 8699, 8707, 8719, 8731]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8588_8739_eq : (List.range' 8588 151).filter (sieve 4) = p8588_8739 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8438_8739 := p8438_8588 ++ p8588_8739

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8438_8739_eq : (List.range' 8438 301).filter (sieve 4) = p8438_8739 := by
  have join := List.range'_append_1 (s:=8438) (m:=150) (n:=151)
  change (List.range' 8438 (150+151)).filter _ = _
  rw [← join,List.filter_append,p8438_8588_eq,p8588_8739_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8739_8890 : List ℕ := [8747, 8779, 8783, 8803, 8807, 8819, 8831, 8839, 8863, 8867, 8887]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8739_8890_eq : (List.range' 8739 151).filter (sieve 4) = p8739_8890 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8890_9041 : List ℕ := [8923, 8951, 8963, 8971, 8999, 9007, 9011]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8890_9041_eq : (List.range' 8890 151).filter (sieve 4) = p8890_9041 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8739_9041 := p8739_8890 ++ p8890_9041

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8739_9041_eq : (List.range' 8739 302).filter (sieve 4) = p8739_9041 := by
  have join := List.range'_append_1 (s:=8739) (m:=151) (n:=151)
  change (List.range' 8739 (151+151)).filter _ = _
  rw [← join,List.filter_append,p8739_8890_eq,p8890_9041_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8438_9041 := p8438_8739 ++ p8739_9041

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8438_9041_eq : (List.range' 8438 603).filter (sieve 4) = p8438_9041 := by
  have join := List.range'_append_1 (s:=8438) (m:=301) (n:=302)
  change (List.range' 8438 (301+302)).filter _ = _
  rw [← join,List.filter_append,p8438_8739_eq,p8739_9041_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9041_9191 : List ℕ := [9043, 9059, 9067, 9091, 9103, 9127, 9151, 9187]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9041_9191_eq : (List.range' 9041 150).filter (sieve 4) = p9041_9191 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9191_9342 : List ℕ := [9199, 9203, 9227, 9239, 9283, 9311, 9319, 9323]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9191_9342_eq : (List.range' 9191 151).filter (sieve 4) = p9191_9342 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9041_9342 := p9041_9191 ++ p9191_9342

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9041_9342_eq : (List.range' 9041 301).filter (sieve 4) = p9041_9342 := by
  have join := List.range'_append_1 (s:=9041) (m:=150) (n:=151)
  change (List.range' 9041 (150+151)).filter _ = _
  rw [← join,List.filter_append,p9041_9191_eq,p9191_9342_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9342_9493 : List ℕ := [9343, 9371, 9391, 9403, 9419, 9431, 9439, 9463, 9467, 9479, 9491]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9342_9493_eq : (List.range' 9342 151).filter (sieve 4) = p9342_9493 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9493_9644 : List ℕ := [9511, 9539, 9547, 9551, 9587, 9619, 9623, 9631, 9643]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9493_9644_eq : (List.range' 9493 151).filter (sieve 4) = p9493_9644 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9342_9644 := p9342_9493 ++ p9493_9644

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9342_9644_eq : (List.range' 9342 302).filter (sieve 4) = p9342_9644 := by
  have join := List.range'_append_1 (s:=9342) (m:=151) (n:=151)
  change (List.range' 9342 (151+151)).filter _ = _
  rw [← join,List.filter_append,p9342_9493_eq,p9493_9644_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9041_9644 := p9041_9342 ++ p9342_9644

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9041_9644_eq : (List.range' 9041 603).filter (sieve 4) = p9041_9644 := by
  have join := List.range'_append_1 (s:=9041) (m:=301) (n:=302)
  change (List.range' 9041 (301+302)).filter _ = _
  rw [← join,List.filter_append,p9041_9342_eq,p9342_9644_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8438_9644 := p8438_9041 ++ p9041_9644

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8438_9644_eq : (List.range' 8438 1206).filter (sieve 4) = p8438_9644 := by
  have join := List.range'_append_1 (s:=8438) (m:=603) (n:=603)
  change (List.range' 8438 (603+603)).filter _ = _
  rw [← join,List.filter_append,p8438_9041_eq,p9041_9644_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7233_9644 := p7233_8438 ++ p8438_9644

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7233_9644_eq : (List.range' 7233 2411).filter (sieve 4) = p7233_9644 := by
  have join := List.range'_append_1 (s:=7233) (m:=1205) (n:=1206)
  change (List.range' 7233 (1205+1206)).filter _ = _
  rw [← join,List.filter_append,p7233_8438_eq,p8438_9644_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4822_9644 := p4822_7233 ++ p7233_9644

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4822_9644_eq : (List.range' 4822 4822).filter (sieve 4) = p4822_9644 := by
  have join := List.range'_append_1 (s:=4822) (m:=2411) (n:=2411)
  change (List.range' 4822 (2411+2411)).filter _ = _
  rw [← join,List.filter_append,p4822_7233_eq,p7233_9644_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_9644 := p0_4822 ++ p4822_9644

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_9644_eq : (List.range' 0 9644).filter (sieve 4) = p0_9644 := by
  have join := List.range'_append_1 (s:=0) (m:=4822) (n:=4822)
  change (List.range' 0 (4822+4822)).filter _ = _
  rw [← join,List.filter_append,p0_4822_eq,p4822_9644_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def primes := p0_9644

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem length_primes : primes.length = 600 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem exact_prime (i : ℕ) (hi : i<600) :
    OMA.S_oeis_a225128.q i = primes[i]'(length_primes ▸ hi) := by
  apply prefix_get 4 9644 _ rfl
  rw [filter_sieve _ _ (by decide)]
  simpa only [primes,List.range_eq_range'] using p0_9644_eq
end Mod4
end PrimeReciprocal
/-! Integer verification of the endpoint signs -/

namespace PrimeReciprocal
namespace Certificate

def eval (x : ℚ) : List ℕ → ℚ
  | [] => 0
  | a::as => a + x*eval x as

def scaledEval (z : ℤ) (d : ℕ) : List ℕ → ℤ × ℕ
  | [] => (0,1)
  | a::as =>
    let (s,b) := scaledEval z d as
    (a*(b*d : ℕ) + z*s,b*d)

theorem scaledEval_correct (z : ℤ) (d : ℕ) (hd : 0 < d) (xs : List ℕ) :
    0 < (scaledEval z d xs).2 ∧
    ((scaledEval z d xs).1 : ℚ) = (scaledEval z d xs).2 * eval ((z:ℚ)/d) xs := by
  induction xs with
  | nil => simp [scaledEval,eval]
  | cons a as ih =>
    simp only [scaledEval,eval]
    refine ⟨Nat.mul_pos ih.1 hd,?_⟩
    push_cast
    rw [ih.2]
    field_simp

theorem sign_guard (z : ℤ) (d : ℕ) (hd : 0 < d) (xs : List ℕ) (s : ℤ)
    (margin : ((scaledEval z d xs).2 : ℤ) < 10^12*s*(scaledEval z d xs).1) :
    (1:ℚ)/10^12 < s*eval ((z:ℚ)/d) xs := by
  obtain ⟨hb,hv⟩ := scaledEval_correct z d hd xs
  have hm : ((scaledEval z d xs).2 : ℚ) < (10:ℚ)^12*s*(scaledEval z d xs).1 := by exact_mod_cast margin
  rw [hv] at hm
  have pos : 0 < ((scaledEval z d xs).2 : ℚ) := by exact_mod_cast hb
  apply (mul_lt_mul_iff_left₀ pos).mp
  linarith only [hm]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem endpoint_4_0 : (1:ℚ)/10^12 < (1:ℤ)*eval ((-50000000000:ℚ)/68540970293) Mod4.primes := by
  apply sign_guard (-50000000000) 68540970293 (by decide) _ (1)
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem endpoint_4_1 : (1:ℚ)/10^12 < (-1:ℤ)*eval ((-20000000000:ℚ)/27416388117) Mod4.primes := by
  apply sign_guard (-20000000000) 27416388117 (by decide) _ (-1)
  decide +kernel

end Certificate
end PrimeReciprocal
/-! Analytic bound on all coefficients beyond the prime table -/

namespace PrimeReciprocal
open Finset
theorem polynomial_tail (q : ℕ → ℕ) {R x : ℝ} (hR : 0<R) (hx : |x|≤R)
    (ratio : R*(602/601)^2 < 1)
    (bound : ∀ n, 600 ≤ n → (q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    Summable (fun i : ℕ => (q (i+600) : ℝ) * x^(i+600)) ∧
    ‖∑' i : ℕ, (q (i+600) : ℝ) * x^(i+600)‖ ≤
      10^10*601^2*R^600/(1-R*(602/601)^2) := by
  let r := R*(602/601)^2
  let C := 10^10*601^2*R^600
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hs := summable_geometric_of_lt_one hr ratio
  have maj (i : ℕ) : (10:ℝ)^10*((i:ℝ)+601)^2*R^(i+600) ≤ C*r^i := by
    induction i with
    | zero => simp [C]
    | succ i ih =>
      have hl : (i:ℝ)+602 ≤ ((i:ℝ)+601)*(602/601) := by linarith [Nat.cast_nonneg (α:=ℝ) i]
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)+602) hl 2
      have step := mul_le_mul_of_nonneg_right ih hr
      simp only [Nat.cast_succ,pow_succ r]
      rw [show i+1+600=i+600+1 by omega,pow_succ R]
      dsimp only [r] at step
      calc
        _ ≤ (10:ℝ)^10 * (((i:ℝ)+601)*(602/601))^2 * (R^(i+600)*R) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          convert hsq using 1 <;> ring
        _ = (10:ℝ)^10 *((i:ℝ)+601)^2*R^(i+600)*(R*(602/601)^2) := by ring
        _ ≤ _ := by simpa [mul_assoc] using step
  have hb (i : ℕ) : ‖(q (i+600):ℝ)*x^(i+600)‖ ≤ C*r^i := by
    rw [norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),norm_pow,Real.norm_eq_abs]
    refine le_trans (mul_le_mul (bound (i+600) (by omega))
      (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity) (by positivity)) ?_
    simpa only [Nat.cast_add,Nat.cast_ofNat,add_assoc,show (600:ℝ)+1=601 by norm_num] using maj i
  have hsn := (hs.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hsn.of_norm,(norm_tsum_le_tsum_norm hsn).trans ?_⟩
  apply (hsn.tsum_mono (hs.mul_left C) hb).trans_eq
  rw [tsum_mul_left,tsum_geometric_of_lt_one hr ratio,div_eq_mul_inv]

end PrimeReciprocal
/-! Absolute convergence of a divided series at a zero -/

namespace PrimeReciprocal
open PowerSeries Finset

theorem summable_linear_factor (F : PowerSeries ℝ) (at_one : HasSum (fun n => coeff n F) 0)
    {A r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (bound : ∀ n, ‖coeff n F‖ ≤ A * r^n) :
    ∃ D : PowerSeries ℝ, (1-X)*D = F ∧ Summable (fun n => ‖coeff n D‖) := by
  let D : PowerSeries ℝ := mk (fun n => ∑ i ∈ range (n+1), coeff i F)
  have eq_coeff (n : ℕ) : coeff n D = ∑ i ∈ range (n+1), coeff i F := coeff_mk _ _
  refine ⟨D, ?_, ?_⟩
  · ext n
    cases n with
    | zero => simp only [sub_mul,one_mul,map_sub,coeff_zero_X_mul,sub_zero,eq_coeff,Nat.zero_add,Finset.sum_range_one]
    | succ n => simp [sub_mul,coeff_succ_X_mul,eq_coeff,Finset.sum_range_succ]
  have hs := summable_geometric_of_lt_one hr hr'
  have tail_bound (n : ℕ) :
      ‖coeff n D‖ ≤ (A / (1-r)) * r^(n+1) := by
    have split := at_one.summable.sum_add_tsum_nat_add (n+1)
    rw [at_one.tsum_eq,←eq_coeff] at split
    have neg : coeff n D = -(∑' i, coeff (i+(n+1)) F) := eq_neg_of_add_eq_zero_left split
    have s : Summable (fun i : ℕ => (A * r^(n+1)) * r^i) := hs.mul_left _
    have h (i : ℕ) : ‖coeff (i+(n+1)) F‖ ≤ (A * r^(n+1)) * r^i := by
      simpa [pow_add,mul_comm,mul_assoc,mul_left_comm] using bound (i+(n+1))
    rw [neg,norm_neg]
    calc
      _ ≤ ∑' i, ‖coeff (i+(n+1)) F‖ := norm_tsum_le_tsum_norm (s.of_nonneg_of_le (fun _ => norm_nonneg _) h)
      _ ≤ ∑' i : ℕ, (A*r^(n+1))*r^i := (s.of_nonneg_of_le (fun _ => norm_nonneg _) h).tsum_mono s h
      _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hr hr'];ring
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) tail_bound
  simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using hs.mul_left ((A/(1-r))*r)

end PrimeReciprocal
/-! Endpoint signs for the complete infinite series -/
namespace PrimeReciprocal
open Finset Certificate

set_option maxHeartbeats 3000000 in
private theorem eval_range (x : ℚ) (q : ℕ → ℕ) (l n : ℕ) :
    eval x ((List.range' l n).map q) = ∑ i ∈ range n, (q (l+i) : ℚ)*x^i := by
  induction n generalizing l with
  | zero => simp [eval]
  | succ n ih =>
    simp only [List.range'_succ, List.map_cons, eval]
    rw [ih, sum_range_succ',mul_sum]
    simp only [Nat.add_zero,pow_zero,mul_one]
    rw [add_comm]
    apply congrArg₂ (·+·) _ rfl
    apply sum_congr rfl
    intro i _
    rw [show l+(i+1)=l+1+i by omega,pow_succ]
    ring

set_option maxHeartbeats 3000000 in
theorem eval_prefix (x : ℚ) (q : ℕ → ℕ) (xs : List ℕ) (N : ℕ)
    (hl : xs.length=N) (h : ∀ (i : ℕ) (hi : i<N), q i=xs[i]'(hl ▸ hi)) :
    eval x xs = ∑ i ∈ range N, (q i:ℚ)*x^i := by
  have e : (List.range' 0 N).map q = xs := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simpa using h i (hl ▸ hj)
  rw [← e,eval_range]
  simp

set_option maxHeartbeats 3000000 in
theorem full_sign (q : ℕ → ℕ) (xs : List ℕ) (hl : xs.length=600)
    (data : ∀ i (hi : i<600), q i=xs[i]'(hl ▸ hi))
    (growth : ∀ n, 600 ≤ n → (q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2)
    (R : ℝ) (x : ℚ) (s : ℤ) (sg : s=1 ∨ s= -1) (hr : 0<R) (hx : |(x:ℝ)|≤R)
    (hratio : R*(602/601)^2 < 1)
    (tail_size : 10^10*601^2*R^600/(1-R*(602/601)^2) ≤ (1:ℝ)/10^12)
    (margin : (1:ℚ)/10^12 < s*eval x xs) :
    0 < (s:ℝ) * ∑' n, (q n:ℝ)*(x:ℝ)^n := by
  obtain ⟨hs,bd⟩ := polynomial_tail q hr hx hratio growth
  have sum : Summable (fun n : ℕ => (q n:ℝ)*(x:ℝ)^n) := (summable_nat_add_iff 600).1 hs
  have split := sum.sum_add_tsum_nat_add 600
  rw [eval_prefix x q xs 600 hl data] at margin
  have finite : (1:ℝ)/10^12 < (s:ℝ)*∑ i ∈ range 600,(q i:ℝ)*(x:ℝ)^i := by
    have hcast := (Rat.cast_lt (K:=ℝ)).2 margin
    push_cast at hcast
    exact hcast
  have lim := bd.trans tail_size
  rw [Real.norm_eq_abs,abs_le] at lim
  rw [←split]
  rcases sg with rfl|rfl <;> push_cast at * <;> linarith

set_option maxHeartbeats 3000000 in
private theorem four_size : 10^10*601^2*(0.74:ℝ)^600/(1-0.74*(602/601)^2) ≤ 1/10^12 := by
  have h := (Rat.cast_le (K:=ℝ)).2 (by decide +kernel :
    10^10*601^2*(74/100:ℚ)^600/(1-(74/100)*(602/601)^2) ≤ 1/10^12)
  push_cast at h
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 3000000 in
theorem full_sign_4_0
    (growth : ∀ n, 600 ≤ n → (OMA.S_oeis_a225128.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    0 < ((1:ℤ):ℝ) * ∑' n, (OMA.S_oeis_a225128.q n : ℝ) * (((-50000000000/68540970293 : ℚ)):ℝ)^n := by
  apply full_sign _ _ Mod4.length_primes Mod4.exact_prime growth 0.74 ((-50000000000:ℚ)/68540970293) (1)
  all_goals first | exact four_size | exact Certificate.endpoint_4_0 | norm_num

set_option maxHeartbeats 3000000 in
theorem full_sign_4_1
    (growth : ∀ n, 600 ≤ n → (OMA.S_oeis_a225128.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    0 < ((-1:ℤ):ℝ) * ∑' n, (OMA.S_oeis_a225128.q n : ℝ) * (((-20000000000/27416388117 : ℚ)):ℝ)^n := by
  apply full_sign _ _ Mod4.length_primes Mod4.exact_prime growth 0.74 ((-20000000000:ℚ)/27416388117) (-1)
  all_goals first | exact four_size | exact Certificate.endpoint_4_1 | norm_num

end PrimeReciprocal
/-! Intermediate-value construction of a negative root -/
namespace PrimeReciprocal
open PowerSeries Set

set_option maxHeartbeats 1500000 in
theorem root_factor (q : ℕ → ℕ) (a b R : ℝ) (hab : a≤b)
    (inside : ∀ t ∈ Icc a b, |t|<R) (hR : 0<R)
    (growth : ∀ n, 600 ≤ n → (q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2)
    (ratio : R*(602/601)^2<1)
    (sa : (∑' n, (q n : ℝ)*a^n) ≤ 0) (sb : 0 ≤ ∑' n, (q n : ℝ)*b^n) :
    ∃ t ∈ Icc a b, ∃ D : PowerSeries ℝ,
      (1-X)*D = rescale t (PowerSeries.map (Rat.castHom ℝ) (PowerSeries.mk fun n => (q n : ℚ))) ∧
      Summable (fun n => ‖coeff n D‖) := by
  let u (n : ℕ) := (q n:ℝ)*R^n
  have su : Summable u := (summable_nat_add_iff 600).1
    (polynomial_tail q hR (abs_le.mpr ⟨by linarith,le_rfl⟩ : |R|≤R) ratio growth).1
  have un (n : ℕ) : 0≤u n := by dsimp [u]; positivity
  let f (t : ℝ) := ∑' n, (q n:ℝ)*t^n
  have cont : ContinuousOn f (Icc a b) := by
    apply continuousOn_tsum (u:=u) (fun i => (continuous_const.mul (continuous_id.pow i)).continuousOn) su
    intro n x hx
    change ‖(q n:ℝ)*x^n‖ ≤ (q n:ℝ)*R^n
    simp only [norm_mul,norm_pow,Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (inside x hx).le n) (Nat.cast_nonneg _)
  obtain ⟨t,ht,zero⟩ := intermediate_value_Icc hab cont (show 0∈Icc (f a) (f b) from ⟨sa,sb⟩)
  let F := rescale t (PowerSeries.map (Rat.castHom ℝ) (PowerSeries.mk fun n => (q n:ℚ)))
  have fc (n : ℕ) : coeff n F = (q n:ℝ)*t^n := by simp [F,coeff_map,mul_comm]
  have sumt : Summable (fun n : ℕ => (q n:ℝ)*t^n) := (summable_nat_add_iff 600).1 (polynomial_tail q hR (inside t ht).le ratio growth).1
  have zer : HasSum (fun n => coeff n F) 0 := by
    simpa only [fc] using (show HasSum (fun n => (q n:ℝ)*t^n) 0 from zero ▸ sumt.hasSum)
  have bd (n : ℕ) : ‖coeff n F‖ ≤ (∑' i, u i) * (|t|/R)^n := by
    rw [fc,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),norm_pow,Real.norm_eq_abs]
    have h : u n ≤ ∑' i, u i := su.le_tsum n (fun j _ => un j)
    calc
      _ = u n * (|t|/R)^n := by dsimp [u];rw [div_pow];field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  exact ⟨t,ht,summable_linear_factor F zer (by positivity) ((div_lt_one hR).2 (inside t ht)) bd⟩
end PrimeReciprocal
/-! Location of the root in the registered interval -/
namespace PrimeReciprocal
open Set

theorem factor_4_of_growth (growth : ∀ n, 600 ≤ n → (OMA.S_oeis_a225128.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    PrimeReciprocal.Transfer.H1 := by
  let a : ℝ := (((-20000000000/27416388117:ℚ)):ℝ)
  let b : ℝ := (((-50000000000/68540970293:ℚ)):ℝ)
  have minus := full_sign_4_1 growth
  have plus := full_sign_4_0 growth
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul,one_mul,Left.neg_pos_iff] at minus plus
  have inside : ∀ t ∈ Icc a b, |t| < 0.74 := by
    intro t ht
    rcases ht with ⟨l,h⟩
    norm_num [a,b] at l h
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨t,⟨l,h⟩,D,fac,sd⟩ := root_factor OMA.S_oeis_a225128.q a b 0.74 (by norm_num [a,b])
    inside (by norm_num) growth (by norm_num) minus.le plus.le
  norm_num [a,b] at l h
  have neg : t < 0 := by linarith
  refine ⟨t⁻¹,?_,?_,D,?_,sd⟩
  · rw [inv_eq_one_div,lt_div_iff_of_neg neg];linarith
  · rw [inv_eq_one_div,div_le_iff_of_neg neg];linarith
  · simpa only [inv_inv] using fac

end PrimeReciprocal
/-! Absolute summability of an approximate inverse -/

namespace PrimeReciprocal
open PowerSeries Finset

end PrimeReciprocal
/-! Summable geometric tails -/

namespace PrimeReciprocal
open PowerSeries Finset

end PrimeReciprocal
/-! Inverting the quotient by the linear factor -/

namespace PrimeReciprocal
open PowerSeries Finset

end PrimeReciprocal

namespace PrimeReciprocal

end PrimeReciprocal
/-! Kronecker substitution for polynomial identities -/

namespace PrimeReciprocal.Packed

def mass : List ℤ → ℤ
  | [] => 0
  | a::as => |a| + mass as

def plus : List ℤ → List ℤ → List ℤ
  | [],bs => bs
  | a::as,[] => a::as
  | a::as,b::bs => (a+b)::plus as bs

end PrimeReciprocal.Packed
/-! Exact weighted absolute coefficient bounds -/
namespace PrimeReciprocal.Packed

end PrimeReciprocal.Packed
/-! Explicit multiplier, residual and coefficient identities -/

namespace PrimeReciprocal.Data4

open Packed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h0 : List ℤ := [33333333333333333333333333333333333333333333333333333333333333333, -32083797582649627312953691590838169196188062111111111111111111111, -47360027862706425158663608510266494097783410629629629629629629629, 17036211704919181073267511245917328836406408098765432098765432099, 81544103986337553837293529483589560427226391226337448559670781892, -51257505399814565262595731713069864718059443495198902606310013718, -70441865291140894582215771427215361189093638769090077732053040693, 132284088204519426693082521849203918222788754629477213839353757048, -1039811118875219707412429132847192277436189725143524869176446680, -101806840329322484029565858983563881590795893764839370692137038732, -103358436151890360477816993394913592957100612012644865563627947405, 396135339781960074783816140682628268267984453070854525714049160670, -387491910216706410831406600633900597079678402157196502841645011701, -120886947804762916061159684345627969892402429539631137061519738057, 355447202852917153292195252518848862444100164492062844926097855406, 499796335912507699252314255423485882745545902029543760139128831650, -916183480997432791553935806456924601667944586421908852631694448130, -451821661307360513353453867063306018019036061902410989936053691780, 1923696040981312133644337812829838220070251407551654670833202457016, -1387267506204940093972279943363675113445252065255787922747449506008, -304988690471249382710464554890775355489051533206285529286061144836, -719202131396123044311811426321392132672865301646962424595036242141, 4894560130955265081719069050312145190493303496845968634077595506877, -6357650924234838351615622658038599967977836580224724467400985749550, 1855212395707599590695200774849715551766643633225501999068067979321, 2935462135172765054055210227572356784619331017579120432720365198287, 719201144058743851481648983340855680448489138113970996948245246146, -7656195421572081073854434523990249204469139020505725615140032239502, -1101420548887040495400969130461712995809471156132834335353148492386, 23749091438490336789446075313689452555377894273914916332575154736719, -32179591044218584407147392073579428343382138049187333692999340640335, 18421595918855146655790821659838638804461614725657045946620970284248]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h32 : List ℤ := [-16930396894737853539886223065181648995270772269644034747108153178490, 56293067348954919237953991177617990978532225902160418695233174469954, -94217292276176352823693820896799473100095449878198171078849516940134, 62235495464745775069474616713336099497954198566229369266130110318564, 13643070125022270015509610486332922019613957717025262722009092350840, -31134085353204037700788337678033341705763150421530844965353608857443, -15155376728690718472243901063033043624399173709551495750862486947360, -42060077072554163246838583529373933689782155557210386399503957441747, 306728350798531443902556801319639413563148337388940466546198572263203, -563440919778018235018270434365167413964888683137770378240005126130613, 560694488699105967195104423195069853269300494810425565680692569324642, -493676721770292210945526177019189517749080357690013012821606672924653, 780272602378228024846014592156247468033326118086421055148702113511939, -1270475377328877610182156566313749498068836963722851978700639915738346, 1158335689318575397388727643121501634851028715680860899185720701110499, -158364528308563603187452904021826693844399622598203204391819811684895, -803304212671626841814687059945023259290782334165983250230132418138524, 1058990399242436968114795243487359798005057520425144259103494775339496, -1849786909922326489411669704574276442073005955394588196935127337207725, 4938700003736826293306513482320126349130609881348386110175806227583433, -9328516854623440546179544439454640007383159022458965940486444264938216, 11675133234247523956474354088387768282478710457770760335915826128018332, -11565244791854400003397133369650225258191587077725692706055309408927932, 13062629132836674157280622921473296026433931176955750775534772186537926, -17351975822907694338758970129344778349054715293870716388496149856515184, 17051444208936235797474662275711955250080172997629619430656362328094912, -4407856597147263871691177219763857333613211042583743597441097187465214, -15969695035372592309383854374168847897417811144229728358233872690667045, 33304964858454293597719330486322509421478082114769511842992830314827009, -52457569266407507354586749019487446450249026085631329638159411075795792, 93778508645010511705783225591111250954203121776423911078704949608342154, -159319322311937330515341003719875321697390705161223225220953507917578671]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h64 : List ℤ := [215282732957948699624563997204831808520515019384892993508121084706867872, -233205546801274487754334397672096008364520565667664232756243751568945112, 234848528801696962658144779875870694664104202276302199804790863510700621, -248230992077351719378781229932933376317965861324483849546395589089146368, 218407491992301636738445352704265083366385850568604952719733066454566246, -33003287556777109890693092551200760866938666111004188824299014295863854, -329245414507907186647875103496198754448388428977417952969059900073269478, 760535798715692352229266761700088400384209758064188970419925994360773084, -1221649094561769847896203835402737439339636982588312590348353906935790456, 1877569654252502653844941333810537613082920381853335802615777394625462145, -2840057062755159111240880485353515126413374179669847191540784982684436977, 3816428007924722066138328523089471762602542262127296761136780714543653257, -4302244158152053840159015107738549308957585689996484593846933828393245923, 4174679300030988674385951529065115723424435710521248107543769940927949778, -3657566436896561686014168539659680825686005297198259336282618514471579840, 2391498960829982494988488126938953856678630162018258822243653561955026321, 929526178828754100861787852177810072805177744953812523307371879188061499, -7258609948531519306494004635872255297648770622000516631245957069661149275, 15917618296158099396941094083123858413117072669565766002120074542776815789, -25760437400726381065914365896487717761743399727996730716567522352600942396, 37370564560038672924025488720716315053890748806466251105620606682804724148, -51946582762715316553241115505345518887731038384134370056525880651436751745, 66974449941961927269402903213094321009140809102237012728308782081552717761, -75371366476450564922099871067136368550440040586762181263792353655884828721, 71145372126582804253729228644349141531043437554063329213701223628874087521, -53025367416668016118864400063458722986957521019223010419635744440954150229, 17583316338888732823302489290172767316043209544854541176241558567111324860, 48984981271898563070500484612052725754634748161391016979579888127931749280, -162919194424423170274725688982711412029310923105954524896362547883949788880, 324212963865026405811540685987179118202133327614970578620540639807185981265, -515972943527443393148260571883831103520311524425872829375788760417649568368, 726914101060205439748168356254151777104317857763092527595980642272664412831]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h96 : List ℤ := [-955881116089355948327111287261768064148858891110735691451956645586419634437, 1171602824433731955889439204745667486448172008745868712489624613514733790497, -1278238590681335206650218292614691172423557499624905210508383249098980326072, 1152677761247283737061465709879239731176110375652342484945293240538249621304, -710260871904824117684033451234097464622393574512018296385094321073924736233]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h : List ℤ := h0 ++ h32 ++ h64 ++ h96

end PrimeReciprocal.Data4

namespace PrimeReciprocal
namespace Absolute
open PowerSeries Finset
abbrev PS := PowerSeries ℝ
noncomputable def mass (F : PS) := ∑' n, ‖coeff n F‖

end Absolute
end PrimeReciprocal
/-! The omitted prime tail at the fixed radius -/
namespace PrimeReciprocal
open PowerSeries Absolute Finset
noncomputable section

end
end PrimeReciprocal
namespace PrimeReciprocal
open PowerSeries Absolute
noncomputable section

end
end PrimeReciprocal
/-! Transfer from the fixed radius to the negative reciprocal root -/
namespace PrimeReciprocal
open PowerSeries Absolute
noncomputable section

end
end PrimeReciprocal

namespace PrimeReciprocal
open PowerSeries Absolute
noncomputable section

end
end PrimeReciprocal

namespace KimberlingGrowth
open Finset

def primes (m x : ℕ) := (range (x+1)).filter (fun p => Nat.Prime p ∧ p % m = m-1)

end KimberlingGrowth

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

def char (m d : ℕ) : ℝ :=
  let c := if m = 6 then 3 else 4
  if d%c = 1 then 1 else if d%c = c-1 then -1 else 0

noncomputable def H (m t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, char m j / j
noncomputable def S (m t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, char m j * (Real.log j / j)
noncomputable def D (m t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, char m j * (Λ j / j)
noncomputable def A (t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, Λ j / j

end KimberlingGrowth

namespace KimberlingGrowth
open Finset

private def state (m i : ℕ) : ℝ :=
  if m=6 then (if i%3=1 then 1 else 0)
  else if i%4=1 ∨ i%4=2 then 1 else 0

private theorem state_range (m i : ℕ) : state m i=0 ∨ state m i=1 := by
  unfold state
  split_ifs <;> simp

private theorem transit (m i : ℕ) : char m (i+1) = state m (i+1) - state m i := by
  by_cases h : m=6
  · simp only [char,state,if_pos h]
    split_ifs <;> norm_num <;> omega
  · simp only [char,state,if_neg h]
    split_ifs <;> norm_num <;> omega

theorem char_mul (m a b : ℕ) : char m (a*b) = char m a * char m b := by
  by_cases h : m=6
  · simp only [char, if_pos h, Nat.mul_mod a b 3]
    have := Nat.mod_lt a (by decide : 0<3)
    have := Nat.mod_lt b (by decide : 0<3)
    interval_cases a%3 <;> interval_cases b%3 <;> norm_num
  · simp only [char, if_neg h, Nat.mul_mod a b 4]
    have := Nat.mod_lt a (by decide : 0<4)
    have := Nat.mod_lt b (by decide : 0<4)
    interval_cases a%4 <;> interval_cases b%4 <;> norm_num

theorem char_abs (m j : ℕ) : |char m j| ≤ 1 := by
  by_cases h : m=6 <;> simp only [char,h,if_false,if_true] <;> split_ifs <;> norm_num

private theorem weight_bounds (m s t : ℕ) (w : ℕ → ℝ)
    (hw : ∀ j, s < j → 0 ≤ w j) (down : ∀ j, s < j → w (j+1) ≤ w j) :
    -state m s * w (s+1) ≤ ∑ j ∈ Ioc s t, char m j*w j ∧
    ∑ j ∈ Ioc s t, char m j*w j ≤ (1-state m s)*w (s+1) := by
  by_cases hst : s < t
  · rw [← insert_Ioc_add_one_left_eq_Ioc hst, sum_insert (by simp),transit]
    obtain ⟨L,U⟩ := weight_bounds m (s+1) t w (fun j h => hw j (by omega))
      (fun j h => down j (by omega))
    have hw' := down (s+1) (by omega)
    rcases state_range m (s+1) with z|o
    · rw [z] at L U ⊢
      constructor <;> nlinarith
    · rw [o] at L U ⊢
      constructor <;> nlinarith
  · rw [Ioc_eq_empty_of_le (by omega),sum_empty]
    rcases state_range m s with eqs|eqs <;> rw [eqs] <;> have := hw (s+1) (by omega) <;> constructor <;> linarith
termination_by t-s

private theorem difference_sum (f : ℕ → ℝ) {s t : ℕ} (h : s≤t) :
    (∑ j ∈ Ioc 0 t, f j) - ∑ j ∈ Ioc 0 s, f j = ∑ j ∈ Ioc s t, f j := by
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le s) h,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  ring

theorem H_error (m : ℕ) {s t : ℕ} (hst : s ≤ t) :
    |H m t - H m s| ≤ 1/((s:ℝ)+1) := by
  let w : ℕ → ℝ := fun j => 1/j
  have ⟨lo,hi⟩ := weight_bounds m s t w (fun j _ => by dsimp [w]; positivity)
    (fun j hj => by dsimp [w]; apply one_div_le_one_div_of_le (by exact_mod_cast (show 0<j by omega)); exact_mod_cast Nat.le_succ j)
  have interval : H m t - H m s = ∑ j ∈ Ioc s t, char m j*w j := by
    rw [H,H,difference_sum _ hst]
    simp only [w,div_eq_mul_inv, one_mul]
  rw [interval,abs_le]
  have : (0:ℝ) ≤ 1/((s:ℝ)+1) := by positivity
  rcases state_range m s with eqs|eqs <;> rw [eqs] at lo hi <;> dsimp [w] at lo hi ⊢ <;> push_cast at lo hi <;> constructor <;> linarith

theorem H_lower (m t : ℕ) (ht : 3≤t) : 1/2 ≤ H m t := by
  let w : ℕ → ℝ := fun j => 1/j
  have ⟨lo,_⟩ := weight_bounds m 3 t w (fun j _ => by dsimp [w]; positivity)
    (fun j hj => by dsimp [w]; apply one_div_le_one_div_of_le (by exact_mod_cast (show 0<j by omega)); exact_mod_cast Nat.le_succ j)
  have first : (1/2:ℝ) ≤ H m 3 := by
    rw [H,show Ioc 0 3 = ({1,2,3} : Finset ℕ) by decide]
    by_cases h : m=6 <;> norm_num [char,h]
  have z : state m 3=0 := by simp [state]
  rw [z,neg_zero, zero_mul] at lo
  have eq := difference_sum (fun j => char m j / j) ht
  change H m t - H m 3 = _ at eq
  simp only [w,one_div,←div_eq_mul_inv] at lo
  linarith

theorem S_abs (m t : ℕ) (ht : 2≤t) : |S m t| ≤ 1 := by
  let w : ℕ → ℝ := fun j => Real.log j / j
  have hlog : Real.log (3:ℝ) ≤ 3/2 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) ≤2^2)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_lt_d9]
  have bounds := weight_bounds m 2 t w (fun j hj => div_nonneg
    (Real.log_nonneg (by exact_mod_cast (by omega : 1≤j))) (Nat.cast_nonneg _))
    (fun j hj => by
      apply Real.log_div_self_antitoneOn
      · exact Real.exp_one_lt_d9.le.trans (le_trans (by norm_num : (2.7182818286:ℝ) ≤ 3) (by exact_mod_cast (show 3≤j by omega)))
      · exact Real.exp_one_lt_d9.le.trans (le_trans (by norm_num : (2.7182818286:ℝ) ≤ 3) (by exact_mod_cast (show 3≤j+1 by omega)))
      · exact_mod_cast Nat.le_succ j)
  have small : |S m 2| ≤ 1/2 := by
    rw [S,show Ioc 0 2 = ({1,2} : Finset ℕ) by decide]
    by_cases h : m=6 <;> norm_num [char,h,abs_of_nonneg (by positivity : 0≤Real.log 2 / 2)] <;> linarith [Real.log_two_lt_d9]
  have eq := difference_sum (fun j => char m j*w j) ht
  change S m t - S m 2 = _ at eq
  rcases bounds with ⟨L,U⟩
  rcases state_range m 2 with eqs|eqs <;> rw [eqs] at L U <;>
    norm_num only [w,Nat.cast_ofNat] at L U <;> rw [abs_le] at small ⊢ <;>
    constructor <;> linarith

end KimberlingGrowth

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction
open Real

theorem psi_bound (t : ℕ) (ht : 16^4≤t) : Chebyshev.psi t ≤ 2*t := by
  have h1 : (1:ℝ)≤t := by exact_mod_cast (by omega : 1≤t)
  have hpos : (0:ℝ)<t := by linarith
  let u := Real.sqrt (Real.sqrt t)
  have hu : 0<u := Real.sqrt_pos.2 (Real.sqrt_pos.2 hpos)
  have hu4 : u^4=(t:ℝ) := by
    dsimp [u]
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hpos.le]
  have u16 : (16:ℝ)≤u := by
    by_contra! h
    have := pow_lt_pow_left₀ h hu.le (by decide : (4:ℕ)≠0)
    rw [hu4] at this
    exact (not_lt_of_ge (by exact_mod_cast ht)) this
  have hlog : Real.log t ≤ 4*u := by
    rw [←hu4,Real.log_pow]
    have := Real.log_le_sub_one_of_pos hu
    norm_num; linarith
  have log4 : Real.log (4:ℝ) ≤ 3/2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  refine (Chebyshev.psi_le h1).trans ?_
  have su : Real.sqrt t = u^2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  rw [su,←hu4] at *
  have z1 := mul_le_mul_of_nonneg_right log4 (pow_nonneg hu.le 4)
  have z2 := mul_le_mul_of_nonneg_left hlog (show 0≤ 2*u^2 by positivity)
  have z3 := mul_nonneg (sub_nonneg.mpr u16) (pow_nonneg hu.le 3)
  nlinarith only [z1,z2,z3]

private theorem log_fact (t : ℕ) : (∑ j ∈ Ioc 0 t, Real.log j) = Real.log t.factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_Ioc_succ_top (by omega : 0≤t),ih,Nat.factorial_succ,Nat.cast_mul,Real.log_mul] <;>
      first | positivity | ring

private theorem factorial_sum (t : ℕ) :
    Real.log t.factorial = ∑ d ∈ Ioc 0 t, Λ d * (t / d : ℕ) := by
  rw [← log_fact]
  simpa only [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply] using
    ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (ArithmeticFunction.vonMangoldt) t

theorem ordinary_bounds (t : ℕ) (ht : 16^4 ≤ t) :
    Real.log t - 1 ≤ A t ∧ A t ≤ Real.log t + 2 := by
  have htpos : 0 < t := by omega
  have htr : (0:ℝ)<t := by positivity
  have p := psi_bound t ht
  rw [Chebyshev.psi,Nat.floor_natCast] at p
  have blo : Real.log t.factorial ≤ A t * t := by
    rw [factorial_sum,A,sum_mul]
    apply sum_le_sum
    intro d hd
    have hd0 : (0:ℝ)<d := by exact_mod_cast (mem_Ioc.mp hd).1
    have fl : ((t/d:ℕ):ℝ) ≤ t/d := (le_div_iff₀ hd0).mpr (by exact_mod_cast Nat.div_mul_le_self t d)
    calc _ ≤ Λ d * ((t:ℝ)/d) := mul_le_mul_of_nonneg_left fl ArithmeticFunction.vonMangoldt_nonneg
         _ = _ := by ring
  have bup : A t * t ≤ Real.log t.factorial + ∑ d ∈ Ioc 0 t, Λ d := by
    rw [factorial_sum,A,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    have hd0 : 0<d := (mem_Ioc.mp hd).1
    have hdr : (0:ℝ)<d := by positivity
    have hfloor : (t:ℝ)/d ≤ ((t/d:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ hdr).mpr
      rw [add_mul,one_mul]
      exact_mod_cast (Nat.lt_div_mul_add (a:=t) hd0).le
    have zz := mul_le_mul_of_nonneg_left hfloor (ArithmeticFunction.vonMangoldt_nonneg (n:=d))
    linarith only [show Λ d / d * (t:ℝ) = Λ d * ((t:ℝ)/d) by ring,zz]
  have fup : Real.log t.factorial ≤ t * Real.log t := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow t)
  have flo : t * Real.log t - t ≤ Real.log t.factorial := by
    have z := Real.pow_div_factorial_le_exp (t:ℝ) htr.le t
    have hh := Real.log_le_log (by positivity) z
    rw [Real.log_exp, Real.log_div (by positivity) (by positivity),Real.log_pow] at hh
    linarith
  constructor
  · exact le_of_mul_le_mul_right (by linarith) htr
  · exact le_of_mul_le_mul_right (by linarith) htr

end KimberlingGrowth
/-! Finite twisted divisor convolution -/

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

private theorem convolution (m t : ℕ) :
    S m t = ∑ d ∈ Ioc 0 t, (char m d * (Λ d / d)) * H m (t/d) := by
  let F : ArithmeticFunction ℝ := ⟨fun d => char m d*(Λ d/d),by simp⟩
  let G : ArithmeticFunction ℝ := ⟨fun j => char m j/j,by simp⟩
  change _ = ∑ d ∈ Ioc 0 t, F d * ∑ j ∈ Ioc 0 (t/d), G j
  rw [←ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  apply sum_congr rfl
  intro j _
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => F a * G b)]
  rw [show char m j*(Real.log j/j) = (char m j/j) * (∑ d ∈ j.divisors, Λ d) by
    rw [ArithmeticFunction.vonMangoldt_sum]; ring, mul_sum]
  apply sum_congr rfl
  intro d hd
  have fac : d*(j/d)=j := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  change char m j / j * Λ d = (char m d*(Λ d/d)) * (char m (j/d)/(j/d:ℕ))
  rw [←fac, char_mul, Nat.cast_mul]
  simp only [fac]
  field_simp

theorem twisted_bounds (m t X : ℕ) (ht : 16^4≤t) (hX : t≤X) : |D m t| ≤ 6 := by
  have htpos : 0<t := by omega
  have htr : (0:ℝ)<t := by positivity
  have heq : D m t * H m X - S m t =
      ∑ d ∈ Ioc 0 t, char m d * (Λ d / d) * (H m X - H m (t/d)) := by
    rw [D,convolution,sum_mul,←sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have err : |D m t * H m X - S m t| ≤ 2 := by
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ d ∈ Ioc 0 t, Λ d / t := by
             apply sum_le_sum
             intro d hd
             have hd0 := (mem_Ioc.mp hd).1
             have hdr : (0:ℝ)<d := by positivity
             have err := H_error m (s:=t/d) (t:=X) ((Nat.div_le_self t d).trans hX)
             have rat : (1:ℝ)/((t/d:ℕ)+1:ℝ) ≤ (d:ℝ)/t := by
               apply (div_le_div_iff₀ (by positivity) htr).mpr
               have hh : (t:ℝ) ≤ ((t/d:ℕ):ℝ)*d + d := by exact_mod_cast (Nat.lt_div_mul_add (a:=t) hd0).le
               linarith
             rw [abs_mul,abs_mul,abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hdr.le)]
             calc _ ≤ (1*(Λ d / d))*((d:ℝ)/t) := by
                       gcongr
                       · exact char_abs m d
                       · exact err.trans rat
                  _ = _ := by field_simp
         _ ≤ 2 := by
             rw [←sum_div,div_le_iff₀ htr]
             simpa only [Chebyshev.psi,Nat.floor_natCast] using psi_bound t ht
  have mulbound : |D m t*H m X| ≤ 3 := by
    simpa only [sub_add_cancel] using (abs_add_le (D m t*H m X - S m t) (S m t)).trans
      (show |D m t*H m X - S m t| + |S m t| ≤ 3 by linarith [S_abs m t (by omega)])
  have hs := H_lower m X (by omega)
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ H m X)] at mulbound
  nlinarith [mul_nonneg (abs_nonneg (D m t)) (sub_nonneg.mpr hs)]

end KimberlingGrowth
/-! Grouping prime powers by their actual prime base -/

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

theorem reciprocal_doubling (s : Finset ℕ) (Y : ℕ) (hY : 0 < Y)
    (lo : ∀ d∈s, Y≤d) (sep : ∀ a∈s, ∀ b∈s, a<b → 2*a≤b) :
    (∑ d∈s, (1:ℝ)/d) ≤ 2/Y := by
  induction s using Finset.strongInductionOn generalizing Y with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ns
    · simp [le_of_lt (show (0:ℝ)<2/Y by positivity)]
    let a := s.min' ns
    have ha : a∈s := s.min'_mem ns
    have pos : 0 < a := hY.trans_le (lo _ ha)
    have er : ∀ b∈s.erase a, 2*a≤b := by
      intro b hb
      obtain ⟨ne,bs⟩ := mem_erase.mp hb
      exact sep a ha b bs (lt_of_le_of_ne (s.min'_le _ bs) ne.symm)
    have tail := ih (s.erase a) (erase_ssubset ha) (2*a) (by omega) er
      (fun _ hx _ hy => sep _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy))
    rw [←s.add_sum_erase (fun d : ℕ => (1:ℝ)/d) ha]
    have positive : (0:ℝ)<a := by exact_mod_cast pos
    calc
      _ ≤ 1/(a:ℝ) + 2/(2*a:ℕ) := add_le_add_right tail _
      _ = 2/(a:ℝ) := by push_cast; field_simp; ring
      _ ≤ 2/(Y:ℝ) := by gcongr; exact_mod_cast lo a ha

private theorem pow_separated {p i j : ℕ} (hp : 2≤p) (hlt : p^i<p^j) : 2*p^i≤p^j := by
  have hij : i<j := by
    by_contra! h
    exact hlt.not_ge (Nat.pow_le_pow_right (by omega) h)
  calc 2*p^i ≤ p*p^i := Nat.mul_le_mul_right _ hp
       _ = p^(i+1) := by rw [pow_succ']; 
       _ ≤ p^j := Nat.pow_le_pow_right (by omega) hij

private theorem base_support {m Y X d : ℕ} (hm : m=4 ∨ m=6) (hy : 0<Y)
    (h : d∈Ioc Y X) (hd : IsPrimePow d) (hc : char m d≠1) :
    d.minFac∈insert 2 (insert 3 (primes m X)) := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp h
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have small : p≤X := (Nat.minFac_le (by omega : 0<d)).trans hi
  have eqn : p^(d.factorization p)=d := hd.minFac_pow_factorization_eq
  by_cases two : p=2
  · exact mem_insert.mpr (.inl two)
  by_cases three : p=3
  · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl three)))
  refine mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_range.mpr (by omega : p<X+1), hp, ?_⟩))))
  have odd := hp.eq_two_or_odd.resolve_left two
  rcases hm with rfl|rfl
  · change p%4=3
    have one : p%4≠1 := by
      intro a
      apply hc
      have e : d%4=1 := by rw [←eqn,Nat.pow_mod,a,one_pow]; decide
      simp [char,e]
    omega
  · change p%6=5
    have nz : p%3≠0 := by
      intro h
      have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
      omega
    have one : p%3≠1 := by
      intro a
      apply hc
      have e : d%3=1 := by rw [←eqn,Nat.pow_mod,a,one_pow]; decide
      simp [char,e]
    omega

theorem mass_upper (m Y X : ℕ) (hm : m=4 ∨ m=6) (hy : 0<Y) (hxy : Y≤X) :
    (∑ d ∈ Ioc Y X, (1-char m d)*(Λ d / d)) ≤
      4*(((primes m X).card:ℝ)+2)*Real.log X/Y := by
  classical
  let S := (Ioc Y X).filter (fun d=> IsPrimePow d ∧ char m d≠1)
  let B := insert 2 (insert 3 (primes m X))
  let w (d : ℕ) := (1-char m d)*(Λ d / d)
  have hx : 0<X := hy.trans_le hxy
  have lx : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  have selected : ∑ d∈S, w d = ∑ d∈Ioc Y X, w d := by
    refine sum_subset_zero_on_sdiff (filter_subset _ _) ?_ (fun _ _ => rfl)
    intro d hd
    obtain ⟨mem,neg⟩ := mem_sdiff.mp hd
    by_cases pp : IsPrimePow d
    · have e : char m d=1 := by
        by_contra n
        exact neg (mem_filter.mpr ⟨mem,pp,n⟩)
      simp [w,e]
    · simp [w,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr pp]
  have maps (d) (h : d∈S) : d.minFac∈B := by
    obtain ⟨hi,pp,c⟩ := mem_filter.mp h
    exact base_support hm hy hi pp c
  have fiber (p : ℕ) : (∑ d∈S.filter (fun d=>d.minFac=p), w d) ≤ 4*Real.log X/Y := by
    let F := S.filter (fun d=>d.minFac=p)
    have desc {d} (h : d∈F) : Y<d ∧ d≤X ∧ IsPrimePow d ∧ d.minFac=p := by
      obtain ⟨hs,base⟩ := mem_filter.mp h
      obtain ⟨hi,pp,-⟩ := mem_filter.mp hs
      exact ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2,pp,base⟩
    have sep : ∀ a∈F, ∀ b∈F, a<b → 2*a≤b := by
      intro a ha b hb h
      obtain ⟨aY,_,pa,ea⟩ := desc ha
      obtain ⟨_,_,pb,eb⟩ := desc hb
      have hp : 2≤p := ea ▸ (Nat.minFac_prime (by omega : a≠1)).two_le
      have ai := pa.minFac_pow_factorization_eq
      have bj := pb.minFac_pow_factorization_eq
      rw [ea] at ai
      rw [eb] at bj
      exact ai ▸ bj ▸ pow_separated hp (show p^(a.factorization p)<p^(b.factorization p) by simpa only [ai,bj])
    have mass := reciprocal_doubling F Y hy (fun d h => (desc h).1.le) sep
    have single (d) (h : d∈F) : w d ≤ (2*Real.log X) * (1/d) := by
      obtain ⟨l,u,pp,_⟩ := desc h
      have dpos : 0<d := by omega
      have lp : Real.log (d.minFac:ℝ) ≤ Real.log X := Real.log_le_log
        (by exact_mod_cast Nat.minFac_pos d) (by exact_mod_cast (Nat.minFac_le dpos).trans u)
      have char_bound : 1-char m d ≤ 2 := by
        unfold char
        by_cases e : m=6 <;> simp only [e,if_true,if_false] <;> split_ifs <;> norm_num
      have den : (0:ℝ) ≤ d := by positivity
      calc
        w d ≤ 2*(Λ d / d) := mul_le_mul_of_nonneg_right char_bound (div_nonneg ArithmeticFunction.vonMangoldt_nonneg den)
        _ ≤ 2*(Real.log X / d) := by rw [ArithmeticFunction.vonMangoldt_apply,if_pos pp]; gcongr
        _ = _ := by ring
    calc
      _ ≤ ∑ d∈F,(2*Real.log X)*(1/d) := sum_le_sum single
      _ = (2*Real.log X)*∑ d∈F,(1/(d:ℝ)) := (mul_sum ..).symm
      _ ≤ (2*Real.log X)*(2/Y) := mul_le_mul_of_nonneg_left mass (by positivity)
      _ = _ := by ring
  have bd : B.card≤(primes m X).card+2 := by
    have h₁ := card_insert_le 2 (insert 3 (primes m X))
    have h₂ := card_insert_le 3 (primes m X)
    dsimp [B];omega
  change (∑ d∈Ioc Y X,w d) ≤ _
  rw [←selected,←sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ _p∈B, (4*Real.log X/(Y:ℝ)) := sum_le_sum (fun p _ => fiber p)
    _ = (B.card:ℝ)*(4*Real.log X/Y) := by simp
    _ ≤ (((primes m X).card:ℝ)+2)*(4*Real.log X/Y) := by gcongr; exact_mod_cast bd
    _ = _ := by ring

end KimberlingGrowth
/-! Unconditional quadratic growth of the registered prime stream -/

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

private theorem mass_lower (m Y X : ℕ) (hy : 16^4≤Y) (hxy : Y≤X) :
    Real.log X - Real.log Y - 15 ≤ ∑ d ∈ Ioc Y X, (1-char m d)*(Λ d / d) := by
  have z1 := (ordinary_bounds X (hy.trans hxy)).1
  have z2 := (ordinary_bounds Y hy).2
  have z3 := (abs_le.mp (twisted_bounds m X X (hy.trans hxy) le_rfl)).2
  have z4 := (abs_le.mp (twisted_bounds m Y X hy hxy)).1
  have e1 := sum_Ioc_consecutive (fun d : ℕ => Λ d / (d:ℝ)) (Nat.zero_le Y) hxy
  have e2 := sum_Ioc_consecutive (fun d : ℕ => char m d*(Λ d / (d:ℝ))) (Nat.zero_le Y) hxy
  change A Y + _ = A X at e1
  change D m Y + _ = D m X at e2
  simp only [sub_mul,one_mul,sum_sub_distrib]
  linarith only [z1,z2,z3,z4,e1,e2]

private theorem numeric_impossible (y n c L : ℝ) (hn : 0≤n)
    (hy : y=100000*(n+1)) (hc : c≤n) (hl : 16<L)
    (bad : L-15 ≤ 4*(c+2)*(2*L)/y) : False := by
  have hy0 : 0<y := by linarith
  have z := (le_div_iff₀ hy0).mp bad
  have a := mul_le_mul_of_nonneg_right hc (by linarith : 0≤8*L)
  have g1 := mul_nonneg hn (by linarith : 0 ≤ L - 16)
  rw [hy] at z
  nlinarith only [z,a,g1,hn,hl]

theorem elementary_growth (m : ℕ) (hm : m=4 ∨ m=6) (n : ℕ) (hn : 600≤n) :
    (Nat.nth (fun p => Nat.Prime p ∧ p%m=m-1) n : ℝ) ≤ 10^10*((n:ℝ)+1)^2 := by
  let Y : ℕ := 100000*(n+1)
  let X : ℕ := Y^2
  have hy : 16^4≤Y := by dsimp [Y]; omega
  have yp : 0<Y := by omega
  have hxy : Y≤X := by dsimp [X]; nlinarith
  have ep : (X:ℝ) = (Y:ℝ)^2 := by simp [X]
  have logX : Real.log X = 2*Real.log Y := by rw [ep,Real.log_pow];norm_num
  have hl3 : 1 < Real.log (3:ℝ) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
  have ly : 16 < Real.log (Y:ℝ) := by
    have z := Real.log_le_log (by positivity : (0:ℝ)<3^16)
      (show (3:ℝ)^16 ≤ Y by exact_mod_cast (by dsimp [Y]; omega : 3^16 ≤ Y))
    rw [Real.log_pow] at z
    norm_num at z
    linarith
  have enough : n < (primes m X).card := by
    by_contra! hc
    have bad := (mass_lower m Y X hy hxy).trans (mass_upper m Y X hm yp hxy)
    rw [logX] at bad
    apply numeric_impossible (Y:ℝ) (n:ℝ) ((primes m X).card:ℝ) (Real.log Y) (Nat.cast_nonneg _)
      (by norm_num [Y]) (by exact_mod_cast hc) ly
    linarith only [bad]
  have low := Nat.nth_lt_of_lt_count (p := fun p => Nat.Prime p ∧ p%m=m-1)
    (by simpa only [Nat.count_eq_card_filter_range,primes] using enough : n < Nat.count (fun p => Nat.Prime p ∧ p%m=m-1) (X+1))
  have e : (X:ℝ)=10^10*((n:ℝ)+1)^2 := by rw [ep]; push_cast [Y]; ring
  rw [←e]
  exact_mod_cast Nat.le_of_lt_succ low

theorem growth4_unconditional (n : ℕ) (hn : 600≤n) :
    (OMA.S_oeis_a225128.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2 := elementary_growth 4 (Or.inl rfl) n hn

end KimberlingGrowth

-- Step oeis-a225128.R1.H1 (reduction by @Mapika): the parent proof above proves the same proposition as
-- PrimeReciprocal.Transfer.H1 (a verbatim copy of this H1) in PrimeReciprocal.factor_4_of_growth.
theorem OMA.solution : OMA.R_oeis_a225128_R1.H1 :=
  PrimeReciprocal.factor_4_of_growth KimberlingGrowth.growth4_unconditional
