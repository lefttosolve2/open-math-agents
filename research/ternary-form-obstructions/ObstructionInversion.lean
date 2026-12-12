import CompressedSieve
import ResidualPrimePool
import Mathlib.NumberTheory.Chebyshev

open Real
namespace TernaryObstructions

private theorem log_le_two_sqrt {x : ℝ} (hx : 0<x) : log x ≤ 2*√x := by
  have hs := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
  rw [log_sqrt hx.le] at hs
  linarith

private theorem log_four_upper : log 4 ≤ 2 := by
  rw [show (4:ℝ)=2^2 by norm_num,log_pow]
  norm_num1
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

private theorem counting_log_bound {L : ℕ} (hL : 1≤L) :
    (L.primeCounting : ℝ)*log L ≤ 6*(L:ℝ) := by
  rcases eq_or_lt_of_le hL with rfl|lt
  · simp
  have lx : (1:ℝ)<L := by exact_mod_cast lt
  have pos : (0:ℝ)<L := by linarith
  have lp := log_pos lx
  have h := Chebyshev.pi_le_log4_mul_div lx
  rw [Nat.floor_natCast,log_sqrt pos.le] at h
  have clean : (L.primeCounting : ℝ)*log L ≤ 2*(log 4*L)+√(L:ℝ)*log L := by
    have hh := (le_div_iff₀ (by positivity : (0:ℝ)<log L/2)).mp
      (show (L.primeCounting : ℝ)-√(L:ℝ) ≤ log 4*L / (log L/2) by linarith)
    linarith
  have sq := Real.sq_sqrt pos.le
  nlinarith only [clean, mul_le_mul_of_nonneg_right log_four_upper pos.le,
    mul_le_mul_of_nonneg_left (log_le_two_sqrt pos) (sqrt_nonneg (L:ℝ)),sq]

private theorem pi_le (n : ℕ) : n.primeCounting≤n := by
  rw [←Nat.primesLE_card_eq_primeCounting]
  have sub : Nat.primesLE n ⊆ Finset.Icc 1 n :=
    fun p hp => Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le,Nat.le_of_mem_primesLE hp⟩
  simpa using Finset.card_le_card sub

private theorem log_compressed {n : ℕ} {P : Finset ℕ} (h : DoublyObstructs n P) (pos : 0<n) :
    let L := 2*P.card+1
    log n ≤ 28+2*log L+8*(L.primeCounting : ℝ) := by
  dsimp only
  let L := 2*P.card+1
  let q := L.primeCounting
  change log n ≤ 28+2*log L+8*(q : ℝ)
  have e := compressed_size h
  change n < 125*((4*q+2*L+1)*primorial (2*q+1))^2 at e
  have Lpos : 0<L := by dsimp [L]; omega
  have poly : 4*q+2*L+1 ≤ 7*L := by have := pi_le L; dsimp [q]; omega
  have nb : n ≤ 125*((7*L)*4^(2*q+1))^2 :=
    e.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul poly (primorial_le_four_pow _)) 2))
  have realNb : (n:ℝ) ≤ 125*((7*(L:ℝ))*4^(2*q+1))^2 := by exact_mod_cast nb
  have bound := log_le_log (by exact_mod_cast pos) realNb
  have LL : (0:ℝ)<L := by exact_mod_cast Lpos
  have l125 : log 125 ≤ 12 := by
    rw [show (125:ℝ)=5^3 by norm_num,log_pow]; norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]
  rw [log_mul (by norm_num) (by positivity), log_pow,log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow] at bound
  push_cast at bound
  nlinarith only [bound,l125,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<7),
    mul_le_mul_of_nonneg_left log_four_upper (by positivity : 0≤2*(q:ℝ)+1)]

/-- A completely effective subexponential bound. As the obstruction count grows,
the logarithm of the input is at most a constant times k / log k. -/
theorem log_width_bound {n : ℕ} {P : Finset ℕ} (h : DoublyObstructs n P) (hn : 0<n) :
    let L := 2*P.card+1
    log n * log L ≤ 84*(L:ℝ) := by
  dsimp only
  let L := 2*P.card+1
  change log n*log L ≤ 84*(L:ℝ)
  have l1 : 1≤L := by dsimp [L];omega
  have h01 : (1:ℝ)≤L := by exact_mod_cast l1
  have hp : (0:ℝ)<L := by linarith
  have hlog := log_nonneg h01
  have l := log_compressed h hn
  change log n ≤ 28+2*log L+8*(L.primeCounting:ℝ) at l
  have l2 : log (L:ℝ)^2 ≤ 4*L := by
    have sq := pow_le_pow_left₀ hlog (log_le_two_sqrt hp) 2
    nlinarith only [sq,sq_sqrt hp.le]
  nlinarith only [mul_le_mul_of_nonneg_right l hlog, l2, log_le_sub_one_of_pos hp, counting_log_bound l1]

/-- An explicit inverse bound in the input n. Any finite set supplying two
inert obstructions at every eligible third coordinate must have this many primes. -/
theorem log_log_inverse_bound {n : ℕ} {P : Finset ℕ} (h : DoublyObstructs n P) (hn : 2≤n) :
    log n * log (log n) ≤ 256*(2*(P.card:ℝ)+1) := by
  let L := 2*P.card+1
  have l1 : 1≤L := by dsimp [L];omega
  have h01 : (1:ℝ)≤L := by exact_mod_cast l1
  have hp : (0:ℝ)<L := by linarith
  have hn' : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have pn := log_pos hn'
  have l := log_compressed h (by omega : 0<n)
  change log n ≤ 28+2*log L+8*(L.primeCounting:ℝ) at l
  have qq : (L.primeCounting:ℝ)≤L := by exact_mod_cast pi_le L
  have lin : log n ≤ 38*(L:ℝ) := by linarith [log_le_sub_one_of_pos hp]
  suffices result : log n * log (log n) ≤ 256*(L:ℝ) by simpa [L] using result
  by_cases big : 38≤L
  · have bb : (38:ℝ)≤L := by exact_mod_cast big
    have sq : log n ≤ (L:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_right bb hp.le]
    have ub := log_le_log pn sq
    rw [log_pow] at ub
    norm_num1 at ub
    have cap := log_width_bound h (by omega : 0<n)
    change log n*log L ≤ 84*(L:ℝ) at cap
    nlinarith only [cap,mul_le_mul_of_nonneg_left ub pn.le,hp.le]
  · have sm : (L:ℝ) ≤ 37 := by exact_mod_cast (show L≤37 by omega)
    have scale : log n ≤ (2:ℝ)^11 := by linarith
    have ub := log_le_log pn scale
    rw [log_pow] at ub
    have two : log 2 ≤ (1:ℝ) := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have ub' : log (log n) ≤ 11 := by simp only [Nat.cast_ofNat] at ub; linarith
    have better : log n ≤ 20*(L:ℝ) := by
      by_cases enough : 3≤L
      · have hh : (3:ℝ)≤L := by exact_mod_cast enough
        linarith [log_le_sub_one_of_pos hp]
      · have trivial : L=1 := by dsimp [L] at enough ⊢;omega
        have ex := compressed_size h
        change n < 125*((4*L.primeCounting+2*L+1)*primorial (2*L.primeCounting+1))^2 at ex
        rw [trivial] at ex
        have one : (1:ℕ).primeCounting=0 := by decide
        rw [one] at ex
        norm_num [primorial_one] at ex
        have nb : (n:ℝ)≤2^11 := by exact_mod_cast (show n≤2^11 by omega)
        have up := log_le_log (by positivity :(0:ℝ)<n) nb
        rw [log_pow] at up
        rw [trivial]; norm_num; norm_num at up; linarith
    nlinarith only [better,mul_le_mul_of_nonneg_left ub' pn.le,hp.le]

/-- For an actual ternary exception, the prime pool is completely determined
by the finitely many positive odd third coordinates. -/
theorem actual_prime_count_loglog {n : ℕ} (hn : n%8=7)
    (bad : ¬∃ x y z : ℕ, n=x^2+y^2+125*z^2) :
    (log n * log (log n)/256-1)/2 ≤ ((oddValuationPrimes n).card : ℝ) := by
  have two : 2≤n := by omega
  linarith [log_log_inverse_bound ((doubly_obstructs_iff_nonrepresentation hn).2 bad) two]

end TernaryObstructions
