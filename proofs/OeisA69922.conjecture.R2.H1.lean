import OMAReductions.R_OeisA69922_conjecture_R2
import Mathlib

-- Proof of OeisA69922.conjecture.R2.H1
-- Credit: @vubui

/-! Certify a prime in a self-power interval by a point of known multiplicative
order modulo each of its prime divisors. The order criterion and its repeated
squaring proof are by @mwbimh, project notes on OEIS A069922, December 2026. -/

namespace PrattInterval

/-- Process the low bits by repeated squaring, with an explicit bound on the exponent's bit length. -/
def residue (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, e => let x := residue m a t (e/2); (x*x*a^(e%2))%m

theorem residue_cast (m a t e : ℕ) (bound : e<2^t) :
    (residue m a t e : ZMod m)=(a:ZMod m)^e := by
  induction t generalizing e with
  | zero => have : e=0 := by simpa using bound
            simp [this,residue]
  | succ t ih =>
    have lt : e/2 < 2^t := by rw [pow_succ] at bound; omega
    have red (z : ℕ) : ((z%m:ℕ):ZMod m)=(z:ZMod m) :=
      (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.mod_modEq _ _)
    simp only [residue,red,Nat.cast_mul,Nat.cast_pow,ih (e/2) lt]
    rw [←pow_two,←pow_mul,←pow_add]
    congr 1; omega

theorem residue_lt {m : ℕ} (hm : 1 < m) (a t e : ℕ) : residue m a t e < m := by
  cases t with
  | zero => exact hm
  | succ t => exact Nat.mod_lt _ (by omega)

theorem prime_mem {q : ℕ} (prime : q.Prime) (L : List ℕ) (hL : ∀ p ∈ L, p.Prime)
    (dvd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (prime.ne_one (Nat.eq_one_of_dvd_one dvd)).elim
  | cons p L ih =>
    rcases prime.dvd_mul.mp dvd with a|b
    · have eq := (Nat.dvd_prime (hL p (by simp))).mp a
      rcases eq with one|rfl
      · exact (prime.ne_one one).elim
      · simp
    · exact List.mem_cons_of_mem _ (ih (fun x h => hL x (by simp [h])) b)

theorem residue_cast_factor {p m : ℕ} (dv : p ∣ m) (a t e : ℕ) (bound : e<2^t) :
    (residue m a t e : ZMod p) = (a:ZMod p)^e := by
  have h := congrArg (ZMod.castHom dv (ZMod p)) (residue_cast m a t e bound)
  rw [map_pow] at h
  simpa using h

theorem order_dvd (n b F t : ℕ) (L : List ℕ) (size : 1<n) (positive : 0<F)
    (limit : F<2^t) (product : L.prod=F) (primes : ∀ u ∈ L,u.Prime)
    (top : residue n b t F=1)
    (test : L.all (fun q => Nat.gcd (residue n b t (F/q)+(n-1)) n == 1)=true)
    (p : ℕ) (pp : p.Prime) (dv : p ∣ n) : F ∣ p-1 := by
  let _ : Fact p.Prime := ⟨pp⟩
  have hp : (n:ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).mpr dv
  have power : (b:ZMod p)^F=1 := by rw [←residue_cast_factor dv _ _ _ limit,top,Nat.cast_one]
  have ord : orderOf (b:ZMod p)=F := by
    apply orderOf_eq_of_pow_and_pow_div_prime positive power
    intro q pq dq eq
    have mem := prime_mem pq L primes (product ▸ dq)
    have h := List.all_eq_true.mp test q mem
    simp only [beq_iff_eq] at h
    have z := residue_cast_factor dv b t (F/q) ((Nat.div_le_self ..).trans_lt limit)
    have h1 : (residue n b t (F/q) : ZMod p)=1 := z.trans eq
    have dz : p ∣ residue n b t (F/q)+(n-1) := by
      apply (ZMod.natCast_eq_zero_iff ..).mp
      rw [Nat.cast_add,Nat.cast_sub (by omega : 1≤n),Nat.cast_one,hp,h1]
      ring
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,dz,dv⟩) h
  have nz : (b:ZMod p)≠0 := by intro eq; simp [eq,positive.ne'] at power
  have h := ZMod.orderOf_dvd_card_sub_one nz
  rwa [ord] at h

theorem large_order (n b F t : ℕ) (L : List ℕ) (size : 1<n) (positive : 0<F)
    (large : n ≤ F^2) (limit : F<2^t) (product : L.prod=F) (primes : ∀ u ∈ L,u.Prime)
    (top : residue n b t F=1)
    (test : L.all (fun q => Nat.gcd (residue n b t (F/q)+(n-1)) n == 1)=true) : n.Prime := by
  let p := n.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have h := order_dvd n b F t L size positive limit product primes top test p pp n.minFac_dvd
  have le := Nat.le_of_dvd (by have := pp.two_le; omega) h
  by_contra bad
  have sq := Nat.minFac_sq_le_self (n:=n) (by omega) bad
  have gt : F<p := by have := pp.two_le; omega
  exact (not_lt_of_ge ((show p^2≤n from sq).trans large)) (Nat.pow_lt_pow_left gt (by decide))

def AllPrime : List ℕ → Prop
  | [] => True
  | q::qs => q.Prime ∧ AllPrime qs

lemma primes_of_all {qs : List ℕ} (h : AllPrime qs) : ∀ q ∈ qs, q.Prime := by
  induction qs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := h
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hm
    · exact hx
    · exact ih hs q hm

end PrattInterval

/-! Kernel-certified prime witnesses in the intervals from n^n to n^n+n². -/

namespace SelfPowerCases
open PrattInterval

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem witness (n j : ℕ) (bound : j ≤ n^2) (hp : (n^n+j).Prime) :
    1 ≤ OeisA69922.a n := by
  apply Finset.card_pos.mpr
  exact ⟨n^n+j,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,hp⟩⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime0 : Nat.Prime 2 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_1 : 1 ≤ OeisA69922.a 1 := witness 1 1 (by decide) prime0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime1 : Nat.Prime 5 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_2 : 1 ≤ OeisA69922.a 2 := witness 2 1 (by decide) prime1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime2 : Nat.Prime 29 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_3 : 1 ≤ OeisA69922.a 3 := witness 3 2 (by decide) prime2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime3 : Nat.Prime 257 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_4 : 1 ≤ OeisA69922.a 4 := witness 4 1 (by decide) prime3

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime4 : Nat.Prime 3137 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_5 : 1 ≤ OeisA69922.a 5 := witness 5 12 (by decide) prime4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime5 : Nat.Prime 3 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime6 : Nat.Prime 7 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime7 : Nat.Prime 11 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime8 : Nat.Prime 101 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime9 : Nat.Prime 46663 :=
  large_order 46663 5 46662 16 [2, 3, 7, 11, 101]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime6,⟨prime7,⟨prime8,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_6 : 1 ≤ OeisA69922.a 6 := witness 6 7 (by decide) prime9

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime10 : Nat.Prime 31 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime11 : Nat.Prime 37 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime12 : Nat.Prime 359 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime13 : Nat.Prime 823547 :=
  large_order 823547 5 823546 20 [2, 31, 37, 359]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime10,⟨prime11,⟨prime12,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_7 : 1 ≤ OeisA69922.a 7 := witness 7 4 (by decide) prime13

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime14 : Nat.Prime 23 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime15 : Nat.Prime 103 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime16 : Nat.Prime 3541 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime17 : Nat.Prime 16777259 :=
  large_order 16777259 2 16777258 25 [2, 23, 103, 3541]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime14,⟨prime15,⟨prime16,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_8 : 1 ≤ OeisA69922.a 8 := witness 8 43 (by decide) prime17

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime18 : Nat.Prime 17 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime19 : Nat.Prime 41 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime20 : Nat.Prime 193 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime21 : Nat.Prime 21523361 :=
  large_order 21523361 6 21523360 25 [2, 2, 2, 2, 2, 5, 17, 41, 193]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime1,⟨prime18,⟨prime19,⟨prime20,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime22 : Nat.Prime 387420499 :=
  large_order 387420499 11 387420498 29 [2, 3, 3, 21523361]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime21,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_9 : 1 ≤ OeisA69922.a 9 := witness 9 10 (by decide) prime22

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime23 : Nat.Prime 131 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime24 : Nat.Prime 521 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime25 : Nat.Prime 9157 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime26 : Nat.Prime 36629 :=
  large_order 36629 2 36628 16 [2, 2, 9157]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime25,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime27 : Nat.Prime 73259 :=
  large_order 73259 2 73258 17 [2, 36629]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime26,trivial⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime28 : Nat.Prime 10000000019 :=
  large_order 10000000019 2 10000000018 34 [2, 131, 521, 73259]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime23,⟨prime24,⟨prime27,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_10 : 1 ≤ OeisA69922.a 10 := witness 10 19 (by decide) prime28

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime29 : Nat.Prime 317 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime30 : Nat.Prime 167 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime31 : Nat.Prime 401 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime32 : Nat.Prime 2678681 :=
  large_order 2678681 6 2678680 22 [2, 2, 2, 5, 167, 401]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime1,⟨prime30,⟨prime31,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime33 : Nat.Prime 285311670673 :=
  large_order 285311670673 10 285311670672 39 [2, 2, 2, 2, 3, 7, 317, 2678681]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime6,⟨prime29,⟨prime32,trivial⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_11 : 1 ≤ OeisA69922.a 11 := witness 11 62 (by decide) prime33

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime34 : Nat.Prime 137 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime35 : Nat.Prime 307 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime36 : Nat.Prime 19 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime37 : Nat.Prime 131671 :=
  large_order 131671 3 131670 18 [2, 3, 3, 5, 7, 11, 19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime1,⟨prime6,⟨prime7,⟨prime36,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime38 : Nat.Prime 8916100448291 :=
  large_order 8916100448291 2 8916100448290 44 [2, 5, 7, 23, 137, 307, 131671]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime1,⟨prime6,⟨prime14,⟨prime34,⟨prime35,⟨prime37,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_12 : 1 ≤ OeisA69922.a 12 := witness 12 35 (by decide) prime38

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime39 : Nat.Prime 13 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime40 : Nat.Prime 107 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime41 : Nat.Prime 80251 :=
  large_order 80251 2 80250 17 [2, 3, 5, 5, 5, 107]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime1,⟨prime1,⟨prime40,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime42 : Nat.Prime 4799009801 :=
  large_order 4799009801 3 4799009800 33 [2, 2, 2, 5, 5, 13, 23, 80251]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime1,⟨prime1,⟨prime39,⟨prime14,⟨prime41,trivial⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime43 : Nat.Prime 9598019603 :=
  large_order 9598019603 2 9598019602 34 [2, 4799009801]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime42,trivial⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime44 : Nat.Prime 302875106592269 :=
  large_order 302875106592269 2 302875106592268 49 [2, 2, 7, 7, 7, 23, 9598019603]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime6,⟨prime6,⟨prime6,⟨prime14,⟨prime43,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_13 : 1 ≤ OeisA69922.a 13 := witness 13 16 (by decide) prime44

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime45 : Nat.Prime 61 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime46 : Nat.Prime 197 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime47 : Nat.Prime 211 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime48 : Nat.Prime 1033 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime49 : Nat.Prime 50054084799811 :=
  large_order 50054084799811 2 50054084799810 46 [2, 3, 5, 7, 7, 13, 61, 197, 211, 1033]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime6,⟨prime6,⟨prime39,⟨prime45,⟨prime46,⟨prime47,⟨prime48,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime50 : Nat.Prime 11112006825558043 :=
  large_order 11112006825558043 3 11112006825558042 54 [2, 3, 37, 50054084799811]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime11,⟨prime49,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_14 : 1 ≤ OeisA69922.a 14 := witness 14 27 (by decide) prime50

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime51 : Nat.Prime 67 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime52 : Nat.Prime 1889 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime53 : Nat.Prime 113 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime54 : Nat.Prime 36161 :=
  large_order 36161 3 36160 16 [2, 2, 2, 2, 2, 2, 5, 113]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime1,⟨prime53,trivial⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime55 : Nat.Prime 79 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime56 : Nat.Prime 89 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime57 : Nat.Prime 42187 :=
  large_order 42187 13 42186 16 [2, 3, 79, 89]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime55,⟨prime56,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime58 : Nat.Prime 9153144643 :=
  large_order 9153144643 2 9153144642 34 [2, 3, 36161, 42187]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime54,⟨prime57,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime59 : Nat.Prime 437893890380859403 :=
  large_order 437893890380859403 3 437893890380859402 59 [2, 3, 3, 3, 7, 67, 1889, 9153144643]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime5,⟨prime6,⟨prime51,⟨prime52,⟨prime58,trivial⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_15 : 1 ≤ OeisA69922.a 15 := witness 15 28 (by decide) prime59

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime60 : Nat.Prime 151 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime61 : Nat.Prime 331 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime62 : Nat.Prime 1321 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime63 : Nat.Prime 658812288346769701 :=
  large_order 658812288346769701 14 658812288346769700 60 [2, 2, 3, 3, 5, 5, 11, 13, 31, 41, 61, 151, 331, 1321]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime5,⟨prime1,⟨prime1,⟨prime7,⟨prime39,⟨prime10,⟨prime19,⟨prime45,⟨prime60,⟨prime61,⟨prime62,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime64 : Nat.Prime 18446744073709551629 :=
  large_order 18446744073709551629 2 18446744073709551628 65 [2, 2, 7, 658812288346769701]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime6,⟨prime63,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_16 : 1 ≤ OeisA69922.a 16 := witness 16 13 (by decide) prime64

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime65 : Nat.Prime 4523 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime66 : Nat.Prime 1745879 :=
  large_order 1745879 7 1745878 21 [2, 193, 4523]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime20,⟨prime65,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime67 : Nat.Prime 761 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime68 : Nat.Prime 9151 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime69 : Nat.Prime 83566933 :=
  large_order 83566933 5 83566932 27 [2, 2, 3, 761, 9151]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime67,⟨prime68,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime70 : Nat.Prime 12255411287204989 :=
  large_order 12255411287204989 2 12255411287204988 54 [2, 2, 3, 7, 1745879, 83566933]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime6,⟨prime66,⟨prime69,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime71 : Nat.Prime 122554112872049891 :=
  large_order 122554112872049891 2 122554112872049890 57 [2, 5, 12255411287204989]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime1,⟨prime70,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime72 : Nat.Prime 827240261886336764251 :=
  large_order 827240261886336764251 3 827240261886336764250 70 [2, 3, 3, 3, 5, 5, 5, 122554112872049891]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime5,⟨prime1,⟨prime1,⟨prime1,⟨prime71,trivial⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_17 : 1 ≤ OeisA69922.a 17 := witness 17 74 (by decide) prime72

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime73 : Nat.Prime 71 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime74 : Nat.Prime 503 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime75 : Nat.Prime 47 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime76 : Nat.Prime 2473 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime77 : Nat.Prime 697387 :=
  large_order 697387 2 697386 20 [2, 3, 47, 2473]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime75,⟨prime76,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime78 : Nat.Prime 3719 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime79 : Nat.Prime 4083463 :=
  large_order 4083463 3 4083462 22 [2, 3, 3, 61, 3719]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime45,⟨prime78,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime80 : Nat.Prime 65335409 :=
  large_order 65335409 3 65335408 26 [2, 2, 2, 2, 4083463]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime79,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime81 : Nat.Prime 157981018963 :=
  large_order 157981018963 3 157981018962 38 [2, 3, 13, 31, 65335409]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime39,⟨prime10,⟨prime80,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime82 : Nat.Prime 39346408075296537575531 :=
  large_order 39346408075296537575531 2 39346408075296537575530 76 [2, 5, 71, 503, 697387, 157981018963]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime1,⟨prime73,⟨prime74,⟨prime77,⟨prime81,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_18 : 1 ≤ OeisA69922.a 18 := witness 18 107 (by decide) prime82

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime83 : Nat.Prime 2459 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime84 : Nat.Prime 149 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime85 : Nat.Prime 129221 :=
  large_order 129221 2 129220 17 [2, 2, 5, 7, 13, 71]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime1,⟨prime6,⟨prime39,⟨prime73,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime86 : Nat.Prime 116298901 :=
  large_order 116298901 6 116298900 27 [2, 2, 3, 3, 5, 5, 129221]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime5,⟨prime1,⟨prime1,⟨prime85,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime87 : Nat.Prime 239168457308699 :=
  large_order 239168457308699 2 239168457308698 48 [2, 67, 103, 149, 116298901]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime51,⟨prime15,⟨prime84,⟨prime86,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime88 : Nat.Prime 1978419655660313589124001 :=
  large_order 1978419655660313589124001 6 1978419655660313589124000 81 [2, 2, 2, 2, 2, 5, 5, 5, 29, 29, 2459, 239168457308699]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime1,⟨prime1,⟨prime1,⟨prime2,⟨prime2,⟨prime83,⟨prime87,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_19 : 1 ≤ OeisA69922.a 19 := witness 19 22 (by decide) prime88

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime89 : Nat.Prime 83 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime90 : Nat.Prime 2027 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime91 : Nat.Prime 8783 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime92 : Nat.Prime 4013 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime93 : Nat.Prime 216703 :=
  large_order 216703 5 216702 18 [2, 3, 3, 3, 4013]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime5,⟨prime92,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime94 : Nat.Prime 7603 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime95 : Nat.Prime 9203 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime96 : Nat.Prime 2099112271 :=
  large_order 2099112271 6 2099112270 31 [2, 3, 5, 7603, 9203]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime94,⟨prime95,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime97 : Nat.Prime 163730757139 :=
  large_order 163730757139 2 163730757138 38 [2, 3, 13, 2099112271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime39,⟨prime96,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime98 : Nat.Prime 104857600000000000000000103 :=
  large_order 104857600000000000000000103 5 104857600000000000000000102 87 [2, 83, 2027, 8783, 216703, 163730757139]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime89,⟨prime90,⟨prime91,⟨prime93,⟨prime97,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_20 : 1 ≤ OeisA69922.a 20 := witness 20 103 (by decide) prime98

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime99 : Nat.Prime 467 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime100 : Nat.Prime 43 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime101 : Nat.Prime 14669 :=
  large_order 14669 2 14668 14 [2, 2, 19, 193]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime36,⟨prime20,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime102 : Nat.Prime 1019 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime103 : Nat.Prime 6367 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime104 : Nat.Prime 25469 :=
  large_order 25469 2 25468 15 [2, 2, 6367]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime103,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime105 : Nat.Prime 1731893 :=
  large_order 1731893 2 1731892 21 [2, 2, 17, 25469]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime18,⟨prime104,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime106 : Nat.Prime 52943969011 :=
  large_order 52943969011 3 52943969010 36 [2, 3, 5, 1019, 1731893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime102,⟨prime105,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime107 : Nat.Prime 73380341049247 :=
  large_order 73380341049247 3 73380341049246 47 [2, 3, 3, 7, 11, 52943969011]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime6,⟨prime7,⟨prime106,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime108 : Nat.Prime 240594095634408767969903 :=
  large_order 240594095634408767969903 5 240594095634408767969902 78 [2, 23, 43, 113, 14669, 73380341049247]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime14,⟨prime100,⟨prime53,⟨prime101,⟨prime107,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime109 : Nat.Prime 5842587018385982521381124453 :=
  large_order 5842587018385982521381124453 2 5842587018385982521381124452 93 [2, 2, 13, 467, 240594095634408767969903]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime39,⟨prime99,⟨prime108,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_21 : 1 ≤ OeisA69922.a 21 := witness 21 32 (by decide) prime109

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime110 : Nat.Prime 139 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime111 : Nat.Prime 1973 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime112 : Nat.Prime 4051 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime113 : Nat.Prime 8297 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime114 : Nat.Prime 3851 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime115 : Nat.Prime 189041 :=
  large_order 189041 6 189040 18 [2, 2, 2, 2, 5, 17, 139]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime1,⟨prime18,⟨prime110,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime116 : Nat.Prime 8735962693 :=
  large_order 8735962693 5 8735962692 34 [2, 2, 3, 3851, 189041]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime114,⟨prime115,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime117 : Nat.Prime 6173372868560767 :=
  large_order 6173372868560767 3 6173372868560766 53 [2, 3, 3, 11, 43, 83, 8735962693]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime7,⟨prime100,⟨prime89,⟨prime116,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime118 : Nat.Prime 341427877364219557396646724019 :=
  large_order 341427877364219557396646724019 2 341427877364219557396646724018 99 [2, 3, 139, 1973, 4051, 8297, 6173372868560767]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime110,⟨prime111,⟨prime112,⟨prime113,⟨prime117,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_22 : 1 ≤ OeisA69922.a 22 := witness 22 435 (by decide) prime118

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime119 : Nat.Prime 7309 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime120 : Nat.Prime 73091 :=
  large_order 73091 2 73090 17 [2, 5, 7309]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime1,⟨prime119,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime121 : Nat.Prime 433469 :=
  large_order 433469 2 433468 19 [2, 2, 7, 113, 137]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime6,⟨prime53,⟨prime34,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime122 : Nat.Prime 127 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime123 : Nat.Prime 2609 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime124 : Nat.Prime 52181 :=
  large_order 52181 3 52180 16 [2, 2, 5, 2609]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime1,⟨prime123,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime125 : Nat.Prime 91873 :=
  large_order 91873 5 91872 17 [2, 2, 2, 2, 2, 3, 3, 11, 29]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime5,⟨prime7,⟨prime2,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime126 : Nat.Prime 7488267070307 :=
  large_order 7488267070307 2 7488267070306 43 [2, 11, 71, 52181, 91873]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime7,⟨prime73,⟨prime124,⟨prime125,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime127 : Nat.Prime 713257438446741751 :=
  large_order 713257438446741751 3 713257438446741750 60 [2, 3, 5, 5, 5, 127, 7488267070307]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime1,⟨prime1,⟨prime122,⟨prime126,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime128 : Nat.Prime 4279544630680450507 :=
  large_order 4279544630680450507 2 4279544630680450506 62 [2, 3, 713257438446741751]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime127,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime129 : Nat.Prime 20880467999847912034355032910963 :=
  large_order 20880467999847912034355032910963 5 20880467999847912034355032910962 105 [2, 7, 11, 73091, 433469, 4279544630680450507]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime6,⟨prime7,⟨prime120,⟨prime121,⟨prime128,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_23 : 1 ≤ OeisA69922.a 23 := witness 23 396 (by decide) prime129

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime130 : Nat.Prime 547 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime131 : Nat.Prime 389 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime132 : Nat.Prime 4993 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime133 : Nat.Prime 1198321 :=
  large_order 1198321 7 1198320 21 [2, 2, 2, 2, 3, 5, 4993]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime1,⟨prime132,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime134 : Nat.Prime 743 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime135 : Nat.Prime 3298921 :=
  large_order 3298921 13 3298920 22 [2, 2, 2, 3, 5, 37, 743]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime1,⟨prime11,⟨prime134,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime136 : Nat.Prime 215195214673 :=
  large_order 215195214673 10 215195214672 38 [2, 2, 2, 2, 3, 3, 3, 151, 3298921]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime5,⟨prime5,⟨prime60,⟨prime135,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime137 : Nat.Prime 1043652035955633219140149 :=
  large_order 1043652035955633219140149 2 1043652035955633219140148 80 [2, 2, 3, 3, 17, 17, 389, 1198321, 215195214673]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime5,⟨prime18,⟨prime18,⟨prime131,⟨prime133,⟨prime136,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime138 : Nat.Prime 1333735776850284124449081472843871 :=
  large_order 1333735776850284124449081472843871 19 1333735776850284124449081472843870 111 [2, 5, 11, 67, 317, 547, 1043652035955633219140149]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime1,⟨prime7,⟨prime51,⟨prime29,⟨prime130,⟨prime137,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_24 : 1 ≤ OeisA69922.a 24 := witness 24 95 (by decide) prime138

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime139 : Nat.Prime 449 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime140 : Nat.Prime 4493 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime141 : Nat.Prime 4668164099 :=
  large_order 4668164099 2 4668164098 33 [2, 13, 89, 449, 4493]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime39,⟨prime56,⟨prime139,⟨prime140,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime142 : Nat.Prime 2293 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime143 : Nat.Prime 6211 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime144 : Nat.Prime 569672921 :=
  large_order 569672921 3 569672920 30 [2, 2, 2, 5, 2293, 6211]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime1,⟨prime142,⟨prime143,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime145 : Nat.Prime 277 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime146 : Nat.Prime 73 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime147 : Nat.Prime 283 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime148 : Nat.Prime 1188601 :=
  large_order 1188601 11 1188600 21 [2, 2, 2, 3, 5, 5, 7, 283]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime1,⟨prime1,⟨prime6,⟨prime147,trivial⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime149 : Nat.Prime 867678731 :=
  large_order 867678731 6 867678730 30 [2, 5, 73, 1188601]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime1,⟨prime146,⟨prime148,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime150 : Nat.Prime 1442082050923 :=
  large_order 1442082050923 2 1442082050922 41 [2, 3, 277, 867678731]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime145,⟨prime149,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime151 : Nat.Prime 88817841970012523233890533447265721 :=
  large_order 88817841970012523233890533447265721 19 88817841970012523233890533447265720 117 [2, 2, 2, 3, 5, 193, 4668164099, 569672921, 1442082050923]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime1,⟨prime20,⟨prime141,⟨prime144,⟨prime150,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_25 : 1 ≤ OeisA69922.a 25 := witness 25 96 (by decide) prime151

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime152 : Nat.Prime 137143 :=
  large_order 137143 13 137142 18 [2, 3, 3, 19, 401]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime36,⟨prime31,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime153 : Nat.Prime 32233 :=
  large_order 32233 5 32232 15 [2, 2, 2, 3, 17, 79]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime18,⟨prime55,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime154 : Nat.Prime 751 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime155 : Nat.Prime 1122241 :=
  large_order 1122241 33 1122240 21 [2, 2, 2, 2, 2, 2, 3, 5, 7, 167]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime1,⟨prime6,⟨prime30,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime156 : Nat.Prime 2269 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime157 : Nat.Prime 948443 :=
  large_order 948443 2 948442 20 [2, 11, 19, 2269]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime7,⟨prime36,⟨prime156,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime158 : Nat.Prime 1896887 :=
  large_order 1896887 5 1896886 21 [2, 948443]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime157,trivial⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime159 : Nat.Prime 9878987497 :=
  large_order 9878987497 5 9878987496 34 [2, 2, 2, 3, 7, 31, 1896887]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime6,⟨prime10,⟨prime158,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime160 : Nat.Prime 832604021052320352701 :=
  large_order 832604021052320352701 2 832604021052320352700 70 [2, 2, 5, 5, 751, 1122241, 9878987497]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime1,⟨prime1,⟨prime154,⟨prime155,⟨prime159,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime161 : Nat.Prime 171329485421139157272254749873 :=
  large_order 171329485421139157272254749873 5 171329485421139157272254749872 98 [2, 2, 2, 2, 3, 7, 19, 32233, 832604021052320352701]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime6,⟨prime36,⟨prime153,⟨prime160,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime162 : Nat.Prime 6156119580207157310796674288400203819 :=
  large_order 6156119580207157310796674288400203819 2 6156119580207157310796674288400203818 123 [2, 131, 137143, 171329485421139157272254749873]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime23,⟨prime152,⟨prime161,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_26 : 1 ≤ OeisA69922.a 26 := witness 26 43 (by decide) prime162

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime163 : Nat.Prime 1289 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime164 : Nat.Prime 853 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime165 : Nat.Prime 13649 :=
  large_order 13649 3 13648 14 [2, 2, 2, 2, 853]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime164,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime166 : Nat.Prime 397 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime167 : Nat.Prime 244553 :=
  large_order 244553 3 244552 18 [2, 2, 2, 7, 11, 397]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime6,⟨prime7,⟨prime166,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime168 : Nat.Prime 3583 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime169 : Nat.Prime 13549817 :=
  large_order 13549817 3 13549816 24 [2, 2, 2, 7, 17, 43, 331]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime6,⟨prime18,⟨prime100,⟨prime61,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime170 : Nat.Prime 3761 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime171 : Nat.Prime 251 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime172 : Nat.Prime 16567 :=
  large_order 16567 3 16566 15 [2, 3, 11, 251]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime7,⟨prime171,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime173 : Nat.Prime 2990807377 :=
  large_order 2990807377 5 2990807376 32 [2, 2, 2, 2, 3, 3761, 16567]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime170,⟨prime172,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime174 : Nat.Prime 9873646942526348592797 :=
  large_order 9873646942526348592797 2 9873646942526348592796 74 [2, 2, 17, 3583, 13549817, 2990807377]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime18,⟨prime168,⟨prime169,⟨prime173,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime175 : Nat.Prime 443426488243037769948249630619149893039 :=
  large_order 443426488243037769948249630619149893039 7 443426488243037769948249630619149893038 129 [2, 17, 307, 1289, 13649, 244553, 9873646942526348592797]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime18,⟨prime35,⟨prime163,⟨prime165,⟨prime167,⟨prime174,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_27 : 1 ≤ OeisA69922.a 27 := witness 27 236 (by decide) prime175

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime176 : Nat.Prime 75703 :=
  large_order 75703 5 75702 17 [2, 3, 11, 31, 37]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime7,⟨prime10,⟨prime11,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime177 : Nat.Prime 6959 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime178 : Nat.Prime 1129501 :=
  large_order 1129501 6 1129500 21 [2, 2, 3, 3, 5, 5, 5, 251]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime5,⟨prime1,⟨prime1,⟨prime1,⟨prime171,trivial⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime179 : Nat.Prime 599 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime180 : Nat.Prime 808754227 :=
  large_order 808754227 2 808754226 30 [2, 3, 7, 17, 31, 61, 599]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime6,⟨prime18,⟨prime10,⟨prime45,⟨prime179,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime181 : Nat.Prime 2434350223271 :=
  large_order 2434350223271 7 2434350223270 42 [2, 5, 7, 43, 808754227]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime1,⟨prime6,⟨prime100,⟨prime180,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime182 : Nat.Prime 824880303460445331301 :=
  large_order 824880303460445331301 2 824880303460445331300 70 [2, 2, 3, 5, 5, 1129501, 2434350223271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime1,⟨prime1,⟨prime178,⟨prime181,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime183 : Nat.Prime 21468879198861834086358484661 :=
  large_order 21468879198861834086358484661 2 21468879198861834086358484660 95 [2, 2, 5, 11, 17, 6959, 824880303460445331301]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime1,⟨prime7,⟨prime18,⟨prime177,⟨prime182,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime184 : Nat.Prime 1459454407938627481190649787254781 :=
  large_order 1459454407938627481190649787254781 7 1459454407938627481190649787254780 111 [2, 2, 3, 5, 11, 103, 21468879198861834086358484661]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime1,⟨prime7,⟨prime15,⟨prime183,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime185 : Nat.Prime 33145523113253374862572728253364605812901 :=
  large_order 33145523113253374862572728253364605812901 10 33145523113253374862572728253364605812900 135 [2, 2, 3, 5, 5, 75703, 1459454407938627481190649787254781]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime1,⟨prime1,⟨prime176,⟨prime184,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_28 : 1 ≤ OeisA69922.a 28 := witness 28 165 (by decide) prime185

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime186 : Nat.Prime 1303 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime187 : Nat.Prime 263 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime188 : Nat.Prime 247451 :=
  large_order 247451 2 247450 18 [2, 5, 5, 7, 7, 101]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime1,⟨prime1,⟨prime6,⟨prime6,⟨prime8,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime189 : Nat.Prime 3499 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime190 : Nat.Prime 13997 :=
  large_order 13997 2 13996 14 [2, 2, 3499]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime189,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime191 : Nat.Prime 233 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime192 : Nat.Prime 6949 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime193 : Nat.Prime 2521 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime194 : Nat.Prime 181513 :=
  large_order 181513 5 181512 18 [2, 2, 2, 3, 3, 2521]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime5,⟨prime193,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime195 : Nat.Prime 897497 :=
  large_order 897497 3 897496 20 [2, 2, 2, 43, 2609]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime100,⟨prime123,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime196 : Nat.Prime 1582596581918972623 :=
  large_order 1582596581918972623 3 1582596581918972622 61 [2, 3, 233, 6949, 181513, 897497]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime191,⟨prime192,⟨prime194,⟨prime195,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime197 : Nat.Prime 911272700043196792622341079 :=
  large_order 911272700043196792622341079 11 911272700043196792622341078 90 [2, 67, 307, 13997, 1582596581918972623]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime51,⟨prime35,⟨prime190,⟨prime196,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime198 : Nat.Prime 328432611046458318567642391242135600727 :=
  large_order 328432611046458318567642391242135600727 3 328432611046458318567642391242135600726 128 [2, 3, 13, 71, 263, 247451, 911272700043196792622341079]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime39,⟨prime73,⟨prime187,⟨prime188,⟨prime197,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime199 : Nat.Prime 2567686153161211134561828214731016126483687 :=
  large_order 2567686153161211134561828214731016126483687 5 2567686153161211134561828214731016126483686 141 [2, 3, 1303, 328432611046458318567642391242135600727]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime186,⟨prime198,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_29 : 1 ≤ OeisA69922.a 29 := witness 29 218 (by decide) prime199

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime200 : Nat.Prime 1499 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime201 : Nat.Prime 152899 :=
  large_order 152899 13 152898 18 [2, 3, 17, 1499]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime18,⟨prime200,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime202 : Nat.Prime 1811 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime203 : Nat.Prime 1063 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime204 : Nat.Prime 12757 :=
  large_order 12757 2 12756 14 [2, 2, 3, 1063]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime203,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime205 : Nat.Prime 9270809 :=
  large_order 9270809 3 9270808 24 [2, 2, 2, 79, 14669]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime55,⟨prime101,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime206 : Nat.Prime 3257 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime207 : Nat.Prime 19543 :=
  large_order 19543 3 19542 15 [2, 3, 3257]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime206,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime208 : Nat.Prime 59 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime209 : Nat.Prime 929 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime210 : Nat.Prime 1924889 :=
  large_order 1924889 3 1924888 21 [2, 2, 2, 7, 37, 929]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime6,⟨prime11,⟨prime209,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime211 : Nat.Prime 500471141 :=
  large_order 500471141 2 500471140 29 [2, 2, 5, 13, 1924889]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime1,⟨prime39,⟨prime210,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime212 : Nat.Prime 16015076513 :=
  large_order 16015076513 3 16015076512 34 [2, 2, 2, 2, 2, 500471141]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime211,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime213 : Nat.Prime 28346685428011 :=
  large_order 28346685428011 2 28346685428010 45 [2, 3, 5, 59, 16015076513]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime208,⟨prime212,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime214 : Nat.Prime 2215917093278475893 :=
  large_order 2215917093278475893 2 2215917093278475892 61 [2, 2, 19543, 28346685428011]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime207,⟨prime213,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime215 : Nat.Prime 231610353346642536665526203714032313 :=
  large_order 231610353346642536665526203714032313 3 231610353346642536665526203714032312 118 [2, 2, 2, 61, 1811, 12757, 9270809, 2215917093278475893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime45,⟨prime202,⟨prime204,⟨prime205,⟨prime214,trivial⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime216 : Nat.Prime 205891132094649000000000000000000000000000019 :=
  large_order 205891132094649000000000000000000000000000019 10 205891132094649000000000000000000000000000018 148 [2, 3, 3, 17, 19, 152899, 231610353346642536665526203714032313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime18,⟨prime36,⟨prime201,⟨prime215,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_30 : 1 ≤ OeisA69922.a 30 := witness 30 19 (by decide) prime216

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime217 : Nat.Prime 1171 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime218 : Nat.Prime 27073 :=
  large_order 27073 5 27072 15 [2, 2, 2, 2, 2, 2, 3, 3, 47]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime5,⟨prime75,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime219 : Nat.Prime 3248761 :=
  large_order 3248761 7 3248760 22 [2, 2, 2, 3, 5, 27073]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime1,⟨prime218,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime220 : Nat.Prime 6173 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime221 : Nat.Prime 877 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime222 : Nat.Prime 31573 :=
  large_order 31573 5 31572 15 [2, 2, 3, 3, 877]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime5,⟨prime221,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime223 : Nat.Prime 154057 :=
  large_order 154057 5 154056 18 [2, 2, 2, 3, 7, 7, 131]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime6,⟨prime6,⟨prime23,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime224 : Nat.Prime 30195173 :=
  large_order 30195173 2 30195172 25 [2, 2, 7, 7, 154057]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime6,⟨prime6,⟨prime223,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime225 : Nat.Prime 240112015697 :=
  large_order 240112015697 3 240112015696 38 [2, 2, 2, 2, 7, 71, 30195173]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime6,⟨prime73,⟨prime224,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime226 : Nat.Prime 43434822967493119 :=
  large_order 43434822967493119 6 43434822967493118 56 [2, 3, 7, 59, 73, 240112015697]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime6,⟨prime208,⟨prime146,⟨prime225,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime227 : Nat.Prime 13713676655526602461871 :=
  large_order 13713676655526602461871 13 13713676655526602461870 74 [2, 5, 31573, 43434822967493119]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime1,⟨prime222,⟨prime226,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime228 : Nat.Prime 7618907339510914529741671471 :=
  large_order 7618907339510914529741671471 6 7618907339510914529741671470 93 [2, 3, 3, 5, 6173, 13713676655526602461871]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime1,⟨prime220,⟨prime227,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime229 : Nat.Prime 17069174130723235958610643029059314756044734489 :=
  large_order 17069174130723235958610643029059314756044734489 3 17069174130723235958610643029059314756044734488 154 [2, 2, 2, 11, 13, 17, 107, 283, 1171, 3248761, 7618907339510914529741671471]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime7,⟨prime39,⟨prime18,⟨prime40,⟨prime147,⟨prime217,⟨prime219,⟨prime228,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_31 : 1 ≤ OeisA69922.a 31 := witness 31 58 (by decide) prime229

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime230 : Nat.Prime 15451 :=
  large_order 15451 3 15450 14 [2, 3, 5, 5, 103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime1,⟨prime15,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime231 : Nat.Prime 1399 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime232 : Nat.Prime 25183 :=
  large_order 25183 5 25182 15 [2, 3, 3, 1399]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime231,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime233 : Nat.Prime 212593 :=
  large_order 212593 5 212592 18 [2, 2, 2, 2, 3, 43, 103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime100,⟨prime15,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime234 : Nat.Prime 850373 :=
  large_order 850373 2 850372 20 [2, 2, 212593]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime233,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime235 : Nat.Prime 887 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime236 : Nat.Prime 593 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime237 : Nat.Prime 231271 :=
  large_order 231271 6 231270 18 [2, 3, 5, 13, 593]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime39,⟨prime236,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime238 : Nat.Prime 34690651 :=
  large_order 34690651 2 34690650 26 [2, 3, 5, 5, 231271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime1,⟨prime237,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime239 : Nat.Prime 271 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime240 : Nat.Prime 3443441 :=
  large_order 3443441 15 3443440 22 [2, 2, 2, 2, 5, 7, 11, 13, 43]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime1,⟨prime6,⟨prime7,⟨prime39,⟨prime100,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime241 : Nat.Prime 247927753 :=
  large_order 247927753 5 247927752 28 [2, 2, 2, 3, 3, 3443441]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime5,⟨prime240,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime242 : Nat.Prime 575108091523981 :=
  large_order 575108091523981 6 575108091523980 50 [2, 2, 3, 3, 5, 7, 7, 263, 247927753]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime5,⟨prime1,⟨prime6,⟨prime6,⟨prime187,⟨prime241,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime243 : Nat.Prime 1870251513635986213 :=
  large_order 1870251513635986213 2 1870251513635986212 61 [2, 2, 3, 271, 575108091523981]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime239,⟨prime242,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime244 : Nat.Prime 8977608920989485547144493508637 :=
  large_order 8977608920989485547144493508637 2 8977608920989485547144493508636 103 [2, 2, 3, 13, 887, 34690651, 1870251513635986213]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime39,⟨prime235,⟨prime238,⟨prime243,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime245 : Nat.Prime 1461501637330902918203684832716283019655932543837 :=
  large_order 1461501637330902918203684832716283019655932543837 2 1461501637330902918203684832716283019655932543836 161 [2, 2, 3, 41, 15451, 25183, 850373, 8977608920989485547144493508637]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime19,⟨prime230,⟨prime232,⟨prime234,⟨prime244,trivial⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_32 : 1 ≤ OeisA69922.a 32 := witness 32 861 (by decide) prime245

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime246 : Nat.Prime 47431 :=
  large_order 47431 12 47430 16 [2, 3, 3, 5, 17, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime1,⟨prime18,⟨prime10,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime247 : Nat.Prime 1987 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime248 : Nat.Prime 198701 :=
  large_order 198701 2 198700 18 [2, 2, 5, 5, 1987]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime1,⟨prime1,⟨prime247,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime249 : Nat.Prime 557 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime250 : Nat.Prime 199 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime251 : Nat.Prime 1117 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime252 : Nat.Prime 11171 :=
  large_order 11171 2 11170 14 [2, 5, 1117]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime1,⟨prime251,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime253 : Nat.Prime 22343 :=
  large_order 22343 5 22342 15 [2, 11171]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime252,trivial⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime254 : Nat.Prime 236522999 :=
  large_order 236522999 11 236522998 28 [2, 67, 79, 22343]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime51,⟨prime55,⟨prime253,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime255 : Nat.Prime 142428000399827 :=
  large_order 142428000399827 2 142428000399826 48 [2, 17, 89, 199, 236522999]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime18,⟨prime56,⟨prime250,⟨prime254,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime256 : Nat.Prime 443 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime257 : Nat.Prime 12143 :=
  large_order 12143 10 12142 14 [2, 13, 467]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime39,⟨prime99,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime258 : Nat.Prime 1429 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime259 : Nat.Prime 40013 :=
  large_order 40013 2 40012 16 [2, 2, 7, 1429]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime6,⟨prime258,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime260 : Nat.Prime 480157 :=
  large_order 480157 2 480156 19 [2, 2, 3, 40013]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime259,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime261 : Nat.Prime 11661092903 :=
  large_order 11661092903 5 11661092902 34 [2, 12143, 480157]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime257,⟨prime260,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime262 : Nat.Prime 23322185807 :=
  large_order 23322185807 5 23322185806 35 [2, 11661092903]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime261,trivial⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime263 : Nat.Prime 5496479462250533 :=
  large_order 5496479462250533 3 5496479462250532 53 [2, 2, 7, 19, 443, 23322185807]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime6,⟨prime36,⟨prime256,⟨prime262,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime264 : Nat.Prime 10992958924501067 :=
  large_order 10992958924501067 2 10992958924501066 54 [2, 5496479462250533]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime263,trivial⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime265 : Nat.Prime 36628106468453837632278726971878147 :=
  large_order 36628106468453837632278726971878147 3 36628106468453837632278726971878146 115 [2, 3, 7, 557, 142428000399827, 10992958924501067]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime6,⟨prime249,⟨prime255,⟨prime264,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime266 : Nat.Prime 129110040087761027839616029934664535539337183380571 :=
  large_order 129110040087761027839616029934664535539337183380571 3 129110040087761027839616029934664535539337183380570 167 [2, 3, 5, 7, 13, 137, 47431, 198701, 36628106468453837632278726971878147]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime6,⟨prime39,⟨prime34,⟨prime246,⟨prime248,⟨prime265,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_33 : 1 ≤ OeisA69922.a 33 := witness 33 58 (by decide) prime266

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime267 : Nat.Prime 773 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime268 : Nat.Prime 15461 :=
  large_order 15461 2 15460 14 [2, 2, 5, 773]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime1,⟨prime267,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime269 : Nat.Prime 4019861 :=
  large_order 4019861 2 4019860 22 [2, 2, 5, 13, 15461]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime1,⟨prime39,⟨prime268,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime270 : Nat.Prime 4547 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime271 : Nat.Prime 349 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime272 : Nat.Prime 1831 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime273 : Nat.Prime 15336457 :=
  large_order 15336457 10 15336456 24 [2, 2, 2, 3, 349, 1831]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime271,⟨prime272,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime274 : Nat.Prime 4232862133 :=
  large_order 4232862133 2 4232862132 32 [2, 2, 3, 23, 15336457]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime14,⟨prime273,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime275 : Nat.Prime 5099 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime276 : Nat.Prime 10909 :=
  large_order 10909 2 10908 14 [2, 2, 3, 3, 3, 101]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime5,⟨prime5,⟨prime8,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime277 : Nat.Prime 17148949 :=
  large_order 17148949 6 17148948 25 [2, 2, 3, 131, 10909]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime23,⟨prime276,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime278 : Nat.Prime 174884981903 :=
  large_order 174884981903 5 174884981902 38 [2, 5099, 17148949]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime275,⟨prime277,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime279 : Nat.Prime 947 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime280 : Nat.Prime 2803 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime281 : Nat.Prime 11213 :=
  large_order 11213 2 11212 14 [2, 2, 2803]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime280,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime282 : Nat.Prime 6615671 :=
  large_order 6615671 41 6615670 23 [2, 5, 59, 11213]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime1,⟨prime208,⟨prime281,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime283 : Nat.Prime 250601617481 :=
  large_order 250601617481 3 250601617480 38 [2, 2, 2, 5, 947, 6615671]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime1,⟨prime279,⟨prime282,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime284 : Nat.Prime 502738012157454885728311006004811845429 :=
  large_order 502738012157454885728311006004811845429 2 502738012157454885728311006004811845428 129 [2, 2, 149, 4547, 4232862133, 174884981903, 250601617481]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime84,⟨prime270,⟨prime274,⟨prime278,⟨prime283,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime285 : Nat.Prime 407217789847538457439931914863897594797491 :=
  large_order 407217789847538457439931914863897594797491 3 407217789847538457439931914863897594797490 139 [2, 3, 3, 3, 3, 5, 502738012157454885728311006004811845429]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime5,⟨prime5,⟨prime1,⟨prime284,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime286 : Nat.Prime 11756638905368616011414050501310355554617941909569683 :=
  large_order 11756638905368616011414050501310355554617941909569683 2 11756638905368616011414050501310355554617941909569682 173 [2, 3, 3, 3, 7, 19, 4019861, 407217789847538457439931914863897594797491]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime5,⟨prime6,⟨prime36,⟨prime269,⟨prime285,trivial⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_34 : 1 ≤ OeisA69922.a 34 := witness 34 147 (by decide) prime286

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime287 : Nat.Prime 239 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime288 : Nat.Prime 269 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime289 : Nat.Prime 97 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime290 : Nat.Prime 334651 :=
  large_order 334651 2 334650 19 [2, 3, 5, 5, 23, 97]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime1,⟨prime14,⟨prime289,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime291 : Nat.Prime 4517 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime292 : Nat.Prime 135511 :=
  large_order 135511 3 135510 18 [2, 3, 5, 4517]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime291,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime293 : Nat.Prime 168846707 :=
  large_order 168846707 2 168846706 28 [2, 7, 89, 135511]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime6,⟨prime56,⟨prime292,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime294 : Nat.Prime 27701 :=
  large_order 27701 2 27700 15 [2, 2, 5, 5, 277]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime1,⟨prime1,⟨prime145,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime295 : Nat.Prime 118227869 :=
  large_order 118227869 2 118227868 27 [2, 2, 11, 97, 27701]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime7,⟨prime289,⟨prime294,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime296 : Nat.Prime 7351 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime297 : Nat.Prime 163021 :=
  large_order 163021 6 163020 18 [2, 2, 3, 5, 11, 13, 19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime1,⟨prime7,⟨prime39,⟨prime36,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime298 : Nat.Prime 1087 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime299 : Nat.Prime 3930593 :=
  large_order 3930593 3 3930592 22 [2, 2, 2, 2, 2, 113, 1087]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime53,⟨prime298,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime300 : Nat.Prime 19211 :=
  large_order 19211 6 19210 15 [2, 5, 17, 113]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime1,⟨prime18,⟨prime53,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime301 : Nat.Prime 9605501 :=
  large_order 9605501 2 9605500 24 [2, 2, 5, 5, 5, 19211]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime1,⟨prime1,⟨prime1,⟨prime300,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime302 : Nat.Prime 427834238446330594411588369 :=
  large_order 427834238446330594411588369 7 427834238446330594411588368 89 [2, 2, 2, 2, 3, 197, 7351, 163021, 3930593, 9605501]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime46,⟨prime296,⟨prime297,⟨prime299,⟨prime301,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime303 : Nat.Prime 1102507499354148695951786433413508348166942596435547243 :=
  large_order 1102507499354148695951786433413508348166942596435547243 5 1102507499354148695951786433413508348166942596435547242 180 [2, 3, 239, 269, 334651, 168846707, 118227869, 427834238446330594411588369]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime287,⟨prime288,⟨prime290,⟨prime293,⟨prime295,⟨prime302,trivial⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_35 : 1 ≤ OeisA69922.a 35 := witness 35 368 (by decide) prime303

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime304 : Nat.Prime 8951 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime305 : Nat.Prime 5657033 :=
  large_order 5657033 3 5657032 23 [2, 2, 2, 79, 8951]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime55,⟨prime304,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime306 : Nat.Prime 1013 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime307 : Nat.Prime 373 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime308 : Nat.Prime 1511 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime309 : Nat.Prime 9939359 :=
  large_order 9939359 11 9939358 24 [2, 11, 13, 23, 1511]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime7,⟨prime39,⟨prime14,⟨prime308,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime310 : Nat.Prime 2087265391 :=
  large_order 2087265391 12 2087265390 31 [2, 3, 5, 7, 9939359]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime6,⟨prime309,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime311 : Nat.Prime 7687 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime312 : Nat.Prime 6299599 :=
  large_order 6299599 11 6299598 23 [2, 3, 47, 89, 251]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime75,⟨prime56,⟨prime171,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime313 : Nat.Prime 62995991 :=
  large_order 62995991 11 62995990 26 [2, 5, 6299599]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime1,⟨prime312,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime314 : Nat.Prime 6491 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime315 : Nat.Prime 467353 :=
  large_order 467353 5 467352 19 [2, 2, 2, 3, 3, 6491]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime5,⟨prime314,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime316 : Nat.Prime 586060663 :=
  large_order 586060663 5 586060662 30 [2, 3, 11, 19, 467353]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime7,⟨prime36,⟨prime315,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime317 : Nat.Prime 23662107399250035334297297 :=
  large_order 23662107399250035334297297 5 23662107399250035334297296 85 [2, 2, 2, 2, 3, 3, 3, 193, 7687, 62995991, 586060663]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime5,⟨prime5,⟨prime20,⟨prime311,⟨prime313,⟨prime316,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime318 : Nat.Prime 9505820885490293938165646903965860107437 :=
  large_order 9505820885490293938165646903965860107437 5 9505820885490293938165646903965860107436 133 [2, 2, 3, 43, 373, 2087265391, 23662107399250035334297297]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime100,⟨prime307,⟨prime310,⟨prime317,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime319 : Nat.Prime 4333228450650750491712810141172837329975156451 :=
  large_order 4333228450650750491712810141172837329975156451 2 4333228450650750491712810141172837329975156450 152 [2, 3, 3, 5, 5, 1013, 9505820885490293938165646903965860107437]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime1,⟨prime1,⟨prime306,⟨prime318,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime320 : Nat.Prime 106387358923716524807713475752456393740167855629859292221 :=
  large_order 106387358923716524807713475752456393740167855629859292221 2 106387358923716524807713475752456393740167855629859292220 187 [2, 2, 5, 7, 31, 5657033, 4333228450650750491712810141172837329975156451]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime1,⟨prime6,⟨prime10,⟨prime305,⟨prime319,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_36 : 1 ≤ OeisA69922.a 36 := witness 36 1085 (by decide) prime320

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime321 : Nat.Prime 144061 :=
  large_order 144061 2 144060 18 [2, 2, 3, 5, 7, 7, 7, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime1,⟨prime6,⟨prime6,⟨prime6,⟨prime6,trivial⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime322 : Nat.Prime 92251 :=
  large_order 92251 2 92250 17 [2, 3, 3, 5, 5, 5, 41]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime1,⟨prime1,⟨prime1,⟨prime19,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime323 : Nat.Prime 281 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime324 : Nat.Prime 2549 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime325 : Nat.Prime 12892843 :=
  large_order 12892843 2 12892842 24 [2, 3, 3, 281, 2549]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime323,⟨prime324,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime326 : Nat.Prime 6582952003274308873 :=
  large_order 6582952003274308873 11 6582952003274308872 63 [2, 2, 2, 3, 3, 3, 7, 19, 31, 37, 37, 37, 37, 37, 37, 43, 67]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime5,⟨prime5,⟨prime6,⟨prime36,⟨prime10,⟨prime11,⟨prime11,⟨prime11,⟨prime11,⟨prime11,⟨prime11,⟨prime100,⟨prime51,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime327 : Nat.Prime 37696910556349226478851178878556546236169271726322140867 :=
  large_order 37696910556349226478851178878556546236169271726322140867 2 37696910556349226478851178878556546236169271726322140866 185 [2, 3, 3, 3, 3, 13, 19, 31, 37, 43, 67, 73, 127, 137, 199, 144061, 92251, 12892843, 6582952003274308873]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime5,⟨prime5,⟨prime39,⟨prime36,⟨prime10,⟨prime11,⟨prime100,⟨prime51,⟨prime146,⟨prime122,⟨prime34,⟨prime250,⟨prime321,⟨prime322,⟨prime325,⟨prime326,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime328 : Nat.Prime 10555134955777783414078330085995832946127396083370199442761 :=
  large_order 10555134955777783414078330085995832946127396083370199442761 3 10555134955777783414078330085995832946127396083370199442760 193 [2, 2, 2, 5, 7, 37696910556349226478851178878556546236169271726322140867]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime1,⟨prime6,⟨prime327,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_37 : 1 ≤ OeisA69922.a 37 := witness 37 244 (by decide) prime328

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime329 : Nat.Prime 53 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime330 : Nat.Prime 17491 :=
  large_order 17491 3 17490 15 [2, 3, 5, 11, 53]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime7,⟨prime329,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime331 : Nat.Prime 421 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime332 : Nat.Prime 1153 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime333 : Nat.Prime 59957 :=
  large_order 59957 2 59956 16 [2, 2, 13, 1153]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime39,⟨prime332,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime334 : Nat.Prime 3237679 :=
  large_order 3237679 6 3237678 22 [2, 3, 3, 3, 59957]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime5,⟨prime5,⟨prime333,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime335 : Nat.Prime 13630628591 :=
  large_order 13630628591 13 13630628590 34 [2, 5, 421, 3237679]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime1,⟨prime331,⟨prime334,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime336 : Nat.Prime 2311 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime337 : Nat.Prime 2075279 :=
  large_order 2075279 13 2075278 21 [2, 449, 2311]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime139,⟨prime336,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime338 : Nat.Prime 37334788029751 :=
  large_order 37334788029751 6 37334788029750 46 [2, 3, 5, 5, 5, 17, 17, 83, 2075279]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime1,⟨prime1,⟨prime18,⟨prime18,⟨prime89,⟨prime337,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime339 : Nat.Prime 1075911801979993982060429252856123779115487368830416064610847 :=
  large_order 1075911801979993982060429252856123779115487368830416064610847 465120831205859069037761801492562539138527343458269583433721 2189673291385000813036857703026 101 [2, 3, 41, 17491, 13630628591, 37334788029751]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime19,⟨prime330,⟨prime335,⟨prime338,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_38 : 1 ≤ OeisA69922.a 38 := witness 38 543 (by decide) prime339

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime340 : Nat.Prime 2414611301 :=
  large_order 2414611301 2 2414611300 32 [2, 2, 5, 5, 23, 79, 97, 137]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime1,⟨prime1,⟨prime14,⟨prime55,⟨prime289,⟨prime34,trivial⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime341 : Nat.Prime 4829222603 :=
  large_order 4829222603 2 4829222602 33 [2, 2414611301]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime340,trivial⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime342 : Nat.Prime 3776452075547 :=
  large_order 3776452075547 2 3776452075546 42 [2, 17, 23, 4829222603]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime18,⟨prime14,⟨prime341,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime343 : Nat.Prime 2017 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime344 : Nat.Prime 8887 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime345 : Nat.Prime 10627 :=
  large_order 10627 5 10626 14 [2, 3, 7, 11, 23]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime6,⟨prime7,⟨prime14,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime346 : Nat.Prime 541 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime347 : Nat.Prime 16231 :=
  large_order 16231 3 16230 14 [2, 3, 5, 541]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime346,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime348 : Nat.Prime 1330943 :=
  large_order 1330943 5 1330942 21 [2, 41, 16231]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime19,⟨prime347,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime349 : Nat.Prime 1361 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime350 : Nat.Prime 2039 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime351 : Nat.Prime 194255531 :=
  large_order 194255531 2 194255530 28 [2, 5, 7, 1361, 2039]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime1,⟨prime6,⟨prime349,⟨prime350,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime352 : Nat.Prime 71347 :=
  large_order 71347 2 71346 17 [2, 3, 11, 23, 47]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime7,⟨prime14,⟨prime75,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime353 : Nat.Prime 428083 :=
  large_order 428083 13 428082 19 [2, 3, 71347]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime352,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime354 : Nat.Prime 7703 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime355 : Nat.Prime 2126029 :=
  large_order 2126029 6 2126028 22 [2, 2, 3, 23, 7703]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime14,⟨prime354,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime356 : Nat.Prime 276582697290742487 :=
  large_order 276582697290742487 5 276582697290742486 58 [2, 7, 7, 7, 443, 428083, 2126029]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime6,⟨prime6,⟨prime6,⟨prime256,⟨prime353,⟨prime355,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime357 : Nat.Prime 2717324183567075629279861903902899 :=
  large_order 2717324183567075629279861903902899 2 2717324183567075629279861903902898 112 [2, 19, 1330943, 194255531, 276582697290742487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime36,⟨prime348,⟨prime351,⟨prime356,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime358 : Nat.Prime 15528677392611836489601154752789464980530935011 :=
  large_order 15528677392611836489601154752789464980530935011 11 15528677392611836489601154752789464980530935010 154 [2, 3, 5, 2017, 8887, 10627, 2717324183567075629279861903902899]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime343,⟨prime344,⟨prime345,⟨prime357,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime359 : Nat.Prime 112595147462071192539789448988889059930192105219196517009952641 :=
  large_order 112595147462071192539789448988889059930192105219196517009952641 11 112595147462071192539789448988889059930192105219196517009952640 207 [2, 2, 2, 2, 2, 2, 2, 3, 5, 3776452075547, 15528677392611836489601154752789464980530935011]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime1,⟨prime342,⟨prime358,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_39 : 1 ≤ OeisA69922.a 39 := witness 39 682 (by decide) prime359

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime360 : Nat.Prime 5347 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime361 : Nat.Prime 32083 :=
  large_order 32083 2 32082 15 [2, 3, 5347]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime360,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime362 : Nat.Prime 13249 :=
  large_order 13249 7 13248 14 [2, 2, 2, 2, 2, 2, 3, 3, 23]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime5,⟨prime14,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime363 : Nat.Prime 847937 :=
  large_order 847937 3 847936 20 [2, 2, 2, 2, 2, 2, 13249]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime362,trivial⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime364 : Nat.Prime 2957 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime365 : Nat.Prime 59141 :=
  large_order 59141 3 59140 16 [2, 2, 5, 2957]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime1,⟨prime364,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime366 : Nat.Prime 223 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime367 : Nat.Prime 516469 :=
  large_order 516469 6 516468 19 [2, 2, 3, 193, 223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime5,⟨prime20,⟨prime366,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime368 : Nat.Prime 491 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime369 : Nat.Prime 3923 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime370 : Nat.Prime 9679 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime371 : Nat.Prime 3221 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime372 : Nat.Prime 181 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime373 : Nat.Prime 154937 :=
  large_order 154937 3 154936 18 [2, 2, 2, 107, 181]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime40,⟨prime372,trivial⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime374 : Nat.Prime 709 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime375 : Nat.Prime 538841 :=
  large_order 538841 3 538840 20 [2, 2, 2, 5, 19, 709]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime1,⟨prime36,⟨prime374,trivial⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime376 : Nat.Prime 3233047 :=
  large_order 3233047 5 3233046 22 [2, 3, 538841]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime375,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime377 : Nat.Prime 109923599 :=
  large_order 109923599 11 109923598 27 [2, 17, 3233047]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime18,⟨prime376,trivial⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime378 : Nat.Prime 115859252028463939777 :=
  large_order 115859252028463939777 7 115859252028463939776 67 [2, 2, 2, 2, 2, 2, 3, 11, 3221, 154937, 109923599]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime0,⟨prime5,⟨prime7,⟨prime371,⟨prime373,⟨prime377,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime379 : Nat.Prime 118868580240651262148767799 :=
  large_order 118868580240651262148767799 11 118868580240651262148767798 87 [2, 53, 9679, 115859252028463939777]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime329,⟨prime370,⟨prime378,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime380 : Nat.Prime 53117318267367745361606265174805431931 :=
  large_order 53117318267367745361606265174805431931 3 53117318267367745361606265174805431930 126 [2, 3, 5, 11, 19, 37, 491, 3923, 118868580240651262148767799]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime7,⟨prime36,⟨prime11,⟨prime368,⟨prime369,⟨prime379,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime381 : Nat.Prime 3244883125697040566227608374070392999056613404199 :=
  large_order 3244883125697040566227608374070392999056613404199 7 3244883125697040566227608374070392999056613404198 162 [2, 59141, 516469, 53117318267367745361606265174805431931]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime365,⟨prime367,⟨prime380,trivial⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem prime382 : Nat.Prime 12089258196146291747061760000000000000000000000000000000000001551 :=
  large_order 12089258196146291747061760000000000000000000000000000000000001551 6 12089258196146291747061760000000000000000000000000000000000001550 213 [2, 3, 5, 5, 11, 83, 32083, 847937, 3244883125697040566227608374070392999056613404199]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (primes_of_all ⟨prime0,⟨prime5,⟨prime1,⟨prime1,⟨prime7,⟨prime89,⟨prime361,⟨prime363,⟨prime381,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem case_40 : 1 ≤ OeisA69922.a 40 := witness 40 1551 (by decide) prime382

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem group1 (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 8) : 1 ≤ OeisA69922.a n := by
  by_cases h1 : n = 1
  · subst n; exact case_1
  by_cases h2 : n = 2
  · subst n; exact case_2
  by_cases h3 : n = 3
  · subst n; exact case_3
  by_cases h4 : n = 4
  · subst n; exact case_4
  by_cases h5 : n = 5
  · subst n; exact case_5
  by_cases h6 : n = 6
  · subst n; exact case_6
  by_cases h7 : n = 7
  · subst n; exact case_7
  have h : n = 8 := by omega
  subst n; exact case_8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem group9 (n : ℕ) (lo : 9 ≤ n) (hi : n ≤ 16) : 1 ≤ OeisA69922.a n := by
  by_cases h9 : n = 9
  · subst n; exact case_9
  by_cases h10 : n = 10
  · subst n; exact case_10
  by_cases h11 : n = 11
  · subst n; exact case_11
  by_cases h12 : n = 12
  · subst n; exact case_12
  by_cases h13 : n = 13
  · subst n; exact case_13
  by_cases h14 : n = 14
  · subst n; exact case_14
  by_cases h15 : n = 15
  · subst n; exact case_15
  have h : n = 16 := by omega
  subst n; exact case_16

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem group17 (n : ℕ) (lo : 17 ≤ n) (hi : n ≤ 24) : 1 ≤ OeisA69922.a n := by
  by_cases h17 : n = 17
  · subst n; exact case_17
  by_cases h18 : n = 18
  · subst n; exact case_18
  by_cases h19 : n = 19
  · subst n; exact case_19
  by_cases h20 : n = 20
  · subst n; exact case_20
  by_cases h21 : n = 21
  · subst n; exact case_21
  by_cases h22 : n = 22
  · subst n; exact case_22
  by_cases h23 : n = 23
  · subst n; exact case_23
  have h : n = 24 := by omega
  subst n; exact case_24

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem group25 (n : ℕ) (lo : 25 ≤ n) (hi : n ≤ 32) : 1 ≤ OeisA69922.a n := by
  by_cases h25 : n = 25
  · subst n; exact case_25
  by_cases h26 : n = 26
  · subst n; exact case_26
  by_cases h27 : n = 27
  · subst n; exact case_27
  by_cases h28 : n = 28
  · subst n; exact case_28
  by_cases h29 : n = 29
  · subst n; exact case_29
  by_cases h30 : n = 30
  · subst n; exact case_30
  by_cases h31 : n = 31
  · subst n; exact case_31
  have h : n = 32 := by omega
  subst n; exact case_32

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem group33 (n : ℕ) (lo : 33 ≤ n) (hi : n ≤ 40) : 1 ≤ OeisA69922.a n := by
  by_cases h33 : n = 33
  · subst n; exact case_33
  by_cases h34 : n = 34
  · subst n; exact case_34
  by_cases h35 : n = 35
  · subst n; exact case_35
  by_cases h36 : n = 36
  · subst n; exact case_36
  by_cases h37 : n = 37
  · subst n; exact case_37
  by_cases h38 : n = 38
  · subst n; exact case_38
  by_cases h39 : n = 39
  · subst n; exact case_39
  have h : n = 40 := by omega
  subst n; exact case_40

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem range_1_40 (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 40) : 1 ≤ OeisA69922.a n := by

  by_cases h1 : n ≤ 8
  · exact group1 n (by omega) h1

  by_cases h9 : n ≤ 16
  · exact group9 n (by omega) h9

  by_cases h17 : n ≤ 24
  · exact group17 n (by omega) h17

  by_cases h25 : n ≤ 32
  · exact group25 n (by omega) h25

  exact group33 n (by omega) hi

end SelfPowerCases

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA69922_conjecture_R2.H1 := by
  intro n positive upper
  exact SelfPowerCases.range_1_40 n positive upper
