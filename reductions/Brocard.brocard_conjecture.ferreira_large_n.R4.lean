import FormalConjectures.Wikipedia.BrocardConjecture
import Mathlib

/-!
# Prime counts between consecutive prime squares
Credit: @ordinarybob. The weight is Ferreira's from arXiv:2307.08725v4,
specialized to lambda = 1/2 and c = 1. The reduction needs two fixed
one-sided bounds sampled at square endpoints. Each prime in a unit square
interval has negligible normalized weight, so the two bounds would imply
arbitrarily many primes there. Independently, Chebyshev's estimates already
give rich consecutive-prime-square intervals in every sufficiently large
dyadic block.
-/

open Nat Filter Real Finset
namespace OMA.BrocardBlocks

/-- The annulus from m squared to (2m) squared contains more than B*m primes
for every fixed B, once m is sufficiently large. -/
theorem prime_annulus (B : ℕ) : ∀ᶠ m : ℕ in atTop,
    (m^2).primeCounting+B*m < ((2*m)^2).primeCounting := by
  have c : 0<Real.log 2 := Real.log_pos (by norm_num)
  have slow := Real.isLittleO_log_id_atTop.bound
    (show 0<Real.log 2 / (64*((B:ℝ)+2)) by positivity)
  have sqT : Tendsto (fun m : ℕ => ((m:ℝ)^2)) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2≠0)).comp tendsto_natCast_atTop_atTop
  have upper := sqT.eventually (Chebyshev.eventually_primeCounting_le c)
  have slowN := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually slow
  filter_upwards [eventually_ge_atTop 16,upper,slowN] with m hm up slowM
  let x : ℝ := m
  let L := Real.log x
  let c' := Real.log 2
  have xx : (16:ℝ)≤x := by dsimp [x]; exact_mod_cast hm
  have xp : 0<x := by linarith
  have lp : 0<L := Real.log_pos (by linarith)
  have log4 : Real.log 4=2*c' := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num [c']
  have lx : 4*c'≤L := by
    have z := Real.log_le_log (show 0<(2:ℝ)^4 by norm_num) (show (2:ℝ)^4≤x by norm_num; exact xx)
    simpa [Real.log_pow,c',L] using z
  have sl : L*(64*((B:ℝ)+2))≤c'*x := by
    change ‖Real.log x‖ ≤ c'/(64*((B:ℝ)+2))*‖x‖ at slowM
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos lp,abs_of_pos xp] at slowM
    apply (le_div_iff₀ (by positivity : 0<64*((B:ℝ)+2))).mp
    calc L ≤ _ := slowM
         _ = _ := by ring
  have up' : ((m^2).primeCounting:ℝ)*(2*L) ≤ (3*c')*x^2 := by
    have ff : ⌊((m:ℝ)^2)⌋₊=m^2 := by
      have ee : (m:ℝ)^2 = ((m^2:ℕ):ℝ) := by norm_cast
      exact (congrArg (fun a : ℝ => ⌊a⌋₊) ee).trans (Nat.floor_natCast (R:=ℝ) (m^2))
    rw [ff,Real.log_pow,log4] at up
    apply (le_div_iff₀ (by positivity : 0<2*L)).mp
    simpa [x,L,c',show 2*Real.log 2+Real.log 2=3*Real.log 2 by ring] using up
  let Y : ℕ := (2*m)^2
  have yy : (Y:ℝ)=(2*x)^2 := by dsimp [Y,x]; norm_cast
  have logY : Real.log (Y:ℝ)=2*(Real.log 2+L) := by
    rw [yy,Real.log_pow,Real.log_mul (by norm_num) xp.ne']; norm_num [L]
  have yp : 0<Real.log (Y:ℝ) := by rw [logY]; positivity
  have ly : Real.log (Y:ℝ) ≤ (5/2)*L := by rw [logY]; change 2*(c'+L) ≤ _; linarith
  have err : Real.log ((Y:ℝ)+1) ≤ 4*L := by
    have h1 : (Y:ℝ)+1 ≤ (2*x)^3 := by rw [yy]; nlinarith [sq_nonneg (2*x),mul_nonneg (sub_nonneg.mpr xx) (sq_nonneg x)]
    apply (Real.log_le_log (by positivity) h1).trans
    rw [Real.log_pow,Real.log_mul (by norm_num) xp.ne']
    change (3:ℝ)*(c'+L) ≤ _
    linarith
  have low := (div_le_iff₀ yp).mp (Chebyshev.pi_ge Y)
  have lower : 4*x^2*c'-4*L ≤ (Y.primeCounting:ℝ)*((5/2)*L) := by
    calc _ ≤ (Y:ℝ)*Real.log 2-Real.log ((Y:ℝ)+1) := by rw [yy] at err ⊢; dsimp [c']; nlinarith only [err]
         _ ≤ _ := low
         _ ≤ _ := mul_le_mul_of_nonneg_left ly (by positivity)
  by_contra! bad
  have b : (Y.primeCounting:ℝ) ≤ (m^2).primeCounting + (B:ℝ)*x := by dsimp [Y,x]; exact_mod_cast bad
  have ub := mul_le_mul_of_nonneg_right b (show 0≤(5/2)*L by positivity)
  have msl := mul_le_mul_of_nonneg_left sl xp.le
  have e : 64*L ≤ c'*x := by nlinarith [show 0≤(B:ℝ)*L by positivity]
  have ex : c'*x ≤ c'*x^2 := by nlinarith [mul_nonneg (show 0≤c'*x by positivity) (show 0≤x-1 by linarith)]
  have cp : 0 < c'*x^2 := by positivity
  nlinarith only [lower,up',ub,msl,e,ex,cp,show 0 ≤ x*L by positivity]

end OMA.BrocardBlocks

namespace OMA.BrocardInterval
open Nat Filter Finset
set_option maxHeartbeats 800000 in
/-- An unconditional counterpart. In each sufficiently large dyadic block of
lower primes there is a consecutive-prime-square interval with more than b primes. -/
theorem rich_in_every_dyadic_block (b : ℕ) : ∀ᶠ n : ℕ in atTop,
    let P := Nat.nth Nat.Prime
    ∃ j, n≤j ∧ P j<2*P n ∧ b<((Ioo ((P j)^2) ((P (j+1))^2)).filter Nat.Prime).card := by
  let P (n : ℕ) := Nat.nth Nat.Prime n
  let volume (n : ℕ) := ((Ioo ((P n)^2) ((P (n+1))^2)).filter Nat.Prime).card
  have count_step (n : ℕ) : ((P n)^2).primeCounting + volume n =
      ((P (n+1))^2).primeCounting := by
    have mono : P n ≤ P (n+1) := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
    have sub := Nat.primesLE_mono (Nat.pow_le_pow_left mono 2)
    have eq : ((P (n+1))^2).primesLE \ ((P n)^2).primesLE =
        (Ioo ((P n)^2) ((P (n+1))^2)).filter Nat.Prime := by
      ext q
      simp only [Finset.mem_sdiff,Nat.mem_primesLE,Finset.mem_filter,Finset.mem_Ioo]
      constructor
      · rintro ⟨⟨le,pr⟩,h⟩
        have ne : q ≠ (P (n+1))^2 := by
          rintro rfl; exact Nat.Prime.not_prime_pow (by decide : 2≤2) pr
        refine ⟨⟨?_,by omega⟩,pr⟩
        by_contra! no; exact h ⟨no,pr⟩
      · rintro ⟨⟨lo,hi⟩,pr⟩; exact ⟨⟨hi.le,pr⟩,fun h => (not_le_of_gt lo) h.1⟩
    have card := Finset.card_sdiff_add_card_eq_card sub
    rw [eq, Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting,add_comm] at card
    exact card


  have block_witness (n b T : ℕ) (hT : P n < T)
      (rich : ((P n)^2).primeCounting + b*T < (T^2).primeCounting) :
      ∃ j, n≤j ∧ P j<T ∧ b<volume j := by
    have ex : ∃ j, T ≤ P j := ⟨T,le_trans (by omega) (Nat.add_two_le_nth_prime T)⟩
    let t := Nat.find ex
    have top : T ≤ P t := Nat.find_spec ex
    have tT : t ≤ T := Nat.find_min' ex (show T≤P T by exact le_trans (by omega) (Nat.add_two_le_nth_prime T))
    have nt : n≤t := by
      by_contra! rev
      have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) rev
      change P t<P n at this; omega
    by_contra! no
    have cap (d : ℕ) (hd : n+d≤t) :
        ((P (n+d))^2).primeCounting ≤ ((P n)^2).primeCounting + b*d := by
      induction d with
      | zero => simp
      | succ d ih =>
        have prev := ih (by omega)
        have small : P (n+d)<T := lt_of_not_ge (Nat.find_min ex (show n+d<t by omega))
        have bounded := no (n+d) (by omega) small
        have step := count_step (n+d)
        rw [Nat.mul_succ]
        change ((P (n+d+1))^2).primeCounting ≤ _
        omega
    have max := cap (t-n) (by omega)
    rw [show n+(t-n)=t by omega] at max
    have lo := Nat.monotone_primeCounting (Nat.pow_le_pow_left top 2)
    have upper := Nat.mul_le_mul_left b (show t-n≤T by omega)
    omega


  have tend : Tendsto P atTop atTop := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  filter_upwards [tend.eventually (OMA.BrocardBlocks.prime_annulus (2*b))] with n h
  have pos : 0 < P n := (Nat.prime_nth_prime n).pos
  have rich : ((P n)^2).primeCounting+b*(2*P n)<((2*P n)^2).primeCounting := by
    rwa [show b*(2*P n)=(2*b)*P n by ring]
  exact block_witness n b (2*P n) (by omega) rich
end OMA.BrocardInterval

open Nat Real Filter Finset
namespace OMA.BrocardWeighted
/-- Each single prime has negligible normalized weight on a square interval. -/
theorem small_atoms (b : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, m^2 < r → r ≤ (m+1)^2 →
    Real.log r / (2*Real.sqrt r) * Real.exp (Real.sqrt r) ≤
      (1/(16*((b:ℝ)+1))) * Real.exp ((m:ℝ)+1) := by
  let D : ℝ := 16*((b:ℝ)+1)
  have dp : 0<D := by dsimp [D]; positivity
  have slow := Real.isLittleO_log_id_atTop.bound (show 0 < 1/(2*D) by positivity)
  have T : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  filter_upwards [T.eventually slow,eventually_ge_atTop 1] with m sm hm
  intro r lo hi
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have h1 : (m:ℝ)^2 ≤ r := by exact_mod_cast lo.le
  have h2 : (r:ℝ) ≤ ((m:ℝ)+1)^2 := by exact_mod_cast hi
  have sl := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq mp.le] at sl
  have sh := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_sq (by positivity)] at sh
  have lg := Real.log_le_log rp h2
  rw [Real.log_pow] at lg
  have logp : 0≤Real.log ((m:ℝ)+1) := Real.log_nonneg (by linarith)
  change ‖Real.log ((m:ℝ)+1)‖ ≤ 1/(2*D)*‖(m:ℝ)+1‖ at sm
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg logp,abs_of_nonneg (by positivity : 0≤(m:ℝ)+1)] at sm
  have sm' : Real.log ((m:ℝ)+1)*(2*D) ≤ (m:ℝ)+1 := by
    apply (le_div_iff₀ (by positivity : 0<2*D)).mp
    calc _ ≤ _ := sm
         _ = _ := by ring
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hl : Real.log ((m:ℝ)+1)*D ≤ (m:ℝ) := by linarith
  have div : Real.log (r : ℕ)/(2*Real.sqrt r) ≤ 1/D := by
    apply (div_le_div_iff₀ (by positivity : 0<2*Real.sqrt r) dp).mpr
    have k := mul_le_mul_of_nonneg_right lg dp.le
    norm_num at k
    nlinarith only [k,hl,sl]
  calc _ ≤ 1/D * Real.exp (Real.sqrt r) := mul_le_mul_of_nonneg_right div (Real.exp_pos _).le
       _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr sh) (by positivity)

theorem weighted_square_counts (b : ℕ)
    (lo : ∀ᶠ m : ℕ in atTop, m.Prime → (3/4:ℝ)*Real.exp (↑(m+1):ℝ) ≤ ∑ r ∈ ((m+1)^2).primesLE,
      Real.log (r : ℕ)/(2*Real.sqrt r)*Real.exp (Real.sqrt r))
    (hi : ∀ᶠ m : ℕ in atTop, m.Prime → (∑ r ∈ (m^2).primesLE,
      Real.log (r : ℕ)/(2*Real.sqrt r)*Real.exp (Real.sqrt r)) ≤ (5/4:ℝ)*Real.exp m) :
    ∀ᶠ m : ℕ in atTop, m.Prime → b ≤ ((Finset.Ioo (m^2) ((m+1)^2)).filter Nat.Prime).card := by
  let w (r : ℕ) := Real.log (r : ℕ)/(2*Real.sqrt r)*Real.exp (Real.sqrt r)
  filter_upwards [lo,hi,small_atoms b] with m hlow hhigh atom
  intro prime
  have low := hlow prime
  have high := hhigh prime
  let S := ((m+1)^2).primesLE \ (m^2).primesLE
  have sub := Nat.primesLE_mono (Nat.pow_le_pow_left (Nat.le_succ m) 2)
  have spl : (∑ r ∈ S, w r)+(∑ r ∈ (m^2).primesLE,w r) = ∑ r ∈ ((m+1)^2).primesLE,w r :=
    Finset.sum_sdiff sub
  have eq : S=(Ioo (m^2) ((m+1)^2)).filter Nat.Prime := by
    ext r
    simp only [S,Finset.mem_sdiff,Nat.mem_primesLE,Finset.mem_filter,Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨le,pr⟩,no⟩
      have ne : r≠(m+1)^2 := by rintro rfl; exact Nat.Prime.not_prime_pow (by decide : 2≤2) pr
      exact ⟨⟨lt_of_not_ge (fun a => no ⟨a,pr⟩),by omega⟩,pr⟩
    · rintro ⟨⟨lo,hi⟩,p⟩; exact ⟨⟨hi.le,p⟩,fun h => (not_le_of_gt lo) h.1⟩
  rw [←eq]
  have small : (∑ r ∈ S, w r) ≤ (S.card:ℝ)*((1/(16*((b:ℝ)+1)))*Real.exp ((m:ℝ)+1)) := by
    calc _ ≤ ∑ _r ∈ S, (1/(16*((b:ℝ)+1)))*Real.exp ((m:ℝ)+1) := by
           apply Finset.sum_le_sum; intro r hr
           rw [eq] at hr; obtain ⟨l,h⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hr).1
           exact atom r l h.le
         _ = _ := by simp
  by_contra! bad
  have cb : (S.card:ℝ) ≤ (b:ℝ)+1 := by exact_mod_cast (show S.card ≤ b+1 by omega)
  have prod := mul_le_mul_of_nonneg_right cb (show 0≤(1/(16*((b:ℝ)+1)))*Real.exp ((m:ℝ)+1) by positivity)
  have ev : ((b:ℝ)+1)*((1/(16*((b:ℝ)+1)))*Real.exp ((m:ℝ)+1)) = (1/16)*Real.exp ((m:ℝ)+1) := by field_simp
  rw [ev] at prod
  have wide : 2*Real.exp (m:ℝ) ≤ Real.exp ((m:ℝ)+1) := by
    rw [Real.exp_add]
    have z := Real.add_one_lt_exp (show (1:ℝ)≠0 by norm_num)
    nlinarith [mul_nonneg (Real.exp_pos (m:ℝ)).le (show 0 ≤ Real.exp 1-2 by linarith)]
  change (3/4:ℝ)*Real.exp (↑(m+1):ℝ) ≤ ∑ r ∈ ((m+1)^2).primesLE,w r at low
  push_cast at low
  change (∑ r ∈ (m^2).primesLE,w r) ≤ (5/4:ℝ)*Real.exp (m:ℝ) at high
  linarith only [low,high,spl,small,prod,wide,Real.exp_pos ((m:ℝ)+1)]
end OMA.BrocardWeighted

namespace OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R4
open Nat Real Filter Finset
/-- Lower exponential prime-weight estimate at the square just after a prime. -/
def H1 : Prop := ∀ᶠ m : ℕ in atTop, m.Prime →
    (3/4:ℝ)*Real.exp (↑(m+1):ℝ) ≤ ∑ r ∈ ((m+1)^2).primesLE,
      Real.log (r : ℕ)/(2*Real.sqrt r)*Real.exp (Real.sqrt r)
/-- Upper exponential prime-weight estimate at a prime square. -/
def H2 : Prop := ∀ᶠ m : ℕ in atTop, m.Prime →
    (∑ r ∈ (m^2).primesLE, Real.log (r : ℕ)/(2*Real.sqrt r)*Real.exp (Real.sqrt r))
      ≤ (5/4:ℝ)*Real.exp m

theorem main : H1 → H2 → type_of% @Brocard.brocard_conjecture.ferreira_large_n := by
  intro low high
  let P := Nat.nth Nat.Prime
  have tend : Tendsto P atTop atTop := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  filter_upwards [tend.eventually (OMA.BrocardWeighted.weighted_square_counts 4 low high)] with n hn
  change 4 ≤ ((Ioo ((P n)^2) ((P (n+1))^2)).filter Nat.Prime).card
  apply (hn (Nat.prime_nth_prime n)).trans
  apply Finset.card_le_card
  intro r hr
  obtain ⟨interval,prime⟩ := Finset.mem_filter.mp hr
  obtain ⟨l,h⟩ := Finset.mem_Ioo.mp interval
  have sep : P n+1≤P (n+1) := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self n)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨l,h.trans_le (Nat.pow_le_pow_left sep 2)⟩,prime⟩
end OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R4
