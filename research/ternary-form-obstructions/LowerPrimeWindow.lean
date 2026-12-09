import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

namespace TernaryObstructions
open Real Finset

private theorem square_le_pow {j : ℕ} (hj : 4≤j) : j^2≤2^j := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ 2]; nlinarith

private theorem four_succ_le_pow {j : ℕ} (hj : 5≤j) : 4*(j+1)≤2^j := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ 2];omega

private theorem dyadic_pi_upper (j : ℕ) (hj : 4≤j) :
    ((2^j : ℕ).primeCounting:ℝ)*j ≤ 5*(2:ℝ)^j := by
  have jp : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
  have xp : 1<(2:ℝ)^j := one_lt_pow₀ (by norm_num) (by omega)
  have lp := log_pos (by norm_num : (1:ℝ)<2)
  have h := Chebyshev.pi_le_log4_mul_div xp
  have cast : (2:ℝ)^j=↑(2^j:ℕ) := by norm_cast
  rw [cast,Nat.floor_natCast,←cast,log_sqrt (by positivity),log_pow,
    show (4:ℝ)=2^2 by norm_num,log_pow] at h
  norm_num1 at h
  have cleared := (le_div_iff₀ (by positivity : 0<(j:ℝ)*log 2/2)).mp
    (show (((2^j:ℕ).primeCounting:ℝ)-√((2:ℝ)^j)) ≤ (2*log 2)*(2:ℝ)^j/((j:ℝ)*log 2/2) by linarith)
  have core : (((2^j:ℕ).primeCounting:ℝ)-√((2:ℝ)^j))*(j:ℝ) ≤ 4*(2:ℝ)^j := by
    apply (mul_le_mul_iff_left₀ lp).mp
    linarith only [cleared]
  have sq : (j:ℝ)^2 ≤ (2:ℝ)^j := by exact_mod_cast square_le_pow hj
  have le : (j:ℝ)≤√((2:ℝ)^j) := (le_sqrt (by positivity) (by positivity)).mpr sq
  nlinarith only [core,mul_le_mul_of_nonneg_left le (sqrt_nonneg ((2:ℝ)^j)),sq_sqrt (by positivity : (0:ℝ)≤2^j)]

private theorem dyadic_pi_lower (j : ℕ) (hj : 5≤j) :
    3*(2:ℝ)^j ≤ 4*(((2^j:ℕ).primeCounting:ℝ)*j) := by
  have xp : 1<(2:ℝ)^j := one_lt_pow₀ (by norm_num) (by omega)
  have lp := log_pos (by norm_num : (1:ℝ)<2)
  have h := Chebyshev.pi_ge (2^j)
  push_cast at h
  have h' := (div_le_iff₀ (log_pos xp)).mp h
  rw [log_pow] at h'
  have inc : (2:ℝ)^j+1≤2^(j+1) := by rw [pow_succ];linarith
  have small := log_le_log (by positivity) inc
  rw [log_pow] at small
  have four : 4*((j:ℝ)+1) ≤ (2:ℝ)^j := by exact_mod_cast four_succ_le_pow hj
  push_cast at small
  apply (mul_le_mul_iff_left₀ lp).mp
  linarith only [h',small,mul_le_mul_of_nonneg_left four lp.le]

private noncomputable def mass (m : ℕ) : ℝ := ∑ p∈Nat.primesLE m,(1:ℝ)/p

private def slice (a b : ℕ) := (Nat.primesLE b).filter fun p => a<p

private theorem partitions {a b : ℕ} (ab : a≤b) :
    (slice a b).card+a.primeCounting=b.primeCounting ∧
    ∑ p∈slice a b, (1:ℝ)/p=mass b-mass a := by
  have sub : Nat.primesLE a ⊆ Nat.primesLE b := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans ab,Nat.prime_of_mem_primesLE hp⟩
  have eq : slice a b = Nat.primesLE b \ Nat.primesLE a := by
    ext p
    simp [slice,Nat.mem_primesLE]
    intro h hp
    constructor <;> grind
  rw [eq,←Nat.primesLE_card_eq_primeCounting a,←Nat.primesLE_card_eq_primeCounting b]
  exact ⟨card_sdiff_add_card_eq_card sub,eq_sub_iff_add_eq.mpr (sum_sdiff sub)⟩

private theorem lower_block (j : ℕ) (hj : 4≤j) :
    1/(8*((j:ℝ)+4)) ≤ mass (2^(j+4))-mass (2^j) := by
  let x : ℕ := 2^j
  let y : ℕ := 2^(j+4)
  have xy : x≤y := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨cards,values⟩ := partitions xy
  let S := slice x y
  have upper := dyadic_pi_upper j hj
  have lower := dyadic_pi_lower (j+4) (by omega)
  have yx : y=16*x := by dsimp [x,y];rw [pow_add];ring
  change (x.primeCounting:ℝ)*j ≤ 5*(2:ℝ)^j at upper
  change 3*(2:ℝ)^(j+4) ≤ 4*((y.primeCounting:ℝ)*(j+4:ℕ)) at lower
  have xc : (2:ℝ)^j=(x:ℝ) := by exact_mod_cast rfl
  have yc : (2:ℝ)^(j+4)=(y:ℝ) := by exact_mod_cast rfl
  rw [xc] at upper
  rw [yc] at lower
  push_cast at lower
  have counts : (S.card:ℝ)+(x.primeCounting:ℝ)=(y.primeCounting:ℝ) := by exact_mod_cast cards
  have jj : (4:ℝ)≤j := by exact_mod_cast hj
  have xy' : (y:ℝ)=16*(x:ℝ) := by exact_mod_cast yx
  have need : 2*(x:ℝ) ≤ (S.card:ℝ)*((j:ℝ)+4) := by
    nlinarith only [upper, lower,xy',mul_le_mul_of_nonneg_left jj (show 0≤(x.primeCounting:ℝ) by positivity),
      congrArg (fun z : ℝ => z*((j:ℝ)+4)) counts]
  have yp : 0<(y:ℝ) := by dsimp [y]; positivity
  calc 1/(8*((j:ℝ)+4)) ≤ S.card*(1/(y:ℝ)) := by
         apply (div_le_iff₀ (by positivity)).mpr
         field_simp
         nlinarith only [need,xy']
       _ = ∑ _p∈S,(1:ℝ)/y := by simp
       _ ≤ ∑ p∈S,(1:ℝ)/p := by
         apply sum_le_sum
         intro p hp
         have pp := (mem_filter.mp hp).1
         exact one_div_le_one_div_of_le (by exact_mod_cast (Nat.prime_of_mem_primesLE pp).pos)
           (by exact_mod_cast Nat.le_of_mem_primesLE pp)
       _ = _ := values

/-- The reciprocal mass of primes in (2^(4t),2^(8t)] is bounded below by
an absolute positive constant for every positive t. -/
theorem lower_prime_window (t : ℕ) (ht : 0<t) :
    (1:ℝ)/64 ≤ ∑ p∈(Nat.primesLE (2^(8*t))).filter (fun p => 2^(4*t)<p), (1:ℝ)/p := by
  have part := (partitions (Nat.pow_le_pow_right (by decide : 0<2) (show 4*t≤8*t by omega))).2
  rw [show ((Nat.primesLE (2^(8*t))).filter (fun p => 2^(4*t)<p)) = slice (2^(4*t)) (2^(8*t)) from rfl,part]
  have acc (i : ℕ) (hi : i≤t) :
      (i:ℝ)/(64*t) ≤ mass (2^(4*t+4*i))-mass (2^(4*t)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have prev := ih (by omega)
      have step := lower_block (4*t+4*i) (by omega)
      have le : (4*t+4*i:ℕ)+4≤8*t := by omega
      have den : 8*(((4*t+4*i:ℕ):ℝ)+4) ≤ 64*(t:ℝ) := by exact_mod_cast (show 8*(4*t+4*i+4)≤64*t by omega)
      have rc := one_div_le_one_div_of_le (by positivity) den
      rw [show 4*t+4*(i+1)=4*t+4*i+4 by omega]
      push_cast only [Nat.cast_add,Nat.cast_one]
      rw [add_div]
      linarith only [prev,rc,step]
  have last := acc t le_rfl
  rw [show 4*t+4*t=8*t by omega] at last
  simpa [mul_comm (64:ℝ), div_mul_eq_div_div, (by exact_mod_cast ht.ne' : (t:ℝ)≠0)] using last

end TernaryObstructions
