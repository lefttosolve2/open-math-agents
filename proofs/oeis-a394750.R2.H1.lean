import OMAReductions.R_oeis_a394750_R2
import Mathlib

/-!
# Strict ordering of the 24 candidate quadratic Hardy–Littlewood constants

This proves H1 of Daryl Martis's second reduction for OEIS A394750. Hugo
Pfoertner proposed the last two candidates. Martis previously certified all
24 records and excluded the intermediate challengers with interval arithmetic:
https://github.com/darylmartis/palomar-sequence-proofs/tree/09451cd73c3018e24734d5bc2aecb6bf6ee4e7aa/A394750

For odd k, quadratic reciprocity identifies the local root count with
1 + χ(p), for the Jacobi character χ modulo 4k+1. The natural-order Euler
product equals Q/L(1,χ) whenever L(1,χ)>0. The proof at the boundary uses
partial summation, a Chebyshev bound and the logarithmic derivative
convolution; the correction product Q converges absolutely.

Each numerical interval uses a finite Euler correction through 20000 and
a signed harmonic sum over whole periods. Two partial summations bound the
remaining tail. Blocks of consecutive residues certify the sum and its first
moment, with a rational Taylor error and outward integer rounding. In each
of sixteen residue classes, reducing the selected bits modulo 65535 and its
square recovers the count and the first moment. For the
larger prime factors of the discriminants, the packed sign table is checked
by its value at one and its behavior under the primitive generator two.
The final comparisons concern the original ordered Euler products. The
separate comparisons with unlisted odd challengers belong to H2.

Formalized with OpenAI Codex.
-/

namespace OMA.QuadraticRecord
open OMA.S_oeis_a394750

theorem solCount_odd_prime {k p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (solCount k p : ℤ) = 1 + jacobiSym p (4*k+1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : (2 : ZMod p) ≠ 0 := by
    exact Ring.two_ne_zero ((ZMod.ringChar_zmod_n p).substr h2)
  have hcard : solCount k p =
      (Finset.univ.filter fun x : ZMod p => x^2+x-(k : ZMod p)=0).card := by
    cases p with
    | zero => exact (hp.ne_zero rfl).elim
    | succ p => rfl
  rw [hcard]
  have hc : (Finset.univ.filter fun x : ZMod p => x^2+x-(k : ZMod p)=0).card =
      {y : ZMod p | y^2 = (((4*k+1 : ℕ) : ℤ) : ZMod p)}.toFinset.card := by
    apply Finset.card_bijective (fun x : ZMod p => 2*x+1)
    · exact (Equiv.addRight (1 : ZMod p)).bijective.comp (mul_right_injective₀ hn |>.bijective_of_finite)
    · intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq]
      push_cast
      constructor
      · intro hx
        linear_combination 4*hx
      · intro hx
        have hm : (2 : ZMod p)^2 * (x^2+x-k) = 0 := by linear_combination hx
        exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ hn)
  rw [hc, legendreSym.card_sqrts p h2, jacobiSym.legendreSym.to_jacobiSym,
    jacobiSym.quadratic_reciprocity_one_mod_four (by omega) (hp.odd_of_ne_two h2), add_comm]

theorem solCount_two {k : ℕ} (hk : Odd k) : solCount k 2 = 0 := by
  obtain ⟨j,rfl⟩ := hk
  change (Finset.univ.filter fun x : ZMod 2 => x^2+x-((2*j+1 : ℕ) : ZMod 2)=0).card = 0
  have h : ((2*j+1 : ℕ) : ZMod 2) = 1 := by push_cast; rw [show (2 : ZMod 2) = 0 by decide]; simp
  rw [h]
  decide
end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open OMA.S_oeis_a394750
def discr (k : ℕ) := 4*k+1
noncomputable def symbol (k p : ℕ) : ℝ := jacobiSym p (discr k)
noncomputable def corr (p x : ℝ) : ℝ := 1-x/((p-1)*(p-x))

theorem symbol_cases (k p : ℕ) :
    symbol k p = -1 ∨ symbol k p = 0 ∨ symbol k p = 1 := by
  rcases jacobiSym.trichotomy (p : ℤ) (discr k) with h | h | h <;>
    simp [symbol,h]

theorem prime_count {k p : ℕ} (hk : Odd k) (hp : p.Prime) :
    (solCount k p : ℝ) = 1 + symbol k p := by
  by_cases h2 : p = 2
  · subst p
    rw [solCount_two hk]
    have hd : discr k % 8 = 5 := by obtain ⟨j,rfl⟩ := hk; dsimp [discr]; omega
    have hj : jacobiSym 2 (discr k) = -1 := by
      rw [jacobiSym.at_two (show Odd (discr k) by dsimp [discr]; exact ⟨2*k, by omega⟩)]
      rw [ZMod.χ₈_nat_mod_eight, hd]; decide
    simp [symbol,hj]
  · unfold symbol discr
    exact_mod_cast solCount_odd_prime (k := k) hp h2

theorem prime_factor {k p : ℕ} (hk : Odd k) (hp : p.Prime) :
    (1 - (solCount k p : ℝ) / p) / (1 - 1 / (p : ℝ)) =
    (1 - symbol k p / (p : ℝ)) * corr p (symbol k p) := by
  rw [prime_count hk hp]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hx : symbol k p ≤ 1 := by rcases symbol_cases k p with h | h | h <;> linarith
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpx : (p : ℝ) - symbol k p ≠ 0 := by linarith
  have he : 1-1/(p : ℝ) = (p-1)/p := by field_simp
  rw [he]
  dsimp [corr]
  field_simp [hp0,hp1,hpx]
  ring

end OMA.QuadraticRecord
namespace OMA.QuadraticRecord
open OMA.S_oeis_a394750
noncomputable def primeProd (f : ℕ → ℝ) (N : ℕ) :=
  ∏ p ∈ (Finset.range (N+1)).filter Nat.Prime, f p

theorem partial_split {k : ℕ} (hk : Odd k) (N : ℕ) :
    partialProduct k N = primeProd (fun p => 1-symbol k p/p) N *
      primeProd (fun p => corr p (symbol k p)) N := by
  rw [partialProduct,primeProd,primeProd,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp => prime_factor hk (Finset.mem_filter.mp hp).2

noncomputable def shrink (x : ℝ) := 1-1/(x-1)^2

theorem shrink_bounds {p x : ℝ} (hp : 3 ≤ p)
    (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    0 < shrink p ∧ shrink p ≤ corr p x ∧ corr p x ≤ 1/shrink p := by
  have hleft : 0 < p-1 := by linarith
  have hright : 0 < p+1 := by linarith
  have hs : 1 < (p-1)^2 := by nlinarith [sq_nonneg (p-3)]
  have ha : 0 ≤ 1/(p-1)^2 := by positivity
  have hv : 0 < shrink p := by unfold shrink; rw [sub_pos, div_lt_one (by positivity)]; exact hs
  have hb : 1/((p-1)*(p+1)) ≤ 1/(p-1)^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith) hleft.le
  have hw : shrink p ≤ corr p x ∧ corr p x ≤ 1+1/(p-1)^2 := by
    rcases hx with rfl | rfl | rfl
    · have hn : 0 ≤ 1/((p-1)*(p+1)) := by positivity
      simp only [corr, shrink, sub_neg_eq_add, neg_div, sub_neg_eq_add]
      constructor <;> linarith
    · simp only [corr, shrink, zero_div, sub_zero]
      constructor <;> linarith
    · simp only [corr, shrink, ← sq]
      exact ⟨le_rfl, by linarith⟩
  refine ⟨hv,hw.1,(le_div_iff₀ hv).2 ?_⟩
  calc
    _ ≤ (1+1/(p-1)^2)*shrink p := mul_le_mul_of_nonneg_right hw.2 hv.le
    _ ≤ 1 := by unfold shrink; nlinarith [sq_nonneg (1/(p-1)^2)]
end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Finset
noncomputable def selected (k n : ℕ) : ℝ := if n.Prime then corr n (symbol k n) else 1
noncomputable def shrinkRatio (P n : ℝ) := (P-1)*n/(P*(n-1))

theorem selected_bound (k : ℕ) {n : ℕ} (hn : 3 ≤ n) :
    0 < shrink n ∧ shrink n ≤ selected k n ∧ selected k n ≤ 1/shrink n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hp : n.Prime
  · simpa [selected,hp] using shrink_bounds hn' (symbol_cases k n)
  · simpa [selected,hp,corr] using
      (shrink_bounds (p := (n:ℝ)) (x := 0) hn' (Or.inr (Or.inl rfl)))

theorem shrink_ratio_step {P x : ℝ} (hP : 2 ≤ P) (hx : P ≤ x) :
    shrinkRatio P (x+1) = shrinkRatio P x * shrink (x+1) := by
  have h0 : P ≠ 0 := by linarith
  have h1 : x ≠ 0 := by linarith
  have h2 : x-1 ≠ 0 := by linarith
  simp only [shrinkRatio,shrink,add_sub_cancel_right]
  field_simp [h0,h1,h2]
  ring

theorem correction_range (k P t : ℕ) (hP : 2 ≤ P) :
    shrinkRatio P (P+t : ℕ) ≤ ∏ i ∈ range t, selected k (P+i+1) ∧
    (∏ i ∈ range t, selected k (P+i+1)) ≤ 1/shrinkRatio P (P+t : ℕ) := by
  have hp : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hp0 : (P : ℝ) ≠ 0 := by linarith
  have hp1 : (P : ℝ)-1 ≠ 0 := by linarith
  induction t with
  | zero => simp [shrinkRatio,hp0,hp1,mul_comm]
  | succ t ih =>
    have hx : (P : ℝ) ≤ (P+t : ℕ) := by exact_mod_cast Nat.le_add_right P t
    have hr : 0 < shrinkRatio P (P+t : ℕ) := by
      unfold shrinkRatio
      exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    obtain ⟨hs,hlo,hhi⟩ := selected_bound k (n := P+t+1) (by omega)
    rw [show P+(t+1) = (P+t)+1 by omega, Nat.cast_add_one,
        shrink_ratio_step hp hx,prod_range_succ]
    norm_cast at hs hlo hhi ⊢
    constructor
    · exact mul_le_mul ih.1 hlo hs.le (hr.le.trans ih.1)
    · rw [← one_div_mul_one_div]
      exact mul_le_mul ih.2 hhi (hs.le.trans hlo) (by positivity)

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Finset ArithmeticFunction
open scoped ArithmeticFunction

noncomputable def weight (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => symbol k n / n, by simp⟩
noncomputable def mang (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => (weight k) n * vonMangoldt n, by simp⟩

theorem weight_mul (k x y : ℕ) : weight k (x*y) = weight k x * weight k y := by
  change symbol k (x*y)/(x*y : ℕ) = symbol k x/x * (symbol k y/y)
  simp only [symbol,Nat.cast_mul,jacobiSym.mul_left,Int.cast_mul,div_mul_div_comm]

theorem mang_weight_mul (k n : ℕ) :
    (mang k * weight k) n = (weight k) n * Real.log n := by
  classical
  rw [← vonMangoldt_sum, Finset.mul_sum, ArithmeticFunction.mul_apply]
  calc
    _ = ∑ v ∈ n.divisorsAntidiagonal, (weight k) n * vonMangoldt v.1 := by
      refine sum_congr rfl fun v hv => ?_
      have h := (Nat.mem_divisorsAntidiagonal.mp hv).1
      rw [← h, weight_mul]
      change weight k v.1 * vonMangoldt v.1 * weight k v.2 = _
      ring
    _ = _ := by rw [Nat.sum_divisorsAntidiagonal (fun x _ => weight k n * vonMangoldt x)]

noncomputable def partialSum (f : ℕ → ℝ) (N : ℕ) := ∑ n ∈ Ioc 0 N, f n

theorem hyperbola (k N : ℕ) :
    partialSum (fun n => weight k n * Real.log n) N =
    partialSum (fun n => mang k n * partialSum (weight k) (N/n)) N := by
  simp only [partialSum, ← mang_weight_mul, sum_Ioc_mul_eq_sum_sum]

theorem mang_bound (k n : ℕ) : |mang k n| ≤ vonMangoldt n / n := by
  change |(symbol k n / n) * vonMangoldt n| ≤ _
  rw [abs_mul, abs_div,abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity),
    abs_of_nonneg vonMangoldt_nonneg, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (show |symbol k n| ≤ 1 by rcases symbol_cases k n with h | h | h <;> rw [h] <;> norm_num)
    (vonMangoldt_nonneg (n := n))

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Finset ArithmeticFunction

theorem mang_convolution_error (k N : ℕ) {B L : ℝ} (hN : 0 < N) (hB : 0 ≤ B)
    (h : ∀ j : ℕ, |partialSum (weight k) j - L| ≤ B/(j+1)) :
    |partialSum (fun n => weight k n * Real.log n) N - partialSum (mang k) N * L| ≤
    B * (Real.log 4 + 4) := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have oneTerm (n : ℕ) (hn : 0 < n) :
      |mang k n * (partialSum (weight k) (N/n) - L)| ≤
      B/N * vonMangoldt n := by
    have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
    have hd : 0 < ((N/n : ℕ):ℝ)+1 := by positivity
    have hq : N < n * (N/n+1) := by
      rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hn]
      omega
    have hq' : (N:ℝ) ≤ n*(((N/n:ℕ):ℝ)+1) := by exact_mod_cast hq.le
    have hb : B / (((N/n : ℕ):ℝ)+1) ≤ B*n/N := by
      rw [div_le_div_iff₀ hd hNr]
      calc
        _ ≤ B*(n*(((N/n:ℕ):ℝ)+1)) := mul_le_mul_of_nonneg_left hq' hB
        _ = _ := by ring
    rw [abs_mul]
    calc
      _ ≤ (vonMangoldt n / n) * (B*n/N) :=
        mul_le_mul (mang_bound k n) ((h _).trans hb) (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  rw [hyperbola, partialSum, partialSum, sum_mul, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, |mang k n * (partialSum (weight k) (N/n) - L)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Ioc 0 N, B/N * vonMangoldt n := sum_le_sum fun n hn => oneTerm n (mem_Ioc.mp hn).1
    _ = B/N * Chebyshev.psi N := by simp [Chebyshev.psi, mul_sum]
    _ ≤ B/N * ((Real.log 4+4)*N) := mul_le_mul_of_nonneg_left
      (Chebyshev.psi_le_const_mul_self hNr.le) (by positivity)
    _ = _ := by field_simp

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Finset ArithmeticFunction Filter
open scoped Topology
noncomputable def higher (k n : ℕ) : ℝ := if n.Prime then 0 else mang k n

theorem higher_summable (k : ℕ) : Summable (fun n => |higher k n|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (f := fun n : ℕ => (if n.Prime then 0 else vonMangoldt.residueClass (0 : ZMod 1) n) / n) ?_ ?_
  · intro n
    by_cases hp : n.Prime
    · simp [higher,hp]
    · have he : (n : ZMod 1) = 0 := Subsingleton.elim _ _
      simpa [higher,hp,vonMangoldt.residueClass,Set.indicator_of_mem,he,Set.indicator] using mang_bound k n
  · exact vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)

theorem mang_partial_bound (k : ℕ) {B L A : ℝ} (hB : 0 ≤ B) (hL : 0 < L)
    (h : ∀ j : ℕ, |partialSum (weight k) j - L| ≤ B/(j+1))
    (hlog : ∀ j, |partialSum (fun n => weight k n * Real.log n) j| ≤ A) :
    ∀ N, |partialSum (mang k) N| ≤ (A+B*(Real.log 4+4))/L := by
  intro N
  have hA := hlog 0
  simp [partialSum] at hA
  by_cases h0 : N=0
  · subst N; simp only [partialSum,Ioc_self,sum_empty,abs_zero]; positivity
  have he := mang_convolution_error k N (Nat.pos_of_ne_zero h0) hB h
  rw [le_div_iff₀ hL, ← abs_of_pos hL, ← abs_mul]
  calc
    _ = |partialSum (fun n => weight k n*Real.log n) N -
       (partialSum (fun n => weight k n*Real.log n) N-partialSum (mang k) N*L)| := by ring_nf
    _ ≤ _ := (abs_sub _ _).trans (add_le_add (hlog N) he)

theorem prime_log_bound (k : ℕ) {C : ℝ} (h : ∀ N, |partialSum (mang k) N| ≤ C) :
    ∀ N, |partialSum (fun n => if n.Prime then mang k n else 0) N| ≤
      C + ∑' n, |higher k n| := by
  intro N
  have hz n : (if n.Prime then mang k n else 0) = mang k n - higher k n := by
    by_cases hp : n.Prime <;> simp [hp,higher]
  simp_rw [hz,partialSum,sum_sub_distrib]
  apply (abs_sub _ _).trans (add_le_add (h N) ?_)
  exact (abs_sum_le_sum_abs _ _).trans ((higher_summable k).sum_le_tsum _ (fun _ _ => abs_nonneg _))

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Finset Filter
open scoped Topology

def pref (a : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, a j

theorem pref_succ (a : ℕ → ℝ) (n : ℕ) : pref a (n+1) = pref a n + a n := sum_range_succ _ _

theorem abel_finite (a b : ℕ → ℝ) (t : ℕ) :
    pref (fun j => b j*a j) t = b t*pref a t +
      pref (fun j => (b j-b (j+1))*pref a (j+1)) t := by
  induction t with
  | zero => simp [pref]
  | succ t ih => rw [pref_succ,ih,pref_succ (fun j => (b j-b (j+1))*pref a (j+1)),pref_succ a]; ring

theorem pref_diff (b : ℕ → ℝ) (t : ℕ) : pref (fun j => b j-b (j+1)) t = b 0-b t := by
  induction t with
  | zero => simp [pref]
  | succ t ih => rw [pref_succ,ih]; ring

theorem abel_bound {a b : ℕ → ℝ} {M : ℝ} (h : ∀ t, |pref a t| ≤ M)
    (hb : Antitone b) (hpos : ∀ t, 0 ≤ b t) (t : ℕ) :
    |pref (fun j => b j*a j) t| ≤ b 0*M := by
  rw [abel_finite]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (hpos _)]
  calc
    _ ≤ b t*M + pref (fun j => (b j-b (j+1))*M) t := by
      apply add_le_add (mul_le_mul_of_nonneg_left (h _) (hpos _))
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun j _ => ?_
      have hd := sub_nonneg.mpr (hb (Nat.le_succ j))
      rw [abs_mul, abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_left (h _) hd
    _ = _ := by rw [show pref (fun j => (b j-b (j+1))*M) t =
                    pref (fun j => b j-b (j+1)) t * M by unfold pref; rw [sum_mul],pref_diff];ring

theorem pref_shift (a : ℕ → ℝ) (n t : ℕ) :
    pref (fun j => a (n+j)) t = pref a (n+t)-pref a n := by
  simp [pref,sum_range_add]

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Finset Filter
open scoped Topology

theorem symbol_mod (k n : ℕ) : symbol k (n % discr k) = symbol k n := by
  simp only [symbol, Int.natCast_mod, ← jacobiSym.mod_left]

theorem symbol_period (k n : ℕ) : symbol k (n+discr k) = symbol k n := by
  rw [← symbol_mod k (n+discr k),Nat.add_mod_right,symbol_mod]

theorem symbol_two (k : ℕ) (hk : Odd k) : symbol k 2 = -1 := by
  have := prime_count hk Nat.prime_two
  rw [solCount_two hk, Nat.cast_zero] at this
  linarith

theorem symbol_mul (k m n : ℕ) : symbol k (m*n) = symbol k m * symbol k n := by
  simp [symbol,jacobiSym.mul_left]

theorem pref_period_sum {a : ℕ → ℝ} {D : ℕ} (h : ∀ n, a (n+D) = a n)
    (hzero : pref a D = 0) (n : ℕ) : pref a (n+D) = pref a n := by
  rw [Nat.add_comm,natAdd]
  where natAdd : pref a (D+n) = pref a n := by
          unfold pref; rw [sum_range_add]
          have ha : (fun j => a (D+j)) = a := funext fun j => by rw [Nat.add_comm,h]
          rw [ha]; simpa [pref] using congrArg (· + pref a n) hzero

theorem period_zero (k : ℕ) (hk : Odd k) : pref (symbol k) (discr k) = 0 := by
  let D := discr k
  have hd : 0 < D := by dsimp [D,discr]; omega
  have inv (a : ℕ) : ((2*k+1)*(2*a))%D = a%D := by
    rw [← Nat.mul_assoc,show (2*k+1)*2=D+1 by dsimp [D,discr]; omega,
        Nat.add_mul, Nat.one_mul,Nat.mul_add_mod_self_left]
  have perm : ∑ a ∈ range D, symbol k ((2*a)%D) = ∑ a ∈ range D, symbol k a := by
    apply sum_nbij' (fun a => (2*a)%D) (fun a => ((2*k+1)*a)%D)
    · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ hd)
    · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ hd)
    · intro a ha
      rw [Nat.mul_mod_mod,inv,Nat.mod_eq_of_lt (mem_range.mp ha)]
    · intro a ha
      rw [Nat.mul_mod_mod,show 2*((2*k+1)*a)=(2*k+1)*(2*a) by ring,inv,
          Nat.mod_eq_of_lt (mem_range.mp ha)]
    · simp
  simp only [D,symbol_mod,symbol_mul,symbol_two k hk, neg_one_mul, sum_neg_distrib] at perm
  unfold pref
  linarith

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Finset Filter
open scoped Topology

theorem prefix_symbol_bound (k : ℕ) (hk : Odd k) (n : ℕ) : |pref (symbol k) n| ≤ discr k := by
  have hd : 0 < discr k := by dsimp [discr]; omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < discr k
    · apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _ ∈ range n, (1 : ℝ) := sum_le_sum fun j _ => by
          rcases symbol_cases k j with h | h | h <;> rw [h] <;> norm_num
        _ ≤ _ := by simp; exact hn.le
    · have hh := pref_period_sum (symbol_period k) (period_zero k hk) (n-discr k)
      rw [Nat.sub_add_cancel (by omega)] at hh
      rw [hh]
      exact ih _ (by omega)

theorem shifted_bound {a : ℕ → ℝ} {B : ℝ} (hb : ∀ n, |pref a n| ≤ B) (N t : ℕ) :
    |pref (fun j => a (N+j)) t| ≤ 2*B := by
  rw [pref_shift]
  simpa [two_mul] using (abs_sub _ _).trans (add_le_add (hb _) (hb _))

theorem decreasing_sum {a b : ℕ → ℝ} {B : ℝ} (h : ∀ n, |pref a n| ≤ B)
    (hb : Antitone b) (hpos : ∀ n, 0 ≤ b n) (hz : Tendsto b atTop (𝓝 0)) :
    ∃ L : ℝ, Tendsto (pref fun n => b n*a n) atTop (𝓝 L) ∧
      ∀ N, |pref (fun n => b n*a n) N-L| ≤ b N*(2*B) := by
  have hh : ∀ n, ‖∑ j ∈ range n, a j‖ ≤ B := by simpa [Real.norm_eq_abs,pref] using h
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete (hb.cauchySeq_series_mul_of_tendsto_zero_of_bounded hz hh)
  have hT : Tendsto (pref fun n => b n*a n) atTop (𝓝 L) := by change Tendsto (fun t => ∑ j ∈ range t, b j*a j) _ _; simpa only [smul_eq_mul] using hL
  refine ⟨L,hT,fun N => ?_⟩
  rw [abs_sub_comm]
  apply le_of_tendsto (hT.sub_const (pref (fun n => b n*a n) N)).abs
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [← pref_shift]
  simpa using abel_bound (shifted_bound h N) (fun _ _ h => hb (Nat.add_le_add_left h N))
    (fun t => hpos (N+t)) t

theorem partialSum_shift (f : ℕ → ℝ) (N : ℕ) :
    partialSum f N = pref (fun j => f (j+1)) N := by
  induction N with
  | zero => simp [partialSum,pref]
  | succ n ih =>
    rw [pref_succ,← ih]
    simp [partialSum, sum_Ioc_succ_top]

theorem harmonic_exists (k : ℕ) (hk : Odd k) :
    ∃ L, Tendsto (partialSum (weight k)) atTop (𝓝 L) ∧
      ∀ j : ℕ, |partialSum (weight k) j-L| ≤ (4*(discr k : ℝ))/(j+1) := by
  let b : ℕ → ℝ := fun n => 1/(n+1)
  have hb : Antitone b := fun i j hij => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have ha j := shifted_bound (prefix_symbol_bound k hk) 1 j
  simp only [Nat.one_add] at ha
  obtain ⟨L,hT,hE⟩ := decreasing_sum ha hb (fun n => by dsimp [b]; positivity) tendsto_one_div_add_atTop_nhds_zero_nat
  have hf n : partialSum (weight k) n = pref (fun i => b i*symbol k (i+1)) n := by
    rw [partialSum_shift]
    unfold pref
    apply sum_congr rfl
    intro j _
    change symbol k (j+1) / ((j+1:ℕ):ℝ) = (1/(j+1))*symbol k (j+1)
    push_cast
    ring
  refine ⟨L,by simpa only [funext hf] using hT,fun j => ?_⟩
  rw [hf]
  exact (hE j).trans_eq (by dsimp [b];ring)

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Finset Filter
open scoped Topology

theorem log_weight_bounded (k : ℕ) (hk : Odd k) :
    ∃ A : ℝ, ∀ n, |partialSum (fun j => weight k j * Real.log j) n| ≤ A := by
  let f : ℕ → ℝ := fun j => weight k j * Real.log j
  let b : ℕ → ℝ := fun j => Real.log (j+3)/(j+3)
  have hb : Antitone b := by
    intro m n h
    apply Real.log_div_self_antitoneOn
    · exact Real.exp_one_lt_three.le.trans (by linarith [Nat.cast_nonneg (α := ℝ) m])
    · exact Real.exp_one_lt_three.le.trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
    · exact_mod_cast Nat.add_le_add_right h 3
  have hpos (j : ℕ) : 0 ≤ b j := div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])) (by positivity)
  have ha (t : ℕ) := shifted_bound (prefix_symbol_bound k hk) 3 t
  have htail (t : ℕ) : |pref (fun j => f (j+3)) t| ≤ b 0*(2*(discr k : ℝ)) := by
    have h := abel_bound ha hb hpos t
    convert h using 2
    congr 1
    funext j
    dsimp [f,b,weight]
    rw [Nat.add_comm 3 j]
    push_cast
    ring
  refine ⟨|partialSum f 1|+|partialSum f 2|+b 0*(2*(discr k:ℝ)),fun n => ?_⟩
  change |partialSum f n| ≤ _
  have hnn : 0 ≤ b 0*(2*(discr k:ℝ)) := mul_nonneg (hpos _) (by positivity)
  rcases n with _ | _ | t
  · simp [partialSum]; positivity
  · linarith [abs_nonneg (partialSum f 2)]
  · have he : partialSum f (t+2) = partialSum f 2 + pref (fun j => f (j+3)) t := by
      simp only [partialSum_shift,pref]; rw [Nat.add_comm t 2,sum_range_add]
      congr 1
      apply sum_congr rfl
      intro j _
      congr 1; omega
    rw [he]
    linarith [abs_add_le (partialSum f 2) (pref (fun j => f (j+3)) t), htail t, abs_nonneg (partialSum f 1)]

theorem prime_weight_converges (k : ℕ) {C : ℝ}
    (h : ∀ n, |partialSum (fun p => if p.Prime then mang k p else 0) n| ≤ C) :
    ∃ V, Tendsto (partialSum (fun p => if p.Prime then weight k p else 0)) atTop (𝓝 V) := by
  let a (j : ℕ) : ℝ := if (j+1).Prime then mang k (j+1) else 0
  let b (j : ℕ) := 1 / Real.log (max 2 ((j+1:ℕ):ℝ))
  have ha n : |pref a n| ≤ C := by simpa only [partialSum_shift] using h n
  have hb : Antitone b := by
    intro i j hij
    apply one_div_le_one_div_of_le (Real.log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ)<2) (le_max_left _ _)))
    apply Real.log_le_log (by positivity)
    exact max_le_max le_rfl (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hpos j : 0 ≤ b j := by apply one_div_nonneg.mpr; exact Real.log_nonneg ((by norm_num : (1:ℝ)≤2).trans (le_max_left _ _))
  have hz : Tendsto b atTop (𝓝 0) := by
    have hu : Tendsto (fun j : ℕ => ((j+1:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hv : Tendsto (fun j : ℕ => max 2 ((j+1:ℕ):ℝ)) atTop atTop := tendsto_atTop_mono (fun j => le_max_right _ _) hu
    simpa [b,one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hv))
  obtain ⟨V,hV,_⟩ := decreasing_sum ha hb hpos hz
  refine ⟨V,hV.congr fun n => ?_⟩
  rw [partialSum_shift]
  apply sum_congr rfl
  intro j _
  by_cases hp : (j+1).Prime
  · have he : (2:ℝ) ≤ ((j+1:ℕ):ℝ) := by exact_mod_cast hp.two_le
    have hlog : Real.log ((j+1:ℕ):ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    simp only [a,b,hp,if_true,max_eq_right he,mang,ArithmeticFunction.coe_mk,ArithmeticFunction.vonMangoldt_apply_prime hp]
    field_simp
  · simp [a,hp]

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Finset Filter
open scoped Topology

theorem abel_transport {a : ℕ → ℝ} {w : ℕ → ℕ → ℝ} {L : ℝ} {T : ℕ → ℝ}
    (ha : Tendsto (pref a) atTop (𝓝 L))
    (hw : ∀ m, Antitone (w m)) (h0 : ∀ m j, 0 ≤ w m j)
    (h1 : ∀ m j, w m j ≤ 1) (hpt : ∀ j, Tendsto (fun m => w m j) atTop (𝓝 1))
    (hT : ∀ m, Tendsto (pref fun j => w m j*a j) atTop (𝓝 (T m))) :
    Tendsto T atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.mp ha) (ε/5) (by positivity)
  have ha' (t : ℕ) : |pref (fun j => a (N+j)) t| ≤ 2*(ε/5) := by
    rw [pref_shift]
    have hh := abs_sub_le (pref a (N+t)) L (pref a N)
    rw [abs_sub_comm L] at hh
    have h2 := hN (N+t) (Nat.le_add_right _ _)
    have h3 := hN N le_rfl
    rw [Real.dist_eq] at h2 h3
    linarith
  have tail (m : ℕ) : |T m - pref (fun j => w m j*a j) N| ≤ 2*(ε/5) := by
    apply le_of_tendsto ((hT m).sub_const _).abs
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← pref_shift]
    apply (abel_bound ha' (fun _ _ h => hw m (Nat.add_le_add_left h N)) (fun t => h0 m (N+t)) t).trans
    exact mul_le_of_le_one_left (by positivity) (h1 _ _)
  have hfin : Tendsto (fun m => pref (fun j => w m j*a j) N) atTop (𝓝 (pref a N)) := by
    unfold pref
    apply tendsto_finsetSum
    intro j _
    simpa using (hpt j).mul_const (a j)
  obtain ⟨M,hM⟩ := (Metric.tendsto_atTop.mp hfin) (ε/5) (by positivity)
  refine ⟨M,fun m hm => ?_⟩
  have hA := hN N le_rfl
  have hW := hM m hm
  rw [Real.dist_eq] at hA hW ⊢
  have hF := abs_sub_le (T m) (pref (fun j => w m j*a j) N) L
  have hG := abs_sub_le (pref (fun j => w m j*a j) N) (pref a N) L
  linarith [tail m]

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Finset Filter
open scoped Topology

noncomputable def eps (m : ℕ) : ℝ := 1/(m+1)
theorem eps_pos (m : ℕ) : 0 < eps m := by unfold eps; positivity

noncomputable def damp (m j : ℕ) : ℝ := ((j:ℝ)+1)^(-eps m)
theorem damp_anti (m : ℕ) : Antitone (damp m) := by
  intro i j hij
  apply Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  linarith [eps_pos m]
theorem damp_nonneg (m j : ℕ) : 0 ≤ damp m j := Real.rpow_nonneg (by positivity) _
theorem damp_le_one (m j : ℕ) : damp m j ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) j]) (neg_nonpos.mpr (eps_pos m).le)
theorem damp_one (j : ℕ) : Tendsto (fun m => damp m j) atTop (𝓝 1) := by
  have h : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [damp,Function.comp_def] using
    (Real.continuous_const_rpow (show (j : ℝ)+1 ≠ 0 by positivity)).continuousAt.tendsto.comp h.neg

noncomputable def regular (k m : ℕ) : ℕ →*₀ ℝ where
  toFun n := symbol k n*(n:ℝ)^(-(1+eps m))
  map_one' := by simp [symbol,jacobiSym.one_left]
  map_zero' := by rw [Nat.cast_zero, Real.zero_rpow (by linarith [eps_pos m]),mul_zero]
  map_mul' x y := by rw [symbol_mul,Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)];ring

theorem symbol_abs (k n : ℕ) : |symbol k n| ≤ 1 := by
  rcases symbol_cases k n with h | h | h <;> rw [h] <;> norm_num

theorem regular_summable (k m : ℕ) : Summable (fun n : ℕ => ‖regular k m n‖) := by
  refine (Real.summable_nat_rpow.mpr (by linarith [eps_pos m] : -(1+eps m) < -1)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun n => ?_)
  change |symbol k n * (n:ℝ)^(-(1+eps m))| ≤ _
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) (symbol_abs _ _)

theorem regular_shift (k m j : ℕ) : regular k m (j+1) = damp m j * weight k (j+1) := by
  change symbol k (j+1)*(((j+1:ℕ):ℝ)^(-(1+eps m))) = _*(symbol k (j+1)/((j+1:ℕ):ℝ))
  rw [show -(1+eps m) = -eps m + (-1) by ring,Real.rpow_add (by positivity),Real.rpow_neg_one]
  simp only [damp,Nat.cast_add_one]
  ring

theorem regular_abel (k : ℕ) {L : ℝ} (hL : Tendsto (partialSum (weight k)) atTop (𝓝 L)) :
    Tendsto (fun m => ∑' n, regular k m n) atTop (𝓝 L) := by
  apply abel_transport (a := fun j => weight k (j+1)) (w := damp)
    (hL.congr (partialSum_shift _)) damp_anti damp_nonneg damp_le_one damp_one
  intro m
  have hs := (regular_summable k m).of_norm
  have hv := hs.hasSum.tendsto_sum_nat
  have he (n : ℕ) : pref (fun j => damp m j*weight k (j+1)) n =
      ∑ j ∈ range (n+1), regular k m j := by
    simp only [pref,← regular_shift,sum_range_succ',map_zero,add_zero]
  exact (hv.comp (tendsto_add_atTop_nat 1)).congr fun n => (he n).symm

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Finset Filter
open scoped Topology

noncomputable def primeshift (f : ℕ → ℝ) (j : ℕ) := if (j+1).Prime then f (j+1) else 0

noncomputable def logRest (x : ℝ) := -Real.log (1-x)-x

theorem logRest_bound {x : ℝ} (h : |x| ≤ 1/2) : |logRest x| ≤ 2*|x|^2 := by
  have he := Real.abs_log_sub_add_sum_range_le (lt_of_le_of_lt h (by norm_num : (1:ℝ)/2<1)) 1
  rw [show logRest x = -(x+Real.log (1-x)) by unfold logRest;ring,abs_neg]
  simp only [sum_range_one,Nat.cast_zero,zero_add,div_one,pow_one] at he
  apply he.trans
  rw [div_le_iff₀ (by linarith : 0 < 1-|x|)]
  change |x|^2 ≤ _
  calc
    _ = |x|^2*1 := (mul_one _).symm
    _ ≤ |x|^2*(2*(1-|x|)) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = _ := by ring

theorem prime_weight_abs (k j : ℕ) :
    |primeshift (weight k) j| ≤ 1/((j:ℝ)+1) ∧ |primeshift (weight k) j| ≤ 1/2 := by
  by_cases hp : (j+1).Prime
  · have hd : (2:ℝ) ≤ j+1 := by exact_mod_cast hp.two_le
    have hw : |primeshift (weight k) j| ≤ 1/((j:ℝ)+1) := by
      simp only [primeshift,hp,if_true,weight,ArithmeticFunction.coe_mk,Nat.cast_add_one,abs_div]
      rw [abs_of_pos (show (0:ℝ)<j+1 by positivity)]
      exact div_le_div_of_nonneg_right (symbol_abs _ _) (by positivity)
    exact ⟨hw,hw.trans (one_div_le_one_div_of_le (by norm_num) hd)⟩
  · simp [primeshift,hp]; positivity

theorem damp_primeshift (k m j : ℕ) :
    primeshift (regular k m) j = damp m j*primeshift (weight k) j := by
  by_cases h : (j+1).Prime <;> simp [primeshift,h,regular_shift]

noncomputable def maj (j : ℕ) : ℝ := 2*(1/((j:ℝ)+1))^2
theorem maj_summable : Summable maj := by
  have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
  have h' := (summable_nat_add_iff 1).mpr h
  change Summable (fun j : ℕ => 2*(1/((j:ℝ)+1))^2)
  simpa [one_div,inv_pow] using h'.mul_left 2

theorem logRest_majorant {x : ℝ} {j : ℕ} (h : |x| ≤ 1/2) (hb : |x| ≤ 1/((j:ℝ)+1)) :
    ‖logRest x‖ ≤ maj j := by
  rw [Real.norm_eq_abs]
  apply (logRest_bound h).trans
  unfold maj
  gcongr

theorem eta_point (k m j : ℕ) : |primeshift (regular k m) j| ≤ |primeshift (weight k) j| := by
  rw [damp_primeshift,abs_mul,abs_of_nonneg (damp_nonneg _ _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (damp_le_one _ _)

theorem residue_abel (k : ℕ) :
    Tendsto (fun m => ∑' j, logRest (primeshift (regular k m) j)) atTop
    (𝓝 (∑' j, logRest (primeshift (weight k) j))) := by
  apply tendsto_tsum_of_dominated_convergence maj_summable
  · intro j
    have hw := (damp_one j).mul_const (primeshift (weight k) j)
    simp only [one_mul] at hw
    have hn : 1-primeshift (weight k) j ≠ 0 := by
      linarith [(prime_weight_abs k j).2, le_abs_self (primeshift (weight k) j)]
    simp only [damp_primeshift,logRest]
    exact ((Real.continuousAt_log hn).tendsto.comp (tendsto_const_nhds.sub hw)).neg.sub hw
  · exact Eventually.of_forall fun m j =>
      logRest_majorant ((eta_point k m j).trans (prime_weight_abs k j).2)
        ((eta_point k m j).trans (prime_weight_abs k j).1)

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Finset Filter
open scoped Topology
open OMA.S_oeis_a394750

theorem finite_exp (f : ℕ → ℝ) (h : ∀ j, |primeshift f j| ≤ 1/2) (N : ℕ) :
    Real.exp (pref (primeshift f) N + pref (fun j => logRest (primeshift f j)) N) =
    primeProd (fun p => (1-f p)⁻¹) N := by
  rw [pref,pref,← sum_add_distrib,Real.exp_sum,primeProd,prod_filter,prod_range_succ']
  simp only [Nat.not_prime_zero,if_false,mul_one]
  apply prod_congr rfl
  intro j _
  by_cases hp : (j+1).Prime
  · have hx : 0 < 1 - f (j+1) := by
      have hh := h j
      simp only [primeshift,hp,if_true] at hh
      linarith [le_abs_self (f (j+1))]
    simp only [primeshift,hp,if_true,logRest]
    rw [show f (j+1) + (-Real.log (1-f (j+1))-f (j+1)) = -Real.log (1-f (j+1)) by ring,
        Real.exp_neg,Real.exp_log hx]
  · simp [primeshift,hp,logRest]

theorem regular_prime_summable (k m : ℕ) : Summable (primeshift (regular k m)) := by
  apply Summable.of_norm
  have hs := (summable_nat_add_iff 1).mpr (regular_summable k m)
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro j
  by_cases h : (j+1).Prime <;> simp [primeshift,h]

theorem residue_summable (k : ℕ) : Summable (fun j => logRest (primeshift (weight k) j)) := by
  exact Summable.of_norm (maj_summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => logRest_majorant (prime_weight_abs k j).2 (prime_weight_abs k j).1))

theorem regular_residue_summable (k m : ℕ) :
    Summable (fun j => logRest (primeshift (regular k m) j)) := by
  exact Summable.of_norm (maj_summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j =>
    logRest_majorant ((eta_point k m j).trans (prime_weight_abs k j).2)
      ((eta_point k m j).trans (prime_weight_abs k j).1)))

theorem pref_tsum {f : ℕ → ℝ} (hf : Summable f) : Tendsto (pref f) atTop (𝓝 (∑' j, f j)) :=
  hf.hasSum.tendsto_sum_nat

theorem regular_exp (k m : ℕ) :
    Real.exp ((∑' j, primeshift (regular k m) j) +
      ∑' j, logRest (primeshift (regular k m) j)) = ∑' j, regular k m j := by
  have hh := ((pref_tsum (regular_prime_summable k m)).add
    (pref_tsum (regular_residue_summable k m))).rexp
  have ht := (EulerProduct.eulerProduct_completely_multiplicative (regular_summable k m)).comp
    (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique (hh.congr (finite_exp _ fun j =>
    (eta_point k m j).trans (prime_weight_abs k j).2)) ht

theorem euler_at_one (k : ℕ) (hk : Odd k) {L : ℝ} (hL : 0<L)
    (hconv : Tendsto (partialSum (weight k)) atTop (𝓝 L))
    (hh : ∀ j : ℕ, |partialSum (weight k) j - L| ≤ 4*(discr k:ℝ)/(j+1)) :
    Tendsto (primeProd fun p => (1-weight k p)⁻¹) atTop (𝓝 L) := by
  obtain ⟨A,hA⟩ := log_weight_bounded k hk
  obtain ⟨V,hV⟩ := prime_weight_converges k
    (prime_log_bound k (mang_partial_bound k (by positivity) hL hh hA))
  have hV' : Tendsto (pref (primeshift (weight k))) atTop (𝓝 V) := hV.congr (partialSum_shift _)
  have hD : Tendsto (fun m => ∑' j, primeshift (regular k m) j) atTop (𝓝 V) := by
    refine abel_transport hV' damp_anti damp_nonneg damp_le_one damp_one (fun m => ?_)
    simpa only [← damp_primeshift] using pref_tsum (regular_prime_summable k m)
  have he := tendsto_nhds_unique ((hD.add (residue_abel k)).rexp.congr (regular_exp k)) (regular_abel k hconv)
  rw [← he]
  exact ((hV'.add (pref_tsum (residue_summable k))).rexp).congr (finite_exp _ fun j => (prime_weight_abs k j).2)

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Finset Filter
open scoped Topology
open OMA.S_oeis_a394750

noncomputable def qProd (k : ℕ) := primeProd (fun p => corr p (symbol k p))
theorem qProd_selected (k N : ℕ) :
    qProd k N = ∏ j ∈ range (N+1), selected k j := by simp [qProd,primeProd,prod_filter,selected]

theorem selected_diff {k p : ℕ} (hp : 3 ≤ p) : |selected k p - 1| ≤ 1/((p:ℝ)-1)^2 := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  by_cases hP : p.Prime
  · have hs := symbol_abs k p
    have hx : symbol k p ≤ 1 := (le_abs_self _).trans hs
    have hden : 0 < ((p:ℝ)-1)*(p-symbol k p) := mul_pos (by linarith) (by linarith)
    simp only [selected,hP,if_true,corr,sub_sub_cancel_left,abs_neg,abs_div,abs_of_pos hden]
    apply (div_le_div_of_nonneg_right hs hden.le).trans
    apply one_div_le_one_div_of_le (sq_pos_of_pos (by linarith))
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · simp [selected,hP,sq_nonneg]

theorem qProd_tendsto (k : ℕ) :
    Tendsto (qProd k) atTop (𝓝 (∏' p, selected k p)) := by
  have hs : Summable (fun p : ℕ => selected k p - 1) := by
    apply (summable_nat_add_iff 3).mp
    apply Summable.of_norm
    have h := (summable_nat_add_iff 2).mpr ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide))
    apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro j
    have hp := selected_diff (k := k) (p := j+3) (by omega)
    simp only [Nat.cast_add,Nat.cast_ofNat] at hp ⊢
    rw [show (j:ℝ)+3-1=j+2 by ring] at hp
    exact hp
  have hm := Real.multipliable_one_add_of_summable hs
  have hm' : Multipliable (selected k) := hm.congr fun i => by ring
  exact (hm'.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)).congr
    fun N => (qProd_selected k N).symm

theorem selected_pos (k : ℕ) (hk : Odd k) (p : ℕ) : 0 < selected k p := by
  by_cases hp : 3 ≤ p
  · have hs := selected_bound k hp
    exact hs.1.trans_le hs.2.1
  rcases p with _ | _ | _ | p
  · norm_num [selected]
  · norm_num [selected]
  · norm_num [selected,symbol_two k hk,corr]
  · omega

theorem qProd_positive (k : ℕ) (hk : Odd k) (N : ℕ) : 0 < qProd k N := by
  rw [qProd_selected]
  exact prod_pos fun p _ => selected_pos k hk p

theorem qProd_tail (k P t : ℕ) : qProd k (P+t) = qProd k P * ∏ i ∈ range t, selected k (P+i+1) := by
  simp only [qProd_selected,show P+t+1=(P+1)+t by omega,prod_range_add]
  congr 1
  apply prod_congr rfl
  intro i _
  congr 1
  omega

theorem qProd_enclosure (k P : ℕ) (hk : Odd k) (hP : 2 ≤ P) :
    qProd k P * ((P:ℝ)-1)/P ≤ ∏' j, selected k j ∧
    (∏' j, selected k j) ≤ qProd k P * P/((P:ℝ)-1) := by
  have hp : (2:ℝ) ≤ P := by exact_mod_cast hP
  have pp : 0 < (P:ℝ) := by linarith
  have pm : 0 < (P:ℝ)-1 := by linarith
  have bound (t : ℕ) : qProd k P * ((P:ℝ)-1)/P ≤ qProd k (P+t) ∧
      qProd k (P+t) ≤ qProd k P*P/((P:ℝ)-1) := by
    set X : ℝ := ((P+t:ℕ):ℝ)
    have hx : (P:ℝ) ≤ X := by dsimp [X]; exact_mod_cast Nat.le_add_right P t
    have hr : 0 < shrinkRatio P X := by
      unfold shrinkRatio
      exact div_pos (mul_pos pm (by linarith)) (mul_pos pp (by linarith))
    have hl : ((P:ℝ)-1)/P ≤ shrinkRatio P X := by
      unfold shrinkRatio
      rw [div_le_div_iff₀ pp (mul_pos pp (by linarith))]
      nlinarith [mul_pos pp pm]
    have hu : 1/shrinkRatio P X ≤ P/((P:ℝ)-1) := by
      simpa [div_eq_mul_inv,mul_comm] using one_div_le_one_div_of_le (div_pos pm pp) hl
    have he := correction_range k P t hP
    rw [qProd_tail]
    simpa only [← mul_div_assoc] using
      And.intro (mul_le_mul_of_nonneg_left (hl.trans he.1) (qProd_positive k hk P).le)
        (mul_le_mul_of_nonneg_left (he.2.trans hu) (qProd_positive k hk P).le)
  have ht : Tendsto (fun t : ℕ => qProd k (P+t)) atTop (𝓝 (∏' j, selected k j)) := by
    simpa only [Nat.add_comm P,Function.comp_def] using (qProd_tendsto k).comp (tendsto_add_atTop_nat P)
  exact ⟨ge_of_tendsto' ht fun t => (bound t).1, le_of_tendsto' ht fun t => (bound t).2⟩

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Filter Finset
open scoped Topology
open OMA.S_oeis_a394750
noncomputable def Lval (k : ℕ) := limUnder atTop (partialSum (weight k))

theorem Lval_tends (k : ℕ) (hk : Odd k) : Tendsto (partialSum (weight k)) atTop (𝓝 (Lval k)) := by
  obtain ⟨L,h,_⟩ := harmonic_exists k hk
  simpa [Lval,h.limUnder_eq] using h

theorem Lval_bound (k : ℕ) (hk : Odd k) (j : ℕ) :
    |partialSum (weight k) j-Lval k| ≤ 4*(discr k:ℝ)/(j+1) := by
  obtain ⟨L,h,hb⟩ := harmonic_exists k hk
  simpa [Lval,h.limUnder_eq] using hb j

theorem original_formula (k : ℕ) (hk : Odd k) (hL : 0 < Lval k) :
    hardyLittlewoodConst k = (∏' j, selected k j)/Lval k := by
  have he := (euler_at_one k hk hL (Lval_tends k hk) (Lval_bound k hk)).inv₀ hL.ne'
  apply Tendsto.limUnder_eq
  rw [div_eq_inv_mul]
  refine (he.mul (qProd_tendsto k)).congr fun n => ?_
  rw [partial_split hk]
  simp [primeProd,qProd,weight,prod_inv_distrib]

theorem original_interval (k P : ℕ) (hk : Odd k) (hP : 2 ≤ P) {l u q r : ℝ}
    (hl : 0 < l) (hL : l ≤ Lval k ∧ Lval k ≤ u)
    (hQ : q ≤ qProd k P ∧ qProd k P ≤ r) :
    q*((P:ℝ)-1)/P/u ≤ hardyLittlewoodConst k ∧
    hardyLittlewoodConst k ≤ r*(P:ℝ)/((P:ℝ)-1)/l := by
  rw [original_formula k hk (hl.trans_le hL.1)]
  have hp : (2:ℝ) ≤ P := by exact_mod_cast hP
  have ha := qProd_enclosure k P hk hP
  have m0 : 0 ≤ ((P:ℝ)-1) := by linarith
  have p0 : 0 < (P:ℝ) := by linarith
  have q0 := (div_nonneg (mul_nonneg (qProd_positive k hk P).le m0) p0.le).trans ha.1
  have upper : 0 ≤ qProd k P*P/((P:ℝ)-1) := div_nonneg (mul_nonneg (qProd_positive k hk P).le p0.le) m0
  constructor
  · apply (div_le_div_of_nonneg_right _ ((hl.trans_le hL.1).trans_le hL.2).le).trans
      (div_le_div_of_nonneg_left q0 (hl.trans_le hL.1) hL.2)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hQ.1 m0) p0.le).trans ha.1
  · apply (div_le_div_of_nonneg_right ha.2 (hl.trans_le hL.1).le).trans
    apply (div_le_div_of_nonneg_left upper hl hL.1).trans
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hQ.2 p0.le) m0) hl.le

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Finset Filter
open scoped Topology

theorem reciprocal_drop (n : ℕ) :
    1/((n:ℝ)+1)-1/((n:ℝ)+2) = 1/(((n:ℝ)+1)*(n+2)) := by
  have h1 : (n:ℝ)+1 ≠ 0 := by positivity
  have h2 : (n:ℝ)+2 ≠ 0 := by positivity
  field_simp;ring

theorem second_tail (k N : ℕ) (hk : Odd k) {B : ℝ}
    (hS : ∀ t, |pref (fun j => pref (fun i => symbol k (N+1+i)) (j+1)) t| ≤ B) :
    |partialSum (weight k) N-Lval k| ≤ B/(((N:ℝ)+1)*(N+2)) := by
  let a (j : ℕ) := symbol k (N+1+j)
  let b (j : ℕ) : ℝ := 1/((N+j:ℕ)+1)
  let d (j : ℕ) := b j-b (j+1)
  have ha j : |pref a j| ≤ 2*(discr k:ℝ) := shifted_bound (prefix_symbol_bound k hk) (N+1) j
  have hd (j : ℕ) : d j = 1/((((N+j:ℕ):ℝ)+1)*(((N+j:ℕ):ℝ)+2)) := by
    simpa only [d,b,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
      using reciprocal_drop (N+j)
  have hdpos (j : ℕ) : 0 ≤ d j := by rw [hd];positivity
  have hdanti : Antitone d := by
    intro i j hij
    rw [hd,hd]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hrest (t : ℕ) := abel_bound (a := fun j => pref a (j+1)) hS hdanti hdpos t
  have he (t : ℕ) : partialSum (weight k) (N+t) - partialSum (weight k) N =
      pref (fun j => b j*a j) t := by
    simp only [partialSum_shift,← pref_shift]
    apply sum_congr rfl
    intro j _
    change symbol k (N+j+1) / ((N+j+1:ℕ):ℝ) = 1/(((N+j:ℕ):ℝ)+1)*symbol k (N+1+j)
    rw [show N+1+j=N+j+1 by omega,Nat.cast_add_one]
    ring
  have hb (t : ℕ) : |partialSum (weight k) (N+t) - partialSum (weight k) N| ≤
      b t * (2*(discr k:ℝ)) + d 0*B := by
    rw [he,abel_finite]
    apply (abs_add_le _ _).trans (add_le_add _ (hrest t))
    rw [abs_mul,abs_of_nonneg (show 0 ≤ b t by dsimp [b];positivity)]
    exact mul_le_mul_of_nonneg_left (ha t) (by dsimp [b];positivity)
  have ht : Tendsto (fun t : ℕ => partialSum (weight k) (N+t)) atTop (𝓝 (Lval k)) := by
    simpa only [Nat.add_comm N,Function.comp_def] using (Lval_tends k hk).comp (tendsto_add_atTop_nat N)
  have hz : Tendsto b atTop (𝓝 0) := by
    simpa only [b,Nat.add_comm N,Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat N)
  have hh := le_of_tendsto_of_tendsto' ((ht.sub_const _).abs)
    ((hz.mul_const (2*(discr k:ℝ))).add_const (d 0*B)) hb
  simpa only [abs_sub_comm (Lval k),zero_mul,zero_add,hd,Nat.add_zero,one_div_mul_eq_div] using hh

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Finset
theorem periodic_bound {f : ℕ → ℝ} {D : ℕ} (hD : 0 < D) (hper : ∀ j, f (j+D)=f j)
    {B : ℝ} (h : ∀ j ≤ D, |f j| ≤ B) (j : ℕ) : |f j| ≤ B := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j ≤ D
    · exact h j hj
    · have hh := hper (j-D)
      rw [Nat.sub_add_cancel (by omega)] at hh
      rw [hh]
      exact ih _ (by omega)

noncomputable def oneShift (k j : ℕ) := symbol k (j+1)
noncomputable def firstPrefix (k j : ℕ) := pref (oneShift k) (j+1)
noncomputable def secondPrefix (k : ℕ) := pref (firstPrefix k)

theorem second_period (k T : ℕ) (hk : Odd k) {B : ℝ}
    (hZ : pref (oneShift k) (discr k) = 0)
    (hZZ : secondPrefix k (discr k) = 0)
    (hB : ∀ t ≤ discr k, |secondPrefix k t| ≤ B) :
    |partialSum (weight k) (T*discr k) - Lval k| ≤
      B/((((T*discr k:ℕ):ℝ)+1)*(((T*discr k:ℕ):ℝ)+2)) := by
  apply second_tail k _ hk
  have hp (n : ℕ) : oneShift k (n+discr k)=oneShift k n := by
    unfold oneShift; rw [show n+discr k+1=n+1+discr k by omega,symbol_period]
  have hf n : firstPrefix k (n+discr k)=firstPrefix k n := by
    unfold firstPrefix; rw [show n+discr k+1=n+1+discr k by omega,pref_period_sum hp hZ]
  have he : (fun i => symbol k (T*discr k+1+i)) = oneShift k := by
    funext i
    unfold oneShift
    rw [← symbol_mod k (T*discr k+1+i),show T*discr k+1+i=i+1+T*discr k by omega,
        Nat.add_mul_mod_self_right,symbol_mod]
  rw [he]
  intro t
  apply periodic_bound (f := secondPrefix k) (D := discr k) (by dsimp [discr];omega)
    (pref_period_sum hf hZZ) hB

theorem block_linear {a : ℝ} (ha : 0<a) (i : ℕ) :
    1/(a+i) - (1/a-i/a^2) = (i:ℝ)^2/(a^2*(a+i)) := by
  have h0 : a ≠ 0 := ha.ne'
  have h1 : a+(i:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem interpolation_bound (s : ℕ → ℝ) {a : ℝ} (ha : 0<a) (n : ℕ)
    (hs : ∀ i<n, |s i| ≤ 1) :
    |(∑ i ∈ range n, s i/(a+i)) -
       ((∑ i ∈ range n, s i)/a-(∑ i ∈ range n, i*s i)/a^2)| ≤
    (n:ℝ)*((n-1:ℕ):ℝ)^2/a^3 := by
  have hf i : s i/(a+i)-(s i/a-i*s i/a^2) = s i*((i:ℝ)^2/(a^2*(a+i))) := by
    rw [← block_linear ha]
    ring
  rw [sum_div,sum_div,← sum_sub_distrib,← sum_sub_distrib]
  simp_rw [hf]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ range n, ((n-1:ℕ):ℝ)^2/a^3 := by
      apply sum_le_sum
      intro i hi
      have hn : (i:ℝ) ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast (show i≤n-1 by have := mem_range.mp hi; omega)
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)^2/(a^2*(a+i)))]
      apply (mul_le_of_le_one_left (by positivity) (hs i (mem_range.mp hi))).trans
      apply div_le_div₀ (by positivity) (by gcongr) (by positivity)
      rw [pow_succ a 2]
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) i]
    _ = _ := by simp;ring

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Finset

def scale : ℤ := 281474976710656
theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]
def linear (a : ℕ) (s m : ℤ) := scale*((a:ℤ)*s-m)/(a:ℤ)^2
def radius (a n : ℕ) := scale*(n:ℤ)*((n-1:ℕ):ℤ)^2/(a:ℤ)^3+1

theorem ediv_sandwich (z d : ℤ) (hd : 0 < d) :
    ((z/d:ℤ):ℝ) ≤ (z:ℝ)/d ∧ (z:ℝ)/d < (z/d:ℤ)+ (1:ℝ) := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  rw [le_div_iff₀ hd',div_lt_iff₀ hd']
  constructor
  · exact_mod_cast Int.ediv_mul_le z hd.ne'
  · have he := Int.emod_add_mul_ediv z d
    have hh := Int.emod_lt_of_pos z hd
    have hl : z < (z/d+1)*d := by nlinarith
    exact_mod_cast hl

theorem rounded_block (a n : ℕ) (ha : 0<a) (f : ℕ → ℝ) (s m : ℤ)
    (hs : (s:ℝ) = ∑ i ∈ range n, f i) (hm : (m:ℝ) = ∑ i ∈ range n, i*f i)
    (hb : ∀ j<n, |f j| ≤ 1) :
    (linear a s m - radius a n : ℤ) ≤
      (scale:ℝ)*(∑ i ∈ range n, f i/((a:ℝ)+i)) ∧
    (scale:ℝ)*(∑ i ∈ range n, f i/((a:ℝ)+i)) ≤ (linear a s m +1 +radius a n : ℤ) := by
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have h := interpolation_bound f ha' n hb
  rw [← hs, ← hm] at h
  have hf := ediv_sandwich (scale*((a:ℤ)*s-m)) ((a:ℤ)^2) (by positivity)
  have he := (ediv_sandwich (scale*(n:ℤ)*((n-1:ℕ):ℤ)^2) ((a:ℤ)^3) (by positivity)).2.le
  change (linear a s m : ℝ) ≤ _ ∧ _ < (linear a s m:ℝ)+1 at hf
  have he' : (scale:ℝ)*n*((n-1:ℕ):ℝ)^2/(a:ℝ)^3 ≤ (radius a n : ℝ) := by
    unfold radius
    push_cast at he ⊢
    exact he
  push_cast at hf
  have hlin : (scale:ℝ)*((a:ℝ)*s-m)/(a:ℝ)^2 =
      (scale:ℝ)*((s:ℝ)/a-(m:ℝ)/(a:ℝ)^2) := by field_simp
  rw [hlin] at hf
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hl' := mul_le_mul_of_nonneg_left hl scale_pos.le
  have hu' := mul_le_mul_of_nonneg_left hu scale_pos.le
  have er : (scale:ℝ)*((n:ℝ)*((n-1:ℕ):ℝ)^2/(a:ℝ)^3) ≤ (radius a n:ℝ) :=
    (show _ = (scale:ℝ)*n*((n-1:ℕ):ℝ)^2/(a:ℝ)^3 by ring).trans_le he'
  rw [mul_neg,mul_sub] at hl'
  rw [mul_sub] at hu'
  push_cast
  constructor <;> linarith only [er,hf.1,hf.2,hl',hu']

noncomputable def area (f : ℕ → ℝ) (d T a n : ℕ) : ℝ :=
  ∑ t ∈ range T, ∑ j ∈ range n, f (a+j)/((a+t*d:ℕ)+j : ℕ)

theorem area_join (f : ℕ → ℝ) (d T a n m : ℕ) :
    area f d T a (n+m) = area f d T a n + area f d T (a+n) m := by
  simp only [area,sum_range_add,sum_add_distrib,Nat.add_assoc]
  congr 1
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro j _
  rw [show a+(t*d+(n+j))=a+(n+(t*d+j)) by omega]

theorem area_period (k T : ℕ) : area (symbol k) (discr k) T 1 (discr k) =
    partialSum (weight k) (T*discr k) := by
  induction T with
  | zero => simp [area,partialSum]
  | succ T ih =>
    rw [area,sum_range_succ, ← area,ih, Nat.succ_mul,partialSum_shift,partialSum_shift]
    simp only [pref]
    rw [sum_range_add]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hp : symbol k (T*discr k+j+1)=symbol k (1+j) := by
      rw [← symbol_mod k (T*discr k+j+1),show T*discr k+j+1=1+j+T*discr k by omega,
        Nat.add_mul_mod_self_right,symbol_mod]
    change _ = symbol k (T*discr k+j+1)/((T*discr k+j+1:ℕ):ℝ)
    rw [hp,show 1+T*discr k+j=T*discr k+j+1 by omega]

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Finset
noncomputable def mass (f : ℕ → ℝ) (a n : ℕ) := pref (fun i => f (a+i)) n
noncomputable def prim (f : ℕ → ℝ) (a n : ℕ) := pref (fun j => mass f a (j+1)) n
noncomputable def moment (f : ℕ → ℝ) (a n : ℕ) := ∑ j ∈ range n, j*f (a+j)

theorem mass_join (f : ℕ → ℝ) (a n m : ℕ) :
    mass f a (n+m) = mass f a n + mass f (a+n) m := by simp [mass,pref,sum_range_add,Nat.add_assoc]
theorem prim_join (f : ℕ → ℝ) (a n m : ℕ) :
    prim f a (n+m) = prim f a n + (m:ℝ)*mass f a n + prim f (a+n) m := by
  unfold prim pref
  rw [sum_range_add]
  simp only [Nat.add_assoc n, mass_join f a n, sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  ring
theorem prim_eq (f : ℕ → ℝ) (a n : ℕ) : prim f a n = n*mass f a n - moment f a n := by
  induction n with
  | zero => simp [prim,moment,pref]
  | succ n ih =>
    have hx : mass f a (n+1)=mass f a n+f (a+n) := pref_succ _ _
    have hy : prim f a (n+1)=prim f a n+mass f a (n+1) := pref_succ _ _
    rw [hy,ih,hx]
    simp only [moment,sum_range_succ,Nat.cast_add_one]
    ring

structure Chunk where
  total : ℤ
  second : ℤ
  cap0 : ℤ
  cap1 : ℤ
  lower : ℤ
  upper : ℤ
deriving DecidableEq
def Chunk.join (l r : Chunk) (n : ℕ) : Chunk :=
  ⟨l.total+r.total, l.second+n*l.total+r.second,
   max l.cap0 (|l.total|+r.cap0), max l.cap1 (|l.second|+n*|l.total|+r.cap1),
   l.lower+r.lower,l.upper+r.upper⟩
def zeroChunk : Chunk := ⟨0,0,0,0,0,0⟩
def sumZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => sumZ f n + f n
theorem sumZ_eq (f : ℕ → ℤ) (n : ℕ) : sumZ f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => rw [sumZ,ih,sum_range_succ]

def singleChunk (d T a n : ℕ) (s m : ℤ) : Chunk :=
  ⟨s,n*s-m,n,n*n,
   sumZ (fun t => linear (a+t*d) s m-radius (a+t*d) n) T,
   sumZ (fun t => linear (a+t*d) s m+1+radius (a+t*d) n) T⟩

structure CanRead (f : ℕ → ℝ) (d T a n : ℕ) (x : Chunk) : Prop where
  mass_eq : mass f a n = x.total
  prim_eq : prim f a n = x.second
  mass_le : ∀ j ≤ n, |mass f a j| ≤ x.cap0
  prim_le : ∀ j ≤ n, |prim f a j| ≤ x.cap1
  lo_le : (x.lower:ℝ) ≤ scale*area f d T a n
  le_hi : (scale:ℝ)*area f d T a n ≤ x.upper

theorem read_zero (f : ℕ → ℝ) (d T a : ℕ) : CanRead f d T a 0 zeroChunk := by
  constructor <;> simp [area,mass,prim,pref,zeroChunk]

theorem read_single (f : ℕ → ℝ) (d T a n : ℕ) (s m : ℤ) (ha : 0<a)
    (hs : (s:ℝ)=mass f a n) (hm : (m:ℝ)=moment f a n)
    (hf : ∀ j<n, |f (a+j)| ≤ 1) : CanRead f d T a n (singleChunk d T a n s m) := by
  have h1 (j : ℕ) (hj : j≤n) : |mass f a j| ≤ (j:ℝ) := by
    unfold mass pref
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ ∈ range j,(1:ℝ) := sum_le_sum fun i hi => hf i ((mem_range.mp hi).trans_le hj)
      _ = _ := by simp
  have h2 (j : ℕ) (hj : j≤n) : |prim f a j| ≤ (n:ℝ)*n := by
    unfold prim pref
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ ∈ range j,(n:ℝ) := sum_le_sum fun i hi =>
        (h1 (i+1) ((mem_range.mp hi).trans_le hj)).trans (by exact_mod_cast (mem_range.mp hi).trans_le hj)
      _ ≤ _ := by simp;gcongr
  have hb (t : ℕ) := rounded_block (a+t*d) n (by omega) (fun i => f (a+i)) s m hs hm hf
  constructor
  · exact hs.symm
  · simp [singleChunk,prim_eq,hs,hm]
  · intro j hj
    exact (h1 j hj).trans (by change (j:ℝ) ≤ ((n:ℤ):ℝ);exact_mod_cast hj)
  · intro j hj; simpa [singleChunk] using h2 j hj
  · simp only [singleChunk, sumZ_eq,Int.cast_sum,area,mul_sum,Nat.cast_add]
    exact sum_le_sum fun t _ => by simpa only [Int.cast_sub,Nat.cast_add,mul_sum] using (hb t).1
  · simp only [singleChunk, sumZ_eq,Int.cast_sum,area,mul_sum,Nat.cast_add]
    exact sum_le_sum fun t _ => by simpa only [Int.cast_add,Int.cast_one,Nat.cast_add,mul_sum] using (hb t).2

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
theorem read_join {f : ℕ → ℝ} {d T a n r : ℕ} {u v : Chunk}
    (hl : CanRead f d T a n u) (hr : CanRead f d T (a+n) r v) :
    CanRead f d T a (n+r) (u.join v r) := by
  constructor
  · simp [Chunk.join,mass_join,hl.mass_eq,hr.mass_eq]
  · simp [Chunk.join,prim_join,hl.mass_eq,hl.prim_eq,hr.prim_eq]
  · intro j hj
    change _ ≤ ((max u.cap0 (|u.total|+v.cap0):ℤ):ℝ)
    push_cast
    by_cases h : j ≤ n
    · exact (hl.mass_le j h).trans (le_max_left _ _)
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ j by omega)
      rw [mass_join]
      apply ((abs_add_le _ _).trans (add_le_add _ (hr.mass_le i (by omega)))).trans (le_max_right _ _)
      rw [hl.mass_eq]
  · intro j hj
    change _ ≤ ((max u.cap1 (|u.second|+r*|u.total|+v.cap1):ℤ):ℝ)
    push_cast
    by_cases h : j≤n
    · exact (hl.prim_le j h).trans (le_max_left _ _)
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show n≤j by omega)
      rw [prim_join]
      apply le_trans _ (le_max_right _ _)
      apply (abs_add_le _ _).trans (add_le_add _ (hr.prim_le i (by omega)))
      apply (abs_add_le _ _).trans
      rw [hl.mass_eq,hl.prim_eq,abs_mul,abs_of_nonneg (show 0 ≤ (i:ℝ) by positivity)]
      gcongr
      exact_mod_cast (show i≤r by omega)
  · simp only [Chunk.join,Int.cast_add,area_join,mul_add]
    exact add_le_add hl.lo_le hr.lo_le
  · simp only [Chunk.join,Int.cast_add,area_join,mul_add]
    exact add_le_add hl.le_hi hr.le_hi

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord.Binary
def low (n : ℕ) := (1 <<< n)-1

def collapse1 (x : ℕ) := x &&& 0x5555555555555555

theorem collapse1_stage (x j : ℕ) : (collapse1 x).testBit j =
    (decide (j < 64 ∧ j%2 < 1) && x.testBit (j+j%2)) := by
  by_cases h : j < 64
  · interval_cases j <;> simp (config := {ground := true}) only [collapse1,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,Bool.and_true,Bool.and_false,Bool.or_false,Bool.false_or,Bool.true_and,Bool.false_and]
  · have hz : (collapse1 x).testBit j = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (lt_of_le_of_lt (show collapse1 x ≤ 0x5555555555555555 from Nat.and_le_right)
          (by decide : 0x5555555555555555 < 2^64)) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hz,h]

def collapse2 (x : ℕ) := let v := collapse1 x
  (v ||| (v >>> 1)) &&& 0x3333333333333333

theorem collapse2_stage (x j : ℕ) : (collapse2 x).testBit j =
    (decide (j < 64 ∧ j%4 < 2) && x.testBit (j+j%4)) := by
  by_cases h : j < 64
  · interval_cases j <;> simp (config := {ground := true}) only [collapse2,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,collapse1_stage,Bool.and_true,Bool.and_false,Bool.or_false,Bool.false_or,Bool.true_and,Bool.false_and]
  · have hz : (collapse2 x).testBit j = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (lt_of_le_of_lt (show collapse2 x ≤ 0x3333333333333333 from Nat.and_le_right)
          (by decide : 0x3333333333333333 < 2^64)) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hz,h]

def collapse4 (x : ℕ) := let v := collapse2 x
  (v ||| (v >>> 2)) &&& 0x0f0f0f0f0f0f0f0f

theorem collapse4_stage (x j : ℕ) : (collapse4 x).testBit j =
    (decide (j < 64 ∧ j%8 < 4) && x.testBit (j+j%8)) := by
  by_cases h : j < 64
  · interval_cases j <;> simp (config := {ground := true}) only [collapse4,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,collapse2_stage,Bool.and_true,Bool.and_false,Bool.or_false,Bool.false_or,Bool.true_and,Bool.false_and]
  · have hz : (collapse4 x).testBit j = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (lt_of_le_of_lt (show collapse4 x ≤ 0x0f0f0f0f0f0f0f0f from Nat.and_le_right)
          (by decide : 0x0f0f0f0f0f0f0f0f < 2^64)) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hz,h]

def collapse8 (x : ℕ) := let v := collapse4 x
  (v ||| (v >>> 4)) &&& 0x00ff00ff00ff00ff

theorem collapse8_stage (x j : ℕ) : (collapse8 x).testBit j =
    (decide (j < 64 ∧ j%16 < 8) && x.testBit (j+j%16)) := by
  by_cases h : j < 64
  · interval_cases j <;> simp (config := {ground := true}) only [collapse8,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,collapse4_stage,Bool.and_true,Bool.and_false,Bool.or_false,Bool.false_or,Bool.true_and,Bool.false_and]
  · have hz : (collapse8 x).testBit j = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (lt_of_le_of_lt (show collapse8 x ≤ 0x00ff00ff00ff00ff from Nat.and_le_right)
          (by decide : 0x00ff00ff00ff00ff < 2^64)) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hz,h]

def collapse16 (x : ℕ) := let v := collapse8 x
  (v ||| (v >>> 8)) &&& 0x0000ffff0000ffff

theorem collapse16_stage (x j : ℕ) : (collapse16 x).testBit j =
    (decide (j < 64 ∧ j%32 < 16) && x.testBit (j+j%32)) := by
  by_cases h : j < 64
  · interval_cases j <;> simp (config := {ground := true}) only [collapse16,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,collapse8_stage,Bool.and_true,Bool.and_false,Bool.or_false,Bool.false_or,Bool.true_and,Bool.false_and]
  · have hz : (collapse16 x).testBit j = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (lt_of_le_of_lt (show collapse16 x ≤ 0x0000ffff0000ffff from Nat.and_le_right)
          (by decide : 0x0000ffff0000ffff < 2^64)) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hz,h]

def even32 (x : ℕ) := let v := collapse16 x
  (v ||| (v >>> 16)) &&& 0xffffffff

theorem even32_stage (x j : ℕ) : (even32 x).testBit j =
    (decide (j < 64 ∧ j%64 < 32) && x.testBit (j+j%64)) := by
  by_cases h : j < 64
  · interval_cases j <;> simp (config := {ground := true}) only [even32,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,collapse16_stage,Bool.and_true,Bool.and_false,Bool.or_false,Bool.false_or,Bool.true_and,Bool.false_and]
  · have hz : (even32 x).testBit j = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (lt_of_le_of_lt (show even32 x ≤ 0xffffffff from Nat.and_le_right)
          (by decide : 0xffffffff < 2^64)) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hz,h]

theorem even32_spec (x j : ℕ) : (even32 x).testBit j = (decide (j<32) && x.testBit (2*j)) := by
  rw [even32_stage]
  by_cases h : j<64
  · simp [h,Nat.mod_eq_of_lt h,two_mul]
  · simp [h,show ¬j<32 by omega]

def span (h : ℕ) : ℕ := 32*2^h
def evenBits : ℕ → ℕ → ℕ
  | 0,x => even32 x
  | h+1,x =>
    let w := span h
    evenBits h (x % (1 <<< (2*w))) ||| (evenBits h (x >>> (2*w)) <<< w)

theorem evenBits_spec (h x j : ℕ) : (evenBits h x).testBit j =
    (decide (j < span h) && x.testBit (2*j)) := by
  induction h generalizing x j with
  | zero => simpa [span,evenBits] using even32_spec x j
  | succ h ih =>
    have hw : span (h+1) = 2*span h := by simp [span,pow_succ];ring
    rw [evenBits,Nat.testBit_or,Nat.testBit_shiftLeft,ih,ih,hw]
    simp only [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    by_cases hj : j < span h
    · have hp : j < 2*span h := by omega
      have ht : 2*j < 2*span h := by omega
      simp [hj,hp,ht,show ¬j ≥ span h by omega]
    · have hge : j ≥ span h := by omega
      have hu : j-span h < span h ↔ j < 2*span h := by omega
      simp [hj,hge,hu,show 2*span h+2*(j-span h)=2*j by omega]

def sign (v j : ℕ) : ℤ := if v.testBit j then -1 else 1
def value (p v j : ℕ) : ℤ := if j%p=0 then 0 else sign v (j%p)

def doubles (p h v : ℕ) :=
  (evenBits h (v ||| (v <<< p)) ^^^ v) &&& low p

theorem double_rec {p h v : ℕ} (hp : 1<p) (hw : p ≤ span h) (hv : v<2^p)
    (cert : doubles p h v = (low p ^^^ 1)) {j : ℕ} (h0 : 0<j) (hj : j<p) :
    sign v (2*j%p) = -sign v j := by
  have hc := congrArg (fun z : ℕ => z.testBit j) cert
  simp only [doubles,low,Nat.one_shiftLeft,Nat.testBit_and,Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one,show Nat.testBit 1 j = false by exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega)),evenBits_spec,Nat.testBit_or,
    Nat.testBit_shiftLeft,hj,decide_true,show j<span h by omega,show ¬ j=0 by omega,
    decide_false,Bool.and_true,Bool.true_and,Bool.xor_false] at hc
  by_cases he : 2*j < p
  · rw [Nat.mod_eq_of_lt he]
    simp only [show ¬2*j ≥ p by omega,decide_false,Bool.false_and,Bool.or_false] at hc
    unfold sign
    cases h1 : v.testBit (2*j) <;> cases h2 : v.testBit j <;> simp_all
  · have hv' := Nat.testBit_lt_two_pow (i := 2*j) (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
    have hmod : 2*j%p = 2*j-p := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    simp only [hv',Bool.false_or,show 2*j≥p by omega,decide_true,Bool.true_and] at hc
    unfold sign
    cases h1 : v.testBit (2*j-p) <;> cases h2 : v.testBit j <;> simp_all

end OMA.QuadraticRecord.Binary

namespace OMA.QuadraticRecord.Binary

theorem powTwo_primitive {p : ℕ} [Fact p.Prime] (hp : 2<p)
    (hc : ∀ r ∈ (p-1).primeFactors, 2^((p-1)/r)%p ≠ 1) :
    IsPrimitiveRoot (2 : ZMod p) (p-1) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    exact (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one h2)
  intro r hr hd he
  have hm : (2^((p-1)/r):ℕ) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using he)
  apply hc r (Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩)
  simpa [Nat.ModEq,Nat.mod_eq_of_lt (show 1<p by omega)] using hm

theorem table_matches {p h v : ℕ} [Fact p.Prime] (hp : 2<p)
    (hgen : IsPrimitiveRoot (2 : ZMod p) (p-1)) (htwo : jacobiSym 2 p = -1)
    (hw : p ≤ span h) (hv : v < 2^p) (hone : v.testBit 1 = false)
    (cert : doubles p h v = low p ^^^ 1) (n : ℕ) :
    value p v n = jacobiSym (n:ℤ) p := by
  have hpr : Nat.Prime p := Fact.out
  have h2dvd : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp
  let _ : NeZero (p-1) := ⟨by omega⟩
  have reduce (a : ℕ) : jacobiSym (a:ℤ) p = jacobiSym ((a%p:ℕ):ℤ) p := by
    rw [Int.natCast_mod,← jacobiSym.mod_left]
  have pow (e : ℕ) : value p v (2^e) = jacobiSym ((2^e:ℕ):ℤ) p := by
    induction e with
    | zero => simp [value,sign,Nat.mod_eq_of_lt (show 1<p by omega),hone,jacobiSym.one_left]
    | succ e ih =>
      have he : ¬p ∣ 2^e := fun hd => h2dvd (hpr.dvd_of_dvd_pow hd)
      have hf : ¬p ∣ 2*2^e := fun hd => (hpr.dvd_mul.mp hd).elim h2dvd he
      have hr : 0 < 2^e%p := Nat.pos_of_ne_zero (fun hz => he (Nat.dvd_of_mod_eq_zero hz))
      have hd := double_rec (by omega : 1<p) hw hv cert hr (Nat.mod_lt _ (by omega))
      rw [Nat.mul_mod_mod] at hd
      rw [pow_succ',Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,htwo,neg_one_mul,← ih]
      have hfn : 2*2^e % p ≠ 0 := fun hz => hf (Nat.dvd_of_mod_eq_zero hz)
      simpa only [value,if_neg hfn,if_neg hr.ne'] using hd
  by_cases hd : p ∣ n
  · rw [reduce n,Nat.mod_eq_zero_of_dvd hd,Nat.cast_zero,jacobiSym.zero_left (by omega)]
    simp [value, Nat.mod_eq_zero_of_dvd hd]
  · have hn : (n : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff n p).not.mpr hd
    obtain ⟨i,_,hi⟩ := hgen.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
    have hm : 2^i ≡ n [MOD p] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using hi)
    have heq : 2^i%p = n%p := hm
    have hh := pow i
    rw [reduce (2^i)] at hh
    rw [reduce n]
    simpa only [value,heq] using hh

end OMA.QuadraticRecord.Binary

namespace OMA.QuadraticRecord.Binary
def fillMask (step width e : ℕ) : ℕ :=
  let rec go : ℕ → ℕ → ℕ → ℕ
    | 0,_,x => x
    | h+1,w,x => go h (w+w) (x ||| (x<<<w))
  go e step (low width)

def spreadSteps (s h : ℕ) : ℕ → ℕ → ℕ
 | 0,x => x
 | e+1,x => let w := 1<<<e
            spreadSteps s h e ((x ||| (x <<< ((s-1)*w))) &&& fillMask (s*w) w (h-e))
def spread (s n x : ℕ) :=
  let h := (n-1).log2+1
  spreadSteps s h h (x &&& low n)

def swapSteps (h : ℕ) : ℕ → ℕ → ℕ
 | 0,x => x
 | e+1,x => let w := 1<<<e
            let m := fillMask (2*w) w (h-(e+1))
            swapSteps h e (((x>>>w) &&& m) ||| ((x &&& m) <<< w))

def cover (n : ℕ) := Nat.log2 (max 1 ((n+31)/32)-1)+1

def oddPart (u v : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | e+1,n => if n=0 then 0 else
    let a := (n+2)/3
    let b := (n+1)/3
    let c := n/3
    spread 3 a u ||| ((spread 3 b (oddPart u v e b ^^^ low b)) <<< 1) ||| ((spread 3 c v) <<< 2)
def halfPart (o : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | e+1,n => if n=0 then 0 else
    let a := (n+1)/2
    let b := n/2
    spread 2 a o ||| ((spread 2 b (halfPart o e b ^^^ low b)) <<< 1)
def unpack (p u v : ℕ) :=
  let L := p/2
  let o := oddPart u v 32 ((L+1)/2)
  let h := halfPart o 32 L
  let e := (L-1).log2+1
  (h ||| (((swapSteps e e h) >>> ((1<<<e)-L)) <<< L)) <<< 1

end OMA.QuadraticRecord.Binary

namespace OMA.QuadraticRecord.Binary

theorem small_criterion {p : ℕ} [Fact p.Prime] (hp : 1 < p) (n : ℕ) :
    jacobiSym (n:ℤ) p = if n%p=0 then 0 else if (n%p)^(p/2)%p=1 then 1 else -1 := by
  have hr := jacobiSym.mod_left (n:ℤ) p
  rw [← Int.natCast_mod] at hr
  rw [hr]
  by_cases hd : n%p=0
  · simp [hd,jacobiSym.zero_left hp]
  have hne : ((n%p:ℕ):ZMod p) ≠ 0 := by
    apply (ZMod.natCast_eq_zero_iff _ _).not.mpr
    simpa only [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod] using hd
  rw [← jacobiSym.legendreSym.to_jacobiSym,if_neg hd]
  have hv : IsSquare ((n%p:ℕ):ZMod p) ↔ (n%p)^(p/2)%p = 1 := by
    rw [ZMod.euler_criterion p hne]
    rw [← Nat.cast_pow,← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
    change _ % p = 1%p ↔ _
    rw [Nat.mod_eq_of_lt hp]
  split_ifs with hs
  · exact (legendreSym.eq_one_iff' p hne).mpr (hv.mpr hs)
  · exact (legendreSym.eq_neg_one_iff' p).mpr (hv.not.mpr hs)

theorem smallTable {p v : ℕ} [Fact p.Prime] (hp : 1<p)
    (hh : ∀ i : Fin p, value p v i =
      if i.val=0 then 0 else if i.val^(p/2)%p=1 then 1 else -1) (n : ℕ) :
    value p v n = jacobiSym (n:ℤ) p := by
  rw [small_criterion hp]
  simpa [value,Nat.mod_mod] using hh ⟨n%p,Nat.mod_lt _ (by omega)⟩

def rep (p w : ℕ) : ℕ → ℕ
 | 0 => w
 | h+1 => let v := rep p w h; v ||| (v <<< (p*2^h))

theorem rep_bit {p v : ℕ} (hp : 0<p) (hv : v<2^p) (e j : ℕ) :
    (rep p v e).testBit j = (decide (j<p*2^e) && v.testBit (j%p)) := by
  induction e generalizing j with
  | zero =>
    by_cases hj : j<p
    · simp [rep,hj,Nat.mod_eq_of_lt hj]
    · have hz : v.testBit j = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [rep,hj,hz]
  | succ e ih =>
    set b := p*2^e
    have hb : p*2^(e+1)=b+b := by dsimp [b];ring
    rw [rep,Nat.testBit_or,Nat.testBit_shiftLeft,ih,ih,hb]
    by_cases h : j<b
    · simp [← show b=p*2^e from rfl,h,show ¬ j≥b by omega,show j<b+b by omega]
    · have hm : (j-b)%p = j%p := by
        obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
        rw [ht,Nat.add_sub_cancel_left]
        dsimp [b]; simp [Nat.mul_comm]
      have hx : j-b<b ↔ j<b+b := by omega
      simp [← show b=p*2^e from rfl,h,show j ≥ b by omega,hm,hx]

def tile (p v N : ℕ) := rep p v ((N/p).log2+1)
theorem tile_bit {p v : ℕ} (hp : 0<p) (hv : v < 2^p) {N j : ℕ} (hj : j≤N) :
    (tile p v N).testBit j = v.testBit (j%p) := by
  rw [tile,rep_bit hp hv]
  have hb : N < p*2^((N/p).log2+1) := by
    rw [Nat.mul_comm,← Nat.div_lt_iff_lt_mul hp]
    exact Nat.lt_log2_self
  simp [hj.trans_lt hb]

structure Masks where
  negBit : ℕ
  zeroBit : ℕ

def Masks.read (m : Masks) (j : ℕ) : ℤ := if m.zeroBit.testBit j then 0 else sign m.negBit j
def Masks.mul (a b : Masks) : Masks := ⟨a.negBit ^^^ b.negBit,a.zeroBit ||| b.zeroBit⟩
theorem Masks.mul_read (a b : Masks) (j : ℕ) :
    (a.mul b).read j = a.read j*b.read j := by
  simp only [Masks.mul,Masks.read,sign,Nat.testBit_xor,Nat.testBit_or]
  cases a.zeroBit.testBit j <;> cases b.zeroBit.testBit j <;>
    cases a.negBit.testBit j <;> cases b.negBit.testBit j <;> decide

def primeMask (p v N : ℕ) : Masks := ⟨tile p v N,tile p 1 N⟩
theorem primeMask_read {p v N j : ℕ} (hp : 1<p) (hv : v<2^p) (hj : j≤N) :
    (primeMask p v N).read j = value p v j := by
  unfold primeMask Masks.read value sign
  simp only [tile_bit (by omega : 0<p) hv hj,
    tile_bit (by omega : 0<p) (Nat.one_lt_two_pow (by omega) : 1<2^p) hj]
  by_cases h : j%p=0
  · simp [h]
  · simp [h,Nat.testBit_lt_two_pow (Nat.one_lt_two_pow h)]

end OMA.QuadraticRecord.Binary

namespace OMA.QuadraticRecord.Binary
open Finset

def bit (x j : ℕ) := (x.testBit j).toNat
def moments (x n : ℕ) : ℕ × ℕ :=
  (∑ j ∈ range n, bit x j, ∑ j ∈ range n, j*bit x j)
def byte (x : ℕ) : ℕ × ℕ :=
  let m := (0x1c801c701b701b601a701a6019601950197019601860185017601750165016401870186017601750166016501550154015601550145014401350134012401230177017601660165015601550145014401460145013501340125012401140113013601350125012401150114010401030105010400f400f300e400e300d300d2016701660156015501460145013501340136013501250124011501140104010301260125011501140105010400f400f300f500f400e400e300d400d300c300c2011601150105010400f500f400e400e300e500e400d400d300c400c300b300b200d500d400c400c300b400b300a300a200a400a30093009200830082007200710157015601460145013601350125012401260125011501140105010400f400f3011601150105010400f500f400e400e300e500e400d400d300c400c300b300b20106010500f500f400e500e400d400d300d500d400c400c300b400b300a300a200c500c400b400b300a400a3009300920094009300830082007300720062006100f600f500e500e400d500d400c400c300c500c400b400b300a400a30093009200b500b400a400a300940093008300820084008300730072006300620052005100a500a4009400930084008300730072007400730063006200530052004200410064006300530052004300420032003100330032002200210012001100010000 >>> (16*(x%256))) &&& 0xffff
  (m%16,m/16)

theorem byte_eq (x : ℕ) : byte x = moments x 8 := by
  have check : ∀ i : Fin 256, byte i = moments i 8 := by decide +kernel
  have h := check ⟨x%256,Nat.mod_lt _ (by decide)⟩
  change byte (x%256) = moments (x%256) 8 at h
  have he : moments (x%256) 8 = moments x 8 := by
    have hb j (hj : j ∈ range 8) : bit (x%256) j = bit x j := by
      change ((x % 2^8).testBit j).toNat = _
      rw [Nat.testBit_mod_two_pow]
      simp [mem_range.mp hj,bit]
    unfold moments
    congr 1
    · exact sum_congr rfl hb
    · exact sum_congr rfl fun j hj => by rw [hb j hj]
  simpa only [byte,Nat.mod_mod,he] using h

def combineMom (w : ℕ) (l r : ℕ × ℕ) : ℕ × ℕ :=
  (l.1+r.1,l.2+r.2+w*r.1)

theorem moments_join (x w : ℕ) :
    moments x (w+w) = combineMom w (moments (x &&& low w) w) (moments (x>>>w) w) := by
  have hL j (hj : j∈range w) : bit (x &&& low w) j = bit x j := by
    simp [bit,low,Nat.one_shiftLeft,Nat.testBit_and,mem_range.mp hj]
  have hR j : bit (x>>>w) j = bit x (w+j) := by simp [bit]
  have hc : ∑ j ∈ range w, bit (x &&& low w) j = ∑ j ∈ range w, bit x j := sum_congr rfl hL
  have hm : ∑ j ∈ range w, j*bit (x &&& low w) j = ∑ j ∈ range w, j*bit x j :=
    sum_congr rfl fun j hj => by rw [hL j hj]
  simp only [moments,combineMom,sum_range_add,hR,hc,hm,add_mul,sum_add_distrib,mul_sum]
  abel

def bigMom : ℕ → ℕ → ℕ × ℕ
 | 0,x => byte x
 | h+1,x => if x=0 then (0,0) else
    let w := 8*2^h
    combineMom w (bigMom h (x &&& low w)) (bigMom h (x>>>w))

theorem bigMom_eq (h x : ℕ) : bigMom h x = moments x (8*2^h) := by
  induction h generalizing x with
  | zero => simpa [bigMom] using byte_eq x
  | succ h ih =>
    by_cases hz : x=0
    · simp [bigMom,hz,moments,bit]
    · simp only [bigMom,if_neg hz,ih]
      rw [show 8*2^(h+1)=8*2^h+8*2^h by ring,moments_join]

def stat (e x : ℕ) := if e<3 then byte (x &&& low (2^e)) else bigMom (e-3) x

theorem stat_eq (e x : ℕ) : stat e x = moments x (2^e) := by
  by_cases he : e<3
  · have hw : 2^e ≤ 8 := by exact_mod_cast Nat.pow_le_pow_right Nat.zero_lt_two (show e ≤ 3 by omega)
    rw [stat,if_pos he,byte_eq]
    have hb j : bit (x &&& low (2^e)) j = if j < 2^e then bit x j else 0 := by
      by_cases hj : j<2^e <;> simp [bit,low,Nat.one_shiftLeft,Nat.testBit_and,hj]
    simp only [moments,hb,mul_ite,mul_zero,← sum_filter]
    rw [show (range 8).filter (fun j => j<2^e) = range (2^e) by ext j; simp; omega]
  · rw [stat,if_neg he,bigMom_eq,show 8*2^(e-3)=2^e by
        rw [show 8=2^3 by decide, ← Nat.pow_add]; congr 1; omega]

end OMA.QuadraticRecord.Binary

namespace OMA.QuadraticRecord.Binary
open Finset
def poly (b : ℕ → Bool) : ℕ → ℕ
 | 0 => 0
 | m+1 => 2^(16*m)*(b m).toNat + poly b m

theorem poly_lt (b : ℕ → Bool) (m : ℕ) : poly b m < 2^(16*m) := by
  induction m with
  | zero => simp [poly]
  | succ m ih =>
    rw [poly,Nat.mul_succ,pow_add]
    calc
      _ < 2^(16*m)*1+2^(16*m) := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (Bool.toNat_le _)) ih
      _ ≤ _ := by norm_num1;omega

theorem poly_bits (b : ℕ → Bool) (m j : ℕ) :
    (poly b m).testBit j = (decide (j<16*m ∧ j%16=0) && b (j/16)) := by
  induction m with
  | zero => simp [poly]
  | succ m ih =>
    rw [poly,Nat.testBit_two_pow_mul_add _ (poly_lt b m) j,Nat.mul_succ]
    by_cases h : j<16*m
    · simp [h,ih,show j<16*m+16 by omega]
    by_cases h0 : j=16*m
    · subst j;cases hb : b m <;> simp [hb,Nat.mul_comm m]
    · have hj : j-(16*m) ≠ 0 := by omega
      have hz : (b m).toNat < 2^(j-16*m) := by cases b m <;> simp [Nat.one_lt_two_pow hj]
      have hn : ¬ (j<16*m+16 ∧ j%16=0) := by omega
      simp [h,Nat.testBit_lt_two_pow hz,hn]

def laneWord (x h r : ℕ) := (x>>>r) &&& rep 16 1 h
theorem laneWord_poly (x h r : ℕ) :
    laneWord x h r = poly (fun i => x.testBit (r+16*i)) (2^h) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [laneWord,Nat.testBit_and,Nat.testBit_shiftRight,rep_bit (by decide) (by decide),poly_bits]
  by_cases hw : j<16*2^h
  · by_cases hd : j%16=0
    · have he : r+16*(j/16)=r+j := by omega
      simp [hw,hd,he]
    · have hz := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hd)
      simp [hw,hd,hz]
  · simp [hw]

def countBits (b : ℕ → Bool) (m : ℕ) := ∑ j ∈ range m, (b j).toNat
def sumBits (b : ℕ → Bool) (m : ℕ) := ∑ j ∈ range m, j*(b j).toNat

theorem base_expansion (j : ℕ) : ∃ t, 2^(16*j) = 1+65535*j+4294836225*t := by
  induction j with
  | zero => exact ⟨0,by decide⟩
  | succ j ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨j+65536*t,?_⟩
    rw [Nat.mul_succ,pow_add,ht]
    ring

theorem poly_expansion (b : ℕ → Bool) (m : ℕ) : ∃ t,
    poly b m = countBits b m+65535*sumBits b m+4294836225*t := by
  induction m with
  | zero => exact ⟨0,by simp [poly,countBits,sumBits]⟩
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨u,hu⟩ := base_expansion m
    refine ⟨t+u*(b m).toNat,?_⟩
    rw [poly,ht,hu]
    simp only [countBits,sumBits,sum_range_succ]
    ring

theorem decode_lane (b : ℕ → Bool) {m : ℕ} (hm : m≤256) :
    (poly b m)%65535 = countBits b m ∧
    ((poly b m)/65535)%65535 = sumBits b m := by
  have hc : countBits b m ≤ m := by
    calc
      _ ≤ ∑ _ ∈ range m,1 := sum_le_sum fun i _ => Bool.toNat_le _
      _ = m := by simp
  have hs : sumBits b m ≤ 32640 := by
    calc
      _ ≤ ∑ i ∈ range m,i := sum_le_sum fun i _ => by simpa using Nat.mul_le_mul_left i (Bool.toNat_le (b i))
      _ = m*(m-1)/2 := sum_range_id _
      _ ≤ 256*(256-1)/2 := by gcongr
      _ = 32640 := by decide
  obtain ⟨t,ht⟩ := poly_expansion b m
  omega
end OMA.QuadraticRecord.Binary

namespace OMA.QuadraticRecord.Binary
open Finset

def lanePair (x h r : ℕ) : ℕ × ℕ :=
  let v := laneWord x h r
  let c := v%65535
  (c,r*c+16*((v/65535)%65535))

theorem lanePair_ok (x h r : ℕ) (hh : h≤8) :
    (lanePair x h r).1 = ∑ i ∈ range (2^h), bit x (r+16*i) ∧
    (lanePair x h r).2 = ∑ i ∈ range (2^h), (r+16*i)*bit x (r+16*i) := by
  let b (i : ℕ) := x.testBit (r+16*i)
  have hm : 2^h≤256 := Nat.pow_le_pow_right Nat.zero_lt_two hh
  have H := decode_lane b hm
  simp only [lanePair,laneWord_poly,← show b=fun i => x.testBit (r+16*i) by rfl,H.1,H.2]
  constructor
  · rfl
  · simp only [countBits,sumBits,mul_sum,bit,b,add_mul,Nat.mul_assoc,sum_add_distrib]

def laneSum (x h : ℕ) : ℕ → ℕ × ℕ
 | 0 => (0,0)
 | r+1 => let a := laneSum x h r;let b := lanePair x h r;(a.1+b.1,a.2+b.2)

theorem laneSum_ok (x h r : ℕ) (hh : h≤8) :
    (laneSum x h r).1 = ∑ j ∈ range r, ∑ i ∈ range (2^h), bit x (j+16*i) ∧
    (laneSum x h r).2 = ∑ j ∈ range r, ∑ i ∈ range (2^h), (j+16*i)*bit x (j+16*i) := by
  induction r with
  | zero => simp [laneSum]
  | succ r ih =>
    simp only [laneSum,ih.1,ih.2,(lanePair_ok x h r hh).1,(lanePair_ok x h r hh).2,sum_range_succ,and_self]

theorem lane_sum_order (f : ℕ → ℕ) (m : ℕ) :
    (∑ j ∈ range 16, ∑ i ∈ range m, f (j+16*i)) = ∑ i ∈ range (16*m), f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = ∑ j ∈ range 16, ((∑ i ∈ range m, f (j+16*i)) + f (j+16*m)) :=
        sum_congr rfl fun j _ => sum_range_succ _ _
      _ = (∑ i ∈ range (16*m), f i) + ∑ j ∈ range 16, f (j+16*m) := by rw [sum_add_distrib,ih]
      _ = _ := by
        rw [Nat.mul_succ,sum_range_add]
        apply congrArg ((∑ i ∈ range (16*m), f i)+·)
        exact sum_congr rfl fun j _ => by rw [Nat.add_comm j]

theorem lane_stat (x h : ℕ) (hh : h≤8) : laneSum x h 16 = moments x (16*2^h) := by
  have hz := laneSum_ok x h 16 hh
  apply Prod.ext
  · exact hz.1.trans (lane_sum_order (bit x) _)
  · exact hz.2.trans (lane_sum_order (fun i => i*bit x i) _)

def quickStat (e x : ℕ) : ℕ × ℕ := if 6≤e ∧ e≤12 then laneSum x (e-4) 16 else stat e x
theorem quickStat_eq (e x : ℕ) : quickStat e x = moments x (2^e) := by
  by_cases h : 6≤e ∧ e≤12
  · rw [quickStat,if_pos h,lane_stat _ _ (by omega)]
    rw [show 16*2^(e-4)=2^e by rw [show 16=2^4 by decide,← pow_add];congr 1;omega]
  · rw [quickStat,if_neg h,stat_eq]
end OMA.QuadraticRecord.Binary

namespace OMA.QuadraticRecord
open Binary Finset
structure Factor where
  p : ℕ
  bits : ℕ
  gt : 1<p
  width : bits < 2^p
  symbol_eq : ∀ j, Binary.value p bits j = jacobiSym (j:ℤ) p

def factorMod (xs : List Factor) := (xs.map Factor.p).prod
def maskOf (N : ℕ) : List Factor → Masks
  | [] => ⟨0,0⟩
  | a::xs => (primeMask a.p a.bits N).mul (maskOf N xs)

theorem factorMod_pos (xs : List Factor) : 0 < factorMod xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact Nat.mul_pos (by have := x.gt; omega) ih

theorem maskOf_spec {N j : ℕ} (hj : j≤N) (xs : List Factor) :
    (maskOf N xs).read j = jacobiSym (j:ℤ) (factorMod xs) := by
  induction xs with
  | nil => simp [maskOf,factorMod,Masks.read,sign,jacobiSym.one_right]
  | cons x xs ih =>
    change ((primeMask x.p x.bits N).mul (maskOf N xs)).read j = jacobiSym _ (x.p*factorMod xs)
    rw [Masks.mul_read,primeMask_read x.gt x.width hj,x.symbol_eq,ih,
        jacobiSym.mul_right' _ (by have := x.gt;omega) (factorMod_pos xs).ne']

def cleanedNeg (m : Masks) := m.negBit &&& (m.negBit ^^^ m.zeroBit)
theorem maskAsInt (m : Masks) (i : ℕ) :
    m.read i = 1-2*(bit (cleanedNeg m) i:ℤ)-(bit m.zeroBit i:ℤ) := by
  simp only [Masks.read,sign,bit,cleanedNeg,Nat.testBit_and,Nat.testBit_xor]
  cases m.zeroBit.testBit i <;> cases m.negBit.testBit i <;> decide

def signedMoments (e v z : ℕ) : ℤ × ℤ :=
  let neg := quickStat e v
  let zero := quickStat e z
  let n : ℕ := 2^e
  ((n:ℤ)-2*neg.1-zero.1, ((n*(n-1)/2:ℕ):ℤ)-2*neg.2-zero.2)

def Agree (f : ℕ → ℝ) (a n v z : ℕ) :=
  ∀ j<n, f (a+j) = 1-2*(bit v j:ℝ)-(bit z j:ℝ)

theorem signed_mass {f : ℕ → ℝ} {a e v z : ℕ} (h : Agree f a (2^e) v z) :
    ((signedMoments e v z).1:ℝ) = mass f a (2^e) ∧
    ((signedMoments e v z).2:ℝ) = moment f a (2^e) := by
  have hf j (hj : j∈range (2^e)) := h j (mem_range.mp hj)
  simp only [signedMoments,quickStat_eq,moments,mass,pref,moment,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_ofNat,Nat.cast_sum,Nat.cast_mul]
  constructor
  · rw [sum_congr rfl hf]
    simp [sum_sub_distrib,← mul_sum]
  · rw [show (∑ j ∈ range (2^e), (j:ℝ)*f (a+j)) = ∑ j ∈ range (2^e), (j:ℝ)*(1-2*(bit v j:ℝ)-(bit z j:ℝ)) from sum_congr rfl fun j hj => congrArg ((j:ℝ)*·) (hf j hj)]
    simp only [mul_sub,mul_one,sum_sub_distrib]
    rw [← sum_range_id]
    push_cast
    congr 1
    congr 1
    simp only [mul_sum]
    apply sum_congr rfl
    intro j _
    ring

theorem agree_left {f a n v z w} (h : Agree f a n v z) {l : ℕ} (hl : l≤n) (hc : l≤w) :
    Agree f a l (v &&& low w) (z &&& low w) := by
  intro j hj
  simpa [bit,low,Nat.one_shiftLeft,Nat.testBit_and,hj.trans_le hc] using h j (hj.trans_le hl)

theorem agree_right {f a n v z w} (h : Agree f a n v z) :
    Agree f (a+w) (n-w) (v>>>w) (z>>>w) := by
  intro j hj
  simpa [bit,Nat.add_assoc] using h (w+j) (by omega)

def wordChunk (d T a e v z : ℕ) : Chunk :=
  let m := signedMoments e v z
  singleChunk d T a (2^e) m.1 m.2

theorem read_word {f d T a e v z} (h : Agree f a (2^e) v z) (ha : 0<a)
    (hf : ∀j, |f j|≤1) : CanRead f d T a (2^e) (wordChunk d T a e v z) := by
  exact read_single _ _ _ _ _ _ _ ha (signed_mass h).1 (signed_mass h).2 (fun i _ => hf _)

def walk (d T g : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Chunk
  | 0,a,n,v,z => if n=0 then zeroChunk else wordChunk d T a 0 v z
  | e+1,a,n,v,z => if n=0 then zeroChunk else
    if n=2^(e+1) ∧ n≤4096 ∧ n*g≤a then wordChunk d T a (e+1) v z else
    let w := 2^e
    if n≤w then walk d T g e a n (v &&& low w) (z &&& low w) else
    (walk d T g e a w (v &&& low w) (z &&& low w)).join
      (walk d T g e (a+w) (n-w) (v>>>w) (z>>>w)) (n-w)

theorem read_walk (f : ℕ → ℝ) (d T g : ℕ) (hf : ∀ j, |f j|≤1)
    (e a n v z : ℕ) (ha : 0<a) (hn : n≤2^e) (h : Agree f a n v z) :
    CanRead f d T a n (walk d T g e a n v z) := by
  induction e generalizing a n v z with
  | zero =>
    by_cases hz : n=0
    · subst n;simpa [walk] using read_zero f d T a
    · have he : n=2^0 := by norm_num at hn ⊢;omega
      subst n
      simpa [walk] using read_word h ha hf (d := d) (T := T)
  | succ e ih =>
    by_cases hz : n=0
    · subst n;simpa [walk] using read_zero f d T a
    by_cases hc : n=2^(e+1) ∧ n≤4096 ∧ n*g≤a
    · rw [walk,if_neg hz,if_pos hc]
      rcases hc with ⟨rfl,_,_⟩
      exact read_word h ha hf
    · rw [walk,if_neg hz,if_neg hc]
      dsimp only
      by_cases hw : n≤2^e
      · rw [if_pos hw]
        exact ih _ _ _ _ ha hw (agree_left h le_rfl hw)
      · rw [if_neg hw]
        have hd : n-2^e≤2^e := by rw [pow_succ] at hn;omega
        have hleft := ih a (2^e) _ _ ha le_rfl (agree_left h (by omega) le_rfl)
        have hright := ih (a+2^e) (n-2^e) _ _ (by omega) hd (agree_right h)
        simpa only [Nat.add_sub_of_le (le_of_not_ge hw)] using read_join hleft hright

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Binary Finset

theorem agree_mask {k N a n : ℕ} (xs : List Factor) (he : factorMod xs = discr k)
    (hN : a+n≤N+1) :
    Agree (symbol k) a n (((cleanedNeg (maskOf N xs)) >>> a) &&& low n)
      (((maskOf N xs).zeroBit >>> a) &&& low n) := by
  intro j hj
  have hc := (maskAsInt (maskOf N xs) (a+j)).symm.trans
    (maskOf_spec (N:=N) (j:=a+j) (by omega) xs)
  rw [he] at hc
  have hr := congrArg (Int.cast (R := ℝ)) hc.symm
  simpa [bit,low,Nat.one_shiftLeft,Nat.testBit_and,hj,symbol] using hr

theorem mass_one (k n : ℕ) : mass (symbol k) 1 n = pref (oneShift k) n := by
  simp [mass,Nat.add_comm 1]
  rfl
theorem prim_one (k n : ℕ) : prim (symbol k) 1 n = secondPrefix k n := by
  simp only [prim,mass_one]
  rfl

theorem lbox {k T : ℕ} {b : Chunk} (hk : Odd k)
    (hc : CanRead (symbol k) (discr k) T 1 (discr k) b)
    (h0 : b.total=0) (h1 : b.second=0) :
    (b.lower:ℝ)/scale - b.cap1/((((T*discr k:ℕ):ℝ)+1)*(((T*discr k:ℕ):ℝ)+2)) ≤ Lval k ∧
    Lval k ≤ (b.upper:ℝ)/scale + b.cap1/((((T*discr k:ℕ):ℝ)+1)*(((T*discr k:ℕ):ℝ)+2)) := by
  obtain ⟨ht,hu⟩ := abs_le.mp (second_period k T hk
    (by simpa [← mass_one,h0] using hc.mass_eq)
    (by simpa [← prim_one,h1] using hc.prim_eq)
    (fun t ht => by simpa only [← prim_one] using hc.prim_le t ht))
  have hl := hc.lo_le
  have hh := hc.le_hi
  rw [area_period,mul_comm] at hl hh
  exact ⟨by linarith only [ht,hu,(div_le_iff₀ scale_pos).mpr hl],
         by linarith only [ht,hu,(le_div_iff₀ scale_pos).mpr hh]⟩

end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Binary
def littleFactor (p v : ℕ) (hp : p.Prime) (hw : v<2^p)
    (hc : ∀ i : Fin p, value p v i = if i.val=0 then 0 else if i.val^(p/2)%p=1 then 1 else -1) : Factor := by
  letI : Fact p.Prime := ⟨hp⟩
  exact ⟨p,v,hp.one_lt,hw,smallTable hp.one_lt hc⟩

def bigFactor (p v : ℕ) (hp : p.Prime) (hr : p % 8=5)
    (orderTest : ∀ r ∈ (p-1).primeFactors, 2^((p-1)/r)%p ≠ 1)
    (hw : p ≤ Binary.span (cover p)) (hv : v<2^p) (h1 : v.testBit 1=false)
    (ht : doubles p (cover p) v = low p ^^^ 1) : Factor := by
  letI : Fact p.Prime := ⟨hp⟩
  have h2 : 2<p := by omega
  have hχ : jacobiSym 2 p = -1 := by
    rw [jacobiSym.at_two (hp.odd_of_ne_two (by omega)),ZMod.χ₈_nat_mod_eight,hr]
    decide
  exact ⟨p,v,hp.one_lt,hv,table_matches h2 (powTwo_primitive h2 orderTest) hχ hw hv h1 ht⟩
end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Binary
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f5 := littleFactor 5 0xc (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f11 := littleFactor 11 0x5c4 (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f19 := littleFactor 19 0x4f50c (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f23 := littleFactor 23 0x7acca0 (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f37 := littleFactor 37 0x9a1dee164 (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f41 := littleFactor 41 0x4c7d4af8c8 (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f59 := littleFactor 59 0x5d49de7c1846d44 (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f89 := littleFactor 89 0x4c3c46fd594a6afd88f0c8 (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f103 := littleFactor 103 0x69c7f16eea4269bda889701c68 (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f139 := littleFactor 139 0x4f5488cf3e6f5b41f507d2509830ceed50c (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f157 := littleFactor 157 0x9e04beb289509c7d9b9e766f8e42a4535f481e4 (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f167 := littleFactor 167 0x7bdab6ddca29e2e7e09c4dc6f818b86bac4492a420 (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f173 := littleFactor 173 0xd661e0ea04ba90ddbee68c59df6ec2574815c1e19ac (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f229 := littleFactor 229 0x8e909e3ecf04a845d3942fb299dbf6e6537d0a72e885483cdf1e425c4 (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f277 := littleFactor 277 0x9a4da28758f8dab1231a801fd75ccc3f2ded3f0ccebafe0056312356c7c6b8516c964 (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f293 := littleFactor 293 0xd670e47a81b6e00c8aee1930d5afbe97cac8c4d4fa5f7d6ac3261dd44c01db605789c39ac (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f479 := littleFactor 479 0x7ffbafdad8aee38da7d4c8e8f95e90e6997ab320f5c5ad84ee8336bcc340fd3cc2933e88de4a5c50fb32a16698f68560e8ecd41a4e388ae4a40a2000 (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f487 := littleFactor 487 0x68c1b447db60752ef7ce7c506b3319e9eb7fa0ac6bf066556c8a0b0e4296e896bd8f2faec95599f029cafa012868673329f5c18c108b51f9241dd27ce8 (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f547 := littleFactor 547 0x4a7794c4388b5e8ab46a6e24d8037f7371db8636c752f7cf592eefe0d14581e095bc5c256f87e5d74f8088b650c10b51c939e247131013fe4db89a9d2ae852ee3dcd611ac (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f577 := littleFactor 577 0x149c30b817d426b4419efd8d161f76d91d54a0eb3abce438958a41fadf9b3da591f8899866447e2696f367ed7e0946a4709cf5735c14aae26dbbe1a2c6fde608b590afa07430e4a0 (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f757 := littleFactor 757 0x9a0cae96d9d48e21d60a16379bd5a8fb0670ba99fa30e8215b4c5326088b901d7fb4a47edc5dcb4f0519f87b849bbdef76487787e6283cb4ee8edf894b7fae02744419328cb6a105c317e657439837c56af67b1a141ae11c4ae6da5d4c164 (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f2083 := littleFactor 2083 ((0x4a67d6c55 <<< 1024 ||| 0xcd34f9c8c0f58e08a147c4b3b4aab44d97a12af3b62ac9ec04b8b25a421cf7672619fde1c3d8022fce66350b021d2a2734f79434babde346e35f3c933dff6ad0f11d092d0a7d3a87d045d46ed1ea44c6febf7e7551b57d3c2f0c8eb31fea6f959e266f6c0e08e55c0399fa4df6132245906b08ed606a5d804f11b6df5f45d050) <<< 1024 ||| 0x492770dfe45a9f948ef29f65dbb37904da0663fc558ef8fc9099b865609a807328ecf0bc3415275518102809cdda87489d45df41ea341af4b6f4770f4a9004336c305389d3842a2d3d610d31bab47bf2f53998c0bbfe43c7840679b1910c7bda5b2e2dfc86cab9230ab7a164dd2aad232dc1d7aef8e50fcec60d34c55c9419ac) (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f2399 := littleFactor 2399 ((0x7febeddbb8f6f29f8f91ee6cae5cd3fec1ab9356f8ed7da4c9ad67e0e20ebfa9a013898bc70f6379eb80b9f2 <<< 1024 ||| 0x7ef3c960b592cda6387ee844ec5c41a8dbfad8d28d15534fd5c6858bf12a14ee394f7b83bd9e9400da82ea4d3bf8aa5bf48738548b22d308f4f78d384fc52efcf9917425a9f473a02413ccc4f68aae8db2d1e648c5f64632775f71bee236b02c8576848baa531c8d4260f9bd4ec735aa2ede915ecbf293b882710511b39d905c) <<< 1024 ||| 0xed9874b24e8aae90dccc37dbfa31d06a5bd17660c08b5c0de34e10d0ef34bb2ed5e31ed025aae0234da8bea4ffd686423e210d6388d7ab702e5e9c540d35574eb4e4a024ea7dc5c8dde881e39a4cb652f96c3081b062fe2861390f1c2e6e37fa6a028fb8f8194a6cda4148e095362a7c8034c58ac988760e06b090e224482800) (by norm_num1) (by decide +kernel) (by decide +kernel)
def v2477 := unpack 2477 0x2cbbb1faa3623513e5006ee4ce184280402f27c8a6386acf34c6 0x1b48652947f9ecb07f1f550302155a82aee48da26d45af31cbd7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f2477 := bigFactor 2477 v2477 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def v9173 := unpack 9173 0xb06207fb7c9d84e87a22cfb5cef06520c2d2260f4612608113dbbff3a97c4af50eec5191489a371be686732707acaa285687ca8549354062a400e8902b0f4f0c6ff848424e10de109b4c9c0dacde5612aa0bcbe3ced915926ee78d36ba70c0e 0x3b416905be8908c1dca2eacbcbcdee06ccc7a3f17f6f899e421d5590d4afbe0f0e61009fb5dcd59b770b09463aa41d703c4e048176a65b8296058e0dde1249e1b89ec14ea5e73228e61ced05d957d748ad64532aaca5a7bf7583b6b6b57684f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f9173 := bigFactor 9173 v9173 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def v95717 := unpack 95717 (((0xb2a2425a6eb92c08de0eed819ee200d4cbb23706fe94da906a8bb01387d245fe5e843beea989bb7b9b0fb385ee85f9eb3c85cbdc2c2dd7016b1a533201e3538146ab10a9da648f6538efdcd3dd42c15de91f4c87877b66b35be6b638337c0a2675cf6448fb <<< 1024 ||| 0x8087182cf22765487bc107c5360191bfa067fedf4aed9628e3bb4ba285303c66f77a94bb746606306d2a49043b5f476ba6ac9dbdfd764b9ae4012ed5cfa0000e882589457896ea93a2207a08bd31e8a926f82fbe3af9e9a3b4722cb4b720671067b36e58f53532c43da51d3d0c12a40042460aad1bf59b185ec834888827adc4) <<< 2048 ||| (0xf13adaf397f66948fb36092c38143d5bcba7cd4db248d14c334151492039b3e5623e9476bce08aa8bb334357e5004d69cf7f5c6d16b936277df9968704de5354dec33cb6926faca6a36c77562816dbeaa8054fe4efc4406d9dca180751fec105aba68e1b8b542b506af589224996785a5f763e60ef546fdc56b17d0fb58f06ca <<< 1024 ||| 0x3850b566b4a01756b242eda0c91283338112918587622d430964bc367593cdf2c9e093adc3b2474fb73c3a1b9eaf1bfc34e74415405c0d1831f8f2f73f7c4310ff2c48a1760ae23fa646ca6a5dccda7ef657481f156707e5680c3bd529c0fed6c121dfa020b770a4fe62e62277da6621dec73f48928b976cadd565ddd8c2617d)) <<< 4096 ||| ((0x214baa10a3368cdde9d8f4c948221a988ac02ee152fb9b4312b2679e6d8a4c37852bb0cee8bf8df1f01c44e2c1ccf2cdc00f641c5a5cfb3f074e13b385ca640ace3a1578da507efd9a5cc050130df57c4eaad7f421a66998563120e786fe504aa40700a92b62287a50d6ca38d8ca0906600428a8510291ac4e0f68baae805e5e <<< 1024 ||| 0xa91240bd83584cb7b00a12d8c95c3dc72730e023874a5e1579aa6018306cfaec992f3af4d64dea5456dcc42e26a177acc2eac58cd854f27045068e412b2e93f3b3d45de02a979766355ea4e4fae5022ff0009f63e9cc68b5ac91e218b500590cfe15e4483ae2c5c31b1f35652318583a9e74771ecd0cc5d3b5c34dc5dfd18b36) <<< 2048 ||| (0xc2a9b20d08620865af82a2688db88b75a3247431a49505915b9415bdd52e0285e964969bed9a8471b7c10b21c00abe55fa8effda473e56f66e082b88d3a2d838295dad0ca2117eed5a159ca7eaea9bd427ad9546aa213dbb9a85f8df753401bf6d8e5a3f854ae1d36c8ac12a718bb7b64caa8a4aeb9b21982916fe8d11bcadd6 <<< 1024 ||| 0xc5b7a06c47fcd4047336e7a4af6c0b1be8aa402dd175a843f7974956ae1375b1fe9c8e1c3f727df4c1b80c07ba19d4327c25636220f1158b96a6c39aa7e214560615231e1da69f392a195b2a13e0d66db6f4d263e6ab96608f89509bea91785fd3fa524dcd476a6cd738f7dabe40a664a5d25e9e84daae598a52709766a03cce))) (((0x29c56d72b02e236cd4f02496917ab70639e02fa2d60456c496c713b1924b35f77f4426462fcd55d95eb07b8ec951b2a0cd707b6478de9f083390c455fe879c4e688fa079ad20320b442d1e296c3e13290fdd28e209d07e85e2004af381f4b8b99a46a1b147 <<< 1024 ||| 0x172020f03ed3e4de2826d8e71e8fe3efecddd4d28a9460db5bb48652e2eb6c6eba35d21bb5dd336e41bcf0bbfcb4e8c9a852fc17c0cc3d5661cbe44611f27fd4faae0685c51ea7f0b6c11a809dbd09f3365cd569baa73c4bb68f7833e009338e7f89fd7b2a926f19518f7c3f064dd7a94dc6039cb7feb281f29f123d2e473710) <<< 2048 ||| (0xb3bd3ea4ae4fbcca082c1e5b2925477207c1e2a35baca8aa54f03d9d6aade89626b162d5255450cd4dc2de60e9e1b9c75f3b7412ab12741435cb90f791448dbbbfff4d83023194374686ca4a6d58db7956ee7e567ac87477cc5cf9272c39c7a1f0d153396b5ac1f1f23240fe0f7b2a9fe0c3f80279759448164962f72f668955 <<< 1024 ||| 0x879b129bfc775082c85e15c49dbff5beb4ba4239f99b50b946421ce85aada3b2c38377fc7b9bc9e5dcb145f5d4c95c4881018588d8b1d46069fada3fc2e1fc23588a841731fb19d75d0e1459de43049683205c0ef5e7e1bd549b6e0bd2d5395944345166b38be7a6a09d2d28f07e74f5731f699a2e908e0e43210a801e30f667)) <<< 4096 ||| ((0xc21e2e07542ef42e832b98137440b12097197f05c642ac1561a3ee64418e84a8753c045b1bc1c3e2202d80477c02c7fa62a55a2998e14618c4ba15cfb6d7ff20e02ab8e409a19aebf61a7ac56a73c8cf15255962912abd6c6bd1bac6566ced6d810d53c627a8a7b64a99b97ae18f844998a06519ab196054987aba10f9ec5a3b <<< 1024 ||| 0x3c9ca5539a7d9beefd94204c87f62bce43bba0d166b46614b1f6c0d2057564f1e98515173bc59416cb22445f8655b8ebda530998a54f0fcfe09ba31abfe8a3cffec37691015ee362d37438f8d8aed0294ea163c31e5649696644e1def3dd45722a7958da7408576e89fcf84f138862c466ec7fb36f3c54ba68397681a8c3acd4) <<< 2048 ||| (0x5ac02d92ce2d049e88a91dfab0fe10b2f2cc82935f041047f8fb9116c1c4c7f824faa50625b9dd8a03c6e1b96d4067634c81157cb87cdcb1f5f7f31b4874eab14566588fefec7dc0e2a96cd41131b31e4130de869fec8e082377655907444908829f85fdc6573c6b56812a8bcbbf558b025a28be458e570b342d23dff098be85 <<< 1024 ||| 0xf86d15ef119a12291427abc09eb949e024abe229ced880f52a477d03d7586d02092a9a32f5afb4f87a811d7f19b5d9f7f6e1d68a74f2afe0de97dbb38f625dc4732e139d7757f7dbebf4b74b2557c5e45f288d0c3a6b2460b6763e3f532d860eb5cb5c356f963da3dfa3cbca2e349f92896578bc97e50ad52d50e1a03b76201f)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f95717 := bigFactor 95717 v95717 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def v170957 := unpack 170957 ((((0x2cba81168922523e24a139ecee1836b72175c7d1e3d8aa727cf24cebc0bf9171c3cb9db2869569bff2e970fed92c39c2352e62f6bb565b067f889ca0848d8da1beafa28f7fa53250cdc9b12837584627742deb195ddee34cfb43457fcd8e48dd435a7330183953214a4930b79eba326a270bb51485 <<< 1024 ||| 0xea61aece84b87cba9c675e07cc09debd34b9c61f966523c1c8d7d2e22ad334c83071d743b55c4cd5f3bf6adb29732021112b33cc482fd5b05d28648157e4f2356c48ecb2e1a2d0fe3d42afbf3c0a3ab721a95b58f276c8ba8c9d3b9b461412ceb3ba82d798c5fb9d86179e7cb65fbd54fc668622937091e86aefb63423681f1e) <<< 2048 ||| (0xe8eb2065c7c0f95fc6b21446494aa0e6658a27261147c940a58db6b7613cff29e0ccbdd8f41524426d4cba9ac233c004b0a0f6bc7710b2f73c68b5d0698aa19e72334d10f323ac8cc654603ee6b9a8e3e63b202d19f22be723b23d8d8d405e528214ab032ebcd1786436006a25bf9723fad3fadb08349542c3fe8b3b51bae0e6 <<< 1024 ||| 0x9c7674690ad38fb444404c1c9b3192feff5b1b49e99c7addc1cf06523141d096a2bc819b2bc83f0ac70c6de51bf46e17f02d92421b1198ebd2065fc329455ddba010c3da021b884f4d7bc3870695b840342c5ea6006530db5d9cb13ab928304bcf4f5a22db83415235f65cd93bfeeb1443d12604d69a03f7e7462881ea34a573)) <<< 3072 ||| ((0xd61e1597fc24bbd506d5c7670456e02fc29266933f8e44f75f6d8b733decc6db71b8b24264a528e7a7a1cdb16a339aa7ed72d266e9df4efeae6986a2bb714625e73e8b0d22f496417d447d65499dc3b71cdc1d2948eb3aefed8aa943f542ee59888c888118ad66f1e14f719ef07297bfddef92759df5cbee22bb48897f020071 <<< 1024 ||| 0x95041b55405e47b6180a94f79f698448432b211d94f38fa31a1353f6b8638876e09037542c205c3cc06e23137418c30ef923fc23630c8b4a7985c9a9e682d9c4be74260f52c8698b8d7616525d7b2efba843c4582359df45ebea9894bf6fc1a77e0dba82a38f206f41556cd3e05fca99ca0ef2be668367f3fc4ef4de7f4a5354) <<< 1024 ||| 0x548c6edb687e6c2036937c36158fe414f2b6ddaa2554b2cb46c59b70982273a612287614ee4cca2a22eae24357378364b8be93744e1800d3496f665cd2d0fc3a8cd69b5eb9d77f7306286e3bc616f82667c5295badb1f48d599b269a9e601e180b2b1de6dcfe692602e291bf91d1297464a2d88374e646aac813b0bb4b575e66)) <<< 7168 ||| (((0x9da449e240100a495c98d4f24b069f22635d3b5e8e1d1cd1a68b9e97bcb91e6d8c58d2f6814625a3404ce73a18b06cdf28c0c7f456f1b3de4180298f3856803b069d49cb8f813cfc1d24426414bcc10fe430115e957dee8e03b66e2593ee90aec4d9ae476afdfa9e5b248d963c0611a03ec7550963a7f6e8c024cbcc8ed2f46d <<< 1024 ||| 0x8db2dbda8a12b27e501288e961e9897e80efb710781560a10e6913f167172964d30b6027c76be161b88db332c6aba1190d318de8ac32460042ee879aa8b2ef88d786a85547694201ab931635c8c13860f74a5035aacc5a27d60c560a2549dd8dc7e325584231edc01906ff0253a514f9eea14c0ff74554ac4752f80005131789) <<< 2048 ||| (0x6354b5d04c17351e850ccce8a19ab52be48cf56a18530ab229b25e05074497dadea0bd164f3c38c2fdbf57ac980c3a298b5eeb394a68f084e169cea8817c3ebc3c484acf1f5e482e50e67d76b1a9377d8111cae8c64fab19f19c7a232e45b4ad6bf5f406c9507e634ddbe0474a452b6a78c8c440b6d6271d7510c520d70b6da2 <<< 1024 ||| 0xb220214f288725837017d5cf9c714fc457ad1e35240d383783b8ecfc7bd1c1ca9cdd89954089e85762f5db0bac9fa61ce96e26a04cdd0ccd67b1ebf2151bbb50e14993080b303e4b8ecef49870de7dbe0af3893575426200c9abb8a096e0c37680c8ce1b356065b47ce95e75a46904388d263b699e1c67fdf24d290591d9b6b1)) <<< 3072 ||| ((0x9117018943167bd840d6c59dcd6574697e7deeb8487f8fd1abe3c8ee120ba5d365dfdfac708b7e34af22e933c19e23f81bab73caecae6353e2010159cb3ffe75b95870b8fc45eb9fbaf4f84610a208a0594a8870c319d39784025c080437025359a16e10faa88ad2635c0d6ee41484deadca7e3b10826e97d11f009775c2b886 <<< 1024 ||| 0xaab3fb94261fb832ed3fa8fe63230b7f60d6b960862fbe7bde64042ce2d831eb8524ee391627bf106e37aeb4fae4a4a2a497c4e009083717c11bfc8970bd824fd1fc35894b406fc77dbf57e24b5e88a40396c65aba0d53f9631a0ddaf3488c2df6f84295e6849c19d28b11a6737269bcef2c6226a14170427611a9c2b46c3d6) <<< 1024 ||| 0x66947e0a0e6f01d0ffd1076c3a7b620d50f222dba88ffef181926bbb3820f46175ad247357893d76deadc33194cf970de4cf27b2e3cd52ecdc7fe2f1b08878999eae2dfb6aef6f3db8dcb163b964169d92f05302e7da2d8aa72e59bdd84be178eee4b7c904d423a87fbfce52dc372ae7f8cf4c9910f2d0058e5821c1608204ee))) ((((0x3db7b6cbf93eaca10569c80617be930270ea2c50a491df1a9f6172a24404240aa6b3106a1e9114b2d8bb5a09669d7637736405bb00a0953ed4465f83bc4cc79599c68f57dfc559089554f26bae4e7849ab42b3587b03667ca33470961f3ad8e368da83e75bbce6c4cc0c051f05790de0da49fd210 <<< 1024 ||| 0x16d86d135508185835e040da1b5bcf985bc44a0bbf06ed58a03c72ddd7eedf99adb68ef2d3de30083e236e3404affd1d420940e14b9614344b608b5b0dc2903886e0246776ab9be85debdfb12bbe6d216ca456a7e734e273774cab95b1b202bd5f7690c24b6b088c74edaf3c0fd0316aeaf1462d0a0cb15e2bfaaa8bb8622196) <<< 2048 ||| (0x6f74e1f8f68b9f5b5a4f75124db7bf6d593faa447cdf0ad47e9f30633c546b2c0da0bfa5631653c6ccc8ee6067a0a73b24e40ca46ea1c21a64de3089bdfcd250dec72b070b22af8f5efb3d69dffe1de3fd0ef023f1dc1efa35ef51aaaf4ded94e837cd367ab5d83de5fe19a8120981fdd622b6ef01952a3705974db65d71e4f3 <<< 1024 ||| 0x7e7d0386a3629fc51c8892a718a8b7a1116fd873de5ab4c8205c2b8381b451c8278ff70fa3f5f6e2788ae9c79e4a7bc931f1ba4a72c52fd35f91aea4e218893aec8c6d549cd3aaecffd2f294dcc31e81d35a93767b8391d64292c4ecf4894aeb320e79561d8465d45a0c9a8639ad46dbecf5823595dd0144ac3d65d156b4b9c9)) <<< 3072 ||| ((0x3f42913f0bd6597646486bfdcc4b0e1159410ca88f1a7fc749182c53843a803cad6f9e0046ddd68a69cd743a9922ba4cad56160daf5d47a6f67d7b169611dcd093af45efa4938ed1cffcffb7dc6ac140b2b58281970b4f3162faaaac1f1e0a0042e6ead1aaf67e7db16c8535f411a400ca1596109472b112735d2349a254a4d3 <<< 1024 ||| 0xc85959871fd5b9f8361bcd97343a5d11c9bd79fc006ad35fd894cc8f66072acb77d0e77e39d986ce8dc9bf0afe58dd82bcdda71c70f26d8c684ba11bbf5dcba86a2ccc01b4aefff098e7569303c4819fb6c818158347d767a05c3d9cfeaa515052e7451221077daa153ed54b0a7b26513d61333f95882e5f7f2a2b2427512b3e) <<< 1024 ||| 0x9fd54b530edfd18e39b7420ce5750063b595963e0d249da83a998109fdc86a82952ce3504e401e4393122e7531fb66f386e947f75648413aef1db76b58519ab9758da360ae9cd6826388343bf0d4540936cf5e6f54deaca87dc2d0aec2755ed672abd70490032abb2a85cdc11475a66836102799289b78382d2542939b7516c2)) <<< 7168 ||| (((0x27345d69f8205498db46af1166145c81898311b633aa450c14b84a9c1930676fb452ca6602ec5364dcc4dcfe853d40a66089a88aec2602c461df0e9215896506ad74e540f5ad6d07a2854beee449f7131c48fd43c36d84c7954effa21af5b41114a3a87b946b9d333a00b3efff9339ac781417f66aa602039bea1c7c27a59813 <<< 1024 ||| 0xb6063ae6b65d8722e3ce8250ec3e4dfc1eb5546d6fa52a6a56c23e0bec1c7eaa86ae61e4b8c09df990bac1c0d2007f0631be99131b561d0a874714b352c95919c01bce1bed895b75594fefc192b9cae2e192963bc632a26f0b4097fbd88f2d96dcaabf57442ec5e34bad0abdfff155069a7eb2dfc287a30636e696c32788b247) <<< 2048 ||| (0xacac14e053325ba1a9e97a0065594f4f6e195c839b479e094388adf23204785e99bfee44b3e1d729d3288e5296a22223feb4adce57f1c0998db74af30ce1e655439828853d9ef9a8308c9ba8de174830fab788fe2f47b90bddd31dfc99cd0f5487806c0836e8187f69444f1b29009514ac0009e3b8c2cd2a80cf1af7a6457aed <<< 1024 ||| 0x9fd50aa5bf5710e6652516dc3dd5e12d25aa79bead7764ad29b3237e3d1ad776bbb9cdf06a4644191b66adcd53b3b5ce28c7ae58ae1ac0e2d08342d35d2a18686b00b0cb30c5a81793ab0f6019b4cc766928b43bd1de18ef6560e56ce24223c235d31f9d72c8d4f749e3124c46d750e290105fb86fa1323d1b12f8e499f05a07)) <<< 3072 ||| ((0xfc25ef55a08011b586e123b113f4dcb7a5e7c9f114d64935309f0d796fde14cb5a8ce62453fd09b72d66e7bc8271a2fee9c4c61d14bb0fbd69562b00cec31768b57704005500fd38228b1a54d5596ca7bcaf0ed629907e0c9b40bd3a01d6cc287522dcd8d92250fcb6f0e624ed25bf2848f1a258e1ec7e3ebcd1d5cad758c95e <<< 1024 ||| 0x3c8c09b8b8af2edf07fa51154fa422a0b75369f7cb8200a9c6ffe9360bc6041e7bf3ef8bf02173b318d73a860c9dcb507d4b30b0d65f3c4da2cdb3d18a28e1ba300d8c8e0e55b433dc4b697ee02ae66de1bd26b07d86a33cf4b4e6299de63da72111345bcba4047cf3673774a2d946f683f9356e8f7bd8913de1bf69cb7198ed) <<< 1024 ||| 0xfb871cd3e57d36a70e94420156f4d8846382c20b7159d3dcbecde55b023fcf0b27586585a34e7aed3e0449e7197792961281ea6ff323837440ca1c8a7a43efe07e847d666df6e7d4f1b78d26b541601e25cff7995351f2bca2fa7f0285dd0f0f0eef7d79fff57ef62ad2e468da1997f52d324e76c60faac716c12b400036635f)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f170957 := bigFactor 170957 v170957 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def v225077 := unpack 225077 (((((0xb2e8017b0e91c09dba35a7b1aff21e0c04179b0744e309b0c6993f4157da7bcd6ec27fc2ff078c947 <<< 1024 ||| 0x32e63b3aeada8c4f1fd48ac8e69cf7838e0539c023a5c986f2a94f56a4ffe31f7348a8c278b8c14eeb759c4ffb4f9a1e9445ab3801a682cf9edf8cb6f474f6c15f0da7ce32f0d2b68aff358bc60fbb3db07a8cc88fab9542f72066e8399ec1f0b49735316011158284a0972bb4de59e04bf072a17cca0d9048edfadcea20f7b6) <<< 1024 ||| 0xe42ac4887a9a511151fcbe5e88c7595cb0ca14c4426617d0f11f8f2bd91f957e556e2e3a23c666e35e9ac9c09726728323253c758689d30c8b1eae8857e126e9833d18889be5cdea958c6cada5bc083b9587e0bd983baf2b64c9134d0736a35e1f71a8ebab53907dabdee464621a27fbd72a2a3bb89da7976d9945dd346c31aa) <<< 2048 ||| (0xd26bc5dd67b29ca8ef4a41533affe8f2780f2c2bf7502709dc24f80a22d38afbea2c365a568daa20433541f46d8e8afe0d5cb0a3de30a8267ade0b4e8f3d67303d075ed87653422fd7cd12d983a0bf3e9ccac94b668d9e10403a5cfb2ee2a2f5834d0b771a0481cd2929b85cca0a28278aa5683c023f66b837dc9b3d816170ca <<< 1024 ||| 0xe323260e47d80469132f62b3ebdc6d979d2ef975826172b5031e6011132608a660452ad62eb3a7bbaafeb71baecc716f803398ca00a0df1c840378e3a40c0ff9932605ed32790d059fb8fce678e0818274649eb54663e1f6e2523544c38849cee7921c431004c217655b8c1710fa1e58e17155fb242a952cb2cf8abb9254da9d)) <<< 5120 ||| (((0xb359314b2b98f873650bf3637b83ebbbd8f011cd6d6cd4f8102331fa92e5189d4fe4cae5a5aba9e078b05692e4747a0111b35a32a54eb4ed08f027ad80a7799db4e30dbe03f4c137090525387a1e1fa351ff73f8793d4bcd6a41825892c8c766724966bff744fce964d81229be72d73c453bf350a7272428e08d79c2546b0ab3 <<< 1024 ||| 0x7e19e0e8045490a32bd379cd2c22746d3a0ffe86caf5270288579ff5f522ca7036b15471d01b25fbcf43f2ef2d715fcb60fec2d5d967d0fc695cf869370f60ec64e076aa07f40c8bdf1b97127a79c6bdcb7bbd1d1f0f6c798052cedf879a92c304c968eb66701cca063cfd9305e9920dc7e17c98be22ab90f65dbd1b3dae5ff0) <<< 1024 ||| 0x166a0d795346c4b76ecb5b560034cad60e07a8e4fe285a52a09a0671ea207a544cc7f300cc60b1d7f6ea8ae0c01518dd3cd2bdad37dda4d8422b41b0676126e2a40755dafe07a3b3c63f474581fa537848b5a0baf33a111062c459573d8db8a90abf72da15fc6dc41d1f03ba986edd11003ba3f6b44efde0c55c8b21fcb1e251) <<< 2048 ||| (0xf0e01d3e591996013f52499c80da5d4db5b1d6556b3145626efab04085c6de44f570b44b6aa99b99a554ecee87641a5fe423f37fb93589e6606722ed9c345e9498a38683e44d9d6554ab2da19db46e01caeebe35a3aaa4b07b666f6b1bdac94f8c98adc1e5a84cde62ea671bf3a0a6c07725be01d205a93eb808190ef33ac37b <<< 1024 ||| 0x96f0403d226afd27de14c07a43ea394defe1542cfa6fcb3f6649ec96052c451ddac7c276d1b4112bc8d42393b9da1f1d335d80724b56bb0c8975a8b54b22e11dfd57a5abc8aa8a806ff9f96b2e52fc9d65442c60925a76fa146eacf4a4e1905f27fd51eff96ec604fc23383845272483589a3129af1183b727bbc9008e584514))) <<< 9216 ||| ((((0x2949ad185f22028e076ce0af95edbf41fb8b34799c54198534aa385f397f4b769d403053a8a2059deef54b1e78b4b080866560a997c45642ad2cf40c79481ee2dbab2c47143c4065761315ac60a1262148a8d9a58577b06a1a204f1ae850d788c53f2e5f7f27e6524c5e15dc3c326f33497de96e66926406c9e2fdfe081e9fa6 <<< 1024 ||| 0x8525d6698314ed5644647e9a6aea5ea675b0c03a1e2d03603aaf285447645e2343bd92c295f7c4879030586ca8b3881a5d900141995cd8f571b6ca69c058bd9a5c4e4cdeef320389f7ae4e50aa11969736c24a83a4e0040ee21d320ba43ebd3a60ac78f492494a38828334d1a39021772ba25e71a308f58441ec2c5898909c40) <<< 1024 ||| 0xab67069b7e8daedddc101b53217775ac52c81df6c20aa816a5f0057f1671b27fbf25ba4f124748d5922d862f398b4cd81f0215253d1a16843d4dc44aac417fc69037c4b890a176fda33cfb8e6d318b678b793ae4df83ba63b5674bc053427daee00f81c28622884223c61f0b9feb0ad4d7a0a444b6265ff66bfc30805cb2de25) <<< 2048 ||| (0xf4d76eea1fe160cc85f4a06e49c053f3aca49e490a457bfdab57334fc52492fca2a95416cbca95af5dd6b5feae4987f2ae760cb111a3468908bd6d1f04c380e587a762401e36c79f365c3050d7ba624402d50f5606a2c50b96dc6adb71282cb213704a86608d3c4a6f10b7498f776e1f2036f47b35c56e5e341958f45831c6d4 <<< 1024 ||| 0x992c121bfd7b808bc2bfa80382c30cb1ad81e7eb3819d02fc5e2a95caa6c134adcf1281f634951c5a03c238d2cc2def1a2f05bb73384f25f5182ee8216aa8e99d5f7bdc5fffbb83a6a5d592a3007daf12e8cec2dee378cd8450c3879021f28d7d2bf85ee30151d47bd5d69ec34c105b009d803f11ad9ac9e47d888a751f6c209)) <<< 4096 ||| ((0x174f9967a3c466ff11c5484b524d8c3ac7ed245b047955db62fa01d1175f6bf5dfc3cc19fe9c4f93f132e3a16a077260b40ab9f7c789f2aa47ef266cb89b3aba9f06413f9ae54ec0aad0a4fab5ee883c1277600085dcb771efdb8d470cca91cd20b41f46d5cb360054909426360727a88c304091cc98672ac83c98cae8f98401 <<< 1024 ||| 0xf8f819294966eb568dca8cdb45712b23c23dcee4c4e16425513242e76ba84995a0a3aa47f67803b81c347db61ba75e3c60b9b6f35122040272a5c742b53ba8033a0a8aefa9db12e5967ecf07d49430bec80d2a3f290faea3a6eb717147861d2290d4b8a42cd9afab8a77aebfaa603c440c4cfac00dfaf86503fefeaef5512e13) <<< 2048 ||| (0x9be4895cd2676583e97dfe35b4f711e11de6d3654c0a46dc4cd0b4667498159a27cda2800ffee22ea62bcb0135e21875e7f5a33c9c61c59b7b556f229f728b7ff5696cc4bbf60a3896de56a7a57acd45a60c99a057c66c634589e6c17f6019845b1fe06b81562db2f6c47b90731937066ca56b7ff394bb0d3c7b3d0fa9c4731b <<< 1024 ||| 0xf0141a844c7312ef3c5b23b74ceaee377e0e52f2caa0aad04c9c25ff7fc7640ef180250ffe9af9ea7e8de984d2f84e2b25e6cb256a8dc426f5e7281336a2f26e688087401a6f5bdc919cf9bb663acb1f87f0d9f0442aff20ef24e391f454f3ec3a7cefc4651a6436370052ecdd2be9d202841ca9aa38c7f5865661612e27206e)))) (((((0x1d51dd76c6908be7681a87f55d3de09184fce4d0d01fcac6321508aea313f6e91445794c5ea1d24d1 <<< 1024 ||| 0x386e8a108203dec3d610dabe0c24731500b4539075be3fc35e83919b0e411c975b5e1e4497e1c33ebd1e4af5967cab4fa1c47269340e99c125251f12eda94c4db4df2141403e4a52fad5ceba73bd64bcf4cd0986d56bac271fc0007d80be0bbf9d0005200a9c8ee5b67dd04403911ba0dee7216c7280231781c76c57f5f448d9) <<< 1024 ||| 0x34349db8794704ceb81475fddcec29651df2a2a705b9b88fe882a9a15aaefda85755eeff52e73cdae2b7a20d4aefd579a0c0ce0e3c21f720128950704a6483cd571c45c63a0ba62c137ef052f9f3d861ab73bef05e45a37b64f4aa728a3c7abcfed89b87bfd0e06693799bfaa5098a1c27d1bb11800e84ea207606f34e543c4c) <<< 2048 ||| (0x269a59cefb539ca3790b84e1eb904e8cb6678062e18379ae6dbcbbd31ed1c5d3152b4f139ad63d7499d21a63e4773e7f506fdb52653f546ce6f398ba74fcb5046b00c6b0e227f8486de357081f3b2c847eb1cceadc3016cd24bed814354fcc6e30233657a566e3c0977e35c5062c19252d9209485ce8e5e61f83eb9e739df73a <<< 1024 ||| 0xb291696eb7730d014d71fcc78364ba78d5d73faa0a12750faeab98fecb4d3415de4ed6693b6c98d181c35b43fcc636566f0f304a7502b3b28be924dcabaffeb3a489bde6e4e668753d7f901d7931ecd430121df78f696de423b084a7d65189b5159af3b7451311ea6f833d31c5eca8bd5cd8f75df9f790243b9bc9877e68dd6e)) <<< 5120 ||| (((0xcc933c0af487dfa5319390debfa9d20f08e0c972753b8b9ffb2fa0546f09d2b6d5f9958f6180f853eccc81f0536d9fda8711881e20a0c78bc53c8dab0735eb5b32865ea1fce5662bf9f68b512109fc0b9071ef258159fc616143bb818f6f0d5e4c435052b8ce8aa3a231151cc04d002f1cac90fdabc664ae3da855d4ad8145c3 <<< 1024 ||| 0x3d608fca2813cdcf26efc015fd1f6ccbb2eab71f6bb1bccf4c8d2bec83c441ffa1a073be98f250388a97be5ff140ccb970ef71644702f7c45d5cf17aca58869abfec2046cdaf46bf1d0d72c7390c87362df73214e779b17c30938b4e050a9c6b68f68972bd509af6626227e9933b812869176322bc705cd8d3598b98e5ae60d2) <<< 1024 ||| 0x3d904720d3edfc5d25cc27a75c260319d59a9614eff8cb1431f69ac9d54f41f965097ad88f405b556a6b6f1a399850f43319dfb5ec70b4ca94e85cb8c3c534ff1dc67c9c80cc2c3abc60d5f8e99afca0061543d58a13db4a2f602249e1d0fdcb30f7a3d76ff7b642ba6fd744c57c2dd6ec94882fb958f5683bc497eb2cf2a5e1) <<< 2048 ||| (0xda03400044161fd4b57fd37c5d6d81a69a045179fa735542dde92a5851799c25932b899aef353b6c4410b1ff2a53a2a10c6a7a61775a379d592332158d24cbb0229cfd7d0a73590026538dab5f4193948017f308a45ae160d9dafa964a811160535dc209e7008d33457b7ad101a8c6e1b8c89ae0ac2ab9685c7a032b6a6d9d56 <<< 1024 ||| 0x556ea234565111f1e3a123ce757ef2cbb6a308fff21ae1c44d0a08beb29c5c3cb2c16ce6ffddd6cce2985d47e02aa1c90362d0246c524b3e4dc4a22264f90fe32303ad03e8968b5340c73846ac5e9f264a4a2e33a2011457a9c18586849fc69b2d3dc9fecd031342bb8c7e103edd4db67fab83138b6448bf8893d203fbe79367))) <<< 9216 ||| ((((0xa5a913542399bb8e2952d1856fa0a8a87111e70d266b69f7c5da3c56730e2cd96c68dba05eb10abd786030e030c705825236cc315e6ed642d054818e42c7e585b8960dcaf19c225bc5ed59e9536a493957d6501e7b5d488ffff1bda0487885eb6a1711d4c5dbdfeaa675fd68b5e8a362f03530cad2a310cac9e051705cad5adc <<< 1024 ||| 0x5d0f43bf5357ae79bd7ea5dc87b056a25683306766423ede2c8d2f470cfaaa86ea6a3a949550864fe83cbe99b1ffa921047cb42287c181df907f02682d830900078caee8b05e2d9666a8ac255f51e19107d8bab53168ab74100015ceb18179dfb837d7cb64a726af71de45a1cd04076323912aaa8de0d7e27d76f24870e933ba) <<< 1024 ||| 0xf07934002659f19b1c50f4da93b2c26897c93ff0c3ea7fd363fff4d28e66b6c0f1d5dc7d0ba64e9112919234e1d7e9241810e94ebc5aecce483f79c16442c272566c2334f1a887319a5bc7eaa9208062d05d9c91a4e5ace7462d6ad7e752c06b18b7ec7d486e6e6a239c15ac1b9e35ac20fc4c1487e2d297e67cbe2cc359b849) <<< 2048 ||| (0xfe2a2272c8c1fe55c73561890b3496dfa9bded34c1471c224bcc8ee34d84afad8efe5eac75e46ae0a1aa540f57faeb55ee14fc003757d8358ab23e211f4f8a1b81ea60dc94202bb59232d7c9ab2d05c5e12d10d8761a1b361dd94072ad1f31666dc8db648543e64dd2fa538ea5f4d877f6d4b3f2e12d0b3d4fb64868e3aa3f50 <<< 1024 ||| 0x409d46cea7ed5f83a225886fac570334539bc0294b3ff85afb1a0ccbcd143cc2e2fc1d3718b92b5e4c486c23b51a0f837416a8cd39b69873cc42995cdab6d82969c601f84ccba4a8793ad51841a4d348dc994449832b42d8634b1d2a80efd37621ceee43d4bf7b5d0542c51a9729e1cdbf149f513a29ac7f4822b901bbc156af)) <<< 4096 ||| ((0x4aedacf57bda6c12152f7942d818c37140668ab1e8d05a04d3da79ceca72504562a8c4e63c137276f7eb1a5c71c17abdee1b0b9c7030264b4101778f64876119a87cac9708d65cdf1c28c1705df0eaba7baa04a4f86deeb17654f36314160aac81f41d646d67d90f381b8bfbe1915f04bcd8f7c8ac3511d4d15dc70675149aab <<< 1024 ||| 0x4d75c3224f9ddb1c5d067ebb32a4a61f97c8bf0ffdfeba5764b4e6c1e4631c7e934abae83b47e92aeeaad71c78d10ad88b93f953bd47843d62fc8d69813b52c39d303326a3f46b5f9571b55692e100b8a2fe86b9187ae006cfdfb5715b10fa87c80ed0f433aa6aa5b76627d732d16b2c08abc63d224ea086d0662f105a995680) <<< 2048 ||| (0x1fc8588b45dfa1af7c6450aede8372dab2d71a835ed3a4cc87ef35230256ec803960f67b399395b3af5b48f87f913018c15b142971919ff5c3b8793b446e4df6b1e1b6191d961e306b4d8e2673b126cbf1de8a8de2b7b485a9ce1e0181d9496b69fda12f111a096b196f220d1b7900141676a9299c98fbbb30dcfecd0597be38 <<< 1024 ||| 0x5cf06949ed45f3835f7ccea9960852d8b7b3cd37e0879376b4354b2be516a960262a44d62d16d5b97834fac7bb2bbe9d1f4273d7d172cf3bd96f6b7ac75bbfc7f17c2e34e5499a1545df70a12421a29f9bf21e459defcbbae4e3b1f113a98f4fe989fe9876c7ee3dad59d776ac405731973bec9dc2006a711e843d89013409df))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f225077 := bigFactor 225077 v225077 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def v328037 := unpack 328037 (((((0xb2aa01ea2480a0cd9600f4a1fd635248ca9a97c7af2408c1d28b316b7a9ef9e80e4e9c8b99dfa45b6af5014123bfb5ec77f2e848a2719da9a8284b1d1806528d703ec41b5aa76f1f74720895cd0cb394b99d1dae66fb398093 <<< 1024 ||| 0x4482abb66de749dffa71a3282a3e80c5643e3f48fb95b97ea67dd90be84b191a015062c2fa739b36603dfcb043bb0e885e13cb369cd233a2a2bfe690aefa5ce3973e6b568e2a36e5a58839ea844fbdbd4d937b761593a3a17902e649fb81aff933d7f3a861512c8bc1b8b5d90492436c16b8a62ad21420e0fa152358ce172745) <<< 2048 ||| (0xacf77054e4fcdae8127a6024eb6be4e0e07f08c44e25dccc1813744b3bcc034ec0b3c6fe9691de4f6b9231d9a6ebcb019d4a936a942a291489d552381c0ed3633a4c3b36c6b84d0a9daf575ab68b47e106187e56f96293d6cf3fba61a4971b07ce24b17dcdb11a5f0cd2e37da420c20c66d88b1a68bab423a707c92fdfd5aa45 <<< 1024 ||| 0xcbb05df90d1f108f99e14c2fc209e94ede714c18879c23fea0b5b7a80fd083e930c41a4ad359a5d6456f5f91b1a37af4f6e019f9476c9bb2f4e692d65b2582a8ff37adc0b95f60223fadecffde2b5c27f14893bfaf7766321f5e4a25cd7b75926d64722c3e0578c0faa22f1bce8ae22aad0e28587a03c1cf841a1d81b041de68)) <<< 3072 ||| ((0x4dc41e83bd9a3e3a5f70a004505c612345a606a35e5c52e0ef7b021faeb8167cee2a7f8b2f967c478c0ae9b9ea6a32821d2bc579264a0f48529c78c3a4c6d732d52d0d4759e90755c3da933eab536923f89049fca73a115d1285896492be9f6ccd945a132518784f0712bc543d8e0a6f13480cbf7e97819da6807e3b0302b445 <<< 1024 ||| 0x3f122bccce351f73f44c9be253748616aeee27aa117d676ae95c23baa0f550d0fb685b63d0be6a07a612fd83ff8ab9e215f5bc24317d2216a60d3e896e24f65fdd079b4a06102246bb041ef5c885efe12fbb275ab7d5d0a1abc73d73d3000905582a870c2886642898bfd4883983df6046c79cfcc57e411b22294f2dd2eedc56) <<< 1024 ||| 0x60b02c848ca301866ee187e121e5e6fbb9366f2c41f98a0703a0a509d1b4deda48c95e800b2bd44d8d0eb85584648f4c781e465459477960e835f9a428b42e9ba7c9b77eb4f82ef2561a59b209f0e94d301363283739a4fcd28f346a461dab66aabbc87930acc9ddadad50bc21153919f2c32dd02f4b39199f3061e547a37d10)) <<< 7168 ||| (((0xf327ca264464506bf7b394553f4b2181e3eb51ea6d474253a2b9c2111d44e0867d2cffa94ba8ca5cea5089ec5dafaeb17a12110b8052a5fce3771262dca587420a379aff5efcb1ea4932035560c0218a637a65123829bf3cdd5cfcceb925d7645b964ce41a0c93d3ffbd0fc26a1d7ce65140ecf50798f0e8b368727911671bf8 <<< 1024 ||| 0x65772a5dd4e2a36242afdd011d47673502ff24fefc7957f0ced138c6aa379ab41cf98deca8f89befc08793f689fc2bc5cc77ff641ad7ffea94795a7c810815836fb627d5c5b2776c6a7bc037479417d7b3cbefa049fc7550c4a24e6e6e704776076f641f73628f803cca4221e961645404d39afd554468fcb00e8cd43d9b8814) <<< 2048 ||| (0xd7f901749e45935c5ebbb0bf61d3cb849f9e96aa099c587b667094aeeefcfcc210fc124c3d84d89fc35a4e0ccd77b1165bda3cb0186a4f55bd0a663867667ffe1274fa191fecdee59f1c9d2fa52e4eecf2705d10951fa2097998119461630e39c767a05b8b4686a05050bf09dea68075ac01a32e50974cb1d59733af52295c <<< 1024 ||| 0x9f0c0940b10de8c61092f6e65ec5714fbc54c8ebc024084781ab34e528b1ef4166fb3395313827bd133d30a266dc1a16c079ff01d203def0f6cb9d418db03e922026af6923c1dcb9af0d230b6f16225727ade23a7179e1a5793489883a20e37da0c6ea060eaa23ee93bbb7ccdfbdf23f8e8ec62248b29b5eb5647c96d12d2b92)) <<< 3072 ||| ((0x34111b30d8b07c8747efc7e5ae90abd9a4e747047996236f218ea89d717f027f062ae2ca473415b76987c3ed15f0e5b030ba2b56bc26440debd3cfd847da2a00af19f78d0bb0d704af5d1bc0d9e9a025d16ae4cb88a5274b5151e04e03e0366ca07613d862ca2ffe062f56c9fa542b40562affd927a72d752a8c3f570632cd5c <<< 1024 ||| 0x6a0aadfcdf7652cc8dce6037f4e084b638fa8ef03d383704f42f8e3b88f9b38405eb62401ac513696af4697deaf46920878996915baff56e0c325b7b2164d45e7894da26a513dad86c4e0786cb9e27e06ce93241a03ac7c7b8dd930353a7c747e983ded770b66a75fe2982057f95d34deb985705ecae3dcdb43ab1742d4b190) <<< 1024 ||| 0x236a3d6071ae70a8eeb3e0c99972e184f7da3150a55e5be5cbea91c2b31bc97f3897eb5ca3523600f55e0e3e3e81fa109a6cea7ce25d78e5bebe622430b8fc7c2065eb5a7dce1b413f825e46ae0f19ee5081c0a1005a09b140d431ee3812ce9c85cd60bf0bd54d122461a0d1c7f896995125dc40c2c42adb6e6baaad9a6db7b6))) <<< 13312 ||| ((((0x640cf5c3ee7fd877f820413b71113fda520e5bd6926e0598adb5e634ad21a063d7bdc6298631c89fb213940c9ff474571cbde8db0d450c2f96c8724e3405979880feccebd71f1c8865aef1ae492324b114e4284a6f2c43c2f200cdaa645c57d5f9f8a5d13341acb25de55b2a4e3312c4edba15ae2817136237caf30cda2e5b <<< 1024 ||| 0x8ee8bbfb7f32e2fbf0a3c7acd074ecb1c62ae4c70dec3a2cdac9a7534035854406525a2cafe01773514265279413d9c97154489dbda05c1565b848587ba0fbf44972157b3121b20a62a62798c28ba98112a56c3de854e179a5a14c0d56ddb4fde21a562110d2367d54cd4a6c0636169d015cd9737522611afec763ed885814ec) <<< 2048 ||| (0xb8e0c65bc063a32f30726d91439460609c118496876cf23ad4110971af66eaca70ba831efaca63a460042ca05daa49a0dcb51822952c7eda813ab29bb15c99350c037ece68da78f7b47e42859d225018a538fe18999e1b0e1da5f3fa109100e5190fc23c88c566eb8ee647c52730b8bff0ee580f3118037ad90dd948a69c9127 <<< 1024 ||| 0x2766d0aa0b3882b28e2cdbde656cee4f182664e9d6c2dafe27176aaef69260988178554bd0ef689392e428f324dd1507085d80c9e1d5e24b30c0e8241f5107167c6d7c0cdd02cacf55ec019f854e51c9552afad6a6e801be7e4001c24f5e958d55b540ad72b378a83fcff95935010b722a1646cdfe69460da8165653bc7ba81)) <<< 3072 ||| ((0x5bc9eab921f0abbf03698a8a0a6b0b976ebcb789e8287b895024794c800ec57ed986dcd64ba7a794cf1685ab838fa99d770439cf7a62d86385fe20e762ef2cc41cc6bb8523cc96b964885660799947557bf2016f54ff4d3fcb5c39858329e5b4cea8af58878768a41a53430af451c4f95505008a351ccb0763a004347f53edd5 <<< 1024 ||| 0x1a60877a1309e3e67690b66b8cc5e408e63f84f25a1db8706ad2dac6a53eccb5cedd756e12a41d621c12d60a99c2b054a0eaf243369528401c23224fd0e9de733961e5e16a2e5e2b7f4de234c78cc9a51173ded1f5528c801c9bde1793ce6a952f648e362bcc26751ed3a98473a3018140a28b958da0a0a49ed1c7fd7075efdf) <<< 1024 ||| 0x6520cf28986ada1cb8fa0cf178fe69085bd4c19e1fb962f4e2c8f05e039f5667c81adcc15a0dc8c010964af0b655e21f9c5312fa6a8a24e591ff318f476a3925a06b89b69a416ef836ed760c6624188ad6bc3208cfbe7ad3e6eec8cab81728f49e9510ed43526b067f6fa514fd605fc96a494bd3e2c637cdd398f10c603b562)) <<< 6144 ||| (((0x3902be2b9fcfcd2b406d9e04ddbcae938be0fd0d5d8c10955428ac141f8e374fa91d7c08195b24c3c56a6cd1d3d5c371b94dc2c999c50af7ccdb793152b5cbf3fdb1eb77cd04076dbb27df2429d9a734b609f709e62f875e37a857ee4451cedbb3cd8b683171921d6621c46b9a7922fe4a957272acee41efaaab3325ef3cfc1 <<< 1024 ||| 0x882321bd23389f8fb38ef446734762102c59ca7f6ee5f1647829c565ea1b45f0f89630a597f43bd6b265467505ee118b0b90646af8138071467aa214199a54c109a0c5d99158eb5b331e921e1759dc1c106e9bf6940638e7dec3c78163d65d6abb6ec820026b2afd73a140627bffee0e344a1f4fa27b33a3584f6dc83264852) <<< 1024 ||| 0x94a2a7a8fd58a369a043a4679a1689c49acf9c6676e9a2faeb4491dc32b1c4a99fb059dab233a92815c2e2b84890e9b148a113b96ac3bd43a5d7147a53f88f5883b277db5716a68a601484b728979b0f46f58b6a060ce36ff2a6b9b6074c52cf1b2ac4be4530b58dea1dbf367ae4ad322c8bc528094b253ec081fcb9e9b624b2) <<< 3072 ||| ((0xf93507b9d0b0ef55cae353ad21c2814dfd84476b31b3d33be09a2f7a066c4f29ee9750e7c46654455c13bb31cc7c66dca3f764a7f8625f2c0cdb021a382e95264d5d253378bbbb61cf31d262f906c86694f16c8c78cd853c903e830dd0025d0637354f613c19cdfcfa5620396a57a766a8a2bf5e3fc254a5607e178d23db5291 <<< 1024 ||| 0x8380df30a84816072b64d63ba319b7d3d2ab6807c6cb4a2d5941365bdca92ce60546ecca3a8200f7b55955a753a40e59e7ff35d75feabbd0f3999c28a7bbc3c15358a738ec22692c9b4aa02e24aa5161dc7df3a3fe39a7fc9f605433ecbf2138d01898b6ba7f54f49d20d7de330712f32590763adac685ee23505402a97eeac0) <<< 1024 ||| 0x6ba465f9817d256a96ad26e12f2d8a154e1a7b092adce6fb7d19998663d544c78df0a4487ad16424512ca54e5cc618a1e627637e072d27e1ef37bafcea8fbd51d6deae681f4b4ff4c39b61ecc2fae597e61e7dbae93a9629e42468d99ec2f5de7b5d288b36a8a56941da424eef852e6b1a9d6ef84460bc35a34820c622272cee)))) (((((0x9556db4d8df81a311e0372f9c8529b12c62a9dc961809346c068d26c3339026f8208050c5971554cb6b3c9fdde1bcca6fe56ab904a1b133f291c5861d9e8dc1e0187ff50e6215ed477526dacf104abe9d085fd28490449adf <<< 1024 ||| 0xd1c32995894b7e6049aa4e0036d04b3c74fbc4f61287f498a35fb9326790664b416d177b8d2e6e725a71dcf61304854719d708ab9d3d57b7eb61e9ea9a9ce5a7856d2d0095dbb5e19372b93584d44a59ad07bff5e4f609397112c164d17e8be6d8742f0ce87d84d4888ee1d3b9e2958c150b0acdf0e1327b7484414b712c732) <<< 2048 ||| (0x694efd24772546b2871f6c786187cbc8eb846f98542bc28ec5aef004855a22ea725c7c94b8844e7b56a4ed1450ccf4c0057f16045f68406d97998925f9087eeadcd8d4c2fabb2fbcafd05f79e0778cbc3f5f51871b35a33cc37a6773044ae7d5d5f0908a56356be24354003c21578c16487b56db764a908bfc1e14d852d2d352 <<< 1024 ||| 0xa749425fe943210b1f64a90faa9ae35b9ba479b4eee6e0d48fe27fbeaee309822bca7c688841e75c76f29a95918ec68f63f045c5de3f8b25e0a811840ad618af56d61607c92873645cb43b34841de8d3d30dbfaacfa8e95c9cf293160cbb8ee4272c22c86a4b7720dd86e2cccae24fef45e863d5a152d1e126722bea7ce25fca)) <<< 3072 ||| ((0xa6d4b11311ccd9528e355bf9e5740cfc6a367b5bc71da2ca1c6261d8b34e14bcea14e544b716d3e871dfc572bd2fff8efc3773c966b082cc96e9b21b0f1f41f7a9d7ad86a5e06be9054d0e5a5129f5a8260e72e4436a6a1e3eb9dfa198a4816313229700cd80a3e061dde2de429dc54ff6e08625163f3eb8cdbfc43e11807ebc <<< 1024 ||| 0xf8be3c89eae665dfcf63b4d3b2baedfeb52719a438fe7ab59005d4099a356cc2748a491a4c39575ea4baba17bd3b0c08d5e74205ea963bcfef04cb332ab09cbf5ae71c4929217bdabc241e219e5bcacb0bc9fdc520360d2050dbfe14966efadde7e95d145e36c88fba85603d5d5abfa75793af956fd7348ca7bbcc9cf899c7e8) <<< 1024 ||| 0x26a54534dd1f5bc0c1bb8dfbc8abfdaa7e5d7f57c09377fedf74a2918b6c16c8de864c04510082312b42557790f08e75313cb48f5ec88e7bd0af4679139cfcd5b0c0dab360a0ea6fd35a61bfb288b7dc2be742ad696865cd8d4c8af16633721fd1fd85a106cbdf4492801121e6fadfa686ecdd7be30daea2790defcb3fceef0b)) <<< 7168 ||| (((0x307361f32930dd988dd500c9b49092f0e1133cf574b0691a346e02c33cfd24ec5aac408d0dd915ece77072a423de82db87da43453589a1d91ddaa19873d62714899ce689f14ba4fb744d6c700f9a9b670267065f8fd43f92284873d66708253b3174aa9d4a20c7ba5771a1d945a017f1f0a7170125a75c95c73cff35ca2c1edc <<< 1024 ||| 0x8ae3b0f6c3a4b0f127a260bf58710dcccf86694fd72417171da82d1569f74ca0e0c60769cad3fd619e69dc324b56221482a4060503706c94d1aad9cc9d1485757135b08ae5905d61cafa24c276f09e73a54d97859de505f0c9cd0e7bde0af83de3446f68bcfbb2b97056ecb6f14f8de42b0ffc6723c56935defa9b43efbd4831) <<< 2048 ||| (0xc1ab2c283b0d701559538f31bc9237c5ab3362ae9b78f68800ed51bab0622e26d0c03b6f2df86ffa29ea3c89ff826ffdd8d729e2553d1757d1134efd8bc02467e75e11954ee5416fbe939e0063d05ae18a466e02888a8bc25069e2c7980d07d57bfa07544eb15d835f95948ca7c8ff49b1638066b3cb63d6d828ba90997d152d <<< 1024 ||| 0xedf75b0c83025376ca57548c7e3f71c00b8af0b28380996cfbf68477790f04ed31fe441fdf5254f947cdd2b931e964b9fd8f88aa8d9a0050b71d268c95957db8cb4b37418c14a421c9c8d8d97bf739b2def83abe13e3ab22cebcc7728f915804cdc6c16f4ae9cd7a0693953f1e8a67d269ae0a9d69b61bfbf65960cee43501c0)) <<< 3072 ||| ((0xeac3f075f7327a34d1a1b4759dd8cf48206874710e5390efcc05b8159f050076d742bc53d2a171fc7711e4ae610bb71329f87739bd73ea9206dae7bf148be859701626f78b7b9e566c69a7b3359e1b6510883a7961211097803710c7b3474f5dbffcd3112863eb92fceb3e2e71b93814223140e9f195d96d1ad333555006bc5b <<< 1024 ||| 0x1208815d38e85086d3664c42978bc4c14ce31f6cb633ed86e384cc05a6bbd238b61bca2f3b8bc2f0e21a745c0932a5b6dc946b33ca9cd2736cd012665871b7c724370a3b8651b1563b97eaf91e163af204ad6132e6064e37a13d7baad3eb1ccc10dd17828cfd48f572b5f0cdf61487976fac8e29fd846580e0b479c46f516b88) <<< 1024 ||| 0x3e09acc51271164b00e404456a5273a307c89d525065ff3b383a9418e0b11dee1194d02b49406f6e9050ba8e4baeb5d31433e1da77bb3988ad4b8458c05ffc13c2a2a3388211d26ebd06622b758ccf6aced0f040a32d9609dca6d46c94135978676901ed40b96c919db115118a6a2037f4cc5cc5400115afa8008cb9988ba106))) <<< 13312 ||| ((((0x5172d982d6186436650ea996fcdf3e8b813358cad59e59e35c6eb963aff2938214148a5338e78d1ac20417098bec6945e129615f3047635f67b92a694ddda2db3d36b408264b8fc46230cfe4fb826e6dec458e5e2aa8c4267b91f448040ce5744d4ed4bf3cda8562c18a1009163f4181d7f8f23f46cf997b38b6ef9b2509656f <<< 1024 ||| 0xfe1843d9a341c28aba04ade83537d95f27f2a3aaaf11b42f97f629311c60a9624a777069bc2c260f73732e9a432c84ee9ce0e80975217be352ef4eec3d0b644172cb06535ccc5c594b3d536c630feaec2ddc4a72b71fef2ece2ba808d39eb8d359c54af398dbe84deae299bfb32a523889b9ad620bf80c302bcd7b8474f8513b) <<< 2048 ||| (0x566b72f00c60083fb42c4d158b1f96a6a88d685cf4e6a1d954a057aebf953c35d1ad3b85c002956978a2d4791919b8539079352ee1b55435c407b2658e2a9038b6610ac39b44092b967526f8fcc56c0740b8f3e345fc88aa6b99f8a5678abc8e10c3fb4b0ea90867f210282a3f4c9de59a14ab6f74863faf02ee87d6668aa674 <<< 1024 ||| 0x60f351fcc843fa54f7ff732b464990cd58cdf67b3771bf5739d90b1d6e715a76eb93c189e236e39eddfdd656060d34fce8fbe23726e8536a580d7e88765959844e7943e124aaf17ca2b0464083e5ec4ed58ac4bf4b64ed3354d8bea1726ff9a87ab583148786bf8a91540fd904c2f81fd757513af5506a68ce2e202f6e49b2b6)) <<< 3072 ||| ((0xe6f85a49ebb1011912ca1794268300532fb1e9db7e7cefd49668fbc73898fb81bd7373c222bfabb4c94d023c3b7b611407352c1b0edcc4049b77cefe85c9996339a4b532182fe85c94556ed3e0cbb36645f6391b4eb8a6e1f9b6f156fa0fcfe454345c91c9739bee3851dd0c1222046a4295fe919277b48a294a28f9469278b6 <<< 1024 ||| 0xb28fa162917691b12d0b43f05c9c6f00b5e80e7a300f7f79210cfdc465443867eb82752605ae9eb6532573b93fc50aa5af0684e255251bbd1ed5203825cefa2e83264cc523a0ee56e7960587afa988dd8ec767314ac7659399af094b5896eb01a26ecdbfd5b23a1e5d2416f0a1e82b5170541c0f1dd337a691b5acdc9fd9c93) <<< 1024 ||| 0xbb10e15b37d9bb2b02aef66c39b1f4bc9092842a7d2f2c205aa0230deccf80c5e4bd854600bc425b971c5ca61eb4b2e0dca2521304e85a7922676c6b485f28b39dafaf8249e0ad9ee4efc48c74a0d4497be078c438122fe1dce66cea448d1531462ee2fffbfad7854fab4356096421d67c4cf18f457888060ffebc494b540daf)) <<< 6144 ||| (((0x6d88a144016dfba7b27ea900321dc0bba47735964c88c0e21668499fd8414aad126edb3dea401f6229ec8d32bd28d41cea5053d1604457e1fdff4e0dc6ab134870a364175606ac0c0fe537d58255f16b91c97e33a5df3b0b6decd3b410ec0b47e7edf8978e986d0a4fbab69365d85e65a44c30601b4704adfa445b66ba50d7fd <<< 1024 ||| 0xb34d15782d5fd39fb6f5da8b888b4d1b0e84cbe01477bd72418842b60f4de6df0cbac1e9439554380fb41e10d95f5f132e6aaed34dacd710d71a4b25ce5be58006851da1a2c16c3b2358518fac08a6c1c82da4155c95a8427937f8c634440efdf1634fe1de13f3f8b169baf517d24bdfa8a574410ee6dc6698c4f02e64de72a) <<< 1024 ||| 0x45b02143a97f76607218e90d09b0559fdcc236abf8289b235aa2e9f3af12921c83635339e0f7a529cd2d12f9999131caa29735bbbc8d6c16df103769aef6ef983892a79ae5fff1617d1bc28c32af7c3b31bf87d4de98faf8235f0a45b9124758754436b1d09bfefb8b47b586c9d0852ad0b039c1dfab497de956f93172c586ba) <<< 3072 ||| ((0x910221c7ebdf58a20c3e4c9e73688bd0bed15c97ac7897f0650d9c5b5e4ec042e3da96f0621e1bc5b1a3497ff714bb64c311423e525cc1f94808346caa81b5fe7327038bc175aa2b698b66d8b1404d3a19112fb918ce6b0a924a8edc66124fb67e53dc229c0693fdd71e3afe1061df6304966ab9f0bffee5887f53799436d6d7 <<< 1024 ||| 0xd577090915d1a581dcab7685cb2a99da37b1fbe30d0ccfaf6a194b25c503eeb271080d0fd119b004ba68c9a74f45d1daaca9913ce8573d76f1b89ef97b5cf5b0cbb15f28367de384a66b6738c1ff052007712e9f97d58295ee8966211fee0109cc98613e9ae91f423376bbedda6e7122f6332c04b84842fa59b45cff4d6d34f9) <<< 1024 ||| 0xfce03eff157927e0d886b6bdea760fcf75c39f0bdcfc1b1cbbbf13df7239521b10c7577ce1303c6dfd205f9eb8f2269eafc3054c536767c871a0c8bc1b1b91d7ac4855bbeea3bfd27f8f3015ef6fa2c44573a72bf8e9a824676815a79a8812d674bf3c4879fe77670bb8e347e9509fbf098854f5a3402c451240efe120130b1f))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f328037 := bigFactor 328037 v328037 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def v360293 := unpack 360293 (((((0xb2e000ca0ea98048f614b4b369e27082473f0b4287732a91c4a93e0daf5a71633e6a9a848b4e8fb282 <<< 1024 ||| 0x46517de98e29c57cbba2fce27573eaea435b45665a1d23dc7ac0ea7a449d4e27ee32bb6d6dd3048c1bddc8e21ef0a3b56405618d9b844441ee5e02a8e9af45a1145496620f75eadbb70af22371f7fa78894960f29b3e0dbfda2d60f41d6eaeb16e117a182e99b824169bd203a09590b6de5b2d584d628376aae788a2d688efa2) <<< 2048 ||| (0x45bae792b3a493b5b8e0f2a9e3ed032125dd1990e4d8fdbdad04707a82db00cb2f98f78cf7cb9a6821a50565f2570558e434b32b8099021c092549886be730aa02dc53059ad45b7f9ec3a0d9a1e68083a53366dd630099c8b3217fb1461e7b66ffc636d8da1498575bcf3850ed0f4d9b1498a3088419cf4f8e4f0d5736a71c81 <<< 1024 ||| 0xbac97e6c1a1b58479c8d31afa0cc3bc6349527784a436a78d7742cbcfc48f21a679a878d679e9bc4cb9f2f958e26af0584031f7513b3e5b1881f0e5dea9088bd706d70cb18d23f9c84ceb081e344b1b8951f0a74065d04140e04d88855781563e7c83fe5ff5c7a8a6f9c1973dcf3e5862373d712853b1bcb2932bff01a79ef6d)) <<< 4096 ||| ((0xb46383ad27d340755b9f9b6e2b7fce693a21c09f1d06f8f1b7e679ec49102cca08ea1168bffebcf63367453ea6317f3b71b6f7c13bd1f99dd53dc33500d04a15289641b209aeec6bb96a4abbe06caa39f95259921e3ab08eadc077859a60b479bc484ff277ff66549ed4d1867c15eb2565ec03e41e5a7e68cc6f3b9da1545410 <<< 1024 ||| 0xe53f1a869e8e4eabd1e6ae836924e0c80f2d211d1a68c1d4347365e736efee630e8cf7ce7d62c614cd0331d8b5b36dce5e04a3badba95b921c67891e9a161cde0ac65ba1109773c2cbb913820f156846016e8675fb1cff19b236200a039fc3a280c7687a28b906d279f23b98ca266d10a6a3478d3d058cfc18a7a2f2cc1d659b) <<< 2048 ||| (0xb017ea771fd24a29ae8fed6143165d98721a6d8e7b52273c877ead9ccb92ed8303915b38470330a6626e4198eefb47682e8a67818f630049e4ef22fca50f46234b64dbeaffa0f943ccd96b27b2db7ce864e078c9890d400547869fc4a7a33430490c30149d16073bae1f9a3d7a0792596aa7fb75bcf3a85d4094f88a82640bb3 <<< 1024 ||| 0x4ca3ce8965a0392bde3e5ec9f0dd63a4d2d57564a1a077189e31d01c7f29e121bc6b7608bc4b6c4052202cd78b6da1885ff1c221a1874f86d132b3e38472e86af871d029b2770f33f0a25cfe0374d63b31c81209c2918b54e65789a0f449bb9a1a8a4c6faa6b14c998ba4c753dc66e0d3c9a4f3d0ff2edd09623c93411b226e1))) <<< 7168 ||| (((0x67275818a532c77ce95448451790d1d42610cb12a3351861b432193949e69c31b757a9bec09deec0254ebe8d0050a746aaa319deefc0d5d79b8e042d3c535cfa9149aa860e30ba98637b3707bf96b294e3f8cc69b718b9b8a9dc44694278d3fa17c412f7123fadec501c9f33d4e649423c486ccef8157db97dfd3c3e44d8e078 <<< 1024 ||| 0x3adc3047648fc361fd686f7fbcfc911645f51afda34a29659eb52061d012c2ac36c30a3f32ea32ea78676d4a5be9b9d126bb2d233df78ad6b5f239f4af718e86f647b41ce8784f832b26fa51e3f91b91c414ab0683101a7f6c063e7c03cf37c3e8bd16049e7b3ac6eeaad5e6b990efc3517b4e4c37ee58fd783172322fb0dbd5) <<< 2048 ||| (0xf577bc0f00966f274cc32527686107184d8a5369cbe409766a5bb98309d39e37696e7d5794705c19cccabaaf2bc35bcae78bd6cb2224cc687b267000fa8a34da8ad1e49a058491d41e168a72804f65b9cb7bfba9e117f74051ae321cda6ef177ce4e64cee21e559287a88d736cf75f5c3c93ec440fe47fe1b10ce44625264266 <<< 1024 ||| 0x40b8fc649a8254b10c22912ec902f77880fcc5db41f5a2d8aaddf49226be6b4064d4882b153f74f6cbf4e4c4441f459ba5621dae340574ae1527d9e7c523ffd5d0920e38754f23c811ec77d36c19520a770212e015b9926cbeca237616d0d860aa67232d63581f53a9e919d0f7853b20a31523595895847c5f5e8c04393729a9)) <<< 3072 ||| ((0x86e5cb8bb88a2c3d8e9d3015cb31f5c376aa607504a0a2bafc205d27f2047fe9a50cefbf09be772227e189febb1b67c6f410ca86d468b0fef469a1b68df5bf652b872d1b519639b5875f70a13bb111a816d9e76ea99666fe12ff3f71f21e3844216cc8f2fda3130c3c74c7ea91a3c5699739648f9774324d1fda2d47747e17ee <<< 1024 ||| 0x840671c4092937defcfffbe44c5472ecfe9648caf2682a756942e1f9a43356ca63612767c9a95a00ea5f891bec6a973f384472853ff9d3a2a1df852a64a6fd569d2ab89e44a6f488b3131111acfa06b5bcd8871353e3c5c4616ece90a3863a32c6efa3b522683730f5d54588997aeaa2e3b77402de914e68988ed38b734d11d) <<< 1024 ||| 0x52e10f0526b430f8f40df3201e28233db9bc55b749216f70b5ef6bafc6413c77642c085cc043e95327f305634660e8474b6e2816beddd52822e46eb30bb9dc2f7ad6fb9718ed44f17a8ca685c501bd1041966a8aecd86bc1c232a1f1a80f74b86835b59836d001e37ec6c62999da2f10f24b31e0415eafec767d10afb9d81584))) <<< 15360 ||| ((((0xe781df7e23084609aff51833832b9e6cfdb8451d986ff9f4e57bd7eaebec6b3e4904ced28c6cddabd1d288e012d21118a04127bcb27d62e83066692239c35563592ee4cd0cd248b0dd231cf843ff1b5000330d7f59e815feef01c0fbcd2d0d1de2ce71d9c99dcb4f04825ac8379e3ffbd75781ed1b2c5e421e39ff7d41709106 <<< 1024 ||| 0x44bec2ee299ead610900193f8bbef6fc749ccd711a0cc8734250c18d696e0b74b0d8948a62b32aa237ffa728940ccd0143626194a878c4b7820b313c0267e66622d74304d9fac041526c40447dd99d59770fd0c39c645b764a560277e24933db53c40107b7d756cfe1236848df4f26779f607d7ba0b2654ac58b372426604a33) <<< 2048 ||| (0x3e0e6a70eeea9aa88598cb43cac5faf28cb9e096e48502e337151b4e99b4cd7440bc997352ee60d9fde5026fee250a359fde805be8a8291864a67851435295075ee00d13d8f390ff8eb45d37278b53aa4c21ad24b4622321c3a6e65f14b89d0ccef27ab6041f083480834319793106d71efa2a505ef4611ea0d4b0694a7e2ad5 <<< 1024 ||| 0xe4b79e93bb0b4a464f340851a567b8e60a2a148d49e3bda4835c2fa2bb4a1782e60400cc98ea406b182f718928ca8b9fd098a86b85425075e9bbc36da0c18f911783e8ce7f1098b14c2083807449e796153f47f188e337fe030e5810f188c5425e182ac54983caade54c086dfa275fee215de1d594e7d8fcb6890776421ad0e)) <<< 4096 ||| ((0xa0f6084c47cf3ce35bd04f46f3a4c72cf034af8b1c9480cf50393eb3d807a85015dd081b156d5efc272a953eec434781cbdc3a14908af9713fc414dc0b8fe47c3b06aa8738b041450f5e8c06b4f2f1f564a76842bfa8c5a7f3defd57cd2a20a5ed46dc5636281837db983515e0e9bdc76f5ed502ac23e2639e6568bf5763265d <<< 1024 ||| 0x80cbf0848b89dc8e461a2280407641af9c4e801e2a67d7dd08ae498a22601347521abe5bd78c564d151493fecbba61f4e603a3974a1ac49fda548b21cee9f59f65223920b1b45bcebc7512a88bffa0243ea5ba6e90cef0caf7ca816bb07e4f0492418dfa5eb3cc8ef0cccb50ed2cdcb078b3102f258d927aca3db3a096e551e5) <<< 2048 ||| (0x582123356bae47a5b2b6511c0299bf1b3b9cea4b46515203b5966651491154058c034fd4cccce4aed510f9bd8929750c0ee98905c0bef841c7c7b60aad2f6c25ef48661135ac3d40507023cadf02a455a6a9ec3a3642aef818704c989dfff6ff8d6ae600c67a7931c7f9d535aed7cfc5bec2f656e20989ee520eb338999dff14 <<< 1024 ||| 0x1dc6d4ca28e90da61733a3333d1584bd4b7aaa669f6659d0593eb6834549968db54366d18a5e8fd5523e6cc4210c4dab93a38b98693ce94bf279c2b54090751ca1e1d691882da5c1e26d1783108db4c6717096a84009e1a40e944f887f5c7b83261eee2ab17d287d743ae198acdabac915ba9a7ddd7fe9a4e37e361e055f7e60))) <<< 7168 ||| (((0x8b63d25ca19408d726bb818a62be4a1c96bcbadb085e9e385f76ddb4d7ba4461bda65ab0ffa47fd8ac4095731acd5c47162094d0e1c802aab1ca7b08f8a48fae520f7f4336619e1c46fbeb0c251ed01445410b40dd0a14e79c58640c7435989f5f43c1579b6006a6b305d99daa9979a1d166394ef6e57ffa23ef1f3183960abc <<< 1024 ||| 0xe9a884d03b49f6e2d6a7240679951d78c13c998faf49b325c5ffb3cff49d99a4ae67cc02aa62abe4abd112a3296b3039abff5685d28bc238abe672c8b53553ad5984d20ae48a31efe902fa56ad40350f91215213c9e46d6671eeaf7bc41556aacb100469aff199be84c993cb5563a45103a3e779a0dfca7d6dbfa3d7f180a944) <<< 2048 ||| (0x69840ccaa3c2051059ae5645a3818eae2d4aa86683743c3fd5dfcc1163986b428ca57888e5457147cd3c34c0ba8adba69b0879a497b13deebb0c58ee044ca1797e6d84c75ac7f4d84a0a122ae0157b4790b6e1cee114205fb142a61a12f0c56f4af7e444756ab66afb43d0ece3af26a2a4276df26532a17200a0030f08da2e38 <<< 1024 ||| 0x3a29fb8eba755f7ff1db996fdcc01c0c3c3656bc98a116e9be747c86dbe8fe34069267a9ac54a4db47b04689d45ee583df2b12506202b73ef7afc03875c7831ec89dec0ea994a6ebe5c4b40cef0dba453de062b483bc6f5c04a2b21b46cb66c91de1853865da25f964b2052d7d44a7397ddc5b23f93013bb9a51b4d6a6f71113)) <<< 3072 ||| ((0x90a3e8bfe86608a24c6b6498c6634ae8bb0dcd34f2b6fd1708f706d25ee8b75037f6162a633eb7539adc63444d621b4e4827ec854c94482f15e784288903cbd1f34d97559fbf04f7362eb3776222da00e18279bda1c621181885765544a9673635d7ee6682377f25ed8fd585a519341b3d51b333dc46d57740d53105bac08690 <<< 1024 ||| 0x2bb81411abcc14c28c58c78a4665d1b64befd6b8c97587176413a4f4cb7f4c594d7d4e43bd8ed3fcebb8560af1352993ca4d6bb24429ef36f24f89160f39d45bfb1ae6e02779686a64693b72dbf6155d771b2f27a860869ab79daa7dab4db55f73492d3226e79c83f82ae422a68c2acbaf8d101fa883f7d9995ff22aa7848257) <<< 1024 ||| 0xdb5e89112aa354c6926727550f5cca0dd0f8aafec7289a21cd9aa37a0629e71ee9746508f3fc7bb632a9eabd4f6752ecf76f27e3adc7bea4831b029d72c8fe40bae9c21a39c61d2cd9eae2a9d8a42c74f378dc48d36f673d1d8a7ccf9efc2dd73a19f38016c7cca22d6e462edcf0e253a687260b44a896c5a35010096e0228ee)))) (((((0x971bff4e68f356474ca17194a67e4b16982292b9516ba94d9ca840a9b693680f0a5a736c068451487 <<< 1024 ||| 0x5380854184bdd83497142ad296008eb2b3f5566f41fa3276e4143aa4683fa021a45c186a4559b53cb090a426d85135bf42519d1995c4303e937a34509f41b269dc37808628739bbb12cc7d76da86034ed726ba6fa0ff81e6e0fdef5e7a54f93dbcee28d156506d558ff5ebbd6c896cf25554154f02f6b4e27a9e4f1bebe85b33) <<< 2048 ||| (0x5bf5a274151745f483674b7844dab08356ad1b4b58084e7f446cf207d853a994f99f4d8d2d9ecba527344fb186c5c9f0b0bcec04e838aa366d9e041475f7126c3ea7c72cf88567d08269d087ca8759bbea1a2c13d02091912b37cf5c5d495c45048e70141dfc431ec7347c3dfc2c4e71fc1733ac636e919cbf0bb009c6c9b242 <<< 1024 ||| 0x20ed9a7dfca9ca71a5fa2e19d6583902e4f70bff642be9f8ec6409922c9447fc5f26ae0ac09ff207fe100d59ca77de3df870780d2c36eb87dca5409626e7009d1947e0c0507a50caac240ed4b02a9e9be97d4644b1ee888366d30501c4395ec9a0aaf447d27e732addbdba4f3af3fffe3db007b2d5713702c8b12c07aceed77b)) <<< 4096 ||| ((0xa35ef8a1c0c348df06ca53923b2086b3052e056becb652d13f3514c81a920fa028ac1d999c103561b1a3e3ccbf86dd6caf6794ec9ae6ccbdefc6943899a2460bbde917e232e57ca6bf641beb5250138ef954574b892e6bf0aa94370ab47460e260de86d916f41a040aabdb80751884fc7225dff98df5b0d9183466f80efa83bd <<< 1024 ||| 0x9a88fe0caae37afffbf56c77f730a130a7bf44c701d5dbcfc6c49216ad1f49ca98f2ac2a430af6f31c1e242c2e10c1dc0287d823ccd95d2c82d2f22e336474cd0206ffb7a6303777d52b0ba6513e3a0f5fe5372aa2ec2eb55709d254587e31688cfda25b957a78cd1a78244e80794dcc4c7a33ffc960719c23afe1d82ef1a2e7) <<< 2048 ||| (0x781e15839f3baff87a419f2eeb20dc96c473e34927bb4c38dd5e92293bb2f40d426ef209af86cdfab3ecdc152b1c7d92f79b6f2bc4a19f8bb258237df862b888a6b46c7c2abfd19cc106db212ebc4d2173ef4dccc18933e1139cec3dc3f10367d9b76edb3f4142ba8f3446d55cd8db07255bc20e4a7bc37e77f94db9883e22d3 <<< 1024 ||| 0xd017c8ad075a8fdaca33f547ec6c8a40e272ae8200d13153d5d52e3d4c19d25532b95c27647fe725b4577353da6e35baa9ff97fe0af76554579d364e98ed57fabe940541452eacd319aef75ab3daad84021bfbd829060f7edf909373938e760125a36f32aaad24bb9a0ef00f8b1b5ff3078b5acb6bac1b5f69595d859485fcbf))) <<< 7168 ||| (((0x67ca6e0a9a62fb1180061cc81abf8892165bc0b7b512e4efa80f95803fcd34f12a96614fe5acd98d38cc56e1a8216ff8fee4a1cf8b60611a8341c59ea0791378d75f45787ebb9d59f6010cd1db4f889593d4bc8dc5f3c7bed498aa4f89f511006abfb35657101945938877b91ddaa31c23fdd2b13ca069e13478b11a0797e458 <<< 1024 ||| 0x60e8c3ce2957549d7231e74650ad8217ef0020966fb5fb071d7923b5d62d969e4e06d9b7484a9df934d107056814a78fc1cd36c96f3961d0ca4c9c0c9e62fc65300ac5550b00bc81f45bd804cfdd056cd2fda2992822c68959fa339eebb5f4d1e4eb8873b59550dae75520968fc77537b9658fa53d936ee05e4a5f0dfd0b5c2f) <<< 2048 ||| (0x3fecc24d1f1aedf1056ca0a4cf2e8e947a1e5bcf62d88f575d7cbcc1c3f869b3495a866f342d325c12b50ff47c80128d3e5273eeef2ce22d20fd519ad526242361002abbde7919526b68315bc2972bb7d95d6b516f385ce2c155d98b05b31f60e84e006112f7886527917913f670fee384f0516398bc7462d0c94c62495905e8 <<< 1024 ||| 0x83395905051365867eddc2d93483cf7e881198d62d7da19caf198989f829b97b4e52bf881747e706979fa888b49a84e4607515a0d360be0b799f226ee02b4074ffa03de0ae0874da4b9b5cdbd472f5eee7fbf8965cbb55c54fda56e8439329b169db0aaf101b2320bcca74f2e6b7ad16d70b4c53549ed8185e445e636cd6c3ac)) <<< 3072 ||| ((0x9269d7f938b518dc91bed2b5ccdde6c5aca31219cda24b43d628efb848d041b6719230177afdbbdd44e267ffbaa9cd892451aa78c002d3573c850cbf52e5219700af154d7793e76862a81695712935ab77d8209363507c2dba444b8af9a744f952a1496789196e46273d54b0b0d61f79f36782656fc3632b723a5b638204f329 <<< 1024 ||| 0x4cad7af65924a350054d5dee93bd93acd9604e0322631cfffca11a9133c78dd0f96ee2f50543b89cd2e5e82c136b78909c0318180b4f69f3efd69ea8e1e44d11d41f5548009f0b29fb8944c87b2ed192111223df65865c9093c059231e76556c4a5ba121b0c1a45f9faaf3ffb7d33e8cf4ec2ea16b2d9d8ae0b33acc47d37ef0) <<< 1024 ||| 0x52e122e225a62534b889d6917395ed61ac0daa7b3391a0eb457b3232beb4af2b38f9237af2a5605137c1d4aaf5a55c6e4cac6213e2f7a70d41abdbb7ae14dcbf74dfcd9224a4a12f261df888acebadd78484c8c6c4640f40a64a40565bb9324eec7627d8a1b1f1c01bcd920b124dba904d543420d356ffcf088730ffe2adfdc4))) <<< 15360 ||| ((((0xc34aa3af69905053af10e1a5b35f37005d48409e9289f764232e2115d30b18ee15673176d494cf4be832fc40a13d34d97d860e089cc979a76e6b646f063b90f893aa0513858a6c83d1144d968c5206ab4560083e084c57ba11fad00e7619b43b4de282f9621dc7849b3455229adf8181c459fc4d6e0698c85b63d257e92099a5 <<< 1024 ||| 0xd0541bebf4eb8d7332e4850bfe3aa54a55212839446dd06087d0c668072f86f1fb61c5d0ce060d64d085886667f345bcfdb046d79cb8d5c69e8c5c614895537405a2521dba07d54e83efe17f4b618a086b679c1171cf4a9a36b6dab7293edb33282dbd18dd0739422a7d405e2eb3224db993fe266fdc6c54fb94c62893027125) <<< 2048 ||| (0xc6f0eab24f0ad269b310cbe980a7aaa6767ef3e8c4db39186b5a45ab342425dea194c37276823d7c51755e69506a7a4fb84f6b9eeec2331b323652f18bc6c52c13adc9af861a237461b273caefa8ce8c3e25b92c27e3c13158a55ceb3ad88d5bfdd8e3351901985ca9d947da87bde07f721d606c63ac88e90462c9046e2198de <<< 1024 ||| 0x99ac587c9f5dc606884c85af73bc9ca701bd7b9fe4824313a50539a1091d2c3051a948e0d1c177bd2c020f3dc34318d9bade68fdf2a737ab1f52c91e2765ea1e92fe2b156ef29dcca681f93cc89eb1ca63a6e07b0c38982056aa94795c84f1158c6da7a3e6058e66928a27099f43cf2ea4b1fa0357cad2d68ba8d5eda3544e39)) <<< 4096 ||| ((0x423c26fc85feb78a101b133f272cb3e08507613e1ca3ab6fa75d8b841c896f96cff6e090d74887480da75e846cf6ccccdec6240a6493fca8cf8f058a9ac80bde141eed8a62b4000ffde331fbb0702a603e2666e2441e18e4b8658d52d040f88f32a5afde8a7be4c773c8160a769e6575bb4037bcdf167ef91d14d8067cb8dff <<< 1024 ||| 0x6b6c7f348074dc6d462fb9d747e1f5fa4e449d7093d8f22dde63869d00e12c734be9a942a3baf5dbc5c37758a50817e06fb1b107ff9a8eb4ee39460d3da6d0c151cab49890b227aac8dc3627f18ff9cf5fab16140c7201d11200058a4699c147ede447f737071d17f07a3c45f02af7fabad29ebf5ecb88c62ba8fb88efbade2c) <<< 2048 ||| (0xdc8874c515b239a0358592a554bab04c0a9d3de10acebf8a5d32b1bd03c64d342ab61b787e9ab10b50b86b3656494d5a17dc8486a3d82a63b2e2475858cf6316effc9c41bc4b61a73638963fd0f4d0aa5ef5690f649b550bd7fb5643c11d65cea28a64c88bf65a70fb5c6824e7a09c0a460734465bbe3f5d21e2c9bcbc545835 <<< 1024 ||| 0xd001fc4fe98e3d8337d97d3f2f22c7a8d449de8af14fb853008546d413c9963a590275c2f75ce8dacaadba03ece2b07bdc1b400d6d282133aed1bfbcba0347c6e40c2e0e12bc66c72f49058c3fb8d98280f4d6bb5975bca3823c086c7c7edc211d64bb9d04f536d32e2c52c87bae94b76d2248652a6ed43a8040875fd007e105))) <<< 7168 ||| (((0x9662a447ab5f0ff20aaab859024530fa2a28c2c09c5edfa25e84ed557e43149de133e058c6e5d16eb9ae247c9db537c7fde1119642ed6617d4d908b918a47fe86a328271795e051bb96321ec666cdf7e4468a71c38e075c80ba82ea8be282358d808e3b6d45d371e34ac7b517178b4d9d02df45178dc93a0cd8184b181d443d6 <<< 1024 ||| 0x88336d244e149c449298ad4e3b8f485b6c5b773d58f97538fd18878b81e8f3f11374531b7bb38ae83c17d53297d45cde23ed5f605e51ca52397438cf6b86f74ffe256948f2c8d07ee3a67fb68654e615abd092c5b30d2caa6373e0377ebcb6673290c10801cc090ae1b5644bf1641998da424b9ad0f340773ed799bba72c900a) <<< 2048 ||| (0x4332766dacd06082a41567e712ef66bda84fd7ac841bd0ec98641d3f6c0992be7d9f1d10b17824b2453e7ad0f9e849cc2527b7994b2da880ecfb1fe4e7fbc7b4eab9ac563ab75975216817adbb613aab5bec0ce6396340a7ef776453f7453f0b88209d366125291102ac9bf7e75d1e6843ed31e5598efacb30ab01370f5c6c8 <<< 1024 ||| 0x50b83e151ce00ba35612fcb795775f2478bf0b37d6ab5a979ba147f7b227251b4983d4facab2dc5d9f1de94b380a24d6a30357977182dbc148704ce68fb5b2de40cc6717808fb4d9864aaa799c240390fb8a09cbf1d4fe6e1ca69eee83ebd7194acb55189446b9e2ec687c121b369fbd4258698ca1b3d515b923b5976ca1a07)) <<< 3072 ||| ((0x21f4cc8243e1d77372679b5be896d464c06147926174892183ea55ee5a2d4b047d5c1fea5dc519a3da6162bc682cade411439bd01769571da02a494d0633fcef94748c7f1f1630366efcf39fd3c41939da0257db7c45471fa4b6bb7eb3d7cf668e507418f5fb39a7f022273462379c99764db58ddbbe4dc371db3ea641af432c <<< 1024 ||| 0x6f70f936cb25ece1b949653d0dcef267801149be842b14844e2bc51ae410edeb231246b7531783c7d8dd197a09d8ca9939e156abc4ce01aaddf7a133f4626b3a4f89ae0def20edc69f564104a3f6ed5011b01dc813edae457621aab1bfeb839ea8fd666f012cd7410c2262a527bd52464e75fe2939dfaeebd1b082358b46450f) <<< 1024 ||| 0xf16baf075438f64b1a6dde03bab934d959973bbb98f19d4edd55728736b78220bf90a964fc33778d3f9fdfbcaa628d8cb4e438fa55d1d79ac84c9cf1919ac9e86a3d4cca7e1b99b92fd640bf7f7db37acfaa11e13b72e37065f01bd45acf3f86e53b1f466a9561db4bb25ee48d80df29091cead0f6539ae0b00c794119132adf))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f360293 := bigFactor 360293 v360293 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def v613637 := unpack 613637 ((((((0xb2aa01fa0c89a038be0bb5a37973b2000cf503c686a7baa8d2c939cd2f1a69744fe23cf7ac978f91aae201282185eb6c37a06aaa6371f93a2e4852004c9e531f5d26d896dac44b3236e3e2ad3fdec316cdadde2477fb9630ddbc5e634b6bef5919ec516ffae14ee9a1b2ecba590c5928268e64e332681714 <<< 1024 ||| 0xfadde14ec3e8cbfcaafe54f8e4bfba10910ab0da1cbecc04865f6f70b2a6a7dc2c9f7a3f5e85e9d7e51949100130c21dc64dcde435b094c150f3c4cf02b6ce0430b9ff20c8a33a2da9888821fdc6eb73617edeb6aed88c99ea81ccfb1a6a320da47e16b4dfe4aa6b911a3bf8d45a6a1eff3acd1d00ba0d5796fc1748e833e04a) <<< 2048 ||| (0x5ad7d6546b1ba29be02e03a7bcdacaef64768a80d6f7220af43eda46beb227c2cfbeda1cc1add93a175fbd1131d2ad9cb7f8e778ec093c983c932bc02dcf9e47a3c26f36e5d198443dd7f080593422db61a7d9473782bda225254d0fda9d653e0c90c31bf9b4d7c13e0fa61470b25361fc66c74d09b38c8dc7092b1808e265ca <<< 1024 ||| 0x32d8adde6c3660ada04207c11902fbd94e62c10faf80604d805d7a917351f0ac11b160dff239e6edb0b949b7d6c282c885591cf0aa4b627fa3510aff747067b5e945e5a1dd483412903fa611532dcaf700a8c2812545e932eb561a9d9b4a1298bba96a3fc3700fb55f7d40861d78c439b9bbdf5b10e31c5e0e4f19c7730240b2)) <<< 3072 ||| ((0x20c9484ecad25d01ca1c8bd110f8a7780164195a78213604624dda804a2454b034b4bf43bf5d7292fb4f7f5b201da6c193973e4fb8ac3e1cb766de758ef3b5cc988de61cff45fac8400b72e73f2ea76724c4060bba72ec3f51f1ad34fd764532e8146202a7ca85d6a87b5288896bf5140f8f144ba901ff53651b04ab2e1d90c3 <<< 1024 ||| 0x99966b1340c6bc539b280c264498cac634c9e41b06d017b996042ebcda88dd6818e3fa67152e6a2c708fe084ff63eb13eba5737b7f4ca1fbaf8ad332856abbd1c7d48781adb905a052a3e895b004c1dbcb8cf19e790b5cb89afd9fe522be09e721ed2f8868296e3506557bf1b3f015f247b3f4aed86da8f2cd75e53b8b9135da) <<< 1024 ||| 0xa4e49fa9dce8ef77ad843f5260abeebeace18d497d9fa1a581eabb6de47419443e3e9c534fd3790d62cebc40b955e3170e720fcdb9327c4efb53de9ac5b74ceaf01c64e6ca1c9a034b676486a14699706b190b6cc79c5d68b8be30439f1cb071489ff53ce6249769f8182633d6b6cae562e438b9d9995a7b4e59115bbcb0dc11)) <<< 6144 ||| (((0xfac349dd4f71d88bd7e9948056ed7dfa44fab250ec04b85de92144c4272d4c909460c05615d2ea043e516b5ab6b88a067669ef9fc281082e3fea226bcf2d44eab3aa2ff6745d31fb11605a267b20398e9376d3bbb88374b7260b5e3e0b46d12175191fef5c4fb28e9fa3843688e357c8478a3cf2727e5e64244ba1194215afba <<< 1024 ||| 0xf6b3edc0d2a8df01e3cb8355331e8a6dffad79b239102a327816e9a740c2232c471d104f8c1456ba1ec2926e1f2b1216c5c4c65c3b00e5e2806f67d66d2b2c3029fc597836bf8255892dee33e3ddefb168226d30999f6021cc42085c40fc81f82eaf2bc48abb96804ab93643b4447b122bc8aea4d703a96b1e651bf6c093b47c) <<< 1024 ||| 0x36be0b54326d8d4c0ebf08bc39d6a0e6e814b71ce825a637a7c2a85b3d35177425c1009f3e31b96ff3da3243272efebd7aac1b540f03f9472b75c7d9e483d2e32d58f52f7054890e19e986f4f8965e0e91b6aa3447ac081a3aeb5b86c1aab604cf9d0722eceacfc55c43021be27041854be4e1f7b510ea3684362703228c7a64) <<< 3072 ||| ((0x5cdfef9baf9726ed11c09af7f9cd7c9b11c9a633acfb0d68b639e8215868e314d388dd52060c8ad18ba26282549e98c66516bad95dd698774400a96f9b2aad8a25e96674e80d24e129cb540578e626ae88eac8ecbd8f97e0b8dcf645529d62111dc8885d611f43e71bac796493a4370566f36611724faf2e7acdee19958c6b8c <<< 1024 ||| 0x9bd1c8a1ee4134122cc6c9d1e01ea3e4a701993ddb49fd7a1d0b787bb4d9394533b7b174a4018ba3cd35b4c949041d6120420a28f4acfe1e6f63669c14b0a36732235ff0466990a6cc845132b3c38d16c968f2454a61da86bf77b8c86e7422665c1003dc9aceca911285714d8a3d047ed32450a37b759bb09c2a91b517c3a7c7) <<< 1024 ||| 0xe6405df29fb22b03cbc96679bd761ab8394b495f318f282bc5a4c9f5497cfcee69745c566e1819b96b2387109b3962242650f5c0d046fa5876081f54cf55402d67367a9d8dbeed96f7f8f0bcd562d181d90e0b84f1563380b3eddfd3f7138692db042021f5bdb6a6ec6e6dc947f3222a74d22a477742a0abc1090241d42bd52c))) <<< 12288 ||| ((((0x8fd949c81c38b66525083fcefaadf26ee234da3a32edee6b97369e4cdf0f3c3ac1f87d431b357175a94f988d031f712e6a997110a8f1454a0eec7757e4b2b1a697292f99bbdb2f26d6fdc29ba9cfaa2c3f45a34e235a8392fe1b223048d3a25f92f02f30032cca337db06634c7bc778d2c86617c7c40e9dd3592f5ffecd41376 <<< 1024 ||| 0x18e9f2864ae6bec5c0d668348c7a6fb8494e572dd0ad18b950edc1d1c85d62251fea81793d776d2f9949e0a0636439777d25d2f0bb688d5d090f0f4da2147d38065517e2ab2f227c292523bfdf65683374a2821d7768b5087bec387bc35b262aff207663e1e901e4965fc074f8a0934303b30d07ff96a8bdbebc28a26582ed94) <<< 1024 ||| 0x9f56b2cbb6bc09534af85fc6f3e6934be68dd5355cdc8132ddef56334f27b33edd77e90c5288b384332acc190f461f934e992b99469494787300828f6a4b9f3e2deb256a20247e94ed6a311cc776fc98a9dbf9cdc36d2471222f5beb32c5d7148c104f10a692e4a06ff4cfb706c804e7086c8be556777bd0c6fbbc992e6b2d5b) <<< 3072 ||| ((0xd627c65bb9737887623a6f0c1dfe14c28f1131847b904572c0a6eed606d4224a7dd84292467d801b182a21d67f837af4163775cf1e8b9d3ab8f7d0e909c742d08eab8129fb07b1e3db7607eb8d0e03d4cb63ec59fc044ff38af17c7920993a890ac642dcb0a09916c59741db9b6a05d4195a02fc04c1ad8879e40dd2c705d3d6 <<< 1024 ||| 0xdeb97ff33b066bfb565430052414a4fc9bce9044477db6821a7c0533bcb1d53d51cefeab340c1b4cdd1658568ed07073fe79eadd3add74115c3f573a3bf68eb2a14d7da6e703426dc32520d236ee349500cf6876b9d1a4946511fbbb471fa2d6006d2a6d11585b09282780a0c6e0c0c4452fdff2dcd9ec7d075bcbd5a84ea0b0) <<< 1024 ||| 0x7989f3be2676cee8d57695acf9f520c41b23d54e6ca2ca69b286be86035791616047d56f758e88a3ed4510f652ff641f0f4fd7c933acb5b33166ce8a7be033f5b8f002122210b4b832530dc23f370bfd7ec311ab394d49eb4f0716104a34c579299d0729e891e07656d7f09da46614f30c323c5988eedaf06748c944afa32118)) <<< 6144 ||| (((0x1d5f0cb72af2e157cd79f9e53a278a1110ac95823a1020f03361324d842cc77449b486850da787c731b09ea9732256bf3208939c11950122853bc9b0a9bc8bc8a5e64723e71bb421590c60c80d9ca342683cfbaceb81e4cdeb5372a2f0a66783b5f23cf6f0da9bdbbfdf6d8d8bb7f3a5c9ae99a09343ffbbca9a87075ae2f415 <<< 1024 ||| 0xc39d9514252c5336509d3e9622c57f438853fa315a06e47a9d774fb32eb562cedf829c051f98d0acabcc60154c8493b2d47f98f3771486eb51face67648f1f1f93702365ce8c512eb8dc625a66564ffe14512a9c23696db6c45cb9d209bc153a245c0adba59e2dfbab0b63feee0d582b21a662ddf49dff85f34db2ba2e05f676) <<< 1024 ||| 0xf66e13f43beae07055b6c96090980b56df084f4b13feb4ad4a569b0021374688e6ca8ad03f335ecca9c854178377558fbda747de57b4086e0340276c06e65b6a308ca5a014f470e03ee069c0cfab43ba62fdf5576f1bf7d1e464456e200ca6ded16e058419f6f633f5eba21bb998fe7884802ef66326bc97c27230e0c1655ee9) <<< 3072 ||| ((0x50eec399602cceccd246789c702bf904c1c21885facd033691cdf3631f482d55f9e9128710e2ff2eb0f12b983efc21b42146a454e314e6a58b5515ab609a0218d59204da55a93f73ad19e84f3d8e23e837ea2d102357a19b9aa86520757e15b4006f788839c5f03ac978870f0659fc87173eee5452c89d2c6c9efc753c6d278d <<< 1024 ||| 0x693d32ad006ca6362dbd06c5e648a3ccea1452ef28a4188805d7b4467b125893dedd58a2bda57f167eb241fbd316e30999658ed658cda48b8f713b17aa7262aba2c2b8a6fff4a9776458f6465b5b03ec7948ffe0a1baedc0800045eb23c4f1f34be41f684dc06c81b93cfd96dcd45ac23fc60e5f44e74082b3690f9fc0e1b923) <<< 1024 ||| 0xfd0e9e29978b688ab1f4734fb557e0d7ffaf6a9def4a2fec94ac1caf52e5b2d7035baae07be22b1f7a1c658fe79621d2470caa349b53c2a944d88eed166ce5849a203ebb5efd10fb745eb6850462ea246dbf7547917c00e594f2bd915bd8fa4c397d453bd552ab06fd83aeda2d06eb25e703ce604499ee5716f0dffb6d6a93b8)))) <<< 25600 ||| (((((0xe738b98e1145430c1877d21aa344fc68ae7cc4b33f9030847a4ec448f4cdb951bca36da5067cc1c5ce16ecc3d12e4003c72ed07cd6d2851f3b1c4114bdc175e7b9b036e91461ab746d8183c34ef985fb237d0571eed70b302aab526420cfe7cb4cdfddfe2c896ff862c43997c11904a2a2c837182f7f9057d1a1307458182b56 <<< 1024 ||| 0xef7952a391c3da2ec32e7a9661aa439e588fc1ef442d63453b34b26f29c2ef40b913a4ef2c1d29dddf1030ee91e2335bb469190c8d7a33f0755970d98a4a418c0d0e4c4ace2c0a5e8d37ac5771155fec484409a3823be88ef19727c2e676802ec66313eb2e8296a9891e1be82411826a9fd7dd41c080abc3332c1a24c222250a) <<< 2048 ||| (0x27459ad12653007e68706aae9b3dfe751e1fc43cb3238124f496284bcdf77b1c738fddd0e31a55635070f863fa440a403d6b6e59227e198cd159a47403b71f675c48be0b7e2dd7fcfc11916e0bd22a7c7bcf38c0fa8bf3c3a720c1322a30c476fdcf213f5073b3c52c7b1e401167360a0b89fe8eea6365d8393a8b50f14b7122 <<< 1024 ||| 0xb7d3054adf16a49f3c3e6b9d2640479b973c71a2eac72210ca77048208f99cb51d1052b5202c2b29ce5978155efcbdcf64d9ec94286fc6ad580aff50d0cbd16d2dbcae52f4734a1885957dfa1a08e63079ea0e9d84c20a3f30ac3a2836f53f48089d44f7ec1054bc2771ece4efbd09a2681e671cf41a03410e665e92327ea4ee)) <<< 3072 ||| ((0x8b1114907f799caf4669d051ce85c680fe056ff08032eef4df0c22d42741f8b9aed8bc8293dbd10bf9ed42df0c752870391f358bce44d740a05b7a0052278002f01c13426dc81c3c30a707cc49a5bd1205106f67c7943474d4c9b42843d5136feba638e0f4f18c0e68d2d0e3a694cb68b0faa2952b5db32852ca10be833eca0a <<< 1024 ||| 0x4b2460040ca27d8a49281a257c32ad4cf452a46a1238617e99977e29b48688d211b13ebc0aa14ac85c1ca9987a23818682fc9a8d72e310996bb941afb818906fc1cb8e5e76ced03436397bd688c572368c7af3237c9e6996032b6cf6fd0a569bbe0899b44027417e186d2170085e19407f9c800441beec73e62fd91e452f5152) <<< 1024 ||| 0xc4a4373ccab7bce01de0d0f95030d9ddd954d32f76cfcaa507094953f2022f8824ba566ce5eb981544964fde2feb0f7c012bbba243091e84cd4bc61db32245979f6e172771d611862aef0465e5404c665e29ce2109fd12974fcaf63bae3c2128411c813d53a8628f394cb630ee43dcc6471df68e897d0c84cada6337c776d324)) <<< 6144 ||| (((0x72a201c33429a480af97ae468041fdf8d4422a4260440ed77da43e801c692f46ca4e86e2b0b77b8530d5cd88ece8d49ac88a614ff10f0fbae1842f2619de83b970bae4fda349f6657d5feaaf423d14684c073d444cdc5ee3a72f550cc1368a63937dc99ed444a1a9a1ba995dc8b55773de5aa88be607e7759ab507717c230076 <<< 1024 ||| 0x1e6e08f681dd9af400116f109dfc9e91a29514748efbbb9ba8ae6327fbca3c26892bc7faf4c6508ec7dce28139b9c394c54f7750953af37ab6c3988e0880ce7c2e493f93d1b8fb4101cc08c8f371957cace4a054f106a9d9e586625ef5b6cbf16669cb2ec40b8f5d629a55261da6678397d49478e955c6b7e4175fc719d3b364) <<< 1024 ||| 0xc8892032e9efc2c16c8f84cb989acc56159a5fd669e058f87d35ff6cb62f12a832652a5c7315070a1d403f069ff66e4766aecdad1ce2a2681ed5e8ac2dc517d6af954ee157e2ff26997382ca083e3124d6e030f34a94a201653d50ff7bb6f7f449c0b11e4792539966675d879b2a7600033510944741afac2a0580e6c31a5997) <<< 3072 ||| ((0xb7a71dda21488fc54993405c2472848e2a964b6d31dd74e3a52f7b94ff8590e80e9852cab8f35604e3383850c8811ec1dd959aec94d04684b622a93c414a8ef70fd5625ad9d02aa47096337f64b1b3ee6627fac6150611d20ada0e829415a0a8f2373dd3abf9bfa10b8b60f9af2a6c5ce415280a1cbe2f49de217daa69655f50 <<< 1024 ||| 0x90e5c360fddc923ceff99055497ab6e5c3925d4de4e5c7f5d61207326283e9920807a1cf391df534f438c408cedf8b014730369279a6a33f19f6bf6aa03032e4cbc968108770b3ff8e1fcd96a7acd501979aa755cb9d90bc03db1b9e3fb90541e74108ca40d51d436a936fc8db5467758e3e3cc5345ab0cecffef4ac4a2a1a09) <<< 1024 ||| 0xb419cba186bc9ce8aef06a9239188adc705307a091b2e518cddd3b8c2d80aa6b8a8c45ae300668d1367d52ebe34cf12c2a7e820fc065441d9a4cd7230583f7290c27039c08513aa0f3154c3f32f8cdfde15c6d1358e0b862e2ec9ce9d08760f295daaf956b095ea1393766aeb3db48d9b7986768f6cdcf6f1e5c8c591ff0532))) <<< 12288 ||| ((((0x74d487e769aca4afb4e3a1bffb6d5e9a30441ac3aa23f10b54beafed4c85f13ca2cb450fd01804f63a3798a986f77aaea455c799c108bbcdf4c6770c36fa57ba579086f4531db1578ab464fff4102448d87800843505d425b7a4d7698449606640ea0be07bbb8409f2b93728097a3e6967a029b59e6578bdfa67f1e2c065ad83 <<< 1024 ||| 0x33d35a0bc66816cbd354c519cd393712b701fdc44920ab38a62bf6a634b8f6c218817a6f8e4aa55a4eac1467196abe19d2acc1f756ebdd199cf46ef8d495d3deaa4009b088f3b84d759483b77ed1dd6e6bd5b384d0da7aaef885ef1bfcb082a6fb5a334dc48be411ca45284cedb17738c5dff791d14f037ba1da348a9771f143) <<< 1024 ||| 0x123c0c663d7b56dc08966b4e2773cf6b3f665321fdffa24d9d25dc97546e62cec367bb00092cf03b4c17eb8dceef01b861902091ea39eaae95ff7f86b40eb021e8376320d7bc112bb25eb1e3ebf5b6a24ea64b8cb07266428dce678ab8ff3755704af904aa333b52a40dd5884c05696bd4c2d32dcfe38524fc5b622ff2ea9972) <<< 3072 ||| ((0xac0b69754f7da77595964e3b904bb3e6c199a06b52f5bb89198f371745fae591767c0f8aa6d412ccdd21a09c498b537ac36c90a3e0662ebf1c2ab4879423d4342d5d30ae87c00d35b75f80c639534c018947b944d75bd5db6d979283be5148945ff0b854bc3c91aa8c6df368c618d90ef9555b42004e6e45f829e94a31e69a69 <<< 1024 ||| 0x242f45583ef1845909e6e9e1958e18807216e82da72274e05ca8fca6340267b487ee580e787346440118dec9562f5c279464a35f943af0fcee8aa230082221bb2c6283ad85b3695f53a96fbffd7de09c94581b483aa88abd2841e26449c85ae6e650113794b908c299b5ec6be2b26adb049298967be5a6fc52ece6debb301665) <<< 1024 ||| 0xb212db35f821e42bfa4abd0231aa4d963b5296cc26caca181b431b245984db3c72aec5bdfb0a50ef954300f7ac495f5abd98849628f6d3b5baf7724814c00e11b4e47c9166f2a6682d8e4fa24e36c760c7b8f9fbf33b692f4bcbe4c12aeb19a51161e9a2671c7ebd9f8b1c27859aa0f4173547a4347ca284c75a766c193447d8)) <<< 6144 ||| (((0x72f48388e51e8f48b596e40da756eae4a5b20e3fe6288fc89e34e1e0f818eebb223be19c8085d1c52677e32b472d79e6a887dd7dd0ef12a6767915a965b686d8c53864a3663fae610870f504a30578df56f1a10356495a6a30c4bdf50e23843e9d3cb7f44c8bbe60204dc66d7b17e91581f3cd33c4b4366fe5fd0ceead345829 <<< 1024 ||| 0x5b90b556456c389bf4276e01acfb7216a4ce05ad1d127fd2b0460159c6b0108ffb505ba450a7fa72a96f96c394997447a94cedab7484fbc341369a60254c0925ffd4993fe886a993399ee018ec7569ae99d9a4ff3620c18038383cd90062d70e5b2fc8721e3bb3841bd0322f14a2c73c3b1c3aa6d855277770c46755c08368f7) <<< 1024 ||| 0xb66ef850306b8b4bc2d57565fbde97f23307294f363c502c66b72ce2661563e0c38bdd64c6e990050044905be26b09731f4d85aa64c72ab5df9dd70d37f89c44cc372c0fb127fac2c618a3d83e2038f41ec2b61ac7c86eeb8c93cee366060f3597c3c433c6b3be286f2eef7afee81904009f5137113e55074eba8e3e4d1e1c02) <<< 3072 ||| ((0xd573539f4bd9af7195d50b1c41d0cfe9bcf8a7bf77c01b9f355ea1f20c2ad28e0526df081205816336d0f29894785a66282bbce3541ae6eb7de74bb2d9ba9b31ac0f3f2ded68a4a9e531f70f1a2812691eff39b7cb6080b98ad171feb194632ff4a861f358e8aedb022ca0ff6d5839c2e9e9b3efd05ab857c064fb6c89a38ca5 <<< 1024 ||| 0xe214755cfd0b3cc8ce29b2798811bcb51f0ebbb7e583bbcfceea4797cdf35a3ea3c10e03a22a8328217b4821925d5c4fbd73eaed832ae8b6f4e5a3fe332bc518e95f3ba8666ba7549dd436a53d60e535f44ae660c2400dac15f8548d2ae189513a2ca91a4d78d5305d03a6a4b5f60d3fefae67fb0e42e9fca557b7a439c6ca4f) <<< 1024 ||| 0xc5ac5a95c330f7c1daee3278a1bdf0bb6e450b2b6a73d0d96532c95e2f67d71a00f4e566436a677cf31ee9e056f9b944af8606f66e077000c2e7aa791ff538637cc7deba69cc0f5c27dd5fa05fbc1cd686b8fde8893b95d2a7a2e7ad148cf8d6fedb0080b4e145f519ad5b0c6c31e04a65d426c91a2a8d050340610768050cee))))) ((((((0xbf97df7fa13a5ed3cd9b38bcfccef2068af84446e1a88866b83c3a5b3a9026959c39046fd714760f887c83495175ccf36513a5dae5113f10c8c9502e4d6e38e3269c47c887305001b4cc47bde9b3891fac1af8f8bf6d43cdcd9c5eaf4158138be1504cc481680583bb6db1d961473e4134a6702206c4033 <<< 1024 ||| 0xc8fa9492a938bdf4ca4a90de783e048869b90c97208b4d8c15ec0de28ed24903979334dc8c989138d20a4349043f4819539ea4e55ef7b25f261b4c3d23e5048882efb3eed0a3275e7b3b12037f1f5f2ffb80101190465e66d375426a01a63463c9d1a4b6605c395afa85b6a2c16d0eb35b143efffe86da26c5f549459f953975) <<< 2048 ||| (0x4620dde6321df814496ef5ed55fa41b1964f15e3e4135a13365fa999eed50caa09d8bc2968681ae0dbbdd25f60ed08b87dae6618504fc3f02fc6bf7c617b8f2c7508f15c299f7ce39bd80b8c15ce5a4ef87196bdd02bc49a1e53c8ed13b77cc729f4fcdbd0154d9ea64d8f95470e9a6849971455eeeeac1500b8ccd2a294134c <<< 1024 ||| 0xc074bc6cb23ca6c5a7db9536e49dc7d7cc2e5b2281b548dfcb01ec2319140886d65343299445e9ccf3efb540c6496ea833b84f7e0f308e0592ebd373b225a6716b0d78301cd8d274d7d0248784c16a6f214418ca6b8e5ff443abd4f98281b3beac980187394e86590d5bd4208c1e34de5b17a2bff7593b06c57d488bcd549875)) <<< 3072 ||| ((0xeb2ec84bbec1bf1d924d3898f13f73f83ab6949a0e98f8c3ebf066692e36f87afb796e34dbe60db9de5e6c1b015c4e96172bacdaa7e42395ec0f752ba0c71cae443e136ed493d9385a041538de42966e19fbaebc7150f83df508252a755ca34344c04c341f86d558dc3c610e0090eded8f02a07b1c9bf056251f6adab408d751 <<< 1024 ||| 0x1255316ba7195b977cd62d2c173ee42e95c8b9f2fc2eb53046c830e8012ee4e11ae146edb84acbf026ee81caba074e86b01b5f833c3211eb648d441490dbe8f4759abef62796336568de4c5089d2c9c5911b9584be01c30f5dbe96c4defdef9abdfc0dc27cb7c6e70705b56ca0bea6fc01468a514fbe3f249ceb800f3c5063fd) <<< 1024 ||| 0x23900c4c0c8946ed5f0eeacc4a925692ac9015670ec780b935ba2a11632de6f22a146fd307ee9d6e51bd5acaff78d84672d01e57a5f43e8843a686aaf13b1df68ae587022a1b0af3b3138c022c3de912d5f2a1617bef2bf4ff8123278ea2f426fe846a3204d6f9a2c5dc104b144965d7f222be9cdcb92c7b68655776c6ccbb66)) <<< 6144 ||| (((0xc41bfe8096a8d6cef3d909d2b10b39fcb9108d23c08069548cfe63236f7f605504cd156dc1ea35e3423f9854e7ee82eae3eaf994f74827a38ee0e11c4dad93612e5dbf6be2bd2b446b364ef180f7efd7f5126b55a7673cebc4410f9df4e34dc6dd1b265a5047c3e067e988e3944b8a05714271fb37f5b1d5871490d98bc9632f <<< 1024 ||| 0x7a2a2e29e6085daad46b637c46f89ee6654b5f25b23e1295c24c356ca87cfcc89ed4abaff08e61b192eb2a64141ef53ee689e4a62f6c061a592055082002dfe4e28af1ffc2ae4b135f59d7c2d474283257caba0c8cfe2a96525ebf1443abf97b9f970039d4b48c0d862b51ec033c3d2a2e88aaede14c4632719be1c963fd717e) <<< 1024 ||| 0x88fe7060ec9d6f45d6565522eb9a24b76a70d4b925879ebf9d901423678bd2935bfcdf016f6d57126f54b63ae3b7401f9301236ffa0c970da1747bb7c22516faaadf8ecbc84295ce7f1f3a14580ffea1fb3bdd9b1f5fcab0273849176929541a55ea6195de25322e1eb80f81af45a2866e51a8bba3c381cf6a6c916a1d971c7c) <<< 3072 ||| ((0xb859d39b294bfdd332160f2794b1e40c92e44e693accc94017e79caedde651ff78cba74d9ba977bc7e57f13cf6f22d39d9db27883e2668a088f5e5b2c05ec1f0e6e2fe970a91eff20c156353f73cb5394b80c8d58ff84fabb1c5918d136ea309d4b309eeb35c70899e2ef03b8619e8ad2883f9b2919dc7fbca8b6f52f5604d96 <<< 1024 ||| 0x27f5a1192c723f645d3cf219ad5020a3355ff319e45f1d285ed15ed46420e92191631ef8869130bb5347dcbeab15b119f3f058df5f34ea25b14a396cde549e33d09201d91f75e2f53d56d39560eefa6216fd833a866107561e54656c28164bfb83fd785a33923b3baf32adbdc51abb9c354e0df2a9b90c78f06914d1f59f0e2b) <<< 1024 ||| 0x270d6116126e479071bbddce7e11b5a44fbe69e581a90a2b242dd701d360df950e8366e9d0df85c84de8ffb13e669e167f1e6872ee97c948f8acbe31ede14e9098f4365bb7ff2894861902c770afd274d0792068707e1f99b0a3e84ecf9e7d09d05fe43d0f8301d2ec9782af8672d0b76d642db13141c03764c70b8e8130a100))) <<< 12288 ||| ((((0x6c7c35cc2926923858ce23946f4f336163ea6898e9eb93c34ce50ffee80cc0b9873374bd58c04864055071d22cab62dab4760f4171c84ba26b717c6fabc907f0a4b4e789549f8599a599d8299aa7f01768b7369a1ce9a91fcf1ddd822c75f905852938b8518f2f6eb72d0ff2c4f4fc7dcd81a1cc104f6788f9b354ae57a0eb6e <<< 1024 ||| 0xf81da976a29da60f83decd56685541ee90a8340c544bef1e24bd1fdce4317c850702e9c1cdcfccad134795f71bc727482f567fa8a351e224a75df2738c0733b273aeda4fdc01c71454f104b4e0aca54d1bb00530092c23bd1f8b68be4995a1ff037535a81fa2d5d6332d520f06f54a1e46ebfda08ea3fa6225c1435a1c73d07a) <<< 1024 ||| 0x71e561af579dfea6fc4376220076ca0ac442a920222c494c654c4570ace0809974abadbbdc34574ca288ca1e5fefa6b5075582cd664be6cbd69eb5d5cdf16e8ff251c89a7c414b3bbd40fab5c20ab95b4f5cac675ce897a99ed3f7730bb90f6183516b758cf577c8c5c1225d4c85a6333d074ff84a2d1e7dde77606492493e53) <<< 3072 ||| ((0xedc88e5e825504a9cc38e23798aa421feec6ce59b3bf919f643700fdece8592fed056dd6977449bc4241171bfda1a0905de27b7ab3bd002f9ec85f936497fe228cfdfdf70171418266f66bc9a8ef873bef122f6e7acca763a1ad99c243f8b852e73a07524c709e02e76b8e481a232d57c1616d1b3e9767a935e7604e5fe1edf2 <<< 1024 ||| 0x6f0bb115695836563911a806e157c29b4fa742c1cc64f3faf6e50315dd96a828a856bd18e1dd1d09123126f59ee7a1a36373ba15e4a7b85a1453570a5eabdea4364463837b842472e86d498088607b4776c8de36cf8c55d015361981bc95b64d59d205d9951047f799f4b33bba90c6d959d5ccba19599e03d5baee8f8b8e973b) <<< 1024 ||| 0x811ad96ee043648b57e80c6da8f99d69a586d5c95297d1c6346bd530663534f1902826865120a1964c4c75833fc8fda11d37aa38ddd3798e1932b256108512d4148021bdd49baba29e1ef7be0c75716d1547a918448cddf266746284e57ce33aee5e8c84680aa1559ff2f3b5b07eecf5d592f6518bb17bd9089bcace192d3b39)) <<< 6144 ||| (((0x835895a271424bf46467ce1ac2d14fd61f92bde7e222a7fb55d1a85062d3f49a7a645fea4e97c35554cfa551308c937ddbfbacda42fcdc45f9ac193b18b29af4c43cea697df0cae2a1aeb0a11035f545f5c6d983473dbaabf5a7f4a8c6288a0a0549ff29cdb8d58d281218ff5a6ba07d6a2f6542e2b77aa6f49bd8949b0854af <<< 1024 ||| 0x29a842ef8560202bd1a5755e50fc4cc3efd4377be20857a2f40e63013b87d04e3368c68b3afd1cb9466ca6d17873f3818015752418d12fedd7d9386454d8b4f84c698b03ba95f3059c6e43d31876c0a171fc7583e602e1018e8fbb7add2ad959c0a4509af6059b89d919651e4cf1b6ee7713166307fa3fb7956f487951f94980) <<< 1024 ||| 0x9235f624f286e84400f7bc3dd3154927a74a5e42243b03bdde7313354d68065629d153df0dbd41040f9215011be62095728431f1f06f7edeeb95efd8b8f8f40f0987ee862ad3ab60fac83fb313aa89c5c24655b896d49c2bdcb27d089ba693b1da7c6d5372b24dbc0b4e22703958a35374f8f825b9637a11fbdc900ecc29bac8) <<< 3072 ||| ((0xd71e8508a82cc2de21cda489a0c474fc4c1f7d199a18d4b05c2828b392ca22efce847cf88e6e6e01e56200cb115c07050ec2d911f504b9aa281f687e73cad62af5b92786f716a6eb10f3d70f83f23fc1aa7186e2475f85f58d8cf185037ed5411453fa0f0b4aaac42d254b1883166e4bd313065b070cdcfd3e2b5f5d93bdf <<< 1024 ||| 0x948fe2b2fb623bad4f756b333b4f32089e9b6f93c3d61180a732a37058fde68f4297f41e7dbaccf8c5dd03f41530cbbea6664b8c84942dcf8cf5e1bebde03e53a07be77c8d5928a52d4bb1b6aa4bb658d74df431e6c836eb1da23bdd48657a4d25dbec69faec51647229e169a9b89484a86df8371a8eb2026540721c3546e25d) <<< 1024 ||| 0x228471c2431f6633c58b7867b0fba10313e813e10c2c71cb5130ae0aaa0421d5068daa8914ad08df2472e4feecdcab6b6dffbbc68e31129a444d136fa0b2c3ef00c8f0082863ca0f7954d259bbb084c83c01f8bb013538ad605d28a7621844553e26a5b372bf7b118d501c590ed9f40e2684943d931a9a6804667cbf4594c30)))) <<< 25600 ||| (((((0x9cab0f040a16d3649feb244441c8b6b907e6d38f7c83f29ba8ebb0122865afc1ab1e21c446cb0498321183e3399fc478a3100ba5757b934e433cecf265e1fe30ad2509600cc84d9c4db58b0d4feed11506c950abe3971a7109c10856b09270c67c3b18bc9e6a057ba26c5207c711bc20075398b0a2c5eec9e7552cf73d6e87db <<< 1024 ||| 0xd00f5a5b78aee4683fea6772d392b4a9cbd07de287a9df538f9ebb01ca9943d08438e87d507916a8de371a1a05569470f11083231a2b48e77b27e4d489441119425d9b7e2123a617477874646e8aa032621cd34a85e94340a739f40e04f32c90ff2042a6542879b54df0779ea6fc92c054d51d64fc48b2b01a2140ac7b3124e7) <<< 2048 ||| (0xf5514ed0cf1d66eafb4743d99ba163b8e15fc016af18c4164b22b99e7a0a7c2491cb925ea43c430d0093f6f95f7cbdabf41da65e40754c633825e63afd12cbb04730c3119847a285e0737743c46e326b5c0433c2e628bb0fada27b73ab19a4753e5c6a54ee6fad842865492eeaf76f237b1b1490fb9d37db72a534bfd72c5408 <<< 1024 ||| 0xfbad20eaf1368c2cbe0da6d36079115594c7ad45b6033ae565ec24515ee26d1311456ac6eb40cd92595e745f84a7712e149f2a30665deda74ef9ab2fb9496ce46ffd3a79e97275468bab76f04ad23ac5bfca287bc583f50ea4b9903d7e7c115969ae83174e5b64db308a17babe642328bc0ed7978ddfa768136ac8c20ccac5f8)) <<< 3072 ||| ((0x6e9f96147fb5ca3d4872ea3c8ef3bf28fd3bd9d8cae68fc9d0fd7b90aa562f90fb715d1dcf4fa0aebac9c04dd96c50a1aef04925d85c5b886a27f844eb2c15447c50820d81b7430df9d8aa88c97abb69f8c10a7c1806895c4b3107cda13127ba80b39f1d789b041e2faee1f03127d686a9b1571cef16b994ba36f3e391608180 <<< 1024 ||| 0x55960a2d77a09915091813dc52fb3ed17e7d6652950eee5b1199dfc4c42d7ef502f46782eb67680e4bb9bae87f0032f883208142280e0798cbcba6a711da56786f78a2d030714fa4aa842d110afdc1f2841eee792dbe7fc80860be9fa1de27aa61c7b9a4979a7b3d3ce512e29f74daa2d85fb9ed814026b69319ab103175483) <<< 1024 ||| 0xa356f8d9dd22af452df2a711792d5fe24d2d4e0e89e21ba050ee46073133c4f3a29318845c3762f26f56f52bed5ae67f3cd2b0f337afdefbc96389367ea8c54ac6bca58ae756c2b21e4254ff2be91f7ef1b78167abcfed1c2ba04edc76ac77edc5be35d03d000adf9146aeee8445ef9ccd57c748c0c8a637727c447ff7b932c0)) <<< 6144 ||| (((0xf8b47edf6e105ab371a2b67180484cfd182cdb746d81e8b2149a412950f3de2f41fc068a63c1c48c43b64bf8d9d8eba8465085e426e7b343c70a7f5c3e3398b5472e7569a7aa5840d08e1cd0fa79a58c4ed3109456f0ace5384ef870abc6940d62365b348a3bcf83470391f2831dcf6a067912d413a68ed136061f6919f18c28 <<< 1024 ||| 0xdd2845f69d31deed444c3fa1a8cc8b3b887a0c4bc3630b78f5d9764dcacac9dc6a8d7e8b73225af182f48b1244393b3994185557b83c578811fa54396fb5fe87ef9ee5a27f2099d48d9fccc8de107580d9f8e63fc0d52fd69b2a8209780bcb68107e289b46573291ccccb5ba15cbb7d868ab858e72ab7bf94151d44bee9a92c5) <<< 1024 ||| 0x179cf3fedf81c6b4fa8302050fce07401c5c085df09d2ea3d810c45c49942030d55b0552f63af5642647c6bf7f390fb38d6be9cb5115f6663802fbbe6f52a3ce543f00ccbdf8abe6a1fe1847b192893e4a07c787794f3c85a06bd18d1045120750b0253d419d7d8c484018d4d233d607cbe72883b953c7a2f137b586fb0b703) <<< 3072 ||| ((0x350bcbe8a46ea12ab484aebb4ce458e25e2f5912bab2784442a396e2253097cdfc21160ea4eab7ace1d283f1f8472beebb6aaac6ba5f52b8f3a143fd8db69dcd30f7a288fe7fd18256405e5505de7ff81451604ab1a33064162b13fcd0aa5af0710761da5db946fb42c39b5cb7af2b7b205c92156b617bd42f6862f2a8080204 <<< 1024 ||| 0x325390f478fcf4921088b4154aef1020314af9d80d9d730303ae5b04dfb533417dc23bb8aa1d487a82c5130ec96a9a5d6799767b3efbcab69b9ee2b5e1e693dbd0ef6c8f85739e18bfdce1cbcbc4b6638feb129462de018046a504a791da4999357a002757631e936d5f57df08f5dacd2ef19036a7e97cbb774432d1cd0333a4) <<< 1024 ||| 0x1036fc12fcab81a93ffee28a640da31cfada97b79cbb4e08ea0d007b7222bc5cba0e9807da248e165dceeecb319fed642c3350e10e470143231e4eec58afb4fe70cd1738e52e42ba0818cdc06d3186fcddb4506802adf23a202db4761ffb62643ea13577e5be57f4f2a0fcab6ed86c62b4b6821568aa0aaa6ed02048fd63c845))) <<< 12288 ||| ((((0x91fc7115276d3be34dd44dc929d76da068c3c00b51a021ee538a8a514c57bca2408d9240620f7b7e88a8ad52a67157e33bb73116f9e6777e4366fe640b3422a5cda8df1d6cc66ca5b424221df648a1df7806f626c8f718b49dcdc07fc4dd404ca521ebd8a5a76975247f48a5b0a7a2f2a9af9d46bbbf6807a152a0784d3340fd <<< 1024 ||| 0x961095031bad24481adfb98d813b7cbc797bf0601b9ea752806f795aca15fa03364d9a8c2fb9cbc4657c3624bf3ec49527387525b0e714de5f2804e00295c0f238df70188326c4d43dfa36e87c4b35e18b54690e97c5d0809433d197a959281eb0af47102975ca5a2150323f2062be457e90c494dd56a34e564377f57cf3c97a) <<< 1024 ||| 0x27a5d7d7cf2d5a02912ddf89c5fae4388e2b18e1c2218d63b8e87b1206d639dca40affb39a743efd760a135adfb94c70176cb5f8edae497d10487ee6f643b545757e774bb5a097c9ae6b2524d842c9689d56ea2a4a697a5060cb02f4c17f502445e8f3c0c1a9dbbb7247f691de0cf0d56015003023dd0bdac6aaf9114f372d57) <<< 3072 ||| ((0x751d9f12be9110a1eec9c340132e9d1a7cf40d05c78c9c360d47038cc562489f914133bd50f29f35cda8ded73b0107f9d670e6da847998de4bbf799814c1d1e35087d6286df54e350d619896e449298504da49a73c75fb8b49dedda067cec1b68378aac520aa1d97861a378e8b7448c0d3cc2c43f47abda6c558913c5f0e5dd1 <<< 1024 ||| 0xa517426402db7ef45c3a60bf555b809d522e2fe6e80da9d5e60442da7be114d7cbea26dd15d64c773c6b620f98e56eb65caf491a1556d1871392b64c4fcb7eab970858657e2837c51352e9650f660e11541434e3cbb4d6db994da1b0668475fc57ba9e1ab242d23d77c38e726e66834e8ae7aefd4b81cd87d1d18b325968474a) <<< 1024 ||| 0x3828b8d2bc3951b5d7a8eecde547b0aa639dcab83f2d833807c1201199c89d3dbdb7f43ba437f5cf59a9277ae7377d66fb43be30f09e10a5dc630eaa38d4a4cc65f1f8326fc07ba1cf7b13a07e44180fc97538dbb5b8a046d44efe5f8267c4faef58687e53edf11a02bf374d1b3f2e48fe2e57492e96760b6c0e98434f2d05ba)) <<< 6144 ||| (((0x6faabaf8f8acf4a37f2a4f61a4c9d3d8a7ca76d431c1cd116d99d1eb70e400c932f7a80891c5df7b9360245bf8ae09c03198da70d293781468cbe89c9f980254384e6546ec4a984a5ddc3a928f971715793634730460633705d55391eace3f4ad35e324c8ce344e35899e137c9d9e70eb6f20b3c889f54a71656898cb7fa2a44 <<< 1024 ||| 0x14a67ad2beb3653330b9598228575776cb2dd972a30a9ac64ac8c8a0dc23e6896980d8d71ad5f5f400a3cd0d1de5045d234dddcca9d4058f31013cfb72d4fbadb4a2518769ec11bd829531446c6025181d18b228d7d82b11f26639eafe77cedde9f417503bbc16478b399d24a75c633eedaefdd5b6233fae2f21db9b325c5821) <<< 1024 ||| 0xdf43c59fd8177e39b6ec684379715e381c0d9456c88ef7a205ab946ad2a14fdd9b7ab1a5e7f5a08fcbf902201fa1e2dbadb8c89f8f1f19dc96c91c1b1d439fa4dbda4effb1a24b3f53286dbc88be5fe46b47c0a03d1e78e02575aee74b1b6d8885e0956e6dae57c1a87eb2490e90b2a99654520994f6da7d880b7c5b5fb91722) <<< 3072 ||| ((0x1eaf919e9895659537a5b1ef112dc9d80acbf5e4755bff505af5286db630ddae88a31ecdc06d3ec252c26248bf2a56812d014eec1344ee42f7f3f2b151ba7d47f24ad38b5a7a37fe994120b4c2b0900f1c2069378b4db653e601eba3aff0ef3d27090ce068b28f57fcd37d1985536a458669e1e422812316478edff0f0bc86b <<< 1024 ||| 0xd0f6f9c90abbf8e2a722e7213f88c84d96dfb09341a3c8af2c6fc3a8695064a2953374e754df122e28ff784d265e52f3619b78d28b0ffd8b94cdf1a1848655fe9f418335d7dbdab7415673305aeb00c2fb75d69278ffb7184a7fa9c19b40c157c5958d299fd6bb453f9e8f7b75c769e362388d6383cdebf1f3f614d1e76a8b0b) <<< 1024 ||| 0xf993a097b0a0e238485f0e6db62365db68eea8a28e57163cfb5d79fb7884dd59637f69e7a62435893add3b79b67815d7eca814e8e222030cb9f73fd811da016427d226f65f46cf74d9cb48b94783b6feb541a08d5ffca12208e2d9ad9ed99a1ed5eb1980b38f6e295b11c04a8d099d77399942d8f328be661e18fb2189152b9f)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f613637 := bigFactor 613637 v613637 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def v679733 := unpack 679733 ((((((0xb2ea40da069908089689a7995a72329245b01343d621baf1e28b33212b1654e50a2ab5a5ad1c8af3f <<< 1024 ||| 0x261e3e4e380214a37b523b8ee41cb18a9c393367c9776324ce74000dececc2885e7eac02fe45fcdcd8de840d2536eb2e754d4ab676eea7451cacf4c20c5877defe46c1eeb5c7124d6036ada92244e96394c48fee183ab9f2f89053472efe13fb22a771f3db28e87824fbfa3e98cadc331f5bde10ead65f25c6b190629d4ec192) <<< 2048 ||| (0x22ce3e6c1f015592458559f79e8beb5f60ceb04a030d225ea3268aa88214ba5605ca57700d6c89c731b4b86ccfe4609dcef701df158ae6bce2ab38c4778defcffdafa0d0519b6c9bce8f7dccd2b2c03ed9a6764fadf613af0f3329680d20ea4e4c4dddddeba131bdda7cf153bd72bbee37c3a8bb401596e7b4c6027917e4215a <<< 1024 ||| 0x80d4a8be90f32cb0b8b3b26dec5fd0d7606ae438a65b60f59fb929f1b8ccbaf8c64d870fc3d9ec61cc523fa91fb63548f1db4fb060e191f9915a9f301a03bec1af5d4914799a59f8815a1caa02a4d2054e67f1fc3eda81ea5b8e5a79d8ee5351254a69952c34bc2b459e29fe4ae3e8249a5010291f949c83f9539de85332460)) <<< 3072 ||| ((0x99ec5526a245d9e2811089a3ea4e7cd92d2e8c4ab3c9d217835d04522ed98d0f08b9f6c358af8d5ef4c865998ecf3886aaa6fa7c604493f8501f1d63f0947389bc6d813fe89e14c492fb4deb6a6886abafa896fd81612311c60e07e12f2b0d211d27bb50f3194d9783585d04e2dfdc735d3adaab9127c9bcf675bb41cb6b6802 <<< 1024 ||| 0x3465137e4c9e453d29945c827aff79d5b0b0c842c2e67d1099433c0f133f5d3659ee09a6891c41fbeb9c0807f16e10d967c530357279798a81eef1909bf74f25cc29daba19ebb7af633bffdf68c21ae7b07234af9402c2c1ea6aa18e318f118863905313a4d5b1c2a73715acf9071df28a04cea906828c69cdff52cf67401c30) <<< 1024 ||| 0x9a4176e22972c689aafdf9ce0f0665fa9d10ccb447004947173ae42ff8de869ef11c18a27794865582d9dc701d7c7cb294c29ee30a1a639e60dc267705efa9a3453718b1874d0ba782899021f2c77e02df0b2c7da095813f51f09f623a5f650dc7bcabe253b9cb129a26c3eac3a0796bde4724a0af57368d659d61052af04b98)) <<< 7168 ||| (((0xf621da775269e553f6858a1ada2dd1bba58dbf2d89492ce7b853d96bb5792140ee82e5feef6bae935bfa1968e52c61a503d49afa893e8779e401e20c7f4c6ad577cf85cc74333f654b4ad6973d441a6bb579d418779307b6b339c0a359ce4af7949ca7b0ab3f836c19060eb2a21c5712006017103eeeb6b9876f9c4db8be624e <<< 1024 ||| 0x938501fc2ee3b6efced3497db1bf853304e878e36fbc013611459368ac532a75bab8f80bd3b17ba2a6f9249cbf74e1b1296ee8be659064f9b0fee60e2ab70f157068a4295ed0716347cd3227c40f3659a075dc574296ce271abd182d46de04bdc33b0a07770a477cf5e33f280666f12a7491e05dc0f8a28edfa7167b9411a199) <<< 2048 ||| (0xea200a63147ce1d3fc960e5f9fd1ff01999a329ddfad61b11e84e5063f21ff5fb5335521a00f26b187e0fb2b6f8f9a4efb56bd7826e96ad50416cb10fd668ef2600c9a654e36f6223ed013ec68dcbd4a10ed2b5beb9c295539929eb9083a110d146f624023b8b423624e9d80032a8c47518157f57adbaed742da96087d7116c4 <<< 1024 ||| 0x4d028a3933f23965b2ab30df1a84efb371bf3cc625c205b9f241937eacda8887634642db7e106e0cd309ceeb908d3a808c0b994343b2f55b323acc2cb4ca07ed6ebe0d5f310223a04c34bc6346434c0d8c63d3e62c59a638a86e24b759bc010e7c837baf4ebabc16523cdc3e939884a91b91fd6f702d7f539a16ca0e64fec5ea)) <<< 3072 ||| ((0x1529f5536a99b787cfce3df572db6285952981653c7b60920b07e0182628deb03ca6906bf352be8689746807012b29a65450b0fec1d44353f44f0751eb4e0ab2b094f23400e36b62f122d437034a92380065942e25e0ec0a932a7f2a51ea7aa2d9a3bed1374d14cfd8e7359f7b427c5a2325a0f08081cc9a45e7313e5575d490 <<< 1024 ||| 0x1929c12ea5a169efc88dcc1436325eade645ac395a2b583b967caaeaf92cdfc68628c677cd1fbba62bd8141d3589af1b86e8273db2c010947c0b396e716cb48c0ca887e78898092c338d76adce22e93be1db03cd45e29696a46e2c4afd8eaa17463c8fd14f5fe57e118887b5763737afacd9548483f1c5e4210c48c9d9a49d3d) <<< 1024 ||| 0x29e51deb7ea420f749a22e9c905c5dd3692845c82ecdabcc25402ccb150a54591470a7cf48691747a0f07d970c4b26eb753be052edce31f9ab91ee262430320881ed4ba9beb893ee8e2fd87ccb17f12f32df90c1d69dba0cf015f4df60b7ac1673f176b181ca8bbec5edccb992a43a9a5f7974326ef29ec2210304073be5d865))) <<< 14336 ||| ((((0xd07adf6a1651bf835606fb5b4f1f9b21d8b99aad1c1de12c3bf1acde127263795a8852d7a3611c69fb612187a18d84a9a7f300bb9e05e5a2a041086917beb67cade6489638a488bbfd395401624d7d39c86b1f30e42f6e5e9cfec03f091012fe1195e7f5949380a1d200d9b601d1227073d227504a9f1ed339e10668bba5b771 <<< 1024 ||| 0x51f4edf5d5283107810108f11bbb77c627f2551b6a68caf3312213ffaaa4fa76ce735bfe66fd8329cd0d2988dc452e894edc9c0d17e8fcc158df51e7a60881b82f1c6d22bc873099197a0c73863fa03e2ab4deb253ffad538940bbf0ece9dc21f2103bd8bb0c584c9472608ffd4730b702b57152716b9c22c1ca5b50f20e7812) <<< 2048 ||| (0x5d7c0427a5c7449d0ff5c9b5faee297cedd121e5ab3b4fdf645e20c2052c63a07fdb7d034531978a7ea0992ef4c9b9959552afb77344b9df07996921a561735a495878f9a4bdbccdac7827a069a1f50f4769ee03ee3b1021283f40b245f13e77ba053baff781a3a3f7f27d61c41016531d4369aebe2899aeafd2fe60f4154628 <<< 1024 ||| 0xeff16dd2662c32ab7c0a93e434e7ea2999c9bf3f62b74623063e89fc94c748987674d2bd84aabd5a86ce18b6a79590f9536cf628440ec2724de3c7871b6c589b31c774b77c0a468d5200d0e1eb625626f356d7dabb2df82ed51bbe4ddf825300d91fe6d7c3af256dbed8523056cb17268ef83ea0beb5f647ecbea54fb93f7820)) <<< 3072 ||| ((0xfdef1ba8bfa5c1e002d2402a01e9ab7742cb26e2a4ac7542c40f686b2f7fa4460d63041f47b90e58f59f0d744307ae389f9106920bd38ed061e9c9091106632d054d36714a07d181fcf08f992b0466fd4ee091787f407f4917a7b9816a0c28c4426f5b35d4470f248dcfc994d6e85c90cba992febeda6a41577a2f81b2d6792d <<< 1024 ||| 0xba8d0f82cb4a25481cfc040f5ba2f17c7c2c882ed98ecaeabcb9f828da5457034e9d52a0ac189600e95611ae45adc039926b8653c2235c27bff3e61f634b50fced7495655eafb4245d6e5eebfa021240f7fab08b6db3519ef758f64f6e286fb8021e5062f1a57ac4c2bb2d51733d7af7967ffef0b4a15194af3f5ea3e12324e8) <<< 1024 ||| 0xf77f57e45691077851b09375705ac5f8c275036e64175b1c7949c45b2a052d524c9b80b4c69d9e37a0b19ac029d26e9a172f03f4980ce07926f81f5ee269b675c0e1c8b218b160f309cab92fc04f57b6262af8c6022c37c0e2d53017ea7146f4692e1ca5c72d49510138d6ed67545c7c7d34ad14e69c8ba24d7b5b84f536625c)) <<< 7168 ||| (((0x767d6f7130ad761d76eb746933f2120e013693416ef3c114c5d2c94ef7928250768568851e403536d9437831de4be93705030b10ecdfe2a1d66f21eddcfcb1dc3adec588151620410b53d2101fbedc26e32106dbe430741cfa521326c059958faf83707a874250a36076993c208a584748495eae1470b64591dff09ea4ccade4 <<< 1024 ||| 0x200f59f32700602af3e418ec79e4887cabbc805c26e3bc947081f369b877d196eabe7b2a675beedc2e9c89a24f3a2ce2e779691858bcf99fc3837d93551bca7df09ca75b53da477bd3736e2982af2616b07f47fcd8dd5989cd1216af207cfce539b0cb39095b1ec0448309b3b3b9b204db9616a74feff837cf7eb54f2d31a8a) <<< 2048 ||| (0xf6addd996f8199493b66c8fb849a7cccedd0d18d1a4425024ab1d9e3579b9807d7ef7a63346023919f95732ab8ef4eb9a0732e7cec41b80c660f9634560f32c2e801e405063e544094793924f4f35eafb71a22a8fce3d363489fd15dfd219c1b8e4fafcff3390e61938a51d6693f8b3badf021dfef719c3374c4779e44226900 <<< 1024 ||| 0x96f6fd47d81e916ea76397cfdcc2091117110e4e284c4b5bcf0d6cba06b474ff9befa636f0be0712e05746a69097a6f07e4e63823c326bbca223f8a51c5bda510eb82948f096a2f33630edd6d6fef2b714bacd20c6d5748867d3ae354c05a67a48b35811bdbc7ac4a25e8edf4a91572e4da3ea3417a1c477729a7b72c8de1f0f)) <<< 3072 ||| ((0x512656696c4870ac2dee17900b5f032c70b43be62b08858066590f6020204d06df3b968201784ba3d6f7a0874ba38cfe40491076054634bc0657578ff46c8451f5e2ee2838c60163956c7cf5e31b7769c81bc86f8e804d5df2be0b4e38aaeaa4d45c0665f1f4bcd7176a690b0d2985f8154e3a53eb6f24861e27a37efc712b9a <<< 1024 ||| 0x9a159c46bc5ae96027c25256e719b0f66e6fa563f30761aade451fd811204d3131a845debc20c90ce380dab619dca30dfac1646e66e793d09221f4bf8cf890dc133b1276e3ef74af7e63f58c7e29c2536b4ab0ff291388a6a54ce933e2035cad6389eafc9ef745ef7fd8e7d9e3686bc7a2652d98daddc88e02354b0be8307318) <<< 1024 ||| 0x86c6a98c3645b3e743c3054f04003cca1d4cac678909d2f58ffd633179b6ba14cf30c975b0b38b9753fe5f7f3fdcd261cba186bfeea3e7aa4eab397692e16a4bd9433c700ae06f5b07335aea6f2acb93528424b9598606a756430dcda56accab0a902744655ced6cec1c6efcbb120af436c8c221e5ac7b5dbd82dfba888158b8)))) <<< 28672 ||| (((((0x77a8ec75cddbc58d4cddad6db75bdaf3d7853e2b130f13d979043d7b916d880decc12a43f91a2fc514a4a6188405009c42171ccb4d538ca28ae98ae8efe1f520a540f344427edc64eb14301584adb4a6ba93b85ee6c9dd02f1e56818b913f1fab0f59a58a79cd500dd900bb51bee2e8b875523b11209543871ecc2a6f776e729 <<< 1024 ||| 0x7109195d46418d30ef8af62d57e1b4e7d7259a7b70e831d35d1be20bf879178d0bca844c6e6804b3d992c897678303028c900afe831937722863940e0afa72e14dd3bd11872cd8c1a8b59a05ecc34ce58e689063d83e94af1bf8cea3fd00bcf95b497f1d58ec3f6efe62e10555f1510b74ab6860735911a3bed8c90c098d0c38) <<< 2048 ||| (0x6c2f8b8ec45af6a975ae19f58a434692677f86b35039036378ff601fce5132ca9263ea91592c49e835da15aca88fa1d84783d1470708a84c31ac3e250c306a90fcde8627907e60f26d47d4d1274571991b31eac7533eae85bc45251d216f50595244efb388297785886c867d6a45eef4e026ccbd91b13c035d425de51b24fd1b <<< 1024 ||| 0x1c1771d37c704e5b28409198aa646897ca39d2ca72edccc3b1e64c5ab671a6362b11a89fa05d2341f36db969d0b68bef6e68d12893c3ae6acc23901912aaca435fea065236fc4e1bed4625973116d42da22e72555380e4bfdb0bed834efcda61ffa32aef5b9699e48c35c00e459555824cf4a3e98e92f9de0cb42c1e7cd5bc43)) <<< 3072 ||| ((0xfb72a4505512dff2d9646fea7cf01f7c289ee2884ec277dcb4479dbecb6ae9e5231cf0ce846002f4244edf3b1815e49b0ac6d221c5c10d0b477320acd868ba9a3bc00ced196789f4ef276952e34c02e2295c64ba4a250b1b2fef31709720f189b2b7cfd7fe1e09f36313104a3a0baec41bcc4ababe59f17235cc84382b22e498 <<< 1024 ||| 0x6b75640b103442eb790b786715aa169025387d00daa2d64f51e35a70001259bf9576624141112086963dd6c8926c50be9469df6c4292b27d1572bb7a526c99c8f2daf8c08f206cfb2f6a662cc3802b5cd93240f7a02e9940bd1022758238b2cd42f45e10e2fa7d626a2b268134ae60400c41a2a4a639863b101610a98bbea1ca) <<< 1024 ||| 0x88e8743fa2dc89b29cdc2c72121bea1848f72f6d9bd7423013535c1a887554866f8200b513cb8023a91bba3cea23a521f061bc5ca55e1e84bf162a1c0ec059852ddd66726a1c48e603862fef9d9cfe024605c70ed74c3c7fd6d22c2a249815d341b91e48e66d6e72479ca142512df84dfd098fde9c3cac8444e497f4a0c3f221)) <<< 7168 ||| (((0x563e0015ec7f8edcdc9347dd381acf741f39b2ebfa59c2e8c6b0a191d04074e2420d3c445f9fdcdefd65761ac39f940a3a213124154c1e0f10f702dc4bc14654bfbf6f32bf76d4188555c903a5606b45173d6a54c710769649ccd2faa6cbc04d3a910b1f1bc95d42f29128eb6b48569b551ebc28092f0465f69d081e0de292c2 <<< 1024 ||| 0x546d30f9016111a97390849da3ae5a51e620bee24670e12eab2e2926ecc3290a68632a5ea257007f0dd1ada9038ef737739c7d46dfe5c83ce9e8a440cac0c26649ff0cdcfde10db0a61dd7c8eb6da971fe81ee79496bd6d488fe7e5cffaf56e06244e347db95846431302f8102fca8c483a492d5e1aaa650baf4392bad4c6357) <<< 2048 ||| (0x4edb8c4a393365b0bccecf6a39f1233ab4b7549266e18083c5966a46c3a60b5a30e6e263465be1632fbb69f854f3caeeff60d8a304bbf4b88c98cdb2d67cc64e51b0a0e5a8e8180b9c29114dad3c2ad28b514fc005dd9b86172dc6d51d52727a537a765074418047502159d8fd24e8a1caad56799cf8dbb8948c0ede9d52009e <<< 1024 ||| 0xf28386aa4b2467dc498c837068b1895ea5bd5dcef264e455d124e6b3d5779f3fc989f5f9102775730f76543a8b90dbe6dc289bacc3977aa2663ec93305ec9ca4495563e2879e07b1fe559f3fd85ee33a738c6f7ab62a43c7c4fe0a12bc414e74555cd68f2a796cedf78de9acdc50a2fa8e5316fa66e8ecedf2c1ad50a077927c)) <<< 3072 ||| ((0x47a5c52e9c114117aa160dd79c1170e5ef1b77261802957704d9250099ca8f075eb1f601982ece44aa45515afbd242529fccded8999810c2969942aa174f32a95430bc8a82526d5c6f95e7d9202fcdfc3aaaa5c93e0261c444a11f25082fb5c0cc582e1423cf10ff0ecdbe10f8a66fdc1184b04da6bf3749a1a8a4821b2643b8 <<< 1024 ||| 0xd59645ffd90f5ebdfe2f2c076ed8266981db1c7624ec26e6c4d5ac0f602e32173a61fcae61db34877f64c3582cd68b83a219732e1c7b7afc9e95e95e184732b511be53017dec55d7ca4f4ecb2574f04d910b793569bf6658ccc556f55623248abae638ba2c3d123b11e430ca94f40403d9f1e7b1d9040cac87f5dac57b91eed6) <<< 1024 ||| 0x9c37311bfcdb802fe8b723c855eb5cbee1b77bdd550756940568a74dadeb8280c70b4ce56276d8168531c19873f9795086694e2f1d325789016776e9977f86f37b48ea851efcc40dc9d4d4431e0ce659bfafd7c01175b49a29c67a5d58c21f6610bd1392a01250874fd3d88318e5a2fe8ae21fc7a5aba90d0524d90ba08d0a59))) <<< 14336 ||| ((((0x342ac828042175e9a1bc88a71ac25ae366d957a43104f27303203d563b2321d5969d3ada7c3ee99ea21a5b9fdf3ddf2e0a970cbcffcf3ea39755b2b71605a5d4c8c6f9cbb65b19b25ac821d2b1a9bdd9f9b6d829ec35bc8c66ce953609696365e5a1ae52c995e61532dc2698a03eb52f5e102061c507da3bebe023e2ad7ae35b <<< 1024 ||| 0xa1aabd212852401922a9ad097a1f1d305d88ecf7b42b2e21d7d5767b07100c98e709ccb5aacc0ed4b455f91d7d6bcd3a80056e74380b56d01a12d4bc05664d46112468a40160f5346ab2c22b148710fc181feed9765679feaa6b959ee1c83442167649c0edc3b882f65d2275dcd5c553dafd7b5efa86b0938b76ba6a0f0b7d08) <<< 2048 ||| (0x3cbd0d02f17eb961703b41b60b951b8aac03a35a661e6b6d5185e4e68ab89191b3661a06b210d7ee0dc041b0561e8a3f2d52ac1f48b8df60c1db6cff2ff8d6fc3707ccc1f0070ab3a27ffd844394f35a820dfa4f924b5d45d837de942599cab07ac9bc166deb97eef938249eb265d7bb498edc4e50534e03481528fef05274ae <<< 1024 ||| 0xb9841740cbc47e8a6ac38e22b4b88df2110166ddd66b46cec53182ab31998d96ef07ddea8d970d1de1e8a48595244dbc3f8aafa937d3dea346f8293237a82ba74c151dc7338b489688afa329bb03a158ee62882f3f56876065127d6ee7a2dd4973127e0b90a112b908f06ec406bb36254dbb5095b85113c9e42d6672fe376bcf)) <<< 3072 ||| ((0x15d70efb46c8fea710d9a024540a9b4b62e4df9fcbb3e520b8560848b06293d08bfc9575929ffcedca0924508fc327ae554d8460a929a7915c3127a8e6d6a76fdbee2107e4be038de2274e0d599c538f48aa3c9750fe34193b78e7f80509857d402910f474d5778a81bae5929b602f2a59687b8087f10d25c84f0d1d0ad2cdc2 <<< 1024 ||| 0x85413e49cb2553fd2e8dab4b9255c418a1b5ba2e8e17cef7377502c8c1c85d9dc8f0ce93ee20d437f70b72c1f1b1fa8e85acfcf61af74ce0637a42239e04c341e478e097955682ed7cb25b2221d6c6a9384b2ae81676f26a78c00373a844257fe607a7e867eb7df0e8c0bf394a012ac65fa51f0a4052f9517ac4906e76729405) <<< 1024 ||| 0xd8b21b0f65c0ec707f6d3743cb9eeec8dcf13fe41c0ba223be7e43c057e30be4c7ca563a3a3dd57eee75ce542160d03ada05b0d049d28f2e8163083318c13d1dd10244082ef3ab755dbbf80a9d9f4fd6c6d38d74aa6a6d0c91988ca42b83e7bcaf98bcb1e4ac39fbb9dbeb1b607b603c674a1a530a8f691480a38e78bee27965)) <<< 7168 ||| (((0x45fbbda0332ca019767671236db36f0cdaf29af5ab9dbcbc3fad060340637437b66e95fe76c215dd7c5a64213eb7e6e0b31e86e1b0060b859ac41fa674eae4a53e8623c6b00f18acf3e778f93dfe9b3c42f0d7aa8d680386d7e32f58615b0428241d2ccc9a1d25f232541867efbd0994b86409e425a16f2805539107a1ed6be3 <<< 1024 ||| 0x8ce4c962e271f8d8ea3f84153b155897f0b141ff9bb4a681349d50cc5fcf4d83df48e7b5977dcfec3e8d0f90d9e5a9e8359d58e55d38568e08ae6b031b5537f6c670523b5463deaa3db9f79615842f1b78fcbc61e3a4fa1533b2c82cbb2793b40e9d8ca2872c1eec16d1ec135ce05fc1e4377a0bfc272d9e84677ccf3e557baf) <<< 2048 ||| (0x2864acd07128d583231cf62e5658b10e8e4b70ec316554c3b81809bb2ca433e8a96ce721d1b4b3f4c167d707546367a6209138bcab1f263853d7b252b446c2b332c2c6636182379a8277aa6cb4f8607a8f5b4777853283623de04f9a2a46521dbf7d965a1c6e04ca256210a5bc8a98fe2c0ce594002ec59446ec59bd2617e59f <<< 1024 ||| 0x2100dc4cb0873a32a1e67d6a1183b7966df81c8b44e488e6f0916ef11833c8ab922d86e1a44cf25cb4ed9b583a0a4345f62c91f3e74c4546df1746cab5d79fda3aac24d80013b3787184438b5d25ab1ac1cb990cafbcc00cdc3bdec6e57d459c755386d093a43fc96e5a69732f833b1be8db78ebe558b14eeaf91fdf23e10b43)) <<< 3072 ||| ((0x341648f9c5113ef6f00835bf52f796a60d5cc9eb96c8ff866a41aef76ca3230ff14fe9c4318a0f4272e6e3a20bd5edeef87487fd609b1afda1534119cf93b213ea9a96f666019ac3fc7bf9ecc9bf46461bdc8a89aba76b8612622a5c85006b2ec136f798cab2258f45af8b71e8029d76d460f0199c1c08b3deb535bcd1a26d2f <<< 1024 ||| 0x2ddef35cf88a86064d22db8b5321744864a0adc983693a8755e6533fc2f612c671c3465219c6fbcdebfb3202811458389d1ddfeec35f9376ebe22988737c108c5928ac6c56ff6dc524575fa0eff150d42c8a0d6f934d3dc4bea97cb7c8d9b075f761a2267756f1b2ef647cbcd35ab67b4c94f643c598dde118521acb08ccf785) <<< 1024 ||| 0xfcc080ecf76426dc322811030df1a2de8d9e68bd10f90d131d52456486f64a92e4f65164ffd1ee6aaa9e5efa0fe7a262ebe8f670f7fb1aec81fd1bb18b3f660bcfdbe7a34e6fda098d158701428de70e058faa1baaeb75c276bcba1b6e72956fa099245974663b5016ce2da0eada4c7b5c636288a0a8701ceca200b6ea03cee))))) ((((((0x9c13d22f632956c6c83249fc576f6b07944c215b400c0bcd29fdbeac84d1088d44b0e3a0c1352015 <<< 1024 ||| 0x10c0c8043837d318d1b7dedee3e24a8932dfe5697523ba3e4ab237bcaae74eb143689d04c7554d4dcaa4980e9b61b29efc0c37de907989baf95a940563602ba9bfe7500a06b776d6746174f6196a8cdbdd7225b7628b429194e8dc24bbabcde5a78d20f2d42a45e11feb1576140a2a3770a881862f546207462bf7c832d86d80) <<< 2048 ||| (0x8e34445732de83c354940f160a60abb46470dbc41fe8b7d73c523803cbc092831615931a1c6e67daf9c621abe80ba2e30db27ed947fad81226c27727fb44e94f731b28cb4bcc6960a5bc1ec4acf2b89646f194c516cbafd2c758b87ee1fecb90a28cf5d2f1b3690b77123c9565e57321d8c9056256d5665467c7467953089ed4 <<< 1024 ||| 0x55f765ec4ced49885c90bb86fdd8d323cb714b56e9de8d901f1295e2958315ce3cb78e783964aa3c6509a45f0c4d88931ef6489025f17d645f3710b279bcbad88cae3a18296c4b26b23afade4c20fcc6bf1fe10a8d45aca418c7e7f91cdcbd8eb805bf54db2a9bd9f3db146679a06c7920989448b3c6561cc0d43e2e37cc634c)) <<< 3072 ||| ((0x441dd39af650e145d5f778188a0c242b1495d55bc95c80fd940924ef92373359d1d3028098cc8a08461caaeb910da66632a380bd041bf7eb9eb5b5e126becf21eddf2d01e911726c347e710543bc1caa0227591d8ed334afe551ee1f87f33c361f390e8c90584741df857e914578139866d5349867e6c9cf6f25715cb43488e2 <<< 1024 ||| 0xcce5345ed062caabaea7d5427210ccbef630a187d2b1fe6a63bb3adbc6e19b11d26c0e25edcf9f9ebf8491bd0f690b27abb354a70c7d02146485dbe498debf0562fdb28826de82e65cbb78dc4222c5323fdcaf40a7036f2150559ca7f8ef0bd507e1cb87ce3175ba44197dd6711a50bc70940a6b256bfb41855987426580218) <<< 1024 ||| 0xbdeec8cbb6a0a706aad06de2716a5ff4a8c526121e2f7e80d7c09fb737f3a2b06d42d98060978a1c2ade25afb3630b634e7e814437cea758681092ed28b38791237cfeb06f47354ee824cef9135347823e34f1dd81c7b89b93310526c6031827eead5b46868eb577dac2e100975a03b8f6f1641dcdfc9df7b5f8e73e739d1fe1)) <<< 7168 ||| (((0xa19b8fce3a0cab4abf715e6d11c48abdb31b885bf79d80c341845c0127eddf31c1ca5a5f4ea70ccd59b5e25a8d89a48a88c6da34b34286aecf744f641208b6312922334281921a6ed5179d754fdc7a543634a8c8ddf9a1db3ac3adfb80c634204cb6a636f7c678f536bb1692cdfe600b4b37eeabe83e0b14616855fa75b1396f <<< 1024 ||| 0x985aede7a55cb36e608b49fe77fa14c0b0fa5481e283d5a60e1e2c68bfac4ca7fce2dcf179909402d57c7eab509d93ebcdd23326f89f70fc57b38e2811b15b46269b6d16d2d08d1751d38ee458d5b2e95a17910833a0f6e87536c8cb504bcefa148f0a30f25f1baec1bd3cfed71ac018a1da4e1b97628df853707a66faaa2a27) <<< 2048 ||| (0x7603ff0f21af4c3722afdaf5e7b5530cdfa6b707ffa1ec7965cf8e48885077204fa88a4899126bfd3f8730e671411a5143a12f0c72645fbca8f5a154166829a42e21f535d5f8caa125e44defcd42b8c3ac9d6aba5d306642f7a23ae828a9782c8d8abdf7efdf517157be69762afe3f26198bf9a3b88cccf36964aaa8c0f4ad00 <<< 1024 ||| 0x24f89015c37544d3346716e6ec56f4c15c91228cd593a2375b819c0f40ce6c6e887e1dddee274f5c700b10ae61b90e0d890a6b4cbc8ab0b56e2fc889ac279a5542788eb1f743159396859101cd740d4f304aee58fdf8d9f664b3ba4df1b983f27b109e47ba333e1be2406ab65f6f197f1dc7afebe505100f7e3a74f33bfddd13)) <<< 3072 ||| ((0xe2635d82a23f9b74dfeecc686b00493d239a76aa218ff17d46cc6cfe89a22b8b89f7ca75194b38f6fad196619b636f770aa01674bb155a9ebe3b170e33cb8dcdc5090385e27cf616fda3b77d762914bb03759aa4aa41d8a2c028f7f1694c4fbfd0de5115904f3c7a496d5f8fa1c4f5ab1e6951109d2e824aa97105f9467929e0 <<< 1024 ||| 0xf96a6966dfff55e0b7fd34f3642f99de70f593907df3dd1ac519ead5cb003a3e0313f754b306244acd6dd0133d30db947b47950ca5b8be1209a8d573beed6632cfb123dc7de2cb5c8120a7ca563a42993c901da427ffc5078e939cb286284cb6fef3edaca630140d28368320ce7f5149e7d6d78338577037207be5a10669e910) <<< 1024 ||| 0x24e9894f5bc28f154d43b4c6a85269269d0aef933d96d7b38d3cb7b79ce8a5cc0f1969ae59a40f7bf1dbdf8e01760d3adf5ee794d1e5628e1dbd18db8b77e67ac288f2d8b9be05625f23d09579f46156772cb0d843e22199babbaa04fb5d90d3fcffc50118bb1b388f842830e1a5e92cb68f2c8ea96f86bc5033e5955b603ea7))) <<< 14336 ||| ((((0x7656a6a4f91be23a798343b6d8d12d64cc79420daf7bbbd9454468d9fb7c5f62103c3eafea4b2cc0c78b9cc7aa438604c8efdf0da17f4fcdcc082824a7b2b77affeb4cfe13871e8ba9e19f9a73711e6423498abae2ad8858bea0268b18cd6a5c37081b898bdf5e30a1cab77476b8de76211035731c3d97a31c65903044006c2d <<< 1024 ||| 0x6a11307624cdad2f049d582c6ba58bb29ff3f6744f5a866b5d833d72aa2a9d46194a4a10f4280a58b7458bc4a790c317691ac510d045717ae8a0cd6e6451de0b4ab42e4bad82f8ddbdfa3f20d745c114cb47765d8387af221d814536d10713f8e9b391768ccd7bec0093304bbe21a3a9534c99e5f69904cfe9c27778d7f5fbf0) <<< 2048 ||| (0xa436c46439f66127bddd3b5eeb141cd9733e7098db9975f332a51255ec7d04b17e32234e188fb4b14fbd065ade6da0f440668d5446cb983f23bc85481596531c46e477c770c54020dc709b233b933f7fb6a26541e3a7846f95f25ed5ad02dc812196f26d39420323ad8be2b56488534034cd99eff17fcf86537d635b8f8915c8 <<< 1024 ||| 0x30815e2e5dd51067a274ac37df3aee8a92e0a51bae1aa842364f049600d1d8bd2112dbf8cee4b2722741deaaeaa1c71d41a45585c9cd2b248fda598a22ee651244d2a8680d44401b96253b7a116fa026b262f1077d52cf7c8ac2c2ef4df03bb7b2d9a5d4f761d602ebe5770bddc27d45a03f673fd7fae21ac8a8d16c428f37f5)) <<< 3072 ||| ((0x832d97a5df3e9e5f6643a6efe41f65f37459d05b58dd195b55ce31b42a4f8d99bf5869ffb96cb19c7d07de4e5976815473e182b4dcb4aced49433859cbac7172169e2cc52a6ce2b79f13eb9b37d17d68e3dd6cf97e7c7148d5c4310efccc0164195f906e1cc5f37819134b42f492c04f770031bdc03ded88f3534405b5676169 <<< 1024 ||| 0xe8f0f78f6b8c7a377f29888022a1a999c433f8bbd3263a09964e117f1200682eb86ea2ad37ed317e9b1e847b1f19ec385f1a2c8ee73d5bf957fba8de26367e29077db2cb3873f5b7c11193e7d8c4527508f1f67cec08308d9183c0874c0c1825727d7a09d06643af762b03e189026745750cef7a7394d6d2b93664b563f94978) <<< 1024 ||| 0xee44b26380e86d5ab6e8a17574510aa904dc639059569c097fcd0600a90097b77fed94444e401f051cf4f19df1070973cc9c598a88c89bb35dcd9a728f5407ee8ac1ac126df7921c59f6d3d2310cde89900cac3af6c5f9b7934f32e5a1d7dc74d782d5ebbb0a1f4da88c0fa780742c11c165b1bad6859b18eb44f2be887baa3a)) <<< 7168 ||| (((0x1faa9ba9685035250c0075d42913f456503cbfe7d9ec8cfd4c097c96323f565d5ef4af6ce6ec4ef07fb1e0a311cd31a99b5ff980ac96b4894079bfc4cf20f448eac6dd09bd467a3955728c19cbb828ad233307760f7121edac17f7d62415d9321c68a8e022ec5c5784d2cfcb0a6ee251c729a120680838eb5dd50e08d287c1d0 <<< 1024 ||| 0x53b69cc779b24dfbf3f29fda0a1af996bbea14b4dc10bc99acaabbdcec6efa80555c6af1c33e2977028391c664fa72c185285a59baa468bac9d1939efe4958630adbfa1403a5696629800961b1398f48355faaa09cc1e9beedf1d4f2aeeccd539712d4a2fb5e04a410f111638cd1edf96375e5c514fd4ec4330f73c77ee0cff4) <<< 2048 ||| (0x91f79da60741e49c295bc736d19de9ee525c92264a17c9f0e0d3272719d18e38ea61a97780301693f8b4d1894b9465abb7758dbc57d3b01872c9a153c477a3ae1ae02b6b1f127756a2816f48f6d690d40e32d04d945927be7d9b6276021c7ef7a17ea355c85f51fbf1b8269f9a0318f38a987e15453d2bd4258f27fe18598703 <<< 1024 ||| 0x22110c6c53cdf5c30d17ce3cd82a52af0e233686c9f53d0acfe1742248ebced1c57914c973573168f279b8352677adcb53e55a75de39c9df341340c8ded0819ccd0ad8441c63880d17896ff5f81498f5e0c9b6204418fe63508ba168401f7df77b4437b9610c4ae432b4e944765be9c13f96633d15dae25e1b1b4fc961a02e7c)) <<< 3072 ||| ((0xd9c9b0360100c60fd9c1a7849ba90ac0e9232e47c9752d4a3c1fdada570cd7219c6065272874086bd3152cf1eec99327164dea643b6cb5f480f55ad2533426e499bdaa6f6e54bbc26281c177bf7cafa0d732880a65945f2dbf5270a9a6782f24b788f546cec77e5af2d2c10e67e0d5c43692015040b029ad342ec0e2995dde5a <<< 1024 ||| 0xf1c7ba00fba4b0b5b17397af9467acce9016be99f2b17dd7912f0d48a5e021b5a24fbb66bb4f05bdb11c736f5de868006910b06ef281e98a5ec5b3f86fd90406922adac3a0b648b3aa17fb676a43a19a9304afe4af45f8add5e29e1ab8e7fcb610c24bc6367a4f7dc2a4c8c3886314fdb1c2cfa2ca7eec381cf48fa3b370cb2f) <<< 1024 ||| 0x50e05eb6298dada02a3260b34d27075b8e25123253823bb3dc7976c46ff086500587c928dc0aabb30db99530748354a1e46a922292fec0820a5e904842f2f42adc298cd6a9bd72f70f6825435b73c2d30224bef6ff391256e3a5ec6d360f2335a2a100d98924d45070177e8481b02ee58f5885db76c0e7025bb6c8bf40543bd1)))) <<< 28672 ||| (((((0x5dbe2aa8f07813a688bfd2d55a559a2cbc21714f79313510ae3304f3dc754930359df3d954e929aee9cbc102c5e4d565689b3818b36ca69ab920e2721afca4da19e93c8d178a9aca52f5b8203ac87aad4036e98680a84aafd5d84539688452f235303b3d4b016c7fc542b422651c06044b6670c0be1d6b66aacc3856b6620c0 <<< 1024 ||| 0x3464679eabf95bc9da59d08de7061e40d90de90679d3080413b77260cd08a3ad3cfbbf32f7201ae45641ecd7a275528de77e99cd5b66e1f43c5407944ee76d61fc1992173305b7db51ff71f7c0d9403c9cda787ccbda23724ca488d370419afd1e6f75408f94d2200b36a2d731682b0378d1ec575252b9b2980941dd20f70bea) <<< 2048 ||| (0xc0030973345f723d7967c4f85121a6479ee4930d3502a50977c7b688df0e4a3af97120f6b4679982200a1ce2ae74f476e48937e233ccc4e9a9deeca4610d039fcb1a7d46f338a44ba16c497ff0caec40d20136016b447253704edc91e7df04deb8c619b44a73abe423505314995500625d0d1e6adab67aaded27d4464598600e <<< 1024 ||| 0xe958f365a9ef05b8fb67c558123a3331aaaf976b0d1d4ded7ef9e13a27254006e3a8e4717e30fc4efb7439ad4a8fe62850f58205ada3011c411650cbfdb76fc18d3a338a7ff95741e897babff2b2719952f6f8188b2a2b5a2edabe34cebd79d2083f1a67d864caf7a6d92cfb89688b0ae1daa1500e5a8d0c73c8c36d356b7788)) <<< 3072 ||| ((0x7f356c56953daa917dc82d444d699708f9234879c971cbe0ecce54f1b83f05e562e83614e2ad11780aff9038fa9902de54dcafeab616288f647279a2eae987dc40d70ad384a0e2b560aa5acdf44f0d17eb8a958be8c2464a52fc821a4927cce1a5fd1cd7b7c26989f0f81a43e456aa938fec5cfee5e15fc2cce05bf0cd2eaf63 <<< 1024 ||| 0x590953bd16757e3d582befc54942bc6415828d6848e12461fbafc8958626afc8f8dac04da2ae0779a2a8d4d3f7cc62ca356f33f89259e6b252c5090050e1be5a1c4c8cd64f341231bd8db22ffcda93588c7394c65e9857ad7ad1663db4190de029c816d3632e158584ea1cc511d8a868c0500155b017d51a145269b3117806f8) <<< 1024 ||| 0x6ff03da80fe72b891abf35d819837f114752f638c4fa3fab5590bf0355a0cc482806c892e75fdc8afc3cd8cabf8f64521c94989da438ce8588fdcd783a9281f0e72b9da35e4992b36e84578b3f4d771f0f3caeb5fa0d0a2ba0ef91abf3af52fa61f5a94adca9002120bc70ee63b2d30f03c11ecb68d2aa43ed6c813b535dbafb)) <<< 7168 ||| (((0x5eab6331825d27db5855ffeaa42a941ce549fc7aa2edf7c75179d1e602e86648e7c753be1f13e76681057f72b4e072170f4495586b2b6ff072bff289368ab8637b86a2a1dadf17ad6fde40bf61432432b99ab6c0ef8beb39fd93ff985904a83578b17fb6a625e826640558742dd950b251e946ebc9ce6284b3c0ee856ac60a5e <<< 1024 ||| 0x3b5c79bc340cea5cefe5f73bcd583dda32990873064188c66d844f1d8956bfd9e07dcd1ef500a44720f9788f2430145a92018d018c12764bb9f966c7a8674ff6a424e2958e06654c899358d14e6fe2054d0df9697650140667b9ab66e3412736c7d40656e8127fa9ad1394f5b371a562322e7580a53088d963a50bef67805e64) <<< 2048 ||| (0xc63afc84955889c51d87e6eef84f2a1fb9dc59a1ce9040ae386439717c7f2d48256e8c8ec73edc132afcd0c779e39f102dd0a63a13595688ff8e82f651b1a1a883add9ee92e0286313d801d9a52121dd0bfc345a8e04920dbeec7f2dfddda76f898dced31e9149ab15a70419ab32e97050ad07f309ff647a5a2391e361edb0c6 <<< 1024 ||| 0x9847cd5836a55ad9dc9c16785ab11aaf78983c3db29edbd53317680356fff78c99988c2a9be19fb632fd058d81710ac16c80bae6f05ea053a3608c928b8f648b8961e574d14548175927d94c57f16137060876b1eb5b9c95ef2fdeafb4c6f075acfcd6ad346227efaf1805a670f0eb1d996d3d22b9e5c8536abc06c08c8fa24b)) <<< 3072 ||| ((0xaaeed0fdd07a84705c06021967e3268332935496bec232b654c4254f8a07f06eef746a6b4751d139d072e46a19f3f48f7c8ce779ef94133b91b6ee6be74c5ceb0c443407ea591b868352d983e0289cc8a8b800cd5aae8a1adefa6a27fa243bf38e09e8c0264d3f8adc0276669ed151e33e09fd615143e7d48eb3d4768a7b1f71 <<< 1024 ||| 0x8e4840c3067a55e2e9b81d128d0dafe67701ab9c9b55f478b861cf562df876321a525efdf5524dc10a67de294ae90ecea0297b467b561e264dda8a98024c6b76a5b5579ac33594986caca2cd1d67b0c525b5662f8a1e79db32241b6c47f7a44a647a8af6030812c2bf48481649599cb71ad318969d260af6567eda2f96bfe780) <<< 1024 ||| 0xaa6983a0eb4bdfedc95f88a63a2f69f19ca064b4e40f7ddb6a3dc20db6a00841454a95679c4fd091e0a1afc7a158723c57319b74addaa6d6798f595eec062ef591a6a56ef0401753a1984976f914dbdd2e47b649302d3aa62bb1f38b334476f010b81dda92df2bd987668afa6e79c204e42a0c004a12f0c9cc2d116dc97c969b))) <<< 14336 ||| ((((0xaeb2f76c1b5b55c235a5a092aca45d19ed71c13ff79a5d701a8e9c3f5f117a80a60123b6be883f51618ce424d006bea1beb6a8f57c68619c7872ceba2dc7dee23b6ac6582659e6dfdd34048f9bf31018f893f69473a60820cd10b5c5cb779b2e42b39f2cc37280195410aeb3055c3a49b005092ea3f9ad4a8b2174d69aa842b3 <<< 1024 ||| 0x1440702e59b4d6bcff9466641cd67e7be034d9c5314e4bf0f7503f9f3c8d9f20fc56780b38b5625f770e5726a28a15705623fb63ce5091ec47f7450dfae0dd5406107c4757326b632647c26ba3b047649c6be29dafb15bab09d966929e6a07634825514537f7df9c3234e01b7fda09020e98e7a5eb5db8c6bcfa6b31120f1345) <<< 2048 ||| (0xfca5c40a5ad868371b9b412e921aa8cf9866a0074021b70a30a524d630759df1fa347464c2c0b655c86058d3a11a19acf1361220fa36c1d39ed7c0978dee155cdddba9d1f1749b6ab62b0275b142f68234afcad5a7f9c8317f6eda48d9106a0f30037dfc6409e004b917540102b0c8076fec37a3f1a7bb4d9772edaee55fbce4 <<< 1024 ||| 0xb0f8fe754fb371da7f83d9b3b8a7ed5b30cae05a535700d908ad966a2115fd7cbbae533ebf5925622273a02f91a1c2cda5bfcbf169492dfdcc27563c4b95e76dcf467df8454f0b792d1bfb4e0a2d5f52907cb3b1c045f49ce0074433dd77ed4782ecb8e14689fab2f40e78efc42ec786aec771b0cdc3c8395c20ea4f61b5000e)) <<< 3072 ||| ((0x69f4756ab0d23e4c629f051485bdced9232211a5c4a1c14daf614bdc4d0780c739d8df2c5bd1e91dfcb63d03f00c5550de1525ae89660a46ebdc6e561f92899cde49ccdaf4308d8007826b2c2ffe65a97e0d368b6f4170d0b6bb44ddf000e4778b593da8e172b5cf480ab95c35b0bf7521441916ff99a0145c23c4b27e43a593 <<< 1024 ||| 0x894989278d9514cd55ca5bd4741fdca4cd55986ca801bf7a8cbf5f329791cb41198caff47ec33737efc2e81735a81f1d2f6fe68f9956a755b0f6229aa8dbc79d4665549726923a640610904fc2e42ce5468439f042cf097b6217f743e7ebb1acea795bcce0750b27624ca34c51e0477db65acf432efc56667378f6bb2d0b18d2) <<< 1024 ||| 0x9d34418f419fd0ed944e0a2309d6234b85feda9d2c4aa11732b0be5586408d3a9f45de61b96de811fbf836a53e9982f5161a24c50b774953219fafc6e67c3be9abaa273eb209f8bd267951e57629b3aa943652f13fa349fb0df204a17a52fa90f818ae300fbb983cdae0dc82e1780e488a94babac9439c356dfb8fe1b2885008)) <<< 7168 ||| (((0x821188ad8f607f3e66cff1771a26e0e349d0da0a3da7e23d6d0d2bc33579eeaa8d91791c26c6078608d9067f607e5a45880a7852a2b6b23fc079cb6947d37cb56fbed8050923210579a6e2d8960a583ea1a19e245dbe115846fcfd5a1c68b9bcc61c26a8884aacd39fa2d755d4fec92ee994abc9f89885ba505a8a238a99b59c <<< 1024 ||| 0x60cdfe176ca78f1b7401987a1af98010f9ff4c000841eb73c5c57a2fb09f43cc126882ec0d4de0f881e9853f154a170cbf0716422f044ee4f0b3e53c2fb2134b3bb8ee1e24165ac33614cec11ee114af004a62279c79f724cd5a2e5d23fa034ee6016ad3ec67953193f80fd228dbd816a9d7875559bde7252fb10634e3b6a02a) <<< 2048 ||| (0xa8f77331c0341715422159fed07ca10b5a5122cdf3b2b37a94183c699311b823f9ff077925d3732e01be97c61e28ccd5f4cf154bd8dfbef9c3e6ef315ce048f773d59faa52dc6ad3ce1f5fff595453f0c23cb20eedd10a85376e972d35a189d6c3987e84172f4d942aec437e799832e7ceb6f3801fafefa8f974e2dffc978fad <<< 1024 ||| 0x8be02cdd9d8bf19ea708b38779339e4623feb4596acc7e0455883551cc396dacd9ccd90b8f683f170b9cba20b8db6e4b4a67b11ddb2a7e1a5ca30cea70e0dde7e92801c0193f9a1326d49b1e4b26e53b2ceeb1b953a0f2672c923988c245feb73735352f0b5ddd2005569b3fdcd2a3dd6cd4702199b66c802ad5d6ef1c4b9a08)) <<< 3072 ||| ((0xc72f808afc77d1a0e4d846908dc22f00a97e0b47d7f500795375e47f16f4e8e2084e6be249d3056f8424616cb5a2b57bbb1d1c7ff40971529f1031a859fb42bd7c84c30b1e3b94f2a28f46da62a4d2d2983164d796841b161752d53f995a400e562ba63e59296e9e46fa92de5a6ab2ab678df3fe505718db160ae798f7eefd9 <<< 1024 ||| 0xa15e5cd84eb772b36b43177d380aeda1d4141fb6ad4d926f676fa6156f140b6255f9ee22c3fd6b2d9537d8dc798192fd85c958bdb28832351a699698dc9a19fe7f4a753e567d165665d1e5bc134d68c95315a896badc1d5d745dfc0a9767f9c7a28cc71f87efc3da4ebac753a4cc176fa2f7e238844fa2c8d6ac1e3a9393b819) <<< 1024 ||| 0xd2ec1ab3c8e7d3ec4cced5ec3c7bb99229efb08499ff573297873ccbed735f7b4b97759638b6377cfc8377b10efda1cc61c0abda20c01371e1437dd9e0a2c9ec79fa55a544d7dc7f83eb677e5503346b93dbc808f35ed62456b319190b65b6360c8998f932f723a95e322c4ecf889711918244d4967f1a5486096920881521df)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f679733 := bigFactor 679733 v679733 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def v847997 := unpack 847997 (((((((0x2cb <<< 1024 ||| 0xa105e9324402b6d85ad26ff9c8c91919d27d1f7404aa755204ef95784933bcab0aff22a076c248efc9cde4beb3fd09839620a19137fb0fbf006ca100585431b6982ac1e997f0d345ea2bf45473253ffa2623851e777207b6da0dce1833b8161dfd60a5cd2d1a1079d3f6710ae157f0fe0d270efe9266c9f75d4750e762ad7f2e) <<< 1024 ||| 0xfcde80583a804c10fb53ccb73f56e22318e6c34e33fe2722774e6d79b8030c14a0b4cf27c83fef2f8be7f856d0112676fc7ae3aac3fccfdaffc4d8f1c841b295ef63aab5819e27bfe804cc91eb4215ab96531ac93d2c91724ccc41bee064a00808c132136ac05ad4e18d1a2673f99a702abbedd6e32a2707654de5e21d4b59d8) <<< 2048 ||| (0xeacc67727b2f9747fa66f282f42c795c03ae0c24e5be1da579a24798cd4627bf7fb8b7480981f3e8aadcd31804e39beb36d68d153f32fe0d97c15d95fac2cb5f30743665e1ba23e02b71bc3a5f3b0499db18e7b93b0a9d027a1867304ca44a90304ff4e30b66e2e9349b387cfe311aa98782eeb0f81780638cd449f7f5ddc1e0 <<< 1024 ||| 0x7eaf44224eef742c4bf15d6f7a02214a3816e6bb21ccbe38ed6f9f6ccacaae7ae5de68fc762de42dcbdf8e26f96a0cce55732bcdf71bfc8471a470e1abf247d18b8b9d350f0d7a411d5a11068e6b04aa109476f07b6a70e4f2be989c3363d98cee6fc7b9f918c450a8d41f5e5f46bab07a58ecd17a430ba1f354b4080c7f17b1)) <<< 4096 ||| ((0x38ac4dfed07d3f1841a70bad93249b1c3836b081370a49d0845d2115d67d90ea0fa94b8df5427c513c04f0bc8207a9ed912c4b500bf395f9d9e2e2c8df56a5e25cf2580e8dea4a14ab8adb1ea029e420ef127ba5beb8b3a5b5625d08d25192381fc645d5d40297e8bd353b68a084ff927048ca8e3cae8f67a19bf3cd0921949 <<< 1024 ||| 0x2cf03a90eeb1d85180709993f18140eb352b477e9cdde096dabebc959e658aa36bde93cd573f957eae2d717650a2105182252cd94572294319988574a828c0f94b46beb331053d0541d58ce9cc4a43e1ed70fe724f2dff5213d5830eeb6860b0850feba854c33f01459cbeb27367421672a5cfdf64d9c04056341ef30dfc1087) <<< 2048 ||| (0x502b4651cf9885f7dc1bb8f75dd48293b94baa6602b9dd6da9c6aa243fbe0113e6a921695ce23e5b627be9b2434071ea17eb100e773679f4ea4a1f899a318ee276044630065925804d38dea16013b1ef22a62b9e5f54472a12c52654fc95a7f88fb8d380635dbee1c2667634347c75a3bd9c00e4cdba5a2021f6ff0e92baa3aa <<< 1024 ||| 0xc25cef0c50fc2997c0e80fbd7e4e6998c6a8d2d3c98b01435b8fd126c2e0cec5944642c17ef4fea1118487b1e844d7f67758592d1235b701da53b149b852fea4b0f5b3e8ba111c5fb5051ede0ce2cf03e61ab246c1ee97ec3058ab6cd6987aefd73121cde42f74ea436c3229e751925f22bcb6f158cdb3fb4fa9b1de80a12367))) <<< 9216 ||| ((((0x735b02ee1ac35d59f8ffa4c4eb45e1353b6ad93aa112333458ae8e5de2e2872dafb6be4d92dbfa92103e2ab0addd1dba3a20deb07b97c6526d42e4fecd9f4d6f39fae247df20d6b75f9d42de1974a238058b46bdd793d5940cc132902608723f9ee1cd377897fd19b3deab99fe67bf156c024b4bd7797742e10492aabeee8b0f <<< 1024 ||| 0xb9c615e60db22a6dfad18161f8f9de0f6fd262b5edb5362de77192ad8c2e4bd5aa8c12b153825a9e378796002b312b45ecc8274fb0b5e488b68df3aa01222a63021814366acb31d8018a560b66af15aa6d2ba5bf366eede23c2df8c5cf75d24f79f274956bac544048cfc55a32142e4a2a86e585309957c3491a4f070fa1a755) <<< 1024 ||| 0x4299a2ae7091c0fe3eaa921de8a11896c09844495e12d5766797c4540e2664aa3c3c2d08f1f45cc9249f69e8087ad44612a1a68ed9ed80904093fbc3e0fbbfc32fd844d05cf4beeaad957add164116bd3509e509f2b5630afa60532e5d116d9671ae989996ec6e453593c44ed55c30b803a96fdd3590b939637e6bf57d458ad5) <<< 2048 ||| (0xbf9e63e4da7bebe4c7b9d4e32abb41b79beb039829b017c35c4d8ad622de7d6219241200821dd4a791272834e1be51b16e766cac76019a8e9de5295a23fa3a65b9e29b0bda475a2f18125cbfdcabf668b7848b8752b830929b814f666f2572a7d9e4b73e48dfb14aae530928b922870b61c2ef2a2e353a62d8c89a5ba7dce8c8 <<< 1024 ||| 0x2dad29b354b7b6e97e572ed221224cfad2df40bb12e211e5b6278e30b8427b10cc2c31dd0852d50441d4007a42e9e3e9f6191cd49fcde0d58adf2ff1d3ce27ca378141a04277781446d6c5c235f8f8dca291d8a68f52bc653f608698f3f401be941649b57488f24d2192effefe856619a6647e46e1429752b262bddda66c423a)) <<< 4096 ||| ((0x49a587e1992b7cba333be0456f5b60b9d039712b3e605d66b60a2e2b702af9b10edc4982422251a2b36468222aaf4437df9f45ca25a2a1714c618fefe4e540b09b06f721a73619af8c0874e916bec25bf1a685ef0072dae05c64b3ae4d6c274d836ff07ebbaeec63fef4e5157a18ca7a448051d8b21e7d6be82fb50fa2c10486 <<< 1024 ||| 0x88d4abe802d9fb84aaca698edb2eba01d8d2fa25320ac85faee43310cc84330038e992302566d6a033ebb14f35b5aa6480ac098e586bf3add1e941e3ca6bccdb56d801c2d97a70d691d0068326d9b7e930c1a669fd5a4e928fc65beaa603af9d0d96cb13c15852ae8d8e16d870cc05744e2a4e54fd3670134439de0ac1696ed6) <<< 2048 ||| (0x3185feb91df4ee594e4fbe89f296e6e05a8e4b7b528bc5e23dd97bc98afd1c099848e46503541f6af665d28f6f695298f61030e80d69d75032188733f582b08cf551265b3c29e6f1f6b019daee946964c59088ac5ff7e4417f687eb805104f15c39452690fa86064f25ba19e7f1189fbe953baa683500c184ecc50276d04a98 <<< 1024 ||| 0x8db44ec28bb4cf23b3e7188a44d8fb0c1babcbba2688f105e93e64a22cea1c6d9c00f493ed8b5e6ff8b43311131448bfc8181bb392de12399a9f54d37522b7788f01d170d01d6597e6e6aea8b6385fef8f23390733b9080979dfb4acb6ec9b582dbb5887369e5750feaface47f8f8c57ba014bb8cf8c59f2445a1480055e882f)))) <<< 17408 ||| (((((0xf4499b8e61cd7d157a0812b3e06f15ab9316034a105335d5d2f74d415cce9a637b9f3a24dcd09ed6d0a36a53f21c4beb37102859830019d0b56e4cce4719f507699343dbf928337d136801f15c16830affe11d3474fcb4fd3325bb0824c46471d820d916c2d42f4b8c972f73b31f3d4781b7250197126ba66590d3103f339ae9 <<< 1024 ||| 0xec133fd01458e06cf2e0c36b5b9e897e2b2eda2a8d5f1f176f1e87d91d8169e40f051a8f25e517a7cee88160aa1069ebaaaadffc050c7ddd98a5ad81a8382d7c2aee8f63739e1b8e37502b6b3b314997285faf756e92e4ec87a8d2081368f7948b50f90b4b9d87a0445961aa83ca94b8508c06c19f831a3d54a16a5b3751ead) <<< 1024 ||| 0x97ab1af1433be150a44bd5fb769af2da16d4c19335dd1efdf15415812407e1b9e48785e4a18c0fcbbe6da2f02ac40e45bb76d367519f1ce69e03bddd703394ebda1fb914c9cf37463107da051ee7d7c908d721563f1b0340336a386bde639865d70b7699b4fd96a274834cf1ec633d9bf48e65dd00d1b744630d4334f9737428) <<< 2048 ||| (0x526623c21034b93fda22327b2b822ec94d1e5119d0d7a4b08f5b026ba0bc2d6f9ac023435db6ef2179c0c7523918fd0fd1fe857b22822d8552145357b8aae2abe4c15727a7d9163e257b2aee9d1c13d509e6e24e141957fb7e070123ad7aa064c629976b2c3d9eaebafe3dd2ee49760c236a13ebaecf70939ae397047f76772f <<< 1024 ||| 0xba91ef590e649902cfc5f6c0dd77d062943f0f30b87f3d96eaf02970cb23131a7ebdac98c0a8fcdd7b3aaa50a58fa2e2a777e173d970e692ded949978dce748d5345f9b5fa5ef4840017d9cd3a7e25c5d3e7230d6f6e9a84118d0003072f4f8707690d8b8396e76448ca3efe586492efbabdd499aed341d6ae34442522c24fa3)) <<< 4096 ||| ((0xdd3b747c88e2b5e8717ee76c6776d0a0c124c54f7cd43f3245d7a704466163c5957531b5b514edbe385eb5cbe6fa9fbcfad867098c1e4b9002e0533640dea280a647073de58ee61f68f94141ab0c2645f29b79951b736e46b8bb984f9a9d83cd348863fbbcafd472bb7268dffc27c1be3748b82050a27fc0aecc8cfd3a6a17c6 <<< 1024 ||| 0x924842fc9aaca6b5fa4a219b2d401164ec533ddfc98fa3bf902898d0855bda0da4a8450679f0660fa5ae1b073fa11906ba864b50ebdebb4b74e0e62e6fa69547178f4d5592c401fff0dc65f02085f34e39a3bd2804f50ebcfa69f27dbf46ae7f76e0ecc2c940b70f77786b40a5bc5dedc2c9d5759fcd67a57d445fd68111779d) <<< 2048 ||| (0x8d6f7fa7e22f9fd51d0844b8e39ab3e82f68019154d343450f405f0241281548e8a2a74c368f96b3be17f9a4574a10af02c6b1079e177c09e0417d2fcd4512e0293e9cb48a7a1e8bd9d2c81e7fcc639feaafc8d8004fa7128a8ef6d402c616c69e8aa52bf71f5872e461b84d2428f61930e109325adee02b96670fd7fda59b18 <<< 1024 ||| 0x56012d2b7825b65e0d3090c252f37dd5ecc3b30f9077a34799d05e59b46dc8f22677395b51e12a93979fb4df9b536f5a6a3ee4cc035fb7c0a9c7023422a51467634212d2e3d000ef8e5e383c4588c2f28846eb874f6e30b6d03914e20d26ee07552968cf4c08d53949c3611595f3b281a100ff615a9b4b52912956e1e4a109b5))) <<< 8192 ||| (((0x2f4281643400e5f234248d9da3b5b5ec5a13a797a487be4e4ffc316237281be2d1783ff3246f043e02a56315c085009b6f326647328918b91717559548ab7c7af5914b292bc2d19a3fd8538020b2309c01618628389116178aa74a534ec8e0f94a8f55f5efbde0325ace4ced3d765778e7d5137e3a51274dfea0b7b42861be47 <<< 1024 ||| 0x30cba97aaa4be112b01c9b1d553b4c52e367e2aca2ae9f382f59cfeec0467d728bd961e1132751e9b9fa75706ece14d4b1c1b07b3738a6ae3d3bfaa9dfad6690ca96730efe640579260d04458be8e7a936659081f372705f0835a65372ff2de54dccdc7de00691f636efab495a74959dfb91331746d55b183df98dd29808f983) <<< 2048 ||| (0x9740d15804f2addf391b278d0bcd56cf335c1b7b7653861e85963d58a07ad5c302e608aed50e744fa1850dc815e8157c2aa57558ce85a12d6c8742de80cef700c6af1005705c1d42633c5262162dae2182f24efe8fca25cadea7deaf980dfa5a8a7437ead498e93a5db95d7198998b6ac2799ae4413eaf06d7b74964f87d92d3 <<< 1024 ||| 0x5dd22f2f7401152254a3bb737e55973dfc9912fba3ac97f3a8f4006ee03a716b888442f6ee8d77868ccc01741d6ad3089d2d06752abc5025ef01f9bc8acc356a0b1a9c8e4b8be0356c2586ffc8748211703e5609d1dcd6bf94c30b43f2a78d74ddaf963871e81f85652681eba9d2267f472cef3e3df20b42f6b9b7fef9d3f217)) <<< 4096 ||| ((0xe2e728e8cc760397e213c5aa9a07ce25dfd94469ee9785eeba2b8f5f38c302edd39259e3ab8eccd0204c8054821b552401b4eef1421b4729a2b7aad4bbc684d5836f5d631cd3690fb05cbcf26dd94e8eea33b653e378e45532301e03de0bca78b2aa9ee0c552de608e8671dcd240e3a05232d64815a699131e1eaca8f41a20cd <<< 1024 ||| 0x83180801bff94ff16e593befacacd84070c5a42631c378fa54a980ae2f08efbe7d698472a722d87be46cdb661c86b27d741edb1565dced9bb35d912491788b10da7f2fbcf22501e2d449e3a20667588af6888454b103e440da3aa7954978e2c6e6f6073f52ef450fcef7dccd4010ee5d60062a1e87ceb5c3c44452ca3f0bcb4d) <<< 2048 ||| (0x6d157ffe977be894adad5834e5891c2c676869d548b796b6231e07c094d8864f3e88de8d0982e0a4b74428c7787fdf03742ae191b7a69eac65f3d333ad0b8dac921ad873abd640c5f5c1c47509f9bd8d1d8b68a7bd786656dac53dddeca5fe11923b151732a9717411af3d473c9e1f680d54453cf1aff1bbdf0404aca2383fc6 <<< 1024 ||| 0x1f1f1c0b66f6d7fd935a091922d26fb1124ad8bca73de4eb4b89e33828e1e5bd2e3aa3a23b3fe6a502f68104aca36e8f86e5f2af816d6d2435f6cc2326be630366c7e3590a793b052e0ed5c4fc9996f59b925e003cdc83e950e51a13febafca74348e42e3483e33f914108b2718bd3c35344e3a71b754bc21fbfc8ea672e1441))))) <<< 35840 ||| ((((((0x82b49160a0c52529abcecf4e50524b2b7f08eed2dec926f6d8e4c14efffe17589cf6f2875039d744159850f6c067fdbc63683c6ba72ab2e7387f18b3a53531c621b9563390c8cbc0768b0d89847c093cf18fa39fcf901b8295b01e67938ea8dc563d711a00d983d086e58d6b2e2f4cbd8c91f7254fac917c453a0881b03affca <<< 1024 ||| 0x2ae898bf809a53acfb04c645213d93ca58bf19cf343ff91c12df11a44b33f2d61039b5dea4bc9e360b79f051497213cff659c08488b7508dadcc2def0b78b088f75e42663449dc853ea0a8ed561e037510b3720714aa4799c548e9a64f8355a3937072a0bb4b80d3c450d3fa8f9502a7d917097cbf8d7b947ed16f76660d8187) <<< 1024 ||| 0xb3c97a6d6e1d2048d944d2d56472aacd48f28f6c6648a258fe7235a29b6e1ce4b0516d493f12fb94f49effcddfd5e2a71b5f7b46938b5b66516f46c004a3808671f499820c1110c9aafeacdaba45e1926a3a6ab1e8651ad96f297c060b64e6d77622c68b26d6ff199c6014c00180e40129c687ccc98d90e0f8807c87863f78f5) <<< 2048 ||| (0xdb84ab370d2aada4165433a46acfb4f8125d7442382640842e21e86b5a1359359ea1e74f2443a3702ca666f94501dd8f335af016be5dc50d3342cea2d6643d41c2345cd8d28ba270df10cb5e1158943a38f2eb8d535cad1273a26622838fa76b0743d745e37328fad65d0519c01a3020fdb5542bc8e53316bd44a463aa8347a0 <<< 1024 ||| 0xe4efb5f88579d046d9d74fa3d7cf00645ebbd8d24d719e8ef4e8f733f7a20e826ac6dfe1d7139b550cb18b3866fe40c01a050c882772dc4533d6e8acbef66e77473da5c504237f8378ef92ac2e520aa078c14582e56bb1f957b2b5d7dc27826d929c8e99ab494fc5dd6867325773b50de25a7b5749453c141258ce5afcd0e6e0)) <<< 4096 ||| ((0x8d1c8a348cc7dcb5f34e1fb2cdcdd1efc7cb56d48d90d6e7f231c326a67a6aab54025aab48a83d49974bf769f757d202ae95220d042c629b5bcaa1aed234b7dab6627860c3068266dc56cdc3ba7cd151b81819123204f60a0944201ba31e579a05c323685aba7a3a2484ffd7229b15a14b8b6d2d6716eae47bfb5757f4bf6227 <<< 1024 ||| 0x7f904a6c0e0656634fa26cc3b322c12c2fddcfc6a0024f8ca38fbb658ea5d0454d620605c350a4716601820ed5431651b2ddfa46d18163116c8d59d9b3573e45f198d69903e53fc78fe014428c1beab87da446497b1436f38a496ed2ef9249ab81151fbc04ecb40f47a024ce635d2d2bf65a80a63a614288253ad0ec369f19a6) <<< 2048 ||| (0x2bbfea283909edc2698ba80add13003498314e0dfb03e9068e43e2b821cc6ded46a02930bc7362e80803196c336c28a838460040ce035828920ae353c28ac38f4582416b80a41fa99235e0d304aeb5e7fe3ac776c231a0a62e880b88e0a401e37fc1aaaf3c154a9db0845d7d6940845d48f02307eeec24610b6596ae9cf61181 <<< 1024 ||| 0x5156bd2fd8eab1627dfe8a41066e2bb141e582411b3fec00fc479742ebc79e0a20de27c53b53aeaa80d9e955d9d2552c40eb55eeb01a2a7f620047560d48b8f7244688a0847d207086b6311a51270dc202cecfe3ed5deb44cd50092134c326ea1b5edbe39d32c5ee88b86779606641c5a8a7036db7951f578f5f6f4fa0cd340d))) <<< 9216 ||| ((((0x619caf322a1b1f50e5cdbad92a48778fb764a49e15cf655dc85250e948aa0d2483cbe8eed2fa40a5766945f74c2f3a2921caa6220923c93a1aa3947939fd27cd00fed98d6ede7f763e51e2efb2e1b54abf84f86f60c0a461499738869693dfaac42c9031272a7901b942d0460a4a5b59cff9bd744c3492d88256c2442f3be1a1 <<< 1024 ||| 0x417cc5485c0584526571b703956b6eb0d32b318f1010ade27a4b23e24b390237df49d8b1a8acd6da6a75e5713232858c1ea532ccd80e102d013cb77f7e4e69f74bc9870b7fd94d1666489122458d660c122a1e1ccaa4c02d1d937de6abf91cec5bdf3ffd6a5c34ab7335e668a2384d12e7c1f6d41deeeb9c0b9c0293fd5a1a66) <<< 1024 ||| 0x1c6b5f9de053be30323742950ddcabd63ff661b23a123dcccd863b4fb85848ba26db6ca7fabc22e08754a810952194a6128f811bf7f2ff1275eb6e3f45966a5efa615a742617e844141a1238d1e51586ae276c24cf76480c8cab788d90fe2ebf9ceafe2d89ec8070f6530ece19787aec806d984eeca1c827947abf0cb870504c) <<< 2048 ||| (0x700c44da71d6786b6743ff60ab30ba011c19295d2d59ffea0b9d688589cc17e8211b37645409aaaaa2c4aae96f057ee4bb51fb8291f4135e991f5b47c68c3b6dce762c861d472e01aa7f40bdc397ae207d6839edd8e9e86923937da0b47d4847da8f387e324776e664cbdb2e66ce9f677e47ede012688a3a2df7f9557e1bb6e7 <<< 1024 ||| 0xe4edc0a916175b3989027677d39bd03254f93852105d4d15f37f0933d082be27dd89ebaffb291c700ef55ec978fcfbaf80dcb1e9725547e46b7f49ee347e8e61851c9a72c25d679c47e3eead403b5e9cf7757d31fd66b46401ac1acd06e9819148230f77b6814b7329c783123ae4e789f2bd0aad4c9b40ce5f94f082cc63ed92)) <<< 4096 ||| ((0x8735d0185485b9ba0c91e26f21d5c9722aee4803eec4964c1c306564c80f09022e2d5c117960d6a88c4528f1642dacd22a388bf200cc093c604c6f73a3d6ea903c5c843259a47959d0e58715c9170ac8fb32d76a118d3c1c526c735093677a81b44708a8cb0f1ce68ad568c675666ce59ac6413d92e704cd126d9afb278b49f2 <<< 1024 ||| 0xf9bdfa95c3e074dbcc4b6af6778551af2f12c2450b25c940139d61163453433aa9af68015a04b5e7a6487a8e249e15208e43682b86d4f43827a7b1a76b618ce8448fe83e79ff7a74161ff291d3f4e1eb9093d45f915765a8305d9cfa837e43ea1ebe7537a4862be5494c852816f74f456f6f6ddc38e560600eeab41878394909) <<< 2048 ||| (0x4d8581ed54278d9b5249d82f258b10436c1dc6cc9b346a39c0af02f1f779b265b5433a52d5ae4a908bde95a823aef4b019e9b2345e1feda275535ae2fd37152d5f5080b81f98f1ae99dadb0439210a9381ff31d428e9d50ef631cab9d53eb0bf05ea7154dd11fa0ed544d5420de6beb9a4c7ebc0c3a251900e94b1486f86024b <<< 1024 ||| 0xf92350a75760a650194cf9f3d789a5787ee5f96e1d0e8df898ed809c446ed81ecaa89b17c6943600181ce76cb039b2b634d9895356ab291278c9c861f3d0514e26f852978df5a8f5d259da1ed62de85d483bf86bd2a043279e1c1f7e39541aa65397b16c9e3c854ef61305e30390417ccd4b3dc80bc43390cf65cab4ebf29369)))) <<< 17408 ||| (((((0x384bc0c6e9ff38a5ece097f0bf3d125ef910be59eb8f6239abb7b2f21cd60f9ff35aaa39255fe549d2721e0571cbc8e2ef52de0cde56e280d306655bfc2484470b49894e2a67203eb46f1b0fe42ebfc58ded64f8e3d13743f3ae05713815804e0771dff9f075288bc0849a2222f03688b932102be55c111f86b33e4ad0dbf61d <<< 1024 ||| 0x582dbf2178c19e9b1d4f5d3d63e2f9e1e12e85a5f74d36b0d57f66b5aebe7440d228d93c55292833be7b90e54eecc360c5e43766ca9856c80e25091e42884000bf048e801ee7b5f55325d28354aa0f95ccf74b20895866370546356e883cb8de18b525706bb746546eb11a361f3c44c973531ff6dbebb62a3f09a947d4e9888e) <<< 1024 ||| 0x6f0179a600c98c03e5df7e5d5737acd5e8955a39934a49235b88f49fd58f5b0481e151f2c5b64491d494fdce7823467cb964813e7dd7ef5def2371fe1eaa5a6d14e8a0a4205dd7805b5d3ad05d9f282f47df7fa2b63196f61f7623b2190750ccfe8c2cd8573c63bd5eda3ac02982e5dddf1c547309bf7705d9e49e0337ce26cb) <<< 2048 ||| (0xe35912c490332c668de1092141994ee79e887a29010e7c4890f053b12f4ffc96249744734e7832e13b8c69cc73f1032fc86a58f494be165989927d7db1c8aec3c62660f90207a1b2a6aaae4edfd8cf5840b8b04084327fb23e691894bd8b0b75fb2eefed68ffc297fef56c49bf3870aa147312f4b7f56c8a1093384eaa3f05e7 <<< 1024 ||| 0x18b3bccb29193148a1fd868ec345e4ed26adfa4f768fa085a19d6c97d225207c64d05be341acf11496f74e38f87893ece5b1c32bb52f6cfb3380ed1d4ac3c5b9a22cfe5a07e0495eda722a5c424973947ef34d6e99cc261424bdbb3a95a666d512c98ecfef33232e812188bc9586e3967baef55e7a2c5a790c65a48215508cae)) <<< 4096 ||| ((0x92d8119de0603889f08f147051c9aceb496f3d2839a1a200f2f36ab56292f5e28838520abdf0775eba0b3b1b0d01523620e62c9b7f610bda7097069728f11fe0ad1a9ddc3112a8e00af67acaf85a8f91ff0196a956ad1aaf050a5f258ec08edbbcd9ee4543d3824c9c201e2d6c353582b65bbc699552c2ad4967319289b63499 <<< 1024 ||| 0xe23009769c7ba0f60e0fe73a185165c3960c2ba3179a6e456c0713afccccfc8ae70a2e6e7a6dfced0a2685374205c8ac10827eb57412d318f06b22d68a82659593267a772bd3d9461da92107540a7e6903ddc8bb8c4a34f238495e768e425683a9fc7fc1eb094bc3aa1c19c4ac5db2d36c95e925256ad6844b9dc5fc9f709a55) <<< 2048 ||| (0xf5042f39b0b177190643fa2665fb3c4cad0eb7d594662866a9ec2f5955660a0f7fc8aa1683b855642d5a27c0b3a8f9045fbbbc8e896d5248d7784349caf64480c28c10ad7da6888a61be24ea8420842675607c342aa2824bd686df5a4f988950867b911f798f7ed0fdc5b28ba457e58e290bf84cddc5600de6855ed952ff3616 <<< 1024 ||| 0xb305dea331a6f2ed9cff61ec6801f84422cab71532b4e163e65f5da1dc3aebbe75e9a958e432748db202cb0bf714c053212f850156c18d7fe009290fd883027e81fe282b53361e6cb84f8d9f412f0132f1c2732f4dcb931777e5a10da198a904dd68e2b48abe063ee42ebfe042c5c80eab7ae9f6a5225af77b584a5d1a2b7e86))) <<< 8192 ||| (((0xedc484ae8bf9e46961a8b048c620844a5fab7aa49273ffc3987e80949ac712297637675abed387ca89b7e674cd89dcc6305347fb58935338d23fe3ba02dbdc49456b2ca319525c9c1f7d597cd1b4db8c7ff571d57145b5946d48f6b5f74a7096c7bf09dff349c816ae9bbf3b8658e7ca785ebb23fe520814d884ccbf01aa3e47 <<< 1024 ||| 0xff243556aa8d554ddaf92b5205832a0789bc14334c8bee1bb8c151719d00ab7c3a2780cfe5242364744918853a4a35ef9c1391466fe30adbbf008bacfa3afde83b478f0363ade0d55c2a52e57ef21836dde9eab231ea7aee5efe891cdfc28d8250c02267c6d2b3368e6735e9bcfcd309f805c95df67c67a01b7f64dd23119cc2) <<< 2048 ||| (0xaddc6200c9f07bca008b3ce3dcc53a31d093d78d9ed8203efb23b37f96ea3a3ac393ab3d927eddc8e7b37fff8524355392724fa8e6131434ec120dfcbf5d740389452cce2ad292f827597922c12d653b13d9ca7053626254566872ac397dea721b6640202f9169a6d0dfcd35874420858daf2a71786c6455101f8cb26df5c22f <<< 1024 ||| 0xc9b692d01a55e2aa8d5bd9085a67ba2f435a29eb914ee3ca965ab8e61b56c1bccdd1de043801e9a34f44d07484fdf800a4ad4017fa33601941c6e4986afcd4b5d095000eac433f7468e1d07a52fe5d87ff4a69a361e44c05254557fb46b070e643e0fd50dff2458afee6b0fd604db4a93e63ecca586f9dd45cb572bd134ac3ec)) <<< 4096 ||| ((0xada8c4b3a3868b7fb2730168eaf59103f3badde3208a7f62b372b7832bf677a68f06ec149291b055c362c122e986b6e0438a2ca29112e17a5cef5ad395df9d44b17d0e7c800d26d1b63a4104d21e4a1ab2ec863fdd1a89b37e73cfeec48fb23584e5535c072abfb3cd267621a90395da1d5a50978bd48d15644868dc68abb270 <<< 1024 ||| 0x5185e47dbdbbea95aa9d8d2896eaba27e974c0d64e35d7381bab28ba8cc213140a3e6373b17fbd7fa460fa53249d93ae9958a7b048ffbdf381a40b185e4fcfa4195ba4fcc11277b562b0ea4ba898b4a256e37e4419c05e86ca99afd9dd605b4f8597eefcbea5c9364f046e648d7dfd1bcfa8e358ef0085e1914b4b6f22a16526) <<< 2048 ||| (0x9d3d553519858d9fcae6ee9b4d30202e49c249e2e8694fb9665814ca766e1f1fb478c6126b6a592be3991dc670101a21407b14ff5ddce8922dec792e8f7e57ddc92e31c65ab3f923ae6b37a96afde7e91cd2792e67323ecf5d21b04ac92644383779ec8cebd22ff07b2a2a20462925fa0c9a86fb1c9ab5b7020570dcb8c6df1e <<< 1024 ||| 0x5904ed856d67d9e667bdc092833ffe61f68577be40088e914fda7a76cdedc6e2e959ed5a62888cb00f1ff72ef39bbfd42377e6e38db793c8e1d6487bd7a45711acda8d8008687bd130e0fea249becd88a1fe5bca803b05086da154fdf28ce0e437d7e904170a21ae57c84eda0d3d625b468176989c9085b5c3d22061228718ee)))))) (((((((0x2d <<< 1024 ||| 0x97759b3baa979cd66c8e9c34dfe19732923f26fc788c32a82d0337866fa8a3df186db299291157809050cf2a94e2e11a29448f8afc17934059ba152967a3ecc9a2b7dd30ac18ac365f44470582a2567d68f36c855465ae12061441610db46a9c486625a2ac3c7f4ff5ae906c45da70cc54bed60e612dac776c8108abaf7e6977) <<< 1024 ||| 0x144cfb3bc2d208e26b47cd6b0201b8cf6a82898fafc51d32a0c31715fa30ef08cecf39202f12e81ab5c3706071544fdda8240e5b4dbb61401a6a83802273bf5026a6f7eb89bcecb9e35569005edf3b50b8094528e85a10ccdbfc5396fa4e73e8b98c2c71f9249f11a1795bf39be1c91505915144b52811fb027d5049913a2218) <<< 2048 ||| (0xde172fa86ca14632f63100bd0be31d371c1ff7ef3524c1ac1c7b2745e0ffbb3a06b1bef541fe33e23b7bcd23e7cbaa39cd20d890f824dc414ee8e813cf99285b2528fff667442bb7db68b927877d4d4266165fd55f4a9c767966d61984a7e9f6c22de37dd20d59f7780512a85a419844185140768a99bb47a924bc872bd6a1ab <<< 1024 ||| 0xd6b44f1652ebe2da223549519957bda98ae80c043502296d071c6fb215c9c620420bc08d05f9e834c7aef75770b94643eb7fa0c0ad7e29c5bdc60afe81f741c43c2babedc140e492d84081ead0ac19b4d312e7b3f7b7068b3a6e4eaded247ee89c105a5dac1df5aaab51289980d5565d8bb869815b040cfb5af23672083ba184)) <<< 4096 ||| ((0x4ecec50d712040eb9f00705c0b126be2b2f315d8ac55b17c7ca8e24d5c64385da8e6f06b9ff875fbd0c9d2b572e234006b2cd17317d097e3e6342a11350bd1d41e8f92f7aae0e4b1f093a384a4f85bea8cc998d90767757b783434a9263e9bbd0ade5ade68a00fe21394e77e19c284cd7ec621657b90e2e43541ded73247f3cb <<< 1024 ||| 0x4a3a8f987763a592e3aec18ec386219dc94ee534e82a9e44fdf62de985455bb5899472d9f705be2bdd794e224444d0a2a81de7c49d06d9b7ec50cd30696f52b529b56e19fa60d1b7664f6ad99fc2a08b8b4cfc0e1e1bc388e0850f21f6a8e30f259db48f44a5355fecc4c0d720de6931970513d326646c22bf7cb2a772be982b) <<< 2048 ||| (0xfdb36e4e44f00591ba2b7855408a9f95384237d6a86d0796dec548ef1cc252398ee39424705b321a624d1bf23d0fb67759a6b3b094c21633d89a32f6e4a12d3c40e5bca7131d7c3642e701982600434ca3ae45057bf23eca88c01131de355982b265aadc3b2c685f16a687164d7db5a0c71f3ae4fe46890ebf6f29657b9ed094 <<< 1024 ||| 0x95cb2bd42d7ecab1a7848e165ea682bded154d1b51049c64af86cf9af7323e4c0c3542c1a47b625d64a3bbbd393f3bccb8b28d6cda4fa3a15ec4b1eabd27c4aa39e2c450090dd6be4d4f07dd07772ca26875fd56eb4d2b8c3d9b5f310f8bc3fe9cef4e9e89573b5a0f3841667e6a5bf403147b16d3387321166cec8ba7426ed0))) <<< 9216 ||| ((((0xb8c518fef07d6297154bb8a7720b5cfbe77c11d792362b8070cc707544eacdfb60f5db91cac9c128b7cd5af0f640d08dad11025482c3e0de431b232421b8e659030b4b978ea4ea7f9d3dd0fa4a719d0fe44ec95f18606ee258cadb23299e14ff936aa5e41deab5127252efd799ca08e87eba2a28ec6306729922efd35d3d60dd <<< 1024 ||| 0x86f38fbd1b81b2012dfbf8c3ebf43c307a0b50fa27b4398f67c8a8328e3bce7d610df520cf522f3016388b8c39c5f352531c3a474a9ae5fcb46adca97e3baeee66f00f7726a447cd1e7aef05b1740c1c582af635f8f9b8331b90df442460be2b453116739865cb7cb486d133cfe4205df5f69feb4fd9c43f9504e8b71b82212c) <<< 1024 ||| 0x940a5ebd1a7d8b2575a7892cca2df3855bd65ee6bc59428debdb3ae72d7ae7819146f66ebd0a45a27727ea1b67ee45eceb776edb81ec056bb453ac23befb59a169b38cbcae0e129305d9a54f914d6fba1e8e3f716367528c7e011e96d94afb48742c471fd632b802268f0f6e4002a941b96c53eefde63d789955ea4dde3a3110) <<< 2048 ||| (0xc7e1244a5f21c5489448b515d46489ee732596622a2667419a3c43c5eda54a4699cce8df3983c307c6039002ff54f61eaba68c02e6e6efc34341d465b4bef6ff62c0796b20ea7a066c8dd37a2a4028043aa42aed4b6541bf3a5cffe1d74f40c5bc4435c110f89d3b7be3db160124942ee0c5aaa5c5350582af9d5741f28c6d4c <<< 1024 ||| 0xe19e8e802f9391ee52535436c6048e2e0125ae7b0acc5ed6bd7ad5ee84da8d24c4527e7cea970eb95773449a232ac95e4d14c523fcb45b0479d375fbeefa7f3047d9da9b6f620acccdf9e3e4577a780999a5af73b46380f31013c54486a83e9626790c696d50b6446d3e573c18209b6c2e3deaf4bcb35096c682b3ccc542b6f6)) <<< 4096 ||| ((0xb0c4c9cf925d23bd765628396908cc15b76febc2e1089dad7cf51b767b29f522eddfd444f03c3e7dabe2b801c794b4c981d9e3e04fdb3f045fc825702861ffbd281b4f7601d72efbe66fb28fe403853f328e8533595841303db35a0f387dbc9899d0da6dcbfde626566dee1563671e26b611c9e1c2cf6b7de8e0a5a2e640052c <<< 1024 ||| 0x9638769f4538d066d4b71cf23e0ff82d8186c917c6df2600e9ff09871e9ab3c5d2aea7d7b9c293ddf8dbd773dbdd6ffb0b40928df18a867951a50d5dce4f855431dc0701d6648f3c9583b4440e55bc9cd0f7ecd3d5eee3fa41a9e959db65509358308c967ed781d9d250dae62c0dfc04515b511bab9c983aa90cd329ab4aeb13) <<< 2048 ||| (0xa0cadfe7edc4d2f15d566b8ec28a9a5969b11e3071bfa70dc61825857fb25d45022197e956afcfbc164b2fc9db09858d1152308b6da80f7c990da9fa7a30331d8173e1d7287f2374fafed82553d9dc50995515e2de81247afccbcb509aaf5be75909d6fac1f0d4abfe152751f4d30b6dcc6347bd65f6de308717df206d438b24 <<< 1024 ||| 0x59a7a33aaa99a7f3bfbf6ac1949955934de6468f630445b3c0a002bfedab35b93f9c7d4c99c4cd138a80b381c6e7f32c493542d2d6492e81779beaf6c64691bad5478786826de91f881bf9b8c317593d8d22fa9c3dd53f5cde2307aaf55cd2b24c26a2bd2bbad09d6ff24d4a30b27d914f3c9ee074ac2c9a77dbc21cb82a0480)))) <<< 17408 ||| (((((0x73ac7e7a0f53aa2c446b1b9abcf65ea0994f398f8890b26e7aac978ab95e35b7712c651050665621793ebfda7d912adc00fb29168982c44dfcc88277b37b1bfc54280d8f4d13dd98b52ff851b472dd2001cf3e1aa7cd8b1aa3b8c7c64ed195d4156937667813188523f91f104510463326528c325228df0596ecda1914eccd86 <<< 1024 ||| 0x523fc830327fee4ca5e43f7615fc5bc322a789d66124aea22f7bb3bd8168da28e159360913b075c865a7d331ae8a84dabb9cd5192fa6566eb36e23a05807e6c8c49ff9b098c5f6c3fea908fc1c5d11926f904bf1f3fa90ad5d12f93f52044bca7b7ad0a2b7c8f651ad4a7069517a6402c43a3c25b573b7ea2006c70e03eedab4) <<< 1024 ||| 0xf220cde93ed95f13dab58b49fb081248c9cf57f251d1408ea522f0e5ad6c5bb98381125cdf033f7cdbfaf7a8812d9a1da4c84039827e8b49c839d19d6a2511d1a01211cd24425c55a039778e36582b6911cdb81abadc77db681b67708ca8cc768a23c37e075e6ad86f7ea996811fa874707f211a101ea25bc5413d7ff445ad9a) <<< 2048 ||| (0x636d19c07f0a584aab6e2c62b81748c2e80908b4880d1b425d5e55eef7fc1bd0b89da6738af7067e3eafb0f4f82d1db872e5b8d9d44ed49e8e94e4a13efbd9a2e9aa26cf9dd782bb4ec01539f26aaf2415d36cf553bb56120bfed67f40d58b960a0064125473b3bc8774223d5f368965f80ac648121151ec7ecaf1f0c060b5c3 <<< 1024 ||| 0x671302d7c45f925d662c8d72033c8e328dcd09dfa65b7eb5379e84b9864fb0642fbdde2e95d544bfbbd71c7c7506790e55760cc1b191ce3312ab7533f779c72f331e79cc8f43f3913bf5ae7aeca67dc16d3e79344d81e91abe64c83f919dd57f175da390deb044c5c8b099873ce5552a72cfa9d178d1a3a51dbb6cd36467decb)) <<< 4096 ||| ((0x218d58708d6f36d276e3716cd070899d9f9089d0fea8009684e9a88c4b28671fe867f2e5c9f19c3cdf21c11896d122fe7dcfcfddbfbe4610923eef8851046a97f98fe7168b7a9a2e33c654d3e9a31441c252420f3e6124d3b736b03f9bec9df9045334c083cd81ef05cc30d725fe32c8fbaa7810a8a5e37fe4b4c3120a1ed99c <<< 1024 ||| 0x462a83853f62d43960a541782016b69a88e821c54fa493d6c3fe24d0b25dd390bd5f1f8cead6820810b0e423f3377b975fd1bd47a4fb7b39565076312a74690d977f41bd82ba001b6c04af5198ae5d8c5dfebf8846d51bb446a9ffb0c323deb4a9ae899369715110b3c046a23aa204dd4b6701a4634c79796b9389eb4ec38055) <<< 2048 ||| (0x47d909b4801c56d6c1a4000a645a5b70617dc41efcd12f9ee804745e915fb01021dfdfa5947838e2e5dba7412dd78866305ccb31bafcee85845548637d955e75635ed7d3beb4b0a5632db51a3294db69486457dcc5f5ae990fc9f5d4abe0c83976a1c92cbd5943cf8712408eb339b231f7bff20eb5bb9c909438f3f05f0c1a0f <<< 1024 ||| 0x531cf9362e7af8e260dbfc6a338f2e497b6868c61d0396bd111f5232552019998e8caa9bf820009f0de8247cd23f3c9eba631733a12111a2316c49cbfe178e0947dbb505dbf539e4d145a8c799eb6b77b6c35632376f00d9ef3e5e56609da5f2dcac73afdae7d40ed1c5398bab448548afed1bb5fcddd83c711ec7e6b48af068))) <<< 8192 ||| (((0xffbcfd2e8a0fc1e8872003dc95ac26ca1230a6ee15e5480e520111b6fb7bca5175bc8a5c990ee82fdfd7204ca1b3ea6c253463f294080ec2bcad114b098f2a8f95fa3bbf640780af12c34dd8397e6f3ff8191fc438aeed9e02bc4c49935fcac6c56b5f69b8df4a79126d413f7dcbabb82a1a94e271323c464a033b0cb80edd86 <<< 1024 ||| 0x78ca7df563cc4f7eb69ca81ef9c9ae81d00d898ce253b612959fb9b469be9ca8493e3a106cae3b4334f01719775a27d7abd700e8d741abc048a483829e03a9bf90f06064d2bfbc4ac7f3016000705ad66c136f097c3930d81e36e82d5351cb3f300b6f7134bc897c0567513d5dae8f207444d16f44767a34c7f054246b1b2c5e) <<< 2048 ||| (0x52a151d9f1c752d78001b6d2b72df83f129b4761c92b92a235b99fe55f3f94949b048bb28baed2121c7fbff9eeb66bc5e349533d1c3c982d7585c6113d2626a290caa9474441b4d9626dc0f0ac532917454f89b61d8b9250282dec4dc8c9234414e7288bd625473c3365793adbdf6d64958aed9f269c093c053a1b004b14838b <<< 1024 ||| 0xe7045663b6861e36f8f9b7c61aa835a7ec5f40d712f2f61fde87a0032fbe85803181bfba28931df86e24b6af32e664354ff99579cefeb9af22d8043bb4129fd30dcced9eb7b184c7d4f8affe07b524db4ba265205430643c14dcbeb4857edd457c1292b330d6a3c747d9948d9f1e838c6a1b5257231584ca237b82452d3da0c8)) <<< 4096 ||| ((0x1bf1d658cde7c1428092e1a56b0856d797afb99a1cbe536c9e8d1b49d0246ca831e5d9870b442ea3047d809ac1025912c82f55f0684773c3b022ed8c1cd55738b20c12af1214dbd2565c3472b758069a42f61839d0d1c92c8ff0efc2133301e2f1cbd35e6ed51be31bbf03079dfb8b19788dfca99a1aa4c60e39a63ec2d810 <<< 1024 ||| 0x18c1374c2b3ea13677555b02d79a0a13a3d79c5fcc851431f70a6fb6df5fd50b4a8cc32554fc1c37dd2054c52e7611fc0741a26a1d40e19bad20e93a8bdc7dbe2d0f5ffab48b15dd5502bfc5be00fb3640db9dc24d43631cea2bbfe7f501ce3a637aade57ea75bfd3d7640785e98850b4ba009b2a85c743fb1ab7beb038726ed) <<< 2048 ||| (0xba42c520922bd60ec91d8867eef6396f6bb5cc480c170dc9c3220f30a3b4b4c72a44a8e43f39e88768cf9f97ca3830e96fdbeeb35ec59b2d6834fb19e0b89f1c6ef3d30dc7a2c701cccfa3fae21842a956a813344717bc3c49fcefc6cf688b9d033737a0d2857cac61488a725624b0408a486242b411e4f5c46f0e740d7c073a <<< 1024 ||| 0xb12fa979e3019a0f4264b6114d30f78f2f56c5e8c612cabc4c634714335774c983af9ac147e994093eda8213aed20415ea9d272c336c1ee6719141d8455682aced32f5d451a0074a154eb38f85d7aef3703ead7a668dd83dc3abe014bb014393eb2b808a18106157f9e10840694b33ede264d55414d92d51c529c3ef86f8a046))))) <<< 35840 ||| ((((((0x153ded29580d6c31f0f51a7ce6b362de16cac91d54f9540757f043db1a386937eff27c0c17b359ae1032a82d97140c216e783df43f4e5aeeaa058e91fd63f08166736eb3f5463854511643f9fe9ee84e97735a3f2cc4f1e618b5c97b62f2ff0b5922879268027c41f1b76a1e2e08b09c967309efe34814c4d4704f2565a50bf5 <<< 1024 ||| 0xac7c0903a2edb80f3422d5a600662c3bf25e63168d294471112704dea46958eba9508016dd6e5430b25c04e273bf6d823ebc4bd4c305bbb2fe5a5890f83b2fcdf3ce527a1996e0373e15a8d0a71e8ad03f2e9ae2807e61b0733a8be4eefda76f078aa61e27d9bdc8ef993237b9306b188443c462fb6cfa41f48041766db7bc9e) <<< 1024 ||| 0x9357b1cb0b045c5a88b00410ac9e8feefe348970934d4508a6e88861060f6752eeefd176300692c1d57f5a798110aa740d08688f571705a424393c53113127e16fc0e91dc49aba35db56906a966a905c677dce16c815d3e50684483609f063a49da47b663b2ca9604f1b8a7a3d6c4c975c1d083f23d651d7b0b1d968eaac6428) <<< 2048 ||| (0x9bb5918bce0d5cd30f063f0f40c39b4580834c42a0e09cfd456285ac59564f91698495478eecea8d7ec2243c6d57eb8526241316b57453d7ef12e451df5434c3588d60775476680ce3256af3552fa051c68012569d8147e65f516a174b7d87457e2f8ad627a7a394c63faa5c53f7d35e3934bb1c41bbd2da079227cee41344fd <<< 1024 ||| 0xcca7085a74c0f28370fabd690b1a19bb9a0e0df881eabae0acdb1dfea4704443f970a56d0bb5d3be268e820e56d946e8b19d0a56bfbe6a3d882ee21e1f3fbe7bafa011fab61dcc8a0d3b1c467923ce0cbe88c067fc95d67b0b674f05d26b980a73c8498d99a8f1c0a22152b4de59be96c8397305e6f2544b85226fe69edfa40f)) <<< 4096 ||| ((0x405df813ae75168f50e5ec9191864b5aee96f5f7c5b2d12e60d288a996312a312e6582958e54775338ff71956dc0ca706c9e1b694e496b44bd95fc1813be266b2975b3ddc370ca78e14edffef042c5a4b6be2694a347e7a79688f2a20ffadc57eab32224f2dfaf685fa53ee974b9dacc908fa18b5062335d1219c53d8efd785d <<< 1024 ||| 0xaf52c4e141d588ab18e02b58a7662dea810539753f539a74e23ecd7c6c000dd9c29279d49af34ba9bec4857c9e5d4c6dcc62206a94ef83dd01b99402595d629f2a2a22869e746fef16213cc2c863742c8d809a048f188c0788a54390f56f9090e2fec1549bbb6945ac81aeefbae3a582b7d208ee0bd9acc7b7dd093ef57bc2e0) <<< 2048 ||| (0x4d1336ed01a097e1091cc60e8f54997324b9b1efe9e8b33b80193141376d6f4cdf817b43f15ab25600ed1831306d0038421e0aa461b08b9ce09031ecf35a9cd6a6c27b67bc5f837b833a48c07a33318612720bdb8d51ff3edb60926fed01475a2eef9f0104801633ee693a83901ca24f4e748e08eb17e4ace9fbbf4580ae59cf <<< 1024 ||| 0xe46a585800ec188d74a866ec7caa054e9ace0eae86263645566a96823e765f9a9969b7218b0fa49f80fda9f0f4c7f90d36e60f7b0bc3f16ffe0b63b349493cb16ceb498ca8a68b8048324837fa75ee273e6e890f526ae2b81a7f591a0ca2dd017ee60777daf838fbca853b9717ec6bcf7850d4f73dc4140344e456ee9db04e85))) <<< 9216 ||| ((((0x3235ee976c188a4f602605cf6b640e4d0ad07613772b26ccf946f1f6b2ee3b8b08989a54caf72c443dc7ed07f71ff9e471ca3e616087fd9b11984a695b5f938901eded34fc30ee2e7bbc007779f5d82cf9c0ff7e9b4d916c1e73cbc4312cd700488ee6f7533b6be758498753bbad190a3ce631a4e122623f98d4c3d9583c48ce <<< 1024 ||| 0x6507bc076666c5aaf24b964221851587b28987eb5d5f4874139ab228e82c623c569c9987c5710ec1147e7973369e1b8e56d43426280c3a8ec3b04527082f2f4d9ff90573a09081e1a31d594ff83b795e489312ae448bb685074f2ad1f675686394fc3f1af4df45f62028be3f5141c79d3a8e8684261167cf56dea3db8d3e9b42) <<< 1024 ||| 0x360765cd445eb796a4df9a4339666466107a1b2df947140a1ace74324cad786d0626b12be636af07aeee111f2d709578c730b0775e49c066f1f94e9096eae205d1563af54477c7deef17927804aea3b9c8abf29700fde9ca21c6c031a54e5cf8259384cd38eaf090c52ef9b95fb8f6a3e0fddbd27dd2447200ac189edba4f30c) <<< 2048 ||| (0x4fe3d0d64781a55ccb6e5546bd0cdc8df3a7b3ae7a6b57b41d9775ddf0942f518a85a63d3bc83b84dfa00c3b0b9d7e2d8d71398768e733a228e369c265a4a86ad1b7c2ee6340d70bc8f27cd27ee7a5c9e318634d02457f62bdeaa7f6958e9e51031a808f2d0dc9a39b18ff6e21c4187eb56852bfc9d5717a88c87e850813e48f <<< 1024 ||| 0x4900bc097bcd3b9a2e52a430c6d9ba04c389ec59da1c177446154f145f1d3e72d170c64c5c0d53e6f2229cd0bbe5ff1bff40f918caddc16c2e483b822e1c9f779aa83ebbad8950e429c42c501d3697a89be1ddc0a6778fb5e48d35b71c3b8bdd9826bee794e530dbad2d31140443602eb2c8e6bbd01706019aa5b049fd534a0b)) <<< 4096 ||| ((0x93e0aad552f657c3562c41084576a5dcfb4bc4fcc5dea7b011af5b6ccf0899a6771bb3d523fc77c820c8313071314e6aff6804034bec083ee69084ac1913bb35329506834e8e6b47f1bf1c76031ae37a88392c75b681b1a5bdaa245b2b345020e22a68bc80bd9b4660663aeeeed32b949cbc06f55597a2ba128d5224b93b3b6b <<< 1024 ||| 0xd0d5d55370d1dd113fe5c7a63be925e141ece65857f199e50283de9cf2076163bd1f5c4aa5af1210f2592d97157ea5e8ed98eefa72e5260e8c1b37f31724b2564b27280cb9601357c89ee64d4b59b40242850fae4822698c2fcd05ba0f38e2b5b8b8ced24b5c56bd6711cb5075959c3c0053dcaf9932a685e76d8cb444ab3c2b) <<< 2048 ||| (0xfe0b50c82dca1cb4e798cc966a789156cee7302da84769bce4e3446569d8e9d7447a1f78c4795e16f04b919070527fb9e6a5ebe3d4c26afd1d23f222b73e946c8dafed4a060fe960d7aa379f9688ad568d9da30398ac3ef9f971951141a0bb2e6434c79edb4d82c488d14f86bd5ecfb9ffaa91ef98b54efb5c03cbfdbb71b345 <<< 1024 ||| 0x793aff89d662e19fe44cee26e5973288b5f476fb21ae344f8f3bc642632288904b0a98bfe06591732a45cfd8244f4ed2e28387a30a8092430529eedc03f8e225e149099d2e9b9deb1ab61d6b1678050cb08228ada5da97e5696bead1637e09e9d3e8c3e48bc6a47681c5af8003a8e82a4fddb92699a4369866139a271203a3ee)))) <<< 17408 ||| (((((0xc58a4acc1a43ca963d37c54f7e837ec98365ebc783b6add540f9a1ee74cb15ec690712008622017a22ae42e25453265a3c1f62e46006a5565ba5c87b5b6b1c25c60a5713306308b4bd1d719dc6bfd0d9eb307e1a230286706a848d4b74699872c0c61be3f323b5b5b93cae92a0f484ef0a0e70b589e3dbba007ad4f3155d26f9 <<< 1024 ||| 0x4a695c864564bc4ed2aebc1a38fc6d5bf257bd056fbb05dd7936fc6ca3f11b37748aff94ff42104e2ce92681af8c35ddde56c209f6d81fc94dc30d0e64ecb5d172c8d298f5e39274c8348a86aa69836b1f10f89dd663a97ebc9017a8e338273a1f3f7b05d905b7558a2030735e99d3052350d9db5e88a1640397cfba35c18529) <<< 1024 ||| 0x9e874287aa57e6f382b6f6951ac9e39ab44071ec564c2c293e67e5ae6cce8028d56405b643c9b0b6435d962f8d244fae28ba74db5d22a21d401605abb2528ee1874120586c13a7718d64979d6c5fc008769451676e2f3cc0a23ff5a659e56f253e42cb114ebeb2301f9fc0e391fa7182c59046faf90d44255ef78207807651fb) <<< 2048 ||| (0x45dc0cc57005bd7549c2075712d3513375310ef1bf89cfca8e975c7866afb8efce731b7e858ad5694a853930dec6c8ca80abce96f6fc4185b2fe05aa68c0327c0703207d992372d8647c3d83a3092052d72bb105eb27498926668d4e8ec537f8e996d668692a55f3c0c60ac57111018782dbc166a2ed9e4356e107dcb6d9caf4 <<< 1024 ||| 0xf9aed569dfbb786df5d20ca5010a075d8c60b6e2b16d8f42e666f6fe68e6743dfaa5dcfe906f404fe3ea16ed5f83ae48c178823038da61b37629c0d2f870d07dbfca0c1cbc1a16455e8ed4c95d82eb1219695b39962b1abd6ade568c95db1bb10b91ca94e947c93a4b8d5cb45f147d46d63b15811c365d2aafd504c407e0be55)) <<< 4096 ||| ((0x795042880ff7e668afcbaf51d1f9fcd78c8f628adb24b511f5485f1445701dbb9636d0bd4f4a237d22f72fd9a435ada6c240c301437cc14da10ffe2e5f9173c554b684cddc69c2b726e316f4330a014a6c6d10f6ff314e226205d8bb937c034e365617d978c5d762cbd2c295d729dbd2294b0b6915d46d399d8555daf164849f <<< 1024 ||| 0x734df4f9f10bf2c9c81ff023406afb55eafddd287d33958a85dc8939015f3a3370ad98ed73fcf28d8f7af8ad6aee36ce25bf3b69543275535d77249cf5ecc44c2a891e2fc6157410023dd677b4e3a65778c8a0c53058cfee11cae6a6bc6a0eda55068caf356c422d1458125a7d60d1bc51e3f5328fbcae3557a2befc51f6c80d) <<< 2048 ||| (0x3cf0c7aa2af4d050b3c4c3ec88bbcb9e8edc0a00c7bad3deed1febcf3a211d7780b36a6f6af4a8480af7e5f1be61051d91d3098951a5dd653e03e04298a3323e69e612d963dab69f0b4211bf4d7198b580a3b2e348013f0dd1d8d937a4cb4b5b83ce507d335bb347deaa536276aac8f730314a2780f74fc4a913281136d8228 <<< 1024 ||| 0x5af9c46abebb59426f564db2bbca180438d383721d72bf3002186afc34662d2805c21d3eb3d884f377f603794d301ad726f8f0fb8a4151d98ea89b86dddcc322764fc2ded394402f2a0d39cc0457ea24f2418e3ca49bac58618f3d75eb8e7d7b3ad620ca66f6afeef34c9ae5933af66cb03f8f7f1bd092704949fe261fa3d94))) <<< 8192 ||| (((0xb4eb42945932c7113ae7868a79f1473cde37eda4d7a68f8d0859d11b6670159d713f7ca8ef1d28fb71702b9d227a1439da2c1d2703c77b8a8dc31cd1baaa2aa446ab58566aca79b303d3f879a3847687933cbb91fe9a2d4d8de4410ac65eb2184c4fa4ea4cb4b4d8774d5f60cfcc09990d8e0dd8c7aa04d5c4591daee88cf547 <<< 1024 ||| 0x5b0539c02820b031b9818c16097f7d766d6e8d32eb2586a696c54c09c8267828c93c60134f04799392aeed63acdd6a6d62089f01aaba61941cbea4112c8dd97fd5f4335043dd2d581b5f365b020f1a16e8bd44b9ab132893f488bde8fc403de5abd0accb4c9d986364387210152867d3e7fc51a78434d34698b423208fcbbbd9) <<< 2048 ||| (0x3739922038eccc772abcef6758d951527497ec6dd50c8589c818d4eb5f2fbcbb9fd978d16f24ae6d19d3a67035a72f073cf65c01e152d78b2f01d17fd6b9ddf1b9246c104d63c31873f2e3ed1e8351f4ca9b30d5e54a9814f9df5bfec12a73ddf0e6891d2187afd423c539bbd750cb35fde50333b0d5369fe4634ccbf34a7983 <<< 1024 ||| 0xdaba2967f0c8c250cae5f4a4b160bae1d7369224fc94ba20fcffa8d8b00cb492a41c7e361452f29bbe2d91b354575921417e3292f1cc6781e7269f5da2cef4b5149ccdc7434ee499a5291bcaa934c4a280a8cca143324a59c0be5b29c68b1e36c06f7355a81b3efea92de2bb65bb1356d1238956d22af4e6da9fd43b9225aa42)) <<< 4096 ||| ((0x4753de09c20ed5ff352dcacfc312dc6b6886197233a4a11b9ee34d73a9b4cd45203c1c64a4fa836376fef2981d4a7aec236c75cb9a8912a64fb16ef14c69f3cb9d187fb35ca6dcb72963b2685afac24473145104aafb50b978bd71951310addf82935a4f3d5226dca74b0a601ae3c0311975ffcd8abba1e0b996959c9ae917b7 <<< 1024 ||| 0xa57aad187453fa6a30f7518a925e3267a4fcd4169e5f26e15410fdafe057ba42a9ddfbb21b472d7e10627c56228263c38a16f53feb310e976492ceb85b678fba5160fa1b7f07ab0d460936ffb463ece7c658cc7118c7d94ced6e3d7976f1ccbc237786573f8eafb6accdcd9d35d105bbf6e3f528e04b8b76e1fea757290f372c) <<< 2048 ||| (0x364558841103e3a3ba4832e15f337d7f977137f6e21634ab221d0c33e34c487083d56fc7a1c3d9ed65abc08f76dc9c7b51f8e40f4b5134395e30b16820e2dd7384f4de0aefd9fd0225c241bad08da3ed5d57c79f1afd848c36c52f31945fd1aff94d82da1e9433e9e01a238c15443c2e57fa92effbcb8be89e9dd7323f1bad49 <<< 1024 ||| 0x5a9670a778dc529bbb1fe5eade3792f3353f8e2a1c1301768ee70d9f4c6f984936595467783e3bb41eb505592f2504cebd2bf4ea07254338c56cc898acca0ff1ebc86679f543ed1ab3817761ccaf216ff1e0b890d56ac82295a3f4d5ca40a6ea8749df74bd97370b8d999f6009c11484c922ced7d25a38778a1c7d20895609df))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f847997 := bigFactor 847997 v847997 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def v1398053 := unpack 1398053 (((((((0xb2ea44fa0e9180cdb20cb5937ae1f28a00909786f6a33a8dc98127357ab248670fea57f21b0c80713a22616baba5f98a35f6c0fee075f83829f16ba80e80572261b24079daf74b14d57fc2f9adac1244a6a9cbced6b23f33fb7cb16f046ce440e19e58 <<< 1024 ||| 0xcce04845f584c02ebb5b0b5dfeb68ae4e0bb3c31bb18034d3afb427f7d56df767c3858e22664017552271e948b089aee96e2ccf45d2ebf398c946d71e64d2fad252d528e882f20fe4fb34da53b5073c6a78de993aece25f10da535b06fab4bf0f64ce7df5d647a168762ecea28e349a408fedfde0d5a6cbe4552fe7c322b63ea) <<< 2048 ||| (0x28f07b099ab5167948a1c92a45e56eb158594aca87e4cb8b5d4b5ffd9a4453288ef09ae8e379bf1844d5df1b8276b37ad77c370f9e85740f92304158f1db5b6e10b91e4d1ab85aaa3fbceb5e2cea8ab74957169c8953f08e64ecdbcaa4e5da9de6b70320947e07f48b9fdf918414911fb1730d3536e391d05564483f83df33ce <<< 1024 ||| 0x4535105471d055c5c9552712d4802359890ec389aa8cf7369a39eab884f0596edc0893ac31f2d6efed5f6e64fdba2e4a7085c3e0af2b722057ca1f4b2295bb1d6ec25137e96f833640fb068cfa21018b4ea685e7ed204463bb6b0484e59594b12e13f2931cc44f14ad24bd5dd57ba59ac8b9f9984aaac1f4bf0daedff8e99ced)) <<< 4096 ||| ((0x47d84a7b621c49e40b06167da2978f387dabd6b9629ed74b6e83d6b65929f9b93bde94dd740a755a599faa09ff4e7eede8b82cc9fb3a048a023f1f4286a2476b9db7857f8d1398d46adc34318bdbe0377587fbf94813c7aa5218545e989289d39d8a6cb2b3234eaaa20cd5b5baa1df1a03f48703a87e252032d4bdab5feb0657 <<< 1024 ||| 0x5f7a253c667cd62a44f292a01fac551d8966a7c4daf3856016849780fd550d12dde8d1df46a061358037410ffe1ec314dfacb432b712dfc7f2ba55ea88ec7be2af6ebcfd05a7027f60dee4a93ff2375d1e00f8b0055d12f20fc43e8edc44376f84904fe127857c50a32d8b0a2b1df14b8e90b92d41ab27aa4c5d89cf8a2705fd) <<< 2048 ||| (0xedf2960a5742fb9bc9217b93daa6f9dcb701a5bc304ef8a901c78864c688a42c2403a31542e5eb95febb3f80f995cd4a3e005e3ed2c772f25adcead0c7f6538bbd1c1666fb21622272698d9f24744b7cd647f429b03a2f59d4c682a22779010d93239a8b91bee2ceada905222a5efebbc091b5618dd33cb54169e6466a0a2755 <<< 1024 ||| 0x9b91350a225f58f306b45412a11fdd154e1ca456237a6a3183ef79e1cb6aef402b12fd3db871100c4d329e12b181732362b6190545d1935880cdbd6ecce8793a5eb177f43ee9ac895759f43df0591d24f76551716e955738cd4688986e49ea8b02264489fcbbe83986e0c23cb01ec2c4adad49488d72b2c61cdca8509f758527))) <<< 7168 ||| (((0x7873519d77e92ca451fe58ee7272ded2d15c02589f78af5c134929a4aa5f28af9115fc0407d036a9d3c7dbe32e91c097b83358f9b9f3a7222aaecd2c7ef3d2bd7820c86812fab0d84900739c5f728cd9fe758a997668fe6226ce702ee3035892a7230adc401faf8de5e57727361ab48409d649e9c82345b97b2a17aab9f3efc <<< 1024 ||| 0x82896d485a4369014e699e0cd6387d0e72e39ab172d9f49c94838b042fec8fba2325c4b38fa03637d8d46eab61e5cae4c0761a5c15955b9a3dca743c5fbb518129165646ee1d16209c13bd51fc70548a7cfb1614adbd6bd1fcc04a93360be3ba518d9777b29d47510c1a09bbd528bf8ce8a729416858464d5c519bcdb9bb6e30) <<< 2048 ||| (0xf70eb3021f953489fd1597a88eaa5447d48cc85844c1057f31a5b58f6b8c156efcdbdd49b262cf26a26f3650eb751b8dc6b3120467379923e2370ee244c9ae33b1d0cb7a43658e839b3702b647888707f103af54ee03dd64df889b665896499331354326b512aaad182d687385d7d22075e6a93802e3074cce81bb058097b768 <<< 1024 ||| 0xe15d5e462dffdf66124d28552f6a910b71312110a1ebb1d968962588d7ed588de14f30c7103b03eb85bf2443c2328e978dfa38565de2925bfb0893e3fb2a8f5612c21781b61f6406046f186aafb3d65b3cc02e51b7992d65c195648ccb180d733ff7432beac83ab30e72c5c5109744b86e7eb60eac24e0200609a2a5943aaac4)) <<< 3072 ||| ((0x3bbfce745f210805dc604ba950e2d4dfaa4cba31fcb346ba6a94796d77099b8e9f05db96f8c22f2fc4c8ee8a2b963cfce3f3fe0b77154b86fbcd53c8306e7e8afd1fa82fd45a286db7db9a7e9cfa88df159e05004b6f9e09d36c7d5852e19cfae11c60cb64038c8ab533a0dc3090a9f88bcb6284c12b57f989536b75f6fb7393 <<< 1024 ||| 0xd2b325f17d8f06c48068d7efec68a17852174591a2b3acb2632b23b59c8b0b1d46084978e15357547bb56e5c54b6fb70581ea03761d25b163bf6a0673920a57f3d7cd04662c95ce15bbd746fa04748bd25f6956c8cc992e8f2ea5ba5e77e764b0db26a72dc8dc641f917caefecd1e5dd3eb6fed4eca0a10f38271ddee421c3a2) <<< 1024 ||| 0x94020f32c6e32b23956f0cafdd5bc9619526bc77e0bc15ffc3cf91bccfd45195f78691eb346183366f58bd0703793553d5fa5d56320d8b9ad525d7375dbb1db29cf9a934bbd14309934d41f81cc269fe4ad0b7aa3eea4a37cb252a9f28778ebbfb54e5a82445abdf6b568c08379f2b7b79a2fd1e8c8261cc3c54f1d202dc2757))) <<< 14336 ||| ((((0xa883c920d06944362a9ee090bbfa08c039366af8be44131fc9fb09f412e25e52f73ec6d5e732313f8a7f0dcabb0f60b4b3e6ff5a3e518ab17377a22a34efa5989cb8135319305c90eb01a9875359ecf80698182402846d3c3b7619f3056645109881a8ee5ccccc3b919ce02952336a9503e3ad7e08996a8fcd88ae00df86d2ca <<< 1024 ||| 0xfdc2f3aae5d6728f1e6b00205e89f374bbf6f9108e6434ad2ec7671e02cecee762acfa11ff1f91540d680d9eb2a8e56f849ccc44150ab7c1767a6f5247aa2163f4576a6ea4a2ac266d660853750e5c14e6a30f484fc29f1312fe9a762232d9415b0e3d865337d2380caa23a7994228747606e566dcc11b5ab0ca40770fab0fe1) <<< 2048 ||| (0x2f5020c22d1f3d31aa0855a34ac628be6b334d610a5afa10799823ef57cbcaacace0fa7e6c2ad333cac11403dc4f700961864a31733ff638ca30d493bc4599e61e8dc7222b7c52aa6b5692aebeab0ca15b5c3be0a9df74739a026c551c29bd74dc3351ff62e59df9b084e3d277eecf896685bbd2de6a4b5426fa009b3770efe0 <<< 1024 ||| 0x45abc498d3a1cdab6159c7c3ed10ef77e3b3491cf07eed9474077c6fe59598bed191394fcb52809c3201e6c57a6fc65097650af8ebf45f79ab22a6c5fb074d3b9a9136d49ff56886b00fbb286fb4863ede93e932269aea88a324fb530ae79a3b5a246497c9f8d3108856e70e09357a640a9905d39be2bcc55202c23edfe81c3d)) <<< 3072 ||| ((0xb395306540191faa021cb97f3517edcd8e1ac3e41a94ce1b3dbae4fe980506ef0642cee363ed2d259055a403fc871f3b4a9c411384f588b3482f6fbdf40bdf7d41f4ec8f9a80b89a12287a7666d0b532edc74371bf24c72d2a732edba6ca16b01b6ba2ca9e24538912fd0efb68b48ad157522fc7e6ab63c584818155b26dcb57 <<< 1024 ||| 0x9de936a0271679840ba3b148f72b2a99676ca9927645e4e2dc81150a3f27f4dc1a562b8692267a2878510eda06bc612e6f3849232c2292a986cd32915b4331bd2516064490957d5a16a78f8270789e469512baa9ae53548f1c0a2937ad6048f43d136aef7ffcae3a6854e1992d16477b35628604109024fada5b3d71611e8833) <<< 1024 ||| 0x3cfae6a4ab35bf282f84dbba1f3e0295519437b3ac64a433a2afbc292edc58c033d9264e94a7fff3e9fdf8042d2d36ede038252e9ffaebaecabbc8d143f3304f4e21a4c78d5d844e4a1fbb2e2bafe13c1d33bef6f0850b3989553a3e8651aca52aa73a24914d2fe1770e1967b02a72e00976c95485dea9370fd05f9284b3c570)) <<< 7168 ||| (((0xc341b88e2a4443542bbf2d1f2b6b0fc72b8b40dc68531bfe76064c240e8261f9fb58bf3d74070b16e28ec0430e2506fe168f5c1a118c35e756083251add14301aa7c8f22df17166f288ce361b6dfd71902fc30b79b33258c8921553775aaa7756aa389ebcb3a54709f14472a7831e4bcf56337ec3f2394127d38d9ebf220d7ae <<< 1024 ||| 0xeba8a663682d349fd3ab5d572f0523a96e989665caaa5bc200d4632808fb88c1c6d453683803409a69b4b38b6580ac5fc2b40a5141888e7cb5d63b8ca465e94f8d72089778fec23998d9e605a36def0b49ea5daabcd4c44285a6d7782b607436a8caf272f5ec06c2898011406d988a2aa70514396e4a97ed04c3d69502435eee) <<< 2048 ||| (0x9b8406fd3edd0d8c5fa46dec1e95e4846c6786b32ba59de62cf97c056a211976a7526cd844ae4ae638b5f94fd35c25fda43c3746a5812bdd9d9b84c47e8df367e0438ca0e2fe5358feb9119441023a0980909f93d57097142dc18c971a71ed8f1e27024d5462b3fec84d0f200d0ded9eaa8537964ceb80075be47829ce70f63e <<< 1024 ||| 0x80acf79fc5ef76454cc86fddec1d837537d404787f2de3be8188d421783d17a061fb06a5aaac992dfb744788e9d30710582850aa8ade8087447bb54a83d6940e440dac542df2b05dd337a4c4df4abb4e3860fd3d79eb7b6770bca003c0cb5605ec7f1504eb8b342411d0c3154297ed932967e8d98acf0b653174c854c885a784)) <<< 3072 ||| ((0x930f68b00319276147df1a46202776092f00158aa6d25406eadf0d146b4ed50c37e50cf7318926f6ff3ecd52346bcc975f9d320947b83c9f9e319bab683508c30d6f64ca70645281afe6e20e0224e888b3f5c28840fbaa8813997b30642bd7455393f79316baeead8a86dad8cd3c5fe8e26096324929efffd9201e398aef296 <<< 1024 ||| 0xb859f8e17ed9b37e26fa90b5af6b1c9657eace3487680517197081b42eab3611cfafb9d84a349a4871a7f48afa536f719ef73ad8ff3555e791ba56e357da61884c32db2884734ab4af7013fe4431a5f81629cac333683d48ea95d129ba8d4b3c5df884ee57f52f7d9e6c90283af51f747091a71057bb9f15b9bc6f0adab9efbd) <<< 1024 ||| 0x7cea5ac8e33233194d77455430ad1ea7d9836a57ba68c8732b76b01b94953a611903091ea7bd3388bf222f372c4cf723ad3f429021e3b504418a9ac643a5a89dc2d33580d21291ae920e504f6e5c08314d957c4af763a4eb1f4774fe5d752900bc5a97cff491ee183de6db3201b5013f4b83d92ac94e99ad69619b8a08b460c8)))) <<< 28672 ||| (((((0x5ded4db11adcf13a5c66b93a095a3f011411d295c6a0b137a641ebd7a359b22a8c9723580d16559b7f6cdb42c2ba86433b0097c77b07a8bb3144e24eca906c02971e6479b305e3ab0adbd427a6c3a8c85160e2ce960bfd19c741b159bbfe3761840df1b8f31158689fe9344a7006bc1dde2234661eee9d9c38c3a386563edbe9 <<< 1024 ||| 0xf80f82552c63ca5e3861c32d4da140ed6936f3c50c3ced55ca8b9cdd20c3a1ce8e1490e06b7d7aad7c9b2054dea68ee03f9f7dd96743296049dfca14fd4160782ed5dd572cea1ecd4dfe52deff1fc249ad12f05c085c42100d80e0311a6b2e68218d4341ff2a7a9cc396f0937b636b94f11a7a416fb8513fd5bd9321ae305305) <<< 2048 ||| (0xa3ff3fdc7f9fee83a53d699dfa20908dc39fa5cb69c1cb8f79a16590136baccb16b1ca80a79b12b302b99de0889cb1d8ca366998d527ea76c9c75f71c9789634698dcd1903e6c129239b032071a64719741d6b7394f7df3f2369e1f454797949d39c550741567cef66b476cc6dcf0f9de4e9fb859c96056761c74e383a5719ad <<< 1024 ||| 0xcab053007324a98c3db4dbe5bececcf040138d0568a3044edc50119ef2dbc465ec96db6a780461947470fcada05b2b9b1ae0c14e17a4eec61a0087f67885ec3587600eda1887f3d854e29f6fc8c9b1f5bf5621ebe089efebf56e6bfc4677d0773611246ff8f6b9543fdd1d7e397147fb291daa9af6e34b6126bbe8a1f1ad0768)) <<< 3072 ||| ((0x7969447e1a48e0f41c22b39659522aa3052fb005ea6e2f20df19f42cbabf1d3fa85d1155ba8c730fc6a88b0e87cd5d42910aa2d895992eca3872a22e13c7bcf71f8123a55236197023d91805804fd27d12b9a909f70a15e6e6ee16ee34399edbf453c03c0e4979db515c8e29aaf0704c7a692ef7c52ef108860a6a0f0bb7ffd8 <<< 1024 ||| 0xae40af363a644d348fd575fe01f52387663bebc3e2bf6d3a50c4de16e3f9a78897f0795e82e54316912616cfb5a771a3ce60f38d0e796c540fda6ae250da94cb70cc38edbb94d24783ae0ed773352744b120431b86a81e7ee7b0f831348d8c15aad46fc6215bb230bdf09685c39051a3bdecba424247466533cda41a4b3a4ae7) <<< 1024 ||| 0xa2854f1960714fcbc331049f88073d8075bf38115aae76fe23d7888e853e80cf92e2dbd4fb086f6d85d85f3de43eeb862a777743fb49a35c64a9752434a33cf40176f0abbec54a47665e5f6ff4cf999e33b81c1ae51deaad1555bef1dba5a3e19515c5e5f504dfe7987c57437b3239eb5a90545ea07e2755b41ae6c0040aa8e2)) <<< 7168 ||| (((0x66cbf034f842e635e113d827f729f9376cd79bc8910b1b865ebb02b145c6866fcd228a30a16beaf356ca0f8b3c37727ef6003f44daeca141ca99ac395df2547d8358aeda201e7a5facb48be5a581f52cedb82a10f23d074c67f529304812dcd9dcecc5bd4990126e367943b848b0bd90f52936d92d1376d9041651a73f9628c6 <<< 1024 ||| 0xb64dd1f4fc32249b495eb4c296d6d3912fd66f630189f87e345ff13d814454e90b3c462d45331519844b7705dad55e1227107f01efda2d827d9d54d3d1f1c014acd09fd0f2d3a931d97759fdd96f88652d87f28bed3636baad1ebf0dcf8f493b239e398abd3207d22b3a87467cb53f4a4cce2cedd162cf0be9f473ca6b9c9fdc) <<< 2048 ||| (0x854918cfdab6406a76a5158ebaebabcaa442f5462fd18e980a2488eee5fba514ed7eb842af22cdfd1fef55fd896f75080c8c0cb2ce2ccb219fd5db2812efd00dd42a06eb1d0341b5c97f11d017a875289351a01b71406975b698274f65209cb117a74688f3de419b6b249a78c979130ff8e3aee5f564adcd2b7f09cc67dc8e7 <<< 1024 ||| 0xf05279a778455b4c245c7dec0cb7ce646d72e7cfd8cc0e26b77c761e21631a1012c9135cab7f9ea38d8fa23f22670ec9852da309ec4d1c5d753d771794ce0b442d647b426178a8a2f8de1ce4c64e2cde61277774799dfc6a5e6cb8f866fa2a3cd74df975dc997293d8c33d9cf4696d9f38e37b0f77504c71f98b4ba95cabcdd3)) <<< 3072 ||| ((0x9ad6d85523913a4f9624be345815d3a120d660e0253692eca5c71d8e03b2603df897639c154ae3c8f90faa4983ce54b31c063b3466597c059504054b133ccbb0bf01a946b1f706358db014214b524554563baee19b6d24141f2fe2d60113b44eb09c1c6236b429a68c260046aa8a04fb3e500765608859a47bbea777379e8506 <<< 1024 ||| 0x2240694e63e93ea861f09012f57a992b31a763aea809abc78d8845eeb73ba0acd4f4c2679ce04cc7eabb746a86a8d106189170d2df44d786e1037f582a4010a828af6efa709cd46cbc9a964901198245406b3bfa5f04ddedad181dcbed0e69cd99314f43567422bd05e71066dca2202739d91cfe286378fcd6e16d77f753bde1) <<< 1024 ||| 0x8fe46436b2341ef838870ce5b1185013c54f6ef6180e38f3175991f468e1a0342f3bd64f49603691702ab0ca76a8027c4ae7804c4717967afd87e3a348a50458c8dbd14d9ff83e6bc4c59ac89158f3101d55491dbd584a8ea1947e31629d7ce14738856c43fdf602b98d2bf564e04b8326e448b673c9fe32255279fbf8c9b0f3))) <<< 14336 ||| ((((0xac1df6c7da6f15ee255108c2513ab820ad017f4c81110b04dcc9ba70583c78fc3dc8e14d8064388c58600cac42e1a4d535d0b768f2fef475bfbb734acc91aca5b80e9c098985f962f7453a9f55598a7fb7566b05193a32c4728be385270b6950d00bae228f953dd003974757b4699be0afb363e08d59e09c8eecda3276a3d03 <<< 1024 ||| 0xa1886630208569808427b9d888653b666e92b7db335434c05d91d545cf4a3e76978532068bdd19485e232c965b1f1c2763d8dada4f03291584e406ed27f9626977bda2ccfd5f25129091226c81f5b2343f3aa64a96bdb85c7b0cb4c0e6cce07724b29a38f72373e542be4be260b0673e0d9c42468ed00391be992342e6f1b9ab) <<< 2048 ||| (0xf77024b7837556dc93e3fffd62ad7361fd8a4107377ff5f8bea21b19064a8efc8194b1b70f35c54be04393ef97e80be2406724bc691a42c92a78f6c1b6f253a85b7fea382e302e9ad252bffeb1616fb578745d463a1de73f1e911dd4cc18f4c0288de3a0a29aba493fc01dfabe5b14dcf818380d2a362af31c69fcf58091ba7e <<< 1024 ||| 0xd8f64676d9c9c6eb02a307e60f7504fbf7a7c14dde61f1a5e81765c94223051023b182adc5e4f41cdd1259faba819f4e525c93bf689508fad685328dac7be0758f05360df177b40833bd7bf32d72593eff67efa1fc03b7c9977589b6459a5cccf9904b00c3ed2b5708724ee922e4e1dff438737aa16f13add2d6a146eacf20b2)) <<< 3072 ||| ((0x7631fd4f1752ef5c615800a858bfc2946e3db5c9f554169beb98aa69ac4ce6ac55a2120033460d3d93fd44e721524d71b2a6babd39236283899b0cd63faa6139cf21dbdb414c3098dcb81d8ac6549d496bbb4892793456c33ff4867c2287e57c9be412566bfbaf4926828eee8e0dc6fe11517b8d3d7a287db2fda84cd214cd86 <<< 1024 ||| 0x5ae4536743e17fa0b9535d17dfe8ce0fc961cbf86473bc2d9bdca9778fa5d6b37896f93a62a0ba617b157458b0766a4b92f8a22634296271615d3493a00a1b0b7ba8242a44cb47ea9d8ebb7ccfda7f922cc4ad2eb5a40946aeffc795cb6ceec61d59b17c4ec3a53c72cc4502563e712dc5a20460979a8cb24a6493a7562be647) <<< 1024 ||| 0x92600e8eeca1aaee6412467cbbdc82e4c134615f30cdd3f892d7463d252bfe48ac27f510006bf70470d84ffc94543383a18d0ed130de73b8f04d3fb174126073a375a242a65f8f3b91f3eb2ce7ebf22ba7cddd8b26ed93965d2f51a67a15937113b8b1798135b909ae2e75c48fa682789c17eee97681c1fd463326379bc43b4c)) <<< 7168 ||| (((0x5800316606fef5de3670b41cf577526e4764b25b679face245064d3f4a0be34f20f8b537f1fc7b4d40aa8969f94a721435aad5323300030102b8f465d15cb65e1a7ea77a08acd639f2e7800b0ca1223dea5e406da174e95608f69aea894e3668e35c498f11526fd9b14268ab854598c1c5f527e1b20bc87279093df142d76c6d <<< 1024 ||| 0x198e2c26aaa3ebb536fa9e6b35b513694802f4c2536b4947c0318e7c49efe66a0d8666512c01dfa8bafe27775841ea1188da0b81aef6a2c9f596becdfe25d0ba2397160e914aefde8445fe92a6817da15085506d3feab4138abc03690852ee38c19df6fe107188adc3f1ae13d91c6faa39f7b8c52298736ea5670d6d9821f61) <<< 2048 ||| (0x584321a1ecc2ec8f8d857a51c56a2369b7b3bb357ac52d3465f8f02e7a4ac3f23e5737bbce2748a0bfa080644172cc918980ed888fa675dbf60439c1a39c3c6456ed5d13da4b573c443121fa2eb4a933959f263e14c8d94cec4ff23fdbf23d86c1ae965128bf58703b654aad7ef8306e72247c405c7e2d135c73a054bc8c51c7 <<< 1024 ||| 0xf87211fd7b2cbb035e47c8b2cc0ee782ea58a8fb7fa385abb1ae7e8e189e64ca3b37309fdae1564009a3ebe87d698565cc4618c962faacb46e5b5af28c0af0d57b23065d686ddbb46f1b962436100a7bd679f8eb69ba4cbf676a06ebeee58d6f51ac9c33a083683060c86fd96e5a0138579ec34639acd85a49edafd7f3912d03)) <<< 3072 ||| ((0x61e6422223706b77161d033798da3f4ad15f172099f055d300b927d78988f905f6206e08b85a92202c0e388d37a12c0dda885d8bffa5467b209dcd2c28dd27be692ad9c743f165f00ea069b0292dc00d2e8fe9ebc747777679a9176c6d8c50c3f345ee63db987ef6fbe31c6d2935ff75b26859d6f22b80cd33e271e430eb745a <<< 1024 ||| 0xd377367c17deef3ad8a13de14d66bfb8daedd05b635e9fbfdb0da060a869c44a095a1e55b52a50a8ffae10dd22c2f84fb70e9d4d31436ea2b0d338d3597f68c64d3716c232deb294bb4b2febbec32f7b928a972c307b2cdcfb42b455180224e21dcdda9f9f0e7e2c3acd1dc228b43e45eec8da7dfb19a4d13712690f12afcc00) <<< 1024 ||| 0x3959c4643acbfeb667377cd681a251ac855df6a53e0a8a9cdf84b279e7c646ff8774022e500a21a7482dfb1cbad5a1b721ce8c5800f8d26650002126e746e87e1a64e02ffe8c891f9d616cc4fee985e36fab87f8c264cdb1e2654e58277e6fb011e4c14846d663a71c082f862d44dd942b5fe9ad9dfd8cc938a5dedca0e33e29))))) <<< 58368 ||| ((((((0x578256efca688624abb898308010e210d20a51c16041ceb50b068e002d60a6ac13c9d36ee69dd6accb990afe1991f2be523ad0ed05413962373234f27dac764c1a8bd4b368d9cd5f79597754593d469ebac51491651ba19890c1489fe43de7e01f55efad5fb53f448eb5d6437f74c3a58d328857f0e21d1f8cd6617c7cfc8e89 <<< 1024 ||| 0x69dc5e8e83a11fd9ab1ab5345023209b6474ee621e27caa4e8dd1a92e7cba3534c78d1329548d55b4eb5c1efbff26125406916c79dc1bbeb7c25aaffb540fd8901cf1a3085a6f26cd249a18ca56d1820e92a5cad1ec5e4c961b5cbd4ab6f1095bcac6318a73bfdc92a867948b2bc297c0be64299beff555368ab03c0d6843215) <<< 2048 ||| (0x8ee6d368d90288c801cdf1b6cde034bea04bb836b9cf43d3be0020cc503365558795c01d627dee4a5b1e276b5e863fe5bbfce1190097b388fcfc00dbf615f4df1aba810bf89a9b380e5920661a9b46e84a2ec147c76132c8dfb529655268beb200be4dbaaddac3eca2970084e296471d410ca62992d0a87273aa65073960ceb2 <<< 1024 ||| 0x3c861f2de714799641f1f170f07dbc5a43277f0dc6ed38f01f04f479030c75498ff809ed831fad7369ba842afbbbc4040b46a39f54f93197a4ae0c40318375cdc84c059a53c25b8ce7469cb47d818e4dfc88906323c918cd5cc91b9c1adac20a591966a875980aa4a7f2bf37cd59f310d86f94f4b30dd9c808420050eb0e0bce)) <<< 4096 ||| ((0x41328ab2c6803082852cc8bda91ba6e00f5893cd20757556d17d2611cc8e243ba3def825b11eb0222649d74e053c25d991734b69954f2653aff237eab4d7446888218c52f7048290f32f26cbf09e45903c777f6624ea62a6ad3ebb87e0dca1a07a0d434510d4cde3b60ba42a7e87f8dddc593d10397655e843415db0970620e5 <<< 1024 ||| 0x58605968c67ad8ec0f542393ff9c2c32285f26f4f8a7bea5101346777fd055d9909b13780c18e757f49d954ebfb677aae9b0b27241c0a59a46828eb42ace985671e23bb435fd3470117c29e1d158d5c20b4524fd1530f54aec7474223b01e9ede59282b963c9dbbd2461f0d9188497b55762b000971ccc4d8ce73f80f198667) <<< 2048 ||| (0x2f9cf9c51bbeb76ac283616d6e1d7b8361ecab46d26814c5b866f6f0f7e01abcfef296fa99d3acf2bf6ae17f1dc0b954d2d2b170ccaa7c1b00c3037cc3a7dc8eed51190e16e40c8e6cee2ef9b30ed41b99012ffe1e46aa3daecf651fc5e523690c721e9868b51d9b9b7519c2e30d56440a06a45c8202753912ce036006b9c424 <<< 1024 ||| 0x874b7fd013cb214b63d2ce0c7a0760eae68b3eb1e7c314fe1d60bc1a0822673c6cd2e499b8302f59b48404f73858e583471bcd3290314ed6b78d1e8db69a93cfc24c8e0244b820ea42d6de3931f44259a793f36638c6d17dc6e10797e547c66f82c52571d1ac46596de9bc7279977673433c5d5b67fa28d6f3ac196acd21d1b2))) <<< 7168 ||| (((0x64d17fc9de508a7e4a7e347eb2ce5d703e66034030b4749c092f603432c2230922484e698c3ecd066de3097b1d9d2f510e85a3ce26fefe81b93aff165410be50e98a1a42b9761fd57768251f42cd2e6edb8548fe864a86be0001bcc5dc1a77129f9568ee4da43130ef4fe4d058bb740159cca9cc271768459c656637af4b470b <<< 1024 ||| 0x74c73183bd22e0fc7b5213debc71d5a60d8cbb7bf77059b3f6a7b609c60e064ee7977d0397a4479f87698c17c44ec2ac8e4a73fd9229d4ec7faa213f5a6c3a2c5291e922dafc9c7f8e04a04067289039b26c16c4857ff80141f7bee6131a6969d402884364b1110f2bb35e1b35a15db18e5a4f144e03740f42796a5499566f54) <<< 2048 ||| (0x426036dec8f929067124bc77fd84dfd9f06a6585a83af3832465b0db6e327a4019420e40dd439b77d6e1f804cea8283e80afde34189b532837dd43bbc1c229d318d832b0e1d693d3aec81e393a0ef4c7d39e6519b48add1e4992ed518a3600b73021f680e154c1f5dddaa266563bfb14f660f21167cace94d8128895cae4e606 <<< 1024 ||| 0xf10d400cda93e51909b7125f9ff5aaf4d1aa469e2048350b3e742565c0ab5a0b3fb68580129f202d19167f84b9b8c92272fe704ab8715a2a8b24897c2e60400c43a2a4e6f1a4f314b60869fbdda16018a85a2fa0fcc3389cce3cf23a1ecabc5de7ab08033f60629b16943e7a658a0ce9930c9f7bd79034e3d3c23a401aa5a23c)) <<< 3072 ||| ((0x633e00195c77c0133efe47aee877355931c473a94e41eeb30809611c7ee24aaef2851dfd449014294aa42e2a88b78f4668dedbeb587d115d1e27d8fa808016b369add4b83cb88c0a6b5b0120d56f41843e080347ff8a955d182d7a780027c34d1a0eae7c69eaaa6a3224579506f6d1ce21c4fc763eb1aac50df28de9d7dcd410 <<< 1024 ||| 0x18958dcf791f7df3665311f9850c506f46efbb2134b52496c007acb1686901a6d975fcc702f2d819ef96c1d84208c448076b2fdec0e1e0af3352316a466c17601fbc41e0ddd4d65a6b174bafced6287468b05c8184cc8a35e35401a18eb4bbb8a79cf634e199dda03d6b0a4f40661a251fb84ca617cc3b4dd1324345224b5679) <<< 1024 ||| 0x377314f59e6e9d4b8120992edf42d0ac9e38d4f387f5e5992ddb29effd9b226ae752abe9c38760405916288ac012730b31f5ce4434846cc91c0d55217c30284422885daf1420d85a6833c64bcb21e134f9fa1287227b603a69a63d356aa3c1fba176721a627ac1017edb2e572cebeb26712e3fd36af172476f55114c0dd64d85))) <<< 14336 ||| ((((0x9976317202a0365d9ee7e6bdbcc055fd4a64ec9c091a751058d3b8a3cf197a0b88921565433be0a275788409367eb629bca222b16b9a46fb0629fc8d8f3f22d63e4458c0611fac22cd3ff45b5015366a8d27c9f3a357912934e66e1618c79665e12932794e3082932ac42fe57a00d19f6935d3507cf4c2428cd099113a0caaf2 <<< 1024 ||| 0x946e6a7416fe951c41da43eaae8626799d31a84617deffa76f175345fd81d8bf2eb956aca70f0359af3cc0e88100313608e056a42d0fe05d84640ece6500761bd920b0abf20ebb5cf38d507fe75624a1b8f7e90015ca6d08f2e9d686aa5f5c69d17a3cd1fc626010daf789a0ccf7a904b74ebc109d44e2cdf7356edfe3f35993) <<< 2048 ||| (0x299ea72eea51cd15973579c51168ab9b3892abae7285028fbda6bd6ea889e6b290c9047715dec81e2ff4771f6bd8f785bc80cc84976a98026ba0ebc1ade1f1d01d4ad3e927c36a57e2fe870f05085654138b8e7b9f825aaa45e9f3f6cea4630ff54df2004428d5564b8e85c38e671b3ecb68141d63c4d39ac0fdeee312f78915 <<< 1024 ||| 0x6bc108223a53c90ffa295af12aa857fd2b0bf02358b5f456d66f11d2a2a9020f466ba6039030a1e4550576eac34404fce614b80004a2a3c96971acd2d9e56cf4738e3a51646db8c742c097aa33dabd3578f73d2f3bbf688a23ef4802a0c6443ffb15511953cf2b4ae034c1868736b18ba8e26f94b9c2f4a978f3ccdfbae0664f)) <<< 3072 ||| ((0xe8100ebef8859b80138c0a4e41668ec6d47007a4cce6dd56cad3517ffdae89fbe4d6cbb71fd0d25fab54dea2d8af20f69bdb6e8da2dc3a8dc5a8c7549a88daf994262bb439485059a7679f73d82b0000bc8ab6f6b675f57bf1caef369132cb270d77849ed46e30c1ca3be719d59d10c9710276d2ebc4993aca1c65f852f232a0 <<< 1024 ||| 0xc99617726d0ee5ca2d9595cfcc2c0fd006592290ff09bba20675bb13ceb57b60a1e86744163f9fa3e41350ee282965719529ddefeeb1bb8c7514ff162f28592c20643d92ac2691aea1158836e46697a954b71d4292d6f7ad5fbdbc65d45d4adf496c8e879bc1b16d7555d23dd1efd697fed2ed7aca754138488ad1ead21f8969) <<< 1024 ||| 0xc55fe029b3c2851b1c96d155291936a52e223a2363ef16ff5f2061139578e080797670867ecd83dd1e1bb6ce2ebd608756475dce69b6a5eb7163d89226a799424749d61c67cd73bad839732ddec23da4ffedafa23de0ed3786712d8ec98684f2f7ebbda3628f5b0cfc486b5a8fb3aa34fa940d94217fee1fc303c000a442a32f)) <<< 7168 ||| (((0x75a7f259d2f2cc9b050ca607ab92c508f5195d9ce3479310b77e2661fac902c790822dc4f611c7b24d68fd9c135e0a92710f0d450e3135b94efe924fae811721fd469cf7a008cf13875901a465b8631b161b40c6406a0a4e40a65551b8b8d506e8589856c92691848612955f7b104636eb6769a4ead51c7f45fa9fb413e495da <<< 1024 ||| 0x366b29100d3efc002f89555dcc034d8edcccc2367563118bdd2bed4781d113d984e49343df21e293181ef8ee47c0b8dfa8a07cdc88f1e85c3392e2a52fa0df7b1214c489a224ab67212c596746c37d3d1514f899b6216a19947d4e8a2a30df3d199c9f31b5501128f8a495fe8793fa68327d83c48ed83b1e408da8c721ebbd70) <<< 2048 ||| (0x5ec9693128d7ebd32caddcd5d56944f88c2f146c3f1faf383bc6f122c2c5273a8bf853331e0a0174ea95c8161fc0d5582f2428740be6768abe450a784001b44cb660942c4ffa100d120eef2132c66260518d59b0f8212c5eec0289f54afead21f9ae69659ed8ea2dde28e0e889251c8ea40e7de0dd04f99958268c2d75edafff <<< 1024 ||| 0x6d2effd6cd367ecf5e9a75f1750c250f340abd91f128d2d62306d913f302fc70eed8aea9efcc1d3d499dac16017dbfbddf414ca9e110cb2e7344f8abf0b1e22765f3cac0142f677689ba1a343169e0b1000289b49a15fcc1d5f83bc301b62c767a6ad891d5b353649f4df65927c3c797050c63d930e5fca6670d7449f14cf901)) <<< 3072 ||| ((0x97c397cb0437a6577d083207f3e669f7b095067c9dbf6d383dcba2bfa382d7ea6fea8150ba594c452bbb26a315250bccfa29856eab129684047371dc954077480bf7732ee587e30ad9d1d545c2ff55e8a2c540a819b011084f9f67bbf12fae070fd6976ac3bec45758c89fca9b87fc015bd79a8540f375c03cb32c9d2162f6c8 <<< 1024 ||| 0xab2a25e7bd1d0001522d6e3f5e62dd15855697c54b5496224bca3ef0995a4606b6ea6cb59c1e6de625a45e62828cf976a494cf3e01687caaa59f79da8bddf40780f09271ee3aff6b169b6d9a4498d3396c0f8dfe4c3b9bc1705415218d5e1f96634520e1d2e62689ae145c2dd6ebc7d86f3dfe9fcca59b0603cbd80ce2b3a7ec) <<< 1024 ||| 0xb336ee9f8fc2863f7441b9451bb6852ac8ce85004a7c2d4f5c1d46f5c903551c9e68224b3c02aef9b4fb80bde0700b005bfa940967b6e318172e239d50e1b942f54c9a0cf8c6209e0e60b01560c68575303066a659c58f3b86c8535bfb1a0fe302c1b2e4ebfbfb685119a2a53cf6d5f9382b3e94a27e5bec33de92323f948846)))) <<< 28672 ||| (((((0x536b7d8e64829e1b9d0ae1fce6c45f9c2f9696c7c71d3a8439cf129e61e5888ef6219a1e8b93bea742eeeae1eb3fdbdbf7e570b02923df60483a63a4d4e6c128e19f2af1103291284ca8cc6e95e51204e682b9dc85b47803ecc562753c6feb65bf201886c86cda202cb0e59f276e8ba8b89a1f8e8444ba3e4c6e0d06c96ef3e9 <<< 1024 ||| 0x274f65baa2a9346e9330142c83fb263f0e2727ef5b8170b3a29dde95669b239ba22d41e31c1ac43a51068e114c5c7ffd80ee18af192887562425069ad761b8c4526143ec7b37e5ae4ddd71dbe6cb8702d90d75f6cfd6d1f47cb7c31596a4f038125253646104b717caa2f151bb155190f2a76040e6ad4659e673fe5b0ae2ad8d) <<< 2048 ||| (0x2f9c5fd6c0e356cd509922bfd19cd730d6e6bb5671b8c15e19e8353cec54a352ec4205681112532daec215f420098699008982c38d21e1787dbe33d626988955addb7b8cdc5d7a60219e09519f63da0cc84f36a8e59640aca261f4996a86e75dd3a0d47a947e49f843f2c401134dcc6d987e58a9e1f696cd6d7081e1e767c8b1 <<< 1024 ||| 0x7a3ce24c0f3dcf53c2abf3dddf09a848bb7abafa9be11b19de74dec9fbb62f10d09d724b853164bfe27012553d1cd343249eb62917d01b7bf57c09759ab41293ece020281f1ff72d135c8a0db31e7f017bf8d1485da022379233c5e06954eb43204228705f84544b0b1a992eeb6110fcd014057e9fb54c0035c5f24c4cb17451)) <<< 3072 ||| ((0x3b616db9cc0af7d057ad677e7d05244253adf48c469834ca211ef8f89b417305d4307bfff237bad92a45adece311667b9538ef134e5d7db096a3bf4c978a19840a9768bb0005971666c4e87dfb73fea3fbc21dd28fb0c0db0ffe672a477c291aedf986e3d98dc4320e4ae42a02e59e3abc26514fbbc98fefcb875a31d96780d8 <<< 1024 ||| 0x8b2e84dcc8d944afaa3707b2cee13fd3c8c4fb822f689ea141bffe91909903358452a37b10e0dbaf00777478d242c23c3e4d44b3036a791963103737c81eff5fe48444c1be111e0e7026bec44929f382eb893940eb1c5db4b4d0cfc9cb61f5d8aa23d6a5c52106a34dd71714ad86dc89a36c6949fa72c4669cae6df901ad61b4) <<< 1024 ||| 0x6297ed6f6e2d03d586c4bb110c3a32c2cdb1dbaf286da2eea82395e8cb8fd42d6f917d13c74778022d0bb61df417de429cec1fdd00c17fc61bcda18a48b3aad0f578a79ad072fa666d4ff2fef91e8292568a887495c44ba854b98a3be580927a60c821bb60060d867a63b7ae7645909acae5f87b4cdedd963e741293b3c1d926)) <<< 7168 ||| (((0x39c5de3fd5519c109b92890f856f6a7723b3423e89a39d937da703c17d88fbd24a714c26ad7e24c4aefd5f031a45ec6354ff66500007ca9d8c5fe593e5652d2ee88b61d53b5d1d239b4d9f229742e787722162a64c090a69e382f8b0379dfefb574a503a44ddb3d2c1a531d8ffe8b88119f7c7a66450988af8cf5624a11852ea <<< 1024 ||| 0x3fbcef1d1b997ff70e3201d32ac54ce6103e345d5900660e35a5dbe8499e1783415dfc6d1ac617282be5fe9a031e368246e1b22ec778b62eeed2f463532a222f606992e46a73deb44b0e461d015eb9149052ac689051e428dae8c5013b1afa9e584b907b3e18a15da46a00b480d41d3fea326b729c2add56997a1d90d3c0095) <<< 2048 ||| (0x75559f0e0cb4d1b97128f490be82e3c0b8f596d0c840bdc1b03590aa3fbd25f8e51c25e929f44083c22fa1ca25a5baec4f8f0b5e624cb017fb04aee8567fce66769ce973cf5a8448119315a68819d617365a511752ed61fad29c5f82d0905a64bd6094de7db8cf6472c4578c35e1b1bd51653def778ceb773a8086a16e53af06 <<< 1024 ||| 0xc1c0b9b30838a44dbdd3dc7c2ff45fea726ffb78bec310a3fdf008256e3ad8c2e0f4436e4605df07bbbcbc0d810a4f508a19e662f484acb668122470bfec610aa74339c1a718854790d49438775ddd43b660de6351fbb35eda3574c1a1ea3580126df3b601896dcfcaf7aa70512f969061c51223fde3044388b564d9271fad0a)) <<< 3072 ||| ((0x1426499f5ee5e1e4ec0c5df82da9d3c7cb97ea38a7c05966bee2d66cba080ea158721fffc0ed06071a5be9061242c6df5932953d031ff4a8709ff8db3ac0c56ef0aebd380ef2ad926ddd4227e2a8576e3aa1a59353038a6b4b3219e961e3cf8b9343efe335c422c8bc874f328773d68b8e14425f8b2b797e6e6a6a805fbe338c <<< 1024 ||| 0xd8bd5235cacf2e7ef0578797d2faca18e9f8aff47eaba7e222f0dc04a03e64eb5a2022ca82d43fc845961c2fbcf03a5244d2d2a9da8f0cc24b225b106d1950f4084c13564ae1b4bc3d1ca009896ee0a840809ee065c2ecba2ec066dc8bdf6431cd19edd0002d1e4d74faa76d5b9c0b6d685f937c91066cb9613866e746e71ccf) <<< 1024 ||| 0xb5bb08d92dab231c01935de732ed5599f6105e6913f53fa0945ceb80fc7876bcee20cef9c417edc1f166ac9656b6572a79494491e62fca1f632a34b8e280126627529e35c7f89afde0c461dde43fb619a20506beeb32e59be1038bfc6d1068554c0d4618091992e6fc8fbe087fc2c647ee1640d4aa9c8bdff5df095a2bcc31ba))) <<< 14336 ||| ((((0x423fc664a295053933c26d0d5a5447f760f47b0ce58d9388d5fc2138863df49941e43a8661fd748141409057ce3b432a6ae681d0c9a68c7c8d170372adbfe909fbe774660cbf28ad7c2cee8061a6c79c2eecbf189e9ee3a2feff1d03ca9d6c27b88d2ebbd516a78dcd295df12ad1b604b47e9d0a69e7f43ea8c825c88e880fa8 <<< 1024 ||| 0xa575bcb5b2bdbc1b5d1e94347aaacbea467e183d74b76e9ed7419a63916b4f90763d3bf74a673c4884db83deb5df6c70c04a6ef1fdb5fbfa06d360168165c98fdf8a273844e3322a6a07a8933f28af655554a7846ce397f5084c4687d578c45ff8af63faf1dabd2245930758848557155361bf40be2db64889e23c79c9ea4bf9) <<< 2048 ||| (0xbc3da11bff8eca05b596226bbba5c245935bea2dd1bd48ae8b88f5c9e8ffc4d597442167c2edd3ae5117c1907e2913b160e6dd04ecf6cfd356ea560592709bf267da8ce61525269938af7368a249a76c5d06187efef1dc2353a65eadf52cc23ad65ae4cd4fb61a8b40d144bebee6d5a85c1c2f944623048e690b2f91cc89316e <<< 1024 ||| 0x782f581ce5a56a41112c12a4e3c8aec26853be58e52bc2692f64332d151d8c48ddada1b273727f61cf07c391475eb36c1a695d53850800e44c4bacd34fef579781c485adbcaf8edab652facbb4bc0f8d667a36bb4b131b7431684b6c95858c316e7ae48f1039706c1d559a68fa70668c5bc3f7e14247abc450caeda9d3e3d24)) <<< 3072 ||| ((0xa9e3f87908165c9d68c05f4a17e6802c3a8388518342bb58caeca0f3766f549baab21c13c2366871f5d912b0e0010e0464dc1617f6fafab1a0013d7fe952818d579b2363ea0633a7b73554b14b3eac46acca8ff91b7263d1b77068f66611924b5c53f9456cd8a42004c1a25b6427e2c651fead399bff5e5bf811eb64fff15797 <<< 1024 ||| 0xb2e0df4e0a70d95723c130dcb9633b2a940059bf282d925f67a818348588175499bf8713172ef2889b8b63f7a4a422ee03730d8522355d642ad969af8f6b052491adb04d1480248bc9c4091285b442421cc4ea446a405b1f9a31542385795a46672bfffc6f3948d1fef6db01386c2e9b943d167ec76446c0943c91715898cd43) <<< 1024 ||| 0x988ea62637f785f06ff89b2f703ba02df9b3e7b04d338442a20e88588d16ea32aa5a3c8cea4dce374f906ef01be3120b093e93a01576fb9e2c974d438c409ce7f6e247e8a4521185cf7a24ea0551fc842ee7f87a7a526ab8dbcd52e9810dc94749a5df95d57e1593309f0a7bcad85cae012e318eb5d1183ecac6a975b1852a38)) <<< 7168 ||| (((0x56024f5ffe9c9c6396b04c3e2d09ae5fbd2819c44ada3e3c36230c388ffb653d711d76f7f60d51e856b0c69b88e7f88abb02c35216fae779d87f0da9ae1e8607e261bb9a11af381ed85ec3456d3b3c38853363a53e37a402db67e85885f6cb04db972be40b94bfb3eac94d3e16744db30980b87ed8674ebaf51eacc6b02c6475 <<< 1024 ||| 0xca2b23d21b4d0dce1c346578ca31a828d29fc6546d4cd0ed2f3cabda914ad6e7979adf6eda19c9ae48f4a4eb12a4b47faae397d8477b4ca08a2f4af2e4f3e997957c4c26e5e3e983fa1bdf355132d43eba738bc0ba404557b1e1b2fc3937da1dbcd740a80fb9e93104399540e3d09d4f4029c25a3504eec4832d6b40968b64e0) <<< 2048 ||| (0x53e81247bb5d1b3d18b37bdeb39beacee15d0f2d7278797a8323909bef6d85298fb08a9a81874369c09ef6cfdce32c27853644bbdfae091e0769f4830149362a7c1dfa34e7d1314217f65c0f2874d4fdae412771899c0c7a999e49ec34387e962f73f7ac9a863519ce6234ca59403db8b7100d83f3cc8f26534d34b38416624a <<< 1024 ||| 0x92a33826f40ee049a3c6a7695021e7c19e38b2ffac2b787af67d6ab5e1f9735bc621c642fa77960886b4bbda62509713836e0713afd5e0789581801e66161d1e6c5847d9ffb4ab5f51aa477b1fab882e35e0f143c3942ffa28b1355baca3e91d6a42908c939e62ad75b97f25ebee281e4c30342b5a65abd206f18dc4f47bb240)) <<< 3072 ||| ((0xc598e78d1503555b35255eee23c4bb43e7b9a1c79450373c8cfaefe843cdff19582fc989341d5351c9c5eb3c96d7fffa11dbcba545677f9b4ae2cca45b735bc45f5d45df9c62cb66fdfff3fb4a3e2cb2cdc70e8689f4a0a76c90a27fa4594aaefadbf03d0e2da3a279870c21e670afa548cb212245fc3e93f4f83b9f80b2f904 <<< 1024 ||| 0xa9ef6775124de65b69a68341218b19831123281ba749c21739e1b73d45a56972a3d34e77adb884be916392c17254496141f99036467c7ef7e66247b26bc85f21b3288dda98f9ef1f3f26366bd3fa65cf12e09c6fba81fda3744816c0d92bac9dbea3a8242969e724cc65c51e7f924aabe5f0fa1fdece78e52d269139189c9e0f) <<< 1024 ||| 0x73dd0a8f247722d1ae6c959d75d8f894c4c36a3de03590b8eb346396745ad5cb69d1273d221e9324d598b1be3deffe236b976256cffd76abe48281dadad877cc3274840c774d6ff074cc02284aee9510a4bcd1a0a00fb2d8e62d49a5b2fcb5dceb77ee048f8c00a8152d66a20f9da843658e3c78000a926523daa0432c843cee)))))) (((((((0x9e97c25d63f992d78a3459f8fa2f050ac84cb94a43cce8cfe0397adc1b5bed5a5a22e6c0582756150090caed63595e92e3d65d08edc916ee8adae90e55d23a532ab9e59c92230cc03613edad499d840a81ae7bd48e01ac72d061551308a2a94d3a147 <<< 1024 ||| 0x5441975e8fdbf5e65e0e88536459cf94c976b4395f6b2df64934b7d508f84e218c618f5d2bc0d4db6944939c2003bc14e94cca636a49130408525a2fb3e353ca43215fc22f006690eaf7bdaa1bb0a7800a95fe6c8470e503dd3f7fa4aef41ceac760d31ddb3900d18d8526ae71b8483dc901e67ccd1a03170f30c0a7b93b753e) <<< 2048 ||| (0xee9ce0771676f520c6b65076d6358cc19419180492e4df9464bc3c5946357e4db752a46bf489fb2d52bd628451619d8b2a1baad5f08ed93b477de4d0b915bf6c973b020f5e594a242e976e22c29e902e56199593bc2024214b93b07787cd26f196e0fd369f3ae4fe9fd8838f68b25984cc7ff0e2501e5fd230684c5b9e684c43 <<< 1024 ||| 0x12cb17a6401cc70ccb0ab21226463e20918eb9f62698d29ddb2bb36512dd9c683c035a18eb4bd71ba040e3c162f24eb8527c51c55e9919f63a390f20d476308b1a94077670284a26c78fb445bd9d029b559123eb9830b91bc65aa0337791ecd8621bec2d1f0ba2132d6f1ee2cb7abe87a281711841e8ff0d12ef7c87444afa7b)) <<< 4096 ||| ((0x69205fc61b3743c1e352b0a930507aba347e5bc4489c1d1281ce45542a7aabde9ee7d6179e2199f240eb918015739e5fd233f1f0eb77ce7bea2defbc8edf1209a1dbd5eb5705cc4522a417760af7aedb8536990bfe1158ade57ad332c467c0d0f83302980f645d34efdca9f87b36f549d4e55382287813cfd445705527ae7819 <<< 1024 ||| 0xfcc00477adf3fcc7acd9567b402f154c82b076fa619e4733e9ab7b9848d91a20bf81df118e97424bee767cb0476bba4e774dcc14568e3081d088223bb99c0da0ef3ef9ee4e50df99cb4555322aeafe57465872c1e582931e7fc732ec671daae1392f57e1bb8e400fef2343ac36169c83475ac01b7b94b49509a5df4a2542d6f7) <<< 2048 ||| (0x76248fa4dc791ee7f06865df6ee08aca20b8e9036f6c0156cf2203c98830a994ab490f0d7f7eeb76f582c05083e9e67bbc649e4ffd0916871154f95222ade7d6700c8c13ed92c262eb9534195e31e52f6214d9b170201de3b3884c8dc83a2ada81c493a1cf4e1cb9aa47e01a859a27b004422b081a64de099890b5d40b80857 <<< 1024 ||| 0x7a9a4aee4117127effed8d61cfac969d8ea6acb1cd47f3b9659fe4d6170da13b2c22a0ef707661b02846bbb7bbf9f9827c2c5007f4b41cadec8286d27557e48d153214efb91747685ce87e82d08598e0bec1c793f4af854b6fb509ab0c2b47459d897e963993a3940db39fe8badd22a5e1086dc2ef8c1abcb98cc377bbcfb9f3))) <<< 7168 ||| (((0x536b22866f71c81b6fa1e625d30d1cfac54401c088b206667c1122d78aa503e111191237f226565368a5ed4076224d8b5312776cc1178457a96843980c1ee1282d8c379e5b26777833778e035bc3b096405be4906266898bb8ccc32b5f3835adca7f4857ede61fd04229af4497ed0cedd2340f52d47ab59eee7eb4e9743d80dd <<< 1024 ||| 0x7948ec54b2f33eb88072f717cc6a11dbc84f60901503c19a68bc9b48ee7071c6e150a509df8ccda7e5d2892ed8d3ee63a60d877f3576ba4f6fbe3258a5521780f07cb5332380cd2c166fc98dbc8d810edce8fae6c8e460ec9d8ecb32fdef9bac69e86945406fbb3c72f2c478ec80c7fa0a73fa61fbe0fedccf09471a74545d71) <<< 2048 ||| (0x805258531d94dc83065d8e62fd9cae0b34d7eef47d2f85bd4d068ec20707bcd7282afd464be880adce64af1f3700a5c86493bb45d5647652b25bb1ed2819dc6c3aa27ff50f58f37380ed185bd360a9e7496a4a1745511e3a62fafe12e95ae467d16a2b18c22ef504516b7d0dad16ec128f83eeda2766380439505e249ce04b2c <<< 1024 ||| 0xa361efa38a727cb439797679e19e228e58049902ca651bf0e6e7911865cd8f890a5e50b994aa68f76b47dec650acd2a2eccbb0f9a0649be05d33f0efec303a55f5b9174fb196769d5f02cf147ed7aee00fc29160ea61c247500faaae12ae5ad36202a03f5812c71c335eaa4688399715032ec26b60405098e576ff0963eb26b0)) <<< 3072 ||| ((0x46c9b3709e15f488f1a05401def5f2883d2da7ac877df91587e43a89d1fdcbb4edfbc21ffe8fd01a333fe3d97d70f9ce5655cbbe81f134b2b794339dc867c2db9c13e7942d76b9f7d40dde35aef140a2d2b3c20010b8b2a4067293b491ca54ced9a64c8b1a9ab7fe478b1e1ec6b461acd48f6c853ab252fb2dd1baa128faa565 <<< 1024 ||| 0x99cda66afa6bdcf60977f9f7874f89d8b3e8d7046d6ae05afa74e63a1a8433054b784fd44eff0fc4274fdd7779cc6f649ce624dba76242dab0c5187d7e8d627dd769b0b0e81bbf27f1e3b4f942525e2a44de3055315069fd61d840d35841a7b1b10fe232882152cc9d29a6bd0d019d5e879cea864f7ce1a8b9e5fc12c9e4ec5) <<< 1024 ||| 0x1bd259cdc42210c007406232d42acd2729e1b66661a3e48c3a326d29177ae156258314e1198e49c4bf9000c4e7433037a612eb45ddde6dfcd32d68b2bc78cfa517b445be03f3dc8e0c80793592bf7ac7bb3993fe2a1e43f8fd166220548444ba2772ca2091a6069bf0a546cdf5633adffde21b0a3996af29271010d6ce7ca229))) <<< 14336 ||| ((((0x2c099f12ec58a653cd493ac904773ac12356f3e67efa531197ffb84d10a45da949ed4fe263f86222ab7e061663701c0523bfcb8fe48f06feea346c1543b5fead5fe6701e90a3df4501fbb0fe0106640429990a97ec494475b9745f2666f8bcbdb548cda5bf6665b4b2d74eea11594f618ee8f2ca7fcc9dd30a551fe24d54cc08 <<< 1024 ||| 0xf512fc8bf2809f78ab9ba080a0d8747a75669ce83d3dbdcd23215a6019008d9a5ba8fac93c2bda8c9290a2d908d803ca7839d8cbafd565d037bf039ed4bcff93f02543d9d1bee37ae0df33578215e65c6190319f1a8f9eea896069d9a3d80d68af31a2e69590660ec89ffcd2ab92d1239eb1d4a8ff99675b9d50d4aef712c1c4) <<< 2048 ||| (0x65b8caa9c828e7083b64d276cea7ee781a2f5d56aa2b7abfa1f81bf9152ec7c20f1be0c95057f13e76ee5a7ab87e88ff4f331f6f37358dcfb672bc4a78d7e036038dd3fb3d6337a89b46f4e96e67a0d514f674abbcbe6074bf2a46b44d147cfe76301debe0d04231b8b32548044e6a29d658c94080c962959a05a5b6b77a456a <<< 1024 ||| 0x5d0c492b776d812433a6a16d59ec9e7dd307055151c5b9fe6b3e649c3e9a360e2b9fd21860660e96fd9ce2629b23bed88384667b4f865c5afc0e5869dd9b9170fda0c00a9edd990f7c4217f58cd1c270d740b0e5b7e39a2ee92c39576ac5478db21ae0657dafaeb412ed1e2e5b525e502c1cd44428ff1a5254bfb9c15e82a2f6)) <<< 3072 ||| ((0x8ea1a4a1224d0a42f036e3426c0a081f627a4ac7de625f33a7e2e803f835c02a498c68e1482c566edc3127bff01f6c7b0529011949d82506e7689df125c9ca68d9a44ff8f48ff605ffccde741737846f167ccb5c318781c3903a715be1fa47408e26e5bf9213526e237e9ff4bc35c2448f03621227f7bf36047165863becc8e0 <<< 1024 ||| 0xc17a16eae8e4a135c13a2f5fae44a8184827e50069209fe9d6faf014296b4421d4a4faf834f84aca42fd58e91e9b306684b92ff848cd741fa4b0340cda35fd23debc39c7cb5dfe8e90b73487810ae8f771402778da9560072fbe07d11e40b1faea76c9f6d92ef1c1e166d3959cd66b714d9e744a5a15ff3c1a583debf16512a8) <<< 1024 ||| 0x970721c5489415be9d4c17df6a31b2486bfd3ba8d38fe88442b5c75d5aeb6bbff175c1611d50097121fe15355c0e41d9491d156708dcd236593adf0ba5f9d9dfbba9edf2cd357e297bfd66807415280929acc64e928e721ade3a12cf559735f75eb1a74b83d35f3319caacd4a480c2cff4d2aeebc9d962037136eacf83d7971d)) <<< 7168 ||| (((0x750cce2117beb7ae60ba4768da4f99c87e6dcdd0071fbe8f7549392aebfea68a4be0c158ed2e47e7d510099033b65f919bbe2077b1ef1edf313a898e8947ee0a53bf9b0229724a11c39fef8be40341bdbb40f385edbd5807017e5bbf1594c3f1664de612b68b2d11e725d17b04b8231492a968c138bdca09b4f4cc4c47bfd19a <<< 1024 ||| 0xd213d83d055a88e17b9d27ee41330eddd13dbd270ec0c2374bbc62bfbc74c2ea7ae225f4d4f017542acefce4dd4f52f86b3a2cbd266c3193a0666cc5ab696e07a5972bd20e1982f8c6527af37bf1512cdd6418ed1ca2e858dd798a25d7f17af1973d73f332cbcd33413fcd7a7e9937404ff81ee7949e95fcf21a8258e791931d) <<< 2048 ||| (0x18e968532863e7a9627c679643736b4444bd410ab4ed827718c586d6d373055daf975a8abfd0bec30ddcb09e2753ae8ff06360be211a73d95e3587328f0ff7018e00524e3f1ab1b497a1a93b5b565dd1badcdf751db241d1312f2a1ed4eda1b8469053b9755695889b78edde6167c67c69e695464b7cd92670d8f72b62624a3 <<< 1024 ||| 0xa463de5a376cb94fecb1d8ac69955b38db0f64c1240d71b2653d27e136de87d7279d76bc73f7b46bd22bc9a35b95ce3d20907301fa3e3481092bc73bf82a46976f390adc66f8eb1c10486a064083c4c458ef96708d61b19d661403e8a156b3852aeadbf15f1baeb3760a9619b223c57760f37e37cdbafb267f76370535e88709)) <<< 3072 ||| ((0x9cb3bd53201500fab1d2ee5cbabf855dff012314e5668197ce285a6f6fcd76cbf78f59f9baa8611c344aeff7b1ccac6018450d5159ef2c2514e6f47ada9f6c0540753e935ead9f36b55c3cd8241d2af59e7ddda6b3c4388a9e6de6425f2330ff7baab4ce1af4ba5044c3ad85bb3623a3ababa55ea8b2e9ca74a3672fbaad6dfb <<< 1024 ||| 0xc6d8f2473fe001e0958368b82bdb79cf3c986b157389cdccf69f4936942d97d0558e694bfb764ef6486280b0f4097d9c2a5d67e1387235db392283e032cf42f88a46fbc80c16315333095bee6fd5fadf06728583c0dca4cafaa7a9642f5e6e7097f00a7439984b961a814b588ef10e2cdace38b18db9cacb6944ed32fa8fc00) <<< 1024 ||| 0xd900ea679fdd400ec33ebe5e9b742463a8c25350dd2d5fdc30a3c623a9a2899d6a3b4c7a5ac6d176c2f1c380f3c49c2beeac3defe0279bf5b93aa94e23b5894d5559ff8e1704eb03a286a416a784d9f273c2fdef36f4feda80d6920767914ca2c9aa8a8831eaf961bb4567becfc115b3d4cad686014e80e9da3aa01cd318745d)))) <<< 28672 ||| (((((0xff568fba2d4ce0b09b4d3f17d6076494e2a231c4be8f4e69554021deb9fa073975ecb092a0f1c96ba1913222ab4d7bfc70a91d962611600130e425675b691b696c417dba343865af008f1cf33b3e98dcb202353e82805bc9ca102795563d0dcd45ae146b94d0d99b4041a250f46fa9978955760821be99c9c3cdc76a1905a99a <<< 1024 ||| 0xad17c02ba2b9c5a939d638b1d4f8aa658f6fcad73e312a57b751d5574d79e4608b3a8976279f31a1add96c5a8f1ac007150b09089613f5d631c299b751ec3a4331c805ab7ade99804bf7c22d512d2b210c0e4108b0643a4a7370918f586fa8fc5b791bf9d51d8183d1db09f60e69421438baaf152e58c10ddf97327b87d9a4e9) <<< 2048 ||| (0xf42d42a8eaea5fdec0cb52057146311c8dd9e1d044951ef1ea2868cd7bd36a6d705697a12406e9c31a2b7c12ba41ee5e09f0067fbf279183f880f8dd943b4281b291038cabc3ed54020be7d5ac502e4b79ec5db1ee5f344817010164af9967c9b95a34c5ceeafe097ca17f2bb4953a024b78dc9f3095cb3e44968b141334bedc <<< 1024 ||| 0x87f7f55e0df5389a0fb18c5c8d34331b7f482534d7175cbcd52c075dfbb1e255578ee5807a9642ed10b8de9c87d6f14f1b66852aa41404904e123474d45d7dc1bc852de3ac65fe83adf41ffc58b01d976686ad3ddec6a0977d00c823d6741746d34a26df4e9d177fa59c639cbb6092e6007bcc18e96122902a072f1d81333c6d)) <<< 3072 ||| ((0xbdd59d5486315cbdf1d0c5186946c258a2985d82da32827b78c1c757c36af6b8849919a1ff06b20265b00177c29c6596c167d96b01baf62b8aadbf22d29d016b2a65598044db7d4f869b75f74f84b890a027fcac91e60b8fbdb07738d54d207c66871c159c2cc5835b7186f3e8ab2f4ad6a478c0501b594185bc5cb5f2dc18a5 <<< 1024 ||| 0xe60be906b732e00b7abcce86c5ff57ad78ccd2be440fd3474706aa574a10eec89b4151b9b8af300be1b024c4a9ecbaebe314b17bd9c1dc007621d190138744e491a7398d5f4386067c3ed34cee8237b3408c157f28d5858046a7d64dd408c475a0e7e277ab15cd4307c554924d5ca4ecb1b8863411d4ce95ee7d38a485958587) <<< 1024 ||| 0xcef97322a55b336953bba275e65132feebedf5246151daa85ee9edd5ac79154a0ab2eb15030a71dd9fa78940fbe4d79097946fc5d04afc87d163aae8e323a8d403701253b7b31e2f6ea77af2a6266f42abcffac7e3607daff43c4992e34ca8097d50a54bc563cdc1a874879e97c9a5d1ec23b8bbfbf4bea2ee1182be2abfcb44)) <<< 7168 ||| (((0x681677be4397852c1de5db3611dcc9ceb7493b413e7fbccb6983d45dc2c87459c689590ba95d4a5f4f85d773daa9382bb88af3011ff6bfb6289ead01098ff1b17c66f26deb7e861d006bca56ce8c140faa60b8054d1a1c7ecd818539f57e255401cbadd7f10f207f5a49c55bac3c7f6413fd92c017ff73dfcad74c78f0c2973f <<< 1024 ||| 0xfef9b5d17b4f26b038a43fa5689d472b6c865dcd6dc6fbd0d631e5fa626a0b8328dbf53149299ca96a65aad8b69105889318a9d55d2936cb28489d71d9f32e759dbbb8b49ea355142a4210b7a7f35d359453aa2459d24b89bdb3f9497c4a96ac46a3730120de6a4b44bc929d1f2b74d69367f4f3da761fbc6b3dec1c7af81e4b) <<< 2048 ||| (0x8b4a492eaef46a3c0e2941e063f0302b4e8b85f1f08000bf147d08aefba2a125c8325e892b31c97611675829251b22b03805582469da1a8b5ad864e2e8fece6fa96920f1f573e2f53ebf5f97938ffe9c3d18af5161e6666c3b2d58ceb469614f7fa579a59ce8cb879517eb8e8aaa7bd9c5b794f1889cecc2c8313d20b69f4b98 <<< 1024 ||| 0xa2fc82f1f415592327401cd25a166fc703633ea26958945a7cd478dc25483fe43cf51c3fe30951779a42fccefec4c2c0ff80bc3b852a2c133573e00c5fc94ddd8db4b07551601c93ae91b0e2462e1e2a650503f90de97a2fd623ddb3e443133ca5d77770884fe6e6c8d43d61e0faadd8c4138637dcf5d5630676e089ad2e2f41)) <<< 3072 ||| ((0x23f993a4d24d4c275e77c639c6a48472ef1904601565cf0de2dbd150f0a0433136bc1e4191bdc092bf29b39e7c229d07044f34b887963efba5db57c5e34867145921aea43e7ba6328635a0ffb81b009cb2d110fc1f417b645bccb31f99978cc805d34420b907d91ba1f8481df55e57811c00ac0d70ccaa124fa46b23d6d8e946 <<< 1024 ||| 0xf360c73ec3213c88ddedf91268de242ffa3f49fa7fca20c2c9a8d5f7c28b71936d5f6ae08ca329a5c5097f7fa6b99fcc95124e51bdb74dd7259e47baa9d69ad36a505ea952acaaca874724e2c72817edc922e92c26aed0a99c6021a104f7d0d68e1f81f13ce1516c66a110f7ad9113dcebf7bbbc78b630270ba3097ae19df8f2) <<< 1024 ||| 0x2bd975a921c242fd298191cef22c6daa22f89be4598fcb96d93259f63882176469aa035d52b87d3d829bf48cbed500bcf6b83624dfa8645e2304f49d3679e234fd087166f1760672912f7bb56a14b460f45cc6e6fff13b185b1ca3cb8badcb22d98a3a1a631fcf5249b0ec2638f9db0d730c5439ebdbb13f360e76ed66a8c762))) <<< 14336 ||| ((((0x2ffc4de71854b95150a5843b7bd1ee3c515a90716a438dff5bb554a30980823188f207f4edd3c19e9291c70e8b93a09ee0b99562978cdf07d0c35e925bad27470e4fd0a142d1702c4db2d3a802f501cedb7f96d2076b10ce0514a1c8b8640a4f68026d5b520e6a898a001d919fd877469e803e9b12a35cd1039f74b46daf640b <<< 1024 ||| 0x48a61ed68da875e84116b52f16f8c7ec81fd90bfc6d575cc9f56df24dbe4eafaddd322a8596867f6efdd20ff18f72e7c8d510998d93032ec56bc49f8bf3e663c1f6e220f9bf768a7d09a80c70dc799deae04919fe5d6b8a1abf50e248e14d299c37e0b65e028bbd3ba045fb75328d36ae9f6de62eeb17fef80b704ca7c54a1ee) <<< 2048 ||| (0x2aa1ec759c8db638c9430fa9745bd1f9894ac14659ece389c3aba187e20377e66f86319ff412a9ffea678c54285dd1964e7ee80b0b3094f4aa96096b5a38dca16c92aff3c638ed24c92f7997e6ea0b95ef6302d6a185f17b062d99548006d40a997e51855c8cd917f2df120a41d40d5fdaad524d87b624d4a917725290f7e8f5 <<< 1024 ||| 0xb74daf3b2707d37e24737d90b08d63db750379af2163113901f7f128f6de4e63e3582efa5bc51c5b35c1bed141c8f611fa93ec405b9c0110333eba6cd33d47ea0200021d9c8599f888404e35a5eba198045cd845efe71302e190d0c4095a3dd9320deff65d1779acf910810179cbd8593b2f70807e729d624739eef77d8d73e5)) <<< 3072 ||| ((0xa686595b911d8723f991566173ac513fea4cf56895a114bc43e975c58a7294feeee5046177e2c90387a7d22413c724215196d0d7685ce5519728e228cf923c811b4ace7fa313687cfed985427707fa0c0932e3c632a87d18b703bfdde49b821677e8426fa3d1db347af68a6dd3124370d4a025586216c1903c69c2e5e21b70e4 <<< 1024 ||| 0x5093c083d6f611e4f5ae7239ee0aec197de81cbb4450f866bd0ac6ae0fc0d52f05f31260e5a20564ec8ac50f5ad89bf9725d28c1b3cb000671079156a34af86ed29415d36dbd3a7fe2561910c8822705a9f033db5109634fb0d9396df1c3035f2c33ea5c75d97a450b96576933fa5552077263b344fb3d7b59584c117c5d0771) <<< 1024 ||| 0x15e43ffaae1c842b9bfe30f085422735618dd2f840d4a3df13256c04682662f0aa21ab1847e1579cae1aab08eaff5f4b5199e7dba788b768f0ebdb778aac0d1455c2f13044cd302b121d54e6147347cb0a37f08159eb00ec215f9eda6875a76cf9ad6a38491125ba7120fd8cf0025921d2530104e3096b8fb6b7e0d88a4b0b56)) <<< 7168 ||| (((0xde22b57b0e7d9778b156dd0e64efe28e260f8c585eda3a0b1e5146537e46dc2b593cc8e041ace80278f6aa514b3514c30486aa9e4d8b7c1d83cba57e991cd95c41736d5c3bd04fb1c1f77c9bb7b32ac5154844ef779c98069ee729cd466504d17a871ee52288edac5c2a7d2dbc0ac7b996b213ff2f2a0a1224993e1838211da7 <<< 1024 ||| 0xa063f53044896120ae116862f222b599e10748d0b02e4f83dafbd3d201e01ec4b7dcd834118f6fee5341a017415bb2adeed9a4f1e936401b1f7d34e767721046b0364b790a62567d0e071f6d3cab86ad69ac0cfddd3e11f9b7520973bc946ef0e2b747984dd66e599b807c57dd6b6b52a2da70f07c76a7475262d712ec50af43) <<< 2048 ||| (0x545a55f746a3d0f5145254ba281fa12ccd1fefbaae7f0286f8ade37434d108a2fbb7b9f948a09e0b3bf7a456af043563e8e188f7092fd8f87ad7b07779ef039d2923efb35ec2cd01ea55c24ed50281f26eaca5c2453996b293f973b9a681201c463d6a2dafb0d5573280fe8d51add0749542568b42a94e97eeb01e6b66190668 <<< 1024 ||| 0x551222d61bb85099a179fe3f824c326dec24adef989542c3f2616bd675ed2f8ab645abb88e63c96c69808af5720b1aa7a97e1dfd4dbbc9cb7a881c5c3198a18aeb6effb4555ec725bbfd89871f012c906d1157cb3fa3c7fc74b353de2f531749fc96adcee00315f88240e2256bf95466eb11c9c7693dd2a9555d057b82746e0)) <<< 3072 ||| ((0xa3456613f13ae8e100e0c7f47d9ca6da6f883d8cf4a84261da207736488f522abb050f98e23cb13294f9e5c3ee15fa21e347bfc8f3b5418c2d174f8810418a0f0462745c82f6303f5eddc72e8a7bf8e6e7de42e45abf83c64f16959d13770308e5dd1876c732c0ceb40354492a6a6a3fb7067b806d5c22dda1ea7a1e4a174673 <<< 1024 ||| 0x172f10a9888130b02b3d3dae21889b46613625860992649773cbb513a78a8820b0ce03a88a2c1eb8d8f3eb6471ceecef105fd84e432fd0a70f56185f61b0e53327d510c6ed3108d138064d86ba1bce809254a0a63ab5ee75faefedffdf25261bdfee45db5c3efee222c71ed744a2cc228d2c7aa77b420930810383b38f132cbf) <<< 1024 ||| 0xd63de23596145632efb09482c297f2833b22c623bbc1cf1acb97c2b1c90515907f093b220bcb49085671db24b4c301cdcbcd2068a465f1cb430d1a279d81b4d9ea901bca4602b2e357dfd54b9952791701b7b0d90cc240b3301eecfbcab2cfc9f1c9051462284f788861ef3429f4d57e381c998dc0e4d28c01d51deb347035b4))))) <<< 58368 ||| ((((((0x1d5eaa14466ef24c16cb4aee30f040b339174c5ab6cc4698c119dee24956af8ebda9100ff02c200a43a6a5c5e52e45aeaa01ebd8c83ccf8adf330fb55a35dc1d91052cbaa429c146597b3ae240318891aec8c4dd69e134ae9ef79b7f458a3ecde3228290db991a8d060f65b5b581b14083114a363bb3136952e2e127f35dc87e <<< 1024 ||| 0x2a5e8d72627844144c2f19d4f7342204f6eabdabd2c069b5584410418654a3518377297cc31314b74e93fed57db20c27892ac82b67fbe66521b1cc7016788ec063ee9a23489bdca21178dc93fd926b663ae93553c2b35a93d9007706648f77f3161e8f747e000c934685ce62779a716335724e954e7828c042f4346d29dc5317) <<< 2048 ||| (0xac5e16e15c97f7b28409b484a981f4706a7994f8948f39601b9986494cddfd8e2a89c7c661d9b1a5f84faefcaa18ea4a948fa03ad3863c7d6df65dd55b22f701dd0959e51a2d15d2f92cdf2111357bef6e60dde251507f10f9603b65af0610d3bc99ca20a1fa722a5bcfa2eea6d520f1804afd0e4874c9cd90c2a19681f19c21 <<< 1024 ||| 0x88054f0e75bcdabae94a96cfe5a2a5dd36aa0b4cd76043838134a921a75cbb7d416ff3482ae517a7079db11b4d650b4adfaf640cfe7055e29679708be0161d69d69b0e06b4e1c3411fe7a6733324084acc7d788d266965584d043efc8967c7d0e74cada2dba087307145562fc940f38d928277dce2b4e49cc80fd5f621cb6c45)) <<< 4096 ||| ((0x9e64da78a9e840766f183eebaf7ba54ab4ef654aeebb60176f0639a2e7848b36abaf15554e35cf912e7229ea7bdd0eb039a48c68621be20845a9b0cc1c0c543ada8184567748ef2f30319d163b4567f9168f165fc003670c44233f3177d5d7994f34b97715726a6060e5503f06cebc1f9964c8d19f324a166d5343f912e4a26c <<< 1024 ||| 0xce08b7dd45da139a7cbc2d06a02c2c39b5abcce28f1fb4598108d1f4f0d7407b85954cc0145541a2afd0c840d534fcf5a2e6f2e160e3fb84398fd19558687748da9f46ebb6bb7f62c4e8b91104a3b73ce078160034b92d066a1fade5bff2a700ef67c7b159203497a89c306d711b97291ad60e61a78d26f4ac6cf257eecaf776) <<< 2048 ||| (0xaab1047c56fdd099720abbd6ec530ac09a3a7887ab3f66c16d9ee001575ff03b0a37c53482d6ff5757c35dfc24f3657342ba3af968c2c12900bfebfdc801c2c9154913cb5a67e5fbb5adfc3baaa3ad19052e4ff668c12bf99982f592fcccd73d33b58071b5480b33b2627f55f662a63b600f60ef68d118606243ba9af5f0c829 <<< 1024 ||| 0xb24c525ef6a63058bfdeb32d8f3f6d5c108827e40c5e1967a3bf6e6ec9d3dd1aec4165f6eba200eaff18d3773fc21b59e7f12ea643224c9d16da2c8129c62ceb547315faa1ddc36b54972f5cd07a4b77cc48201fdd017fb9f798c05b302ea5a8866efcac44f3d6b5140e3e7ffe9f62c06a2fcca8164915bf00221b6dd14531dc))) <<< 7168 ||| (((0x12bd9268f9ce27573ca0ee56ad9567b0172d35f4528a6b226feb6fa3e24076022369fd268711f86ddf8d0f428e32f55d426b9584703b3cff038d788cb345bb289c05a938084c8cec97ad83e9f272220c45f41c4ac4eccb51552fe4bf8481b286a5cf7fd0dfa22b42d07adf8b571abafd9c989b8af9f6828e52293e4a688381cc <<< 1024 ||| 0xe60f83ce7300c9e88fc489255e5d60810044d72160cac42ef6fc93ddf98cfffbd6f08be88b52287c9deb194e52083276be3eb7449e13a07631ef30b16b1869267e8e4babd8a66b671716aa5190840a5ba551ac5ab78df7375dabf63fe197faf0438794b2495ff89e55540082022ded23c0289f8a28c8eb10d08faeee79331705) <<< 2048 ||| (0x4c08ecec034923e5124261d906ba824d42c07d28ebd2369c3d019057df7800c2014b6fe60872e34e0a2811edde0368add6bf5ad223219c3ed6ec6fd9c42e00e5e569bf293c3471e1b94ff28fc89c999919594308ac22134a2fef0778a31446584aaa0f50eb0e3ac1b61c00b5843e6e2c8ffdc9face893b29a50482cf4435f3d9 <<< 1024 ||| 0x7ba8ab1fd4f296ebbf4651dbe1d602f6efa2f6c434be013b8e4e0456cb95bb9973fce03f9adea131ddcd0914b311c111f8928b84b4853dc05a975471d81068c8f1c15db22447027f18211d215884f8bf0229dd3807015c0e752c2837eb0f5b2dcd7e57a47e17c248b8bbdbe722254171dcb7b8cc9f3c781fcccb44e1de2ed016)) <<< 3072 ||| ((0x86c12df4c9872cfdac654326eb51041d9a36031738e3966d5b3c012ce5ab512b682f3afea66f8112aad411ff1c40aede9ca218edc287f90032003975f250cd5eaa5810dafc984dd4ce241c9ce4ba448576eb00c8b1bc5bb58c25dca34b55ba8050eb6b9e495d9545231e797c133cf06207fc89a903eb63024db8f698d693e032 <<< 1024 ||| 0x65b75affaa5fbf89c0af9b3d20fed8f27626e2d24ff1fae2eeea448b336488fd8243ed6c3282f9ef48162343d488d29863c0efd05d72e6a2565e553a2309a32460979521f350642b645acd3e8660cf56655a2a283ad4d8f021a4f88822f43ffbb3e651748af52fc5f8879750813f4397ff46defcde2e392bdd5a5e467653fa72) <<< 1024 ||| 0xdeb890e42aec56f5d75874a6eaf01a07e23bea79a99fc1ab5a701a36c7b0a6663c604aacf80f28d7d19a391472e6d219d43c28733e96eb7f3de226addd59f8ed427260aef0b3e8122afec65126d5a52f93bc33223ce3cefbf531e39dd4af8a78b5f271534a56670ed10ffc6eaee083dbca6d8ace906cf4585ae1879fc25f7183))) <<< 14336 ||| ((((0xf875d109c9fd6dab9c9cc3ea16999c9d0ecfcf1a6532bedb8ae31700104c9d69a79ccaf569159924c3be96b8c4f3cf160f74da2ce6ae40d426f7cc579b1845c1ade2388609a07dbff950bf46a55651832e2f852665745a82017e8dfa1e90a04d7d38f2d3d6e9c4334e42668dc47a16f438ae2bef3e349038546b48aa25b41eaf <<< 1024 ||| 0x1617fdb1bbc8fdfef280425bdd1720aaf249938acc4d1e1d7650e6a80ccd8626e35d88181ba5fbd595084be4f7cd4e4e1757a58375a979ca4a2c0af708a8c53830600b09873f70b882bf055cd273db8fdbb085d02bdce721c5ce84b2a12f49a95aade4e388f424a82564a4a0eb23462767134f0a4f3730b7bc436e0b8bfbacc2) <<< 2048 ||| (0x54f6f27b5d347da0bcf506cbce0cf6cf594eb954a64cefb92e3a082d3804457b0aa6a21a96b9dfd283d98609c1528286c6b71eb6d34d80c49b501d02b9468cc77ea594b1c8204e594d4e958513e23669529660674044028f65ae5b417eb52234885c62b8aa79c73e61ec8cbad8084f755907dac13bfa7593745b484910d4290 <<< 1024 ||| 0x38d3f6ebf474fb58922c5e2917ff5a59ea3c4e2bfac5f308fd7785196568d6dd75497956416dbe666e53ac75af69f3504ad35af794ac561e9dde9e394b6a238f7342c31ee867e9944e9bf7784413cfa7cd39ef81ff0bc3e12101a4e76cf7606c80540d56cf4018d3abd45f7dfa161700efc7b8753c2e7985019d60d285f65a22)) <<< 3072 ||| ((0xd8b3c5a56e6284f82839a82ca919f0800f540c42f66b61c99f61d509b5d247e2d29a2993307aa44baa9adc8ec4f31d6021db37f9cdf5634a65096b5230fcd9da72a0a2f889c029119c0be98e35825410a11876b5e0d9108b6939aba9ff4bfe7b2aeef4d77f76f06e32ab7a32123e28263fdd0be85a882d0339be65150de69a92 <<< 1024 ||| 0x24cd2fefdfee56118550a193d757c2bfb87cdf531dc4a11f9892a688eb3d63791d6455c98ba5c93e814b1ba89f95dd3c1f4751c578e23da1a31b6406d4f50af33ae69c0305bd47e29c5f7daa46f773e5a479e6d921a8d483105ceedb3710e0cab88a990f76506d7ab930c182c50a90c3df86a160d6bec9b0f8bd898a7a174fc3) <<< 1024 ||| 0x2cf830356acdbc942954a39c2514dfe63a1afedadc1547ab01c7559aa13ebc1cddf0026e1ea1bb238f49fbd3e9f07b5f3f6792dca09ef836789dfb4c6496eaf0e2dc2b4ff178a198ec433f63b4a80acbad06f539f90e61db350b3f5d11730e7aca0b41d83136f6bc9c4ee124b6e4a5bce0e472d29b7479689044518ec18967bd)) <<< 7168 ||| (((0xd3f61e20b6eda37c40b79bf9e005e78260c504a51b9050ad5e4572b7821a3fe006935898411949c527383d099c2f529b6b71c22b14bab69452301433e6c3533a86ee3566f3ce5ddbb798d2b2f07011a37d5213b7e2d70f336f15ef26b2ca68017fcc9ed5a2b1e469d84bf433ddd7b59ab2bc1a9c8a67af309eca880db6b51dd <<< 1024 ||| 0xecccab67d22a670968860cb137d639191ad1840a5eda3d28b0c1aa0974e103204d20868770ee6f4e3bfc6f99aae8cfc615c8eb46b680a8b11f1fd39e79f46a8e2eed38a2009e1671f896a7c08b00ed4fb62592ba9db257d06ac94cd6107afa5c73a5903fd9d076a8817c6db45e9254c375d1c104021b46d2f78f742ebbbc168e) <<< 2048 ||| (0xb204f55d0ff28dc15597bc6a344d151450d156bc30063f22b39ee827ef092c0449d0086af54a26d2597f14ac44f53c43974ade4b23dfd0d6f1f911796a7dc8da649d53f741bfb813c72c70d8617656316bcd0d137bdb6cdd7ac27c3850408d5d4b5d6d9b4fca308b37b62237f54812e2529b109a98c70a6e9e5f98f6baa43861 <<< 1024 ||| 0x64496daa56c21dc02531b75ec4c735e90676d1d1eabfe10f97423da13ce4d8c0e15b8aa8fd706801816968a6e2dca0c41288374acaf1a50f6186e45d0c39bcfbdac825b13e047b1b1ee0043b45dfdd9ab0b69441f1413327373446c97f18e8fda38aa66652d667ccd2024bf09855549239de98ff9ad23b5486f056c2a0a7435d)) <<< 3072 ||| ((0xe209de03740dbd5a53049f351fb482143fbe6fa69563e209c1424bd7abfe67a9934c8d6efa63788fb00230e17ca3f448efebfe7fe470d6bba5f10754e24d718f2445119fb21aeb0e316c81bdc2d4ab1f301b438371096d0d45b94190e8cedf6039df807dd818b954a3369a89d15888dc3928d07b0bf57eb815cbffbd382bd9ba <<< 1024 ||| 0xe53e132f5d5eec7b54dcfac55cd5c8e68e80be531c7ba62d54b82bba09a0fe679058f843969f1195dcc3e04b799ee187e1719d2c36eb70ada80a656397b69847d57af0ae9430a345b60eef7fdc340f2fa216c6bedb51ee656046e43ff2b0dd2aab45d2231c2098693c8e163b69e9038fa3b4b99700d478662ffc993912a86804) <<< 1024 ||| 0x33d14c89c241a64be87444180faedcf28cb0fdb0f43d4bfa4d95d362576c9924342eccb88a5c3a50599063b836a922c00fc231bb4aae826994ddfe066f0300b9f6ea6b47dd471c3de3230453727204fa16194e97598314711b80d8eacce0eee81f7c8f0dbff645da3ca71d99427181ce1e1736689b428b8b69495dae79ad281)))) <<< 28672 ||| (((((0xb26f26bd39ae71f246aea4896684392e920877a3fc5dd5eb43cebb15cfccf81b6ac65c8f107e07c425e0e55361a957c26bf6b04a8d88a0b5594f60577f0a9a8a137e84f36adda06f2027389add336949c4d1f24995bddcc9e653a9b9be86179cf80fb6e37fd2c7c210214e3c5b3c5f611c52839f4913ca9ac820f0b0690f60bc <<< 1024 ||| 0xa07b5506d5d7133ee2c2af48480b7a95b2e1a52f813c242ac60e8246320610730779e5633144e477150a1e19ec61589ed2e0628b26a4db80e55486a4aaf70d5be7b827e4e8fc45539d2a32effecd2a4f64cdc4ec9b5a11226b674d6e5ea24bb2c2ec4179bb608fcad058489e758ceb02551376236e7af0134cb75d2e2576a138) <<< 2048 ||| (0x333e7438e9c5cefc787b73a3f9ca65c2162600fb2dd1e85f0370c7fbb1b51ebf4c20b286d5bb10560f6028ee87fc4a04fe1e5f9e6b6a4c774d26a6b23aed0758a2ac759f68602ae9205de3f6dbe543b53a31cb663ff9e1738746f2c6d25b71993bec9eb0dd25cc0ea377c5f1106b05da0d426b787c0cce3410f0b5913190bf71 <<< 1024 ||| 0xef374d955001a8d354e1fdefa4c5953d32fdab8c0665884dd0282742783aabc72c16008ee40870ecad66c6063f64f1698cd2cfada05582b6070a1bc7a5fdc39f5e8442af5e828000720799658f76588f25295be7602837ad59787a4e3b095669dcd97b3cb908a3a4854c95ce5db9ac292874a8de34ac2f1bc45b96a48a09f0b3)) <<< 3072 ||| ((0xe410917b878d2f37f6851c500621525818ada0f33ba0227e76f2f01ce0be3d3c94d65931c08574ccecf17747744ed346fb061e9f07cfdfd674d24b11bac85bbbf88c10ec15fd0c7c12137ae4eb6157e810df309901a3c137b35c7bc437262710afa2bcfbec480f411e58bf7c7ddef8da207f77b9a299e0add095ac3352d16323 <<< 1024 ||| 0xdcaf3c5e4313a46298507c574993ea6f17466859eb643357ea6a3b8b1afb94d97f7c563c2cd16d45cb9996d6ca46b7ff3c599afb3ce05cc5c8aadbbc707b07d58d9082023b09db28116e3128c94487e8e12382fd47245abb5a66a64095b67a580eac2e8e8ab4fe8b6c4766b010e60185ebd9ae9a4d71e50b4f3c638e0d415717) <<< 1024 ||| 0xb1ad8dc0f97b4012e692a575182672e2a3e0b56245ad3bd7f4789afd9f881e4e194ee5a63067d02cfe455a6d396dbfc33742650db5c97f13e3576b1560f1d36938d92bbb523cec610d920021fa44cec2b9ddc1ca4fffccac6140936266a89151de555d03181c0ce5ad86412cccead617ec1d38ef4762e06dddc4ce70c317adc4)) <<< 7168 ||| (((0x62c93e9cee6d1f6c753afe428fb894db8f0bed646be335d1a259764d18338e0722edb23d85bb0bed4d6b34a5f4ae47e997616cc1809d6fc6fe33ed67555b6644fe9fd4dc231081d49a3037f51239e37a7670ce28755498c96a92498410292afe79f67f614bc8ed4559c0ad4427e2b7b8fd6c4783e217c8b55796d7c92a1b6419 <<< 1024 ||| 0x354f81ee5920ec5cb5cabf68844ceb7afc79e14ba1b4c4bbb90f5b925295e1381bc4b508a69736ea64d4df8e9e530ff8c15334493cf950ffad3964a6593f29e7215bec9db43c64289cd912d283de867ec3dac9189d7bedc05cad124d068e85b60927795c13741d6be9c8f91b24407f10032525fc048015d15131a2f9c36d2da6) <<< 2048 ||| (0x6be44d31f45789476c20eb7023157e9e2aa4a8651e3269112aaf9c2f078916caf492bf839f19cdba84fe403612d013489e508dd14724ee5e473cbc438bc4556f89b055ac679404a5b0de79a80bd5f585ebe19544a53d9ce7bb6c14912f1cb684c1fc970d8ce117d641800479c327f64e5376fbaede5d205b1bdf5b6fb5b10839 <<< 1024 ||| 0x7a21971cc159d971c086bf27a9f8f62d74ef233d99af3637d7d728b02a315ed5cf20b1f37dc43f8e4ac700976fa99bbac32e7729c8899bd78b08ee8af26e605bfba49d6327ed1ec55765cc0f5cd8580697ee54e6d210804b5842590c8afdb6d09805529c8600004c8a3be3ce22e4f5910f4b7f3f7cb0c6cfa88e2fc8cd63427b)) <<< 3072 ||| ((0x860350f81dcc55ea917d25497495409fd8c160f2625324b6eca361998b8e241f3b92f542a33bd29598b673eac329fc4873624684a5816d49ced47c777b8350e4e724ddd005caeeab9b236588e7697612e772f999fed6e3a9f81db47d6a83093aa80c9344035b93b29cdf61e345adefa37a56582dd37f4fc718f252655adb7da8 <<< 1024 ||| 0x34ac9b1144383ab8580963a1f8146d0d5d704f99ee78c2f9edfdab6e6619992752c68d196b4f9859b024bf2c4aab02cff98e3d527ff940658f33597588c967ea71964e844b0a232d8f4ba47bb0aaa078b1564a618fc8bec7a87e39ea431294a2f4ec36f7550032031b15ba7b230ca8b8797e9cef7c0636cccae697db2e10fc33) <<< 1024 ||| 0x74a695897497fa852db76280338a5036ca1159a22c43a08a666c6ebcef1e582a6ec3687ca6a4578c1fe803a0e83cd596bb680d9bc77a4d1538d243131c593cdfc0362fb4b3e3e7fc885e903a231c9502209c5381ded1d1ac2d3262fd7ea6fed39b1fcb5ae5c3428a6fcc9665ad3bfd75e188126b75a2436d96df5232f5562147))) <<< 14336 ||| ((((0x7f0f729cfa699ea784b875bd8a12bfac98113b9c0b2a97bc29408a28ca6c14f47da34b7efbdcd1dc70cab7be3b0c6256779f0eb8696c8dbb6bec4aaa60a2de122e94c0892aaab7e4d302d83f6cc43b708ab0432df63e8c0960416a77337aa39a59451729921032a9647358a60c0146d95cdaacc7a800b38f0f9e51939f7c1231 <<< 1024 ||| 0x5552932aea3734f1f28fa854b99c0981252bd6e6478d555a8c03d81e09901db1dc034082ff5a31f04d50cbbd7ba6a96f0afb89a1d48cdf8ea11e8a60b615d32b4b938263527f868f0274ff9a72cb26e5060a515c067a276a3319a0be941770af5b3dc29b94dfe005a5884541f891b5473358d40cc7fcca4299230dd0be2f730f) <<< 2048 ||| (0xddccc0e5594f6fd5b651a7d3ede89743a18b964970760a17da5099ff963007d3f2f1e887e45af4546045190ef835925d32dcedc3e59fda143b34dd306d365f8adc27b34457b49bf9b5ac4358467116f87bfd33212f765c2f98150380cc3a7b11a60c232e5502222c7ed2151429ef270bc8434a641ac7d43bc3bffc5b5334a57c <<< 1024 ||| 0x1af7521668d2af91f80c6c56286253b1d9d0ca723b38affedcff8e2a4181d6e3138a15ac8d3fa36936734a34fcd2d8a04aa7f52c3db6121a4f144cd19ae7a05b40b9ad599d8a57bb2c12b06a3b2f3bc1e9438ba662e895941108c8a8a332b1cc24a1afedc20406256b8b7a18167611ae7b57dc0f9515273c2d06b66f6b9589f3)) <<< 3072 ||| ((0x2240355428d7915c38c81f0539bad8c82821a9be5b5a8ec651eaa3b672aeb59df3abc7fd96ca34cc9d11d93f3c13d173f39f81df1ae616ca0fb0af263fc515b5e4357ed5071ccddfc46cb4b073d2fe885fcf64ed2059dcb1ad4ed854f80735fecfaa5c98b6f93fbac81bbadf442cc403d8f553af5ec3f15e1c51e37cb2a088fc <<< 1024 ||| 0xdebc90c9a5c1de3fd52a42ba7d3631e3b867ddb4d0ac7a9d923e245e390ebd5741707fe44cc19768e51aab8f171a11bd9402e8ce11e1566aa0504def7c3fa6dff4f22785cd0948d3a14ba28fb68da11ad7ca46ffccf40540879dfde2e9ac49bd4bfd8608996d59b6f91678092575e76edf97beef723081e34db2a1ff069f6f0a) <<< 1024 ||| 0xfdeceb5dec071ba29d4f38c90ae5e9a0e0735781992dd2884029d190dbda38558ccb9b1f9bdb9cd7fc4a85437ca1ff2f5652239c66333b3a682242894854efb016f505d4084e41374e33b2f2df2b3634aecc66c185f78e1db5e7b40e1e2c06b0d442481a4f6049cebbddc82a1e996413a1037ce0acc1934a05390c90062e2ddd)) <<< 7168 ||| (((0x8a7725c26e99ed1896bba6752ebf2b00a9f3a6965fe0911e9625f4c2243be5ac18de5a1a425d0f5dd1466ff1d62ed629cb4368f2e13b9484fd04c59abb9db3ff1f7509e241e805b11bb7967f818aa447b6fd6cd5371e0349f45a7da4cfec2a6ed66d2920c593687cbc0e95c4796ca56d49fefae92c689b6fac9c1db5663ab509 <<< 1024 ||| 0x58b980adfd5eb933910e1a426d780d70a1ea800f5fb1363de744219fdd28a72a18d64be79e837a9e9f2e93f071585f1ac7a457a3b4c1b425ed317431401f153b62e31a9e151f46319da6bab75b859ea4885c2d53bcba88248cd9d5222c8855bafb89665b0bd52639ec297fa639e6c014e9c2ff81232d704b4f01196be2b2234a) <<< 2048 ||| (0xdba967c446b0beea5aae0ac65d540b81da5c13deb9e1dfabab5d8460a810bc6910951fe0a645f57cb2d9b761957b11fc1861c1666da9a245c66e4a3a7ebdeeb03af336477661342daf35e1b2cf01eaf50597148a25d23239ed5a38807c7fdfccfda91a7ab4bd52ae759cd44db1feb2fb8bb62b92e4ad2f357611da6e162a7081 <<< 1024 ||| 0xc263ee093be65e2253c7d1d59ca18ff8e1bf3f4f4693e50eebba36423a3b2e463b397e24fc901fe7edfceb7172f21a0ec00d01aeda7498df17fade8773db15c323ee1ad9c89fba2342bbc1faa4a15641676d177c4ccd24a3e0631141584944496017987841d8f6b46c72155b58d4bc9cbe39f634ce975e4abb1a3e95f3a78f3f)) <<< 3072 ||| ((0x3468a59c68a977b5423ad8679f84b146dc357b0e811251421001fcbf9037bf2d51b65de53ae60b7972535576412265d1517b74e44b9589820e8c0f423da59ab3f5167ad8bba2547ab2936ee52816dc96635212f4ca9c8989ee81f516ab00c003b3290748dcbdc71fdb5c0b8637492f85af368d2738559defdfd3cab0b07df67 <<< 1024 ||| 0x43b3b99e7319a4fa2ffaa85e7e49ce6732ccdefbbf5379e0626d328e44e76ea44c95cf2fc3459ebf753f72bb01c0e0d409be47f58b62456f739cb3a8cdae75ff1be89a1af6376626e177fabe66e00f84135591802a7775f047b97cb187cc31e963099b6e449f85679bd032047860537e4bfdd92304ea115a4ab6d7f771f73ff3) <<< 1024 ||| 0xd8a6fd05d1f10769785e85a3ec98f89a2b36de097fd39f45ed95ddcdcad7db0008b47ae42a70b34cd8776f5e07f4ce869c8c38e1a8b56f3c13036ee8206ba129a8ea456d5d56d0b5e7cbda54570d25c7c5ff0fc81cf8cab01d6d338d58750a6607cb354833a62b1c1e5bce48b9445e01e913721fa2313e5406003761a11749df))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f1398053 := bigFactor 1398053 v1398053 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def v2004917 := unpack 2004917 ((((((((0xb2ea44da0ca1c8f8b202a59909e1ba9247f107829 <<< 1024 ||| 0x4e30b91fb832e99633270d70fa25e820805a2b792b2c1c26e85778edba9a1beaf75df2abd5232b224351f07fe335e4cde9c2a6a87beced93591420e859718e44738c402f7fd2625ae6d2021abad6e6aa2a504e4f6a0c878da8d6525da12e47b3b757b9638906492e23169fc6a49277a583dee907b23973f04044cc2a01e7ed26) <<< 1024 ||| 0x3e0df80c6dfffd99b25f14e2c61ff9dcb50e89c4707f45ba32c049a31fc6fa7bff10fa2d6ada508593129b6885b08b86c8679c461e5a2d6cac2fac5f761c245d94ad308df6d5a2ac646cc01c0f83769d4790c8ad7d14449a579814ed3cfd7aa2503a00d3a5a6b6ad85a5d38f2a0b8a5e9fa8f28ea76dc4454dc184715a86c6d7) <<< 3072 ||| ((0x2f3727a134c7ac70154193c24ace7693d26d98e2d0ee45ae285ce077fca2d5d9f05e7fd39c85176b8ae120405cd2a8aad4a2e5fac34cc311b1c4e753ea0db9fa4bd72dc7cbe34134788eb07aae2badd4f99fe5dbbb2ee147392040a9aefb8d1995e8aadd800fb63fa2b3453e386dc7725926c9a9426797b15e302a9367ff7cd <<< 1024 ||| 0x81825a64081647f632bd983dce9f51cc753abc4264c24c38bd7ba8fbd7996e6afbe528b92d421e9690386f4001445ba0c5963b5b0894dd170a61f1de6b782d8b13d053a4a7b7badeed8deb439765d3fef6972eab9f23f4acd0c8fde580f3b00ab287cf28bfae87bcc967ff718449b98100c68589b90155922ea3c9d7ed0c009e) <<< 1024 ||| 0xe2798cc08e49a95b39703abe2a83b0c143357cc3bfc7565a40edc964a437422cfbea5f5db87e2d2b8cd7685ceb19e6f4f7a738be3364064ed7744961497eb51bd9655479df294b318f9f1016a7b9c4ebae479d0ef12dfe49102386ae7c6b2e7d67a359ac8af900b8817b493cd9a3c0a6f8cc1f886370fb668f9c734daf23f6ef)) <<< 5120 ||| (((0xeddb297bad7282435351b463d0888ba37b4c61eaf809217cf0d6a58ee8963e91568a445e4b4b9226735cddc7a86f379c818ec954b21368887abfbce82ba2b4732fc735629e6ff0ad794a88185b35e0ded96bfc36670449c73feb9892105e94b375adf37f181fdcdeff24965aca62b128411243293c382fd31b5602f4a0e32cb5 <<< 1024 ||| 0xc383ac417fbf50c9dcc9d24b5f4a914deae527f467e61c280a8c37137f1b51603c35a1be477d731fb7e815a090a19a0a98519708fd92ef9423577ca6ca920807270378c49a10f6910e0f94ae527ac8b1093b6a5ade173c0f9c22aefbd30d6df7458d2a21552cc864d380872f63850c63a68e22cca694854f63064ef8c990d297) <<< 1024 ||| 0xa2dcb43c0c103ec27a024a9b07a2b20bdc1902ca1ee1b5ff5c5b3af9a043a006bd914b45c2f91207641c82f92ab6b3e58b41df6ab222f7b38aa19f376e696d9fc08e8a95390b74f4d41dc9af02b5049939c6dfcc40e68f3f841d47ce5f531e42fe38e9bcd9354e992475c828d9a0d7ef7eea98c51036da0dd5de9bc7b8c94cc6) <<< 2048 ||| (0x356864cf7532887ee574abc097cddf97b5b621b320e1f9f3e8dd24b25ee6367f95f97fdba97c339ac16c0bc2c1f37cbe187acf6e458aa45901f3940afd6091d6cc781dd2c885ad6a5bd7f1a43152c7e9abb50041bb6ece2d159ed0c525f3bfa409b43d8fbf6dcd5bb397d2fbb1135aafb0f262080078670220b5770c71554c7e <<< 1024 ||| 0xdfd7284839db37b4b306b6c5b648891221f39b33d4fbe26499a094d9915f65bc4434fb99cec6b0b31d88d23aac9074de5a64a519c5e311c66c71278bd7712ae698809903ca2f4b6c5f6c7308b2ec4c80bae0b1e025d9fc1f003a037fadd1da71728d70b55119575fa03969b9b9603f625933c3ae796a26280867aeba4fb60982))) <<< 10240 ||| ((((0x8c1cbb1b2b82e1372faba16fb428173e5eb656bb14f93f26f48005480c98cd97953dae0bfdd07ef4d1747899bbdd740116a73f37a21ea693bcccc537a327f15c70ae4dbf369cd298b935ee8e28b172465623dfbba4683fb8ac2fa21365e244acbc444472f2fe467126a8544473a85babc189613e28309dac0cd57b9bae6d457 <<< 1024 ||| 0x4905e43ca731318eb47d6a212072b5fe1ee99fa1a07c95d7e2084be4e20fc24f36b55ea413889d26be5d54c2bad513069f49bf19b4ab86681f207b3c3dfb0d26b250bff571cd07308344c0864a5b2df0a3d8659a280d1c28279e7b1ef56516126739c61b1f3c36e7e5a8cd1d590759709d7c7a6974ac4d66a3fcd0fd30c80f7d) <<< 1024 ||| 0x47280222a4362eb0102b14705f7e0b54bf910143d84e5c53fdabfab0e0be1fd86c1e20e3a5ebe7d2add6b35dc5d0fce598dcbb381b2b84fa06e48d2a82937dfd1a4cc2b6fe29dc4cdf6a874af57c5fa0e3bd99b2914f2134fc3c558e2447f118894d79809bdd3a46569b566f503a6405e395b454c74d5a8ce6d410d6703427b4) <<< 2048 ||| (0xc0854cbaf60c62dbe993c206e86967151ca4307cde4414e3f446a8b83f8c007a07918f732c578548113d7dc8a23218668efa02d598a5f5a76a453c452c74813afb5c0fb682122b93a00eff5d650a11f01c8f48c39c385760a376d0ba0f89d992193a5d4dcd88c972a3e29f17139034298cdfc552991349e4359b20517677d76a <<< 1024 ||| 0xf1808e19c795af9074f69f9a27caab036ff243ecde7358419aa76f2a932be16fe19fc7b34c2b15c279a29233d1ea5f72c7bd4be7452a7d3f99f294eff2efae9fc3893edb2db959c586a2dae6b7ffc25fa8041093863f08987326631e4232058436adab0c643a43d517cd91544b8731c28cd2ea31b92c750fa9cfb71c50870281)) <<< 5120 ||| (((0x714007a8db415b2aff27f28b8f10cf9096aa6d322386c0e52251d1a72ef85120bc84c62afb4648430e4d367f97515d09ca8cc7c0672d5d5f8caa623987312d22967003ad9e922c245308855ce6135f4db0d82a21cb4ad559bf697e89f6c950122cbc4a8ff51ede31dbbb9ab6ed8151eff61d8b49e110d860d9cdcdee97e361c8 <<< 1024 ||| 0xb0360456586392a3f18420320cf25b85faac6bb86fb111605e1b54ea553add6d115d9f4477ddd92d706133499122c315599c59beee00a4dcabd8def203dd53448f89bf0db7fc2026933c93a2d1043d5504c6be4853724c2276d21ec30a09290f6254226965f703336512b8b50dccdabb2368d11a54ba663a0e28fdbf3724099a) <<< 1024 ||| 0x50a230e3875f7de64d2cf47707ac4e2cad27f21042abb944ec63da29145674a636d782b4dcda2f89e465c3ef4a31fda74ecbfb05093bf49ba79915bb245bb6d9eb72d1973fc97f422bc1ed07e57886a6626c999416493e6dda9398e33731f9f4d01147a1fe3ef9f7f1a464a37b3b0b86d88fe3fd5842907e9939138324a09702) <<< 2048 ||| (0x7cb7482f809393f3ccea8f0dd753b1fcafe71ee111fe4b321d42e71fa4cf24cb0c38b2cefd5fa8b8dee92770b2c7fc042824e3130f910d802ce1eadaca2cbd42fd4a0dfa284a6b2f4f3d51addee1393537fd4f3f86bb70f32889837ac5011ec5b9a2fb9a24d920b36751f9483d30d82de6f27a3d3bc842b7043ccb6de4485f28 <<< 1024 ||| 0x504c94457dc23ebb953bba8565d2fcdbd1ec8bb1db8610a03f609099795721efcd47b1c05c11e7c103b4227bddaee9fd1f24a8b456fec2c3bfbafce53285ea91487eeebc03308bb813956d23261c1c2de869de50841ba6d31853a25d9bbedf4782bbe909335c3398ec258ce6f71f0ba1e9fc90bc1b6b16541266553f316ab1df)))) <<< 20480 ||| (((((0xca563f2bdaef59f1876e6c06926fe94d1353618b23d0337e42137d6f29eb57750c4906e03508637557a8b6fada39abebf2acdb08798b8eabfd1b8fa46069438c7f10bd4f33ff883efde74e6f569021e6a069d1902fdfe0d7188582fa69ffb98d1ada59a95373b3ffdaa405ed558f227103382d075c77472497447ee405a2910f <<< 1024 ||| 0x9820d2fbada4e20240a07863056be7e879234b8a7f1de2244a2cd64b318b1bee469716197cfe6b0cb4e5edb737ca762c7d88910a4ee808b2d79c0871c15a74860e1d6178e6b409603786cdcbd8435d888459201b111d7832f04d82ad6df3806af879fdd7a22348224749cf7e06d7b02b08ffb0dc21aa8362500e3342f715951c) <<< 1024 ||| 0xc2240751111218fe51bfb7859470a06be4223e957f25ba6f2be83b773d8d3bd143e36ca93e80ffb210eed37131fd815cbf130104a9049f5621c4be5581daca657d1bf10403e8215b78aee0a42526372b36d0bad7b9a8e6fa824b293748ebccd7d6f15fe84ede119d8ccdd8835155a316d6b7c114fe8b6f8a777d887cfb176d91) <<< 2048 ||| (0x39aa1c64cce718c5f36235f8fe7671e30fe13a058003183d407c4c136799e6f57c9610a5ae760a41c53daf75686f22501f93b8962506f41646f84a7728918422ed80210f5c6fd55ad7b669e1eca1a8fe5a7d2e7bb6978f121a4bced8bbc1445e12ef6af06d204bbc010d65ab62a7a0ad9844235d2d07f15c366abf4d623da99a <<< 1024 ||| 0x631864a4aaefc55fb3515cb9e67a51867c1e62ac48653a69c1c8a4da29abde44959d1fbd8cee220f2ceaa888438f1eb0103025d88d60200a22594ec24e1f86b37a1a70cb0c7c98fb18a3669b98851ed25eb58afe9bcb34e39eb6e8750cfafd3c98c7832d278b6e3bb425aa8224b0e01f67bf706b7e59d341721fd9cfd7e0ea4c)) <<< 5120 ||| (((0xf0ecdb5ce716f9fb537c85fe8d3fd1a14f3ab53f0717ad4e5e778e6d0613c6deb340e286a80c58da718490a9598d2863e1b6ac349d8883678427cf4e151918ea9da92e6efa6d7b6510c6d050e2a08ac9a5c750987d103521c364976166e489879a3dc873bf03586efc31f13f4ea2460df2a5c8e72cbfdfae7e210487e173063e <<< 1024 ||| 0x91845b1f41e642615ff640cb42e000d905477a9babefb278c9e549b22672e42cfe200e18b32bef06cde89470dd1e2a5331025e89160be90c043b18ecf18b8e7a2e7a8f46d2368c1335988180e4f7b298cda2e463c8280c4c780bff8a05e9f894af3ad6a97162658acf72c6240ce23ba5ef7d5e0983cc04d1ad5c3643965b394d) <<< 1024 ||| 0x32f697e235e6e54fdf136b0e859c8aa74973c0fbc7852269494dafdc24c7260dd5772952c291041c592a43cf494d1220faa6379f126ca9e117f285f0247925a434378a27ae431d41e9ac2142b28b4ca7120d1f5755bf8afe265602b76d44c2c77fd80fbb7ddb79982b78fc9a949fcb81e8b4b0086278843d7fe8dacaaffab622) <<< 2048 ||| (0xe99b092abef9f741a33415f87c979a7552a144a01b3804705d1bfce23eb42168322f9c6c4fac8af7e085ece70eeba46b41401476b09ba84e11f4169ed213b806df3b8e23e1bf1d129c8f29560236d44b323b886e74c771bf4a9e095231b093d1bd0baadb36121e5f848fa6cc394aa429f7dd64b6cd24a50e7be5636d2b4fec36 <<< 1024 ||| 0xe611ad0efe08012b48e92d2c97252613d43b3ec160af05b2d3abb3c556aca6e392dffd9d1b3315ccba3d07cc3998b0e0ea83370a97c43a7b368c999d42dc1742092e9a943daa0d2fc72b75a66552080f129da791bdc88be42cc2f35a232149053638fc57906bf5e0c99f91561287808f8d1f43a658a8eb6fcb26f343353c608a))) <<< 10240 ||| ((((0xbf96ed8159569c5c3b757a64c5875b66cb1d627f267e74b62638deafba660a9fcfe4ff95e72851c0c6403fa7e28fa22e1744dd08feeffbe3e3ebd4b1c433bbb2cfcef9991638ff685f3ab83092c3b2944cf86909ac6b4d0b29fc736648f00900b0c7593fcaf604045581a23a2083858a4645405bd5aa4d4c8f9d38d520a5dfeb <<< 1024 ||| 0x1f09bb1d220133df6ccf41b8a22146d136200e6547ab12a48bfd535ad9068b1811381a4e2906eacbca1ee49b553c7d4402428e5249bca6525af0405804ca64e7b77b1011f8a5366e9e58de7fafaf6d9a6de881749764d751e845f3017262270a84942c6de9f59ec5675d44631a5d944d5691852607bcbaf57092cd75706a2efa) <<< 1024 ||| 0x7a3b2aa534efad5b9845a33654401c3e174a0143c046b377386719fe62d52c7390abbe73deadd1f4b87878defb5ef22994dbb4b9fefe767e6b7d768f22cd27dc924cf02d72be56878145d6791bed165c8a06b38e03feb352a730147b29e0778bfa8e7e946358ed20d5b88ea68beb255c4526d1060d54208c73932e2c7086c9c1) <<< 2048 ||| (0x6e878bc8e5b15b4487f12bba18a4fd48f5437d248c45c87fe3c846ac0508549abeb08b9e7c3d93b557870c96ab25fedce10e17e96ce03bc443fa1ead6e2d4aef3f2931664865b27112f122e9a4468d93f26b43d7148003e5b3495c9e19dbecd14b5c6ce5be3334252ce7aee56dd42a2f02951ba1266dbb9ff40401cde5136d6c <<< 1024 ||| 0x15f64481fb9eef0b202e487b65199ba46ee97fe99a362c91c5f04467ae8a13518557c166af499d1016de7aa0fb3a5440d1a6571f3b6cde303f2f241736f87e262eedfe385e917f99a068fb46600eb5b1929f4ca315b6545c7c9af84b9573003165ecc2f583e19850650d38999c85049488f76639254e54b10435099c15a54429)) <<< 5120 ||| (((0x662821b8bf69609bada9a8ccd7207eee67fa4d691c99d8a45f5028b2e160c4f990a7aac8736e550e20a30e08bcff8f3ce77be16b9fc39fbdabb09ae32e33fb152fbabc4231835bbedb4f5542a4bbb565e8ef00a25b5a4bbacbe3a5f7e8b87679f08ca446b152c6739a9099b4bd96561ec420411569d9d71952a9c49ef7aac3e4 <<< 1024 ||| 0xf30e6261e41d5e1b28c07be7220b05230960ef0b66996fa3fba416ca0685257d87c210d154a5b5f4a1f43a7157393f5321cad5a8aec8943374b105f81e0e76b409f28541b600c04020606c1db5a4df9405a50ace756a91874db806802ed103781962b5c58d8de2090b324d4a3ee473ad55c1d8ae80ac5e62eb10c397648dfab3) <<< 1024 ||| 0x4b3c199ac99613437fc787e81263af73767d27dfcca4e9d85cc94d0aab4cf7fee31334f6b2fb385e49d90861afb11f7a58bf82cab867c4a9ab34f3eec70a049be5324061cc8ac76d8ffaeef120df419d8e3458de864a926e076bcae764d94a2ada0675d801782017672020a9cd0301bbbc1efa59386906312a34ac40f82a3e50) <<< 2048 ||| (0x9b926c7d2cfbb1f3ccc4ba43e113bd5b00f2b0ffb76bab8edab2827f133fdb661b2fdf7e47a4d20902e791d21db83622c4eb56877d01c53711c8087a0c51786f9962db1014fca07ff5866ea950c1da33bd661c1f4a0e8df453949481eabfd33b2d32d36a1ba553b53cdec08b1d7c788e1598f8a9cd486171b7639ab96daf981 <<< 1024 ||| 0x82e1782c430f6ef629616a69ef6478f5b9d7a8176e8d6a45807acf293461af559534e97cc1e5cb4504af8020cfcfddbb73adeb06b685e9d568f192b4cac4f93b32636210b13cbb0bc4967a27fc60ec115cc9fe182eea3b923b927eb26f6cd4d55857753f6a17993f59f428c9977eb01f123f92102e9d7677818714c9e21b983e))))) <<< 41984 ||| ((((((0x310f25d610a088e9da8c0fe9ca354437f08b0dfa719a34b57567999faea7c043921b41b626fe2b1e819d115f4661966295b2950982ab9213cb500f8bc48f2aa6270353f9999e92985d15dc9d70f89daec56dd53887ecda2f840c1b929d523c64988905bf95e464186458f43fb4c17ba3f8639c2777a54ec015c9a1584ef5b83e <<< 1024 ||| 0x9ef558dbfab28d93694a059bc291c9a1e5f9c513cbffa19b0a1dc78822227b8064852922a4d419103e84e40be46a3cc3f7102027de876d7e5bfbfdaa4ce84a7152105183321b8ab44bc04ad2bb3673cb8b8208f526babed5f1d06a7343e2e50fb23802a2d0695c428e6a82f002ef0c1338e8216f246cfd521a249f780fcc50ad) <<< 1024 ||| 0x8d52d935972e1b74edb310541e663951dcf696420e432f66ae26e85b58c3f376985c8dd3d5adca076d3a191b5627ab1508f27d489c52fb6c369ec2a5b1e962c78521d669442238b58c20038ee8d19a910c7508de29c4ad478dc0ff23edcd2348b9647afd199651d587f365b7aefbdd43c2a05fae43b582fc538e25199e22c898) <<< 3072 ||| ((0x6729d50d089dc336c221c75edd32115259eff0132a1d5d8506e0bfb9edf9643519700b057e6b9205b806f8b9f75f6c9a51eada3c941504fb32069617c18206410775fca8398402621f2a307ef9b2c73c0477f954dfb0d604f0498a69674394f9a2df1aec0f83cf712835d9141c399a5e96dedfcee79d78ea05bac734d01fbdc6 <<< 1024 ||| 0x8a97fe3c4ecd7a3b38fd7f29c7dc3a4abd2125aeab8ff1dedd92972a7c7d04f2b9481e0b8a45e2423a628591eb3b26b8dd15aebd3aae1f206a55f05e87b0f00c9a1335b82c8269ae46808147822a843263854c05107d53d01baf2370d5e7c159bdd379e32a9131eec0e91867a24f7860927e72476d52de814553360769a2a07a) <<< 1024 ||| 0x39ee7b7a11671bf8c6744625e5486d53a595bba9a7bcd73dac7b1cb702172f1dc54a4fe9015d33196723c5e23b7eb3d3fc43f011668af171a354bdd9a155c64a83cf937ecbe7483e25072fb0b58d4e97286a80c7403cef2185854ce71e762fb739f755f996d8b460458732635f31368c3d3ef4cd8831ea7749f8b3b0567f4054)) <<< 5120 ||| (((0xff3d480ff03a11e8e7c0d7ea48991124e5e848ec192a3e94c32bcfb3b53eafc3df01aef0ed67532ac2674b8c6361753f635efeb2e6ac69136149b18340653acd095e2d6faebcc29d5df7ea6be237976b306dd6f2eabf64f89eaa19a287f1102592dfb41f49f7b562540279d571037c119df8c45d8e4554b6f4774cd0c044c236 <<< 1024 ||| 0x2a3827752392189f4e3109838d1a758ad1fc51421cf1f2c766807c2523011378e50db378828763d7e88dae73af25d9a25c0cb69b6bd352bbf74a266cb1c219b184e1cec33222a196dc89f918dab83d68387f3d329efe71953e64f319449ae6c31daf14e632191318f548ee5ceda97bb58e75777c55f05ad4c2117f5f92a47959) <<< 1024 ||| 0x3778a20d1812fb9a663c7d97cb8b967ac569ba25a11e53f0eb2bc25aa33730aebc367988dbab081d280e618c765e9d096f832e066c6c166a19fcfc11f38de65c842cb938feca77c6663d7fcf9790a8ac80e24fb8d08e2c5fdcc358017bf16d1fc79c92ee373344d2940ffef7c02eb276f673585cd2d386e23ed05061818327f4) <<< 2048 ||| (0x2a888325d9c46fc0a5a776bb08cfd08f7c0126e1b66f5b7e4035d6f1ac6611e058219c4b5d007bd062d742028dafcaa74a762e0ad26a60e131ae907e1e8827f330a26ad461bb2f090546dc5f3702b79d3ec3615500664df3b88000b278d772c5366186597c9e2f229a21b273a6b030fed2b3f7749cf9f33db56ea029c635c4c9 <<< 1024 ||| 0xea8e9787f19f1436fe8257407289b9ebc6427a9d3404865a1202b5771edfbf0ff73a9ce0e19ce06f3f3cb6e5d8ae55b5ce3df562332c4c3826f87a0206ea864d8a98ac4b7ab7c024ecf93fa71b0b710ecaeaa5f7e9abf5c89d18469108d53cb7ac68f2f2fe1e0aea43ee61f8f472a235c4ea4895aec46741e32b5d40515263da))) <<< 10240 ||| ((((0x9850af83a964b4a7a7ef2112ec8f9b88e01e031c5dea738990f1da67330ec4c16245339effecdd794afbb74a7e4c1d489e5e8e082b46087464caff1647bb2c644be110c20a210824c76de4d4cf8c852f8d1e1776d67b48e3d2ee93e3d9b7e1e96d6a75e0534c2b9432bf38b8f8b051c4171b1d9ca02b745747a3da6430cdc13a <<< 1024 ||| 0xedd8526a5edee0e073ade52205302c995e25ed6c2821c4afa4c2165d1b1c797eedd349c9050b08e52d292b5a3eb3592ff23e017ae611a118610f10d1c954094def3afd7bc557b21fde780aceec82e4fe8e02c60772214f88b72b06eefc9857b508cc6fb68cf4169d17964f7a77af0e7913d98dfd83176d84d3fc0527f7e86fd4) <<< 1024 ||| 0x540626dd6e86fa4daf9ca1b120743ba1cc1b7201ab54e17c77db27e5d20498ec11f289979ea72bc8d54a6036d47eb619298ddfa4d30f7e8b879159f9df36056b29674ba83617f5344fb340cc37f7d28e9d42abb0efca0f637d2bf5d5e815beea6dd38f00fbfcd90ed47ed28ccf76e3951a6a50059b4720fed4120cbe5bc9d842) <<< 2048 ||| (0xd3b90b6f4f68d4d5926d79691b86ccbb0fcaf76f895ed73328cc68fe667104ee2654c89693d090cc94e0b9585e8e9be89a6ce80b3b0a05214fde443dd697ef6c3785cfcadd0416ee6c1c8e0e2c39994731cad9c037bd443c682e6da7c04386850edb8621a975c859925c010b7db0b51ba9e0c11426d59e20faf30cdcd409b061 <<< 1024 ||| 0xae2babba51ac5ef43d803630bae37564a3d6fdd54e4c301a5b760681a109ff2d6cb3da1ed07b539403ecd04b985ab7a915190c765d8be465ce68b8c2371472b2859603f88cbad943e90794d8bfae5523ecca244dbb377b3db389d85371401cd8dea774872438c0286b44656f78a47e5466fa537f7d32f7f98120d270445d56af)) <<< 5120 ||| (((0x54d284f45e00bf1386be24dbfb9a5eb0ec4339e544f7c721d376d1dd55581ab039eb95e7c3006d89d42d12f4427f208163237a4bdab53bfed8f6d2bfce223433886bf1e17b405d41482849949f6fc2f6effd9ffebd5d4d3aa24a1c8e587cab50ddf2a39ced6b05ab628b9a4b27a7df2b8d8f5c3e83600ab0ea20d87e16514735 <<< 1024 ||| 0x81da6e6bf0baf423c5e30f413928aad2a3ed653c5f35f8cac1c0e02ea02421adc703145d6e1ba54592e20facc28592f664a76d901b45445504357472ce5ee9ea502ef96d2301247c1fce0b1e59ba53050c3ea9858f1f59f401dc91f0ac781e493161687466afdada3713d7f720844d64ba4a47309dc423174027f8d1b97b94e4) <<< 1024 ||| 0xe68dbc7b868027c5772549b8da7da4cddce0c37ca54321d6d9b3cf92cb229795ae11d42475b77d4ee5e67879812a197335a969e0cd34f6146b91a22bb9424c4c0548f87ac091be6a9ac0ed2bd5ecb591fbb28fe71b342ee1563e3cad35118c9153359074be4ae36249658639859c9a74566163d1a6049f26aa2e79bebd4ea971) <<< 2048 ||| (0x5c7fa70936acb8eca696ae243e6c4a02b99794e9ac0c700f20552115140c801ab0dd5e07d64b5d9027e784fd26d6fb127b6aed02fd7d6b0e2c64bf91599568d92be7bdf2230f6c6ba5a9a266a0a7a5b6f4b434c46480588e486a1a929fe15402b41913f3eb17eea87235e734bdf91689c7b3910679d8e9c7775d1533307752b5 <<< 1024 ||| 0x7719c3fbe0319e7d962028b2b5963003e386862fb6141c4ac449b3e27c2cac3ccd839c25354656dc44ccd960495f636150a2b5dec91b464af5e24ad589f06c36e747df9885fc0230a6671bb1e25d5ce1989554439c48a825b2af1397ac255bf200fe203953e7e8fafe5c538ca065dc4de57a4905419a20006bf69e6120d69ec5)))) <<< 20480 ||| (((((0x6ecd2e2a1ca773541dcf4a336a71fd0bc491a70d8a2015ecb4b5fca68f665d36f01f8164360c00532180721a26ef3f4fff75518b576163d98207f59ed5fe28c395d7819d13bf0f60fa2a619c119c9a79aa79230e69cc840eabd0be25463081847c6e7bb0a4d494cbfcf30708850247c13277d70cbaac7bcfb53114c5e576bb47 <<< 1024 ||| 0x70ab1e9ecb0651b00bfc3d21565aa3c43012aae5677251174aebb3f61a10ba3391425908d8eee56ee70511951dd531571fcd5a630d816b75900ab4a891f0c83f441d792b9617fd911da5293a99f2d282c76cbce49fdaace3b1122846a44c162043e53b58b5daca578b2b8ee39e5982cb4088dd5fe8319e18f166a2ef3742f839) <<< 1024 ||| 0x3a53489925824b86178873a99551caa018dc07eb42af649fc9f89d33fa032b6f228876c35cc7ab1a4409eadc3cef9e3e33994600b7b7d90d9cf3e399813d855cde182aec812f3c516e6e09eb2625925ce56855748e108133d6976684c248b0fc4338c0d2b8e3cc69b0e3847912f9801e9f61b22267c4892ba6d7da579b8ea823) <<< 2048 ||| (0x1ce69cd77206a8274572e1c0e50d75c4b24529bbbed3077d7e11e10da1a184666ccd35b5c1b96d8e72dc7662f026fd57b6bedab7eb361834094c85d80d9c76aa516be9ede677f033b30fe61041a725f53fac84a3e1fd410a4d079ec3a57ca6baaf93bf2534df5568a88c149d2907140d567ffebce4038fccd5da4d6cd0d5a3cb <<< 1024 ||| 0xf0b27ac22cd6ea18b9e1e117127064f07fc707467990f9ddaff1226c1db9bc32759db037a3d9e7288c31888added21a9c316d5b7feb1f453fcf393a07105cccef447d3fef476e819e4a23a508a41b80679fbf2034ec27cb225d9e5b50e878da1b382beb08a81d1961579c6fda549b5f99fc41c632efa1d85360b1898cb02fe10)) <<< 5120 ||| (((0xbf125b2a001f0ddbe0f5ff584184e0d20cab3ce7127a83bc3d9afb5d6256fd61e43d45ad43391c987eb9d1f0e6b8855e76f7caa22d5c9bcdb29862b651cd651af47186dcb6ba028cc6022b8c6549318d433f590e99366f1bfb90eac78e98de7651b5c54b3db93932d66fbae6d28504b69627b431aa6dc302b7327e166ae18c34 <<< 1024 ||| 0x660fde15d2ad3420798d9c844b83d04a53b55df81e0d13cf86d7af2d76479124e655b97d2640f5943b320d6c3678ba30ffd2c2ef6277ca0db5ad3026bff454fd48ca80f92ca8458880739be2feb9bfe34da18755f5bd49a7601350caa87fdd9f6252e46cd409fa29d9207c1eb99381edd55cec3067b0c7a49de40b9bc5b12cf0) <<< 1024 ||| 0xba011ce588737d38d3fb29e2bd1feee50befcbc667a66c4e91f23c96f52f6e244a737c45c02ffbeb19f364f43772ca2fc4e2ee024551e9714e0a0aee2c6737bf7f5db88efa5607a1813713b739fb46529f79f655bdbfb28ac57b7243b62114e77b9195f1e6a9feb079ad84af3c17fe87f79b17afc6c120f1e01473a6e60496be) <<< 2048 ||| (0xf5c905ec8475d03c635d8b2e4d638a4d44f74c8fc119f77ad58866813aedc5ad298c6b0ae7bc1e3c11c7f027bc21ff206724e7af61ae926cb255832ffc5bc535d6344b5f9c7e30d77f203d49afbbab99da5b2e26f81dcad0ca07f2e2d8c665535a4e63868027c384630769a0e84e066506f289637194e33ba42ee0d03cc7e09c <<< 1024 ||| 0x73949f1cab134f091e1bc42499fce703c3451e266cfc069a0063656e9b1d6250c1baa32780398a9ed9a85ee86f0313bbde39ac346ecabd6bbe705854e7a6556f3f567d51c20c444134de2e58276dc5a3b0781d8c1f2b2536bf8c65ac3ab5f8c26843b330e1e799dbef5cd73f566c43042fced81c902253257b9d61e02d4f1b1))) <<< 10240 ||| ((((0x1816c887802fd719ec72bb05bb8e85e07f54e60a535a262ef028db03cc567dce6bea2fcedb11e67b12e0f7e7a4936876635094acb99ec101c61967c5906463676dd9f00ab786134e4654097d439bc79be2284d095e185c180c4728798a40d1a970c2c87eae983f80028c48db934c5a6ea82638d64e5e1e7869e7a48d591b29dc <<< 1024 ||| 0xeb18b8f4db612f9ded94bfce209b1f0b373355c45c53dd0c460fbd5ca78eb61228d85f0a8afb9172c7f56c63ee494a95b0de710180a90e63e7110731cc65d8b66ea290c3b97ce41be4a729f377933c2f6000d80ad40c2611ca61fb6f7aba3b438f90a7ad5b4638d0156e222d50a6946980d24eeeb8ada664b5f3063b89e97092) <<< 1024 ||| 0xe5e6eefbc61f9403032a299ce0f2af0224436817bb43ab1a71bd12146e3ab3086ca999b03a0e4e7cad215f11666612b41d51c69e90618549dc993bad1ff94f923c79c382d2cf04b348d25e9cc545b33c42e9874b8aa72ce03b8b287748848b56b0ef08b60b9b7ad7237dfdd4bc7f947fd199216356e91b7dcff580df2c53b420) <<< 2048 ||| (0x6e79293e90dab34033b8f508b06687663eed6ca1cc0cad42894caf3504cbce8d2843e9acf004660adf35acd1f969b7bf5433b6e0c6fcc989b62c951d5b602b868c6fb11d0cb1af9a0a4c78e432c303e8b7c3a8f7c000dff079dc642f93e148430d9a2dd52b2920fe754cd576d098dcc37c82674273fcd84545aac2e35473ddd9 <<< 1024 ||| 0xf2abf275390c74f853c4fee7b80e498fc3df2ac47b5640a0b2865a2ce8f880b18f06f464f60621cea40a287ceabbb5539f9d2d08483e94512b5ca5a791118d0fe2f3d5e17faa64c71761ab674bcaf39d4f5e6e56f17f5347536857be8fedca656f5a22ae33f0d3c7d7b2285cd3efc2970c5b531acc7622ab2b088918c40c062d)) <<< 5120 ||| (((0xb2baf4e7238a90c6cea0a1fb92633171cb2dc6476de0ca99d911eb29ac71b1c2e3b2e1fb2668e8fb7c5b164ab51c69adb52cb021f22ce6ec7b4be018bb5e716abacd6cdabb8b54af417d34a22f46abb44f1347973b8944d73762682b74241f344ba402828283ba71979702e3bf5cfc485232caf08631f881b5ced5b3f295095c <<< 1024 ||| 0x20f6a6e8a20a8308c28a0d7745fed8e0e51b4b2bd69795edd3ea6c7f7b910d845178b09b076ca2d5eae6143688c040efa064065c1564761d1c0d44089a74efbc07b2198bcc3747887558959a998b896c007b15b8e3138450eac4017ce07cb1151c4d05891a3c157000ca6bb15d0593dbe8dc2e62e502bc4fcee62c678fb912ef) <<< 1024 ||| 0x3f5d65362872dbf736baf9847b1e201f632ee96d16e1c9ddce026b73ecb91b6b61607aee8cf479ab73808dea2b54d7c1f4761c01fdff7a5a55fdbd9d92f2c337fd6ba775a0676e60f32edbe005958b0eacd181bfafe46a8c1ec94035656e89ac15d309a216e7b8f9c192be7ebcb03eab4296761ee3310909198f423e837a236a) <<< 2048 ||| (0x8b9550cdf73fdf452f7372e4a0310735c85ab7514cccc131ceeb2758175a104cd26d8db1cb38ab3f6493826b18e6f3f6dfe09eaa48a898813625b031ed5dc822cfb8eb981ce8318a777dba55a396006bf01176940ed6603672992053948b8b286a158a2868a9039666e3ee117ca58108df947b6827fbd7d64547c4eb730b5e69 <<< 1024 ||| 0xb4cb6204a2cd2ff4f1a3a4f450e9aa820b04c14b2f303a12c9cf5537f5266bdbb007c512bab702afcf3a89db55121520955f81fa49c15e0d3251caef35a5ba67577808505cff52e67e4a9cf6d021c98e2fbdd0a292ef74efb6e7c9c1ffb149f07ab55f55748ba49325b67afd4e0a7385536f61cea7e92e9947641804e34ef56a)))))) <<< 83968 ||| (((((((0x3baef510fd722dd770d5f68363e9ceeb5bad53c952b54a4fcd51841f6f23a15bcd7c20447692aec9b4dd8979e40a8f3e0661a433961885040e04015030b06e5376ab947b9e248688f371858997298abcefc2836756c100e8bcd28a9f1e48c409d0c1b84c62a4bb8e99dd60b13e4c5ecf109d0475935ffe451f80a4936a77202c <<< 1024 ||| 0x2304d3a94c91ec5a74598330931784354019e393753728ebb57f1c98c25a3bb502eb6f9b3c7a1356844f47bda659797306ffb86ff6ce474da09bfa62a80f6db5407b0681661a16583393a198ad8f548a18507c313484f34c5b856f9de19b6fdc83e0ddf93ca1dd3688fdc13c283b6d1bc7119eb9db555628c6f140e55ecd8f25) <<< 1024 ||| 0x4eef6d7053e0813c3e57776b003f834e4139e8bf6d99e351b78f161b7120a2982d4e236f8df0692e22d94e71584505fd852ccfff1c8fee49f18080653256ec3dfee5291c8aebc576cb31eecbeaa6824703c6f8453d586cdafd6c1384bf254785543d2c7b1d6d1ff0839e606fbbea90106e8483888ff7ee49c06b4a0c02b04a60) <<< 3072 ||| ((0xff0bfa181cce742d5a03d492b67924f38fc76e49eff1178d6799854ce66814375a260bc67f8d8a125ef61b9a561c77f91ca474561fcb03e5595079f5f76cbcf622850a0b23925f9428c41f42528240ed5e67c873ef07b8e1722d070a6c75f766ad2563e6d328b72673b93852c05a0df7bdb5b03055cbb5f9e9c5823b0e896c60 <<< 1024 ||| 0x9ac20c28ad4a4c569c7c0bb0e143c147dc0ff1d71b65ad8df6d1328872363f24d5d60cdd68eef8969ec0bdb54aa409ffb8fc827cab9a91947508b622802d6da0004d061e7c5cecf8bff11807ff532387af0dac9d0243b4c0ac5af201cd2a96525ad0c8bdd2623a378ecd08455b932dcd0c0a233553285e2dfde9bf83383c9d1f) <<< 1024 ||| 0x304cbd38990011d49aef4652c4e14579ecd92e40e89830d1c4dbc9882b85784ca07f83be09399c1f787d65c24846e0cb4cdd2b1073149fc3fe4be693be889b8250eaf217df444f39e576881abb94f996824b4745620fe00e2af6ee9f2b320cbbb4d9f7ee19764924e45ee6e05eb8a2c9f081ec2ac7492ba303136d4b4aa94dd7)) <<< 5120 ||| (((0x828a6491607093c1462858a0d9c32e48bdb89e85a96363ed9ebe538c9ec11ab7d8bdddda0a136f530253c07f39805c57edb3018ea645cbbe0bc2d3991f48b85dfd285d4d3a2dc8e30d6997634206d503a17eab2f64b16479e8023e34e8b203271944144d31e071e7178e03b0ec40c53329623f5c0779856ddf33a2259aa83fb0 <<< 1024 ||| 0x8b50b4a405021a254afed464ce9a41c2b6df59900d966d171895ceebca8561ee5b7ba934f52e1f348310ca2b1bfa375727047628022491aceaa5ece6e986655359a86ef178825ca95965ffba44cc0b962d74d93d18c782dcd039a8cceef3749cccebefd8ca7be9974c68a11f913545023018e17575b0e6ab5065eeaddfbc9b37) <<< 1024 ||| 0x25767539e29d9089bdfc6859f6a6aec365a1434b2b33560750a89e18e64154ba726cce24349147725114b012d6695a46457cdb09e56f5fe673604f9f5715cf548d1ae65ccb99034e57812a86646121e9d2d8e6227b319461e9471acc3346f8487cdc581ad4ca7acc7dcbbccee220345253af6e3c6c261aab6769d9128b71b1ee) <<< 2048 ||| (0x6969ab9b60bf9df2f72b844142908e638c5818c738945517f58fdc8c135a53ada87d85eeba84de2730e4aaedc217b35f2ee73b9b07e392f60253734d77262ee069611ed9a888735e90b9b54d0c7e794d43aec41a47a05cda6e04704a37d76a83b2a7723a290f49bbfc7b18b375e6536a0abd80e70911daa66faa59458e209898 <<< 1024 ||| 0x9dbe22f0e75d95ec76ef880995680b84e5270c4fa57b0f12a6636f344914e39cf4c3e698888400987a48a70fafb11921ca4078765d5de3d6d678439c3288eee74f2aafcc36f660db27afbb1428f85597186eaea804ff74cc75a3c400aa0b2a0b78fca2432a24a66462a9f5fbc91f5d862934abee98339fba750b70b2ae3276))) <<< 10240 ||| ((((0x28d9df1e2020eb8680843075493598c32bf43f9ad7eafe85ae72d21d97198df8d0fe2ff26e7429c52c550c73de73abe660f24f9943fd78284240b70475c6ff9e6df1f6fe2c8357cf3ed948dcd34e0adbc25cfdf2fbc84eb1cea4055b3f90d6d345ef091c7771b3894abaf6e20f00dce9d67dce5b7a58ddb6c8f8c5b29748930d <<< 1024 ||| 0xdb0be5febcc914d6e360832837048f1d6642b098000858259ffc22ada42f4904ba2b0ea49321ae6a5fab33974718be42b70a48222d05e0af95871d996f9dc737bae03d367617524e750be8c820fd4a1905350482429ecefa5f7296b63056a095ecd27cba0548aa099ab28c7e6f4f099ce17666f130ee7b633f55e2c3a6421ac0) <<< 1024 ||| 0x255af5da7af35ef34aa17cf44c069682311b17333a79984b077d542712e2c015be445b54a10fef5b35e5b0a0aad88d1b41bf21a49527f40abcfc7fc7bb8672a3276bede732418da019f0f4cac55526d965ae99629590e800de044c824ed4041619416a5801de0307db5c9d49a2f1fc726390fb56f80653bfc34f363bf6bf3cc8) <<< 2048 ||| (0xb9bc094e787909f01a72c668b6ce831e0497bc241dbc7ce863ba65185bdf235c871fcefaa1f8a695d021067dba4099bf30a129dab901493a0654d27dbd9a51d6cf4d37ec97aa3a128f93442dc934202c83d59c4bb2eeb487433eacf1902366e4b587594cc1fe3c0602b55722857c42ef87ba868c67aa3231338e7a7953c0571c <<< 1024 ||| 0x32908367723ad59e45e9792d6dd04482ef75961309817a02a34e5325d0d24b36174712c5d466bb1a4a682473dbefae93096b70e2cafa628345b6e80877d955c8b5b567cb73d8f20eee559c60b680447e863bd3f8a061d27afcb2e14503b0060a319a55444387f5685d6ebc72162bce98202f194f8d097e6e09dc614e42e080db)) <<< 5120 ||| (((0x5c41991c4ed09c0f44ad14b7b3706f7e685c7ee4e37015d8f238063fee4a8223f606d059a5688ccb059d10e4232569c514b8d459e499bc85f3c24babd22208e630321e79b6b82f36344be85cfaa239aad7ab64a2f811be1b10cc0ac30460040ee8598a4b2ea80d1ce6ad50f4168c062bb0a33ec4a3ce0130d5c24a99d1b8352a <<< 1024 ||| 0xc3e208e0bd79f83420d65e038cdb2d90d6f035d3ad2b9e9e903431e0b1d84e348cf0347299d3bea35b4f8e4e32737b30b8e3082b6938eed78bb2e5bd325a2008399670b94d549da8d97720df538e0cf4eff882c6ebb0847d8e33522c12a62aba20766058eb8f77dc5018b7d85849443c82871912cb5d9b23ae6c90a5fb56bf06) <<< 1024 ||| 0x1ba61a6dc2f39980f7216e65232b7ea49bb4f68103e28b6fa4c7df0010b10163803e8f58a4502cadea17d428092ccd0dd1447127c8e28590f4619eef52cc78829215a5eb86d01de2d7c7e40c8965b8dfaca4245be751f3d4825a80d88aa898d4f82d405972337f19d5b0cabb680ac28cf5540e3ce7b7bc4c3f297f076342e06a) <<< 2048 ||| (0x4fb303dc8e1f10418097bc339b79446f33e920a490b38c7d7397031d9c9d2286653585d44d9e9f9341769e6763eec9ad54b85885a6074575504c282139ee36204543ba371e898e4dbb64016ef360d166a067424b9b8faddc9f057c468e2a94a0c6557cfa2a41409bb22f078a8639a8ed5fcd532a10084657daff22f99951e14c <<< 1024 ||| 0xd64c0983b4429fbd5a8fabaa590e8175f4566acc8ad8204471029c33de6d599a3c940473434e2c1c4f174e6135121edf767165eb1b454c60fef76363cf9377598ea8d37aa46740e50ce7e743af47a2fc7f667b6a6590661cfe6c8e7980cc0e284d125d780ece2b012e43076c283756746ddc54ef3b999096515d86b64feb7d4c)))) <<< 20480 ||| (((((0xc8f14a88ea3cdc6cd379bf346b4f1fd2b5104a5b404cdc53f1b94e4340614e6a22ec36f98b3076cc809b8c673748bb4707a760f5fcf1325d72a4aab6c979164817617198475f2ffafcadb11da095e7074d1639afa37cf4049027df03ad4fa30273e15bb965b3284e9a04028616b97e1ded70b70100236f9ce228bc7ec0138c1e <<< 1024 ||| 0x5f7310f4da49ba580c9d38ee0731e57e1457cf0094ac031423e65a3db834539dfa37955c1de57d36a17fe2010896208838750c9a9ecfec14b90cab9a57345c3b8659488367c11f8d20efde7809444711044909b9ab60e677cd7eebf6f24b06584543d2a6496b7ded4a7a87d20bc1a2fb5e412314e612d67848248c1a9d35adc6) <<< 1024 ||| 0x884ff463c82c77445ae4473e1a293c1e9fde1b75ab37c52a2809e01a20d8642ad07772198f50d6538b2658e7911a58838391da7c42fa2fb15221f6fa781d236b35aa4580f7b255b04dfa134ca64f28441aa70dae7724a073d240151410f08c2686f759eaf2f6d689511ccdab1154c1bf4645172e15a81a645fcec5ac7fcccf0) <<< 2048 ||| (0xfefa7ff528ffc00770043a7dc4e05ab81154797be4ca7719323d7a9cc827e0e57f55e9e10606b8dc643aa93b87e1cd65cbf8d0d8cec242b946ca48cbfd7aa43f39f5d1002a6b5a2db06b23eaf565a7bb2cc213e761ba92cda49fd67bc29d477284f8c2862bc859eeefb5586176faf877b95a2f5a20ad693942ecd681edf234d1 <<< 1024 ||| 0x741f525ee558b312b6af88a977c0556f6f49d1340e8c1ee510da6e4c4a32806f2392c506d02b776df87aca434c854fb645287d99166e9c1ae7846c563bd0803c3890bb5fede6388f54dfffd1099eabc7b4292db392cdb4fd89ed116ca38924b01166bb097f7c3bc75dfdc296096b90e98565e65bc844a4b03534c1aa5e23c7cc)) <<< 5120 ||| (((0xcece7c233d23618738d71829cd209c0ac14ba0ee77eeffd39f4fb6877e8da8080ab405453d67f81791ba653ccea0f6484f808208d6f1b81874ab6510afe7cac3d3f9d08e2901c72b15f9691f8e7937b530c6b5d06c0fec71b0907fac25ca3b3f525bb1a558922e65b42c10d66d50010fb521d54ac376a8212d5d4c5533b2883 <<< 1024 ||| 0x7bf25b059dc686abecd462cd15dabfbd65c2be278a2ce297bfa28d1024ca9edffc059ad5a332b8845a7dac93eae5d43a87b1ca9a9b44ca68e317bd2e74644502799de02099596e351c098b88ba206207b5961dce9578da2a5c8f30a9b970e7dd1318f873e9553ff4d9d6aa194f388d7b34e5a734860b1d39777e5b3ea307a859) <<< 1024 ||| 0x4c02002ef7b536d3632deb545573be84414e315828b348d6c3f9aaeb19957d8c6bb5125040d07382102989e79bc41ced9b21c354952b39d506062b102a86e639d701dde06c2400a219e78cbc30bdef8a0e85c98afd84641febeaa6c92e4cea0f074f9e95720f0a9c082450639cc986e3cc4cc6d11d0354a86aea86ca78b77cce) <<< 2048 ||| (0xb003de18b825eb88055a90659a8f253b4d2d7a3ac3f8fe2bbe7d21be8dc278fabe9abcb0c47981ef689d64743d3d484e9b9b566b722026ac63edf89f6ecf18a62cde47e2534c5d702b7d141d25d3f529811e191ac7a6bb664b8fcd0afff2c5524065b5253d077b786cfb957f51766e7b5f71423db9a14f4b4a8c4c1e5ff5b5b <<< 1024 ||| 0xec52050103e8b2e18e7a7708449a69bbd158b5eec2e1eb30f1aaebe750e6d448bbe33a9818f4168e6a9a7e8ccd3e7785e6dbbb4365d20f1a7185e777be9955951266e10684d45c29a9a74fb45f2bce0140af8af39fb4938b850e4200c82d163ea615ba126dae01fb4c3c840ba1418167777567172eeae3585ccdcea21f48bb84))) <<< 10240 ||| ((((0x93d1aefabfd04536c5b8c7f3236c47debb4e650c0b5ae4d6e2eebc3fe7ee92bb82ce0ca5ba4f82e7495fd045533f4d24467e945250c5adbe2971785fb36fc9760d3d983c5739c43eb981778927b3fc52bd4fe90fcc7288264eaf54163388645082a76635043611b4486bf472eaf3914b076f495db3b6c73080dd8934559b6035 <<< 1024 ||| 0x98539e000d328b6e8197feb3ce97409d65154586e4191a4ff702bbae380ea7533845e1dbd8b7e4b7dd736841984e1238ed3098565b045b6696624ed2d6167caabc6f8187eac0ae5a9f98b8abd17784362dc1f6053c39750fc5e43444ec367add0f4f046ec1dc44b18592d25feb2a901641d98b71f145087831935039328d96b3) <<< 1024 ||| 0xb182ded4ac8b44f2aeecbaabcece63cf851a8b4f4c6a0f2eb16cec74f4210dc79b1356a8cefc022a3201be2410bb1bf0d40e4347c7ddc6f11e41425827c921b54522cab9af93e6d5c998458197960ca2a671d0fabd383d9509744bf1cead53811f6c31d51a91a78e99c0b969ffec0ddb44ee594509625559127c1846ae5fbb27) <<< 2048 ||| (0xc86ca34bf478eab86a94444610c928fa384eebb5e970b09e20a56ab3ff3c16227fcc4915c469633d0f88d51a637c43545674317d19adecb614f580311cb2d1c80412e13e292258e14c9e3a915a082352d6d6043c179a7449e44c07e8de6d0595bad4028dc858f9451a345c9a801a646977b5f33fb3881dedecf6204e554ba62c <<< 1024 ||| 0xda6ace4ea4ae6060132ad00407f8d214c029a6ff4033658bd70c4553124a5a4b6e6a453bcd10662292fa477424ae7626c4d5ab9cc09f7a794b6b7cc7a1ee47421ead900f11fc3693917b7f8b8c57df94de842dfabf03f98912e4e35047e8744afe61cd192360b63a01989f492ee1dc8079595480168d90996d365d0ffdadf24e)) <<< 5120 ||| (((0x73c12c5a7db9417c598d6a9f1847d5e3b57d4817cda79f8adab57843bd65be6e62c4a57b32264cbc2a1f1e3569d57e989f1eb4fe9c8985261ea4b9f6639cd346e77fcdf5031982417700cb4a78a4471b3cd3fd07e46985fa8f497c1fad6bfceccb803551dfb6e7f6f5c5e5452a68acc1c2d01691f48b1f822b9696b7742544a8 <<< 1024 ||| 0x388799b83dd1f2b203bf1dcdf9fdb8e9f30da21cca295958b56dd2febc22ccdf942de3182d297607d105fec41809a5e4130b34d9d91c4bd59e21d3df2149231a66867885f6d64cbf95739e99c775594ce93513ab7619ee797b64bf9315bbd2b1ac4b9787233b24c5ce20a1f967721a0c8a8f40760a432aa0d2f42ce8f9d3c1ab) <<< 1024 ||| 0x5bf1b918ca0fe1025bacb7b35423a2de8d7b3aca20170eb10cbbdf14be72dbb0c33360135fa97b984fd9e8e998ec4107a5cba469f2568fc346ab310c54102c870f91c0f55e17ae1c4f99fd7578fe4213dd571aae2f41324019799f67fecef726f188099945887d61d70aa29e87a37e986ff30c9bf87a79e1202cfeff5db1f4bc) <<< 2048 ||| (0x1c7539f943a398f6112af113b7fe8a67c73fd9323c184dbcac8d98667b28f967019e656ade0747c789d5a624e57846efc86c9608a2a6b215200455181c575e0cea7628c6a8d420f339e8c99ff369ff8093459cccfc56423f2d31829aefdeaadd12da7a1cc9d690e86b13c5b8d20ea12b491d0cfc3774d5b1b1885b7261d6484c <<< 1024 ||| 0xd9c472f75edfb5381ada72652f986142dcf4c2bf40621743dd05c7d31948e588dc6bdd52f1bd33c7a7b1912a96587e7a00b9e6eb2095ec5f8a3696cd8c3ec83a3ef68516aae78e3e2610508b9f5f1c42119d03b49ae60e54509a45d49628ecba3c36d2006cce2e4128c131bca4be9d0b691be0eff0c95003ed35a1b115ff16a5))))) <<< 41984 ||| ((((((0x4202a223c18783f181476f15cf9ace097204b5b2fa4b96b852104e27f1550a8103ea227c1a00d32b3b879993e5afd11aefa2d52bd8f1c820e7be2b9c99b30136b96c6a950cff39f3e90da56dcf4895dd6210db52ab3f039d8993666daea5edecf7a68cb3de471be8e23c4609b7fce9fc3e716950f09bb9c66f1118f7b678f49 <<< 1024 ||| 0xbf8d8ed7a59588a631bfeac48ae12830d6a35506e4b64da4b7e687c4ed5ab1f37c989bd9be2a67778cb4be8c5421809cbbf1e20a1188982686ca4e27648e34e23e8cfeea77c4fc5904f9f7f6ae0f522167173ccbf14c55560675d4a98188cb0076cfac49a3346df17cd16d5a68f5ea97a4d21a740d4ce1f1b622cd585d19afa3) <<< 1024 ||| 0x26ba53fdd6a94ac9520669f76210098baa13d009a0c23dba5ca64c6254b34feb6f281b8858062240980a351dbc77fc9105918ae1961bf98bc9eed94f312daf5fa255b6a8a55b5636ecf4c433b9babbe375003c004ac426803fe61aac13c814862e18485310e29fa7c4cbab6ef323c636bc705db9b8d14673ca167c5e73cf7584) <<< 3072 ||| ((0x81440d8cbc44c753a453b8c4044093cf79dc561c1a80245090952d9681a1267d4099f7c3eb55871ac7741c8031c2a9be73d3246111d177ba33181fee3c05295ff64c4962189aeabcd1528e9aa1f5cf7f20fc92dac5f239f0886a9896f8dba33f8b67dfd725d28adc9ac5c00cad9144e9ca0a64139611467097cb3c4311c7406e <<< 1024 ||| 0x8276919d806f4cd0b5424a2708c198f97e9c7f1e642521c3504ba74e1719621b7397664bdca8e56f3481a389a3725540195eb226210816f1396d2956ef13cce43ae89ea89056d9a81dadf697f10081ee8c5765647a7bec80c895da59bcd824bf6ef8a7b529f7e34d52058f7829b147d4014deaf8e04a0817c5bf52bca9065d72) <<< 1024 ||| 0xe2d97bd9c4a4ebfedd0ad19e3d3e89d1ee9150b776d20751178fa5d685d2bd73eb8cc0fc8827f1eb9ed9f61e1adc34c7e213bc622b3ea9bb0c3468b733ad9c2b46ce50dc7fde321174f55501e8289b21f9ff2666545c91a372387d72e18f025ed1efcb5a2f0c42edfca0706319c5d3bd3cccd9430b1139318f04c52d25ebaee5)) <<< 5120 ||| (((0x5e096663bf0a35d24e5300ed7eac6ea9f0d82e9b200ff32e6fdae997462fa2823ac903e0c49810a4203e6ef46ac919a5cd0279f6115561e61ff55a7916271f35ffedc62809b87d21fe613547690b1c8b87769e83e5dce5bb8f7d9a20592598ca31941b6d86418324bcac10e7f0177e65cb161378299a5189414f056f324ce13 <<< 1024 ||| 0xecf686edbe37ee6fff1808133af36f55dcdc5196812da4580b0708ebc3744686aef4a6d084197473fa61dc831f5273b8f8c77be7f19b628dba01107c1bdbca9ab2afdc854f255878f32c4c2c3dcfee4b150d7603f5bfc6ee1ce3a200979db2d562a1ef5e2190a2e37e05b874114e2f996c018d8af879df02ecd7c8c5a9867dcc) <<< 1024 ||| 0x213423d8b15346f0609ae49b20dfbeaad7a398bc69453daade19dd806496a1aa08172485425baebf84c0dc5690302fa6e2ecd3536d21887d36c96ffce8c04384ddce3b16d643d60b15efe8d148d5bef69d8ea9ef94623041214de1f79ec3b78fa94e6737a52f459f1bc6d35b1ecfc8e8aedf29dae1d788bb4a9b1f9111ad277b) <<< 2048 ||| (0x1ef1c123ae911f66f4e8839a372b3c479f5b27e14a69ca55ce2d2af2d3a903a21ef76e3d4d6d70764b8eecca6d96b223afc26f20a7ab0a36ef13ab19c24901ce43a630cfc7940c658210eadd1ca31a491af9c8f62719aa161712baa5e38b85ac4ae5ee97ce37de04b104ceddd9eef4eeb4d89acaa1016b9f2c4eceff87e98f30 <<< 1024 ||| 0xe996e7b41e36e1f4d6c34f7ea28fa7e248507d01ca7f6b3a4841fa511c90b43b4e7a3671abf9d5e87daf8406d2bbca0351993d45b992392a9c6a188e878c932157a03cf6e277f30e3318eb6b859160b905b3e3af0e9065398750affc3bec1a2d59d0ffb3f56779ad94f8de311a553585267186a445af211af09a9a1f0033988c))) <<< 10240 ||| ((((0xa17ad521673b834129316f046a9d1422b3aca62e0930429c4c20072780614f058f1c054c4d4ed3d375cee38424b6586eba736e093eede3f76f4c7d2a36d51b183d518efada6d5aee7f43fdbff2d99b1e5addf0c19023d4431b2e1467efd963b003dbda115891de09baab5e869a1c196055be828e43077a8dfb8b54fee04a1399 <<< 1024 ||| 0xe4a17a0c978c874b9dd8e548d3abb0cf2f7b230f1056e4bd8968319a1642c4e19ccdb40b424d061c3bd457bfd9b1b1634c33cb205f05c34634b232c9b18740f4e08af4cc3bf5458ce5d37c1dd45f62429418b9449161257c03ebc34108154a7d86a47744ba9d7c798ebdb2adf417b52b8a1876b2587f764fbef8372245023ca9) <<< 1024 ||| 0xe8fc4258aaac06249eb6245b671de621688c6bbf0ebe01f149672919099c2cf6d7f7bd5cd18a03b456f862b2fc81b0048da089f684667065edf4c99977a262bd70708bcfcd71becd0534a38ad21c97bcb19145fa5543e0919e3355a0ca31014dc26adc5a52cbf5bc70d93a7b9acd71e1c90c3cccd164817f816e430df2b54e15) <<< 2048 ||| (0x23427be55680a8860326f9cc358ba9b5d9e17611217430d0c02b9ba626e3e29af1aa54195e8ffc0f0cd542e3694158d797931030162d03c56cf40a78f18acc5e2ea24b43ae848e0d8e3c7c81cfb25a2485ed057670225c08811a57d13194e4aa9a70d8d05728f941663eecd024b4b1b8853641d5d361956518b369c106ecf9a2 <<< 1024 ||| 0x3d5f0fb5ee088085bd4fa1f3bbd0ce98443f8f60b8f6a3f481d08747c6271024606b8aebfed3f866a9529bfea80a06155caa9d558daa2df3643d53eeafbfaae86af9b3c6e1b68fcbb46960cb8da404698e6b6d8419e027b78652239c086c209cc376bea6127314c9e3f00c757354e2780002622eb075fdc0d13b40254adda7ea)) <<< 5120 ||| (((0x8bf89acdc4b3833d74fcc9f0d25a747ff557af64a05473d622a2e94b21add8b74a84ec7ae8eb43b8ce1d21ff0becfb407e330701dc268fdcca7338cada0f5f0b3c388010b7324debde6f8f8b5fa1e0ea70fa81e1331f9f2b7d812aac79f8b80c502f6d7977c64dceb16e9dfa6d67b2b0a4455514d4e8449311f0b11a3267b963 <<< 1024 ||| 0x4aa76e3706b25031bc48dfae68cc09d6cb52f50dfe319bd74189aae55d2f464c682c7564dbf8ed1991516846c6cb9fba65214e12a6a02350c3418777d4fd0d104d4a6212bee02e1a93a1314b9b0113a31792f202d363b1138b9edeb8fdaaaf2c04c13a1ff30292a9dec0bbf087efa07935fc94f975021d63385d193e4831a5da) <<< 1024 ||| 0xce5f034a3c32fb8baa46749bf3a094ca7ffe374b17f89606bec762b550f203b2ea23f9c835a5b826ac3236cef789044a54fe22d5e2c1a182c2a39b1e8728d22a4d3d862280112fece96494e54a97a4fad24af2daac8a113be1e333c356eb89827056f6d83223a930348927e3d2350f30698e0154ce640b98ce9011bc38daa766) <<< 2048 ||| (0x7863edfba6adb254743a86211e17d584e6acf082e1f5f9a478e7949aa8fc18a6fd741c95d54beaa0a45d52712e1b5e75bdc96469cef19cef8612430e3a438a3da5316b4c5d860457567bb7df47b57f2e39279a890990b3b8db90dc6b72ec8438a5b86192b092c55ff76ede73987d16792b5fd63652f2aeffb44800ce0033b735 <<< 1024 ||| 0xf4eec2fe0c5f850b8829cb13e2afad9292ad883a2ce29255652c39c0195fdca9e76cd1dc51521a3479808e2878a0347529b143c1423fb76613f8c9717aa5c0abaecf27d399cb5957cf0ae634c53754d8909f9c066d87a8b0e0ce53fa73e4966c526c1e9f9dd413dea182f673a6db5b725425e091bd3575f4aec13d9519cad20d)))) <<< 20480 ||| (((((0x8162ed9623116e8a29ae01967cb6e36bfd67b2471621271630c1b24e08b79811e8efa4e8724520d86c6b992b2c51054b57f7c4a8711f6f1773e8a2efb38417aa37daa5a81ee868371d5417326468fff7dfd74cacac56f085988f02ec1f974fad82663fb6d4dae4a4baa63be6702b1dbe11e750ed80e7bf0c0749f6aa8178c46e <<< 1024 ||| 0x7700f44af2737e2084af0ed53a1aafc873071cc5fe799faab77547e7ce2dc56460571e09a463def0c1e3c27304638157dad512bab70c102d6bebb3c801202aae04c241e6b70e7c20755825a5f330fe2fdeaf668089d68d53190c6b6d39641283f77a248a5bf86d74e2e05b5d9170f5acf0b739471bbf13ebfa74ead13fada6ca) <<< 1024 ||| 0x92b649148545ef63c7d2215e0c5a2cfc1c8268055c08c38598a5596db6fcc1b8ebe83b541965a10fac41ee08702ecd231a8d54171c803f5ba574487c39702cbe4a9f263c496f11af311278a0bceffe66610fd096db41e4f629a74e7101227e10b01ee7abbcebb90040a4e0bce3bd36dc9d694ceb32567c2e02415cc76d1233d8) <<< 2048 ||| (0xc0898a582ea66b0ddb0ebccf98f0fba796cc871738da7db56eaef970ecfee534cbe5019135513fbfaea0a2c235e4212881b9dd7ddb3a76ce7fd7f4c9f0bf30e57f2b0e4139592057dbcea0d384ca8d6176892eec6ae2c46e065255c9f8bf4745d6d8eeea2a4c18d4e0764cd90fd25ee85ee60b6b85ffecab0d20110223caf4b4 <<< 1024 ||| 0xff6abff2b4361e271137e27c22845a0d1d77b668753a17bf3953b928562242edaa5418343621e9e1275a9749999496e262a33e337f2216b38ba072e2dbb39c59761fd24cf8938dc3f5ad5ee116ee82712125fbab0309da6be25427735b9ae45787f6e4124db7c20496883c3ee75805aaa5ebbcf5c1b7732f3208fba71c725d03)) <<< 5120 ||| (((0xa7b07d8dd40adbbef631548e75dd75b7e28cc2b39afdf356aa9a900a86b739604c92fa4c4d3dc6e073c3778b2082e07df7bec05d74c783d25cb02093ae1805678adaf6376d2306c5678eceb500886540869b41cd700fe02acf308877adf218c90e61631b666afd877520cd2682e5dede80979a6da1d33a2b139b9490b3e3bb0 <<< 1024 ||| 0xdaaf5f87014b884a4572aea2493873c14b785701f95cb57f035d9343366c84baf9e34c6ee46d761c65474e82f916a3a8715237bee7d9aab5ac340b37895a74a416dc457641ed10f7c673bfb682bdaf69625a454d3412d479e655a35dc997f54b259388053035e652b06e8551e04ee5a9767a2ad0671b45ec60ff3ce21bf2ff7d) <<< 1024 ||| 0x840603b91a91717e653128aa34011b7be859e07dfd2def8f561b1880a26f2a98a8421c9245450e38a82b09db3f2aaa256689f8c092d4c0cfcf44d7db7f012c78c364b774265081d6b644e8da7480a1ed062892f664348e7b6fd3d003b350988d9e3baf5feb9d1fcbe73f7146531560aea923a328d78505c788199534420e2d54) <<< 2048 ||| (0xd4037d55158e82bb458f8c6f61ffaa894874160bbf88414e37d51137077dc02dd1c6c2978b87607e75861d923fc60afb619f1e3719456e7a2d4c8a941c4695adb6c8157dbbbba4976025957a38eca69528f60edafb01c115abb826ab05c028e6f09f06f508df500bb4214f8b00a237001d4e5911ea1d6343542e75d3c906c5a8 <<< 1024 ||| 0x8f333fd1dc1f71083ae92e15ba1b077be4c771fffa22991ceb1bb08dacf8a58cdb7b6efb8f7e721ce10874cfc125511448422290ff4f0d4b32f44ec367f5a299306f96e7d3e42e0e1d2e4cb6d15b1538584469d913f7904c0295e49ad68b24666b9cb636640004a97a8c689e1ce7235ad2190a2662cf53cc36c16cd552b313d1))) <<< 10240 ||| ((((0xa97d3bb73c64feaa502e931ea64a3c85ea82f29f5c9544084bc80060ebc4d636fa1377561b161f3fb0514c8cee110effdb42573c2a6c96e8039df59757ace125721323c9fb64433eb3bf2887d63aa96d117acc83c18fefad0ae0d1f70a8b6b6748b6cd99bb989aeb4ac01bdc8f0caaafda7fefabb73b12747d21fa8fd2b92ea2 <<< 1024 ||| 0x7dc90b8d351c61adaaef0ee6bd3b307b0e019998a60443576e4544d868a4b6174ab670d210917b92b4e13cbf5215bb484f78c1be16eb3ed30d5be5494c8f171e307578d0b42678cbfd2665e0daf04de984f1ded1d3ddfb4d7df0e605b67db41b6f4962d629ba89eb00dda484a286be240a46b7e267f95f861a6b2ed110313b79) <<< 1024 ||| 0x3aeafe01194c6fb51b1b595d5cc99ae7dcd4c5670228790bb1d9bf6baca80761840d0e84f745cb4ea917c8391ea96b087327b81e26be02bff2da456050594e20af53518b3ecad17f309de790e2708abd12e3472d3098ee0c3d4e92b262f03202ac146f06ad5927321beee6f5e94a6f1f746e515787325362052f2f16aa3ddfca) <<< 2048 ||| (0xd9aabda37c9f4b73797870221ebddba41fd2ed8eae0fce1516454df8c2a21575f71a04a62664e7dc3eb94771857789b16de504d955fc068dbdd80520ec081e082cf715d6038168ccc5bde92b9c33a5399635b01354c541ef6636cbf1b2e0b981f083fc3d790d4527827d5a868e0fabc20f35f67326ef1626b4f2aa17c5ed0187 <<< 1024 ||| 0xc185c1f8b5c197eadf9a303df36efdc8a18c6f9f2ea1537c9f8061cb9a1365f63b302884f85ceeed77926bc28a6715cf5759dc04fa2218dfe79a07adff0dd128cc18de679ffa8786d17b7be7f9677e20e8d79792eac2dc03f9ab5d71be3729fef3685fc46add5b63db0c9fd3b033a3c942e07372958fcc475687c75023bffc63)) <<< 5120 ||| (((0x4a6818834b3e2bce8f924ee539d9ceec69c1682ef364a25edea09e8b472543fbfaa43ba3ded63a84138e37a06838d5122fe2355029de4cec3d07eaf703886e94d346829ba01903ac288ed675a48e637a9bb9ca6868090d850d5c9da13c1923f536ee84445cb41e7a80df023ad17b9dfa3f2e5c44c4b693e554c1251d884b44ff <<< 1024 ||| 0xba057055a17fdf9772512a4c7d921395977b70b920c2e3da655fef8c7f9947cad7c7a0fd0c38d321f572fbd92407e9ff3a4faae7ee40fab92743e51aa5264abc3fbd882f95f02b56ddaed311503745b07af3769ccae80f8b49d45fd45ff40e54d90108f804c17accd1c6d80d73062ff9113bc9a709929dbe103d944cf69449f9) <<< 1024 ||| 0x2dba4fcd875d0df8a1a0f75a62f71bc47d2ca2ac646fad670ddc48612ee0317dc3260132a7ca5a20655a65d600eed7ea3ba5ca85c113ca107f2fc445fcff5d06a54a72cfdeafaba6d6f699b08389d8e58602cdd2203604a7fab02ec04c7c09bfcdd16cded4114d3ae34cdee3ce1e18e0282afbbdb56c8f272629687777b3dbbd) <<< 2048 ||| (0x9dcde550216c5bc36f55ea254404c741354438ce452eeb97be63b0917fe7ece330c5ae79b57c296c4d789a0eee3b0943f50dd96cdf86729dbce2b9f6177edc238238107a227f8ea5708f0eaa73ba5daececdd84e2feff50ade08c0a52807b44ad8efa2911de041917da4ba301cc650926fc37a2b355a56e0b67f1aec2a2ee708 <<< 1024 ||| 0x808fd215c76769572695a5da66ea14384849f3ff9a3192a37d5ab87a342a758c90b2a739878053a254aadbc5ac68bb4ca51fcf168f573040f24eb2f306e6f0cf2a3e42b575e099b89391262b2ba0f7d0f4b270318fdb699c87a964919475a0c2ef1ad6400fde02202dadcf460c2ae4478c860cf91c02e041eac8a16b282214ee))))))) ((((((((0xf591ca0fc7b8b6a7c1b7289d723f6306cdeed86a <<< 1024 ||| 0x922dd4ce4c115e68acdc7112c474434fd72723cb098e20f47e6944ead1d183946d204bb9f052ce57956f62eb4118314c73d11616f6bd0c9efcbe40a3c79ceb23c013aa20b05032dc2151f965a174848a5629abc7b10329b999c90ed4841ec50601f29fdf6ffd0f1639dfcaa82455995529c8019cb3242b41bfe29ea0b9be1c04) <<< 1024 ||| 0xf5d6a76caa6ca464002253c7b08fe11f27ee2c1060f6d3dd3245f569dc1dbab581d8499e34534cc8bb6a3098be4be9f0a6b4a1f8175ba6ea1ef8bfaf3c3e3eb2382a541cf5ff60a71ce1a81835c3c7580f04031087da05cd69b8c6627a1a03d246d8d16e769b1f5621cfdf00f3abdefc64efb110a1e172e13cbfe05c5b9cabbe) <<< 3072 ||| ((0xbb99282152cd62987bc2676e1a740798b29fd417e99c527e16241c007d722c234d419e982a9c36221136b935805f6677a2e55c7a45c62b253a1e3940950db087a606668d158411e660252ba9eb087242b50fab72f52616580b8e9d14d722de297c121aca8149d2206ec8eee6f8e704c570554d3603263965fb9986ce8c4c2550 <<< 1024 ||| 0xfef7cd69c5a188ea9e76f49b3b8dfa8a78fafc9ca5ed781a4d54f34df468bf7f2302863c2835d995329480a2290711f57567f1d3138c40355b871f875c54639b0ad974782d4e4ad1e212f70d3bfdf2407053855b1839a7832f4e3bed78810ac39975eea42abbb33c1bbf00191dfe11363854473d064ecaf0a0965b13c94f4c9b) <<< 1024 ||| 0xa6e2ce8bc2cd58295ce9dd372bbc3b61070e93b0f709cc61ef6d4374c9aff177f4aaf31d1843008dbda3a9418620d9d714001200b2a3e302a0aa4b51234ec3802e6a1f9816690417d0a575dc876ca78691977203f0abfc1373757056e0dfa3bfeb2460e934361f00d94198e747e9e5a72553b6354b29a18ffd54a15d262ce7b)) <<< 5120 ||| (((0xe47a9fb9f3e4b1b31c6461da4c563c53b30e57bffde2dbcb5120112ac88ac30ba500d6c1730f181bd3ae1528e7a6d1f75b0fb3bf54f23dc3f2bc72c49ef0580fef02349e4891edd6c009fa48e7be2b911fb532d03616b6d1d62666e9e975fe53fa037dba00d1a2f062ff97ef937deba6fe694580df77d1423a03012aaf47e611 <<< 1024 ||| 0x2dd46978ced28f46ef5d4d699f126f22ee6e8a5d0112b1893ff6b78a114eb3720989cb813fd09dd1de3877e9043490d8f35e1158c3cfe1c74ddfa6d3c6ab4f49e7dbf35908640564f8f5fa7cd3a53d8c0a4057d8478637db59c1b480e9576b71cb8f793e59b405f3a3f6302c113b89c45b249b88b196b75a054d74ead216b487) <<< 1024 ||| 0xf6bc9bf6bf08979d6550897ec1b72d99b6f81271b495971a6ec1af6518f881d2091a9136b4bf5008faa7137b5b40b5154ec80c0fb419a6f64b7c467c2355f412b700ddd607c38c6a68b635ba4245c24751514546eab635c8d5dbf087579879071d945bb3e5945f535c4010cc257fdb080e13438363ab5cebb100a6f708af771) <<< 2048 ||| (0xe4181a5da2e6c227db9f311cd0cac6125129a8e9dcd64c001fdefc2dc08d801c92976a640ca2832b141b2aea5796bf719750b9aa5848ccff808043cf15fd3494cf26e3d5008c97d0f1b952309d99bdc31eb7fa35a1db0f83cdbf1808e849bcae6bbf96b893b3d6650fefb462481e0d00703794c8cdeb3c4d9832d1467d991bb7 <<< 1024 ||| 0xa6ae50210d4cdbdd9344f6f01dfa4019fb407e27e5f564ec25cb37dde9247d40290eb75a031e30ed1543cf51e9e04b7b04e8f4f0b1d4140cc2e41568363872aec788b62409d57fb59838c2507e40485713d8e473ff91a19adf58c08fa4b34ed75d7745814496f0921f5685eb62be9e0cdd8ecdf5324546c27ea239796c5072cc))) <<< 10240 ||| ((((0x8697a2eaf5ed4327b2a65200ec1da875417e7c9ddc992e9d37fae948a3be99df6491a866804729a3e3b060cd45f2fbc00475631979a52143e6c6d8c9e851ae284eba25911c724177f6bb1dc927137760ac29da8d331d7bcc03eebd84b882e49c8cc6c84ee73d61df484085954298fe2a3d2ff29d3d645add855a47d6a07654c1 <<< 1024 ||| 0xf2824360c63ced881fe569b169632466ce4e50f3fa4255858cda850474fc560768735012ec42d70205937322cdb1bb95b7d8e8d9c06c0e2867431ef900882227c56746747f23dc631c0753bfb8e56f6f5c473dd022679feb882dd99b71bc0af62d0bc726ba902b8df47514358553ccf6f8efffcc4590a1c2b65991fb88981e91) <<< 1024 ||| 0x235ce0d0cc322120b54fe9933322952a25af751f0830db2870818e34a8d384565fcd07c1d36ca8d964ea28204a3df1ee8dc157f94f5dbc4af574056ad9ba57645cbe9129fca2d9c224c64818000079d490afa0bf73802785860021ddf5676eec448d21fa2e04c38eeb0c3394887e94bded6ef5e8ccde815f897ead20cede73eb) <<< 2048 ||| (0xb5d5f8ed342e992b2e073413a2c93c9e797df666bf947eb3823bf0c2445421eedddf5cac82da85768e7c175f3c4b71e1edea9bacda211ad8c273a16bfd2cf52ec7f0fec86b624dfa0da22dd8545aac8dd5e4acafce84587c72eb84649abb95bcf0301a9d4b53d42d780b788897f5580351b45b21c7c848299a0f5c693fbf6079 <<< 1024 ||| 0xddef8be753eb96cafc1ac2ccf6ca54d76f3d25b5cca07e1b7b73caace772d9a8c7f35112c06bcaa36a6b1cca73c0f20a177260fdbb26300b2ebf227c5a05f137e5eeca332a40871039202f9b3e519b14481b1501b4de42d663bbfb2f3de57dba7db14845fa1f1d9f615de1caa5f322c3d0fc6d5edf3d28e895c40eb938180f69)) <<< 5120 ||| (((0xde3044f8dee10b5345449c7d6a62b1a1968f9af72067e098e80d5131cebf0fb1112f9fb44241366cc53c468d286023921fc22ac0c0aa2fcf25260c38e24c07770b54a83b34ba0f6dbe62d472fb6b0705304d160546928235d9b914347864192f293c5327915268c53e05ec3158fe3230a6c29208a2336632f1c553824624cbdf <<< 1024 ||| 0xd5e082a40ebe80f3676712ae7e881a59ad9768441de7aee0037ed7b0c6deab209f98a46002d2c2dc77ca5dda968ea6872982af9a13fd8f144ed30c5e4a6f44b060c75bf30299b949bd3ea0422239ff0a52c416885736ad05dbee4c067d60b73bc9e6faaf1417bb01050864872d47cfebca65dcb45f13e235bda4fb4ab6f4a483) <<< 1024 ||| 0x2b18958ace5f743662e5a034d5e4f0d37fd25eb2e8704773ebb1e85905da08450f486b206063dcdb4c156cfc00d9ef2d9f37aa986eb5dc887b1320e372c59954ebf5508d298ffcdf521af271a8549db081158746da334a20c5a8ea0586e6c27f7654fe0ea192e3a00cea1a45b78870e7b3c80bfe7c992f7b449c4810da8b2eae) <<< 2048 ||| (0x811dd7a0efc648b8a7e8281ca707999c7bd543bff54a4ed1c8a356535b7343f6ddd31a18aeb537ceb1eae561f6f7926d7f67d328fe8bee2a26d625214286a1ac94e268d12cc227e802b5bb439f903b505efdd65086debd636f064af95ce69eefde3b7a926ffe87c76f8abfeed25397257e88bd85654102e424f7bb16fa78341e <<< 1024 ||| 0x5e3f9fd40085ec8573c84f4309d3a0a2836c2efe858bd3af57ba391034f5b4b096cbe702bf54977a386870540bbba54ccbbd36c60c939e9c9d4b825f2ae8ed77fbc2975d730448fb8e500a14d2d53265aaf34c0aedfa0ca5510a2a94c38e644cb4c7f46d9c2e00d4aec62a0b2512fc5a0b3e7462212de520dc92912230255aa9)))) <<< 20480 ||| (((((0xc41cbd6baca72e1242f86617d2a84136b287900f831a9845bce541f8ff14fde18c133d6c88bc5fb19b951dfc70fccd87fac0c393a0c8de9f129f6590896ef2ff342c7af7b322ff512407e411a1aa65238ed048f11b61ec4658c7a1aacbb66fa775f06ca7da1d5239c2345eabb6d53acced58bbb1c368e718e6ab127a02026d91 <<< 1024 ||| 0x778aaf6e0942a894de86950b37bbffdf444b69a079cd4ea67721d2f58915aa88bb95a1652047c1f4a4789db8ccb009dc9182b41a1462436d9afabac5420529bf5f1037a7709d8a3b073cee369ffbd0762749c2c7f8a88a3a1837d56c250f20bc37d211a245f44837c32b8c30e6889c6c1735f22b3558cd2ed156638c60f60d19) <<< 1024 ||| 0xb507d8bbd6a25e0b64e96535bd26d2e3baad37ccbbe0fe7599b49e2a58069cbb92b4b48888ab0744e98a698fdd4661632ce7e6e891fcec4442fde2881839b20e9c786937c932f5f6b7ca1476a548c35eaa0c32a1e9d3318b551ce510d879c2224a7b9c4e7b21ab9f8939e534883b59aea7efb9eac1b2af14d5bad03d87f4c7a) <<< 2048 ||| (0x87009e2e27a211e658f3e83770c6913912ea0ee550dd70655fa1f1133377fb62d5f049ef687fe17dd0c3212943f3d488ba414c59d3e2bd3f8baa7e0ef9287bcbd279f6675b3e12bcb591c7fae4bdecf488b9dd7f7953ea3959efba1579041cd2cd8c03909af7fe1809c349a50307b97bf5bfb0f2b8098ea24e3ed93e782c3dbe <<< 1024 ||| 0x9980ed44b66efaae460825fcda5b7f3c6a6773ec30fd0f5178287726bdcd89c131b323e252200804f28e26c46a59f6d9bfcd2af7e10366ecfae1f33a158fdce3d99f4e95e5e08a230e06e180976635653f37ad8973af95a4c4a2cf97439007433bc6ffdaf62406e125bf27add2fdaaed644bb173e405c1bcf5fd546fda57f035)) <<< 5120 ||| (((0xa5a38387845a5e81e979a9b5a1439d908ef7e17db17fe3b4630cb26060418046c33bd302795468e5fe000e6e0b342abb40175d55efc3e9b0f0970f4179af73e26c2420ff213c3489bee7c57efa054ed336d7024e51aa12127cba140be4f400cd0c60cbe092fb512c487ff78330cee8ccf225f4c457c782645e7737df900e88d4 <<< 1024 ||| 0x118ecfa71b6fe476edd1ca52c84a21617545c88ee6776a43a7b208025a836404218466c748b78fe8362c9f3294926018f7be6ba46aa5fdba335e23730b1a4003de82ae3208d8a4b4fd9caf69461f177e91ef6d28be24a9f65eff7c1a9eb00866b49bd3fe05ff09565c41f7bb87413159b36d4cd1a93b06ac1f858b7a4d88d2b1) <<< 1024 ||| 0x29e2b6c75d0a2bbd1badca97fdd187492f222c61ec06893e854e2f8222dfa406492506d802fa5e8066af3416917eee76158fb70ffe5be7345af30dc44b607b360e7b1b71648e63c5be4ba198903f436e31adb8ed30a7439e167ff0ee28590c9801430f8eb6a6da5b565648ba6530eddccfa34de8e1b668b6191b05fcda49f8a8) <<< 2048 ||| (0xca6499c602be02f294830e99ee179e43a17a99f43eb7218951e7e651e53b12fc3a3deb11fe58a0474bc373ded48e687998d31385805dbc00ba1668e57a6162ca60d476904dc051c9311fec91c182b278762ae82dac6181da877c8f1cc5aa195b52c19ff83ce91fd7e09c100ca86388f4e3c5fdc3bfc2afe99102d196b3fffd97 <<< 1024 ||| 0x3542d0fe4d2dc2f3d13bc3456e4135f041e4b99acf92d49dbcad57876b4f2e479434c88e64c5f0fd66970eb68da3adb9674f5f304e36613891b467fb734401a54d08bbff7fb920da3e56bb61bd720b8f8222bd9ad6bf41c59cbbe50a7d89345f78ef27f1cd709abb0b2cf533a7e1894a15ff4d8b18767f2394d83c57438725ef))) <<< 10240 ||| ((((0xc94097b74ecbc880137add7b79a40c5b5c8cd4770b55a2ea5d2858513df738c7abf33fc6331d0969a90a3cab90346bf6ea10fa9d7599771f1239b7b93ae9290b5ed11518470744bcf5c1682b5625540dbf30dd5237dd373b9375fe92b925a7dfda2a17cde3b0023827c6bb6bcfa850277bf17a3889627142ff109f6ce1279f2a <<< 1024 ||| 0x822375c5ed41fd0b2a3507fd509d9bfdf74eb8f8a05525f622beedd65aab7659a4ecd851f92586eff32a7431c757191b84493fca63902ceb155bf98ea82ae36e4f43dc828dabc664be60cf669a702dcee4a5dfeba9b9e7089fcb21e5fcff26c1247e4c2c115d1d4ea4693437070ce9052b27b669fbba4bfa520bd5d014797529) <<< 1024 ||| 0xec06680cb272d5a8afb8d69bd358c4260991b48d1553233406a5dcad3accdde22186dc6e92a736dd898cb461d8ea36edf24e14c17a7cf84bb8132b83fdf63af30f84d060940b83d5184935d4b560364e8acbe8fe9d5cfaf2a9cbe7456301794afd4c1b911d44f8f3ae3bafb2ec73dab11ba3b1da217581b9c67ff2d37c7fc481) <<< 2048 ||| (0x6dc86161fe4daf034a525ccafa5b84f65024d1b60025d93305ee777536ed73471eb76d06fe9998f2e1556e5b7e79125d505a606079e57c7790ebb6cc55ec8176c043ae69dda9f62710685b26f2896f71bf829cd0af097dee48c0236b523bd05898bd86f36249653cb993b88a9041536077870e558c4bab2772fb1fb7fe36bf2f <<< 1024 ||| 0x8ee5a0da5fe2ccbcaf54815456061883c5ecd0f3aa0cccd303cf3f0fe475f973a91573d667bc9c343412c3de37464f1510dc55cab311a42b0bf0968ec7d465302276fdfb38da83d377559c056a1ab6e0cf95b3470b7650310d6c310fb1c8582dbbfac75b2f596d46fa80c32b6b64e8a4ab132968af34403a4d5bb0f66e13fc2c)) <<< 5120 ||| (((0x3a048b62336aba1276904c9206df4f79987a34d40525bf9e9d1410e8ab6b650e00621c16adbddee60dd32a95504d3d025a00d96b3a0c85d4d174893130fe4dad0f801b6f89f0052d45a01340a5a79664bb59f2dbc034b1afeaa46ca4fbd154731c3b5ce39eba058eb4c50afaad2fb0142fb4e83174d4b180b39154461653df12 <<< 1024 ||| 0xbc73e07b91bbc8e35a8a3d9c155b57746472141347680cd52e00e988737aa2c7fe96bba52e7fe144a0d20990cd27a95035991077dd42829a12e3ba9b875a378ded154a68ddd61e737a2b43af2f723d5431cb29f73967cff57edd2950ff4b28f775137cd6044b988aea49d5d528280df04cddcbd7fde3c9b6812a00aad40a89ea) <<< 1024 ||| 0x66b9ad963af00db8b69c18b7d6848c08ed795f5750312f6d31cd8130de202eb796beb246f22de03d37fccf2c182d4529e97b1595ef8c7274dcdbffb5748d1789dcd101c7e77569b4a91bb98b8b3a66302f42f487be91e7771732a8a43e2a7028558e288b16acb97e6dded266b83397741b618eca483c43cdb5b04ac0b5120413) <<< 2048 ||| (0xc35f73668e03a5c93f2740f62a0643062f5f1ab2c7b6d993a9b061cb9e1aa2eeda8f1a89fce7702effa98bd3a9960889397d53ba963fba251568ae3761af438ec77a8b065707bc088b937bfc99e54bdee2096880bc3c8e26809ab6ed155a5e4a8d36c3a7e7cc39a7b389b62d9a316e88c2fdcc84b3e7985549645d854d93795c <<< 1024 ||| 0x8705a538f6773e9e36533e54894c9fbc7237dcb85b7234372a163535f94bea5a7c0b1624d946e739d2bb030d3c7b31eb042a6e1fe001d26c39b199fe7d0e79829b9f867764020d25e02b9c09875deecb02b029e8ffbd3a519ca1539a4dd3724f4a9089f361f15719ec7d903d2a3cfc697f282f639199e8a5ac98ac6a12ca1e3b))))) <<< 41984 ||| ((((((0x4edd9fb2f28ac65b735e71fc938502cb724180759b4873e77192107c136ab1c095d64bfde76d6bd38eb86f59d516ce3f036dfaf23b1cdaa20c5b8eebeb322688fe756608296aed4a6d21e0571cdfff3feb65cd7123c9aaca065fd9a3c513efa33c7a783028564ed6958fc011c34fbd7a1842d17e533814d6c2df3c1cbc0ea440 <<< 1024 ||| 0xd064e812ade4a31470bfb9750cd02f5b3eb0e3edf7f2a1207407e7c215c5f2a71d13ef3608fcc4cc1a4f52c93350e7f660591e2bec9f045678992f1922e7da55d63e5fc1f64f0952d8ba0825ab8dcd5ea8b02c2444b166d1092ca96bf37b502deabf43ad7dcc551f214afe21516172bbbd4356701c8106e88474b6f8a1ddfa3a) <<< 1024 ||| 0x1c00ee832efc214d15cd4185646a88f3108fb5ce6f10ae509ca01dd13885172aac798153d31e80542595db107825942387c51a826fbc12fdf93afbbfc9c9fe0fe748f1f9a2a2ebda75a2b4780d2bfbbb5dfb7dc0fea5f40e4972c9febe119068e66133cca0f5b26b634844dbbe44e2ce8d6c257b8b04766d06667c3d3dd19556) <<< 3072 ||| ((0xfa16773c0714d9f0f2029a01d30bc318494dc9c89bc373908950c446cd890faa2c97692dd560cc26e254c0497bebab1055a373b6606b94666c50531d2820797771c7133a42350d76d01ce443afe4cb1fe1bb9a27c00993c2d74dc72ce889364cf71e1262b3840e78db9d404aa5f460ffa8575696aae5ebd0d91e92b7bc61da9c <<< 1024 ||| 0x2fe48648765c9b320cbbc1a61d3be94aa86c45f0498e8d235fc8879a22fd0ba78bac981565cbc85f42e1991dc792ec293875dae1e18e89561234b0c72eb5921c942368794fea36b4f266699638381aabede26fbc755f3d89331ca89b411f78d3070797d704ca9177e36004c6d8a174cd488036e9e4f951fe97384e2710110d2f) <<< 1024 ||| 0x5be3afd1965494c3c986e414adad7f4538efd2ce3b059c65e0233a97424b837ba7bef55332d20e8a1d2c8b0a93bac499333695813b62ba7e1a01a6d8ef2997bbbb3bb9426279bf737643ca955dee5b6fe288ef5596c44c714f22101297a729c153734f1ce20f058b61e6a7bcce736875d7ae887de5c5ac0a93351e5a30636817)) <<< 5120 ||| (((0x44eae713a56c4b7fedbe5c47d13ef40608762481dc60e288a79503bd6c8757c9e254fd9d22b78cecdc2cb97ac69ec1c14ed5a47d738c975e65e65337d6a4472e2b85132a000b9d16d1a33d6de3816f4960d04d5d0d85c6f938431a98e81e5ae14be2b4fb25b12b59ede8fac06f445fccde6072460790e89c084cee14fd4751e2 <<< 1024 ||| 0x408f4927709475ec77028b105590333d8ff704e1255cd4b001ef953d11c694e39456203c0384906995acbf0c9ce23cac6c5d8be8e6839da90be9c752a182f7d4b8cf6cb4080425eaf898e2b8fc05d8cb2550660d0959b51ecf598f4de75906627b38bc73e63eaa9dd86f235dac171547690dc564fe6401659893ecf52a260e03) <<< 1024 ||| 0x15a3b17adbda176a704a6dc3daf45a4a2b942453e84ce81ab978f9cd875b0298617490b6cefb0cc2b3f1370f072ab35eb015be28cbc869f6ee2c064ca63ccad4963740978f2f14cb85c067c2afdc6487cc04e768d8a2ada94a45cad588b95c0a8e97761cdd77cc8b069614c24ee9b2ea27c8017bf79afa89f2dd060049c627b3) <<< 2048 ||| (0xf8c4e81cd4ff4345c54881f05abaebbdb504204785c55a5298ecda95eccbcf1976009f4edbcec5f58756a4b582272641ae554d23e879e4c9a486e978cb6e5665ef2df9cb6d50b11f91e81b2be9ea44aba44f7a51209a0bf306b65a511705a8a2d0707abc2fe85a7636dab719875045cb2d83aaf26b24212722cb1c7d7bc797c4 <<< 1024 ||| 0x822c896664a19cbe87619bf1ace8c3ed1eb53a37debeff41c0abb7e50f344037f55c07de437d983cf72230d705cefdc2180b655e77eb7482eecc119eed7d0e03ea9359092afad10d307ae6e690e2c76a5d72fd0310535ed7fb5de3c5b5248cc8fd2b4ee38d1532bf54b11a1e26dd241fd2ffb1cbadca7b008479d0f43d86704d))) <<< 10240 ||| ((((0x8ba7feacbb4c354d78ea27459cae34c373a2c4fd53bdaafa77dda6a989944be3bf416647d6c49d692dc06b5c75d5fb568a97e46a788d4d5807047bc7fc2631b2bededcc4c4c548c19354841a9ebe0d93198781170658e45eb3673ac3ebffdfd3db88e687391d0648885b41bd838091052f4e5d7d2ae96db5430ded7eafd8917c <<< 1024 ||| 0x1d34240ec8e18e210ee18bfbb7814e1f4dac98d5b1e994c394ddef0e652624a6d7c96caac928bd5e5e618a4ce18e85f75ead730dbed46752205d9ddb398ceafcb32e81bf70b33239df5981f08325ddffff3e94d46e68346fc31bf768ddc1cee28d39d846099f34e5c0c112ed7f71ad0c3d61b2a124532250f18a44af09b2b341) <<< 1024 ||| 0xbb802804612eb9bfbf1cc1a5d52064a01c23155ed17c79ea9f64e09c3bfae56d64fc978c3202d0670f3ce6f07bfd6de84591705f1c91df19e9d6d42abfd7aa49150bd285f00ae787a0a876e45f56892dc2b5bbf843a3e87e71e324990bce7533db3e864dd40d5e9c38f0010dcbeab40d2e5fec83cc93fb6bad8d623e67e49199) <<< 2048 ||| (0xf85ea2d7a9932b907fa22e590669f23df3138928223b8ceaee66af50fd509a9563a14230a639996ee9313867aa30b7e0d72ff13e452a61e3a80f26900f8ec195320c07a2645af43dc7583591f528be62136c2a9b41e5d3ea1426a4f8af6c5259cf0f53ac1ddcca0b061a57fe1845f86e9768aa793051367a7ca41abc7a80714a <<< 1024 ||| 0x3d576720c682392347e1810bbfaef3dbcf41f141b413199cb3fab6819b3b76c0ed998d3a9df5c85cc2317a81eadd2477d1cab37efc88905e1b7cd198c4a46064b16573a1ea2ec96dbd36fc3d907702ddb71b232bbb134039a8025f5ee3552cea50bb73ca2287d044cd860fa257ffb14f5e0eb0ed45c8d070330449849ebe7baa)) <<< 5120 ||| (((0xc084c023d334188de4138a2b60771859b955c92cf0ac4911cacca1430235c7736fda17608a5f7605f2c6620aed69c1c948ad4460dc454d25129b6d5e5694fe84b5ffd61a4753a7fb10de14d45a31e0dcd163153420a7765e1fb3adbcf58c6df1314c5f92e2b054ce1ead6a1c56edfe14666bb54541e403e6f5506a639c1fb6a3 <<< 1024 ||| 0x92e834e88e621956520989eb4a4f88b17997161ba35ad39bb02a9580d543610c73cd09e16226995207bb495b9c631f6e3cf95d2c188b0bcb7b54f0b642fb4d1ed0259199982b8aa6c5562cecb6c9534076124bb4ad050a8656694bc97f5d9e564cb7f8e2d3a6bd32b65d59156feeb5c4ff2be8af97de97f5c4b3c26dfc64b028) <<< 1024 ||| 0xd00469d1654104ba680193ba1df6cbd798440351dd5a3561758c0f2601c4216e11b8b8cdfab06e48f1c3b90ff17c48b50daac19a5d3556fdca68f4941534beed09f6e1963acc17d1b42162636fca8f4dc25fc7864114e55b5bf833eb1774b18968480ec79bcd7d6835f11091c49757fe2797516d9345b8e0de14968be4ed503e) <<< 2048 ||| (0x79ffbe55e167ee709698d72bcc63cf1d30180fa8510ee5174f233b84f99166a2c200dd831a6918911a39062683ed60f09a42226329bfad9d26383248e7592bcf6c2f85f96481d1357e988d7f76e76750ffe920f29348878f611f3dbdd8880c7ebb17c0b7f5a36d656abbe95aa52bd2786c703c67a004d46ef6b81d8b5a850ea7 <<< 1024 ||| 0x8e92bdbe2e827dac95f96de658cc625907ab94bf0573b19728e6aba546b38505173764af953ff48d316da7a8fa392d3789d1d897b07c6127b9e47943c4751ece005cb62255063e3c2356ff7d38b080319625df4691c3ce1fbec59ede155a6b32c027e8ccae62f396a402bc218c3bcafe3c55a5841ec1cbdbdce0faad97a63be1)))) <<< 20480 ||| (((((0x2869e9e0a8daafba62a8775412e23f27606be4e56d73fae31054f367e402a5dcd2d0b2c5fd283a28acf6d3d1a34af6e55a1f6173c16a9cb1a711d7bee9141616101b0abf8d8516e309cf55518e2c6c9e8e470850a22de0ff2ce98def0dd921ef1a17868c9d091d9413799c6e826095376ea22bca66cb8a71f0c59645803bb9f2 <<< 1024 ||| 0x8cced614bbe05b0723fc96867ec6ebd7be59c39562db91edb1c484d485c59088050313ce1f1c3a93026658bf118f8d1d799b0380f7a8dd57d9fad7213ad421716362bd2af2dc002962adf5c2f3604d08e58260b13c0dbab39044d7404b03baba8ca259550578661776a2b9340ad66f0538e0aef85c13b53b4aaec5b97e1e78b6) <<< 1024 ||| 0xe1d23cfe2ccb9ddfef4fe4bc5338fcd5ea08e2d7197d1cccccfef669de727c041a530db5f3541e933bcd534c6042e87b6a9ffde3768cae2567c7cac95884c4203334f08dc0c7f32036d7801f05142c082621c149208b34d3f15a04e8edc49f3caab9b0501d6a8882d908d959fcfabdfcf3d954aefeaa9bdfac6c68ddf5e3829b) <<< 2048 ||| (0xf4f4b26cc3d709ca1e3908151857d11d291374eff10c127fab05e7ef7205fcee9528181c2bd1b1d3020ef4f997caffc2095c3e711e9c049dd50c9b3e82b2bb4c7ef67146a7c85c7d4db5d9103918307e1c9873ca0d06b67c69922c02fbf87a41afad97cb8cb01c6f3cca261ea6d9165adfb7e5fbd02428ed8b5e12025c91fd47 <<< 1024 ||| 0x4072472b78396fe67059cb6a5a5259115008c2e94302998ce82500e59e50b59547e7f371bff54fa380dc111011dda6dc0875ee7beb35fb5e2c899ee3555f4f8f6d6de89290012b215c8ff144d2fbfc3748b7277f99f2c322079339fb27a3782c707d3d5e7d48f2925f5b0b302cde9a2bb0e3ff72e6d14efff421b6cfbcb55893)) <<< 5120 ||| (((0xb18b98be466d8139097a822405ece044000baf7142441f6ef94e0c2235002954d1515b2536ed1d1ba7be8602d9d7452108b473a2e677e2acc1e7895fbd53469c2a8e4a73b7d4d161b09e21b77a7aaa511e63560cca9a790af53a8264487e4064f0de11e75d6998b1fb038f4583195c13cda4da49c39a42e33752038e6cd7b230 <<< 1024 ||| 0xd6d1a153e57792a7b0c5212787627cf382c5fff1c0348ec42839a159dc1483bdf93cfc7d2698fd4f4801b28540022819e95bcc8e22e2891a92903a166f94775020f73b74b247d88fb70525dcd9dce47c8972540d7bb271bbfe6795eb56da0bb95e60e5b42ae31723c4d4645b93675b8efa6b390c14bd6522d5d8610e88f2039b) <<< 1024 ||| 0xb9a5c4aa44ceead7a567211122c8b1fb837a37d713ade8a7014b3d09c554bca9400217fafc72f43d74f33ee175c6fd102094ac4b7431cd81b705a926ac5d6d6ddf9af6ca2c4fe6fd190118a0bbf325e56aad84c59ab8eed2bb864f42677925338771c13ce1a0e970874b28cb0c62a35f6b11d053ccd60dc1125966a980bd8424) <<< 2048 ||| (0xd2202c363ea254b0a9b2d31463363b53ddaaddfc327a809350a83aef2092cae91db85396f148bf43e00cdb52895b015bc79b5fa8c450dbf83d9c1073fe0a2337264119308c8c9463e1b3de85ee953877c7d6863f519d09ef350cf69c4a57b9f9b7ef1c34d508d54eb4adb09e9709a952120fe4674ff6aaaaf2383c66a0b59360 <<< 1024 ||| 0x48860e5155dcc093d87fc39d22ef0ed72f8ff70be8dd60f40e18947e1a9518110d1e15c1cdee40f0b7ff7d6bef4753f560dac0b1c6712b75b5468981e4986bc59bf3dbeab7a2a65dbc49db36d3edba64b833ea9952548ccb109b767032d3693d4b12359841f59cf74c806da3e4fc1f6d75b7997d52f8fc204578b23a80906eb6))) <<< 10240 ||| ((((0xc21ee9c4de713481a0538f1a79dc2380229b28400920487d5bdc7bbd709197715e52d77b8167916cb0211722c1d1f57f7138e88c3344ad8a5b5b8067202b47b643ef2989bb559e782d7801be0e5c8006607c8d3880a15c7e4fbec7a0d79aed1cf62c28e286de01e0169febf93bc929f47a191449ad9b8f54dad2048e3fe16a94 <<< 1024 ||| 0xd061385d9c28f9311390b38789220c9ebe374d9f864d5828838249b2d2c347b530fc3408c76b20a466e1b4976cd679a1e7b842a63114dcc4810c7fec8d54a6291b7ea95469c78e171a16e50a43d0fa42c1bf02348d306dca12ac6654d7f9258f807f45893875c9b49364d4f2bd50893150f3e9502abc87d574d95f539b363655) <<< 1024 ||| 0xb57b06ff9fe46965d84b0a2f7a742a0acf00babf65eb5dd9aa5f2bf9a1f0f33dfc18180e34b5dec465b7f5cad460aaadafcb2b40fe84202d23c23897fa4a190be32d1acb374beb7d96287d659d6950a3b95e6a2bbf615b37b7016e8df814ef5ce655906e2f2245013f287fde76fb4283d98d06a6d63fea7e71db085ef573555a) <<< 2048 ||| (0xb166ff836044246eb8921a620040e4a191f4386530e56496f1b462c1c161142fb5287417025224de0e6b2ec1655fd2dcb7a7e2a9de772445aaabb1b6aa30e54d79a6b2bcf3db03c617643b01ed9f9f14ccae7025b54a99fbe7952e71fa1887c4ff29dcbf598766825b40beec5dd6fe4a3b6fce4fd1f172771a2e9babc7d2f98d <<< 1024 ||| 0xd3e4a84c39c3612ba9046b389661ac70e1390aac8eeb468640c4d39a30cc0087b3a7fe0f313df1fc15c579793ad8e845b8d919adb7bba8c4593369577dc31259bb92da4c9336ef6d7adc0f45b0991d3960cb0b277e06fb05aa7c3c53634c3b46e9cc2830c5dd19c2dd49cfb7e4087ae2b6476b80e17fe175c117fe23d35d0620)) <<< 5120 ||| (((0x670095dd72483629a942c36f1517aa190d1451ff682a77b07a0c279aaaeffb1463c1d0c5e7070057184c2eb6b43005b9519065b51d8899c37bfcda5d2e8171f38adccc0eb84b59393127aea41d625d96f4ebcd32de816ab4c62a0df8d3eaecad40e524d7ab4e474c529b9621bfdb5cd759fb54c037c06643a9029cbc04dee2f9 <<< 1024 ||| 0x210ffc0867dcc6318ea6b9a6ed83e4fbc2f121b094e639e2598218e15434da848cd4d4c62a6e0dc1a5d2d9d6ba8622eb25fea0106ca9adda3da8890737327be124fa269afc70abecd39e22e299152c2445412f2c44186bd7786f3e87c7c813b0cc327ba3447237161fb9ca466ea83753ee4a5245be516e6da9fd1af49b6005a3) <<< 1024 ||| 0x972311bca170e33e4f2e9757b624975e068b6fa32cecf8435970cd9df3175a39b45c5c0be3336aaaf01f866c94cc7736199977f9c5236d02a3b148d4e3f6a016bf5581a2cd3ba398c125d615c418801a974fa2ea5186ab556333f27e1682c6c9db80db142ae5cf7765819280450b5a250d5a3a84e4a9b1e8f828b459119065fb) <<< 2048 ||| (0x9c3a700e847f22d3929fda3c1bdbd637d50944c4b0b96a1918b300975cda8f376069d7ec6101d938b2ea942fb86a416ff8ae6fe8bed05a860092643c4ec8ae8c52016406d670a82044c7e729912cd37aeb316ec3fff19e637989c011a608189b6d781daf229a85477bd36ea415874f195e296d5a647d1050fa823ae8023f65f <<< 1024 ||| 0x40b0a3a04070a77d09a58c22c1d3b3dad8313821aff7085fa984f2b92172e43c392a59948d9bff61b715476663deebfe942482323126ce844c6f1f41898fa72ff98ae7a563be9d84e4ad8ebdb5381899337a5a62ce9276ef2190f010634be50f1dea3ca8364f34a809b8b1584f1affc5947826c56c62751b7a5874471cb768a)))))) <<< 83968 ||| (((((((0x6b133f10460376435611fa5f2db8dfb68818468acd41cf7515e04b4032089785b91913ed8d0db55685838d399f1d832eb1d22b2cbc102a4d4d771688971b0f64dec1be930cb1a0c6967407be8188e33deba7f06909540bb67ae3ca2a0e33c8e240aaeccad7d627286cef9320b25b13b001fb3c0189c0342dc3ca337f28316e63 <<< 1024 ||| 0x2734319587adda6ba10d3fe4a52e18a591d9fabbb27a7f038f495738efc3fd10dc0487ead4d10e87ab6acfc6101037ab9e8a051153a08c75904149e6ff05423fa1153712416394b33ee10c4002c813311571f9c34970058c78437a51aa7fe818cde30fcbacb5f64cfbfc9e9bacd19985c4d1a7f626d9401c6eb1f7e4d881fb61) <<< 1024 ||| 0x1184c8730aada1ba15cb70454c0000519ceddc81c6fd65c9b969e586b2c9aeebac305b4a7538b1560afb2397f0afe1c4889c672077ef57ee90e031b74be83aec9dd5721f99a5af07230dc9da7f333a284863aa20729c00cee21613e5419855ecb57d44fd3e348cb964dc6d4c4d53fdfe06c05e1748e6404efa45cf7d36de8208) <<< 3072 ||| ((0xf54c70758006604de93b3d2f4d8fc281114c49bfef451f22b7a78706ac304af4174d316507aa2706c333aadec574fd6cec07e9ff6bc94ac3413a5876e62ee1b1f30c6085b07fd6785dccddba947eabe14dc50556c8d11639225a1672f0d320546e53f346abebc45665e11d950c76cdd3e88cd2978dc7547fa54809ed4e094b7f <<< 1024 ||| 0xf5249eda5aade059cc9e4cb0d4857ad360e345e4e10dd406b4fe9a259486f9b6ce3f6e9d2bc58542bcf28ec1573a6c6d0891708bdc0c42efaa1af57f0bc067628f1480b103c97a811106723a49df8bbdb7766afb83814e2665a3c380dd4482eb584a68531ef89740d0216db1203370910b28292a2c3a8f40a1d5ac32dec6ee93) <<< 1024 ||| 0xf0784b741c563f29ef5d53c0868ac3c3bc93db56ecaed93b93072994b5514f2647a2eca684779c54adf629067e6a7266c55818f3197460e063db7ae533b9f6caa2dcd7491b1d86c880eac04dcb26546d0e2478506d9209190f161ec97cda2d2e3f618c142c7b4c7dac15199fb9af35af78695cd3c32ff336ae4440de2ca3037)) <<< 5120 ||| (((0x77848d6b4bd0b8e7f4db62f24366665c1d2d3ce4c5392f497129718567b9dec05218b22814632cfb9cc1a036c550558fe1c19cd924d7385d7c8871c4a84075e69dccb8aaa08b36a6208644afc39e5f15e0f6180e71907a880c7824de11aacb920c79f2806b6f52504d1ea354add2ee4ba75d1cadf549ec33814a74ebdaddf68e <<< 1024 ||| 0x4f4f590dd77bb9253fde5ef353c056812a453f695216e540aa2d1f56f765a068b14364b3d8444c54612492610a9c995297c23ccf09a0f0ed377f1da5a0a9d2ea1a5d824a6966d286ae8b147c2e851d5e7d88617b8949fd313cf9059edd00f3ac51be44167b5c840f2a80c051731a012e000bd6adc182c3f8ec8dda6c47727cd4) <<< 1024 ||| 0x67e817d8de2570dc625daff320d5de54a92b3c757f0eff2ccbd61ed5faa4c3551d7afa8a35742fba25a45aed3d6390c759959379612a53ba73f31b40c78843020b62a74a19bf0003cc7373c3d8b8704c7361dbe56d984a0910ca67e7d2c1c0f5519fd6782f2d4961337007ce6638a0dae50664529a8d986c6c94a6241d5b2b2c) <<< 2048 ||| (0xebb09932c02a27b98eed931f71ebddb9646e61dec4e54ab45efcd8aa282332333ed66e6f3bf4895feb974c306f7d263e4724add0ef3a91433d96b3c8a74ae2139b892e7f6fb245ba2870d2749313400b319e9e4e5909a4aa87340faca749bb78abbf35bbb97139fd9d062b904b9a31cc16b7f1159c40670010592cc0ff8a0df7 <<< 1024 ||| 0xabadf3bd04a7027e91ca55cfb649ebe75aeedc066fa814ba44a8606526f37facf7ac2325e3b387ead21bf6fdae255788423209295e1fed1ff37c703023a53d6a8ec66cdaf624e3e35391db0a8c10aa2fd976232f42c8ef6c7ef76810ce120b31e4df05f77f1580fed14daf77c4c19b7d5523a4a0d4c1c9d185580579aa5541e4))) <<< 10240 ||| ((((0x5319405707e45db56999e0d3ce7b03c28f85f842fc193352b70ed6072e20b57c377a6c95020fbe9ec532e02439f56bb81118b465313af7f75d3c7b88603eaa5158b8800df026cf1d019d5b83723afb416d9d4266d1179cdb47c021b47e58f8a934f82671611566abbe1a44baace2ff1454bb4de379036d600b26de22eda9e633 <<< 1024 ||| 0xc12e027f13e458184ace4e028e69d4d1eebcc39a597695e7e89f26d95dd8637ffe1c3d1d03772e130b8771faa67f8d269c4d32cd910983b0ec93ff9569263114e85c6c6a06656920c9f79640a2b0def0182bdf3452ac9405443df926e282121af3d5def0d19da264b04f2ec76a67837480a23e4834af289a09cb3fcece0a97a6) <<< 1024 ||| 0x19f43656ece69e9fb6f38c8ada4421c211ca9c7410f1074bd7896f2674e93e0147984756a0068c77bc109b0ab769b57db4947a97e38d5aa2a5fe911200ec4dbd27f1df5ff28c406bde35ddb03c4a87fec05498b3fc719d015e3d8fd172114a06fa3cfec9c283c6f0fecd4cf5dd5b4cbbb839e2fd787a0ea08f8dbb494af25eb1) <<< 2048 ||| (0xd821229972155ce19042066b77e0c779d65d4716f1aed3ee42503429b38e75eed071e8e6fc3c4c7d7c2680c632c3ba0e6acbbf2f779b9a38c0a9a930ed76baa19bebcde245050ae16baf2d975dc0602b9cefe917bb2612972203b57671b83842cce72d57b588f890c7967a88dfe9096c970e4251e639082468c8890124ffdb9c <<< 1024 ||| 0xd5f6d56322e426783843862cb4f33522a8bc32cfdf19b7066ec92f269292f89e961f2a76bb792cdb390b7f2a8f8f749748d96f8999a23e20d5847cd0836b828b8be4d1e0f1968e280648596c452e130ea66642e1801a54bd80a22e6b23b605029de01282f002472a949482f6bf07bdafdeddbaf8dd582adeb54ffc2691724001)) <<< 5120 ||| (((0x5da8477fbba8d619b27880a6b3f885987b15c74b96e0be29a76fe5b00428b497a19f1f71089993383eb8b8c7543b1fa06e11aecb4f1c84211d173d78f50f97e4be488e3d6d313189041e6fa8459e9932749ab86114f241f3889130856940a8e652429c548518f9e30431ee9dccdf8775deb231009f95f3148f02cccb24ed42b2 <<< 1024 ||| 0x664eb9c961aad2fe91897c4bbfae8cb074c37e727f52896f8723668ec6aa2b8960ed3adf81451a933b30bef3e6bc71aae6ac3ac032667fd3fd982d051bd8e3da65ebda11dea66f5b660c423aa0027d8044bd175f7718022b1f78e38cd4fffd0eb4e63a3620a80e5822ade0156ae654b4db0886c0f6b97b96bebecbe9995a4ee2) <<< 1024 ||| 0x14d898f3c145f1d27aba8ffbb248bbb54dee209229d87d6034168bd773c67777d5e8b62ea50d833f8d0bace68760a711fbcea4955c8eddb9ec5faaf6a264bbd3fb398f2d446507b944d8fe75f17e58305d045cde5907a4a6126c061c4e40874200e9689a25171175da44d9da64bd8abe4b9c99b21d6767532ff4813da80fa512) <<< 2048 ||| (0x2f74beff834f6af40b301a47f0a984be368ebb60a2db6b86d6b37579c82b3276f9ef323be4985e3302cd7cc01fa922410e2b6fbaee7a1cc1534a736e080b653161aef0a614dd21b69b6765e485d2caf8208e9271986c9bcbd1be0b45b5e5f25f30ff2aa3a28a98dd31ec20aadbcaa351e32542a9f514ed202f815e4ddf19eaca <<< 1024 ||| 0x7f33639ef4ed3164f5853ec0b91363386fc257ab554b65df542bb57e48c551521d0aca9dda05559071195cceeae724f27a72c5ef1de27c5c3d345572502306aeecc0133a82cfe7ba5eda8c04774c8ff584baaecdfff5b0da2236f171529f3320d35bce720159e4e46f12357cb7385e4f1ae6598a8729ff66cee246816a2699ee)))) <<< 20480 ||| (((((0x281900612ffe4fcee420389a96ed61e91858babc0a87f4fc86d0fa552a23a0c6cc3dfb8ea2f28f0174dcff07e5175a9bb6d09116f48a6879e696f4413ac75eef459236bba32b02985076ca9ed87a39ef16fbb6b413fba994176b9b45eb5c5eab076c5662a4e3a6ccf902c8e5bf1f9f95999df33e5b0f68551e736c5f9680a2b9 <<< 1024 ||| 0xe50f41996f8be77bc7ce0b84693a26983322e934686b2be3f827e6d301cfe66f92b4d945c1a564ca5c3adeb0a434cff211da5546fb0ba18eb41f1884aa0939dd685701253b1c547cb75dc156ee1245746b02184e2fee006ea331cd57c1c2d55963b24d8446fd445a90e0f7544eb1599efab7f4da23f3611bad5822f812c43f87) <<< 1024 ||| 0x99268e6b8df534a968c9f9cc2ecf75e2044899293b78d5269cac237af91d21ac333fe0edf865ba96ab01c58334fe4995c6efb002a1d3901d4a925a9be38c5a8c57b5398d14e548d54d0da7a0f855ca79aa9f5cea2c5afc24fa29b5c50d59214196f12314c1492ff3d80d41a198060e16aa881de5b0257ea4108c587e0f008f68) <<< 2048 ||| (0xd1e8e0024ef667552a3d3fd0f8e27ab45a009f989d0134d79a65dc396e0dab7631a9714ab4070fe7c341d975ee43242bb9fa82beb80777c6e4a9e2d5693e6b68d0d10d8287372a150771b9df47d9622c90ab03fc966923649412c52a5c8832641fa9a1f45243825e1a05f0a47db94cd390e2a1dfa398aaf80525268bed55032c <<< 1024 ||| 0xa781359148e99748bcf84134ff4fa0a4efe9780ee9b52c6ac08588c2fd33c365bbcf45d564b00d56c20afe15bc76a282f2df3adc4284a8bee5e55c24de70d12054698fe0b0a901b0c5766f9a4ed639e06e51077b96a59f4893677b82bc508ad9612c4bcc7b037bc640189dce9ed8d3c33d0dc222384bd80ff9d7ab221a00b997)) <<< 5120 ||| (((0xe8cea76f4e13044e90dd09a3e5ab6c7ee5e41a8211234c20eb190e9cfffbfc94e304e0d5a65fcacde0e3c66d525de56f784f2710240abbfc73855d3fa26c3c2f7661a420f4bd736e114b63247332cea51f8e54df0afced022f3badc8f94d5d9d30cd6a988ebbec032ec5871cb6aa3e5632986777ab91f7b7f0caf8b7d0bf6efd <<< 1024 ||| 0x92c2942b44ad7904be80cf45451314f43ba2e6e6153ea6596b2b4b0a32509cbcab8fa0fff7fa27afdec18d354f67a1936d2ae841d4619d79c20ad2a0d171206d01becbea1d10397e72b886aa30c42e440110bec9a13507dfd9084a9963ae32d7298f7004168ce92fd39cf1d6c6c7b4daa75dba79f34308e732349917dcee7ac7) <<< 1024 ||| 0x745e97758ecf6f10e21d41acd7f8d922a575312e0ffb12f87cd9e421d6db29f751822a4cc21e9cc0240c7d891b52171201e03798857ef92294bf100830018ba06994cfddf3e059ff542cf1e66aecfffb5ee7480c2689f9721a19488e92b713cee888fc38fa6acc37e0c6261f7e8c896b9b9fd22d69b8a274af11fb40dfde5b05) <<< 2048 ||| (0xfb02de39b115802bcc0c26d5539ccbc67d016ecc837a54d4ff7ce9a491963c0bbae7aa0eb9605d05b631b65a2931b9c00aa689a9c072e141b2ff950463470d6affdcc8dc69dcb85e3b9005ff66a9dff40cd0eb42d03f89b5845119b2eab58dd4582bc52c5e555a1d88efe331b67ddc30284f992fbb5333654d26f251c38680e6 <<< 1024 ||| 0x30a8ae691484aac627d0e628d902343b2e12020f2f0c8e5b9a715b289057ee218ac32ef0ecca2a9fc8a19ce8dbc0a2ef859e69ec1659512fcf6ad8ad0911d7e6e8226021999a3d1362e8554167836ce0d99262d37f9a1fe4fda039a810fda8df2a94b5679c44f6e2196f13dde8f2dbb940c99893df00f2b3f1da6abba5fd6edb))) <<< 10240 ||| ((((0xdc8b7db3581c55384d3980348583cbde79f5ccb47d36a3626f8e19d1bf722863238511b2e10edc44b9f6ce9a1fcc6593308f40a5d1fccaa676fcdc73da4e592e71bc99db9c1c7db703069bd9508a3c2ba0ef1455b37b1a7beae068d8931227919eeaa988de6b3727aac99bf0de9a609e5fb045e6ce98796eeddcd2728e09e720 <<< 1024 ||| 0x47c47f37324f9dc462bc985164354086c126ab845ef94801bb3bac15e9650005875a01a1f9183ccd9d1fcdf4b7aae03b01812367e2df8808c3494157f674b8b385bca29165570ed8a523bd267bd783ece0ac746d4dc76e3cdc05b52dc5e589046a8d015c3926832bb5e4e740c03a9b829bb1b74dd65d076dc99a974646f012dc) <<< 1024 ||| 0x34bd8cc39c95a9f93d3be4a5a48d323e0022ba72cb6d320625e25dda4928e90d92bc825585f97f2de5d24a19648b100db30798191cd7620e1a48fa20a8db1ffee05254d9ed2219d8877164c63199a326aee8ad8771136d42cf9b38e9e200397345eaeaccece47e7736229b50a9c50802e72fef378cc83b39dec1dd3221fb482d) <<< 2048 ||| (0xc84a21f33951d91f87292cb64821e4e7a2b8554538d72e6bfece9a9fc074e2ae58a8c00185f22eb2e28891d2fc126c81d235d1584ba7e2b9ba8c72dad41499bebf316ce50169f684adc0becdbeb61a2623526ceac5b5c75f04c93c1a98ef598b599d5c1a69ac129965f8839d5e40e0ce7ad45c79f8643b30db58d98e673627cb <<< 1024 ||| 0xc18fe12e0c1996e4373df67809127370eefb8ce7282b89206e19c58f1068f170eb70bc12a497b7e67ac1e39c1844f028b861de526dba7222db4b527755071d55eebfd7334fed6646a121da067fd211359bd6ea5c07da7b01347eda1b0074e31eba267657a961fd47f1955227da5aeec14a2e576833d4ec164aa0dbe515e976d7)) <<< 5120 ||| (((0xa17dcf5719b40f9e4cba1a37c1201f7edd3fbe67667e9686126179bdd45e9271d8a9ce36422b51ed91160554ec97588e6493e05f07c99d8140dcd32d5a7b5cd040b66cd6c179a892423c55a265dccf5203cc4b8ea543c2271d20c05a70ef549beea8d32daf668bc677137b8ce3266bf7c321e5c275f8ab751b50d922dd1ba459 <<< 1024 ||| 0xe8bda57070758e5825ea4a5651440041ce5658a49861a390ac7aee6f10fb2bb014beb285d932186082c0733fd71525dd4bde5e6b1b634f9738559a8f3244205338aa41ab154a0c7920ecff3bb5ef06d81b5a5661919cef59ae3e43478b1ffe9557252da374f139ea49ec6edcc1ad9c233caf04d81b0992562e919262df1eaa5d) <<< 1024 ||| 0xf13c3f2e1b9bb3948b692fff68b9fb66bdb75014d1a91175a1d2d50eef63ea9a1f33fe7495d6d487aa5df984099cef96a7e6fc57aefa85d5e7a752ccd6304e04233d8632c221d517d14062c36dc7b07b97fac8442a68a931c4c802541b128ef6df6fd2ade13281dc4a564cdd1fb07675cb9e717102ae80a8067dd52315edf890) <<< 2048 ||| (0x7c6a79d7297683d24996883c1cdebddd226a83778b04f4cc2b4ad5406e991b0e7dc090a8f8ba226b83320c66ed1b7310e3366f9b79c25dc629a30469cb6200dfca71cedd23d924e9e3fe2d9ccd6dfdd0928c966fc4e1c8e33bcbd9d1b0d79a34af3ff77792340f82312481333e4df9dfa00bae18f4fa30333599d46900822646 <<< 1024 ||| 0x5b171c01e5a509a21e62b2b28db91fe845ded180ef1721ee8f6212170a79c583a7088eb600bb4bc444c5278c337471a18c2e961a165e13248c9c413026441c4e8efd87a09be1139e57fce96e8545e9b31d5829ca09a41775e7ea2dbb6ecc044e9d0d3263c0cc8e1775648db9bd9597a5a34ebb13cf44700d7834f1a45dc7b3db))))) <<< 41984 ||| ((((((0x3e243c039c741e1a8c5f9bf427742a2d132af2dc78b173607ef9b27fd0419594dd77ca9b80cdd65def508b295d99db2d08723f0c89cc931c8909b0cc0f93449634f88c01eb25dad808b705826f2ade036738c895ca9dc941fcce2a64817b00d07f82fa6835729b94ae64bf301ff3a697732e4584e43c2e7cc32d5a8c118a27f8 <<< 1024 ||| 0x9958e15411940470049f9721c86341f866f2dd768bda8157e0ce37f65223ed04b5719a154da5fa309dc28d6cd28ff2ee36cabe832646263f0e4b0be4af8b4252bb6023931ea6964ee9679531b975a2d6f23264092390aa88d3a184261ea924fd0cd8c350bcdf17bc0fdcf8725d332d294724a068c7b0071a37f5e3bfae3512ad) <<< 1024 ||| 0x4674d2fc847044fe3515574ea5449073fb91697f5735cade50aa147d1952b434655af4b0679c5a1860e29fc6342bd3726a1ea2694334af8acc4d0b1baa6e75ab30650cfe9adf5201436174742a6a420a8050d52e315db3ae498b66e419d6823b8304f1be3e76e938db3f086c63307d37fa040cec5459c0b2b814966d8b35f3df) <<< 3072 ||| ((0xdf2271cfe9449fe85173d96b519dec53fdff5d07d54f620ec6a5c3bf419212ed3fd15d3e15a9f2bea078cf2f2fa762ac651d2f89446ede86b178c19e6991df3760d01c789cf817cfb6cace2aa3be76f5d6384ed88cdce03b8b103b54370920be6d8426bc9de2315e2cf50de6a9a77fc37ae4b59096898064e327d6ef843496a5 <<< 1024 ||| 0x4ddea58de7e1755fb7248340fc22026ccfce0afcd59281f8f45c5d37b99a024bc83948e4da6463952d377a297529e69c110383eeebd7503b287c01296c4faedb1bc971e22587cbd17948e441f8bc9ab783f18929b625ab414d8c9f28fa72a45b60e1b64b6b7c53c781ed2ab5574ac2efda36f88776f1366362cd0223746c7c69) <<< 1024 ||| 0x35f0522bdd07bd517febcd558cb531f031851104fec05dc005ea812cc2349c67e48cb3fd155f6b959d52dc19ef0f19462b1c2182375cb57169cf0abf03b7ae9c836faa12b24212e8589ef843f54d5e07c9a40c4d34bddfc53cd3bff3eadc65d35a9409ecb6625849eba3db0357601645453de0a84122321b092ad6819757755b)) <<< 5120 ||| (((0xd0172927a80755f166cf86486972ea1141f9edd828b4c91aebe3da8b691e699a5d165cdd09e796424c99473fbeed2080443d6914adbc3b2cc092d6cb29f68360c95648ae302aa382623456d1c0f198399b430a435c063f2fe7d5f59470087814df3a0391c6649e3b15eb7637515aa09619239538ce2ffa3efa4b0da9415a3e79 <<< 1024 ||| 0xc0fc7b03bd32e854a4490fe3878ed9b64bb370359c572fda09db705931e89b6a34b08ee1141e66e60c59c953b6d8ed30ed1efa5dde5c98ab5bcaa510f93503b8dea956c5876631376bf042134df66d687d325d1a13ba02aa9049ec66744adf9228291d6ac8c673773d263e42e025953058909d5934503196e8ba58fa78d3f140) <<< 1024 ||| 0x3aea4d3a0ca3008a6e738de400fd7afed0a153a56a3253f0f265ea29ba763bac6c2b1be67fe3747a5552df7da7085e5b75ec56fe54a959c762604dea4b51276dfc50f159ff3788ebf14c6e7bc492287232a5c0c9fee670b70097eb12af72be11d91765a10b7928e1f70775d9b287d4a531bc86109d4d6688fc1e46d67157c951) <<< 2048 ||| (0x73ac4407b6d0934c53aae6bad46c77e824d308d91f8f694a81b033cceb9dbb995286f70ed8aa22e02d753efd8364d9ab77cce40618db43567d19b0834f2cf44ea8937722b07e0eb219c2c76c4758e2e74b35a4de8c6f72c8e57df677d7d0a562a6b90fd539b26abdf552f2346c68ef5d60cd0334eaa4a03c28f8575b587e6813 <<< 1024 ||| 0x98f27a0ec1198a4451561def19eb10094ab6682f0036c9f1ceb0f00d356a5662971f563e09c0d6f19e3d5ab4221aaf4dccd71578545949c4bb7253294ac943d838e49c8e795cb383dbe62d705994fbde87a9dd99f4bcf2d5966c0bebe3479c8c8c9b24e191378fdccaace0c0539f30ab76f51c3002e29e661d87f2b1df19fa1c))) <<< 10240 ||| ((((0x649273be3895dfdfc3fce61f9cacec86a0ec5663316c81ebaaa32f5cb560e5e36deb48e194712e431037ed48de02eaaf36873d4d64943dcbed6f11f42729a5ef1e593c957ad1f70045606ee30abb4ff957689ca5a6c7661e712d2ba573109877fb2a42429dc5fc6399377c99bc3aab3ba7d4884aa14a1a3560ca840bc403565d <<< 1024 ||| 0x856b280dd4c7a6060a1f675850e7c63e855f5e08adc6488093e32065b029d24f2accc52e985d612ce5b33d7c5144f7055efd883d439d694ce16f9fa440230511b0338f12a832606c5a1ca1a99cf77ee1c4992c3c960d96f633dcdfcb67d6db0f41f918f6d8883feeced3a684a35518c62faf2983d81f8a0065789033ec29bb8a) <<< 1024 ||| 0xd339906d67b8041d039c7cb0ed433d5ec02d33b09781438a9380918a1c93cb4127177c7e1df80476cc38507a96258f5a88e86b9030a644af83f5764fe11f4da7008f7f4abfa967cb0d71441f4c23c17ea513d99c457aec7382743dc70f5bb4621ec010017b9ce84b253a4fe4ae88b5255c8c1b1d230d8ea4bdb8804227100245) <<< 2048 ||| (0x644c94bbdadcdca461539dac64fab5bbc000fe44b1170b2fcb9837f70cdb9c3566e4b65d3020b4070df42318c6df14bf2c416f4bf29bd79294b12e7d6ca1487c36c05833050af8bfad61eda6c0c5e158937cf5e5f192b9e4db5ce6b0056d22dd333882bf926b95166cf5e89ee05952012e10ab33ddb5b4241941bbe54baefd9b <<< 1024 ||| 0xa36cd6cb2177b714a593822580cb4b5e486db1630f1ace543bc6a5d2a744ab9429ecd4e8d69c92f8518c8c930f3d7e7e4fbeffd60d5199f3b5f7789d07c506589061bc97f54a8f887633e2f21a9aa217d549bfae8b18a8568a9e2fda1733675cdb14b22b51eb466daac8a77379dcf3ccc8b45d4b3b5ee6358171bb8f2c9787d4)) <<< 5120 ||| (((0xc807d615575a1c13576f1ac76c0f6367fa52f4de5c163b7cd44ddd091219e9dc132f5041237949c534db30489a804366cf1fac86d2208d46853cd9a688656375aa322a2215ae972abc4b0f668430217b0d043c5f3613afbac578ed28597c2beb5cfd59d790a5c0a40a8a319ae8ab64fcd2c44b2997e2630f3507c42a01605dfa <<< 1024 ||| 0x8f2934e2e742839576935f5c7b97d488827b4855a3ae78039e8c12d130c574d6759d256cd794745bb9f9aa640a4cda9359faa5c0c3bbae4005838acbd8d94a4969379f17d73c8077a8d627a48ab2da7712d90d6c0da18852ed96872948b8946f6d0bece22cbb578e85c2f21beb85e7cbbd719879dc4090f29f5f9ec00782feba) <<< 1024 ||| 0x9ec0a4e57bf4d466fea1b2e26b81be2f5613e3a5889b58bdbb4d4348ecddde5fc0c8f53d5a358d05b0c5e95eeaf296de4a474f556c69481cf8001f855f8d9af5703a84b64afe8255dadbe3c3f8cf09d57e464d5c1341b1ceb559f7a23da8c86b9a8cd626497f52f3cdd1171cf167c7db59c3e3822cf31599086f92288264bb80) <<< 2048 ||| (0xbb144a717a49593d3c971c6a19a41509376b264d54b060ae3478c233f546031fb4777473ff301f6db5ef7f936f7e6bce5f38bed4d25d9836dfc278237efb02483b6b34d7467bb413f818c468ac792d4023286a4776b8ecfc5ddf42f2092698341fe16ce257f489d302dd966b5ff0293c86be9173ea22e522fbf7dc48f2efec47 <<< 1024 ||| 0x2149d3382869268b13efd68d73d213e650988f6e39b65b5d548a2e1d9437ebb664ed08c3058ae043090abe340ce81f850c48880042deed9f28930833ea42b92a273dca7b362fd9ea3fb2edcdf317f1db2fe61097b955a2686c1e6dd2f3c332bf9732bd5950fa6c2ad6ce48b4f4e31e2ea14f1bb326067a2771b9f9a52962390a)))) <<< 20480 ||| (((((0xe76dcb75cd69ce7ca234bcb84ad7a15c1be8ba22427472cf201f2dab2a84878faf409c9057a6991a6f0d0bed1d4e960f87e29b59b64c918a0a5a4bff0fa8204b2893f281b54d0c7a8bc5801676e6aaea80e668d3c66839457c023d3dafa6a730c8495f3e4cd91cb7e770963daf85359439b7d2369fe80783e9a01eea6a98136e <<< 1024 ||| 0x63c0d521905b90b1caf33bf58c908c000a12ee0e06362c3e7db39a8583321f53f53746c9daa20fb693409779788f7d55900771224a5a1653797e54471c7971324afd48ce5971bef200b825e0febf2087bcd36005684eda032a8a7cbeede0b1fbf14dea9eb312f62c3164b0b63d645bd07f78821f5d088ef4404c0065db7719e2) <<< 1024 ||| 0x11bdf9da6438765007be3bf584e9802cc91dc796e18e0ff409d8d8c3581b33b1e690223d16a1f0bcf2654e43414ddab3b83b4850fa1fe90b777d1d164802232f4a5d402048e54109123ef1463e5d777e4972424a90f6ced1ee85b427b7eda9dcdd5cc2f80628f955713acc22e6d560bb5a97b32f0ee7584e7b8fa6f0a91b21a5) <<< 2048 ||| (0xadec758383caca3bf1aaa0e65ccf9c6d2d15c92f83568c8fedc4ec894fcb41e747c2402dd69a57778332b19627b3f9df336b0cd1625b77cc6c873526bea3ab0d92391f034828d69693c9fb6f780aaa41ca3225e7b2231bf7ba59074f0769d1336306c2366258de7aaeba6d467746f91280265535ba47b2d9e74506b2c5f09b35 <<< 1024 ||| 0x82648da2aa3371abe2a705cff605175df2d3f73683157769477970ba0910af96d038fe7aaac91fc8f071445589891ef60e4347ff30ab642f2e8aa03ed0347ef3ec94e106ebdb333c2247ce85d487f1fa235a7694c48b63cd2c6b63ce75e9710e28aa175b25c1ad5d965621312424a98a0da56283c1e9299a776faa243dc405b4)) <<< 5120 ||| (((0x7ff81552b431d184744d9e1b785b82749632703045c6bf89c62e8e421164aedad66a7aa100e035a5a5c016cdf233f01ec7b17204c0f8021a26e6169d6905588dc34620a29194ecc204244603171ba16b0f05ca797efd69d330f1c4ec92d71335d5db42b73cadd2997bbcb8182208e3fdd7113808a871ea40187bfa71b2b01365 <<< 1024 ||| 0x68795f9ef617f52d8dddd72eac48fd508d30191ab671f951a9fe307abcec6aba338753e70c0dc91fd9935ffbbcd6e2daf0a18c47c2f57ca3de041b3c7447da822a5c87af5d9f9ca7cdb43cc0fe683a8b0d5dc9ad15d920719666aa9f39e755adfb031d57210162bf8cc29a543cb72e0b9b59cd1c14d1dd5cf1f26792bc5dd967) <<< 1024 ||| 0x52dea17e048e92ede0cfc72afe1211261974dd5a6ac39ce51e8dc849c61d48ff53d017ab5ef1ff7f2f97aa3652b0af513715a9ec2b1c8b3eee1a346dd67d8bc5a475da99629d1a5a4dd1dfb46aaf0566335b025ef7beab6b094559392a82b3f5b30d9483ecb9b35347aeeac1c114bd858a5152eaa00624034589cdbd87cfbebe) <<< 2048 ||| (0x8ad6dfb91f36e4aa4f16b18495f9a8e8a7da59e9c3ed4398d48f35a25b08bed52e2eb75708e559e6af9bf98ee1859f4a19ea3b50cc93dad0c7984c160371c946cff7db5ddb309b03025ebff11ab27d4baf3eb58b4afb9e7630766030f0cd0286d68a70687ea1334cec6e79099778a5f517ad200770bb4fb9e98b7f2baeeefa27 <<< 1024 ||| 0xd632e80d5c6f260fc53473cf9c1e875930f3c32262100bb69593de408786fb6bcb4f4228038d0e5fc6057785b5b9f6f53af1342f778b68554d056091ef4ddc53e9ac6afa155cace8209e841301ed40f2794b48ccdd52a8cce86d7ac8873c6df425222b889a3d7b4a19a5b1161d3d40a39806e9a68c4431bf8c5d8c3249a41ba2))) <<< 10240 ||| ((((0x67e6050b20c7237a02b276b834a9366eaec3b4277f717bceee3f355539e39b9f6f351c712af5cd487e3c56280e8c32c693e4f0b5173fd10ec4b9eba2da871bfbbdfae7febba1a333d5d04e1faef7dca049c1a8d23c6f9b30c12d6a6126056be307d62243afa37bc2e4aee47b01059488386d5e82eae3a09625d1a50bd37bb41b <<< 1024 ||| 0xe65ca24442b72fc162cda738ed18886b4cd12c55cbc0f5bd526075e489d684984c4043877142a73ca23ad2e53c638d2884cf063ec0cc4cd220ce952d19b56ef9511f6a6f3df068afee829a40f21810831deb237249649f5a5bb4319b202dbd329f1fdcc36d8e8fd2fa5de6efae9b9e52103c44c9ec7a6f1a6870e23b453d7a0d) <<< 1024 ||| 0x213e73fb162a465016f47eb1b8112a11a0ac0fd7524268a212cccf7af5f795f9969fa06d25272a401c4bb34dfdff09881678b82f39df62be655223eff45e9e1e30523b9413fa400c6f71afe7e9a7b9beb58b3fc91844b084c1fd1860798836d69f01172075379a783ca8c9e6313742b76186cef2be2b41b7d133771bee2cc785) <<< 2048 ||| (0x9847f96575135eb7e922ae83583e309f42b65c02556197b638ba0586c22f35691bd920596ef47c2a5617ad3d2b4646a4a4ea640c6b561c0f2706a93a552b4b1934f762271b8d2182f834f974c86c9b472bf9df78891241c427e1efb8827c7c07c5bf201565b5153a210aa1f8bddc15b1e247feee4cc6cd3a32320830effbfcbf <<< 1024 ||| 0x5feeb6c5dfefa7a0bf34a303a6f1d014eafd8360e67cdd2969e3ffe349c6027b2db486f9a857dc0b269e7ba1e30c861f7c949c505e100736c7183d302f6fc348d1d67e0aaee8e8f2e00bbba147c97c064f9b5942a53becf59275e7b3172bbc4b52c83e6a4a4d51172872112d0ff05014934ad55550d7812c3f90184efbd63db5)) <<< 5120 ||| (((0x5362588d794747d02908a53f64fc816bdaa3d2b2b0a35ab2dc898cd1f1c06f21da46f8481beab1dc48ec78e0175142669aeed775959130e52e697e9d28197ca18dc305703d49785ea8abf37ef8c57dfb1d0b320e27bc83ff3cf6f5b484b656d61c6102c0d0f60937450d5087e7a2d7decb8c475461dabc8e7831a208209e9221 <<< 1024 ||| 0x55d7f5cd8c56615e85e01d857c45c2d0279fd53c3e0b983dadf138f4f2b81b33e7fb49bc3f47d903bed1b1e1dcd09aab4020677a214695b14221f399d43fab8eefa6d082693fbd57df1788bbbb75e4393c4951aea55fdea1aa19a3a63251185131baa07d05ed105dcb361c0f9bbd48edc4fdd4d1603d4e61785c35b63d5ace3b) <<< 1024 ||| 0xcac1bad3c74ffb3b9ad82a85c808db74cedee13c12fb86354389a9eddbea0ad64193b54c27ae9ba60500acdc697e39d393e290bce9d7c381a797bbd6975c624e5bed7f34917c658508975f36f2cf4d85dc64cba8682dcca8b6a5851edf31676f6b37ace2688b1473c6e3c4871ed4fe2afea4ab5554ba936fec581f5288f9fb3c) <<< 2048 ||| (0x44937818af7914ac67f192629ec1dd37d50545ba71654144845bef1509e5e35cd84f8ee281c3ba5b1a662a890dde4b1df96daed1f6e343b3616fbb8a8694c9f12c663b39f6b8f784dbc3ece4404ac2f1b5bd9c879a6e43653ff6bf230e9bcd5f66acf5688c5bef4d3e87a6ab68da0d7fa6f086f11ccb905b4281b2e44b4f2dc3 <<< 1024 ||| 0xd584830b5871c67dffedb108f6b6d49043ee0717913214bdaff5e81dbed779012bea6d1537c7d7ac1ea8b36892f7f88cc5663f412340f717b341d8c2d83a759338085e3adc5ac33a71bf4b92860fe3b9b18d615c13f0eea810bcd915d535371f4e6b5049bab53caaa97346469e45dc152599481096553ce20e9831c1993763df)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f2004917 := bigFactor 2004917 v2004917 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Finset Binary
def qRatio (p : ℕ) (s : ℤ) : ℤ × ℤ :=
  let d := ((p:ℤ)-1)*(p-s)
  (d-s,d)
def mulPair (u v : ℤ × ℤ) : ℤ × ℤ := (u.1*v.1,u.2*v.2)
def qTree (g : ℕ → ℤ × ℤ) : ℕ → ℕ → ℤ × ℤ
 | 0,a => g a
 | e+1,a => mulPair (qTree g e a) (qTree g e (a+2^e))
def Good (u : ℤ × ℤ) (x : ℝ) := 0 < u.2 ∧ (u.1:ℝ) = x*u.2

theorem good_mul {u v x y} (hu : Good u x) (hv : Good v y) :
    Good (mulPair u v) (x*y) := by
  refine ⟨mul_pos hu.1 hv.1,?_⟩
  simp only [mulPair,Int.cast_mul,hu.2,hv.2]
  ring

theorem good_tree (g : ℕ → ℤ × ℤ) (f : ℕ → ℝ) (e a : ℕ)
    (hf : ∀j<2^e, Good (g (a+j)) (f (a+j))) :
    Good (qTree g e a) (∏ j ∈ range (2^e), f (a+j)) := by
  induction e generalizing a with
  | zero => simpa [qTree] using hf 0 (by decide)
  | succ e ih =>
    rw [qTree,show 2^(e+1) = 2^e+2^e by ring,prod_range_add]
    simp only [← Nat.add_assoc]
    apply good_mul
    · exact ih _ fun j hj => hf j (by rw [pow_succ];omega)
    · exact ih _ fun j hj => by simpa [Nat.add_assoc] using hf (2^e+j) (by rw [pow_succ];omega)

def crop (u : Masks) (n : ℕ) : Masks := ⟨u.negBit &&& low n,u.zeroBit &&& low n⟩
theorem crop_read (u : Masks) {j n : ℕ} (h : j<n) : (crop u n).read j=u.read j := by
  simp [crop,Masks.read,sign,low,Nat.one_shiftLeft,Nat.testBit_and,h]

def qTable (pr : ℕ) (m : Masks) (e : ℕ) :=
  qTree (fun p => if pr.testBit p then qRatio p (m.read p) else (1,1)) e 0

theorem qTable_good {pr e P k : ℕ} (hsize : P+1≤2^e) (xs : List Factor)
    (hx : factorMod xs = discr k)
    (hp : ∀ j<2^e, pr.testBit j = decide (j≤P ∧ j.Prime)) :
    Good (qTable pr (crop (maskOf P xs) (P+1)) e) (qProd k P) := by
  let f (j : ℕ) : ℝ := if j≤P then selected k j else 1
  have hg (p : ℕ) (hb : p<2^e) :
      Good (if pr.testBit p then qRatio p ((crop (maskOf P xs) (P+1)).read p) else (1,1)) (f p) := by
    rw [hp p hb]
    by_cases h : p≤P ∧ p.Prime
    · simp only [h,decide_true,if_true]
      have hu := crop_read (maskOf P xs) (Nat.lt_succ_of_le h.1)
      rw [maskOf_spec h.1,hx] at hu
      let s := (crop (maskOf P xs) (P+1)).read p
      have hs : (s:ℝ) = symbol k p := by exact congrArg (Int.cast (R:=ℝ)) hu
      have hx1 : s ≤ 1 := by
        have hb' := (le_abs_self (symbol k p)).trans (symbol_abs k p)
        rw [← hs] at hb';exact_mod_cast hb'
      have hge := h.2.two_le
      have hd : 0 < ((p:ℤ)-1)*(p-s) := mul_pos (by omega) (by omega)
      refine ⟨hd,?_⟩
      change ((((p:ℤ)-1)*(p-s)-s:ℤ):ℝ) = f p * (((p:ℤ)-1)*(p-s):ℤ)
      simp only [f,if_pos h.1,selected,if_pos h.2,corr,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one,← hs]
      have hz : (((p:ℝ)-1)*(p-(s:ℝ))) ≠ 0 := by exact_mod_cast hd.ne'
      have mid (d x : ℝ) (hd : d≠0) : d-x=(1-x/d)*d := by rw [sub_mul,one_mul,div_mul_cancel₀ _ hd]
      exact mid _ _ hz
    · simp only [h,decide_false,Bool.false_eq_true,if_false]
      have h1 : f p = 1 := by by_cases hh : p≤P <;> simp_all [f,selected]
      simp [Good,h1]
  have htree := good_tree (fun p => if pr.testBit p then qRatio p ((crop (maskOf P xs) (P+1)).read p) else (1,1)) f e 0
    (fun j hj => by simpa using hg j hj)
  have hprod : (∏ j ∈ range (2^e), f j) = qProd k P := by
    rw [show 2^e = (P+1)+(2^e-(P+1)) by omega,prod_range_add,qProd_selected]
    have ht : (∏ j ∈ range (2^e-(P+1)), f (P+1+j))=1 :=
      prod_eq_one fun j hj => by simp [f,show ¬ P+1+j≤P by omega]
    rw [ht,mul_one]
    exact prod_congr rfl fun j hj => if_pos (Nat.le_of_lt_succ (mem_range.mp hj))
  simpa only [qTable,Nat.zero_add,hprod] using htree

theorem qbounds {u : ℤ × ℤ} {x : ℝ} (h : Good u x) (l r : ℤ)
    (hl : l*u.2 ≤ scale*u.1) (hr : scale*u.1≤r*u.2) :
    (l:ℝ)/scale ≤ x ∧ x ≤ (r:ℝ)/scale := by
  have hpos : (0:ℝ)<u.2 := by exact_mod_cast h.1
  have hl' : (l:ℝ)*u.2 ≤ (scale:ℝ)*u.1 := by exact_mod_cast hl
  have hr' : (scale:ℝ)*u.1 ≤ (r:ℝ)*u.2 := by exact_mod_cast hr
  rw [h.2,← mul_assoc] at hl' hr'
  rw [div_le_iff₀ scale_pos,le_div_iff₀ scale_pos,mul_comm x]
  exact ⟨le_of_mul_le_mul_right hl' hpos,le_of_mul_le_mul_right hr' hpos⟩
end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Binary
def sparse (f : ℕ → ℤ × ℤ) : ℕ → ℕ → ℕ → ℤ × ℤ
 | 0,a,v => if v.testBit 0 then f a else (1,1)
 | e+1,a,v => if v=0 then (1,1) else
   let w := 2^e
   mulPair (sparse f e a (v &&& low w)) (sparse f e (a+w) (v>>>w))

theorem tree_one (e a : ℕ) (g : ℕ → ℤ × ℤ) (h : ∀j<2^e, g (a+j)=(1,1)) :
    qTree g e a=(1,1) := by
  induction e generalizing a with
  | zero => simpa [qTree] using h 0 (by decide)
  | succ e ih =>
    have hl := ih a (fun j hj => h j (by rw [pow_succ];omega))
    have hr := ih (a+2^e) (fun j hj => by simpa [Nat.add_assoc] using h (2^e+j) (by rw [pow_succ];omega))
    rw [qTree,hl,hr];decide

theorem sparse_eq (f g : ℕ → ℤ × ℤ) (e a v : ℕ)
    (h : ∀j<2^e, g (a+j) = if v.testBit j then f (a+j) else (1,1)) :
    sparse f e a v = qTree g e a := by
  induction e generalizing a v with
  | zero => simpa [sparse,qTree] using (h 0 (by decide)).symm
  | succ e ih =>
    by_cases hz : v=0
    · subst v;rw [sparse,if_pos rfl]
      exact (tree_one _ _ _ fun j hj => by simpa using h j hj).symm
    · rw [sparse,if_neg hz,qTree]
      dsimp only
      apply congrArg₂ mulPair
      · exact ih _ _ fun j hj => by simpa [low,Nat.one_shiftLeft,Nat.testBit_and,hj] using h j (by rw [pow_succ];omega)
      · exact ih _ _ fun j hj => by simpa [Nat.add_assoc] using h (2^e+j) (by rw [pow_succ];omega)

def qFast (pr : ℕ) (m : Masks) (e : ℕ) := sparse (fun p => qRatio p (m.read p)) e 0 pr
theorem qFast_eq (pr : ℕ) (m : Masks) (e : ℕ) : qFast pr m e = qTable pr m e :=
  sparse_eq _ _ _ _ _ fun j _ => by simp
end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Binary
def cross (d : ℕ) := (tile d 1 20000) ^^^ (1 <<< d)
def bad : ℕ → ℕ
 | 0 => 0
 | i+1 => bad i ||| cross (i+2)
def sieve20 : ℕ := let u := low 20001 ^^^ 3; u &&& (u ^^^ bad 140)
theorem cross_bit {j d : ℕ} (hd : 2≤d) (hj : j≤20000) :
    (cross d).testBit j = decide (d ∣ j ∧ d≠j) := by
  have hlow : 1<2^d := Nat.one_lt_two_pow (by omega)
  rw [cross,Nat.testBit_xor,tile_bit (by omega) hlow hj,Nat.one_shiftLeft,Nat.testBit_two_pow]
  by_cases h : d∣j
  · have hm : j%d=0 := Nat.mod_eq_zero_of_dvd h
    by_cases he : d=j <;> simp_all [eq_comm]
  · have hm : j%d≠0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
    have hjd : j≠d := by rintro rfl;exact h (dvd_refl _)
    have ht : (1:ℕ).testBit (j%d) = false :=
      Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hm)
    simp [h,ht,hjd,Ne.symm hjd]

theorem bad_bit {j : ℕ} (hj : j≤20000) (n : ℕ) :
    (bad n).testBit j = true ↔ ∃ d, 2≤d ∧ d≤n+1 ∧ d∣j ∧ d≠j := by
  induction n with
  | zero => simp [bad];omega
  | succ n ih =>
    rw [bad,Nat.testBit_or,Bool.or_eq_true,ih,cross_bit (by omega) hj,decide_eq_true_eq]
    constructor
    · rintro (⟨d,h1,h2,h3,h4⟩|⟨h3,h4⟩)
      · exact ⟨d,h1,by omega,h3,h4⟩
      · exact ⟨n+2,by omega,by omega,h3,h4⟩
    · rintro ⟨d,h1,h2,h3,h4⟩
      by_cases ht : d≤n+1
      · exact Or.inl ⟨d,h1,ht,h3,h4⟩
      · have hd : d=n+2 := by omega
        subst d;exact Or.inr ⟨h3,h4⟩

theorem sieve20_ok (j : ℕ) (_ : j<2^15) :
    sieve20.testBit j = decide (j≤20000 ∧ j.Prime) := by
  have ht : (3:ℕ).testBit j = decide (j<2) := by
    exact Nat.testBit_two_pow_sub_one 2 j
  simp only [sieve20,Nat.testBit_and,Nat.testBit_xor,low,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,ht]
  by_cases hj : j≤20000
  · have hh : j<20001 := by omega
    by_cases h2 : 2≤j
    · have eq : (bad 140).testBit j = !decide j.Prime := by
        apply Bool.eq_iff_iff.mpr
        rw [bad_bit hj]
        simp only [Bool.not_eq_true',decide_eq_false_iff_not]
        constructor
        · rintro ⟨d,hd,_,hdj,hne⟩ hp
          rcases (Nat.dvd_prime hp).mp hdj with he|he <;> omega
        · intro hp
          have ha := Nat.minFac_sq_le_self (by omega : 0<j) hp
          have hd : j.minFac ≤ 141 := by nlinarith
          exact ⟨j.minFac,(Nat.minFac_prime (by omega)).two_le,hd,Nat.minFac_dvd _,fun he =>
            hp (he ▸ Nat.minFac_prime (show j≠1 by omega))⟩
      simp [hj,hh,show ¬ j<2 by omega,eq]
    · interval_cases j <;> decide +kernel
  · simp [hj,show ¬j<20001 by omega,show ¬j<2 by omega]
end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open Binary
structure Row where
  k : ℕ
  D : ℕ
  T : ℕ
  g : ℕ
  xs : List Factor
  factors : factorMod xs=discr k
  period : D=discr k

def Row.chunk (r : Row) (a n e : ℕ) :=
  let m := maskOf r.D r.xs
  walk r.D r.T r.g e a n ((cleanedNeg m >>> a) &&& low n) ((m.zeroBit >>> a) &&& low n)
def Row.Read (r : Row) (a n : ℕ) (b : Chunk) := CanRead (symbol r.k) r.D r.T a n b
theorem Row.check (r : Row) {a n : ℕ} {b : Chunk} (e : ℕ)
    (hh : r.chunk a n e=b) (ha : 0<a := by decide) (hn : n≤2^e := by decide) (hd : a+n≤r.D+1 := by decide) : r.Read a n b := by
  rw [← hh]
  exact read_walk _ _ _ _ (symbol_abs _) _ _ _ _ _ ha hn (agree_mask _ r.factors hd)
theorem Row.glue (r : Row) {a n t : ℕ} {b c : Chunk} (l : r.Read a n b)
    (h : r.Read (a+n) t c) : r.Read a (n+t) (b.join c t) := read_join l h
end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open OMA.S_oeis_a394750 Binary

theorem checked_record {k D T P E pr : ℕ} (xs : List Factor) (hk : Odd k)
    (he : factorMod xs = discr k) (hd : D=discr k)
    {c0 c1 bL bU : ℤ} (hb : CanRead (symbol k) D T 1 D ⟨0,0,c0,c1,bL,bU⟩)
    (hP : 2≤P) (hsize : P+1≤2^E)
    (hp : ∀ j<2^E, pr.testBit j = decide (j≤P ∧ j.Prime))
    (qL qU : ℤ)
    (hq : let u := qFast pr (crop (maskOf P xs) (P+1)) E
          qL*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ qU*u.2)
    {l u x y : ℝ} (hl : 0<l)
    (har : l ≤ (bL:ℝ)/scale - c1/((((T*D:ℕ):ℝ)+1)*(((T*D:ℕ):ℝ)+2)) ∧
           (bU:ℝ)/scale + c1/((((T*D:ℕ):ℝ)+1)*(((T*D:ℕ):ℝ)+2)) ≤ u)
    (hlo : x ≤ ((qL:ℝ)/scale)*((P:ℝ)-1)/P/u)
    (hhi : ((qU:ℝ)/scale)*(P:ℝ)/((P:ℝ)-1)/l ≤ y) :
    x ≤ hardyLittlewoodConst k ∧ hardyLittlewoodConst k ≤ y := by
  have hb' := hb
  rw [hd] at hb'
  have hh := lbox hk hb' rfl rfl
  rw [← hd] at hh
  have hL := (har.1.trans hh.1)
  have hU := hh.2.trans har.2
  dsimp only at hq
  rw [qFast_eq] at hq
  have hQ := qbounds (qTable_good hsize xs he hp) qL qU hq.1 hq.2
  have hz := original_interval k P hk hP hl ⟨hL,hU⟩ hQ
  exact ⟨hlo.trans hz.1,hz.2.trans hhi⟩
end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
def prime20 : ℕ := (((((0x228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a082 <<< 1024 ||| 0x820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a2000802002000022080882) <<< 1024 ||| 0x800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00) <<< 2048 ||| (0x20228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a000280080088000000208202080002008000002082200000288002082208000000 <<< 1024 ||| 0x20020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a0020080802000800080022000020820080880080020020080822002)) <<< 5120 ||| (((0x8020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820 <<< 1024 ||| 0x8a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a088002) <<< 1024 ||| 0x20020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a2000000880020800002002) <<< 2048 ||| (0x220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200 <<< 1024 ||| 0x220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a002000288082088))) <<< 10240 ||| ((((0x8008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a2000020002800820 <<< 1024 ||| 0x208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000) <<< 1024 ||| 0x800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a000280200280200080000002088202008288002080200) <<< 2048 ||| (0x808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a0000020080080 <<< 1024 ||| 0x8028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000)) <<< 5120 ||| (((0x820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a200082280008008 <<< 1024 ||| 0x28008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a2800002022020800882002880000020002802000020880) <<< 1024 ||| 0x820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020) <<< 2048 ||| (0x8028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a008280 <<< 1024 ||| 0x28220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac))))
theorem prime20_ok (j : ℕ) (hj : j<2^15) :
    prime20.testBit j = decide (j≤20000 ∧ j.Prime) := by
  have hn : sieve20 = prime20 := by decide +kernel
  rw [← hn];exact sieve20_ok j hj
end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open OMA.S_oeis_a394750
def xs1 : List Factor := [f5]
def r1 : Row := ⟨1,5,6,128,xs1,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan1 : r1.Read 1 5 ⟨0,0,2,4,121024931591486,121024931591576⟩ := by
  have h0 : r1.Read 1 5 ⟨0,0,2,4,121024931591486,121024931591576⟩ := r1.check 3 (by decide +kernel)
  exact h0
theorem prod1 :
    let u := qFast prime20 (crop (maskOf 20000 xs1) 20001) 15
    429669494417341*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 429669494419603*u.2 := by decide +kernel
theorem interval1 : (3517094:ℝ)/1000000 ≤ hardyLittlewoodConst 1 ∧ hardyLittlewoodConst 1 ≤ (3584045:ℝ)/1000000 := by
  apply checked_record (k:=1) (D:=5) (T:=6) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(119889951846684:ℝ)/scale) (u:=(122159911336378:ℝ)/scale)
    xs1 ⟨0, rfl⟩ rfl rfl scan1 (by decide) (by decide) prime20_ok
    429669494417341 429669494419603 prod1
  all_goals norm_num [scale]
def xs43 : List Factor := [f173]
def r43 : Row := ⟨43,173,4,128,xs43,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan43 : r43.Read 1 173 ⟨0,0,26,1150,109986350061233,109986350063309⟩ := by
  have h0 : r43.Read 1 173 ⟨0,0,26,1150,109986350061233,109986350063309⟩ := r43.check 8 (by decide +kernel)
  exact h0
theorem prod43 :
    let u := qFast prime20 (crop (maskOf 20000 xs43) 20001) 15
    449537584873056*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 449537584875318*u.2 := by decide +kernel
theorem interval43 : (4062150:ℝ)/1000000 ≤ hardyLittlewoodConst 43 ∧ hardyLittlewoodConst 43 ≤ (4112584:ℝ)/1000000 := by
  apply checked_record (k:=43) (D:=173) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(109313303782851:ℝ)/scale) (u:=(110659396341691:ℝ)/scale)
    xs43 ⟨21, rfl⟩ rfl rfl scan43 (by decide) (by decide) prime20_ok
    449537584873056 449537584875318 prod43
  all_goals norm_num [scale]
def xs73 : List Factor := [f293]
def r73 : Row := ⟨73,293,4,128,xs73,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan73 : r73.Read 1 293 ⟨0,0,32,1676,93256638761888,93257789009484⟩ := by
  have h0 : r73.Read 1 293 ⟨0,0,32,1676,93256638761888,93257789009484⟩ := r73.check 9 (by decide +kernel)
  exact h0
theorem prod73 :
    let u := qFast prime20 (crop (maskOf 20000 xs73) 20001) 15
    455020429420671*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 455020429422932*u.2 := by decide +kernel
theorem interval73 : (4861067:ℝ)/1000000 ≤ hardyLittlewoodConst 73 ∧ hardyLittlewoodConst 73 ≤ (4897463:ℝ)/1000000 := by
  apply checked_record (k:=73) (D:=293) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(92914070048047:ℝ)/scale) (u:=(93600357723325:ℝ)/scale)
    xs73 ⟨36, rfl⟩ rfl rfl scan73 (by decide) (by decide) prime20_ok
    455020429420671 455020429422932 prod73
  all_goals norm_num [scale]
def xs109 : List Factor := [f19,f23]
def r109 : Row := ⟨109,437,4,128,xs109,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan109 : r109.Read 1 437 ⟨0,0,24,2091,81896752378290,81899862187502⟩ := by
  have h0 : r109.Read 1 437 ⟨0,0,24,2091,81896752378290,81899862187502⟩ := r109.check 9 (by decide +kernel)
  exact h0
theorem prod109 :
    let u := qFast prime20 (crop (maskOf 20000 xs109) 20001) 15
    457705019582956*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 457705019585217*u.2 := by decide +kernel
theorem interval109 : (5575223:ℝ)/1000000 ≤ hardyLittlewoodConst 109 ∧ hardyLittlewoodConst 109 ≤ (5602240:ℝ)/1000000 := by
  apply checked_record (k:=109) (D:=437) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(81704458275112:ℝ)/scale) (u:=(82092156290680:ℝ)/scale)
    xs109 ⟨54, rfl⟩ rfl rfl scan109 (by decide) (by decide) prime20_ok
    457705019582956 457705019585217 prod109
  all_goals norm_num [scale]
def xs283 : List Factor := [f11,f103]
def r283 : Row := ⟨283,1133,4,128,xs283,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan283 : r283.Read 1 1133 ⟨0,0,48,12062,77159950748381,77173754135129⟩ := by
  have h0 : r283.Read 1 512 ⟨-2,3363,45,6118,77373660771246,77376934263180⟩ := r283.check 9 (by decide +kernel)
  have h1 : r283.Read 513 512 ⟨0,-2473,46,7675,-1365989455987,-1358185925099⟩ := r283.check 9 (by decide +kernel)
  have h2 : r283.Read 1025 109 ⟨2,352,24,568,1152279433122,1155005797048⟩ := r283.check 10 (by decide +kernel)
  exact (r283.glue (r283.glue h0 h1) h2)
theorem prod283 :
    let u := qFast prime20 (crop (maskOf 20000 xs283) 20001) 15
    455426361685473*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 455426361687734*u.2 := by decide +kernel
theorem interval283 : (5888412:ℝ)/1000000 ≤ hardyLittlewoodConst 283 ∧ hardyLittlewoodConst 283 ≤ (5915327:ℝ)/1000000 := by
  apply checked_record (k:=283) (D:=1133) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(76994757656760:ℝ)/scale) (u:=(77338947226750:ℝ)/scale)
    xs283 ⟨141, rfl⟩ rfl rfl scan283 (by decide) (by decide) prime20_ok
    455426361685473 455426361687734 prod283
  all_goals norm_num [scale]
def xs619 : List Factor := [f2477]
def r619 : Row := ⟨619,2477,12,512,xs619,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan619 : r619.Read 1 2477 ⟨0,0,52,25485,73208165625773,73208602948925⟩ := by
  have h0 : r619.Read 1 256 ⟨-2,-394,28,1440,64541022118929,64541022128145⟩ := r619.check 8 (by decide +kernel)
  have h1 : r619.Read 257 256 ⟨20,1216,42,3162,19330452354714,19330452363930⟩ := r619.check 8 (by decide +kernel)
  have h2 : r619.Read 513 256 ⟨2,538,22,1040,1774336334040,1774336343256⟩ := r619.check 8 (by decide +kernel)
  have h3 : r619.Read 769 256 ⟨-20,314,32,2534,-11006278819817,-11006278810601⟩ := r619.check 8 (by decide +kernel)
  have h4 : r619.Read 1025 512 ⟨-20,-978,32,3157,-9180102086062,-9179945319034⟩ := r619.check 9 (by decide +kernel)
  have h5 : r619.Read 1537 512 ⟨18,340,30,3377,6980621840576,6980679544894⟩ := r619.check 9 (by decide +kernel)
  have h6 : r619.Read 2049 429 ⟨2,846,30,2144,768113883393,768336698335⟩ := r619.check 11 (by decide +kernel)
  exact (r619.glue (r619.glue (r619.glue (r619.glue h0 h1) (r619.glue h2 h3)) (r619.glue h4 h5)) h6)
theorem prod619 :
    let u := qFast prime20 (crop (maskOf 20000 xs619) 20001) 15
    456434472109876*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 456434472112138*u.2 := by decide +kernel
theorem interval619 : (6233707:ℝ)/1000000 ≤ hardyLittlewoodConst 619 ∧ hardyLittlewoodConst 619 ≤ (6235752:ℝ)/1000000 := by
  apply checked_record (k:=619) (D:=2477) (T:=12) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(73200047307135:ℝ)/scale) (u:=(73216721267563:ℝ)/scale)
    xs619 ⟨309, rfl⟩ rfl rfl scan619 (by decide) (by decide) prime20_ok
    456434472109876 456434472112138 prod619
  all_goals norm_num [scale]
def xs2293 : List Factor := [f9173]
def r2293 : Row := ⟨2293,9173,12,512,xs2293,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan2293 : r2293.Read 1 9173 ⟨0,0,174,303966,73307710401540,73309263028438⟩ := by
  have h0 : r2293.Read 1 256 ⟨-6,-956,32,1980,66576308410649,66576308419865⟩ := r2293.check 8 (by decide +kernel)
  have h1 : r2293.Read 257 256 ⟨2,218,30,2200,1717613663865,1717613673081⟩ := r2293.check 8 (by decide +kernel)
  have h2 : r2293.Read 513 256 ⟨4,-236,26,1090,1723278799214,1723278808430⟩ := r2293.check 8 (by decide +kernel)
  have h3 : r2293.Read 769 256 ⟨-6,146,34,2798,-2053180212904,-2053180203688⟩ := r2293.check 8 (by decide +kernel)
  have h4 : r2293.Read 1025 512 ⟨8,6460,40,7849,3199141794652,3199291246878⟩ := r2293.check 9 (by decide +kernel)
  have h5 : r2293.Read 1537 512 ⟨38,7046,60,8593,8927747800436,8927800279798⟩ := r2293.check 9 (by decide +kernel)
  have h6 : r2293.Read 2049 1024 ⟨18,1268,46,6838,3124043967061,3124384124515⟩ := r2293.check 10 (by decide +kernel)
  have h7 : r2293.Read 3073 1024 ⟨-66,-31902,88,33634,-10319355623706,-10319234708804⟩ := r2293.check 10 (by decide +kernel)
  have h8 : r2293.Read 4097 2048 ⟨-50,-13874,102,65366,-5952306700667,-5951821614537⟩ := r2293.check 11 (by decide +kernel)
  have h9 : r2293.Read 6145 2048 ⟨64,68126,116,77136,6951894237727,6952073855369⟩ := r2293.check 11 (by decide +kernel)
  have h10 : r2293.Read 8193 981 ⟨-6,-2758,54,5754,-587475734787,-587250852469⟩ := r2293.check 13 (by decide +kernel)
  exact (r2293.glue (r2293.glue (r2293.glue (r2293.glue (r2293.glue (r2293.glue h0 h1) (r2293.glue h2 h3)) (r2293.glue h4 h5)) (r2293.glue h6 h7)) (r2293.glue h8 h9)) h10)
theorem prod2293 :
    let u := qFast prime20 (crop (maskOf 20000 xs2293) 20001) 15
    457857677525954*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 457857677528216*u.2 := by decide +kernel
theorem interval2293 : (6244650:ℝ)/1000000 ≤ hardyLittlewoodConst 2293 ∧ hardyLittlewoodConst 2293 ≤ (6246611:ℝ)/1000000 := by
  apply checked_record (k:=2293) (D:=9173) (T:=12) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(73300649377581:ℝ)/scale) (u:=(73316324052397:ℝ)/scale)
    xs2293 ⟨1146, rfl⟩ rfl rfl scan2293 (by decide) (by decide) prime20_ok
    457857677525954 457857677528216 prod2293
  all_goals norm_num [scale]
def xs6163 : List Factor := [f89,f277]
def r6163 : Row := ⟨6163,24653,4,128,xs6163,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan6163 : r6163.Read 1 24653 ⟨0,0,387,2046656,72477128047320,72544996285724⟩ := by
  have h0 : r6163.Read 1 512 ⟨-18,-2690,32,4177,63867108545311,63870329724167⟩ := r6163.check 9 (by decide +kernel)
  have h1 : r6163.Read 513 512 ⟨14,5720,38,6652,6824370660183,6831651598151⟩ := r6163.check 9 (by decide +kernel)
  have h2 : r6163.Read 1025 1024 ⟨0,-5922,59,18742,-845163421736,-835228997818⟩ := r6163.check 10 (by decide +kernel)
  have h3 : r6163.Read 2049 2048 ⟨8,24352,65,29559,1368013095193,1379442903153⟩ := r6163.check 11 (by decide +kernel)
  have h4 : r6163.Read 4097 4096 ⟨107,197840,150,225663,6893150095031,6905439991569⟩ := r6163.check 12 (by decide +kernel)
  have h5 : r6163.Read 8193 8192 ⟨-210,-900991,276,923164,-8483747806248,-8470670758758⟩ := r6163.check 13 (by decide +kernel)
  have h6 : r6163.Read 16385 8269 ⟨99,596130,287,641018,2853396879586,2864031825260⟩ := r6163.check 14 (by decide +kernel)
  exact (r6163.glue (r6163.glue (r6163.glue (r6163.glue (r6163.glue (r6163.glue h0 h1) h2) h3) h4) h5) h6)
theorem prod6163 :
    let u := qFast prime20 (crop (maskOf 20000 xs6163) 20001) 15
    458749454089588*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 458749454091849*u.2 := by decide +kernel
theorem interval6163 : (6318178:ℝ)/1000000 ≤ hardyLittlewoodConst 6163 ∧ hardyLittlewoodConst 6163 ≤ (6335070:ℝ)/1000000 := by
  apply checked_record (k:=6163) (D:=24653) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(72417888477154:ℝ)/scale) (u:=(72604235855890:ℝ)/scale)
    xs6163 ⟨3081, rfl⟩ rfl rfl scan6163 (by decide) (by decide) prime20_ok
    458749454089588 458749454091849 prod6163
  all_goals norm_num [scale]
def xs7759 : List Factor := [f41,f757]
def r7759 : Row := ⟨7759,31037,4,128,xs7759,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan7759 : r7759.Read 1 31037 ⟨0,0,370,2359533,71808956633966,71879381968488⟩ := by
  have h0 : r7759.Read 1 512 ⟨-12,-1698,30,3445,68115543967617,68118765141213⟩ := r7759.check 9 (by decide +kernel)
  have h1 : r7759.Read 513 512 ⟨9,-746,35,4018,2362751104312,2370031951702⟩ := r7759.check 9 (by decide +kernel)
  have h2 : r7759.Read 1025 1024 ⟨-6,-3503,41,11519,-1402757778859,-1392824248871⟩ := r7759.check 10 (by decide +kernel)
  have h3 : r7759.Read 2049 2048 ⟨21,9520,62,27710,1977892013044,1989315014534⟩ := r7759.check 11 (by decide +kernel)
  have h4 : r7759.Read 4097 4096 ⟨55,121305,128,130621,3394572117488,3406820693806⟩ := r7759.check 12 (by decide +kernel)
  have h5 : r7759.Read 8193 8192 ⟨-49,-222621,198,384317,-1739976142086,-1727089886938⟩ := r7759.check 13 (by decide +kernel)
  have h6 : r7759.Read 16385 14653 ⟨-18,-736379,352,1623154,-899068647550,-885636696958⟩ := r7759.check 14 (by decide +kernel)
  exact (r7759.glue (r7759.glue (r7759.glue (r7759.glue (r7759.glue (r7759.glue h0 h1) h2) h3) h4) h5) h6)
theorem prod7759 :
    let u := qFast prime20 (crop (maskOf 20000 xs7759) 20001) 15
    459071517118314*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 459071517120575*u.2 := by decide +kernel
theorem interval7759 : (6382547:ℝ)/1000000 ≤ hardyLittlewoodConst 7759 ∧ hardyLittlewoodConst 7759 ≤ (6397115:ℝ)/1000000 := by
  apply checked_record (k:=7759) (D:=31037) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(71765866693115:ℝ)/scale) (u:=(71922471909339:ℝ)/scale)
    xs7759 ⟨3879, rfl⟩ rfl rfl scan7759 (by decide) (by decide) prime20_ok
    459071517118314 459071517120575 prod7759
  all_goals norm_num [scale]
def xs23929 : List Factor := [f95717]
def r23929 : Row := ⟨23929,95717,4,128,xs23929,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan23929 : r23929.Read 1 95717 ⟨0,0,910,15656714,70560939898937,70654167106089⟩ := by
  have h0 : r23929.Read 1 512 ⟨10,2124,36,3207,79350029485835,79353250654353⟩ := r23929.check 9 (by decide +kernel)
  have h1 : r23929.Read 513 512 ⟨-20,-5098,56,10530,-7731685989103,-7724405232559⟩ := r23929.check 9 (by decide +kernel)
  have h2 : r23929.Read 1025 1024 ⟨-4,-16072,76,22972,-2419692764784,-2409760160010⟩ := r23929.check 10 (by decide +kernel)
  have h3 : r23929.Read 2049 2048 ⟨-12,-140,86,34292,-932277067688,-920861534610⟩ := r23929.check 11 (by decide +kernel)
  have h4 : r23929.Read 4097 4096 ⟨42,37104,124,95778,1932800114165,1944998471969⟩ := r23929.check 12 (by decide +kernel)
  have h5 : r23929.Read 8193 8192 ⟨-32,-10818,188,286792,-799217332099,-786603829265⟩ := r23929.check 13 (by decide +kernel)
  have h6 : r23929.Read 16385 16384 ⟨218,2086236,382,2115516,3800857760986,3813762524520⟩ := r23929.check 14 (by decide +kernel)
  have h7 : r23929.Read 32769 32768 ⟨-340,-7061322,708,7215602,-3628341120723,-3614915893527⟩ := r23929.check 15 (by decide +kernel)
  have h8 : r23929.Read 65537 30181 ⟨138,2785188,726,3085212,988466812348,998702105218⟩ := r23929.check 16 (by decide +kernel)
  exact (r23929.glue (r23929.glue (r23929.glue (r23929.glue (r23929.glue (r23929.glue (r23929.glue (r23929.glue h0 h1) h2) h3) h4) h5) h6) h7) h8)
theorem prod23929 :
    let u := qFast prime20 (crop (maskOf 20000 xs23929) 20001) 15
    459281542060045*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 459281542062308*u.2 := by decide +kernel
theorem interval23929 : (6497327:ℝ)/1000000 ≤ hardyLittlewoodConst 23929 ∧ hardyLittlewoodConst 23929 ≤ (6512106:ℝ)/1000000 := by
  apply checked_record (k:=23929) (D:=95717) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(70530876445443:ℝ)/scale) (u:=(70684230559583:ℝ)/scale)
    xs23929 ⟨11964, rfl⟩ rfl rfl scan23929 (by decide) (by decide) prime20_ok
    459281542060045 459281542062308 prod23929
  all_goals norm_num [scale]
def xs42739 : List Factor := [f170957]
def r42739 : Row := ⟨42739,170957,4,128,xs42739,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan42739 : r42739.Read 1 170957 ⟨0,0,1492,29682324,69136054144204,69240197560838⟩ := by
  have h0 : r42739.Read 1 512 ⟨4,4878,32,6129,76194369449345,76197590617863⟩ := r42739.check 9 (by decide +kernel)
  have h1 : r42739.Read 513 512 ⟨-8,-2722,30,3620,-3180899296706,-3173618542836⟩ := r42739.check 9 (by decide +kernel)
  have h2 : r42739.Read 1025 1024 ⟨-28,-21304,72,28024,-6340652350140,-6330719774928⟩ := r42739.check 10 (by decide +kernel)
  have h3 : r42739.Read 2049 2048 ⟨12,17500,76,20366,1404963144140,1416378419592⟩ := r42739.check 11 (by decide +kernel)
  have h4 : r42739.Read 4097 4096 ⟨-16,-19648,114,64034,-722019930938,-709823580146⟩ := r42739.check 12 (by decide +kernel)
  have h5 : r42739.Read 8193 8192 ⟨58,228820,216,299022,1554019513120,1566619101322⟩ := r42739.check 13 (by decide +kernel)
  have h6 : r42739.Read 16385 16384 ⟨8,-162234,328,756308,-47002249415,-34179644763⟩ := r42739.check 14 (by decide +kernel)
  have h7 : r42739.Read 32769 32768 ⟨98,4836028,622,5542852,1268686709165,1281728093793⟩ := r42739.check 15 (by decide +kernel)
  have h8 : r42739.Read 65537 65536 ⟨-298,-13265734,1036,15513326,-1670740667101,-1657122250629⟩ := r42739.check 16 (by decide +kernel)
  have h9 : r42739.Read 131073 39885 ⟨170,5877186,1322,7027986,675329822734,683345121570⟩ := r42739.check 17 (by decide +kernel)
  exact (r42739.glue (r42739.glue (r42739.glue (r42739.glue (r42739.glue (r42739.glue (r42739.glue (r42739.glue (r42739.glue h0 h1) h2) h3) h4) h5) h6) h7) h8) h9)
theorem prod42739 :
    let u := qFast prime20 (crop (maskOf 20000 xs42739) 20001) 15
    460799534117653*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 460799534119917*u.2 := by decide +kernel
theorem interval42739 : (6653037:ℝ)/1000000 ≤ hardyLittlewoodConst 42739 ∧ hardyLittlewoodConst 42739 ≤ (6667169:ℝ)/1000000 := by
  apply checked_record (k:=42739) (D:=170957) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(69118187539488:ℝ)/scale) (u:=(69258064165554:ℝ)/scale)
    xs42739 ⟨21369, rfl⟩ rfl rfl scan42739 (by decide) (by decide) prime20_ok
    460799534117653 460799534119917 prod42739
  all_goals norm_num [scale]
def xs56269 : List Factor := [f225077]
def r56269 : Row := ⟨56269,225077,4,128,xs56269,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan56269 : r56269.Read 1 225077 ⟨0,0,1474,28536552,67782645881254,67890980390346⟩ := by
  have h0 : r56269.Read 1 512 ⟨0,2262,48,5913,68700417146942,68703638315460⟩ := r56269.check 9 (by decide +kernel)
  have h1 : r56269.Read 513 512 ⟨10,6050,44,7144,5681616496339,5688897249811⟩ := r56269.check 9 (by decide +kernel)
  have h2 : r56269.Read 1025 1024 ⟨-42,-21746,74,24280,-7980078132908,-7970145561024⟩ := r56269.check 10 (by decide +kernel)
  have h3 : r56269.Read 2049 2048 ⟨-8,1342,86,34638,-651664339332,-640249095864⟩ := r56269.check 11 (by decide +kernel)
  have h4 : r56269.Read 4097 4096 ⟨48,52136,114,78146,2168115174592,2180311267522⟩ := r56269.check 12 (by decide +kernel)
  have h5 : r56269.Read 8193 8192 ⟨-56,-252908,198,354594,-1620102218591,-1607504536643⟩ := r56269.check 13 (by decide +kernel)
  have h6 : r56269.Read 16385 16384 ⟨104,846228,342,876838,1490886164520,1503696209416⟩ := r56269.check 14 (by decide +kernel)
  have h7 : r56269.Read 32769 32768 ⟨150,2385856,574,2845468,1136129107615,1149101123407⟩ := r56269.check 15 (by decide +kernel)
  have h8 : r56269.Read 65537 65536 ⟨-214,-8000046,986,11121940,-1026356578257,-1013033634345⟩ := r56269.check 16 (by decide +kernel)
  have h9 : r56269.Read 131073 94005 ⟨8,-8662526,1466,14759346,-116316939666,-103730947394⟩ := r56269.check 17 (by decide +kernel)
  exact (r56269.glue (r56269.glue (r56269.glue (r56269.glue (r56269.glue (r56269.glue (r56269.glue (r56269.glue (r56269.glue h0 h1) h2) h3) h4) h5) h6) h7) h8) h9)
theorem prod56269 :
    let u := qFast prime20 (crop (maskOf 20000 xs56269) 20001) 15
    460549915253543*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 460549915255806*u.2 := by decide +kernel
theorem interval56269 : (6782339:ℝ)/1000000 ≤ hardyLittlewoodConst 56269 ∧ hardyLittlewoodConst 56269 ≤ (6795845:ℝ)/1000000 := by
  apply checked_record (k:=56269) (D:=225077) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(67772736247052:ℝ)/scale) (u:=(67900890024548:ℝ)/scale)
    xs56269 ⟨28134, rfl⟩ rfl rfl scan56269 (by decide) (by decide) prime20_ok
    460549915253543 460549915255806 prod56269
  all_goals norm_num [scale]
def xs82009 : List Factor := [f328037]
def r82009 : Row := ⟨82009,328037,4,128,xs82009,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan82009 : r82009.Read 1 328037 ⟨0,0,2484,75235982,66013980068518,66130310388456⟩ := by
  have h0 : r82009.Read 1 512 ⟨10,3620,46,7887,72188375165964,72191596334482⟩ := r82009.check 9 (by decide +kernel)
  have h1 : r82009.Read 513 512 ⟨-14,626,44,4416,-3125007487032,-3117726733560⟩ := r82009.check 9 (by decide +kernel)
  have h2 : r82009.Read 1025 1024 ⟨18,-7526,92,23314,1528985752224,1538918322316⟩ := r82009.check 10 (by decide +kernel)
  have h3 : r82009.Read 2049 2048 ⟨-78,-73454,94,73714,-7528001049027,-7516585822589⟩ := r82009.check 11 (by decide +kernel)
  have h4 : r82009.Read 4097 4096 ⟨68,109906,148,177590,3303122938511,3315318890909⟩ := r82009.check 12 (by decide +kernel)
  have h5 : r82009.Read 8193 8192 ⟨-68,-331692,218,551856,-1906951362152,-1894354747252⟩ := r82009.check 13 (by decide +kernel)
  have h6 : r82009.Read 16385 16384 ⟨76,937852,368,1454892,1205061672225,1217864318093⟩ := r82009.check 14 (by decide +kernel)
  have h7 : r82009.Read 32769 32768 ⟨94,249648,622,3921692,522575273281,535502773597⟩ := r82009.check 15 (by decide +kernel)
  have h8 : r82009.Read 65537 65536 ⟨42,9319398,1012,13276038,448118462366,461226279106⟩ := r82009.check 16 (by decide +kernel)
  have h9 : r82009.Read 131073 131072 ⟨-292,-35620922,1678,39537172,-917570168919,-903865949145⟩ := r82009.check 17 (by decide +kernel)
  have h10 : r82009.Read 262145 65893 ⟨144,9410704,2340,14712504,295270871077,302416722499⟩ := r82009.check 17 (by decide +kernel)
  exact (r82009.glue (r82009.glue (r82009.glue (r82009.glue (r82009.glue (r82009.glue (r82009.glue (r82009.glue (r82009.glue (r82009.glue h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10)
theorem prod82009 :
    let u := qFast prime20 (crop (maskOf 20000 xs82009) 20001) 15
    460756761716137*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 460756761718400*u.2 := by decide +kernel
theorem interval82009 : (6965762:ℝ)/1000000 ≤ hardyLittlewoodConst 82009 ∧ hardyLittlewoodConst 82009 ≤ (6981335:ℝ)/1000000 := by
  apply checked_record (k:=82009) (D:=328037) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(66001680248763:ℝ)/scale) (u:=(66142610208211:ℝ)/scale)
    xs82009 ⟨41004, rfl⟩ rfl rfl scan82009 (by decide) (by decide) prime20_ok
    460756761716137 460756761718400 prod82009
  all_goals norm_num [scale]
def xs90073 : List Factor := [f360293]
def r90073 : Row := ⟨90073,360293,12,2048,xs90073,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan90073 : r90073.Read 1 360293 ⟨0,0,1164,101560654,63996999797942,63997258759684⟩ := by
  have h0 : r90073.Read 1 256 ⟨16,990,26,1258,75406639450321,75406639459537⟩ := r90073.check 8 (by decide +kernel)
  have h1 : r90073.Read 257 256 ⟨-10,-890,28,2574,-7539221564998,-7539221555782⟩ := r90073.check 8 (by decide +kernel)
  have h2 : r90073.Read 513 256 ⟨-6,1022,34,4212,-1172010124503,-1172010115287⟩ := r90073.check 8 (by decide +kernel)
  have h3 : r90073.Read 769 256 ⟨10,2632,38,4532,3649221894511,3649221903727⟩ := r90073.check 8 (by decide +kernel)
  have h4 : r90073.Read 1025 256 ⟨-6,-3308,32,4240,-2028517934872,-2028517925656⟩ := r90073.check 8 (by decide +kernel)
  have h5 : r90073.Read 1281 256 ⟨12,3634,40,5042,2729473403255,2729473412471⟩ := r90073.check 8 (by decide +kernel)
  have h6 : r90073.Read 1537 256 ⟨-44,-5492,48,5506,-7541121649826,-7541121640610⟩ := r90073.check 8 (by decide +kernel)
  have h7 : r90073.Read 1793 256 ⟨10,1742,30,2502,1525664745947,1525664755163⟩ := r90073.check 8 (by decide +kernel)
  have h8 : r90073.Read 2049 256 ⟨6,2748,40,3414,903112583167,903112592383⟩ := r90073.check 8 (by decide +kernel)
  have h9 : r90073.Read 2305 256 ⟨-26,-2602,30,2610,-3036183248496,-3036183239280⟩ := r90073.check 8 (by decide +kernel)
  have h10 : r90073.Read 2561 256 ⟨-22,-3350,38,3558,-2375074985568,-2375074976352⟩ := r90073.check 8 (by decide +kernel)
  have h11 : r90073.Read 2817 256 ⟨10,1366,28,1984,982408261090,982408270306⟩ := r90073.check 8 (by decide +kernel)
  have h12 : r90073.Read 3073 256 ⟨28,3798,38,3944,2535114371468,2535114380684⟩ := r90073.check 8 (by decide +kernel)
  have h13 : r90073.Read 3329 256 ⟨22,3746,34,3968,1865871871006,1865871880222⟩ := r90073.check 8 (by decide +kernel)
  have h14 : r90073.Read 3585 256 ⟨-30,-2898,52,5036,-2326818258073,-2326818248857⟩ := r90073.check 8 (by decide +kernel)
  have h15 : r90073.Read 3841 256 ⟨-12,-704,30,2284,-864701510273,-864701501057⟩ := r90073.check 8 (by decide +kernel)
  have h16 : r90073.Read 4097 512 ⟨-30,-14586,70,16989,-2114569061474,-2114565531362⟩ := r90073.check 9 (by decide +kernel)
  have h17 : r90073.Read 4609 512 ⟨50,13026,58,13127,3015664082073,3015666609685⟩ := r90073.check 9 (by decide +kernel)
  have h18 : r90073.Read 5121 512 ⟨14,1974,40,5969,749322416822,749324289312⟩ := r90073.check 9 (by decide +kernel)
  have h19 : r90073.Read 5633 512 ⟨-16,-3930,52,8451,-801990503461,-801989077151⟩ := r90073.check 9 (by decide +kernel)
  have h20 : r90073.Read 6145 512 ⟨-36,-3888,42,4453,-1631683574856,-1631682462860⟩ := r90073.check 9 (by decide +kernel)
  have h21 : r90073.Read 6657 512 ⟨-6,-4934,34,5407,-278427850626,-278426966442⟩ := r90073.check 9 (by decide +kernel)
  have h22 : r90073.Read 7169 512 ⟨54,15462,62,15635,2182430127133,2182430842167⟩ := r90073.check 9 (by decide +kernel)
  have h23 : r90073.Read 7681 512 ⟨-6,-6932,52,11787,-251150276212,-251149689376⟩ := r90073.check 9 (by decide +kernel)
  have h24 : r90073.Read 8193 1024 ⟨16,24406,68,29072,615339209635,615347143913⟩ := r90073.check 10 (by decide +kernel)
  have h25 : r90073.Read 9217 1024 ⟨-68,-38986,80,39800,-2140290244419,-2140284566737⟩ := r90073.check 10 (by decide +kernel)
  have h26 : r90073.Read 10241 1024 ⟨-10,-9870,64,18804,-296349314409,-296345111359⟩ := r90073.check 10 (by decide +kernel)
  have h27 : r90073.Read 11265 1024 ⟨48,24784,66,24816,1260181083973,1260184282797⟩ := r90073.check 10 (by decide +kernel)
  have h28 : r90073.Read 12289 1024 ⟨62,30452,74,30556,1506232341767,1506234833145⟩ := r90073.check 10 (by decide +kernel)
  have h29 : r90073.Read 13313 1024 ⟨-26,-14754,74,20180,-591720337051,-591718358391⟩ := r90073.check 10 (by decide +kernel)
  have h30 : r90073.Read 14337 1024 ⟨-90,-44710,96,44924,-1913040895932,-1913039297952⟩ := r90073.check 10 (by decide +kernel)
  have h31 : r90073.Read 15361 1024 ⟨44,34678,80,41102,895644268716,895645578164⟩ := r90073.check 10 (by decide +kernel)
  have h32 : r90073.Read 16385 2048 ⟨-6,-53416,92,66178,-154439441300,-154428642226⟩ := r90073.check 11 (by decide +kernel)
  have h33 : r90073.Read 18433 2048 ⟨60,67088,98,70210,1010482244857,1010489971783⟩ := r90073.check 11 (by decide +kernel)
  have h34 : r90073.Read 20481 2048 ⟨-4,18630,72,48948,-47537434418,-47531715506⟩ := r90073.check 11 (by decide +kernel)
  have h35 : r90073.Read 22529 2048 ⟨-68,-62340,94,63098,-964906846239,-964902494459⟩ := r90073.check 11 (by decide +kernel)
  have h36 : r90073.Read 24577 2048 ⟨-28,-18034,96,36816,-367387526069,-367384137331⟩ := r90073.check 11 (by decide +kernel)
  have h37 : r90073.Read 26625 2048 ⟨20,26846,72,38098,251478665725,251481356463⟩ := r90073.check 11 (by decide +kernel)
  have h38 : r90073.Read 28673 2048 ⟨138,123802,156,126948,1615688382926,1615690555442⟩ := r90073.check 11 (by decide +kernel)
  have h39 : r90073.Read 30721 2048 ⟨-28,-46408,92,81936,-316645501879,-316643722145⟩ := r90073.check 11 (by decide +kernel)
  have h40 : r90073.Read 32769 4096 ⟨-60,-29546,112,85658,-598364307964,-598351903280⟩ := r90073.check 12 (by decide +kernel)
  have h41 : r90073.Read 36865 4096 ⟨-22,-143032,122,177638,-227309103067,-227300225789⟩ := r90073.check 12 (by decide +kernel)
  have h42 : r90073.Read 40961 4096 ⟨32,-2708,112,80476,270226744820,270233317126⟩ := r90073.check 12 (by decide +kernel)
  have h43 : r90073.Read 45057 4096 ⟨88,262944,160,299086,732022712520,732027715054⟩ := r90073.check 12 (by decide +kernel)
  have h44 : r90073.Read 49153 4096 ⟨14,-32364,88,73208,101228392646,101232289250⟩ := r90073.check 12 (by decide +kernel)
  have h45 : r90073.Read 53249 4096 ⟨10,31664,114,148132,74018657181,74021752371⟩ := r90073.check 12 (by decide +kernel)
  have h46 : r90073.Read 57345 4096 ⟨-128,-279098,188,286084,-887391872064,-887389372212⟩ := r90073.check 12 (by decide +kernel)
  have h47 : r90073.Read 61441 4096 ⟨18,-36812,102,76116,113477436969,113479485887⟩ := r90073.check 12 (by decide +kernel)
  have h48 : r90073.Read 65537 8192 ⟨192,502924,246,506992,1173289001854,1173302305766⟩ := r90073.check 13 (by decide +kernel)
  have h49 : r90073.Read 73729 8192 ⟨18,402994,150,459826,119774812544,119784346786⟩ := r90073.check 13 (by decide +kernel)
  have h50 : r90073.Read 81921 8192 ⟨126,622320,252,890992,683378287101,683385357097⟩ := r90073.check 13 (by decide +kernel)
  have h51 : r90073.Read 90113 8192 ⟨-120,-864760,240,913582,-622805382136,-622799991008⟩ := r90073.check 13 (by decide +kernel)
  have h52 : r90073.Read 98305 8192 ⟨16,191410,168,326122,80678588516,80682796286⟩ := r90073.check 13 (by decide +kernel)
  have h53 : r90073.Read 106497 8192 ⟨58,219922,178,410646,266433195243,266436544877⟩ := r90073.check 13 (by decide +kernel)
  have h54 : r90073.Read 114689 8192 ⟨88,408620,200,461146,388827481113,388830192825⟩ := r90073.check 13 (by decide +kernel)
  have h55 : r90073.Read 122881 8192 ⟨-88,-351082,186,363098,-372597951250,-372595723390⟩ := r90073.check 13 (by decide +kernel)
  have h56 : r90073.Read 131073 16384 ⟨-244,-1426964,350,1684912,-970495296416,-970481239288⟩ := r90073.check 14 (by decide +kernel)
  have h57 : r90073.Read 147457 16384 ⟨-40,-688174,272,865046,-155562327243,-155552190421⟩ := r90073.check 14 (by decide +kernel)
  have h58 : r90073.Read 163841 16384 ⟨-10,-890378,266,1178904,-44940778520,-44933210792⟩ := r90073.check 14 (by decide +kernel)
  have h59 : r90073.Read 180225 16384 ⟨4,1054320,298,1458534,23522784676,23528596690⟩ := r90073.check 14 (by decide +kernel)
  have h60 : r90073.Read 196609 16384 ⟨-40,124744,214,579760,-125866578069,-125862007915⟩ := r90073.check 14 (by decide +kernel)
  have h61 : r90073.Read 212993 16384 ⟨-236,-2511438,444,2838646,-739268881425,-739265214841⟩ := r90073.check 14 (by decide +kernel)
  have h62 : r90073.Read 229377 16384 ⟨10,-809516,314,1519526,24130333275,24133326101⟩ := r90073.check 14 (by decide +kernel)
  have h63 : r90073.Read 245761 16384 ⟨64,484620,274,1063394,185214751243,185217230495⟩ := r90073.check 14 (by decide +kernel)
  have h64 : r90073.Read 262145 32768 ⟨210,336288,422,2401712,564603688741,564619280703⟩ := r90073.check 15 (by decide +kernel)
  have h65 : r90073.Read 294913 32768 ⟨-44,-786308,466,3944472,-115335163298,-115323724398⟩ := r90073.check 15 (by decide +kernel)
  have h66 : r90073.Read 327681 32613 ⟨42,2227738,436,2814960,109929251514,109937884518⟩ := r90073.check 16 (by decide +kernel)
  exact (r90073.glue (r90073.glue (r90073.glue (r90073.glue (r90073.glue (r90073.glue (r90073.glue (r90073.glue (r90073.glue (r90073.glue (r90073.glue h0 h1) (r90073.glue h2 h3)) (r90073.glue (r90073.glue h4 h5) (r90073.glue h6 h7))) (r90073.glue (r90073.glue (r90073.glue h8 h9) (r90073.glue h10 h11)) (r90073.glue (r90073.glue h12 h13) (r90073.glue h14 h15)))) (r90073.glue (r90073.glue (r90073.glue h16 h17) (r90073.glue h18 h19)) (r90073.glue (r90073.glue h20 h21) (r90073.glue h22 h23)))) (r90073.glue (r90073.glue (r90073.glue h24 h25) (r90073.glue h26 h27)) (r90073.glue (r90073.glue h28 h29) (r90073.glue h30 h31)))) (r90073.glue (r90073.glue (r90073.glue h32 h33) (r90073.glue h34 h35)) (r90073.glue (r90073.glue h36 h37) (r90073.glue h38 h39)))) (r90073.glue (r90073.glue (r90073.glue h40 h41) (r90073.glue h42 h43)) (r90073.glue (r90073.glue h44 h45) (r90073.glue h46 h47)))) (r90073.glue (r90073.glue (r90073.glue h48 h49) (r90073.glue h50 h51)) (r90073.glue (r90073.glue h52 h53) (r90073.glue h54 h55)))) (r90073.glue (r90073.glue (r90073.glue h56 h57) (r90073.glue h58 h59)) (r90073.glue (r90073.glue h60 h61) (r90073.glue h62 h63)))) (r90073.glue (r90073.glue h64 h65) h66))
theorem prod90073 :
    let u := qFast prime20 (crop (maskOf 20000 xs90073) 20001) 15
    461194737849773*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 461194737852035*u.2 := by decide +kernel
theorem interval90073 : (7205943:ℝ)/1000000 ≤ hardyLittlewoodConst 90073 ∧ hardyLittlewoodConst 90073 ≤ (7207039:ℝ)/1000000 := by
  apply checked_record (k:=90073) (D:=360293) (T:=12) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(63995470504457:ℝ)/scale) (u:=(63998788053169:ℝ)/scale)
    xs90073 ⟨45036, rfl⟩ rfl rfl scan90073 (by decide) (by decide) prime20_ok
    461194737849773 461194737852035 prod90073
  all_goals norm_num [scale]
def xs153409 : List Factor := [f613637]
def r153409 : Row := ⟨153409,613637,12,2048,xs153409,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan153409 : r153409.Read 1 613637 ⟨0,0,1350,127320358,63966623346197,63966918706941⟩ := by
  have h0 : r153409.Read 1 256 ⟨14,1176,24,1454,73773622744540,73773622753756⟩ := r153409.check 8 (by decide +kernel)
  have h1 : r153409.Read 257 256 ⟨-12,-2078,36,2942,-11023098923599,-11023098914383⟩ := r153409.check 8 (by decide +kernel)
  have h2 : r153409.Read 513 256 ⟨0,2522,30,3360,1840978358267,1840978367483⟩ := r153409.check 8 (by decide +kernel)
  have h3 : r153409.Read 769 256 ⟨20,3258,34,3702,6575379327224,6575379336440⟩ := r153409.check 8 (by decide +kernel)
  have h4 : r153409.Read 1025 256 ⟨-8,-2610,32,3592,-2294897752479,-2294897743263⟩ := r153409.check 8 (by decide +kernel)
  have h5 : r153409.Read 1281 256 ⟨14,2822,36,3522,2952839202343,2952839211559⟩ := r153409.check 8 (by decide +kernel)
  have h6 : r153409.Read 1537 256 ⟨-26,-2624,30,2648,-4370595829476,-4370595820260⟩ := r153409.check 8 (by decide +kernel)
  have h7 : r153409.Read 1793 256 ⟨-2,-64,22,1060,-287485834721,-287485825505⟩ := r153409.check 8 (by decide +kernel)
  have h8 : r153409.Read 2049 256 ⟨18,1434,32,2064,2300787547170,2300787556386⟩ := r153409.check 8 (by decide +kernel)
  have h9 : r153409.Read 2305 256 ⟨-26,-3306,30,3484,-3045097390501,-3045097381285⟩ := r153409.check 8 (by decide +kernel)
  have h10 : r153409.Read 2561 256 ⟨-24,-1822,38,2328,-2497606452146,-2497606442930⟩ := r153409.check 8 (by decide +kernel)
  have h11 : r153409.Read 2817 256 ⟨-16,-3316,34,4066,-1593811861259,-1593811852043⟩ := r153409.check 8 (by decide +kernel)
  have h12 : r153409.Read 3073 256 ⟨10,1690,32,2684,904600755291,904600764507⟩ := r153409.check 8 (by decide +kernel)
  have h13 : r153409.Read 3329 256 ⟨26,880,44,3862,2095923175902,2095923185118⟩ := r153409.check 8 (by decide +kernel)
  have h14 : r153409.Read 3585 256 ⟨2,1932,36,2984,188325239924,188325249140⟩ := r153409.check 8 (by decide +kernel)
  have h15 : r153409.Read 3841 256 ⟨-12,-1294,22,1386,-863526266862,-863526257646⟩ := r153409.check 8 (by decide +kernel)
  have h16 : r153409.Read 4097 512 ⟨-28,-11794,70,16409,-1919493978374,-1919490448262⟩ := r153409.check 9 (by decide +kernel)
  have h17 : r153409.Read 4609 512 ⟨4,1822,20,2739,246973079782,246975607394⟩ := r153409.check 9 (by decide +kernel)
  have h18 : r153409.Read 5121 512 ⟨28,6676,50,8093,1500197452239,1500199324729⟩ := r153409.check 9 (by decide +kernel)
  have h19 : r153409.Read 5633 512 ⟨14,3516,32,4001,688216910785,688218337095⟩ := r153409.check 9 (by decide +kernel)
  have h20 : r153409.Read 6145 512 ⟨-26,-6162,54,7211,-1175857462093,-1175856350097⟩ := r153409.check 9 (by decide +kernel)
  have h21 : r153409.Read 6657 512 ⟨-52,-9398,52,9555,-2166851185987,-2166850301803⟩ := r153409.check 9 (by decide +kernel)
  have h22 : r153409.Read 7169 512 ⟨4,-2722,54,8573,138205243453,138205958487⟩ := r153409.check 9 (by decide +kernel)
  have h23 : r153409.Read 7681 512 ⟨32,8644,40,9213,1181383235904,1181383822740⟩ := r153409.check 9 (by decide +kernel)
  have h24 : r153409.Read 8193 1024 ⟨30,28828,88,37660,1061917345049,1061925279327⟩ := r153409.check 10 (by decide +kernel)
  have h25 : r153409.Read 9217 1024 ⟨-14,-15976,46,17742,-450137360997,-450131683315⟩ := r153409.check 10 (by decide +kernel)
  have h26 : r153409.Read 10241 1024 ⟨-56,-22848,106,29148,-1529821084284,-1529816881234⟩ := r153409.check 10 (by decide +kernel)
  have h27 : r153409.Read 11265 1024 ⟨-8,-9082,40,10414,-212474240431,-212471041607⟩ := r153409.check 10 (by decide +kernel)
  have h28 : r153409.Read 12289 1024 ⟨42,30994,82,32908,997465885206,997468376584⟩ := r153409.check 10 (by decide +kernel)
  have h29 : r153409.Read 13313 1024 ⟨38,8212,46,9166,809687287835,809689266495⟩ := r153409.check 10 (by decide +kernel)
  have h30 : r153409.Read 14337 1024 ⟨14,22216,86,32094,303623933417,303625531397⟩ := r153409.check 10 (by decide +kernel)
  have h31 : r153409.Read 15361 1024 ⟨-48,-39744,102,52240,-933946380200,-933945070752⟩ := r153409.check 10 (by decide +kernel)
  have h32 : r153409.Read 16385 2048 ⟨-40,-26898,74,38136,-688078372623,-688067574573⟩ := r153409.check 11 (by decide +kernel)
  have h33 : r153409.Read 18433 2048 ⟨40,64598,82,66638,650799904235,650807630159⟩ := r153409.check 11 (by decide +kernel)
  have h34 : r153409.Read 20481 2048 ⟨48,51732,116,71210,696136923475,696142641875⟩ := r153409.check 11 (by decide +kernel)
  have h35 : r153409.Read 22529 2048 ⟨-26,8992,50,21496,-328044317951,-328039966683⟩ := r153409.check 11 (by decide +kernel)
  have h36 : r153409.Read 24577 2048 ⟨-64,-93030,132,97084,-802264006830,-802260618604⟩ := r153409.check 11 (by decide +kernel)
  have h37 : r153409.Read 26625 2048 ⟨4,23602,80,46046,53360303266,53362993492⟩ := r153409.check 11 (by decide +kernel)
  have h38 : r153409.Read 28673 2048 ⟨4,-12702,68,36550,37863012775,37865184779⟩ := r153409.check 11 (by decide +kernel)
  have h39 : r153409.Read 30721 2048 ⟨50,75744,106,95930,517912135473,517913914695⟩ := r153409.check 11 (by decide +kernel)
  have h40 : r153409.Read 32769 4096 ⟨72,225400,136,227956,697277219505,697289616509⟩ := r153409.check 12 (by decide +kernel)
  have h41 : r153409.Read 36865 4096 ⟨-98,-242864,152,276290,-848764711977,-848755842049⟩ := r153409.check 12 (by decide +kernel)
  have h42 : r153409.Read 40961 4096 ⟨-56,-88504,124,107724,-437770072719,-437763507581⟩ := r153409.check 12 (by decide +kernel)
  have h43 : r153409.Read 45057 4096 ⟨84,113710,116,133390,606613772044,606618767680⟩ := r153409.check 12 (by decide +kernel)
  have h44 : r153409.Read 49153 4096 ⟨92,156344,164,164676,624658568851,624662458799⟩ := r153409.check 12 (by decide +kernel)
  have h45 : r153409.Read 53249 4096 ⟨20,-7836,118,70368,123783558667,123786647311⟩ := r153409.check 12 (by decide +kernel)
  have h46 : r153409.Read 57345 4096 ⟨-70,-126496,110,143102,-422931440839,-422928947131⟩ := r153409.check 12 (by decide +kernel)
  have h47 : r153409.Read 61441 4096 ⟨-70,-227334,150,277930,-408679277885,-408677235111⟩ := r153409.check 12 (by decide +kernel)
  have h48 : r153409.Read 65537 8192 ⟨8,-115244,136,219602,34553190564,34566441876⟩ := r153409.check 13 (by decide +kernel)
  have h49 : r153409.Read 73729 8192 ⟨146,719994,282,861918,724177555696,724187040134⟩ := r153409.check 13 (by decide +kernel)
  have h50 : r153409.Read 81921 8192 ⟨6,-80264,198,431124,23219680057,23226702915⟩ := r153409.check 13 (by decide +kernel)
  have h51 : r153409.Read 90113 8192 ⟨6,260996,276,691084,33446134769,33451481233⟩ := r153409.check 13 (by decide +kernel)
  have h52 : r153409.Read 98305 8192 ⟨-174,-790416,270,814880,-703243221879,-703239056563⟩ := r153409.check 13 (by decide +kernel)
  have h53 : r153409.Read 106497 8192 ⟨30,390748,230,588230,120907929899,120911239159⟩ := r153409.check 13 (by decide +kernel)
  have h54 : r153409.Read 114689 8192 ⟨208,671902,240,690042,752441151361,752443825017⟩ := r153409.check 13 (by decide +kernel)
  have h55 : r153409.Read 122881 8192 ⟨150,856302,292,1109286,525747463981,525749655789⟩ := r153409.check 13 (by decide +kernel)
  have h56 : r153409.Read 131073 16384 ⟨28,150848,242,491190,90071436201,90085210011⟩ := r153409.check 14 (by decide +kernel)
  have h57 : r153409.Read 147457 16384 ⟨-100,-240990,326,1162638,-296990795384,-296980916764⟩ := r153409.check 14 (by decide +kernel)
  have h58 : r153409.Read 163841 16384 ⟨80,676602,330,1183642,228654095017,228661426379⟩ := r153409.check 14 (by decide +kernel)
  have h59 : r153409.Read 180225 16384 ⟨62,8190,318,1181616,163128092227,163133688093⟩ := r153409.check 14 (by decide +kernel)
  have h60 : r153409.Read 196609 16384 ⟨62,957730,268,1372710,162577479700,162581851898⟩ := r153409.check 14 (by decide +kernel)
  have h61 : r153409.Read 212993 16384 ⟨-52,-922782,272,1170070,-130820668952,-130817184676⟩ := r153409.check 14 (by decide +kernel)
  have h62 : r153409.Read 229377 16384 ⟨-286,-2139244,392,2310696,-672530988167,-672528164589⟩ := r153409.check 14 (by decide +kernel)
  have h63 : r153409.Read 245761 16384 ⟨-134,-1114578,378,1895192,-303929299365,-303926976767⟩ := r153409.check 14 (by decide +kernel)
  have h64 : r153409.Read 262145 32768 ⟨-72,-1020980,352,1344404,-154242891603,-154228436501⟩ := r153409.check 15 (by decide +kernel)
  have h65 : r153409.Read 294913 32768 ⟨200,3699768,542,4683406,406543562202,406554015282⟩ := r153409.check 15 (by decide +kernel)
  have h66 : r153409.Read 327681 32768 ⟨-124,-3019304,430,3479648,-240876806377,-240868980303⟩ := r153409.check 15 (by decide +kernel)
  have h67 : r153409.Read 360449 32768 ⟨-392,-7761714,704,8590326,-720192360876,-720186332104⟩ := r153409.check 15 (by decide +kernel)
  have h68 : r153409.Read 393217 32768 ⟨102,-388766,454,4506512,173900022693,173904778065⟩ := r153409.check 15 (by decide +kernel)
  have h69 : r153409.Read 425985 32768 ⟨-28,171524,338,1294766,-45903023905,-45899196685⟩ := r153409.check 15 (by decide +kernel)
  have h70 : r153409.Read 458753 32768 ⟨224,255594,404,1550328,357170415265,357173548647⟩ := r153409.check 15 (by decide +kernel)
  have h71 : r153409.Read 491521 32768 ⟨22,2144022,646,7448222,37335825989,37338428679⟩ := r153409.check 15 (by decide +kernel)
  have h72 : r153409.Read 524289 89349 ⟨86,9089212,574,9960140,134181448695,134202540897⟩ := r153409.check 17 (by decide +kernel)
  exact (r153409.glue (r153409.glue (r153409.glue (r153409.glue (r153409.glue (r153409.glue (r153409.glue (r153409.glue (r153409.glue (r153409.glue (r153409.glue (r153409.glue h0 h1) (r153409.glue h2 h3)) (r153409.glue (r153409.glue h4 h5) (r153409.glue h6 h7))) (r153409.glue (r153409.glue (r153409.glue h8 h9) (r153409.glue h10 h11)) (r153409.glue (r153409.glue h12 h13) (r153409.glue h14 h15)))) (r153409.glue (r153409.glue (r153409.glue h16 h17) (r153409.glue h18 h19)) (r153409.glue (r153409.glue h20 h21) (r153409.glue h22 h23)))) (r153409.glue (r153409.glue (r153409.glue h24 h25) (r153409.glue h26 h27)) (r153409.glue (r153409.glue h28 h29) (r153409.glue h30 h31)))) (r153409.glue (r153409.glue (r153409.glue h32 h33) (r153409.glue h34 h35)) (r153409.glue (r153409.glue h36 h37) (r153409.glue h38 h39)))) (r153409.glue (r153409.glue (r153409.glue h40 h41) (r153409.glue h42 h43)) (r153409.glue (r153409.glue h44 h45) (r153409.glue h46 h47)))) (r153409.glue (r153409.glue (r153409.glue h48 h49) (r153409.glue h50 h51)) (r153409.glue (r153409.glue h52 h53) (r153409.glue h54 h55)))) (r153409.glue (r153409.glue (r153409.glue h56 h57) (r153409.glue h58 h59)) (r153409.glue (r153409.glue h60 h61) (r153409.glue h62 h63)))) (r153409.glue (r153409.glue (r153409.glue h64 h65) (r153409.glue h66 h67)) (r153409.glue (r153409.glue h68 h69) (r153409.glue h70 h71)))) h72)
theorem prod153409 :
    let u := qFast prime20 (crop (maskOf 20000 xs153409) 20001) 15
    461119661203061*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 461119661205323*u.2 := by decide +kernel
theorem interval153409 : (7208285:ℝ)/1000000 ≤ hardyLittlewoodConst 153409 ∧ hardyLittlewoodConst 153409 ≤ (7209190:ℝ)/1000000 := by
  apply checked_record (k:=153409) (D:=613637) (T:=12) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(63965962421625:ℝ)/scale) (u:=(63967579631513:ℝ)/scale)
    xs153409 ⟨76704, rfl⟩ rfl rfl scan153409 (by decide) (by decide) prime20_ok
    461119661203061 461119661205323 prod153409
  all_goals norm_num [scale]
def xs169933 : List Factor := [f679733]
def r169933 : Row := ⟨169933,679733,4,128,xs169933,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan169933 : r169933.Read 1 679733 ⟨0,0,4938,232470962,62782765892992,62912765864722⟩ := by
  have h0 : r169933.Read 1 512 ⟨4,3728,38,6471,62229725947515,62232947116033⟩ := r169933.check 9 (by decide +kernel)
  have h1 : r169933.Read 513 512 ⟨16,5476,38,6636,7332871119640,7340151873112⟩ := r169933.check 9 (by decide +kernel)
  have h2 : r169933.Read 1025 1024 ⟨-24,-7304,50,14904,-4224890899890,-4214958330566⟩ := r169933.check 10 (by decide +kernel)
  have h3 : r169933.Read 2049 2048 ⟨-18,-11296,78,40404,-1299226507079,-1287811287895⟩ := r169933.check 11 (by decide +kernel)
  have h4 : r169933.Read 4097 4096 ⟨-62,-121870,130,130758,-3223742835434,-3211546944094⟩ := r169933.check 12 (by decide +kernel)
  have h5 : r169933.Read 8193 8192 ⟨76,354402,218,384228,2062570340453,2075166475395⟩ := r169933.check 13 (by decide +kernel)
  have h6 : r169933.Read 16385 16384 ⟨-80,-729680,400,1300772,-1123847731805,-1111048602509⟩ := r169933.check 14 (by decide +kernel)
  have h7 : r169933.Read 32769 32768 ⟨128,2367848,566,3228352,906481297256,919385487644⟩ := r169933.check 15 (by decide +kernel)
  have h8 : r169933.Read 65537 65536 ⟨14,-957516,852,6852178,-21403236096,-8426957220⟩ := r169933.check 16 (by decide +kernel)
  have h9 : r169933.Read 131073 131072 ⟨180,39403882,1884,50146612,613460144143,626581115235⟩ := r169933.check 17 (by decide +kernel)
  have h10 : r169933.Read 262145 131072 ⟨-282,-27431732,2612,45659004,-442830808926,-432807074264⟩ := r169933.check 17 (by decide +kernel)
  have h11 : r169933.Read 393217 131072 ⟨-262,-37077916,2842,60506792,-333288958916,-329645635330⟩ := r169933.check 17 (by decide +kernel)
  have h12 : r169933.Read 524289 131072 ⟨306,33526398,4628,51725018,302841824691,309936481343⟩ := r169933.check 17 (by decide +kernel)
  have h13 : r169933.Read 655361 24373 ⟨4,1105232,4228,18267300,4046197440,4842147838⟩ := r169933.check 17 (by decide +kernel)
  exact (r169933.glue (r169933.glue (r169933.glue (r169933.glue (r169933.glue (r169933.glue (r169933.glue (r169933.glue (r169933.glue (r169933.glue (r169933.glue h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) (r169933.glue h10 h11)) (r169933.glue h12 h13))
theorem prod169933 :
    let u := qFast prime20 (crop (maskOf 20000 xs169933) 20001) 15
    461477107249792*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 461477107252055*u.2 := by decide +kernel
theorem interval169933 : (7333791:ℝ)/1000000 ≤ hardyLittlewoodConst 169933 ∧ hardyLittlewoodConst 169933 ≤ (7351783:ℝ)/1000000 := by
  apply checked_record (k:=169933) (D:=679733) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(62773914505912:ℝ)/scale) (u:=(62921617251802:ℝ)/scale)
    xs169933 ⟨84966, rfl⟩ rfl rfl scan169933 (by decide) (by decide) prime20_ok
    461477107249792 461477107252055 prod169933
  all_goals norm_num [scale]
def xs211999 : List Factor := [f847997]
def r211999 : Row := ⟨211999,847997,4,128,xs211999,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan211999 : r211999.Read 1 847997 ⟨0,0,5370,279654022,61473653837776,61607334715500⟩ := by
  have h0 : r211999.Read 1 512 ⟨-4,2272,56,8525,57474652247184,57477873415702⟩ := r211999.check 9 (by decide +kernel)
  have h1 : r211999.Read 513 512 ⟨28,6160,62,9556,10215568511910,10222849265382⟩ := r211999.check 9 (by decide +kernel)
  have h2 : r211999.Read 1025 1024 ⟨-6,-7968,76,18362,-1600871768092,-1590939198768⟩ := r211999.check 10 (by decide +kernel)
  have h3 : r211999.Read 2049 2048 ⟨-42,-25810,118,75646,-3660165649352,-3648750430680⟩ := r211999.check 11 (by decide +kernel)
  have h4 : r211999.Read 4097 4096 ⟨-8,-88546,162,180462,-750088314434,-737892427228⟩ := r211999.check 12 (by decide +kernel)
  have h5 : r211999.Read 8193 8192 ⟨-62,-175408,218,386038,-1510081254637,-1497485150547⟩ := r211999.check 13 (by decide +kernel)
  have h6 : r211999.Read 16385 16384 ⟨122,775578,360,1139866,1494898484437,1507697376691⟩ := r211999.check 14 (by decide +kernel)
  have h7 : r211999.Read 32769 32768 ⟨-84,-2718226,578,3229548,-766662773251,-753760288813⟩ := r211999.check 15 (by decide +kernel)
  have h8 : r211999.Read 65537 65536 ⟨182,5708136,954,9768942,641615670622,654580897182⟩ := r211999.check 16 (by decide +kernel)
  have h9 : r211999.Read 131073 131072 ⟨288,18671962,1660,26831470,548870185358,561930971768⟩ := r211999.check 17 (by decide +kernel)
  have h10 : r211999.Read 262145 131072 ⟨-492,-20274932,2712,32437740,-626153409834,-616281193586⟩ := r211999.check 17 (by decide +kernel)
  have h11 : r211999.Read 393217 131072 ⟨-320,5585516,2638,30201360,-299066992221,-295524669147⟩ := r211999.check 17 (by decide +kernel)
  have h12 : r211999.Read 524289 131072 ⟨80,-3221682,4494,31717622,58660721666,65472363902⟩ := r211999.check 17 (by decide +kernel)
  have h13 : r211999.Read 655361 131072 ⟨384,30997290,4892,56727482,299578803529,303412256943⟩ := r211999.check 17 (by decide +kernel)
  have h14 : r211999.Read 786433 61565 ⟨-66,-1411680,4344,20569978,-47100625109,-45848473301⟩ := r211999.check 17 (by decide +kernel)
  exact (r211999.glue (r211999.glue (r211999.glue (r211999.glue (r211999.glue (r211999.glue (r211999.glue (r211999.glue (r211999.glue (r211999.glue (r211999.glue h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) (r211999.glue h10 h11)) (r211999.glue (r211999.glue h12 h13) h14))
theorem prod211999 :
    let u := qFast prime20 (crop (maskOf 20000 xs211999) 20001) 15
    461352368892081*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 461352368894344*u.2 := by decide +kernel
theorem interval211999 : (7487388:ℝ)/1000000 ≤ hardyLittlewoodConst 211999 ∧ hardyLittlewoodConst 211999 ≤ (7506091:ℝ)/1000000 := by
  apply checked_record (k:=211999) (D:=847997) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(61466812329396:ℝ)/scale) (u:=(61614176223880:ℝ)/scale)
    xs211999 ⟨105999, rfl⟩ rfl rfl scan211999 (by decide) (by decide) prime20_ok
    461352368892081 461352368894344 prod211999
  all_goals norm_num [scale]
def xs249439 : List Factor := [f479,f2083]
def r249439 : Row := ⟨249439,997757,4,512,xs249439,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan249439 : r249439.Read 1 997757 ⟨0,0,2556,435945595,60955905648870,60962698001518⟩ := by
  have h0 : r249439.Read 1 256 ⟨12,808,26,1096,65714574949958,65714574953030⟩ := r249439.check 8 (by decide +kernel)
  have h1 : r249439.Read 257 256 ⟨-11,-1014,37,2814,-8320976009445,-8320976006373⟩ := r249439.check 8 (by decide +kernel)
  have h2 : r249439.Read 513 256 ⟨0,4006,46,6204,2900858988254,2900858991326⟩ := r249439.check 8 (by decide +kernel)
  have h3 : r249439.Read 769 256 ⟨29,3851,35,3891,9185886751013,9185886754085⟩ := r249439.check 8 (by decide +kernel)
  have h4 : r249439.Read 1025 512 ⟨3,-8676,69,16527,-1058552530423,-1058403397013⟩ := r249439.check 9 (by decide +kernel)
  have h5 : r249439.Read 1537 512 ⟨-39,-13493,53,13894,-6504908328188,-6504856129618⟩ := r249439.check 9 (by decide +kernel)
  have h6 : r249439.Read 2049 1024 ⟨-9,21039,103,50721,224711781054,225047743142⟩ := r249439.check 10 (by decide +kernel)
  have h7 : r249439.Read 3073 1024 ⟨18,28547,68,33241,1854018311949,1854135856299⟩ := r249439.check 10 (by decide +kernel)
  have h8 : r249439.Read 4097 2048 ⟨-9,-68033,145,126021,-1173065922098,-1172608358342⟩ := r249439.check 11 (by decide +kernel)
  have h9 : r249439.Read 6145 2048 ⟨-46,-138260,160,179750,-2345081741117,-2344921682361⟩ := r249439.check 11 (by decide +kernel)
  have h10 : r249439.Read 8193 4096 ⟨-66,-32185,144,160103,-1563586529932,-1563061103252⟩ := r249439.check 12 (by decide +kernel)
  have h11 : r249439.Read 12289 4096 ⟨57,341822,207,424594,1461521808500,1461705588520⟩ := r249439.check 12 (by decide +kernel)
  have h12 : r249439.Read 16385 8192 ⟨37,93634,185,314548,468760297872,469321428054⟩ := r249439.check 13 (by decide +kernel)
  have h13 : r249439.Read 24577 8192 ⟨-35,-559329,216,726028,-503074786349,-502878524811⟩ := r249439.check 13 (by decide +kernel)
  have h14 : r249439.Read 32769 16384 ⟨-18,41543,294,1055765,-77210514773,-76631060141⟩ := r249439.check 14 (by decide +kernel)
  have h15 : r249439.Read 49153 16384 ⟨36,1065159,277,1510443,259980937831,260183623777⟩ := r249439.check 14 (by decide +kernel)
  have h16 : r249439.Read 65537 32768 ⟨89,898488,444,3535398,311827648850,312416601482⟩ := r249439.check 15 (by decide +kernel)
  have h17 : r249439.Read 98305 32768 ⟨69,-2868200,499,5463320,113433950583,113640092555⟩ := r249439.check 15 (by decide +kernel)
  have h18 : r249439.Read 131073 65536 ⟨-29,-3394675,526,6344744,-84024419450,-83429242756⟩ := r249439.check 16 (by decide +kernel)
  have h19 : r249439.Read 196609 65536 ⟨314,20417329,898,23567723,587404464494,587613565810⟩ := r249439.check 16 (by decide +kernel)
  have h20 : r249439.Read 262145 131072 ⟨-112,6309215,1009,16882774,-109793660747,-109187611323⟩ := r249439.check 17 (by decide +kernel)
  have h21 : r249439.Read 393217 131072 ⟨-185,-37229502,1304,49245355,-226438262754,-226221896964⟩ := r249439.check 17 (by decide +kernel)
  have h22 : r249439.Read 524289 131072 ⟨-727,-37809499,1877,40172788,-603764694832,-603352340002⟩ := r249439.check 17 (by decide +kernel)
  have h23 : r249439.Read 655361 131072 ⟨234,24048363,1724,39024288,178135279797,178365935245⟩ := r249439.check 17 (by decide +kernel)
  have h24 : r249439.Read 786433 131072 ⟨465,42374965,1798,49111317,311329876577,311473420559⟩ := r249439.check 17 (by decide +kernel)
  have h25 : r249439.Read 917505 80253 ⟨-77,-1838632,1424,7639553,-46061997754,-45999199410⟩ := r249439.check 17 (by decide +kernel)
  exact (r249439.glue (r249439.glue (r249439.glue (r249439.glue (r249439.glue (r249439.glue (r249439.glue (r249439.glue (r249439.glue (r249439.glue (r249439.glue (r249439.glue h0 h1) (r249439.glue h2 h3)) (r249439.glue h4 h5)) (r249439.glue h6 h7)) (r249439.glue h8 h9)) (r249439.glue h10 h11)) (r249439.glue h12 h13)) (r249439.glue h14 h15)) (r249439.glue h16 h17)) (r249439.glue h18 h19)) (r249439.glue h20 h21)) (r249439.glue (r249439.glue h22 h23) (r249439.glue h24 h25)))
theorem prod249439 :
    let u := qFast prime20 (crop (maskOf 20000 xs249439) 20001) 15
    461563014100152*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 461563014102413*u.2 := by decide +kernel
theorem interval249439 : (7569901:ℝ)/1000000 ≤ hardyLittlewoodConst 249439 ∧ hardyLittlewoodConst 249439 ≤ (7573417:ℝ)/1000000 := by
  apply checked_record (k:=249439) (D:=997757) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(60948201898355:ℝ)/scale) (u:=(60970401752033:ℝ)/scale)
    xs249439 ⟨124719, rfl⟩ rfl rfl scan249439 (by decide) (by decide) prime20_ok
    461563014100152 461563014102413 prod249439
  all_goals norm_num [scale]
def xs321889 : List Factor := [f59,f139,f157]
def r321889 : Row := ⟨321889,1287557,4,512,xs321889,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan321889 : r321889.Read 1 1287557 ⟨0,0,2673,403796198,60759346647696,60766546337450⟩ := by
  have h0 : r321889.Read 1 256 ⟨8,426,24,1068,60120428230950,60120428234022⟩ := r321889.check 8 (by decide +kernel)
  have h1 : r321889.Read 257 256 ⟨4,-546,30,2376,665612634922,665612637994⟩ := r321889.check 8 (by decide +kernel)
  have h2 : r321889.Read 513 256 ⟨10,3748,38,5658,6363052250444,6363052253516⟩ := r321889.check 8 (by decide +kernel)
  have h3 : r321889.Read 769 256 ⟨-4,2064,46,5290,-341776212227,-341776209155⟩ := r321889.check 8 (by decide +kernel)
  have h4 : r321889.Read 1025 512 ⟨-12,-4970,40,5451,-3098375939257,-3098226805847⟩ := r321889.check 9 (by decide +kernel)
  have h5 : r321889.Read 1537 512 ⟨3,-8040,60,15109,-332627814297,-332575615727⟩ := r321889.check 9 (by decide +kernel)
  have h6 : r321889.Read 2049 1024 ⟨4,-1592,63,10397,318187587642,318523549730⟩ := r321889.check 10 (by decide +kernel)
  have h7 : r321889.Read 3073 1024 ⟨-39,967,69,24125,-2614466037174,-2614348492824⟩ := r321889.check 10 (by decide +kernel)
  have h8 : r321889.Read 4097 2048 ⟨9,48210,99,67812,914146804135,914604367891⟩ := r321889.check 11 (by decide +kernel)
  have h9 : r321889.Read 6145 2048 ⟨15,-6781,76,39749,467743892196,467903950952⟩ := r321889.check 11 (by decide +kernel)
  have h10 : r321889.Read 8193 4096 ⟨-22,-264433,193,361889,-1227205641789,-1226680215109⟩ := r321889.check 12 (by decide +kernel)
  have h11 : r321889.Read 12289 4096 ⟨-108,-215309,154,218328,-2161109730344,-2160925950324⟩ := r321889.check 12 (by decide +kernel)
  have h12 : r321889.Read 16385 8192 ⟨11,587404,249,847418,534007274148,534568401258⟩ := r321889.check 13 (by decide +kernel)
  have h13 : r321889.Read 24577 8192 ⟨110,627642,201,650012,1186646728251,1186842986961⟩ := r321889.check 13 (by decide +kernel)
  have h14 : r321889.Read 32769 16384 ⟨38,-986967,420,2820349,44736779591,45316214309⟩ := r321889.check 14 (by decide +kernel)
  have h15 : r321889.Read 49153 16384 ⟨-102,-1858164,313,1983067,-629222722649,-629020055907⟩ := r321889.check 14 (by decide +kernel)
  have h16 : r321889.Read 65537 32768 ⟨-35,698332,483,5151181,-69501687667,-68912878395⟩ := r321889.check 15 (by decide +kernel)
  have h17 : r321889.Read 98305 32768 ⟨66,4601816,538,5872111,261128743677,261334755855⟩ := r321889.check 15 (by decide +kernel)
  have h18 : r321889.Read 131073 65536 ⟨217,5082331,586,7361025,427322993492,427917261184⟩ := r321889.check 16 (by decide +kernel)
  have h19 : r321889.Read 196609 65536 ⟨173,-7090616,1013,18030906,206348425852,206556768914⟩ := r321889.check 16 (by decide +kernel)
  have h20 : r321889.Read 262145 131072 ⟨93,14632329,905,21820740,139498026006,140099329394⟩ := r321889.check 17 (by decide +kernel)
  have h21 : r321889.Read 393217 131072 ⟨-334,8978951,1361,42197427,-266871103317,-266658216769⟩ := r321889.check 17 (by decide +kernel)
  have h22 : r321889.Read 524289 131072 ⟨19,-19036858,1481,25079977,-3850755621,-3448918839⟩ := r321889.check 17 (by decide +kernel)
  have h23 : r321889.Read 655361 131072 ⟨-492,-16998199,1554,18301944,-324109339012,-323886800102⟩ := r321889.check 17 (by decide +kernel)
  have h24 : r321889.Read 786433 131072 ⟨-133,-23022538,1817,47109709,-87624962357,-87487806921⟩ := r321889.check 17 (by decide +kernel)
  have h25 : r321889.Read 917505 131072 ⟨492,13731140,1664,22601081,262711148191,262802298813⟩ := r321889.check 17 (by decide +kernel)
  have h26 : r321889.Read 1048577 131072 ⟨-12,-4338100,2664,29727897,-7281840348,-7025024624⟩ := r321889.check 17 (by decide +kernel)
  have h27 : r321889.Read 1179649 107909 ⟨21,8845410,2499,15433604,11798914258,11956317200⟩ := r321889.check 17 (by decide +kernel)
  exact (r321889.glue (r321889.glue (r321889.glue (r321889.glue (r321889.glue (r321889.glue (r321889.glue (r321889.glue (r321889.glue (r321889.glue (r321889.glue (r321889.glue (r321889.glue h0 h1) (r321889.glue h2 h3)) (r321889.glue h4 h5)) (r321889.glue h6 h7)) (r321889.glue h8 h9)) (r321889.glue h10 h11)) (r321889.glue h12 h13)) (r321889.glue h14 h15)) (r321889.glue h16 h17)) (r321889.glue h18 h19)) (r321889.glue h20 h21)) (r321889.glue (r321889.glue h22 h23) (r321889.glue h24 h25))) (r321889.glue h26 h27))
theorem prod321889 :
    let u := qFast prime20 (crop (maskOf 20000 xs321889) 20001) 15
    461463100163691*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 461463100165951*u.2 := by decide +kernel
theorem interval321889 : (7593116:ℝ)/1000000 ≤ hardyLittlewoodConst 321889 ∧ hardyLittlewoodConst 321889 ≤ (7595848:ℝ)/1000000 := by
  apply checked_record (k:=321889) (D:=1287557) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(60755061667164:ℝ)/scale) (u:=(60770831317982:ℝ)/scale)
    xs321889 ⟨160944, rfl⟩ rfl rfl scan321889 (by decide) (by decide) prime20_ok
    461463100163691 461463100165951 prod321889
  all_goals norm_num [scale]
def xs328063 : List Factor := [f547,f2399]
def r328063 : Row := ⟨328063,1312253,4,128,xs328063,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan328063 : r328063.Read 1 1312253 ⟨0,0,5595,563062881,58545961352354,58682912695142⟩ := by
  have h0 : r328063.Read 1 512 ⟨18,5002,64,8491,63702309863466,63705531031984⟩ := r328063.check 9 (by decide +kernel)
  have h1 : r328063.Read 513 512 ⟨7,-674,61,11770,1391671538061,1398952291533⟩ := r328063.check 9 (by decide +kernel)
  have h2 : r328063.Read 1025 1024 ⟨4,3911,72,24295,992960792290,1002893361614⟩ := r328063.check 10 (by decide +kernel)
  have h3 : r328063.Read 2049 2048 ⟨-79,-101430,133,121632,-8438168154215,-8426752935799⟩ := r328063.check 11 (by decide +kernel)
  have h4 : r328063.Read 4097 4096 ⟨69,68085,127,119647,2932684962267,2944880846657⟩ := r328063.check 12 (by decide +kernel)
  have h5 : r328063.Read 8193 8192 ⟨-124,-481127,202,511577,-3131612820845,-3119016741253⟩ := r328063.check 13 (by decide +kernel)
  have h6 : r328063.Read 16385 16384 ⟨113,577224,385,1474618,1312138034038,1324936737028⟩ := r328063.check 14 (by decide +kernel)
  have h7 : r328063.Read 32769 32768 ⟨-142,-2844059,635,4394457,-1015107337907,-1002206253641⟩ := r328063.check 15 (by decide +kernel)
  have h8 : r328063.Read 65537 65536 ⟨131,8115770,1076,13921448,567830222438,580785914266⟩ := r328063.check 16 (by decide +kernel)
  have h9 : r328063.Read 131073 131072 ⟨239,5523623,1818,35548042,358534304926,371538650996⟩ := r328063.check 17 (by decide +kernel)
  have h10 : r328063.Read 262145 131072 ⟨197,28732975,2691,53175859,281918597100,291634827374⟩ := r328063.check 17 (by decide +kernel)
  have h11 : r328063.Read 393217 131072 ⟨-173,13504508,2726,42889851,-126023077250,-122592666732⟩ := r328063.check 17 (by decide +kernel)
  have h12 : r328063.Read 524289 131072 ⟨-215,-38623419,4681,63900208,-193042202750,-186563184566⟩ := r328063.check 17 (by decide +kernel)
  have h13 : r328063.Read 655361 131072 ⟨-241,-995932,4439,34113761,-154722820768,-151142429514⟩ := r328063.check 17 (by decide +kernel)
  have h14 : r328063.Read 786433 131072 ⟨-269,-44205628,4879,71521009,-175721420088,-173518463870⟩ := r328063.check 17 (by decide +kernel)
  have h15 : r328063.Read 917505 131072 ⟨190,940309,4441,29743694,98571838956,100033853446⟩ := r328063.check 17 (by decide +kernel)
  have h16 : r328063.Read 1048577 131072 ⟨344,30510947,4700,47930633,174083057699,175109348485⟩ := r328063.check 17 (by decide +kernel)
  have h17 : r328063.Read 1179649 131072 ⟨-113,-4136482,4454,26419590,-52014811148,-51262600034⟩ := r328063.check 17 (by decide +kernel)
  have h18 : r328063.Read 1310721 1533 ⟨44,37305,1024,1048576,19670786084,19671107168⟩ := r328063.check 17 (by decide +kernel)
  exact (r328063.glue (r328063.glue (r328063.glue (r328063.glue (r328063.glue (r328063.glue (r328063.glue (r328063.glue (r328063.glue (r328063.glue (r328063.glue (r328063.glue h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) (r328063.glue h10 h11)) (r328063.glue (r328063.glue h12 h13) (r328063.glue h14 h15))) (r328063.glue (r328063.glue h16 h17) h18))
theorem prod328063 :
    let u := qFast prime20 (crop (maskOf 20000 xs328063) 20001) 15
    461466644841100*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 461466644843361*u.2 := by decide +kernel
theorem interval328063 : (7862567:ℝ)/1000000 ≤ hardyLittlewoodConst 328063 ∧ hardyLittlewoodConst 328063 ≤ (7883295:ℝ)/1000000 := by
  apply checked_record (k:=328063) (D:=1312253) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(58540209055231:ℝ)/scale) (u:=(58688664992265:ℝ)/scale)
    xs328063 ⟨164031, rfl⟩ rfl rfl scan328063 (by decide) (by decide) prime20_ok
    461466644841100 461466644843361 prod328063
  all_goals norm_num [scale]
def xs349513 : List Factor := [f1398053]
def r349513 : Row := ⟨349513,1398053,4,128,xs349513,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan349513 : r349513.Read 1 1398053 ⟨0,0,6500,891688454,58049502500168,58186699141020⟩ := by
  have h0 : r349513.Read 1 512 ⟨6,2720,44,6569,55734234654677,55737455823195⟩ := r349513.check 9 (by decide +kernel)
  have h1 : r349513.Read 513 512 ⟨18,7362,44,7622,8748787540848,8756068294320⟩ := r349513.check 9 (by decide +kernel)
  have h2 : r349513.Read 1025 1024 ⟨-18,-12902,78,25460,-4001207019648,-3991274450324⟩ := r349513.check 10 (by decide +kernel)
  have h3 : r349513.Read 2049 2048 ⟨-20,21826,110,58652,-649584647079,-638169428663⟩ := r349513.check 11 (by decide +kernel)
  have h4 : r349513.Read 4097 4096 ⟨-16,-90348,174,173510,-1093582151570,-1081386267180⟩ := r349513.check 12 (by decide +kernel)
  have h5 : r349513.Read 8193 8192 ⟨-80,-216236,248,544118,-1828471133910,-1815875055880⟩ := r349513.check 13 (by decide +kernel)
  have h6 : r349513.Read 16385 16384 ⟨126,657524,330,1159460,1439063622569,1451862312987⟩ := r349513.check 14 (by decide +kernel)
  have h7 : r349513.Read 32769 32768 ⟨-164,-2761806,618,3208168,-1112036391106,-1099135400484⟩ := r349513.check 15 (by decide +kernel)
  have h8 : r349513.Read 65537 65536 ⟨266,7563556,914,8378588,879448656609,892403684987⟩ := r349513.check 16 (by decide +kernel)
  have h9 : r349513.Read 131073 131072 ⟨-92,-10552730,1774,23896148,-236460344212,-223460201202⟩ := r349513.check 17 (by decide +kernel)
  have h10 : r349513.Read 262145 131072 ⟨438,51152118,3050,69772144,581796973387,591500660867⟩ := r349513.check 17 (by decide +kernel)
  have h11 : r349513.Read 393217 131072 ⟨92,15075758,2550,26087146,95228894197,98649732127⟩ := r349513.check 17 (by decide +kernel)
  have h12 : r349513.Read 524289 131072 ⟨-716,-59170616,4924,77853058,-560979318480,-554530218788⟩ := r349513.check 17 (by decide +kernel)
  have h13 : r349513.Read 655361 131072 ⟨138,24887390,4676,51763232,99387983733,102944628749⟩ := r349513.check 17 (by decide +kernel)
  have h14 : r349513.Read 786433 131072 ⟨-748,-41196856,4840,58893702,-437929479410,-435745669536⟩ := r349513.check 17 (by decide +kernel)
  have h15 : r349513.Read 917505 131072 ⟨232,32595856,4618,51997434,129534407157,130980770589⟩ := r349513.check 17 (by decide +kernel)
  have h16 : r349513.Read 1048577 131072 ⟨348,33938856,4964,56563870,173113214219,174126555667⟩ := r349513.check 17 (by decide +kernel)
  have h17 : r349513.Read 1179649 131072 ⟨188,22387276,4928,56942948,87484594240,88225976202⟩ := r349513.check 17 (by decide +kernel)
  have h18 : r349513.Read 1310721 87333 ⟨2,4759518,4406,24972730,1672443947,2057393387⟩ := r349513.check 17 (by decide +kernel)
  exact (r349513.glue (r349513.glue (r349513.glue (r349513.glue (r349513.glue (r349513.glue (r349513.glue (r349513.glue (r349513.glue (r349513.glue (r349513.glue (r349513.glue h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) (r349513.glue h10 h11)) (r349513.glue (r349513.glue h12 h13) (r349513.glue h14 h15))) (r349513.glue (r349513.glue h16 h17) h18))
theorem prod349513 :
    let u := qFast prime20 (crop (maskOf 20000 xs349513) 20001) 15
    461775346675168*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 461775346677431*u.2 := by decide +kernel
theorem interval349513 : (7934606:ℝ)/1000000 ≤ hardyLittlewoodConst 349513 ∧ hardyLittlewoodConst 349513 ≤ (7956353:ℝ)/1000000 := by
  apply checked_record (k:=349513) (D:=1398053) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(58041476753485:ℝ)/scale) (u:=(58194724887703:ℝ)/scale)
    xs349513 ⟨174756, rfl⟩ rfl rfl scan349513 (by decide) (by decide) prime20_ok
    461775346675168 461775346677431 prod349513
  all_goals norm_num [scale]
def xs501229 : List Factor := [f2004917]
def r501229 : Row := ⟨501229,2004917,4,128,xs501229,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan501229 : r501229.Read 1 2004917 ⟨0,0,6144,1303089268,57536318115284,57674350911740⟩ := by
  have h0 : r501229.Read 1 512 ⟨8,1900,28,2637,55458494522039,55461715690557⟩ := r501229.check 9 (by decide +kernel)
  have h1 : r501229.Read 513 512 ⟨16,7080,42,9244,7669828873973,7677109627445⟩ := r501229.check 9 (by decide +kernel)
  have h2 : r501229.Read 1025 1024 ⟨-14,-9232,48,11134,-2892178136160,-2882245566836⟩ := r501229.check 10 (by decide +kernel)
  have h3 : r501229.Read 2049 2048 ⟨-6,-6830,66,22332,-763277037359,-751861818943⟩ := r501229.check 11 (by decide +kernel)
  have h4 : r501229.Read 4097 4096 ⟨2,17514,116,83318,213704885990,225900769868⟩ := r501229.check 12 (by decide +kernel)
  have h5 : r501229.Read 8193 8192 ⟨-134,-551086,264,647904,-3309920499959,-3297324426793⟩ := r501229.check 13 (by decide +kernel)
  have h6 : r501229.Read 16385 16384 ⟨148,909774,394,1711064,1709959569883,1722758220723⟩ := r501229.check 14 (by decide +kernel)
  have h7 : r501229.Read 32769 32768 ⟨-146,-3825488,644,4991370,-1143999522944,-1131098834262⟩ := r501229.check 15 (by decide +kernel)
  have h8 : r501229.Read 65537 65536 ⟨126,5017586,1086,13359810,448902882858,461855729862⟩ := r501229.check 16 (by decide +kernel)
  have h9 : r501229.Read 131073 131072 ⟨158,-5129210,1742,28832742,144210945573,157196780607⟩ := r501229.check 17 (by decide +kernel)
  have h10 : r501229.Read 262145 131072 ⟨-92,-8518120,2608,26637948,-109070694965,-99411519311⟩ := r501229.check 17 (by decide +kernel)
  have h11 : r501229.Read 393217 131072 ⟨456,64780578,2978,78736258,431893558599,435279185023⟩ := r501229.check 17 (by decide +kernel)
  have h12 : r501229.Read 524289 131072 ⟨164,6667158,4442,27897474,106447236878,112782837180⟩ := r501229.check 17 (by decide +kernel)
  have h13 : r501229.Read 655361 131072 ⟨-208,2469246,4518,39886062,-115490988407,-112026912561⟩ := r501229.check 17 (by decide +kernel)
  have h14 : r501229.Read 786433 131072 ⟨-578,-53537382,4920,74317364,-313586322128,-311478963182⟩ := r501229.check 17 (by decide +kernel)
  have h15 : r501229.Read 917505 131072 ⟨292,7295718,4654,47412940,134617326895,135999847733⟩ := r501229.check 17 (by decide +kernel)
  have h16 : r501229.Read 1048577 131072 ⟨-206,-18477918,4504,37845550,-91954613266,-90995113488⟩ := r501229.check 17 (by decide +kernel)
  have h17 : r501229.Read 1179649 131072 ⟨-756,-67256114,4996,86910350,-310678799741,-309983227323⟩ := r501229.check 17 (by decide +kernel)
  have h18 : r501229.Read 1310721 131072 ⟨232,11199884,4578,33438316,86697529032,87219585828⟩ := r501229.check 17 (by decide +kernel)
  have h19 : r501229.Read 1441793 131072 ⟨6,-4428656,4382,30461412,1192973086,1596040458⟩ := r501229.check 17 (by decide +kernel)
  have h20 : r501229.Read 1572865 131072 ⟨308,47289428,4926,77374240,107025938549,107344525179⟩ := r501229.check 17 (by decide +kernel)
  have h21 : r501229.Read 1703937 131072 ⟨142,22888658,4920,60874676,46775686695,47032522833⟩ := r501229.check 17 (by decide +kernel)
  have h22 : r501229.Read 1835009 131072 ⟨206,21338722,4572,46437778,63286126317,63496696671⟩ := r501229.check 17 (by decide +kernel)
  have h23 : r501229.Read 1966081 38837 ⟨-124,-2664982,4300,19336622,-36563326154,-36510765528⟩ := r501229.check 17 (by decide +kernel)
  exact (r501229.glue (r501229.glue (r501229.glue (r501229.glue (r501229.glue (r501229.glue (r501229.glue (r501229.glue (r501229.glue (r501229.glue (r501229.glue (r501229.glue h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) (r501229.glue h10 h11)) (r501229.glue (r501229.glue h12 h13) (r501229.glue h14 h15))) (r501229.glue (r501229.glue (r501229.glue h16 h17) (r501229.glue h18 h19)) (r501229.glue (r501229.glue h20 h21) (r501229.glue h22 h23))))
theorem prod501229 :
    let u := qFast prime20 (crop (maskOf 20000 xs501229) 20001) 15
    461741397568480*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 461741397570743*u.2 := by decide +kernel
theorem interval501229 : (8004817:ℝ)/1000000 ≤ hardyLittlewoodConst 501229 ∧ hardyLittlewoodConst 501229 ≤ (8026414:ℝ)/1000000 := by
  apply checked_record (k:=501229) (D:=2004917) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(57530615146188:ℝ)/scale) (u:=(57680053880836:ℝ)/scale)
    xs501229 ⟨250614, rfl⟩ rfl rfl scan501229 (by decide) (by decide) prime20_ok
    461741397568480 461741397570743 prod501229
  all_goals norm_num [scale]
def xs752293 : List Factor := [f37,f167,f487]
def r752293 : Row := ⟨752293,3009173,4,128,xs752293,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan752293 : r752293.Read 1 3009173 ⟨0,0,7419,2549291963,56193275392216,56331660007892⟩ := by
  have h0 : r752293.Read 1 512 ⟨3,2703,50,7004,52937728522450,52940949690968⟩ := r752293.check 9 (by decide +kernel)
  have h1 : r752293.Read 513 512 ⟨8,3698,32,4454,4139551107012,4146831860484⟩ := r752293.check 9 (by decide +kernel)
  have h2 : r752293.Read 1025 1024 ⟨6,2568,36,7266,914358486354,924291055678⟩ := r752293.check 10 (by decide +kernel)
  have h3 : r752293.Read 2049 2048 ⟨19,16084,59,22658,1788749532713,1800164751129⟩ := r752293.check 11 (by decide +kernel)
  have h4 : r752293.Read 4097 4096 ⟨-31,-21021,85,42385,-1229042878073,-1216846994451⟩ := r752293.check 12 (by decide +kernel)
  have h5 : r752293.Read 8193 8192 ⟨-102,-668909,260,712207,-2889683448933,-2877087377559⟩ := r752293.check 13 (by decide +kernel)
  have h6 : r752293.Read 16385 16384 ⟨27,689622,327,949820,526124642729,538923278969⟩ := r752293.check 14 (by decide +kernel)
  have h7 : r752293.Read 32769 32768 ⟨-2,-1583139,638,2865969,-190624575860,-177723999986⟩ := r752293.check 15 (by decide +kernel)
  have h8 : r752293.Read 65537 65536 ⟨-86,-319464,910,8407041,-217593014075,-204641008597⟩ := r752293.check 16 (by decide +kernel)
  have h9 : r752293.Read 131073 131072 ⟨272,8271190,1575,26165502,386979552255,399959538783⟩ := r752293.check 17 (by decide +kernel)
  have h10 : r752293.Read 262145 131072 ⟨76,-16586946,2517,27541221,21097501158,30737163320⟩ := r752293.check 17 (by decide +kernel)
  have h11 : r752293.Read 393217 131072 ⟨-263,-2034356,2577,23637413,-183907602627,-180538390777⟩ := r752293.check 17 (by decide +kernel)
  have h12 : r752293.Read 524289 131072 ⟨684,44773653,4991,62788935,425935204991,432214972147⟩ := r752293.check 17 (by decide +kernel)
  have h13 : r752293.Read 655361 131072 ⟨3,18743847,4663,48571464,10531158152,13947450306⟩ := r752293.check 17 (by decide +kernel)
  have h14 : r752293.Read 786433 131072 ⟨43,6225378,4354,27523319,20609585934,22675744798⟩ := r752293.check 17 (by decide +kernel)
  have h15 : r752293.Read 917505 131072 ⟨322,32987181,4832,59049127,140067431860,141414187952⟩ := r752293.check 17 (by decide +kernel)
  have h16 : r752293.Read 1048577 131072 ⟨-421,-25475104,4681,44875035,-163431612012,-162503351064⟩ := r752293.check 17 (by decide +kernel)
  have h17 : r752293.Read 1179649 131072 ⟨-391,-51015452,4937,79779212,-145717400122,-145049268196⟩ := r752293.check 17 (by decide +kernel)
  have h18 : r752293.Read 1310721 131072 ⟨-369,-39390644,4709,58775762,-126155727656,-125657900590⟩ := r752293.check 17 (by decide +kernel)
  have h19 : r752293.Read 1441793 131072 ⟨456,27818439,4543,44612710,142347781933,142729351813⟩ := r752293.check 17 (by decide +kernel)
  have h20 : r752293.Read 1572865 131072 ⟨-346,-17821744,4768,49705450,-101849067310,-101549638796⟩ := r752293.check 17 (by decide +kernel)
  have h21 : r752293.Read 1703937 131072 ⟨-470,-12523523,4773,45784585,-129831805354,-129592112870⟩ := r752293.check 17 (by decide +kernel)
  have h22 : r752293.Read 1835009 131072 ⟨-319,-31178896,4899,54665113,-86181559453,-85986388831⟩ := r752293.check 17 (by decide +kernel)
  have h23 : r752293.Read 1966081 131072 ⟨187,-2177830,4545,37177862,46307411582,46468690382⟩ := r752293.check 17 (by decide +kernel)
  have h24 : r752293.Read 2097153 131072 ⟨83,4605822,4498,31518419,20128611378,20263610954⟩ := r752293.check 17 (by decide +kernel)
  have h25 : r752293.Read 2228225 131072 ⟨-8,-18813725,4846,62086742,-3216625709,-3102334893⟩ := r752293.check 17 (by decide +kernel)
  have h26 : r752293.Read 2359297 131072 ⟨744,49784072,4904,67288977,168013864305,168111600645⟩ := r752293.check 17 (by decide +kernel)
  have h27 : r752293.Read 2490369 131072 ⟨-338,-40796595,4964,77296485,-74771046960,-74686714220⟩ := r752293.check 17 (by decide +kernel)
  have h28 : r752293.Read 2621441 131072 ⟨88,30050209,4875,73002096,19806174668,19879529936⟩ := r752293.check 17 (by decide +kernel)
  have h29 : r752293.Read 2752513 131072 ⟨243,30309472,4716,52022228,50216275150,50280546566⟩ := r752293.check 17 (by decide +kernel)
  have h30 : r752293.Read 2883585 125589 ⟨-118,-5442332,4479,30148872,-23271088264,-23217536108⟩ := r752293.check 17 (by decide +kernel)
  exact (r752293.glue (r752293.glue (r752293.glue (r752293.glue (r752293.glue (r752293.glue (r752293.glue (r752293.glue (r752293.glue (r752293.glue (r752293.glue (r752293.glue (r752293.glue h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) (r752293.glue h10 h11)) (r752293.glue (r752293.glue h12 h13) (r752293.glue h14 h15))) (r752293.glue (r752293.glue (r752293.glue h16 h17) (r752293.glue h18 h19)) (r752293.glue (r752293.glue h20 h21) (r752293.glue h22 h23)))) (r752293.glue (r752293.glue (r752293.glue h24 h25) (r752293.glue h26 h27)) (r752293.glue (r752293.glue h28 h29) h30)))
theorem prod752293 :
    let u := qFast prime20 (crop (maskOf 20000 xs752293) 20001) 15
    461779966657752*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 461779966660012*u.2 := by decide +kernel
theorem interval752293 : (8196390:ℝ)/1000000 ≤ hardyLittlewoodConst 752293 ∧ hardyLittlewoodConst 752293 ≤ (8218844:ℝ)/1000000 := by
  apply checked_record (k:=752293) (D:=3009173) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(56188322658657:ℝ)/scale) (u:=(56336612741451:ℝ)/scale)
    xs752293 ⟨376146, rfl⟩ rfl rfl scan752293 (by decide) (by decide) prime20_ok
    461779966657752 461779966660012 prod752293
  all_goals norm_num [scale]
def xs1354363 : List Factor := [f41,f229,f577]
def r1354363 : Row := ⟨1354363,5417453,4,128,xs1354363,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan1354363 : r1354363.Read 1 5417453 ⟨0,0,8177,5513906623,53265417167859,53403945196691⟩ := by
  have h0 : r1354363.Read 1 512 ⟨16,2917,35,3924,54234824484491,54238045653009⟩ := r1354363.check 9 (by decide +kernel)
  have h1 : r1354363.Read 513 512 ⟨-7,-61,34,3749,-1404896378589,-1397615625117⟩ := r1354363.check 9 (by decide +kernel)
  have h2 : r1354363.Read 1025 1024 ⟨11,3543,51,12603,1703720026123,1713652595447⟩ := r1354363.check 10 (by decide +kernel)
  have h3 : r1354363.Read 2049 2048 ⟨33,33477,87,41503,3080036709597,3091451928013⟩ := r1354363.check 11 (by decide +kernel)
  have h4 : r1354363.Read 4097 4096 ⟨-61,-115951,149,131081,-2770849484109,-2758653600487⟩ := r1354363.check 12 (by decide +kernel)
  have h5 : r1354363.Read 8193 8192 ⟨-43,-207889,188,394825,-1170777799992,-1158181729130⟩ := r1354363.check 13 (by decide +kernel)
  have h6 : r1354363.Read 16385 16384 ⟨41,-128273,270,704322,336643585743,349442217119⟩ := r1354363.check 14 (by decide +kernel)
  have h7 : r1354363.Read 32769 32768 ⟨-205,-3206881,518,3671851,-1307120152861,-1294219617377⟩ := r1354363.check 15 (by decide +kernel)
  have h8 : r1354363.Read 65537 65536 ⟨202,5227113,893,8261868,615482872331,628434568749⟩ := r1354363.check 16 (by decide +kernel)
  have h9 : r1354363.Read 131073 131072 ⟨-283,-16930996,1693,25700915,-466707543199,-453729812283⟩ := r1354363.check 17 (by decide +kernel)
  have h10 : r1354363.Read 262145 131072 ⟨39,26611015,2944,64826824,100284476084,109916136170⟩ := r1354363.check 17 (by decide +kernel)
  have h11 : r1354363.Read 393217 131072 ⟨441,33989024,2685,40517719,315252842212,318614933976⟩ := r1354363.check 17 (by decide +kernel)
  have h12 : r1354363.Read 524289 131072 ⟨-304,-42864290,4745,61213228,-194527590256,-188273309232⟩ := r1354363.check 17 (by decide +kernel)
  have h13 : r1354363.Read 655361 131072 ⟨394,40402137,4721,59772086,194913581083,198307005699⟩ := r1354363.check 17 (by decide +kernel)
  have h14 : r1354363.Read 786433 131072 ⟨-361,1729912,4550,34348101,-141189697554,-139144134056⟩ := r1354363.check 17 (by decide +kernel)
  have h15 : r1354363.Read 917505 131072 ⟨187,5186181,4455,35067239,66465175928,67793317868⟩ := r1354363.check 17 (by decide +kernel)
  have h16 : r1354363.Read 1048577 131072 ⟨732,74475748,5140,95214444,251539531448,252450913578⟩ := r1354363.check 17 (by decide +kernel)
  have h17 : r1354363.Read 1179649 131072 ⟨193,23028994,4514,41257156,61061712237,61714491797⟩ := r1354363.check 17 (by decide +kernel)
  have h18 : r1354363.Read 1310721 131072 ⟨-201,-3441216,4513,36774269,-55964288840,-55480466060⟩ := r1354363.check 17 (by decide +kernel)
  have h19 : r1354363.Read 1441793 131072 ⟨255,3412606,4540,35348428,65889766251,66258526867⟩ := r1354363.check 17 (by decide +kernel)
  have h20 : r1354363.Read 1572865 131072 ⟨-8,-15498491,4691,46787221,-3863036578,-3575354230⟩ := r1354363.check 17 (by decide +kernel)
  have h21 : r1354363.Read 1703937 131072 ⟨311,23012360,4636,42040807,73588151546,73817046740⟩ := r1354363.check 17 (by decide +kernel)
  have h22 : r1354363.Read 1835009 131072 ⟨-375,-11170490,4496,28412830,-83026918155,-82841695205⟩ := r1354363.check 17 (by decide +kernel)
  have h23 : r1354363.Read 1966081 131072 ⟨-262,-2110829,4902,57978082,-54897747625,-54745653499⟩ := r1354363.check 17 (by decide +kernel)
  have h24 : r1354363.Read 2097153 131072 ⟨-737,-33025475,4756,49606179,-149567616893,-149441114813⟩ := r1354363.check 17 (by decide +kernel)
  have h25 : r1354363.Read 2228225 131072 ⟨236,8826289,4766,51313098,45782664113,45889077915⟩ := r1354363.check 17 (by decide +kernel)
  have h26 : r1354363.Read 2359297 131072 ⟨-492,-47663268,5184,90623301,-93555835155,-93465414029⟩ := r1354363.check 17 (by decide +kernel)
  have h27 : r1354363.Read 2490369 131072 ⟨19,-331237,4597,35778149,3331140833,3408668151⟩ := r1354363.check 17 (by decide +kernel)
  have h28 : r1354363.Read 2621441 131072 ⟨409,18419924,4597,37473519,71227129266,71294142828⟩ := r1354363.check 17 (by decide +kernel)
  have h29 : r1354363.Read 2752513 131072 ⟨61,9201439,4507,35472369,10530506361,10588858813⟩ := r1354363.check 17 (by decide +kernel)
  have h30 : r1354363.Read 2883585 131072 ⟨-105,-5850580,4871,50824581,-17225842546,-17174691506⟩ := r1354363.check 17 (by decide +kernel)
  have h31 : r1354363.Read 3014657 131072 ⟨-208,-23749363,4667,43432629,-33520100866,-33474988394⟩ := r1354363.check 17 (by decide +kernel)
  have h32 : r1354363.Read 3145729 131072 ⟨-656,-24530615,4738,41686907,-100945707555,-100905697881⟩ := r1354363.check 17 (by decide +kernel)
  have h33 : r1354363.Read 3276801 131072 ⟨-352,-20985535,4694,40162291,-52952731171,-52917064339⟩ := r1354363.check 17 (by decide +kernel)
  have h34 : r1354363.Read 3407873 131072 ⟨-254,-13767709,4701,35071690,-37178624563,-37146678063⟩ := r1354363.check 17 (by decide +kernel)
  have h35 : r1354363.Read 3538945 131072 ⟨122,-2743652,4735,45122759,17132965604,17161705628⟩ := r1354363.check 17 (by decide +kernel)
  have h36 : r1354363.Read 3670017 131072 ⟨272,27244564,4699,47597614,38175161464,38201122336⟩ := r1354363.check 17 (by decide +kernel)
  have h37 : r1354363.Read 3801089 131072 ⟨154,2448663,4433,28071854,20787186369,20810725779⟩ := r1354363.check 17 (by decide +kernel)
  have h38 : r1354363.Read 3932161 131072 ⟨-478,-9739535,4501,29113041,-63185889272,-63164469932⟩ := r1354363.check 17 (by decide +kernel)
  have h39 : r1354363.Read 4063233 131072 ⟨364,26012679,4571,43446899,47461210239,47480764851⟩ := r1354363.check 17 (by decide +kernel)
  have h40 : r1354363.Read 4194305 131072 ⟨238,619132,4471,29131406,30039221314,30057128786⟩ := r1354363.check 17 (by decide +kernel)
  have h41 : r1354363.Read 4325377 131072 ⟨803,73688569,4915,90948155,100721145436,100737592128⟩ := r1354363.check 17 (by decide +kernel)
  have h42 : r1354363.Read 4456449 131072 ⟨-636,-33177561,4953,58072936,-77726286263,-77711139997⟩ := r1354363.check 17 (by decide +kernel)
  have h43 : r1354363.Read 4587521 131072 ⟨190,25946549,4769,60142185,23046680728,23060665220⟩ := r1354363.check 17 (by decide +kernel)
  have h44 : r1354363.Read 4718593 131072 ⟨576,55119290,5039,84901507,68158526066,68171469150⟩ := r1354363.check 17 (by decide +kernel)
  have h45 : r1354363.Read 4849665 131072 ⟨-148,-45580148,4892,75027406,-17702552243,-17690545619⟩ := r1354363.check 17 (by decide +kernel)
  have h46 : r1354363.Read 4980737 131072 ⟨-168,1685098,4629,49408404,-18897030242,-18885868240⟩ := r1354363.check 17 (by decide +kernel)
  have h47 : r1354363.Read 5111809 131072 ⟨208,22918829,4928,58077199,23356780304,23367178328⟩ := r1354363.check 17 (by decide +kernel)
  have h48 : r1354363.Read 5242881 131072 ⟨-18,-2865023,4424,24194156,-2003899557,-1994194427⟩ := r1354363.check 17 (by decide +kernel)
  have h49 : r1354363.Read 5373953 43501 ⟨-145,-4116949,4247,20557366,-15753311228,-15750374338⟩ := r1354363.check 17 (by decide +kernel)
  exact (r1354363.glue (r1354363.glue (r1354363.glue (r1354363.glue (r1354363.glue (r1354363.glue (r1354363.glue (r1354363.glue (r1354363.glue (r1354363.glue (r1354363.glue (r1354363.glue (r1354363.glue (r1354363.glue h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) (r1354363.glue h10 h11)) (r1354363.glue (r1354363.glue h12 h13) (r1354363.glue h14 h15))) (r1354363.glue (r1354363.glue (r1354363.glue h16 h17) (r1354363.glue h18 h19)) (r1354363.glue (r1354363.glue h20 h21) (r1354363.glue h22 h23)))) (r1354363.glue (r1354363.glue (r1354363.glue (r1354363.glue h24 h25) (r1354363.glue h26 h27)) (r1354363.glue (r1354363.glue h28 h29) (r1354363.glue h30 h31))) (r1354363.glue (r1354363.glue (r1354363.glue h32 h33) (r1354363.glue h34 h35)) (r1354363.glue (r1354363.glue h36 h37) (r1354363.glue h38 h39))))) (r1354363.glue (r1354363.glue (r1354363.glue (r1354363.glue h40 h41) (r1354363.glue h42 h43)) (r1354363.glue (r1354363.glue h44 h45) (r1354363.glue h46 h47))) (r1354363.glue h48 h49)))
theorem prod1354363 :
    let u := qFast prime20 (crop (maskOf 20000 xs1354363) 20001) 15
    461932361239605*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 461932361241866*u.2 := by decide +kernel
theorem interval1354363 : (8648811:ℝ)/1000000 ≤ hardyLittlewoodConst 1354363 ∧ hardyLittlewoodConst 1354363 ≤ (8673248:ℝ)/1000000 := by
  apply checked_record (k:=1354363) (D:=5417453) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(53262112035533:ℝ)/scale) (u:=(53407250329017:ℝ)/scale)
    xs1354363 ⟨677181, rfl⟩ rfl rfl scan1354363 (by decide) (by decide) prime20_ok
    461932361239605 461932361241866 prod1354363
  all_goals norm_num [scale]
end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open OMA.S_oeis_a394750
def candidates : Finset ℕ := {1,43,73,109,283,619,2293,6163,7759,23929,42739,56269,82009,90073,153409,169933,211999,249439,321889,328063,349513,501229,752293,1354363}
def endpoints : ℕ → ℕ × ℕ
 | 1 => (3517094,3584045)
 | 43 => (4062150,4112584)
 | 73 => (4861067,4897463)
 | 109 => (5575223,5602240)
 | 283 => (5888412,5915327)
 | 619 => (6233707,6235752)
 | 2293 => (6244650,6246611)
 | 6163 => (6318178,6335070)
 | 7759 => (6382547,6397115)
 | 23929 => (6497327,6512106)
 | 42739 => (6653037,6667169)
 | 56269 => (6782339,6795845)
 | 82009 => (6965762,6981335)
 | 90073 => (7205943,7207039)
 | 153409 => (7208285,7209190)
 | 169933 => (7333791,7351783)
 | 211999 => (7487388,7506091)
 | 249439 => (7569901,7573417)
 | 321889 => (7593116,7595848)
 | 328063 => (7862567,7883295)
 | 349513 => (7934606,7956353)
 | 501229 => (8004817,8026414)
 | 752293 => (8196390,8218844)
 | 1354363 => (8648811,8673248)
 | _ => (0,0)
theorem endpoints_valid {k : ℕ} (h : k∈candidates) :
    ((endpoints k).1:ℝ)/1000000 ≤ hardyLittlewoodConst k ∧
    hardyLittlewoodConst k ≤ ((endpoints k).2:ℝ)/1000000 := by
  simp only [candidates,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [interval1,interval43,interval73,interval109,interval283,interval619,interval2293,interval6163,interval7759,interval23929,interval42739,interval56269,interval82009,interval90073,interval153409,interval169933,interval211999,interval249439,interval321889,interval328063,interval349513,interval501229,interval752293,interval1354363]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table_order : StrictMonoOn hardyLittlewoodConst (candidates : Set ℕ) := by
  have separated : ∀ a∈candidates, ∀ b∈candidates, a<b → (endpoints a).2 < (endpoints b).1 := by decide +kernel
  intro a ha b hb hab
  have h : ((endpoints a).2:ℝ) < (endpoints b).1 := by exact_mod_cast separated a ha b hb hab
  exact ((endpoints_valid ha).2.trans_lt (div_lt_div_of_pos_right h (by norm_num))).trans_le
    (endpoints_valid hb).1
end OMA.QuadraticRecord

theorem OMA.solution : OMA.R_oeis_a394750_R2.H1 := by
  change 0 < OMA.S_oeis_a394750.hardyLittlewoodConst 1 ∧
    StrictMonoOn OMA.S_oeis_a394750.hardyLittlewoodConst (OMA.QuadraticRecord.candidates : Set ℕ)
  exact ⟨lt_of_lt_of_le (by norm_num) OMA.QuadraticRecord.interval1.1,OMA.QuadraticRecord.table_order⟩
