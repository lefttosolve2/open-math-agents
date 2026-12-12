import OMAReductions.R_oeis_a394750_R2
import Mathlib

/-!
# The finite challenger comparison for OEIS A394750

Daryl Martis certified the 24 records and excluded intervening indices by interval
arithmetic. Hugo Pfoertner proposed the final two. This is a Lean proof of H2 in
Martis's second OMA reduction. It compares the original natural-order Euler products
for every unlisted odd challenger through 1,354,363 with the preceding candidate.

The incumbent intervals use quadratic reciprocity and periodic character sums.
For the bulk comparison we smooth the odd character sum, group the powers of
3, 5 and 7, and evaluate all indices in each of the 105 residue classes together.
For the close challengers, nonnegative summands allow stopping a block sum as soon
as it proves the comparison. The final candidate can only be its own incumbent.
A complete period gives the eleven tightest upper bounds.

Source: https://github.com/darylmartis/palomar-sequence-proofs/tree/09451cd73c3018e24734d5bc2aecb6bf6ee4e7aa/A394750
Incumbent proof: https://github.com/lefttosolve2/open-math-agents/pull/270527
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


section
open OMA.QuadraticRecord.Binary
namespace OMA.QuadraticChallenger.FareyPrefix

def reverse (n x : ℕ) :=
  let e := (n-1).log2+1
  (swapSteps e e x) >>> ((1 <<< e)-n)

def gatherSteps (m h : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | s+1,x =>
    let y := gatherSteps m h s x
    let w := 1 <<< s
    (y ||| (y >>> ((m-1)*w))) &&& fillMask (m*2*w) (2*w) (h-(s+1))

def gather (m n x : ℕ) :=
  if n=0 then 0 else if m=1 then x &&& low n else
    let h := (n-1).log2+1
    gatherSteps m h h (x &&& fillMask m 1 h) &&& low n

def strip (p B m a table sign : ℕ) :=
  let ap := a*p
  let j := (ap+(m-1)-B)/m
  let endAt := min (p-1) ((ap+B)/m)
  let n := endAt+1-j
  let u := gather m n (table >>> (B+m*j-ap))
  ((if sign=0 then u else u ^^^ low n) <<< j)

def stripes (p B m table sign : ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 => stripes p B m table sign a ||| strip p B m a table sign

def collect (p B table initial : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => collect p B table initial m |||
      stripes p B (m+1) table ((initial >>> (m+1)) &&& 1) (m+2)

def rebuild (p Q u v : ℕ) :=
  let B := (p+Q)/(Q+1)
  let o := oddPart u v 32 ((B+1)/2)
  let initial := (halfPart o 32 B) <<< 1
  let table := reverse (B+1) initial ||| (initial <<< B)
  collect p B table initial Q &&& (low p ^^^ 1)

end OMA.QuadraticChallenger.FareyPrefix
end


section
open OMA.QuadraticRecord OMA.QuadraticRecord.Binary
namespace OMA.QuadraticChallenger.BitSelection

def selector (d L : ℕ) := tile (2*d) ((low d) <<< d) L

theorem selector_read {d L j : ℕ} (hd : 0<d) (hj : j≤L) :
    (selector d L).testBit j=decide (d≤j%(2*d)) := by
  have hw : low d <<< d<2^(2*d) := by
    rw [Nat.shiftLeft_eq,show 2*d=d+d by omega,pow_add]
    have hd2 : 0 < 2^d := Nat.two_pow_pos d
    apply Nat.mul_lt_mul_of_pos_right _ hd2
    unfold low
    simp only [Nat.one_shiftLeft]
    omega
  rw [selector,tile_bit (by omega) hw hj,Nat.testBit_shiftLeft,low,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
  have hm := Nat.mod_lt j (by omega : 0<2*d)
  by_cases h : d≤j%(2*d)
  · simp [h,show j%(2*d)-d<d by omega]
  · simp [h]

def select (L stride : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | h+1,x =>
    let y := select L stride h x
    let d := 1 <<< h
    y ^^^ ((y ^^^ (y >>> ((stride-1)*d))) &&& selector d L)

theorem select_read {L stride : ℕ} (h x j : ℕ) (hj : j+(stride-1)*2^h ≤ L) :
    (select L stride h x).testBit j=x.testBit (j+(stride-1)*(j%2^h)) := by
  induction h generalizing j with
  | zero => simp [select, Nat.mod_one]
  | succ h ih =>
    let d := 2^h
    let k := stride-1
    have hd : 0<d := by simp [d]
    have hm : j%(2*d)<2*d := Nat.mod_lt _ (by positivity)
    have hlow : j%d=j%(2*d)%d := (Nat.mod_mod_of_dvd j (dvd_mul_left d 2)).symm
    have hj' : j+k*d+k*d ≤ L := by simpa [k,d,pow_succ,Nat.mul_add,Nat.mul_two,Nat.add_assoc] using hj
    rw [select,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,
      Nat.one_shiftLeft,selector_read hd (by omega),ih j (show j+k*d ≤ L by omega),ih (k*d+j) (show k*d+j+k*d ≤ L by omega)]
    change (_ ^^ ((_ ^^ _) && decide (d≤j%(2*d))))=x.testBit (j+k*(j%2^(h+1)))
    rw [show 2^(h+1)=2*d by simp [d,pow_succ,Nat.mul_comm]]
    by_cases cell : d≤j%(2*d)
    · simp only [cell,decide_true,Bool.and_true,show ∀ a b : Bool, (a ^^ (a ^^ b))=b by decide]
      have hr : j%(2*d)=d+j%d := by
        have hr' : j%(2*d)%d=(j%(2*d)-d)%d := Nat.mod_eq_sub_mod cell
        rw [Nat.mod_eq_of_lt (by omega : j%(2*d)-d < d)] at hr'
        omega
      have md : (j+k*d)%d=j%d := Nat.add_mul_mod_self_right _ _ _
      change x.testBit (k*d+j+k*((k*d+j)%d))=_
      rw [Nat.add_comm (k*d) j]
      rw [md,hr,Nat.mul_add,Nat.add_assoc]
    · simp only [cell,decide_false,Bool.and_false,Bool.xor_false]
      rw [hlow,Nat.mod_eq_of_lt (by omega : j%(2*d)<d)]

def fastDoubles (p v : ℕ) :=
  let e := p.log2+1
  (select (p+(1 <<< e)) 2 e (v ||| (v <<< p)) ^^^ v) &&& low p

theorem fastDoubles_eq {p h : ℕ} (hp : p ≤ span h) (v : ℕ) : fastDoubles p v=doubles p h v := by
  apply Nat.eq_of_testBit_eq;intro j
  unfold fastDoubles doubles low
  simp only [Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases hj : j<p
  · simp only [hj,decide_true,Bool.and_true,Nat.testBit_xor]
    rw [select_read _ _ _ (by simp only [Nat.reduceSub,Nat.one_mul]; omega),evenBits_spec]
    have hlt := hj.trans (Nat.lt_log2_self (n:=p))
    simp [Nat.mod_eq_of_lt hlt,show j < span h by omega,two_mul]
  · simp [hj]

end OMA.QuadraticChallenger.BitSelection
end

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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f757 := littleFactor 757 0x9a0cae96d9d48e21d60a16379bd5a8fb0670ba99fa30e8215b4c5326088b901d7fb4a47edc5dcb4f0519f87b849bbdef76487787e6283cb4ee8edf894b7fae02744419328cb6a105c317e657439837c56af67b1a141ae11c4ae6da5d4c164 (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f2083 := littleFactor 2083 ((0x4a67d6c55 <<< 1024 ||| 0xcd34f9c8c0f58e08a147c4b3b4aab44d97a12af3b62ac9ec04b8b25a421cf7672619fde1c3d8022fce66350b021d2a2734f79434babde346e35f3c933dff6ad0f11d092d0a7d3a87d045d46ed1ea44c6febf7e7551b57d3c2f0c8eb31fea6f959e266f6c0e08e55c0399fa4df6132245906b08ed606a5d804f11b6df5f45d050) <<< 1024 ||| 0x492770dfe45a9f948ef29f65dbb37904da0663fc558ef8fc9099b865609a807328ecf0bc3415275518102809cdda87489d45df41ea341af4b6f4770f4a9004336c305389d3842a2d3d610d31bab47bf2f53998c0bbfe43c7840679b1910c7bda5b2e2dfc86cab9230ab7a164dd2aad232dc1d7aef8e50fcec60d34c55c9419ac) (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f2399 := littleFactor 2399 ((0x7febeddbb8f6f29f8f91ee6cae5cd3fec1ab9356f8ed7da4c9ad67e0e20ebfa9a013898bc70f6379eb80b9f2 <<< 1024 ||| 0x7ef3c960b592cda6387ee844ec5c41a8dbfad8d28d15534fd5c6858bf12a14ee394f7b83bd9e9400da82ea4d3bf8aa5bf48738548b22d308f4f78d384fc52efcf9917425a9f473a02413ccc4f68aae8db2d1e648c5f64632775f71bee236b02c8576848baa531c8d4260f9bd4ec735aa2ede915ecbf293b882710511b39d905c) <<< 1024 ||| 0xed9874b24e8aae90dccc37dbfa31d06a5bd17660c08b5c0de34e10d0ef34bb2ed5e31ed025aae0234da8bea4ffd686423e210d6388d7ab702e5e9c540d35574eb4e4a024ea7dc5c8dde881e39a4cb652f96c3081b062fe2861390f1c2e6e37fa6a028fb8f8194a6cda4148e095362a7c8034c58ac988760e06b090e224482800) (by norm_num1) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed2477 : {x : ℕ // x=OMA.QuadraticChallenger.FareyPrefix.rebuild 2477 32 0x14c6 0xbd7} := by
  refine ⟨?witness, ?property⟩
  case property => conv_rhs => whnf
def v2477 := seed2477.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f2477 := bigFactor 2477 v2477 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 2477 ≤ span (cover 2477))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed9173 : {x : ℕ // x=OMA.QuadraticChallenger.FareyPrefix.rebuild 9173 32 0x78d36ba70c0e 0x3b6b6b57684f} := by
  refine ⟨?witness, ?property⟩
  case property => conv_rhs => whnf
def v9173 := seed9173.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f9173 := bigFactor 9173 v9173 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 9173 ≤ span (cover 9173))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed95717 : {x : ℕ // x=OMA.QuadraticChallenger.FareyPrefix.rebuild 95717 32 0xe1da69f392a195b2a13e0d66db6f4d263e6ab96608f89509bea91785fd3fa524dcd476a6cd738f7dabe40a664a5d25e9e84daae598a52709766a03cce 0x57757f7dbebf4b74b2557c5e45f288d0c3a6b2460b6763e3f532d860eb5cb5c356f963da3dfa3cbca2e349f92896578bc97e50ad52d50e1a03b76201f} := by
  refine ⟨?witness, ?property⟩
  case property => conv_rhs => whnf
def v95717 := seed95717.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f95717 := bigFactor 95717 v95717 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 95717 ≤ span (cover 95717))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed170957 : {x : ℕ // x=OMA.QuadraticChallenger.FareyPrefix.rebuild 170957 32 0xa88ffef181926bbb3820f46175ad247357893d76deadc33194cf970de4cf27b2e3cd52ecdc7fe2f1b08878999eae2dfb6aef6f3db8dcb163b964169d92f05302e7da2d8aa72e59bdd84be178eee4b7c904d423a87fbfce52dc372ae7f8cf4c9910f2d0058e5821c1608204ee 0x7159d3dcbecde55b023fcf0b27586585a34e7aed3e0449e7197792961281ea6ff323837440ca1c8a7a43efe07e847d666df6e7d4f1b78d26b541601e25cff7995351f2bca2fa7f0285dd0f0f0eef7d79fff57ef62ad2e468da1997f52d324e76c60faac716c12b400036635f} := by
  refine ⟨?witness, ?property⟩
  case property => conv_rhs => whnf
def v170957 := seed170957.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f170957 := bigFactor 170957 v170957 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 170957 ≤ span (cover 170957))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed225077 : {x : ℕ // x=OMA.QuadraticChallenger.FareyPrefix.rebuild 225077 32 0x16b7ff394bb0d3c7b3d0fa9c4731bf0141a844c7312ef3c5b23b74ceaee377e0e52f2caa0aad04c9c25ff7fc7640ef180250ffe9af9ea7e8de984d2f84e2b25e6cb256a8dc426f5e7281336a2f26e688087401a6f5bdc919cf9bb663acb1f87f0d9f0442aff20ef24e391f454f3ec3a7cefc4651a6436370052ecdd2be9d202841ca9aa38c7f5865661612e27206e 0xa9299c98fbbb30dcfecd0597be385cf06949ed45f3835f7ccea9960852d8b7b3cd37e0879376b4354b2be516a960262a44d62d16d5b97834fac7bb2bbe9d1f4273d7d172cf3bd96f6b7ac75bbfc7f17c2e34e5499a1545df70a12421a29f9bf21e459defcbbae4e3b1f113a98f4fe989fe9876c7ee3dad59d776ac405731973bec9dc2006a711e843d89013409df} := by
  refine ⟨?witness, ?property⟩
  case property => conv_rhs => whnf
def v225077 := seed225077.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f225077 := bigFactor 225077 v225077 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 225077 ≤ span (cover 225077))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed328037 : {x : ℕ // x=OMA.QuadraticChallenger.FareyPrefix.rebuild 328037 32 0x1ff35d75feabbd0f3999c28a7bbc3c15358a738ec22692c9b4aa02e24aa5161dc7df3a3fe39a7fc9f605433ecbf2138d01898b6ba7f54f49d20d7de330712f32590763adac685ee23505402a97eeac06ba465f9817d256a96ad26e12f2d8a154e1a7b092adce6fb7d19998663d544c78df0a4487ad16424512ca54e5cc618a1e627637e072d27e1ef37bafcea8fbd51d6deae681f4b4ff4c39b61ecc2fae597e61e7dbae93a9629e42468d99ec2f5de7b5d288b36a8a56941da424eef852e6b1a9d6ef84460bc35a34820c622272cee 0xa9913ce8573d76f1b89ef97b5cf5b0cbb15f28367de384a66b6738c1ff052007712e9f97d58295ee8966211fee0109cc98613e9ae91f423376bbedda6e7122f6332c04b84842fa59b45cff4d6d34f9fce03eff157927e0d886b6bdea760fcf75c39f0bdcfc1b1cbbbf13df7239521b10c7577ce1303c6dfd205f9eb8f2269eafc3054c536767c871a0c8bc1b1b91d7ac4855bbeea3bfd27f8f3015ef6fa2c44573a72bf8e9a824676815a79a8812d674bf3c4879fe77670bb8e347e9509fbf098854f5a3402c451240efe120130b1f} := by
  refine ⟨?witness, ?property⟩
  case property => conv_rhs => whnf
def v328037 := seed328037.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f328037 := bigFactor 328037 v328037 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 328037 ≤ span (cover 328037))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed360293 : {x : ℕ // x=OMA.QuadraticChallenger.FareyPrefix.rebuild 360293 32 0xb7f4c594d7d4e43bd8ed3fcebb8560af1352993ca4d6bb24429ef36f24f89160f39d45bfb1ae6e02779686a64693b72dbf6155d771b2f27a860869ab79daa7dab4db55f73492d3226e79c83f82ae422a68c2acbaf8d101fa883f7d9995ff22aa7848257db5e89112aa354c6926727550f5cca0dd0f8aafec7289a21cd9aa37a0629e71ee9746508f3fc7bb632a9eabd4f6752ecf76f27e3adc7bea4831b029d72c8fe40bae9c21a39c61d2cd9eae2a9d8a42c74f378dc48d36f673d1d8a7ccf9efc2dd73a19f38016c7cca22d6e462edcf0e253a687260b44a896c5a35010096e0228ee 0x410edeb231246b7531783c7d8dd197a09d8ca9939e156abc4ce01aaddf7a133f4626b3a4f89ae0def20edc69f564104a3f6ed5011b01dc813edae457621aab1bfeb839ea8fd666f012cd7410c2262a527bd52464e75fe2939dfaeebd1b082358b46450ff16baf075438f64b1a6dde03bab934d959973bbb98f19d4edd55728736b78220bf90a964fc33778d3f9fdfbcaa628d8cb4e438fa55d1d79ac84c9cf1919ac9e86a3d4cca7e1b99b92fd640bf7f7db37acfaa11e13b72e37065f01bd45acf3f86e53b1f466a9561db4bb25ee48d80df29091cead0f6539ae0b00c794119132adf} := by
  refine ⟨?witness, ?property⟩
  case property => conv_rhs => whnf
def v360293 := seed360293.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f360293 := bigFactor 360293 v360293 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 360293 ≤ span (cover 360293))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed613637 : {x : ℕ // x=OMA.QuadraticChallenger.FareyPrefix.rebuild 613637 32 0xd1e1c02d573539f4bd9af7195d50b1c41d0cfe9bcf8a7bf77c01b9f355ea1f20c2ad28e0526df081205816336d0f29894785a66282bbce3541ae6eb7de74bb2d9ba9b31ac0f3f2ded68a4a9e531f70f1a2812691eff39b7cb6080b98ad171feb194632ff4a861f358e8aedb022ca0ff6d5839c2e9e9b3efd05ab857c064fb6c89a38ca5e214755cfd0b3cc8ce29b2798811bcb51f0ebbb7e583bbcfceea4797cdf35a3ea3c10e03a22a8328217b4821925d5c4fbd73eaed832ae8b6f4e5a3fe332bc518e95f3ba8666ba7549dd436a53d60e535f44ae660c2400dac15f8548d2ae189513a2ca91a4d78d5305d03a6a4b5f60d3fefae67fb0e42e9fca557b7a439c6ca4fc5ac5a95c330f7c1daee3278a1bdf0bb6e450b2b6a73d0d96532c95e2f67d71a00f4e566436a677cf31ee9e056f9b944af8606f66e077000c2e7aa791ff538637cc7deba69cc0f5c27dd5fa05fbc1cd686b8fde8893b95d2a7a2e7ad148cf8d6fedb0080b4e145f519ad5b0c6c31e04a65d426c91a2a8d050340610768050cee 0x7b9172201eaf919e9895659537a5b1ef112dc9d80acbf5e4755bff505af5286db630ddae88a31ecdc06d3ec252c26248bf2a56812d014eec1344ee42f7f3f2b151ba7d47f24ad38b5a7a37fe994120b4c2b0900f1c2069378b4db653e601eba3aff0ef3d27090ce068b28f57fcd37d1985536a458669e1e422812316478edff0f0bc86bd0f6f9c90abbf8e2a722e7213f88c84d96dfb09341a3c8af2c6fc3a8695064a2953374e754df122e28ff784d265e52f3619b78d28b0ffd8b94cdf1a1848655fe9f418335d7dbdab7415673305aeb00c2fb75d69278ffb7184a7fa9c19b40c157c5958d299fd6bb453f9e8f7b75c769e362388d6383cdebf1f3f614d1e76a8b0bf993a097b0a0e238485f0e6db62365db68eea8a28e57163cfb5d79fb7884dd59637f69e7a62435893add3b79b67815d7eca814e8e222030cb9f73fd811da016427d226f65f46cf74d9cb48b94783b6feb541a08d5ffca12208e2d9ad9ed99a1ed5eb1980b38f6e295b11c04a8d099d77399942d8f328be661e18fb2189152b9f} := by
  refine ⟨?witness, ?property⟩
  case property => conv_rhs => whnf
def v613637 := seed613637.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f613637 := bigFactor 613637 v613637 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 613637 ≤ span (cover 613637))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed679733 : {x : ℕ // x=OMA.QuadraticChallenger.FareyPrefix.rebuild 679733 32 0x10cafbcc00cdc3bdec6e57d459c755386d093a43fc96e5a69732f833b1be8db78ebe558b14eeaf91fdf23e10b43341648f9c5113ef6f00835bf52f796a60d5cc9eb96c8ff866a41aef76ca3230ff14fe9c4318a0f4272e6e3a20bd5edeef87487fd609b1afda1534119cf93b213ea9a96f666019ac3fc7bf9ecc9bf46461bdc8a89aba76b8612622a5c85006b2ec136f798cab2258f45af8b71e8029d76d460f0199c1c08b3deb535bcd1a26d2f2ddef35cf88a86064d22db8b5321744864a0adc983693a8755e6533fc2f612c671c3465219c6fbcdebfb3202811458389d1ddfeec35f9376ebe22988737c108c5928ac6c56ff6dc524575fa0eff150d42c8a0d6f934d3dc4bea97cb7c8d9b075f761a2267756f1b2ef647cbcd35ab67b4c94f643c598dde118521acb08ccf7850fcc080ecf76426dc322811030df1a2de8d9e68bd10f90d131d52456486f64a92e4f65164ffd1ee6aaa9e5efa0fe7a262ebe8f670f7fb1aec81fd1bb18b3f660bcfdbe7a34e6fda098d158701428de70e058faa1baaeb75c276bcba1b6e72956fa099245974663b5016ce2da0eada4c7b5c636288a0a8701ceca200b6ea03cee 0x1b953a0f2672c923988c245feb73735352f0b5ddd2005569b3fdcd2a3dd6cd4702199b66c802ad5d6ef1c4b9a080c72f808afc77d1a0e4d846908dc22f00a97e0b47d7f500795375e47f16f4e8e2084e6be249d3056f8424616cb5a2b57bbb1d1c7ff40971529f1031a859fb42bd7c84c30b1e3b94f2a28f46da62a4d2d2983164d796841b161752d53f995a400e562ba63e59296e9e46fa92de5a6ab2ab678df3fe505718db160ae798f7eefd9a15e5cd84eb772b36b43177d380aeda1d4141fb6ad4d926f676fa6156f140b6255f9ee22c3fd6b2d9537d8dc798192fd85c958bdb28832351a699698dc9a19fe7f4a753e567d165665d1e5bc134d68c95315a896badc1d5d745dfc0a9767f9c7a28cc71f87efc3da4ebac753a4cc176fa2f7e238844fa2c8d6ac1e3a9393b819d2ec1ab3c8e7d3ec4cced5ec3c7bb99229efb08499ff573297873ccbed735f7b4b97759638b6377cfc8377b10efda1cc61c0abda20c01371e1437dd9e0a2c9ec79fa55a544d7dc7f83eb677e5503346b93dbc808f35ed62456b319190b65b6360c8998f932f723a95e322c4ecf889711918244d4967f1a5486096920881521df} := by
  refine ⟨?witness, ?property⟩
  case property => conv_rhs => whnf
def v679733 := seed679733.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f679733 := bigFactor 679733 v679733 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 679733 ≤ span (cover 679733))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed847997 : {x : ℕ // x=OMA.QuadraticChallenger.FareyPrefix.rebuild 847997 32 0x6e6b0fd604db4a93e63ecca586f9dd45cb572bd134ac3ecada8c4b3a3868b7fb2730168eaf59103f3badde3208a7f62b372b7832bf677a68f06ec149291b055c362c122e986b6e0438a2ca29112e17a5cef5ad395df9d44b17d0e7c800d26d1b63a4104d21e4a1ab2ec863fdd1a89b37e73cfeec48fb23584e5535c072abfb3cd267621a90395da1d5a50978bd48d15644868dc68abb2705185e47dbdbbea95aa9d8d2896eaba27e974c0d64e35d7381bab28ba8cc213140a3e6373b17fbd7fa460fa53249d93ae9958a7b048ffbdf381a40b185e4fcfa4195ba4fcc11277b562b0ea4ba898b4a256e37e4419c05e86ca99afd9dd605b4f8597eefcbea5c9364f046e648d7dfd1bcfa8e358ef0085e1914b4b6f22a165269d3d553519858d9fcae6ee9b4d30202e49c249e2e8694fb9665814ca766e1f1fb478c6126b6a592be3991dc670101a21407b14ff5ddce8922dec792e8f7e57ddc92e31c65ab3f923ae6b37a96afde7e91cd2792e67323ecf5d21b04ac92644383779ec8cebd22ff07b2a2a20462925fa0c9a86fb1c9ab5b7020570dcb8c6df1e5904ed856d67d9e667bdc092833ffe61f68577be40088e914fda7a76cdedc6e2e959ed5a62888cb00f1ff72ef39bbfd42377e6e38db793c8e1d6487bd7a45711acda8d8008687bd130e0fea249becd88a1fe5bca803b05086da154fdf28ce0e437d7e904170a21ae57c84eda0d3d625b468176989c9085b5c3d22061228718ee 0x12de2bb65bb1356d1238956d22af4e6da9fd43b9225aa424753de09c20ed5ff352dcacfc312dc6b6886197233a4a11b9ee34d73a9b4cd45203c1c64a4fa836376fef2981d4a7aec236c75cb9a8912a64fb16ef14c69f3cb9d187fb35ca6dcb72963b2685afac24473145104aafb50b978bd71951310addf82935a4f3d5226dca74b0a601ae3c0311975ffcd8abba1e0b996959c9ae917b7a57aad187453fa6a30f7518a925e3267a4fcd4169e5f26e15410fdafe057ba42a9ddfbb21b472d7e10627c56228263c38a16f53feb310e976492ceb85b678fba5160fa1b7f07ab0d460936ffb463ece7c658cc7118c7d94ced6e3d7976f1ccbc237786573f8eafb6accdcd9d35d105bbf6e3f528e04b8b76e1fea757290f372c364558841103e3a3ba4832e15f337d7f977137f6e21634ab221d0c33e34c487083d56fc7a1c3d9ed65abc08f76dc9c7b51f8e40f4b5134395e30b16820e2dd7384f4de0aefd9fd0225c241bad08da3ed5d57c79f1afd848c36c52f31945fd1aff94d82da1e9433e9e01a238c15443c2e57fa92effbcb8be89e9dd7323f1bad495a9670a778dc529bbb1fe5eade3792f3353f8e2a1c1301768ee70d9f4c6f984936595467783e3bb41eb505592f2504cebd2bf4ea07254338c56cc898acca0ff1ebc86679f543ed1ab3817761ccaf216ff1e0b890d56ac82295a3f4d5ca40a6ea8749df74bd97370b8d999f6009c11484c922ced7d25a38778a1c7d20895609df} := by
  refine ⟨?witness, ?property⟩
  case property => conv_rhs => whnf
def v847997 := seed847997.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f847997 := bigFactor 847997 v847997 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 847997 ≤ span (cover 847997))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed1398053 : {x : ℕ // x=OMA.QuadraticChallenger.FareyPrefix.rebuild 1398053 32 0x9ae5fbd2819c44ada3e3c36230c388ffb653d711d76f7f60d51e856b0c69b88e7f88abb02c35216fae779d87f0da9ae1e8607e261bb9a11af381ed85ec3456d3b3c38853363a53e37a402db67e85885f6cb04db972be40b94bfb3eac94d3e16744db30980b87ed8674ebaf51eacc6b02c6475ca2b23d21b4d0dce1c346578ca31a828d29fc6546d4cd0ed2f3cabda914ad6e7979adf6eda19c9ae48f4a4eb12a4b47faae397d8477b4ca08a2f4af2e4f3e997957c4c26e5e3e983fa1bdf355132d43eba738bc0ba404557b1e1b2fc3937da1dbcd740a80fb9e93104399540e3d09d4f4029c25a3504eec4832d6b40968b64e053e81247bb5d1b3d18b37bdeb39beacee15d0f2d7278797a8323909bef6d85298fb08a9a81874369c09ef6cfdce32c27853644bbdfae091e0769f4830149362a7c1dfa34e7d1314217f65c0f2874d4fdae412771899c0c7a999e49ec34387e962f73f7ac9a863519ce6234ca59403db8b7100d83f3cc8f26534d34b38416624a92a33826f40ee049a3c6a7695021e7c19e38b2ffac2b787af67d6ab5e1f9735bc621c642fa77960886b4bbda62509713836e0713afd5e0789581801e66161d1e6c5847d9ffb4ab5f51aa477b1fab882e35e0f143c3942ffa28b1355baca3e91d6a42908c939e62ad75b97f25ebee281e4c30342b5a65abd206f18dc4f47bb240c598e78d1503555b35255eee23c4bb43e7b9a1c79450373c8cfaefe843cdff19582fc989341d5351c9c5eb3c96d7fffa11dbcba545677f9b4ae2cca45b735bc45f5d45df9c62cb66fdfff3fb4a3e2cb2cdc70e8689f4a0a76c90a27fa4594aaefadbf03d0e2da3a279870c21e670afa548cb212245fc3e93f4f83b9f80b2f904a9ef6775124de65b69a68341218b19831123281ba749c21739e1b73d45a56972a3d34e77adb884be916392c17254496141f99036467c7ef7e66247b26bc85f21b3288dda98f9ef1f3f26366bd3fa65cf12e09c6fba81fda3744816c0d92bac9dbea3a8242969e724cc65c51e7f924aabe5f0fa1fdece78e52d269139189c9e0f73dd0a8f247722d1ae6c959d75d8f894c4c36a3de03590b8eb346396745ad5cb69d1273d221e9324d598b1be3deffe236b976256cffd76abe48281dadad877cc3274840c774d6ff074cc02284aee9510a4bcd1a0a00fb2d8e62d49a5b2fcb5dceb77ee048f8c00a8152d66a20f9da843658e3c78000a926523daa0432c843cee 0x1f2b00a9f3a6965fe0911e9625f4c2243be5ac18de5a1a425d0f5dd1466ff1d62ed629cb4368f2e13b9484fd04c59abb9db3ff1f7509e241e805b11bb7967f818aa447b6fd6cd5371e0349f45a7da4cfec2a6ed66d2920c593687cbc0e95c4796ca56d49fefae92c689b6fac9c1db5663ab50958b980adfd5eb933910e1a426d780d70a1ea800f5fb1363de744219fdd28a72a18d64be79e837a9e9f2e93f071585f1ac7a457a3b4c1b425ed317431401f153b62e31a9e151f46319da6bab75b859ea4885c2d53bcba88248cd9d5222c8855bafb89665b0bd52639ec297fa639e6c014e9c2ff81232d704b4f01196be2b2234adba967c446b0beea5aae0ac65d540b81da5c13deb9e1dfabab5d8460a810bc6910951fe0a645f57cb2d9b761957b11fc1861c1666da9a245c66e4a3a7ebdeeb03af336477661342daf35e1b2cf01eaf50597148a25d23239ed5a38807c7fdfccfda91a7ab4bd52ae759cd44db1feb2fb8bb62b92e4ad2f357611da6e162a7081c263ee093be65e2253c7d1d59ca18ff8e1bf3f4f4693e50eebba36423a3b2e463b397e24fc901fe7edfceb7172f21a0ec00d01aeda7498df17fade8773db15c323ee1ad9c89fba2342bbc1faa4a15641676d177c4ccd24a3e0631141584944496017987841d8f6b46c72155b58d4bc9cbe39f634ce975e4abb1a3e95f3a78f3f03468a59c68a977b5423ad8679f84b146dc357b0e811251421001fcbf9037bf2d51b65de53ae60b7972535576412265d1517b74e44b9589820e8c0f423da59ab3f5167ad8bba2547ab2936ee52816dc96635212f4ca9c8989ee81f516ab00c003b3290748dcbdc71fdb5c0b8637492f85af368d2738559defdfd3cab0b07df6743b3b99e7319a4fa2ffaa85e7e49ce6732ccdefbbf5379e0626d328e44e76ea44c95cf2fc3459ebf753f72bb01c0e0d409be47f58b62456f739cb3a8cdae75ff1be89a1af6376626e177fabe66e00f84135591802a7775f047b97cb187cc31e963099b6e449f85679bd032047860537e4bfdd92304ea115a4ab6d7f771f73ff3d8a6fd05d1f10769785e85a3ec98f89a2b36de097fd39f45ed95ddcdcad7db0008b47ae42a70b34cd8776f5e07f4ce869c8c38e1a8b56f3c13036ee8206ba129a8ea456d5d56d0b5e7cbda54570d25c7c5ff0fc81cf8cab01d6d338d58750a6607cb354833a62b1c1e5bce48b9445e01e913721fa2313e5406003761a11749df} := by
  refine ⟨?witness, ?property⟩
  case property => conv_rhs => whnf
def v1398053 := seed1398053.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f1398053 := bigFactor 1398053 v1398053 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 1398053 ≤ span (cover 1398053))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed2004917 : {x : ℕ // x=OMA.QuadraticChallenger.FareyPrefix.rebuild 2004917 32 0x3c85ea82f29f5c9544084bc80060ebc4d636fa1377561b161f3fb0514c8cee110effdb42573c2a6c96e8039df59757ace125721323c9fb64433eb3bf2887d63aa96d117acc83c18fefad0ae0d1f70a8b6b6748b6cd99bb989aeb4ac01bdc8f0caaafda7fefabb73b12747d21fa8fd2b92ea27dc90b8d351c61adaaef0ee6bd3b307b0e019998a60443576e4544d868a4b6174ab670d210917b92b4e13cbf5215bb484f78c1be16eb3ed30d5be5494c8f171e307578d0b42678cbfd2665e0daf04de984f1ded1d3ddfb4d7df0e605b67db41b6f4962d629ba89eb00dda484a286be240a46b7e267f95f861a6b2ed110313b793aeafe01194c6fb51b1b595d5cc99ae7dcd4c5670228790bb1d9bf6baca80761840d0e84f745cb4ea917c8391ea96b087327b81e26be02bff2da456050594e20af53518b3ecad17f309de790e2708abd12e3472d3098ee0c3d4e92b262f03202ac146f06ad5927321beee6f5e94a6f1f746e515787325362052f2f16aa3ddfcad9aabda37c9f4b73797870221ebddba41fd2ed8eae0fce1516454df8c2a21575f71a04a62664e7dc3eb94771857789b16de504d955fc068dbdd80520ec081e082cf715d6038168ccc5bde92b9c33a5399635b01354c541ef6636cbf1b2e0b981f083fc3d790d4527827d5a868e0fabc20f35f67326ef1626b4f2aa17c5ed0187c185c1f8b5c197eadf9a303df36efdc8a18c6f9f2ea1537c9f8061cb9a1365f63b302884f85ceeed77926bc28a6715cf5759dc04fa2218dfe79a07adff0dd128cc18de679ffa8786d17b7be7f9677e20e8d79792eac2dc03f9ab5d71be3729fef3685fc46add5b63db0c9fd3b033a3c942e07372958fcc475687c75023bffc634a6818834b3e2bce8f924ee539d9ceec69c1682ef364a25edea09e8b472543fbfaa43ba3ded63a84138e37a06838d5122fe2355029de4cec3d07eaf703886e94d346829ba01903ac288ed675a48e637a9bb9ca6868090d850d5c9da13c1923f536ee84445cb41e7a80df023ad17b9dfa3f2e5c44c4b693e554c1251d884b44ffba057055a17fdf9772512a4c7d921395977b70b920c2e3da655fef8c7f9947cad7c7a0fd0c38d321f572fbd92407e9ff3a4faae7ee40fab92743e51aa5264abc3fbd882f95f02b56ddaed311503745b07af3769ccae80f8b49d45fd45ff40e54d90108f804c17accd1c6d80d73062ff9113bc9a709929dbe103d944cf69449f92dba4fcd875d0df8a1a0f75a62f71bc47d2ca2ac646fad670ddc48612ee0317dc3260132a7ca5a20655a65d600eed7ea3ba5ca85c113ca107f2fc445fcff5d06a54a72cfdeafaba6d6f699b08389d8e58602cdd2203604a7fab02ec04c7c09bfcdd16cded4114d3ae34cdee3ce1e18e0282afbbdb56c8f272629687777b3dbbd9dcde550216c5bc36f55ea254404c741354438ce452eeb97be63b0917fe7ece330c5ae79b57c296c4d789a0eee3b0943f50dd96cdf86729dbce2b9f6177edc238238107a227f8ea5708f0eaa73ba5daececdd84e2feff50ade08c0a52807b44ad8efa2911de041917da4ba301cc650926fc37a2b355a56e0b67f1aec2a2ee708808fd215c76769572695a5da66ea14384849f3ff9a3192a37d5ab87a342a758c90b2a739878053a254aadbc5ac68bb4ca51fcf168f573040f24eb2f306e6f0cf2a3e42b575e099b89391262b2ba0f7d0f4b270318fdb699c87a964919475a0c2ef1ad6400fde02202dadcf460c2ae4478c860cf91c02e041eac8a16b282214ee 0x366eaec3b4277f717bceee3f355539e39b9f6f351c712af5cd487e3c56280e8c32c693e4f0b5173fd10ec4b9eba2da871bfbbdfae7febba1a333d5d04e1faef7dca049c1a8d23c6f9b30c12d6a6126056be307d62243afa37bc2e4aee47b01059488386d5e82eae3a09625d1a50bd37bb41be65ca24442b72fc162cda738ed18886b4cd12c55cbc0f5bd526075e489d684984c4043877142a73ca23ad2e53c638d2884cf063ec0cc4cd220ce952d19b56ef9511f6a6f3df068afee829a40f21810831deb237249649f5a5bb4319b202dbd329f1fdcc36d8e8fd2fa5de6efae9b9e52103c44c9ec7a6f1a6870e23b453d7a0d213e73fb162a465016f47eb1b8112a11a0ac0fd7524268a212cccf7af5f795f9969fa06d25272a401c4bb34dfdff09881678b82f39df62be655223eff45e9e1e30523b9413fa400c6f71afe7e9a7b9beb58b3fc91844b084c1fd1860798836d69f01172075379a783ca8c9e6313742b76186cef2be2b41b7d133771bee2cc7859847f96575135eb7e922ae83583e309f42b65c02556197b638ba0586c22f35691bd920596ef47c2a5617ad3d2b4646a4a4ea640c6b561c0f2706a93a552b4b1934f762271b8d2182f834f974c86c9b472bf9df78891241c427e1efb8827c7c07c5bf201565b5153a210aa1f8bddc15b1e247feee4cc6cd3a32320830effbfcbf5feeb6c5dfefa7a0bf34a303a6f1d014eafd8360e67cdd2969e3ffe349c6027b2db486f9a857dc0b269e7ba1e30c861f7c949c505e100736c7183d302f6fc348d1d67e0aaee8e8f2e00bbba147c97c064f9b5942a53becf59275e7b3172bbc4b52c83e6a4a4d51172872112d0ff05014934ad55550d7812c3f90184efbd63db55362588d794747d02908a53f64fc816bdaa3d2b2b0a35ab2dc898cd1f1c06f21da46f8481beab1dc48ec78e0175142669aeed775959130e52e697e9d28197ca18dc305703d49785ea8abf37ef8c57dfb1d0b320e27bc83ff3cf6f5b484b656d61c6102c0d0f60937450d5087e7a2d7decb8c475461dabc8e7831a208209e922155d7f5cd8c56615e85e01d857c45c2d0279fd53c3e0b983dadf138f4f2b81b33e7fb49bc3f47d903bed1b1e1dcd09aab4020677a214695b14221f399d43fab8eefa6d082693fbd57df1788bbbb75e4393c4951aea55fdea1aa19a3a63251185131baa07d05ed105dcb361c0f9bbd48edc4fdd4d1603d4e61785c35b63d5ace3bcac1bad3c74ffb3b9ad82a85c808db74cedee13c12fb86354389a9eddbea0ad64193b54c27ae9ba60500acdc697e39d393e290bce9d7c381a797bbd6975c624e5bed7f34917c658508975f36f2cf4d85dc64cba8682dcca8b6a5851edf31676f6b37ace2688b1473c6e3c4871ed4fe2afea4ab5554ba936fec581f5288f9fb3c44937818af7914ac67f192629ec1dd37d50545ba71654144845bef1509e5e35cd84f8ee281c3ba5b1a662a890dde4b1df96daed1f6e343b3616fbb8a8694c9f12c663b39f6b8f784dbc3ece4404ac2f1b5bd9c879a6e43653ff6bf230e9bcd5f66acf5688c5bef4d3e87a6ab68da0d7fa6f086f11ccb905b4281b2e44b4f2dc3d584830b5871c67dffedb108f6b6d49043ee0717913214bdaff5e81dbed779012bea6d1537c7d7ac1ea8b36892f7f88cc5663f412340f717b341d8c2d83a759338085e3adc5ac33a71bf4b92860fe3b9b18d615c13f0eea810bcd915d535371f4e6b5049bab53caaa97346469e45dc152599481096553ce20e9831c1993763df} := by
  refine ⟨?witness, ?property⟩
  case property => conv_rhs => whnf
def v2004917 := seed2004917.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f2004917 := bigFactor 2004917 v2004917 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 2004917 ≤ span (cover 2004917))]; decide +kernel)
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


section
open OMA.QuadraticRecord
namespace OMA.QuadraticChallenger.IntervalScan

inductive Layout where
  | block (length exponent : ℕ)
  | join (left right : Layout)

def Layout.width : Layout → ℕ
  | .block n _ => n
  | .join left right => left.width + right.width

def Layout.sized : Layout → Bool
  | .block n e => decide (n ≤ 2^e)
  | .join left right => left.sized && right.sized

def Layout.read (r : Row) (a : ℕ) : Layout → Chunk
  | .block n e => r.chunk a n e
  | .join left right => (left.read r a).join (right.read r (a+left.width)) right.width

theorem Layout.read_ok (layout : Layout) (r : Row) (a : ℕ) (ha : 0<a)
    (endAt : a+layout.width ≤ r.D+1) (sizes : layout.sized=true) :
    r.Read a layout.width (layout.read r a) := by
  induction layout generalizing a with
  | block n e =>
    simpa only [width,read] using r.check (a:=a) (n:=n) e rfl ha
      (by simpa only [sized,decide_eq_true_eq] using sizes) endAt
  | join left right ihl ihr =>
    change a+(left.width+right.width)≤r.D+1 at endAt
    have both : left.sized=true ∧ right.sized=true := by simpa only [sized,Bool.and_eq_true] using sizes
    obtain ⟨hl,hr⟩ := both
    exact r.glue (ihl a ha (by omega) hl)
      (ihr (a+left.width) (by omega) (by omega) hr)

theorem of_layout (r : Row) (layout : Layout) {b : Chunk}
    (size : layout.width=r.D) (safe : layout.sized=true)
    (cert : layout.read r 1=b) : r.Read 1 r.D b := by
  rw [← cert,← size]
  exact layout.read_ok r 1 (by decide) (by omega) safe
end OMA.QuadraticChallenger.IntervalScan
end

section
open OMA.QuadraticRecord
namespace OMA.QuadraticChallenger.IntervalScan
theorem read_at (r : Row) (a n : ℕ) (l : Layout) {b : Chunk}
    (width : l.width=n) (start : 0<a) (last : a+n≤r.D+1)
    (sizes : l.sized=true) (value : l.read r a=b) : r.Read a n b := by
  rw [←value,←width]
  exact l.read_ok r a start (width ▸ last) sizes
end OMA.QuadraticChallenger.IntervalScan
end

section
open OMA.QuadraticRecord
namespace OMA.QuadraticChallenger.IntervalScan
theorem certified {r : Row} {a n : ℕ} {b : Chunk} (l : Layout)
    (w : l.width=n := by decide) (start : 0<a := by decide)
    (last : a+n≤r.D+1 := by decide) (sizes : l.sized=true := by decide)
    (val : l.read r a=b := by decide +kernel) : r.Read a n b :=
  read_at r a n l w start last sizes val
end OMA.QuadraticChallenger.IntervalScan
end
open OMA.QuadraticChallenger.IntervalScan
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def primeBits : {n : ℕ // n=sieve20} := by
  refine ⟨?_,?_⟩
  rotate_left
  conv_rhs => whnf
def prime20 : ℕ := primeBits.1
theorem prime20_ok (j : ℕ) (hj : j<2^15) :
    prime20.testBit j = decide (j≤20000 ∧ j.Prime) := by
  have hn : sieve20 = prime20 := primeBits.2.symm
  rw [← hn];exact sieve20_ok j hj
end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open OMA.S_oeis_a394750
def xs1 : List Factor := [f5]
def r1 : Row := ⟨1,5,6,128,xs1,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan1 : r1.Read 1 5 ⟨0,0,2,4,121024931591486,121024931591576⟩ :=
  OMA.QuadraticChallenger.IntervalScan.of_layout _ (.block 5 3) (by decide) (by decide +kernel) (by decide +kernel)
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
theorem scan43 : r43.Read 1 173 ⟨0,0,26,1150,109986350061233,109986350063309⟩ :=
  OMA.QuadraticChallenger.IntervalScan.of_layout _ (.block 173 8) (by decide) (by decide +kernel) (by decide +kernel)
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
theorem scan73 : r73.Read 1 293 ⟨0,0,32,1676,93256638761888,93257789009484⟩ :=
  OMA.QuadraticChallenger.IntervalScan.of_layout _ (.block 293 9) (by decide) (by decide +kernel) (by decide +kernel)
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
theorem scan109 : r109.Read 1 437 ⟨0,0,24,2091,81896752378290,81899862187502⟩ :=
  OMA.QuadraticChallenger.IntervalScan.of_layout _ (.block 437 9) (by decide) (by decide +kernel) (by decide +kernel)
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
theorem scan283 : r283.Read 1 1133 ⟨0,0,48,12062,77159950748381,77173754135129⟩ :=
  OMA.QuadraticChallenger.IntervalScan.of_layout _ (.join (.join (.block 512 9) (.block 512 9)) (.block 109 10)) (by decide) (by decide +kernel) (by decide +kernel)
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
theorem scan619 : r619.Read 1 2477 ⟨0,0,52,25485,73208165625773,73208602948925⟩ :=
  OMA.QuadraticChallenger.IntervalScan.of_layout _ (.join (.join (.join (.join (.block 256 8) (.block 256 8)) (.join (.block 256 8) (.block 256 8))) (.join (.block 512 9) (.block 512 9))) (.block 429 11)) (by decide) (by decide +kernel) (by decide +kernel)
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
theorem scan2293 : r2293.Read 1 9173 ⟨0,0,174,303966,73307710401540,73309263028438⟩ :=
  OMA.QuadraticChallenger.IntervalScan.of_layout _ (.join (.join (.join (.join (.join (.join (.block 256 8) (.block 256 8)) (.join (.block 256 8) (.block 256 8))) (.join (.block 512 9) (.block 512 9))) (.join (.block 1024 10) (.block 1024 10))) (.join (.block 2048 11) (.block 2048 11))) (.block 981 13)) (by decide) (by decide +kernel) (by decide +kernel)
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
theorem scan6163 : r6163.Read 1 24653 ⟨0,0,387,2046656,72477128047320,72544996285724⟩ :=
  OMA.QuadraticChallenger.IntervalScan.of_layout _ (.join (.join (.join (.join (.join (.join (.block 512 9) (.block 512 9)) (.block 1024 10)) (.block 2048 11)) (.block 4096 12)) (.block 8192 13)) (.block 8269 14)) (by decide) (by decide +kernel) (by decide +kernel)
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
theorem scan7759 : r7759.Read 1 31037 ⟨0,0,370,2359533,71808956633966,71879381968488⟩ :=
  OMA.QuadraticChallenger.IntervalScan.of_layout _ (.join (.join (.join (.join (.join (.join (.block 512 9) (.block 512 9)) (.block 1024 10)) (.block 2048 11)) (.block 4096 12)) (.block 8192 13)) (.block 14653 14)) (by decide) (by decide +kernel) (by decide +kernel)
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
  have part0 : r23929.Read 1 16384 ⟨-16,-2116,204,540234,69399956446326,69456618369878⟩ := certified (.join (.join (.join (.join (.join (.block 512 9) (.block 512 9)) (.block 1024 10)) (.block 2048 11)) (.block 4096 12)) (.block 8192 13))
  have part1 : r23929.Read 16385 16384 ⟨218,2086236,382,2115516,3800857760986,3813762524520⟩ := r23929.check 14 (by decide +kernel)
  have part2 : r23929.Read 32769 32768 ⟨-340,-7061322,708,7215602,-3628341120723,-3614915893527⟩ := r23929.check 15 (by decide +kernel)
  have part3 : r23929.Read 65537 30181 ⟨138,2785188,726,3085212,988466812348,998702105218⟩ := r23929.check 16 (by decide +kernel)
  exact (r23929.glue (r23929.glue (r23929.glue part0 part1) part2) part3)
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
  have part0 : r42739.Read 1 16384 ⟨22,-236892,252,764734,68909780528821,68966426240867⟩ := certified (.join (.join (.join (.join (.join (.block 512 9) (.block 512 9)) (.block 1024 10)) (.block 2048 11)) (.block 4096 12)) (.block 8192 13))
  have part1 : r42739.Read 16385 16384 ⟨8,-162234,328,756308,-47002249415,-34179644763⟩ := r42739.check 14 (by decide +kernel)
  have part2 : r42739.Read 32769 32768 ⟨98,4836028,622,5542852,1268686709165,1281728093793⟩ := r42739.check 15 (by decide +kernel)
  have part3 : r42739.Read 65537 65536 ⟨-298,-13265734,1036,15513326,-1670740667101,-1657122250629⟩ := r42739.check 16 (by decide +kernel)
  have part4 : r42739.Read 131073 39885 ⟨170,5877186,1322,7027986,675329822734,683345121570⟩ := r42739.check 17 (by decide +kernel)
  exact (r42739.glue (r42739.glue (r42739.glue (r42739.glue part0 part1) part2) part3) part4)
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
  have part0 : r56269.Read 1 16384 ⟨-48,-366464,206,599222,66298304127042,66354947639262⟩ := certified (.join (.join (.join (.join (.join (.block 512 9) (.block 512 9)) (.block 1024 10)) (.block 2048 11)) (.block 4096 12)) (.block 8192 13))
  have part1 : r56269.Read 16385 16384 ⟨104,846228,342,876838,1490886164520,1503696209416⟩ := r56269.check 14 (by decide +kernel)
  have part2 : r56269.Read 32769 32768 ⟨150,2385856,574,2845468,1136129107615,1149101123407⟩ := r56269.check 15 (by decide +kernel)
  have part3 : r56269.Read 65537 65536 ⟨-214,-8000046,986,11121940,-1026356578257,-1013033634345⟩ := r56269.check 16 (by decide +kernel)
  have part4 : r56269.Read 131073 94005 ⟨8,-8662526,1466,14759346,-116316939666,-103730947394⟩ := r56269.check 17 (by decide +kernel)
  exact (r56269.glue (r56269.glue (r56269.glue (r56269.glue part0 part1) part2) part3) part4)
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
  have part0 : r82009.Read 1 16384 ⟨-64,-498200,222,783900,64460523958488,64517166244306⟩ := certified (.join (.join (.join (.join (.join (.block 512 9) (.block 512 9)) (.block 1024 10)) (.block 2048 11)) (.block 4096 12)) (.block 8192 13))
  have part1 : r82009.Read 16385 16384 ⟨76,937852,368,1454892,1205061672225,1217864318093⟩ := r82009.check 14 (by decide +kernel)
  have part2 : r82009.Read 32769 32768 ⟨94,249648,622,3921692,522575273281,535502773597⟩ := r82009.check 15 (by decide +kernel)
  have part3 : r82009.Read 65537 65536 ⟨42,9319398,1012,13276038,448118462366,461226279106⟩ := r82009.check 16 (by decide +kernel)
  have part4 : r82009.Read 131073 131072 ⟨-292,-35620922,1678,39537172,-917570168919,-903865949145⟩ := r82009.check 17 (by decide +kernel)
  have part5 : r82009.Read 262145 65893 ⟨144,9410704,2340,14712504,295270871077,302416722499⟩ := r82009.check 17 (by decide +kernel)
  exact (r82009.glue (r82009.glue (r82009.glue (r82009.glue (r82009.glue part0 part1) part2) part3) part4) part5)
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
  have part0 : r90073.Read 1 1024 ⟨10,9386,50,14358,70344629655331,70344629692195⟩ := certified (.join (.join (.block 256 8) (.block 256 8)) (.join (.block 256 8) (.block 256 8)))
  have part1 : r90073.Read 1025 1024 ⟨-28,-13152,80,23540,-5314501435496,-5314501398632⟩ := certified (.join (.join (.block 256 8) (.block 256 8)) (.join (.block 256 8) (.block 256 8)))
  have part2 : r90073.Read 2049 1024 ⟨-32,-16174,70,22888,-3525737389807,-3525737352943⟩ := certified (.join (.join (.block 256 8) (.block 256 8)) (.join (.block 256 8) (.block 256 8)))
  have part3 : r90073.Read 3073 1024 ⟨8,29030,110,53174,1209466474128,1209466510992⟩ := certified (.join (.join (.block 256 8) (.block 256 8)) (.join (.block 256 8) (.block 256 8)))
  have part4 : r90073.Read 4097 2048 ⟨18,8772,88,54993,848426933960,848436290484⟩ := certified (.join (.join (.block 512 9) (.block 512 9)) (.join (.block 512 9) (.block 512 9)))
  have part5 : r90073.Read 6145 2048 ⟨6,-34084,148,125159,21168425439,21171723489⟩ := certified (.join (.join (.block 512 9) (.block 512 9)) (.join (.block 512 9) (.block 512 9)))
  have part6 : r90073.Read 8193 4096 ⟨-14,-100018,128,153226,-561119265220,-561098251386⟩ := certified (.join (.join (.block 1024 10) (.block 1024 10)) (.join (.block 1024 10) (.block 1024 10)))
  have part7 : r90073.Read 12289 4096 ⟨-10,50722,206,330886,-102884622500,-102877245034⟩ := certified (.join (.join (.block 1024 10) (.block 1024 10)) (.join (.block 1024 10) (.block 1024 10)))
  have part8 : r90073.Read 16385 8192 ⟨-18,170666,152,312488,-156401477100,-156372880408⟩ := certified (.join (.join (.block 2048 11) (.block 2048 11)) (.join (.block 2048 11) (.block 2048 11)))
  have part9 : r90073.Read 24577 8192 ⟨102,278718,238,569662,1183134020703,1183144052429⟩ := certified (.join (.join (.block 2048 11) (.block 2048 11)) (.join (.block 2048 11) (.block 2048 11)))
  have part10 : r90073.Read 32769 16384 ⟨38,-698774,274,1522948,176576046309,176608903111⟩ := certified (.join (.join (.block 4096 12) (.block 4096 12)) (.join (.block 4096 12) (.block 4096 12)))
  have part11 : r90073.Read 49153 16384 ⟨-86,-586946,254,1132754,-598667385268,-598655844704⟩ := certified (.join (.join (.block 4096 12) (.block 4096 12)) (.join (.block 4096 12) (.block 4096 12)))
  have part12 : r90073.Read 65537 32768 ⟨216,6709174,576,8487516,1353636719363,1353672018641⟩ := certified (.join (.join (.block 8192 13) (.block 8192 13)) (.join (.block 8192 13) (.block 8192 13)))
  have part13 : r90073.Read 98305 32768 ⟨74,2533254,348,3247434,363341313622,363353810598⟩ := certified (.join (.join (.block 8192 13) (.block 8192 13)) (.join (.block 8192 13) (.block 8192 13)))
  have part14 : r90073.Read 131073 65536 ⟨-290,-15418844,592,17931698,-1147475617503,-1147438043811⟩ := certified (.join (.join (.block 16384 14) (.block 16384 14)) (.join (.block 16384 14) (.block 16384 14)))
  have part15 : r90073.Read 196609 65536 ⟨-202,-12247078,590,14122772,-655790374976,-655776666160⟩ := certified (.join (.join (.block 16384 14) (.block 16384 14)) (.join (.block 16384 14) (.block 16384 14)))
  have part16 : r90073.Read 262145 98149 ⟨208,14072756,676,14659978,559197776957,559233440823⟩ := certified (.join (.join (.block 32768 15) (.block 32768 15)) (.block 32613 16))
  exact (r90073.glue (r90073.glue (r90073.glue (r90073.glue (r90073.glue (r90073.glue (r90073.glue (r90073.glue (r90073.glue part0 part1) (r90073.glue part2 part3)) (r90073.glue part4 part5)) (r90073.glue part6 part7)) (r90073.glue part8 part9)) (r90073.glue part10 part11)) (r90073.glue part12 part13)) (r90073.glue part14 part15)) part16)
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
  have part0 : r153409.Read 1 1024 ⟨22,9486,50,9930,71166881506432,71166881543296⟩ := certified (.join (.join (.block 256 8) (.block 256 8)) (.join (.block 256 8) (.block 256 8)))
  have part1 : r153409.Read 1025 1024 ⟨-22,-8108,54,15248,-4000140214333,-4000140177469⟩ := certified (.join (.join (.block 256 8) (.block 256 8)) (.join (.block 256 8) (.block 256 8)))
  have part2 : r153409.Read 2049 1024 ⟨-48,-12642,66,18864,-4835728156736,-4835728119872⟩ := certified (.join (.join (.block 256 8) (.block 256 8)) (.join (.block 256 8) (.block 256 8)))
  have part3 : r153409.Read 3073 1024 ⟨26,24712,72,27392,2325322904255,2325322941119⟩ := certified (.join (.join (.block 256 8) (.block 256 8)) (.join (.block 256 8) (.block 256 8)))
  have part4 : r153409.Read 4097 2048 ⟨18,-24356,84,73897,515893464432,515902820956⟩ := certified (.join (.join (.block 512 9) (.block 512 9)) (.join (.block 512 9) (.block 512 9)))
  have part5 : r153409.Read 6145 2048 ⟨-42,-100774,132,122727,-2023120168723,-2023116870673⟩ := certified (.join (.join (.block 512 9) (.block 512 9)) (.join (.block 512 9) (.block 512 9)))
  have part6 : r153409.Read 8193 4096 ⟨-48,-12934,122,166946,-1130515340663,-1130494326829⟩ := certified (.join (.join (.block 1024 10) (.block 1024 10)) (.join (.block 1024 10) (.block 1024 10)))
  have part7 : r153409.Read 12289 4096 ⟨46,242862,196,334846,1176830726258,1176838103724⟩ := certified (.join (.join (.block 1024 10) (.block 1024 10)) (.join (.block 1024 10) (.block 1024 10)))
  have part8 : r153409.Read 16385 8192 ⟨22,114808,122,215752,330814137136,330842730778⟩ := certified (.join (.join (.block 2048 11) (.block 2048 11)) (.join (.block 2048 11) (.block 2048 11)))
  have part9 : r153409.Read 24577 8192 ⟨-6,-375026,170,563084,-193128555316,-193118525638⟩ := certified (.join (.join (.block 2048 11) (.block 2048 11)) (.join (.block 2048 11) (.block 2048 11)))
  have part10 : r153409.Read 32769 16384 ⟨2,-139714,224,941710,17356206853,17389034559⟩ := certified (.join (.join (.block 4096 12) (.block 4096 12)) (.join (.block 4096 12) (.block 4096 12)))
  have part11 : r153409.Read 49153 16384 ⟨-28,802294,332,2133990,-83168591206,-83157076132⟩ := certified (.join (.join (.block 4096 12) (.block 4096 12)) (.join (.block 4096 12) (.block 4096 12)))
  have part12 : r153409.Read 65537 32768 ⟨166,3423306,436,4013922,815396561086,815431666158⟩ := certified (.join (.join (.block 8192 13) (.block 8192 13)) (.join (.block 8192 13) (.block 8192 13)))
  have part13 : r153409.Read 98305 32768 ⟨214,-952232,644,7669496,695853323362,695865663402⟩ := certified (.join (.join (.block 8192 13) (.block 8192 13)) (.join (.block 8192 13) (.block 8192 13)))
  have part14 : r153409.Read 131073 65536 ⟨70,4826,470,5896844,184862828061,184899407719⟩ := certified (.join (.join (.block 16384 14) (.block 16384 14)) (.join (.block 16384 14) (.block 16384 14)))
  have part15 : r153409.Read 196609 65536 ⟨-410,-6561210,674,10098696,-944703476784,-944690474134⟩ := certified (.join (.join (.block 16384 14) (.block 16384 14)) (.join (.block 16384 14) (.block 16384 14)))
  have part16 : r153409.Read 262145 131072 ⟨-388,-6136150,956,24380962,-708768496654,-708729733626⟩ := certified (.join (.join (.block 32768 15) (.block 32768 15)) (.join (.block 32768 15) (.block 32768 15)))
  have part17 : r153409.Read 393217 131072 ⟨320,17714406,944,23018606,522503240042,522517558706⟩ := certified (.join (.join (.block 32768 15) (.block 32768 15)) (.join (.block 32768 15) (.block 32768 15)))
  have part18 : r153409.Read 524289 89349 ⟨86,9089212,574,9960140,134181448695,134202540897⟩ := r153409.check 17 (by decide +kernel)
  exact (r153409.glue (r153409.glue (r153409.glue (r153409.glue (r153409.glue (r153409.glue (r153409.glue (r153409.glue (r153409.glue (r153409.glue part0 part1) (r153409.glue part2 part3)) (r153409.glue part4 part5)) (r153409.glue part6 part7)) (r153409.glue part8 part9)) (r153409.glue part10 part11)) (r153409.glue part12 part13)) (r153409.glue part14 part15)) (r153409.glue part16 part17)) part18)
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
  have part0 : r169933.Read 1 16384 ⟨-8,-540768,302,1279398,62877307165205,62933948901985⟩ := certified (.join (.join (.join (.join (.join (.block 512 9) (.block 512 9)) (.block 1024 10)) (.block 2048 11)) (.block 4096 12)) (.block 8192 13))
  have part1 : r169933.Read 16385 16384 ⟨-80,-729680,400,1300772,-1123847731805,-1111048602509⟩ := r169933.check 14 (by decide +kernel)
  have part2 : r169933.Read 32769 32768 ⟨128,2367848,566,3228352,906481297256,919385487644⟩ := r169933.check 15 (by decide +kernel)
  have part3 : r169933.Read 65537 65536 ⟨14,-957516,852,6852178,-21403236096,-8426957220⟩ := r169933.check 16 (by decide +kernel)
  have part4 : r169933.Read 131073 131072 ⟨180,39403882,1884,50146612,613460144143,626581115235⟩ := r169933.check 17 (by decide +kernel)
  have part5 : r169933.Read 262145 262144 ⟨-544,-101471952,3124,124900828,-776119767842,-762452709594⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part6 : r169933.Read 524289 155445 ⟨310,42089768,4628,59251836,306888022131,314778629181⟩ := certified (.join (.block 131072 17) (.block 24373 17))
  exact (r169933.glue (r169933.glue (r169933.glue (r169933.glue (r169933.glue (r169933.glue part0 part1) part2) part3) part4) part5) part6)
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
  have part0 : r211999.Read 1 16384 ⟨-94,-590356,250,800986,60169013772579,60225655473861⟩ := certified (.join (.join (.join (.join (.join (.block 512 9) (.block 512 9)) (.block 1024 10)) (.block 2048 11)) (.block 4096 12)) (.block 8192 13))
  have part1 : r211999.Read 16385 16384 ⟨122,775578,360,1139866,1494898484437,1507697376691⟩ := r211999.check 14 (by decide +kernel)
  have part2 : r211999.Read 32769 32768 ⟨-84,-2718226,578,3229548,-766662773251,-753760288813⟩ := r211999.check 15 (by decide +kernel)
  have part3 : r211999.Read 65537 65536 ⟨182,5708136,954,9768942,641615670622,654580897182⟩ := r211999.check 16 (by decide +kernel)
  have part4 : r211999.Read 131073 131072 ⟨288,18671962,1660,26831470,548870185358,561930971768⟩ := r211999.check 17 (by decide +kernel)
  have part5 : r211999.Read 262145 262144 ⟨-812,-79176840,3130,114963716,-925220402055,-911805862733⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part6 : r211999.Read 524289 262144 ⟨464,38261368,4972,70434924,358239525195,368884620845⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part7 : r211999.Read 786433 61565 ⟨-66,-1411680,4344,20569978,-47100625109,-45848473301⟩ := r211999.check 17 (by decide +kernel)
  exact (r211999.glue (r211999.glue (r211999.glue (r211999.glue (r211999.glue (r211999.glue part0 part1) part2) part3) part4) part5) (r211999.glue part6 part7))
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
  have part0 : r249439.Read 1 2048 ⟨-6,21322,99,66061,61916883821169,61917085165437⟩ := certified (.join (.join (.join (.block 256 8) (.block 256 8)) (.join (.block 256 8) (.block 256 8))) (.join (.block 512 9) (.block 512 9)))
  have part1 : r249439.Read 2049 2048 ⟨9,40370,103,63496,2078730093003,2079183599441⟩ := certified (.join (.block 1024 10) (.block 1024 10))
  have part2 : r249439.Read 4097 4096 ⟨-55,-224725,169,266215,-3518147663215,-3517530040703⟩ := certified (.join (.block 2048 11) (.block 2048 11))
  have part3 : r249439.Read 8193 8192 ⟨-9,39301,273,727115,-102064721432,-101355514732⟩ := certified (.join (.block 4096 12) (.block 4096 12))
  have part4 : r249439.Read 16385 16384 ⟨2,-162591,253,1122766,-34314488477,-33557096757⟩ := certified (.join (.block 8192 13) (.block 8192 13))
  have part5 : r249439.Read 32769 32768 ⟨18,811790,295,1846898,182770423058,183552563636⟩ := certified (.join (.block 16384 14) (.block 16384 14))
  have part6 : r249439.Read 65537 65536 ⟨158,946640,588,9278160,425261599433,426056694037⟩ := certified (.join (.block 32768 15) (.block 32768 15))
  have part7 : r249439.Read 131073 131072 ⟨285,15122110,927,28862942,503380045044,504184323054⟩ := certified (.join (.block 65536 16) (.block 65536 16))
  have part8 : r249439.Read 262145 262144 ⟨-297,-45600351,1416,70234634,-336231923501,-335409508287⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part9 : r249439.Read 524289 262144 ⟨-493,-109050480,2451,172123131,-425629415035,-424986404757⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part10 : r249439.Read 786433 211325 ⟨388,77853978,1889,87332163,265267878823,265474221149⟩ := certified (.join (.block 131072 17) (.block 80253 17))
  exact (r249439.glue (r249439.glue (r249439.glue (r249439.glue (r249439.glue (r249439.glue (r249439.glue (r249439.glue (r249439.glue part0 part1) part2) part3) part4) part5) part6) part7) part8) (r249439.glue part9 part10))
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
  have part0 : r321889.Read 1 2048 ⟨9,15722,90,61099,63376313150535,63376514494803⟩ := certified (.join (.join (.join (.block 256 8) (.block 256 8)) (.join (.block 256 8) (.block 256 8))) (.join (.block 512 9) (.block 512 9)))
  have part1 : r321889.Read 2049 2048 ⟨-35,3471,73,29813,-2296278449532,-2295824943094⟩ := certified (.join (.block 1024 10) (.block 1024 10))
  have part2 : r321889.Read 4097 4096 ⟨24,59861,99,106391,1381890696331,1382508318843⟩ := certified (.join (.block 2048 11) (.block 2048 11))
  have part3 : r321889.Read 8193 8192 ⟨-130,-569854,193,572873,-3388315372133,-3387606165433⟩ := certified (.join (.block 4096 12) (.block 4096 12))
  have part4 : r321889.Read 16385 16384 ⟨121,1305158,249,1327528,1720654002399,1721411388219⟩ := certified (.join (.block 8192 13) (.block 8192 13))
  have part5 : r321889.Read 32769 32768 ⟨-64,-2222539,420,3592626,-584485943058,-583703841598⟩ := certified (.join (.block 16384 14) (.block 16384 14))
  have part6 : r321889.Read 65537 65536 ⟨31,4153268,573,7717323,191627056010,192421877460⟩ := certified (.join (.block 32768 15) (.block 32768 15))
  have part7 : r321889.Read 131073 131072 ⟨390,12213027,1230,37334549,633671419344,634474030098⟩ := certified (.join (.block 65536 16) (.block 65536 16))
  have part8 : r321889.Read 262145 262144 ⟨-241,35800976,1454,69019452,-127373077311,-126558887375⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part9 : r321889.Read 524289 262144 ⟨-473,-33544689,1573,39829170,-327960094633,-327335718941⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part10 : r321889.Read 786433 262144 ⟨359,-26723974,1817,63056195,175086185834,175314491892⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part11 : r321889.Read 1048577 238981 ⟨9,3212402,2664,29727897,4517073910,4931292576⟩ := certified (.join (.block 131072 17) (.block 107909 17))
  exact (r321889.glue (r321889.glue (r321889.glue (r321889.glue (r321889.glue (r321889.glue (r321889.glue (r321889.glue (r321889.glue (r321889.glue part0 part1) part2) part3) part4) part5) part6) part7) part8) (r321889.glue part9 part10)) part11)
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
  have part0 : r328063.Read 1 16384 ⟨-105,-461177,221,802923,57449846181024,57506487854736⟩ := certified (.join (.join (.join (.join (.join (.block 512 9) (.block 512 9)) (.block 1024 10)) (.block 2048 11)) (.block 4096 12)) (.block 8192 13))
  have part1 : r328063.Read 16385 16384 ⟨113,577224,385,1474618,1312138034038,1324936737028⟩ := r328063.check 14 (by decide +kernel)
  have part2 : r328063.Read 32769 32768 ⟨-142,-2844059,635,4394457,-1015107337907,-1002206253641⟩ := r328063.check 15 (by decide +kernel)
  have part3 : r328063.Read 65537 65536 ⟨131,8115770,1076,13921448,567830222438,580785914266⟩ := r328063.check 16 (by decide +kernel)
  have part4 : r328063.Read 131073 131072 ⟨239,5523623,1818,35548042,358534304926,371538650996⟩ := r328063.check 17 (by decide +kernel)
  have part5 : r328063.Read 262145 262144 ⟨24,68058667,2923,97444010,155895519850,169042160642⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part6 : r328063.Read 524289 262144 ⟨-456,-67799831,4681,100917660,-347765023518,-337705614080⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part7 : r328063.Read 786433 262144 ⟨-79,-78523687,4879,109207690,-77149581132,-73484610424⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part8 : r328063.Read 1048577 262144 ⟨231,71463233,4798,102019305,122068246551,123846748451⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part9 : r328063.Read 1310721 1533 ⟨44,37305,1024,1048576,19670786084,19671107168⟩ := r328063.check 17 (by decide +kernel)
  exact (r328063.glue (r328063.glue (r328063.glue (r328063.glue (r328063.glue (r328063.glue (r328063.glue part0 part1) part2) part3) part4) part5) (r328063.glue part6 part7)) (r328063.glue part8 part9))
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
  have part0 : r349513.Read 1 16384 ⟨-110,-550746,278,878628,56910177243318,56966818915468⟩ := certified (.join (.join (.join (.join (.join (.block 512 9) (.block 512 9)) (.block 1024 10)) (.block 2048 11)) (.block 4096 12)) (.block 8192 13))
  have part1 : r349513.Read 16385 16384 ⟨126,657524,330,1159460,1439063622569,1451862312987⟩ := r349513.check 14 (by decide +kernel)
  have part2 : r349513.Read 32769 32768 ⟨-164,-2761806,618,3208168,-1112036391106,-1099135400484⟩ := r349513.check 15 (by decide +kernel)
  have part3 : r349513.Read 65537 65536 ⟨266,7563556,914,8378588,879448656609,892403684987⟩ := r349513.check 16 (by decide +kernel)
  have part4 : r349513.Read 131073 131072 ⟨-92,-10552730,1774,23896148,-236460344212,-223460201202⟩ := r349513.check 17 (by decide +kernel)
  have part5 : r349513.Read 262145 262144 ⟨530,123637412,3050,134648800,677025867584,690150392994⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part6 : r349513.Read 524289 262144 ⟨-578,-128130778,5392,204781400,-461591334747,-451585590039⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part7 : r349513.Read 786433 262144 ⟨-516,-106642856,5366,191236146,-308395072253,-304764898947⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part8 : r349513.Read 1048577 262144 ⟨536,101939188,5276,136494860,260597808459,262352531869⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part9 : r349513.Read 1310721 87333 ⟨2,4759518,4406,24972730,1672443947,2057393387⟩ := r349513.check 17 (by decide +kernel)
  exact (r349513.glue (r349513.glue (r349513.glue (r349513.glue (r349513.glue (r349513.glue (r349513.glue part0 part1) part2) part3) part4) part5) (r349513.glue part6 part7)) (r349513.glue part8 part9))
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
  have part0 : r501229.Read 1 16384 ⟨-128,-425966,270,773024,56376652608524,56433294275298⟩ := certified (.join (.join (.join (.join (.join (.block 512 9) (.block 512 9)) (.block 1024 10)) (.block 2048 11)) (.block 4096 12)) (.block 8192 13))
  have part1 : r501229.Read 16385 16384 ⟨148,909774,394,1711064,1709959569883,1722758220723⟩ := r501229.check 14 (by decide +kernel)
  have part2 : r501229.Read 32769 32768 ⟨-146,-3825488,644,4991370,-1143999522944,-1131098834262⟩ := r501229.check 15 (by decide +kernel)
  have part3 : r501229.Read 65537 65536 ⟨126,5017586,1086,13359810,448902882858,461855729862⟩ := r501229.check 16 (by decide +kernel)
  have part4 : r501229.Read 131073 131072 ⟨158,-5129210,1742,28832742,144210945573,157196780607⟩ := r501229.check 17 (by decide +kernel)
  have part5 : r501229.Read 262145 262144 ⟨364,44203834,3070,99313002,322822863634,335867665712⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part6 : r501229.Read 524289 262144 ⟨-44,30632212,4682,68049028,-9043751529,755924619⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part7 : r501229.Read 786433 262144 ⟨-286,-122001280,5232,176709938,-178968995233,-175479115449⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part8 : r501229.Read 1048577 262144 ⟨-962,-112734864,5202,132389100,-402633413007,-400978340811⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part9 : r501229.Read 1310721 262144 ⟨238,37179932,4614,72070000,87890502118,88815626286⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part10 : r501229.Read 1572865 262144 ⟨450,110548262,5228,148534280,153801625244,154377048012⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part11 : r501229.Read 1835009 169909 ⟨82,26674162,4572,48675766,26722800163,26985931143⟩ := certified (.join (.block 131072 17) (.block 38837 17))
  exact (r501229.glue (r501229.glue (r501229.glue (r501229.glue (r501229.glue (r501229.glue (r501229.glue part0 part1) part2) part3) part4) part5) (r501229.glue part6 part7)) (r501229.glue (r501229.glue part8 part9) (r501229.glue part10 part11)))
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
  have part0 : r752293.Read 1 16384 ⟨-97,-428845,265,952271,55661661321523,55718302986249⟩ := certified (.join (.join (.join (.join (.join (.block 512 9) (.block 512 9)) (.block 1024 10)) (.block 2048 11)) (.block 4096 12)) (.block 8192 13))
  have part1 : r752293.Read 16385 16384 ⟨27,689622,327,949820,526124642729,538923278969⟩ := r752293.check 14 (by decide +kernel)
  have part2 : r752293.Read 32769 32768 ⟨-2,-1583139,638,2865969,-190624575860,-177723999986⟩ := r752293.check 15 (by decide +kernel)
  have part3 : r752293.Read 65537 65536 ⟨-86,-319464,910,8407041,-217593014075,-204641008597⟩ := r752293.check 16 (by decide +kernel)
  have part4 : r752293.Read 131073 131072 ⟨272,8271190,1575,26165502,386979552255,399959538783⟩ := r752293.check 17 (by decide +kernel)
  have part5 : r752293.Read 262145 262144 ⟨-187,-8659830,2653,50185831,-162810101469,-149801227457⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part6 : r752293.Read 524289 262144 ⟨687,153170748,5347,182998365,436466363143,446162422453⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part7 : r752293.Read 786433 262144 ⟨365,44848655,4875,70910601,160677017794,164089932750⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part8 : r752293.Read 1048577 262144 ⟨-812,-131671868,5358,160435628,-309149012134,-307552619260⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part9 : r752293.Read 1310721 262144 ⟨87,-59937773,4912,132368922,16192054277,17071451223⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part10 : r752293.Read 1572865 262144 ⟨-816,-75696179,5119,108957241,-231680872664,-231141751666⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part11 : r752293.Read 1835009 262144 ⟨-132,-75168694,4899,110168726,-39874147871,-39517698449⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part12 : r752293.Read 2097153 262144 ⟨75,-3328927,4929,77571540,16911985669,17161276061⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part13 : r752293.Read 2359297 262144 ⟨406,106505045,5708,224598125,93242817345,93424886425⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part14 : r752293.Read 2621441 262144 ⟨331,71894017,4875,93606773,70022449818,70160076502⟩ := certified (.join (.block 131072 17) (.block 131072 17))
  have part15 : r752293.Read 2883585 125589 ⟨-118,-5442332,4479,30148872,-23271088264,-23217536108⟩ := r752293.check 17 (by decide +kernel)
  exact (r752293.glue (r752293.glue (r752293.glue (r752293.glue (r752293.glue (r752293.glue (r752293.glue (r752293.glue part0 part1) part2) part3) part4) part5) (r752293.glue part6 part7)) (r752293.glue (r752293.glue part8 part9) (r752293.glue part10 part11))) (r752293.glue (r752293.glue part12 part13) (r752293.glue part14 part15)))
theorem prod752293 :
    let u := qFast prime20 (crop (maskOf 20000 xs752293) 20001) 15
    461779966657752*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 461779966660012*u.2 := by decide +kernel
theorem interval752293 : (8196390:ℝ)/1000000 ≤ hardyLittlewoodConst 752293 ∧ hardyLittlewoodConst 752293 ≤ (8218844:ℝ)/1000000 := by
  apply checked_record (k:=752293) (D:=3009173) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
    (l:=(56188322658657:ℝ)/scale) (u:=(56336612741451:ℝ)/scale)
    xs752293 ⟨376146, rfl⟩ rfl rfl scan752293 (by decide) (by decide) prime20_ok
    461779966657752 461779966660012 prod752293
  all_goals norm_num [scale]
end OMA.QuadraticRecord

namespace OMA.QuadraticRecord
open OMA.S_oeis_a394750
def candidates : Finset ℕ := {1,43,73,109,283,619,2293,6163,7759,23929,42739,56269,82009,90073,153409,169933,211999,249439,321889,328063,349513,501229,752293,1354363}
end OMA.QuadraticRecord

section
namespace OMA.QuadraticChallenger.FastRun
def tile (v w : Nat) : Nat → Nat → Nat
  | 0, k => if k == 0 then 0 else v
  | fuel+1, k =>
    if k ≤ 1 then if k == 0 then 0 else v else
      let half := tile v w fuel (k/2)
      let twice := half ||| (half <<< (w*(k/2)))
      if k%2 == 0 then twice else twice ||| (v <<< (w*(k-1)))
def repeatTo (v w size : Nat) : Nat :=
  if size ≤ w then v &&& ((1 <<< size)-1) else
  let count := (size+w-1)/w
  (v * tile 1 w 19 count) &&& ((1 <<< size)-1)
def smallest : Nat := 0x1bff5ff600301e80140060077f7800c00afe9001803400e003008807c006fd9002800dfa6fd1001801401a003003802c00602500e800df76005001bed5f66003002beb40060137d3800df46fa1001801c00a003006be54006005003800c02e02900180740160037bf8014006011012800c00a03b001802ded60037b3801c00601f002800deb6f590018015ea60037a7bd340060077a3800de8600500180bc00e0030028044006f31006800c016f29001bc9400a00300380d400600578b800c022007001bc35e160037838014006017005800c00aef9001801c056003777bbb400600b002800c04a00d0018015db600300ebb54006ed1008800c00e005001804dd86003002801c006eb975b800c06aeb1001803400a003005805c006005009800dd36025001ba5400e003747801400603d743800c00a02f001b9f4016003003b9d4006e71002800dcd6007001801403a003006b974006e5972b800c026005001801dc960030028034006029003800dc7600b001b8d400a003717804c006005713800c00ee21001b87402e00370b801400600d01d800c00ae0900180940220036ffb7f4006007002800dbe602b001801400e0036f3b79400600b01a800dbb6005001b755ba6003002b734006dc96e3800c01a007001b6f400a0036db802c00600500f800db5600d001801db46003005801400603b003800c00a017001b635b160036c3b614006d81002800c00ed790018014016003009801c006d69017800c02e005001802c01a003002b5540060076a7800c05201300180ac00a00369fb4f4006005008800c03e00b001b4b5a560030038014006d2168f800c00a0070018045a26003687803400602f002800da06d0100180159f600367b807c006cf1003800d9d6005001b3959c6003002809400600b009800c00e011001807400a003663801c006005006800d976cb9001b2d59660030088014006007014800c00a035001b27400e003005b254006c91002800c01ac890018015906003003805c00601f63b800d8e6005001b1b4016003002804c006c6162f800d8b601d001801c00a00300b80bc006005003800c056c41001803403e00301a8014006c31617800c00a00b001b09401a00300e801c006013002800c016c1100180158160036038044006007012800d7f6005001afd400e00300280ac006be9005800c022be1001af7400a00300380340060055e7800d796007001805d78600300f8014006bb95db800c00a029001801c03a003009802c00600d002800d736b990018015726003005ae34006b89006800c00e00500180456f6003002801c00601d5b7800c04a017001ad9400a003014ad740060055ab800c01ab51001802c00e0035a3801400602b59f800c00a00d001804c05e003003acb4006b29002800d6460070018015636003008ac54006b11009800c016005001801d6060030028074006035003800d5e6af1001abb400a003573ab94006005005800c00ead900180bc022003567801400600b00f800c00aac1001aaf4052003006aad4006007002800d556aa9001801400e00354f802c006a9954b800d5260050018095516003002aa14006a8153f800d4f6007001a9d400a0035378044006005533800d4c6a61001801c01600352b8014006013003800c00aa49001802c04a003015a8f4006a39002800c00ea31001801402600300b801c006a2150f800c01a0050018075426003002807c006007008800c01600d001a7f400a0034fba7d40060054f7800d3d602b00180453c600300380140069d9005800c00a007001803402e0034e380a400600b002800c05e013001801401a003012a6b40069a9003800d346005001805d336003002802c00601f4c7800c00e989001a61400a003005801c0060054bb800c052971001804d2d600300e80140060074af800c00a959001a55400e0034a7a534006949002800d2860170018014022003003a4d400600d497800d256005001a495246003002a474006011006800c02e00b001801c00a003483a414006005003800c0168f9001a3d403a00347780140068e9015800c00a8e1001a3751b600300f801c006025002800d19600d001801518600345fa2f400600700b800c022005001a2b400e003002a29400602f44f800d13601f001803400a003003802c006005012800d10600700180a401a0030058014006871008800c00a869001801c02600342fa174006859002800d0a68510018014016003006807400684141f800c00e005001802d066003002801c006829413800d046821001807c00a003009a054006005407800c03a00b001a01400e00300b801400600d3fb800c00a0130019fb4fd600300380ac0067e1002800cfb60070018014fa60033e79f340067c9005800cf86005001801cf760030029ed400600b003800c01a025001804c00a0033cf9e7400600500e800c00e00d0019e34f160030148014006011009800c00a779001805cee60030059db4006007002800c03e761001801400e0033ab9d540067513a7800ce960050019d14016003002804400602b39b800c026007001802c00a003393807c00600538f800c022017001801ce260030068014006709003800c00a00b0019bf4df600337b80340066f1002800c00e01d001801405200336f801c0066d9008800cda60050019b3404a0030029b14006007005800cd766b9001804400a00300e9ab4006005006800cd466a10019a74026003003801400602900b800c00a0070019a14d0600333f802c006679002800c01a011001801403e0030059994006017003800ccb60050019954ca60030029934006649323800c00e64100198f400a003012801c006005317800cc56013001802cc4600330f801400600730b800c00a611001983400e003303805c00601d002800cbf600b0018014be600300380940060112f3800c016005001804cbb600300297540065d12e7800cb965c9001801c00a0032df8034006005003800cb6601f00196b4b560032d3801400600b2cf800c00a5990019654b260032c7801c00600d002800c022581001801402e0032bb802c006007006800c026005001959400e00300295740060252ab800c03a551001805c00a003003804c006005008800c01a007001807c0160032978014006529293800c00a00d001801ca3600328b9454006511002800ca165090018014a0600327f93f400601300f800c00e00500180349d6003002801c0064e100e800c016011001935400a0032679334006005263800c02e4c100192f400e00300880140064b1005800c00a4a90018074946003003927400600b002800c9260070018014916003009803400648123f800c03e005001801c022003002802c006469003800c8c6013001917400a0030059154006005227800c00e449001911488600321f8014006017006800c00a01d00190b40160032139094006007002800c836419001801400e0032078044006409203800c01a0050018ff47f60030028fd40063f1009800c0220070018f9400a0031ef805c0060051eb800c0163d1001801c7960031e3801400601f003800c00a3b9001803476600300b8eb40063a9002800c00e3a1001801401a0031cb801c00600b1c7800c716005001804403a003002804c0060071bb800c6e63710018db400a003006802c0060051af800c6b63590018d5402e003003801400601d1a3800c00a0070018cf467600319b8cd4006013002800c65632900180140160030088c7400600d003800c626005001802c0260030028c14006301006800c00e2f90018bd400a003177801c006005173800c5c600b0018b7402200316b8014006007167800c00a0170018b1400e0030098af4006011002800c56600d00180145560030038a940062a1005800c02e0050018a545260030028a3400600b143800c506281001801c00a00313b8044006005003800c4d6269001899401a00312f801400625912b800c00a251001804c496003005801c006241002800c476239001801446600300688b4006007009800c446005001887400e0030028034006017008800c416209001802c00a00300387f40060050fb800c3e600700180443d60030f3801400600d0ef800c00a00b001801c3a60030e787340061c9002800c0161c100180143760030db804c0061b10d7800c00e0050018694346003002801c006199005800c01a191001863400a00300886140060050bf800c2f600d00185d400e0030b780140060130b3800c00a16100185742b6003003802c006151002800c296007001801402200300584f400613909b800c266005001801c01a0030028494006011003800c236119001845400a0030878434006005083800c00e101001802c1f600300680140060f1077800c00a0e900183941c600306f8034006007002800c1a600b001801400e00306383140060c105f800c01600500182d416600300282b400600d053800c146007001827400a00304b8254006005005800c116089001801c10600303f801400600b003800c00a07100181b40d60030338194006061002800c00e05900180140a6003027801c006049023800c08600500180f407600300280d4006007017800c056029001809400a00300f807400600500b800c02601100180340160030038014006001
def factor (i : Nat) := (smallest >>> (13*(i/2))) &&& 8191
def bankPart (s a : Nat) : Nat → Nat
  | 0 => if a == 0 || a*a%8 != s then 0 else 1 <<< (a*a/8)
  | h+1 => bankPart s a h ||| bankPart s (a+(1 <<< h)) h
def bank (s : Nat) := bankPart s 0 11
def shiftedBank (p s mask : Nat) : Nat :=
  let j := (13-s)*p%8
  (bank s &&& mask) <<< ((j*p+s-5)/8)
def spreadMask (d : Nat) :=
  tile ((1 <<< d)-1) (36*d) 19 ((4096+d-1)/d)
def spread (x : Nat) : Nat → Nat
  | 0 => x
  | s+1 => let d := 1 <<< s
           spread ((x ||| (x <<< (35*d))) &&& spreadMask d) s
def chart (p : Nat) : Nat :=
  if p == 3 then 0x1 else if p == 5 then 0x1000000000000000000000000001000000000 else
  let m := p/2
  let mask := (1 <<< (m*m/8+1))-1
  let src := shiftedBank p 0 mask ||| shiftedBank p 1 mask ||| shiftedBank p 4 mask
  let pos := spread (src % ((1 <<< p)-1)) (Nat.log2 p+1)
  let z := (p*(5*p%8)-5)/8
  (tile 1 36 19 p) ^^^ (pos ||| (1 <<< (36*z)))
def factors (n : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | i+1 =>
    if n ≤ 1 then (0,0) else
    let p := factor n
    let z := (p*(5*p%8)-5)/8
    let a := chart p
    let b := 1 <<< (36*z)
    if p == n then (a,b) else
      let q := n/p
      let (c,d) := factors q i
      (repeatTo a (36*p) (36*n) ^^^ repeatTo c (36*q) (36*n),
       repeatTo b (36*p) (36*n) ||| repeatTo d (36*q) (36*n))
end OMA.QuadraticChallenger.FastRun
end

section
open Finset
namespace OMA.QuadraticChallenger
section Field
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem quadratic_correlation (hF : ringChar F ≠ 2) (a b : F) :
    ∑ x : F, quadraticChar F (x-a) * quadraticChar F (x-b) =
      (if a=b then (Fintype.card F : ℤ) else 0)-1 := by
  classical
  by_cases h : a=b
  · subst b
    have hterm (x : F) : quadraticChar F (x-a) * quadraticChar F (x-a) =
        1 - (if x=a then 1 else 0 : ℤ) := by
      split_ifs with he
      · simp [he]
      · simpa [sq] using quadraticChar_sq_one (sub_ne_zero.mpr he)
    simp_rw [hterm]
    simp [Finset.sum_sub_distrib]
  · let e : F ≃ F := (((Equiv.subRight b).trans (Equiv.inv F)).trans
      (Equiv.mulLeft₀ (b-a) (sub_ne_zero.mpr (Ne.symm h)))).trans (Equiv.addLeft 1)
    have he (x : F) : e x = 1+(b-a)*(x-b)⁻¹ := rfl
    have hterm (x : F) : quadraticChar F (x-a) * quadraticChar F (x-b) =
        quadraticChar F (e x) - (if x=b then 1 else 0 : ℤ) := by
      rw [he]
      by_cases hx : x=b
      · simp [hx]
      · have hn := sub_ne_zero.mpr hx
        have heq : (x-a)*(x-b) = (1+(b-a)*(x-b)⁻¹)*(x-b)^2 := by
          field_simp <;> ring
        rw [if_neg hx,sub_zero,← map_mul,heq,map_mul,quadraticChar_sq_one' hn,mul_one]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib,e.sum_comp,quadraticChar_sum_zero hF,if_neg h]
    simp
end Field
def normBound {I : Type*} [Fintype I] (K : I → I → ℝ) (D : ℝ) :=
  ∀ v : I → ℝ, (∑ i, (∑ j, K i j * v j)^2) ≤ D * ∑ j, (v j)^2
theorem sum_square {I : Type*} [Fintype I] (v : I → ℝ) :
    (∑ j, v j)^2 = ∑ j, ∑ l, v j*v l := by
  rw [sq,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
theorem bound_of_correlation {I : Type*} [Fintype I] [DecidableEq I] (K : I → I → ℝ)
    (D : ℝ) (h : ∀ j l, ∑ i, K i j*K i l = (if j=l then D else 0)-1) : normBound K D := by
  intro v
  calc
    _ = ∑ i, ∑ j, ∑ l, (K i j * K i l)*(v j * v l) := by
      apply sum_congr rfl
      intro i _
      rw [sum_square]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro l _
      ring
    _ = ∑ j, ∑ l, (∑ i, K i j * K i l)*(v j * v l) := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = D * (∑ j, (v j)^2) - (∑ j, v j)^2 := by
      simp_rw [h,sub_mul,one_mul,Finset.sum_sub_distrib,ite_mul,zero_mul]
      rw [sum_square v,Finset.mul_sum]
      simp [sq,mul_assoc]
    _ ≤ _ := sub_le_self _ (sq_nonneg _)
theorem prime_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    normBound (fun i j : F => (quadraticChar F (i-j) : ℝ)) (Fintype.card F : ℝ) := by
  apply bound_of_correlation
  intro j l
  exact_mod_cast quadratic_correlation hF j l
theorem bound_relabel {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
    {K : J → J → ℝ} {D : ℝ} (hK : normBound K D) :
    normBound (fun i j => K (e i) (e j)) D := by
  intro v
  let w := fun j => v (e.symm j)
  have h (i : I) : ∑ j, K (e i) (e j)*v j = ∑ j, K (e i) j*w j := by
    simpa [w] using e.sum_comp (fun j => K (e i) j*w j)
  simp_rw [h]
  calc
    _ = ∑ i : J, (∑ j, K i j*w j)^2 := e.sum_comp _
    _ ≤ _ := hK w
    _ = _ := by rw [← e.sum_comp (fun j => (w j)^2)]; simp [w]
theorem bound_tensor {I J : Type*} [Fintype I] [Fintype J]
    {K : I → I → ℝ} {H : J → J → ℝ} {D E : ℝ} (hD : 0 ≤ D)
    (hK : normBound K D) (hH : normBound H E) :
    normBound (fun i j : I × J => K i.1 j.1 * H i.2 j.2) (D*E) := by
  intro v
  let w := fun i j => ∑ l, H j l * v (i,l)
  have transformed (i : I) (j : J) :
      (∑ u : I×J, K i u.1*H j u.2*v u) = ∑ k, K i k*w k j := by
    rw [Fintype.sum_prod_type]
    simp [w,Finset.mul_sum,mul_assoc]
  calc
    _ = ∑ i : I, ∑ j : J, (∑ k, K i k*w k j)^2 := by
      rw [Fintype.sum_prod_type]
      simp only [transformed]
    _ = ∑ j : J, ∑ i : I, (∑ k, K i k*w k j)^2 := Finset.sum_comm
    _ ≤ ∑ j : J, D * ∑ i : I, (w i j)^2 := sum_le_sum fun j _ => hK (fun i => w i j)
    _ = D * (∑ i : I, ∑ j : J, (w i j)^2) := by rw [← Finset.mul_sum,Finset.sum_comm]
    _ ≤ D * (∑ i : I, E * ∑ j : J, (v (i,j))^2) := by
      apply mul_le_mul_of_nonneg_left _ hD
      exact sum_le_sum fun i _ => hH (fun j => v (i,j))
    _ = D*E*∑ j, (v j)^2 := by rw [← Finset.mul_sum,Fintype.sum_prod_type,mul_assoc]
theorem bound_abs_one {I : Type*} [Fintype I] (K : I → I → ℝ)
    (hK : ∀ i j, |K i j| ≤ 1) : normBound K ((Fintype.card I : ℝ)^2) := by
  intro v
  calc
    _ ≤ ∑ i : I, (Fintype.card I : ℝ) * ∑ j, (v j)^2 := by
      apply sum_le_sum
      intro i _
      apply (Finset.sum_mul_sq_le_sq_mul_sq univ (K i) v).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h : ∑ j, (K i j)^2 ≤ ∑ _j : I, (1:ℝ) := by
        apply sum_le_sum
        intro j _
        rcases abs_le.mp (hK i j) with ⟨hl,hu⟩
        nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+K i j by linarith)]
      simpa using h
    _ = _ := by simp [sq,mul_assoc]
end OMA.QuadraticChallenger
end

section
open Finset
namespace OMA.QuadraticChallenger
structure Model (D q : ℕ) [NeZero q] where
  f : ZMod q → ℝ
  agree : ∀ z : ℤ, f (z : ZMod q) = (jacobiSym z D : ℝ)
  energy : normBound (fun i j => f (i-j)) (D:ℝ)
def ExistsModel (D : ℕ) : Prop :=
  ∃ q : ℕ, ∃ h : NeZero q, q ∣ D ∧ Nonempty (@Model D q h)
theorem bound_mono {I : Type*} [Fintype I] {K : I → I → ℝ} {a b : ℝ}
    (hK : normBound K a) (h : a ≤ b) : normBound K b := by
  intro v
  exact (hK v).trans (mul_le_mul_of_nonneg_right h (by positivity))
theorem model_one : ExistsModel 1 := by
  refine ⟨1,inferInstance,dvd_rfl,⟨⟨fun _ => 1,?_,?_⟩⟩⟩
  · intro z; simp [jacobiSym.one_right]
  · simpa using bound_abs_one (fun _ _ : ZMod 1 => (1:ℝ)) (fun _ _ => by norm_num)
theorem model_prime_power (p e : ℕ) (hp : p.Prime) (he : 0<e)
    (ho : Odd (p^e)) : ExistsModel (p^e) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ p^e := dvd_pow_self _ he.ne'
  have hp2 : p ≠ 2 := by
    intro h
    have hh := ho.of_dvd_nat hd
    rw [h] at hh
    exact (by decide : ¬Odd 2) hh
  let c := fun x : ZMod p => ((quadraticChar (ZMod p) x:ℤ):ℝ)
  refine ⟨p,inferInstance,hd,⟨⟨fun x => (c x)^e,?_,?_⟩⟩⟩
  · intro z
    rw [jacobiSym.pow_right,← jacobiSym.legendreSym.to_jacobiSym]
    push_cast; rfl
  · by_cases h1 : e=1
    · subst e
      simpa [c] using (prime_bound (F:=ZMod p) (by simpa [ZMod.ringChar_zmod_n] using hp2))
    · apply bound_mono (bound_abs_one (fun i j : ZMod p => c (i-j)^e) ?_)
      · rw [ZMod.card]
        exact_mod_cast Nat.pow_le_pow_right hp.pos (show 2 ≤ e by omega)
      · intro i j
        rw [abs_pow]
        have hh : |c (i-j)| ≤ 1 := by
          by_cases hz : i-j=0
          · simp [c,hz]
          · change |((quadraticChar (ZMod p) (i-j):ℤ):ℝ)| ≤ 1
            rcases quadraticChar_dichotomy hz with h|h <;> rw [h] <;> norm_num
        simpa using pow_le_pow_left₀ (abs_nonneg _) hh e
theorem model_mul {a b : ℕ} (ha : 1<a) (hb : 1<b) (hc : a.Coprime b)
    (ma : ExistsModel a) (mb : ExistsModel b) : ExistsModel (a*b) := by
  rcases ma with ⟨q,hq,hqa,⟨A⟩⟩
  rcases mb with ⟨s,hs,hsb,⟨B⟩⟩
  letI : NeZero q := hq
  letI : NeZero s := hs
  let e := ZMod.chineseRemainder (Nat.Coprime.of_dvd hqa hsb hc)
  refine ⟨q*s,inferInstance,Nat.mul_dvd_mul hqa hsb,⟨⟨fun x => A.f (e x).1 * B.f (e x).2,?_,?_⟩⟩⟩
  · intro z
    rw [map_intCast,Prod.fst_intCast,Prod.snd_intCast,A.agree,B.agree,
      jacobiSym.mul_right' _ (by omega : a ≠ 0) (by omega : b ≠ 0),Int.cast_mul]
  · have h := bound_relabel e.toEquiv (bound_tensor (by positivity : (0:ℝ) ≤ a) A.energy B.energy)
    rw [Nat.cast_mul]
    convert! h using 1
    funext i j
    change A.f (e (i-j)).1 * B.f (e (i-j)).2 = A.f ((e i).1-(e j).1) * B.f ((e i).2-(e j).2)
    rw [map_sub]; rfl
theorem model_all (D : ℕ) : Odd D → ExistsModel D := by
  induction D using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he => exact model_prime_power p e hp he
  | zero => simp
  | one => exact fun _ => model_one
  | coprime a b ha hb hc ma mb =>
    intro h
    exact model_mul ha hb hc (ma (h.of_dvd_nat (dvd_mul_right _ _)))
      (mb (h.of_dvd_nat (dvd_mul_left _ _)))
end OMA.QuadraticChallenger
end

section
open Finset Filter Topology
open OMA.QuadraticRecord
namespace OMA.QuadraticChallenger
def A (a : ℕ → ℝ) (n : ℕ) := pref a n
def T (a : ℕ → ℝ) (n : ℕ) := pref (fun i => A a (i+1)) n
noncomputable def harmonic (a : ℕ → ℝ) (n : ℕ) :=
  pref (fun i => a i / ((i:ℝ)+1)) n
noncomputable def smooth (a : ℕ → ℝ) (n : ℕ) :=
  harmonic a n - A a n / ((n:ℝ)+1) - T a n / ((n:ℝ)*((n:ℝ)+1))
noncomputable def radius (G : ℝ) (n : ℕ) :=
  G / 2 * (1/(n:ℝ) + 1/((n:ℝ)+1))
theorem smooth_step (a : ℕ → ℝ) {n : ℕ} (hn : 0<n) :
    smooth a (n+1) - smooth a n =
      2*T a n / ((n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2)) := by
  have ha : A a (n+1) = A a n + a n := pref_succ _ _
  have ht : T a (n+1) = T a n + A a (n+1) := pref_succ _ _
  have hh : harmonic a (n+1) = harmonic a n + a n / ((n:ℝ)+1) := pref_succ _ _
  rw [smooth,smooth,hh,ht,ha]
  push_cast
  have h : (0:ℝ)<n := by exact_mod_cast hn
  have h1 : (n:ℝ)+1 ≠ 0 := by positivity
  have h2 : (n:ℝ)+2 ≠ 0 := by positivity
  ring_nf
  field_simp
  <;> ring
theorem nested_step (a : ℕ → ℝ) {G : ℝ} {n : ℕ} (hn : 0<n)
    (hb : |T a n| ≤ G*((n:ℝ)+1)/2) :
    |smooth a (n+1)-smooth a n| ≤ radius G n-radius G (n+1) := by
  rw [smooth_step a hn,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_pos (by positivity : (0:ℝ)<(n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2))]
  calc
    _ ≤ 2*(G*((n:ℝ)+1)/2)/((n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (by positivity)
    _ = _ := by
      simp only [radius,Nat.cast_add,Nat.cast_one]
      have h : (0:ℝ)<n := by exact_mod_cast hn
      field_simp <;> ring
theorem smooth_bounds (a : ℕ → ℝ) {G L : ℝ}
    (h : ∀ n : ℕ, |T a n| ≤ G*((n:ℝ)+1)/2)
    (hl : Tendsto (smooth a) atTop (𝓝 L)) {n : ℕ} (hn : 0<n) :
    |L-smooth a n| ≤ radius G n := by
  have nesting : ∀ m : ℕ, n ≤ m →
      smooth a n-radius G n ≤ smooth a m-radius G m ∧
      smooth a m+radius G m ≤ smooth a n+radius G n := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ m hm ih =>
      have hs := abs_le.mp (nested_step a (hn.trans_le hm) (h m))
      constructor <;> linarith [ih.1,ih.2,hs.1,hs.2]
  have h0 : Tendsto (fun n : ℕ => (1:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have h1 : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using h0.comp (tendsto_add_atTop_nat 1)
  have hr : Tendsto (radius G) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => G/2 * (1/(n:ℝ)+1/((n:ℝ)+1))) atTop (𝓝 0)
    simpa using (h0.add h1).const_mul (G/2)
  have low := ge_of_tendsto (hl.sub hr) (eventually_atTop.2 ⟨n,fun m hm => (nesting m hm).1⟩)
  have hi := le_of_tendsto (hl.add hr) (eventually_atTop.2 ⟨n,fun m hm => (nesting m hm).2⟩)
  exact abs_le.mpr (by constructor <;> linarith)
theorem smooth_tends (a : ℕ → ℝ) {G B L : ℝ}
    (hh : Tendsto (harmonic a) atTop (𝓝 L))
    (hs : ∀ n, |A a n| ≤ B) (ht : ∀ n : ℕ, |T a n| ≤ G*((n:ℝ)+1)/2) :
    Tendsto (smooth a) atTop (𝓝 L) := by
  have hs0 : Tendsto (fun n : ℕ => A a n / ((n:ℝ)+1)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => B * (1/((n:ℝ)+1)))
    · intro n
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ)<(n:ℝ)+1),
        ← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right (hs n) (by positivity)
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul B
  have ht0 : Tendsto (fun n : ℕ => T a n / ((n:ℝ)*((n:ℝ)+1))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ => (G/2)/(n:ℝ))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h : (0:ℝ)<n := by exact_mod_cast hn
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ)<(n:ℝ)*((n:ℝ)+1))]
      calc
        _ ≤ (G*((n:ℝ)+1)/2)/((n:ℝ)*((n:ℝ)+1)) := div_le_div_of_nonneg_right (ht n) (by positivity)
        _ = _ := by field_simp <;> ring
    · exact tendsto_const_div_atTop_nhds_zero_nat _
  change Tendsto (fun n : ℕ => harmonic a n - A a n / ((n:ℝ)+1) - T a n / ((n:ℝ)*((n:ℝ)+1))) atTop (𝓝 L)
  simpa using (hh.sub hs0).sub ht0
theorem original_smooth_bounds (k : ℕ) (hk : Odd k) {G : ℝ}
    (ht : ∀ n : ℕ, |T (fun i => symbol k (i+1)) n| ≤ G*((n:ℝ)+1)/2)
    {N : ℕ} (hN : 0<N) :
    |Lval k-smooth (fun i => symbol k (i+1)) N| ≤ radius G N := by
  let a := fun i : ℕ => symbol k (i+1)
  have hh : harmonic a = partialSum (weight k) := by
    funext n
    rw [partialSum_shift]
    simp only [harmonic,pref,a,weight]
    apply Finset.sum_congr rfl
    intro j _
    change symbol k (j+1)/((j:ℝ)+1) = symbol k (j+1)/((j+1:ℕ):ℝ)
    norm_cast
  have hs : ∀ n, |A a n| ≤ 2*(discr k:ℝ) := by
    intro n
    simpa only [A,a,Nat.one_add] using shifted_bound (prefix_symbol_bound k hk) 1 n
  exact smooth_bounds a ht (smooth_tends a (hh ▸ Lval_tends k hk) hs ht) hN
end OMA.QuadraticChallenger
end

section
open Finset OMA.QuadraticRecord
namespace OMA.QuadraticChallenger
variable {q : ℕ} [NeZero q]
theorem sum_residues (f : ZMod q → ℝ) :
    ∑ x, f x = ∑ j ∈ range q, f (j:ZMod q) := by
  let e : Fin q ≃ ZMod q :=
    { toFun := fun j => (j.val : ZMod q)
      invFun := fun x => ⟨x.val,x.val_lt⟩
      left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt)
      right_inv := ZMod.natCast_zmod_val }
  rw [← e.sum_comp f]
  exact Fin.sum_univ_eq_sum_range (fun n : ℕ => f n) q
def mask (q n : ℕ) (x : ZMod q) : ℝ := if x.val < n then 1 else 0
theorem masked_sum (f : ZMod q → ℝ) {n : ℕ} (hn : n ≤ q) :
    ∑ x : ZMod q, mask q n x*f x = ∑ j ∈ range n, f (j:ZMod q) := by
  rw [sum_residues]
  calc
    _ = ∑ j ∈ range q, if j<n then f (j:ZMod q) else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [mask,ZMod.val_natCast_of_lt (mem_range.mp hj)]
      split_ifs <;> simp
    _ = ∑ j ∈ (range q).filter (fun j => j<n), f (j:ZMod q) := (sum_filter ..).symm
    _ = _ := by
      have he : (range q).filter (fun j => j<n) = range n := by
        ext i; simp; omega
      rw [he]
def box (f : ZMod q → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, f ((i:ZMod q)-(j:ZMod q))
theorem short_box (f : ZMod q → ℝ) {D : ℕ}
    (h : normBound (fun i j => f (i-j)) (D:ℝ)) {n : ℕ} (hn : n ≤ q) :
    |box f n| ≤ Real.sqrt D * n := by
  let w := mask q n
  have hsq : ∑ x : ZMod q, (w x)^2 = (n:ℝ) := by
    have hh (x : ZMod q) : (w x)^2=w x*1 := by dsimp [w,mask]; split_ifs <;> norm_num
    calc
      _ = ∑ x : ZMod q, mask q n x*1 := sum_congr rfl (fun x _ => hh x)
      _ = ∑ _j ∈ range n, (1:ℝ) := masked_sum (fun _ => 1) hn
      _ = _ := by simp
  have hbox : box f n = ∑ i, w i * ∑ j, f (i-j)*w j := by
    unfold box
    rw [masked_sum (fun i => ∑ j, f (i-j)*w j) hn]
    apply sum_congr rfl
    intro i _
    simpa only [mul_comm] using (masked_sum (fun j => f ((i:ZMod q)-j)) hn).symm
  have hc := sum_mul_sq_le_sq_mul_sq univ w (fun i => ∑ j, f (i-j)*w j)
  have he := h w
  rw [hsq] at hc he
  rw [← hbox] at hc
  have hb : (box f n)^2 ≤ (n:ℝ)*((D:ℝ)*n) := hc.trans (mul_le_mul_of_nonneg_left he (by positivity))
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by
    rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ D)]; nlinarith [hb])
theorem shorten (f : ZMod q → ℝ) (h : ∑ x, f x = 0) (n : ℕ) :
    ∑ j ∈ range n, f (j:ZMod q) = ∑ j ∈ range (n%q), f (j:ZMod q) := by
  let a := fun j : ℕ => f (j:ZMod q)
  have hp : ∀ n, a (n+q) = a n := by simp [a]
  have hz : pref a q=0 := by simpa only [sum_residues f,a,pref] using h
  exact ((show Function.Periodic (pref a) q from pref_period_sum hp hz).map_mod_nat n).symm
theorem box_mod (f : ZMod q → ℝ) (h : ∑ x, f x = 0) (n : ℕ) :
    box f n = box f (n%q) := by
  unfold box
  calc
    _ = ∑ i ∈ range n, ∑ j ∈ range (n%q), f ((i:ZMod q)-(j:ZMod q)) := by
      apply sum_congr rfl
      intro i _
      exact shorten _ (((Equiv.subLeft (i:ZMod q)).sum_comp f).trans h) n
    _ = _ := by
      refine shorten (q:=q) (fun x : ZMod q => ∑ j ∈ range (n%q), f (x-(j:ZMod q))) ?_ n
      rw [Finset.sum_comm]
      apply sum_eq_zero
      intro j _
      exact ((Equiv.subRight (j:ZMod q)).sum_comp f).trans h
theorem box_succ (f : ZMod q → ℝ) (h0 : f 0=0) (he : ∀ x, f (-x)=f x) (n : ℕ) :
    box f (n+1) = box f n + 2*A (fun j : ℕ => f ((j+1:ℕ):ZMod q)) n := by
  have hsum : (∑ j ∈ range n, f ((n:ZMod q)-(j:ZMod q))) =
      A (fun j : ℕ => f ((j+1:ℕ):ZMod q)) n := by
    unfold A pref
    rw [← sum_range_reflect (fun j : ℕ => f ((j+1:ℕ):ZMod q)) n]
    apply sum_congr rfl
    intro j hj
    have hjn := mem_range.mp hj
    rw [show n-1-j+1=n-j by omega, Nat.cast_sub (by omega)]
  have hrev : (∑ j ∈ range n, f ((j:ZMod q)-(n:ZMod q))) =
      A (fun j : ℕ => f ((j+1:ℕ):ZMod q)) n := by
    rw [← hsum]
    apply sum_congr rfl
    intro j _
    simpa only [neg_sub] using he ((n:ZMod q)-(j:ZMod q))
  simp only [box,sum_range_succ,Finset.sum_add_distrib,sub_self,h0,add_zero,hsum,hrev]
  ring
theorem box_T (f : ZMod q → ℝ) (h0 : f 0=0) (he : ∀ x, f (-x)=f x) (n : ℕ) :
    box f (n+1) = 2*T (fun j : ℕ => f ((j+1:ℕ):ZMod q)) n := by
  induction n with
  | zero => simp [box,T,pref,h0]
  | succ n ih =>
    rw [box_succ f h0 he,ih]
    simp only [T,pref_succ]
    ring
theorem period_repeat (f : ZMod q → ℝ) (b : ℕ) :
    (∑ j ∈ range (q*b), f (j:ZMod q)) = (b:ℝ)*∑ x, f x := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,Nat.cast_one]
    rw [← sum_residues]
    ring
theorem quadratic_triangle (k : ℕ) (hk : Odd k) (n : ℕ) :
    |T (fun j => symbol k (j+1)) n| ≤ Real.sqrt (discr k)*((n:ℝ)+1)/2 := by
  let D := discr k
  have hD : 1 < D := by have := hk.pos; dsimp [D,discr]; omega
  have hodd : Odd D := ⟨2*k,by dsimp [D,discr]; omega⟩
  obtain ⟨q,hq,hd,⟨M⟩⟩ := model_all D hodd
  letI : NeZero q := hq
  have f_nat (j : ℕ) : M.f (j:ZMod q) = symbol k j := by
    change M.f (j:ZMod q) = (jacobiSym (j:ℤ) D:ℝ)
    simpa only [Int.cast_natCast] using M.agree (j:ℤ)
  have h0 : M.f 0=0 := by
    have h := M.agree 0
    simpa only [Int.cast_zero,jacobiSym.zero_left hD] using h
  have h4 : (D : ZMod 4)=1 := by simp [D,discr,show (4:ZMod 4)=0 by decide]
  have he (x : ZMod q) : M.f (-x)=M.f x := by
    have h := M.agree (-(x.val:ℤ))
    rw [jacobiSym.neg _ hodd,h4,map_one,one_mul] at h
    simpa only [Int.cast_neg,Int.cast_natCast,ZMod.natCast_zmod_val] using h.trans (M.agree (x.val:ℤ)).symm
  have hz : ∑ x, M.f x = 0 := by
    obtain ⟨b,hb⟩ := hd
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb; omega
    have h : ∑ j ∈ range D, M.f (j:ZMod q)=0 := by
      simp_rw [f_nat]
      exact period_zero k hk
    have h' : (b:ℝ)*(∑ x, M.f x) = 0 := (period_repeat M.f b).symm.trans
      ((congrArg (fun u : ℕ => ∑ j ∈ range u, M.f (j:ZMod q)) hb.symm).trans h)
    exact (mul_eq_zero.mp h').resolve_left (by exact_mod_cast hb0)
  have hword : (fun j : ℕ => M.f ((j+1:ℕ):ZMod q)) = fun j : ℕ => symbol k (j+1) :=
    funext fun j => f_nat (j+1)
  have h1 : |2*T (fun j => symbol k (j+1)) n| ≤ Real.sqrt D * ((n:ℝ)+1) := by
    rw [← hword,← box_T M.f h0 he n,box_mod M.f hz (n+1)]
    apply (short_box M.f M.energy (Nat.le_of_lt (Nat.mod_lt (n+1) (NeZero.pos q)))).trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact_mod_cast Nat.mod_le (n+1) q
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h1
  change |T _ n| ≤ Real.sqrt D*((n:ℝ)+1)/2
  linarith
theorem quadratic_rational_bound (k : ℕ) (hk : Odd k) {N : ℕ} (hn : 0<N) :
    |Lval k - smooth (fun j => symbol k (j+1)) N| ≤ radius (Real.sqrt (discr k)) N :=
  original_smooth_bounds k hk (quadratic_triangle k hk) hn
end OMA.QuadraticChallenger
end

section
open Finset
open OMA.QuadraticRecord
namespace OMA.QuadraticChallenger
theorem T_weighted (a : ℕ → ℝ) (N : ℕ) :
    T a N = ∑ i ∈ range N, ((N:ℝ) - i) * a i := by
  induction N with
  | zero => simp [T, pref]
  | succ N ih =>
    have ht : T a (N+1) = T a N + A a (N+1) := pref_succ _ _
    have ha : A a (N+1) = A a N + a N := pref_succ _ _
    rw [ht, ha, ih, sum_range_succ]
    push_cast
    have he (i : ℕ) : ((N:ℝ) + 1 - i) * a i = ((N:ℝ) - i) * a i + a i := by ring
    simp_rw [he]
    simp [sum_add_distrib, A, pref]
    <;> ring
noncomputable def rieszWeight (N m : ℕ) : ℝ :=
  ((N:ℝ) - m) * ((N:ℝ) + 1 - m) / ((m:ℝ) * N * ((N:ℝ) + 1))
theorem smooth_weighted (a : ℕ → ℝ) {N : ℕ} (hn : 0 < N) :
    smooth a N = ∑ i ∈ range N, a i * rieszWeight N (i+1) := by
  rw [smooth, T_weighted]
  simp only [harmonic, A, pref, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [rieszWeight, Nat.cast_add, Nat.cast_one]
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hi0 : (i:ℝ)+1 ≠ 0 := by positivity
  have hN0 : (N:ℝ)+1 ≠ 0 := by positivity
  field_simp
  <;> ring
theorem quadratic_weighted_bound (k : ℕ) (hk : Odd k) {N : ℕ} (hN : 0 < N) :
    |Lval k - ∑ i ∈ range N, symbol k (i+1) * rieszWeight N (i+1)| ≤
      radius (Real.sqrt (discr k)) N := by
  rw [← smooth_weighted _ hN]
  exact quadratic_rational_bound k hk hN
end OMA.QuadraticChallenger
end

section
open Finset
open OMA.QuadraticRecord
namespace OMA.QuadraticChallenger
def floorWeight (S N m : ℕ) : ℕ :=
  S * (N-m) * (N+1-m) / (m*N*(N+1))
theorem floorWeight_spec {S m N : ℕ} (hs : 0 < S) (hm : 0 < m) (hmn : m ≤ N) :
    0 ≤ rieszWeight N m - (floorWeight S N m : ℝ)/S ∧
    rieszWeight N m - (floorWeight S N m : ℝ)/S ≤ 1/S := by
  let a := S*(N-m)*(N+1-m)
  let d := m*N*(N+1)
  have hd : 0 < d := by dsimp [d]; positivity [hm.trans_le hmn]
  have hlow : (a/d:ℕ)*d ≤ a := Nat.div_mul_le_self a d
  have hhigh : a ≤ (a/d+1)*d := (Nat.lt_mul_div_succ (a:=a) hd).le.trans_eq (Nat.mul_comm ..)
  have e : (a:ℝ) = (S:ℝ)*((N:ℝ)-m)*((N:ℝ)+1-m) := by
    simp [a,Nat.cast_sub hmn, Nat.cast_sub (hmn.trans (Nat.le_succ N))]
  have l : ((a/d:ℕ):ℝ)*(d:ℝ) ≤ a := by exact_mod_cast hlow
  have h : (a:ℝ) ≤ (((a/d:ℕ):ℝ)+1)*(d:ℝ) := by exact_mod_cast hhigh
  rw [e] at l h
  have hs' : (0:ℝ) < S := by exact_mod_cast hs
  have hd' : (0:ℝ) < m*N*((N:ℝ)+1) := by exact_mod_cast hd
  change 0 ≤ _ - ((a/d:ℕ):ℝ)/S ∧ _ - ((a/d:ℕ):ℝ)/S ≤ 1/S
  unfold rieszWeight
  have ed : (d:ℝ) = (m:ℝ)*N*((N:ℝ)+1) := by simp [d]
  rw [ed] at l h
  constructor
  · apply sub_nonneg.mpr
    apply (div_le_div_iff₀ hs' hd').2
    linarith only [l]
  · rw [sub_le_iff_le_add, ← add_div]
    apply (div_le_div_iff₀ hd' hs').2
    linarith only [h]
noncomputable def roundedSum (k S N : ℕ) : ℝ :=
  ∑ i ∈ range N, symbol k (i+1)*((floorWeight S N (i+1):ℕ):ℝ)/S
theorem quadratic_rounded_bound (k : ℕ) (hk : Odd k) {N S : ℕ} (hN : 0<N) (hS : 0<S) :
    |Lval k - roundedSum k S N| ≤ radius (Real.sqrt (discr k)) N + (N:ℝ)/S := by
  let a := fun i : ℕ => symbol k (i+1)
  let r := fun i : ℕ => rieszWeight N (i+1)
  let b := fun i : ℕ => (floorWeight S N (i+1):ℝ)/S
  have diff (i : ℕ) (hi : i ∈ range N) : |a i*r i-a i*b i| ≤ 1/(S:ℝ) := by
    have hr := floorWeight_spec hS (Nat.zero_lt_succ i) (mem_range.mp hi)
    rw [←mul_sub,abs_mul, abs_of_nonneg (show 0 ≤ r i-b i from hr.1)]
    have ha : |a i| ≤ 1 := by
      rcases jacobiSym.trichotomy ((i:ℤ)+1) (discr k) with h|h|h <;>
        simp [a,symbol,h]
    exact (mul_le_mul_of_nonneg_right ha hr.1).trans (by simpa using hr.2)
  have err : |(∑ i ∈ range N, a i*r i) - ∑ i ∈ range N, a i*b i| ≤ (N:ℝ)/S := by
    rw [←sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((sum_le_sum diff).trans_eq ?_)
    simp [div_eq_mul_inv]
  calc
    _ = |Lval k-∑ i ∈ range N, a i*b i| := by simp [roundedSum,a,b,mul_div_assoc]
    _ ≤ |Lval k-∑ i ∈ range N, a i*r i| + |(∑ i ∈ range N, a i*r i)-∑ i ∈ range N, a i*b i| :=
      abs_sub_le _ _ _
    _ ≤ _ := add_le_add (quadratic_weighted_bound k hk hN) err
end OMA.QuadraticChallenger
end

section
open Finset
open OMA.QuadraticRecord
namespace OMA.QuadraticChallenger
theorem floorWeight_mono {u v S N : ℕ} (hu : 0<u) (huv : u≤v) (hn : 0<N) :
    floorWeight S N v ≤ floorWeight S N u := by
  unfold floorWeight
  apply (Nat.div_le_div_right ?_).trans (Nat.div_le_div_left ?_ ?_)
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left huv _))
      (Nat.sub_le_sub_left huv _)
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ huv)
  · positivity
def altWeight (S N : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | e+1,n => if n ≥ N then 0 else floorWeight S N n - altWeight S N e (2*n)
theorem altWeight_le (S N e n : ℕ) : altWeight S N e n ≤ floorWeight S N n := by
  cases e <;> simp only [altWeight]
  · omega
  · split <;> omega
theorem altWeight_vanish (S N e n : ℕ) (h : N≤n) : altWeight S N e n=0 := by
  cases e <;> simp [altWeight,h]
theorem altWeight_stable (S N e n : ℕ) (h : N≤2^e*n) :
    altWeight S N (e+1) n = altWeight S N e n := by
  induction e generalizing n with
  | zero =>
    simp only [pow_zero,one_mul] at h
    simp [altWeight,h]
  | succ e ih =>
    rw [show e+1+1=(e+1)+1 from rfl,altWeight]
    by_cases hn : N ≤ n
    · simp [altWeight,hn]
    · conv_rhs => rw [altWeight,if_neg hn]
      rw [if_neg hn,ih]
      simpa [pow_succ,Nat.mul_assoc] using h
theorem altWeight_pair {S N e : ℕ} (hn : 0<N) (he : N≤2^e) (n : ℕ) :
    altWeight S N e n + altWeight S N e (2*n) = floorWeight S N n := by
  rcases Nat.eq_zero_or_pos n with rfl|h
  · have h0 := altWeight_le S N e 0
    simp [floorWeight] at h0 ⊢
    simp [h0]
  by_cases hh : N≤n
  · rw [altWeight_vanish _ _ _ _ hh,altWeight_vanish _ _ _ _ (by omega)]
    simp [floorWeight,Nat.sub_eq_zero_of_le hh]
  have hs : N ≤ 2^e*n := he.trans (Nat.le_mul_of_pos_right _ h)
  rw [←altWeight_stable S N e n hs,altWeight,if_neg hh]
  exact Nat.sub_add_cancel ((altWeight_le _ _ _ _).trans (floorWeight_mono h (by omega) hn))
theorem sum_pair_rows {A : Type*} [AddCommMonoid A] (f : ℕ → A) (M : ℕ) :
    ∑ n ∈ range (2*M), f n = (∑ j ∈ range M, f (2*j)) + ∑ j ∈ range M, f (2*j+1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ,show 2*M+2=2*M+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ (fun j => f (2*j)),sum_range_succ (fun j => f (2*j+1))]
    ac_rfl
theorem odd_contraction (k S M e : ℕ) (hk : Odd k) (hm : 0<M) (hE : 2*M≤2^e) :
    (∑ n ∈ range (2*M), symbol k n * (floorWeight S (2*M) n : ℝ)) =
    ∑ j ∈ range M, symbol k (2*j+1) * (altWeight S (2*M) e (2*j+1) : ℝ) := by
  let g := fun n : ℕ => (altWeight S (2*M) e n : ℝ)
  let x := symbol k
  have h2 (j : ℕ) : x (2*j) = -x j := by simp [x,symbol_mul,symbol_two k hk]
  have hrow (n : ℕ) : (floorWeight S (2*M) n:ℝ) = g n + g (2*n) := by
    dsimp only [g]
    exact_mod_cast (altWeight_pair (S:=S) (by omega : 0<2*M) hE n).symm
  simp_rw [hrow,mul_add]
  rw [sum_add_distrib]
  change (∑ n ∈ range (2*M), x n*g n) + (∑ n ∈ range (2*M), x n*g (2*n)) = _
  rw [sum_pair_rows (fun n => x n*g n)]
  have tail : (∑ n ∈ range M, x n*g (2*n)) = ∑ n ∈ range (2*M), x n*g (2*n) := by
    apply sum_subset (range_mono (by omega))
    intro n hn hx
    have : M≤n := by simpa using hx
    simp [g,altWeight_vanish _ _ _ _ (by omega : 2*M≤2*n)]
  rw [←tail]
  simp_rw [h2,neg_mul]
  rw [sum_neg_distrib]
  dsimp [g,x]
  abel
end OMA.QuadraticChallenger
end

section
open OMA.QuadraticChallenger
namespace OMA.QuadraticChallenger.SmoothRun
def scan (n d : Nat) : Nat → Nat
  | 0 => n
  | e+1 => if n<d*d then n else if n%d==0 then d else scan n (d+2) e
def divisor (n : Nat) := if n%2==0 then 2 else scan n 3 64
def repeatTo (v width size : Nat) :=
  if size≤width then v &&& ((1 <<< size)-1) else
    (FastRun.tile v width 20 ((size+width-1)/width)) &&& ((1 <<< size)-1)
def components (n p : Nat) :=
  let q := n/p
  let (a,b) := FastRun.factors p 13
  let (c,d) := FastRun.factors q 13
  (repeatTo a (36*p) (36*n) ^^^ repeatTo c (36*q) (36*n),
   repeatTo b (36*p) (36*n) ||| repeatTo d (36*q) (36*n))
def eligible (n : Nat) := n≤4096 || (0 < divisor n && divisor n < n && n%divisor n==0 && n/divisor n ≤ 4096 && divisor n ≤ 4096)
end OMA.QuadraticChallenger.SmoothRun
end

section
open Finset
open OMA.QuadraticRecord OMA.S_oeis_a394750
namespace OMA.QuadraticChallenger
noncomputable def jacRound : ℕ → ℕ → ℕ → ℤ
  | 0,a,b => jacobiSym a b
  | e+1,a,b =>
    if a=0 then 0 else if a=1 then 1 else
    if a%2=0 then
      let v := jacRound e (a/2) b
      if b%8=3 ∨ b%8=5 then -v else v
    else
      let v := jacRound e (b%a) a
      if a%4=3 ∧ b%4=3 then -v else v
theorem jacRound_eq (e a b : ℕ) (hb : 1<b) (ho : b%2=1) :
    jacRound e a b = jacobiSym a b := by
  induction e generalizing a b with
  | zero => rfl
  | succ e ih =>
    rw [jacRound]
    split_ifs with h0 h1 even flip
    · simp [h0,jacobiSym.zero_left hb]
    · simp [h1]
    · rw [ih _ _ hb ho]
      have h := jacobiSym.even_odd (a:=(a:ℤ)) (by exact_mod_cast even) ho
      simp only [flip, if_true, if_false, not_false_eq_true, ↓reduceIte] at h
      simpa only [Int.natCast_ediv,Nat.cast_ofNat] using h
    · rw [ih _ _ hb ho]
      have h := jacobiSym.even_odd (a:=(a:ℤ)) (by exact_mod_cast even) ho
      simp only [flip, if_true, if_false, not_false_eq_true, ↓reduceIte] at h
      simpa only [Int.natCast_ediv,Nat.cast_ofNat] using h
    all_goals
      have hh : a%2=1 := by omega
      rw [ih _ _ (by omega) hh,Int.natCast_mod,←jacobiSym.mod_left]
      have h := jacobiSym.quadratic_reciprocity_if hh ho
      first | simpa [*] using h | simpa [*] using h.symm
def tabSum (f : ℕ → ℤ) (j : ℕ) : ℕ → ℤ
  | 0 => f j
  | e+1 => tabSum f j e + tabSum f (j+2^e) e
theorem tabSum_spec (f : ℕ → ℤ) (j e : ℕ) :
    tabSum f j e = ∑ i ∈ range (2^e), f (j+i) := by
  induction e generalizing j with
  | zero => simp [tabSum]
  | succ e ih =>
    rw [tabSum,ih,ih,pow_succ,Nat.mul_two,sum_range_add]
    simp [Nat.add_assoc]
noncomputable def oddScore (k S e : ℕ) : ℤ :=
  tabSum (fun i =>
    jacRound 40 (2*i+1) (discr k) * (altWeight S (2*2^e) (e+1) (2*i+1):ℤ)) 0 e
theorem oddScore_spec (k S e : ℕ) (hk : Odd k) :
    (oddScore k S e : ℝ)/S = roundedSum k S (2*2^e) := by
  set M : ℕ := 2^e
  let N := 2*M
  let f := fun n : ℕ => symbol k n*(floorWeight S N n:ℝ)
  have h0 : f 0=0 := by simp [f,floorWeight]
  have hN : f N=0 := by simp [f,floorWeight]
  have shift : (∑ i ∈ range N, f (i+1)) = ∑ i ∈ range N, f i := by
    have he := sum_range_succ' f N
    rw [sum_range_succ, h0, hN] at he
    simpa using he.symm
  have hM : 0<M := by dsimp [M]; positivity
  have he : 2*M≤2^(e+1) := by simp [M,pow_succ,Nat.mul_comm]
  have hc := odd_contraction k S M (e+1) hk hM he
  simp only [roundedSum,← sum_div]
  rw [show (∑ i ∈ range (2*M), symbol k (i+1)*(floorWeight S (2*M) (i+1):ℝ)) =
       ∑ i ∈ range N, f i from shift,hc]
  unfold oddScore
  rw [tabSum_spec,Int.cast_sum]
  apply congrArg (fun z : ℝ => z/S)
  apply sum_congr rfl
  intro i _
  have hd : 1<discr k := by have := hk.pos; unfold discr; omega
  simp [symbol,jacRound_eq _ _ _ hd (show discr k%2=1 by unfold discr;omega),Int.cast_mul,M]
end OMA.QuadraticChallenger
end

section
open Finset
open OMA.QuadraticRecord OMA.S_oeis_a394750
namespace OMA.QuadraticChallenger
def qFactor (p : ℕ) (v : ℤ) : ℚ := 1-(v:ℚ)/(((p:ℚ)-1)*(p-v))
noncomputable def qFinite (k P : ℕ) : ℚ :=
  ∏ p ∈ (range (P+1)).filter Nat.Prime, qFactor p (jacRound 40 p (discr k))
theorem qFinite_eq (k P : ℕ) (hk : Odd k) : (qFinite k P : ℝ) = qProd k P := by
  dsimp only [qFinite,qProd,primeProd]
  rw [Rat.cast_prod]
  apply prod_congr rfl
  intro p _
  have hd : 1<discr k := by have := hk.pos;unfold discr;omega
  rw [jacRound_eq _ _ _ hd (by unfold discr;omega)]
  simp [qFactor,corr,symbol]
theorem radius_le_div {D G N : ℕ} (hN : 0<N) (hG : D≤G^2) :
    radius (Real.sqrt D) N ≤ (G:ℝ)/N := by
  have hs : Real.sqrt (D:ℝ) ≤ (G:ℝ) := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity,by exact_mod_cast hG⟩
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have h1 : 1/((N:ℝ)+1) ≤ 1/N := one_div_le_one_div_of_le hn (by linarith)
  unfold radius
  calc
    _ ≤ ((G:ℝ)/2)*(1/(N:ℝ)+1/N) := by gcongr
    _ = _ := by ring
noncomputable def lowerRat (k G S e : ℕ) : ℚ :=
  let N := 2*2^e
  ((oddScore k S e:ℚ)-N)/S-(G:ℚ)/N
theorem lowerRat_le (k G S e : ℕ) (hk : Odd k) (hS : 0<S) (hG : discr k≤G^2) :
    (lowerRat k G S e : ℝ) ≤ Lval k := by
  let N := 2*2^e
  have hN : 0<N := by dsimp [N];positivity
  have h := (abs_le.mp (quadratic_rounded_bound k hk hN hS)).1
  have g := radius_le_div hN hG
  have he := oddScore_spec k S e hk
  dsimp [lowerRat]
  push_cast
  rw [sub_div,he]
  dsimp [N] at h g
  push_cast at h g
  linarith only [h,g]
theorem cut (k P S G e : ℕ) (q : ℚ) (hk : Odd k) (hP : 2≤P) (hS : 0<S)
    (hG : discr k≤G^2) (hpos : 0 < lowerRat k G S e)
    (hcp : qFinite k P * P / (P-1) ≤ q * lowerRat k G S e) :
    hardyLittlewoodConst k ≤ (q:ℝ) := by
  have hl := lowerRat_le k G S e hk hS hG
  have hp : (0:ℝ) < (lowerRat k G S e:ℝ) := by exact_mod_cast hpos
  have hu := (original_interval k P hk hP hp ⟨hl,le_rfl⟩ ⟨le_rfl,le_rfl⟩).2
  apply hu.trans ((div_le_iff₀ hp).2 ?_)
  rw [←qFinite_eq k P hk]
  exact_mod_cast hcp
end OMA.QuadraticChallenger
end

section
open Finset
open OMA.QuadraticRecord OMA.S_oeis_a394750
namespace OMA.QuadraticChallenger
theorem odd_symbol (t n : ℕ) (hn : Odd n) :
    symbol (2*t+1) n = (jacobiSym ((8*t+5:ℕ):ℤ) n:ℝ) := by
  unfold symbol
  rw [show discr (2*t+1)=8*t+5 by unfold discr;omega]
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (show (8*t+5)%4=1 by omega) hn]
theorem odd_symbol_residue {n m t : ℕ} (hn : Odd n) (hd : n∣m) :
    symbol (2*t+1) n = symbol (2*(t%m)+1) n := by
  rw [odd_symbol _ _ hn,odd_symbol _ _ hn]
  have h : t ≡ t%m [MOD n] := (Nat.mod_mod_of_dvd t hd).symm
  have h' := (h.mul_left 8).add_right 5
  have H : (((8*t+5:ℕ):ℤ)%(n:ℤ)) = ((8*(t%m)+5:ℕ):ℤ)%(n:ℤ) := by
    exact_mod_cast h'
  rw [jacobiSym.mod_left ((8*t+5:ℕ):ℤ) n,H,←jacobiSym.mod_left]
def qMax (p : ℕ) : ℚ := ((p:ℚ)^2)/((p:ℚ)^2-1)
noncomputable def capFactor (a p : ℕ) : ℚ :=
  if p=3 ∨ p=5 ∨ p=7 then qFactor p (jacRound 40 (8*a+5) p) else qMax p
theorem corr_le_max (k p : ℕ) (hp : p.Prime) : corr p (symbol k p) ≤ (qMax p:ℝ) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hd : (0:ℝ)<(p:ℝ)^2-1 := by nlinarith
  have hm : 0<(p:ℝ)-1 := by linarith
  rcases symbol_cases k p with H|H|H <;> rw [H] <;>
    simp only [corr,qMax,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_sub,Rat.cast_one]
  · apply le_of_eq
    rw [sub_neg_eq_add]
    field_simp [hd.ne',hm.ne',show (p:ℝ)+1≠0 by linarith] <;> ring
  · simp;apply (le_div_iff₀ hd).2;linarith
  · apply (le_div_iff₀ hd).2
    have h : 0≤1/(((p:ℝ)-1)*((p:ℝ)-1)) := by positivity
    nlinarith [mul_nonneg h hd.le]
theorem corr_le_cap (t p : ℕ) (hp : p.Prime) :
    corr p (symbol (2*t+1) p) ≤ (capFactor (t%105) p:ℝ) := by
  unfold capFactor
  split
  next h =>
    have h2 : p≠2 := by rcases h with rfl|rfl|rfl <;> decide
    have hd : p∣105 := by rcases h with rfl|rfl|rfl <;> decide
    have ho := hp.odd_of_ne_two h2
    rw [jacRound_eq _ _ _ hp.one_lt (Nat.odd_iff.mp ho),odd_symbol_residue ho hd,odd_symbol _ _ ho]
    simp [qFactor,corr]
  next _ => exact corr_le_max _ _ hp
noncomputable def capProd (a : ℕ) : ℚ :=
  (∏ p ∈ (range 128).filter Nat.Prime,capFactor a p) * 127/126
theorem qUpper (t : ℕ) : (∏' j, selected (2*t+1) j) ≤ (capProd (t%105):ℝ) := by
  have ho : Odd (2*t+1) := ⟨t,rfl⟩
  have h := (qProd_enclosure _ 127 ho (by decide)).2
  apply h.trans
  dsimp only [capProd,qProd,primeProd]
  push_cast
  norm_num only [Nat.cast_ofNat,show (127:ℝ)-1=126 by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply prod_le_prod _ (fun p hp => corr_le_cap t p (mem_filter.mp hp).2)
  intro p hp
  simpa [selected,(mem_filter.mp hp).2] using (selected_pos (2*t+1) ho p).le
end OMA.QuadraticChallenger
end

section
open Finset OMA.QuadraticRecord
namespace OMA.QuadraticChallenger.Stride
theorem shift_symbol {n w a v : ℕ} (hn : Odd n)
    (h : w*(8*v+5) ≡ 8*a+5 [MOD n]) (j : ℕ) :
    symbol (2*(w*j+a)+1) n =
      (jacobiSym (w:ℤ) n:ℝ) * symbol (2*(j+v)+1) n := by
  have h0 := h.add_left (8*w*j)
  have congr : w*(8*(j+v)+5) ≡ 8*(w*j+a)+5 [MOD n] := by
    convert h0 using 1 <;> ring
  rw [odd_symbol _ _ hn,odd_symbol _ _ hn,←Int.cast_mul,←jacobiSym.mul_left]
  apply congrArg Int.cast
  rw [←Int.natCast_mul]
  apply jacobiSym.mod_left'
  exact_mod_cast congr.symm
end OMA.QuadraticChallenger.Stride
end

section
open Finset
namespace OMA.QuadraticChallenger.Stride
def weight (N q : ℕ) (c : ℤ) (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0,_ => 0
  | e+1,d => if d<N then f d+c*weight N q c f e (q*d) else 0
theorem weight_zero {N q : ℕ} (c : ℤ) (f : ℕ → ℤ) (e d : ℕ) (hd : N≤d) :
    weight N q c f e d=0 := by cases e <;> simp [weight,show ¬d<N by omega]
theorem stable {N q : ℕ} (c : ℤ) (f : ℕ → ℤ) (e d : ℕ) (h : N≤q^e*d) :
    weight N q c f (e+1) d=weight N q c f e d := by
  induction e generalizing d with
  | zero => simp only [pow_zero,one_mul] at h;simp [weight,show ¬d<N by omega]
  | succ e ih =>
    by_cases hd : d<N
    · rw [weight,if_pos hd,ih (q*d) (by simpa [pow_succ,Nat.mul_assoc] using h)]
      rw [weight,if_pos hd]
    · rw [weight_zero _ _ _ _ (by omega),weight_zero _ _ _ _ (by omega)]
theorem recurrence {N q e d : ℕ} (c : ℤ) (f : ℕ → ℤ) (hN : N≤q^e) (hd : 0<d) (hd' : d<N) :
    weight N q c f e d = f d + c*weight N q c f e (q*d) := by
  rw [←stable c f e d (hN.trans (Nat.le_mul_of_pos_right _ hd)),weight,if_pos hd']
theorem multiples {N q : ℕ} (hq : 0<q) (P : ℕ → Prop) [DecidablePred P]
    (stableP : ∀ d, P (q*d) ↔ P d) (g : ℕ → ℤ) (hg : ∀ d,N≤d → g d=0) :
    ∑ n ∈ ((Ico 1 N).filter P).filter (q∣·), g n =
      ∑ d ∈ (Ico 1 N).filter P, g (q*d) := by
  let a := (Ico 1 N).filter P
  have hset : (a.filter (q∣·)) = (a.filter (fun d => q*d<N)).image (q*·) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hn,⟨d,hd⟩⟩ := mem_filter.mp hn
      obtain ⟨hn,hp⟩ := mem_filter.mp hn
      obtain ⟨lo,hi⟩ := mem_Ico.mp hn
      subst n
      have dpos : 0<d := by
        cases d with
        | zero => simp at lo
        | succ d => omega
      have dle := Nat.le_mul_of_pos_left d hq
      exact mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨dpos,by omega⟩,(stableP d).mp hp⟩,hi⟩,rfl⟩
    · intro hn
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hn
      obtain ⟨hd,hi⟩ := mem_filter.mp hd
      obtain ⟨hd,hp⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hq (mem_Ico.mp hd).1,hi⟩,(stableP d).mpr hp⟩,dvd_mul_right _ _⟩
  change (∑ n ∈ a.filter (q∣·), g n) = _
  rw [hset,sum_image (fun d _ e _ eqv => Nat.eq_of_mul_eq_mul_left hq eqv)]
  apply sum_subset (filter_subset ..)
  intro d hd hn
  exact hg _ (by by_contra! h;exact hn (mem_filter.mpr ⟨hd,h⟩))
theorem contraction {N q e : ℕ} (hq : 0<q) (he : N≤q^e)
    (P : ℕ → Prop) [DecidablePred P] (stableP : ∀ d, P (q*d) ↔ P d)
    (x f : ℕ → ℤ) (c : ℤ) (char : ∀ d, x (q*d)=c*x d) :
    ∑ n ∈ (Ico 1 N).filter P, x n*f n =
    ∑ n ∈ ((Ico 1 N).filter P).filter (fun n => ¬q∣n), x n * weight N q c f e n := by
  let a := (Ico 1 N).filter P
  let v := weight N q c f e
  have decomp : (∑ n ∈ a, x n*f n) =
      (∑ n ∈ a, x n*v n) - ∑ n ∈ a, x (q*n)*v (q*n) := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    obtain ⟨dp,dl⟩ := mem_Ico.mp (mem_filter.mp hd).1
    change x d*f d=x d*weight N q c f e d - _
    rw [recurrence c f he dp dl,char];dsimp [v];ring
  have h := multiples (N:=N) hq P stableP (fun d => x d*v d)
    (fun d hd => by simp [v,weight_zero c f e d hd])
  have split := sum_filter_add_sum_filter_not a (fun n => q∣n) (fun n => x n*v n)
  change (∑ n ∈ a,x n*f n) = _
  rw [decomp,←h];linarith
end OMA.QuadraticChallenger.Stride
end

section
open Finset
open OMA.QuadraticRecord OMA.S_oeis_a394750
namespace OMA.QuadraticChallenger
theorem odd_power_roots {k t e p : ℕ} (hk : Odd k) (ht : Odd t) (he : Odd e)
    (hd : 4*t+1=(4*k+1)^e) (hp : p.Prime) : solCount t p = solCount k p := by
  by_cases h : p=2
  · subst p
    rw [solCount_two ht, solCount_two hk]
  have hj : jacobiSym (p:ℤ) (4*t+1) = jacobiSym (p:ℤ) (4*k+1) := by
    rw [hd, jacobiSym.pow_right]
    rcases jacobiSym.trichotomy (p:ℤ) (4*k+1) with h0|h1|hm
    · rw [h0,zero_pow he.pos.ne']
    · rw [h1,one_pow]
    · rw [hm,he.neg_one_pow]
  exact_mod_cast (solCount_odd_prime (k:=t) hp h).trans ((congrArg (1+·) hj).trans (solCount_odd_prime (k:=k) hp h).symm)
theorem odd_power_const {k t e : ℕ} (hk : Odd k) (ht : Odd t) (he : Odd e)
    (hd : 4*t+1=(4*k+1)^e) : hardyLittlewoodConst t = hardyLittlewoodConst k := by
  unfold hardyLittlewoodConst
  congr 1
  funext N
  unfold partialProduct
  apply Finset.prod_congr rfl
  intro p hp
  rw [odd_power_roots hk ht he hd (Finset.mem_filter.mp hp).2]
theorem exact_tie : hardyLittlewoodConst 31 = hardyLittlewoodConst 1 :=
  odd_power_const (e:=3) (by decide) (by decide) (by decide) rfl
def initialLevel (k : ℕ) : ℕ :=
  if k = 29 then 8 else if k = 19 then 7 else if k = 13 then 6 else 5
def initialHeight (k : ℕ) := (discr k).sqrt+1
noncomputable def initialCheck (i : Fin 21) : Bool :=
  let k := 2*i.val+1
  let l := lowerRat k (initialHeight k) 1048576 (initialLevel k)
  if k=1 ∨ k=31 then true else
    decide (discr k ≤ initialHeight k^2 ∧ 0<l ∧
      qFinite k 37*37/36 ≤ (3517094/1000000 : ℚ)*l)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem initialChecked : ∀ i : Fin 21, initialCheck i = true := by decide +kernel
theorem first_interval {k : ℕ} (h0 : 1≤k) (hbound : k<43) (hk : Odd k)
    (hnot : k∉candidates) :
    hardyLittlewoodConst k ≤ hardyLittlewoodConst ((candidates.filter (·≤k)).sup id) := by
  let i : Fin 21 := ⟨k/2,by obtain ⟨t,ht⟩ := hk; omega⟩
  have hi : 2*(i:ℕ)+1=k := by obtain ⟨t,ht⟩ := hk;dsimp [i];omega
  have hsup : ∀ j : Fin 21, (candidates.filter (·≤2*j.val+1)).sup id = 1 := by decide +kernel
  rw [←hi,hsup,hi]
  by_cases he : k=31
  · exact he ▸ exact_tie.le
  have hn : k≠1 := by rintro rfl;exact hnot (by decide)
  have hw := initialChecked i
  simp only [initialCheck,hi,show ¬(k=1 ∨ k=31) from not_or.mpr ⟨hn,he⟩,↓reduceIte,decide_eq_true_eq] at hw
  have hu := cut k 37 1048576 (initialHeight k) (initialLevel k) (3517094/1000000)
    hk (by decide) (by decide) hw.1 hw.2.1 (by convert hw.2.2 using 1; norm_num)
  apply hu.trans
  push_cast
  exact interval1.1
end OMA.QuadraticChallenger
end

section
open OMA.QuadraticRecord
namespace OMA.QuadraticChallenger.Charts
def shiftJ (p s : ℕ) := ((13-s)*p)%8
def squareIndex (p r : ℕ) :=
  let s := r*r%8
  r*r/8+(shiftJ p s*p+s-5)/8
theorem squareIndex_eq (p r : ℕ) (hp : Odd p) :
    8 * squareIndex p r+5 = r*r+shiftJ p (r*r%8)*p := by
  have small : ∀ x y : Fin 8, y.val%2=1 →
      (((13-(x.val*x.val)%8)*y.val%8)*y.val+(x.val*x.val)%8)%8=5 := by decide
  have h := small ⟨r%8,Nat.mod_lt _ (by decide)⟩ ⟨p%8,Nat.mod_lt _ (by decide)⟩
      (by simpa [Nat.mod_mod_of_dvd _ (by decide : 2∣8)] using Nat.odd_iff.mp hp)
  dsimp only at h
  let s := r*r%8
  have hs : ((r%8)*(r%8))%8=s := (Nat.mul_mod ..).symm
  rw [hs] at h
  have hj : ((13-s)*(p%8))%8 = shiftJ p s := by
    simp [shiftJ,Nat.mul_mod_mod]
  rw [hj] at h
  have hm : (shiftJ p s*p+s)%8=5 := by
    simpa only [Nat.add_mod,Nat.mul_mod_mod,Nat.mod_mod] using h
  unfold squareIndex
  change 8*(r*r/8 + (shiftJ p s*p+s-5)/8)+5= r*r+shiftJ p s*p
  dsimp only [s] at *
  omega
theorem squareIndex_cast {p : ℕ} [Fact p.Prime] (hp : Odd p) (r : ℕ) :
    (8:ZMod p)*(squareIndex p r:ℕ)+5=(r:ZMod p)^2 := by
  have h := congrArg (fun z : ℕ => (z:ZMod p)) (squareIndex_eq p r hp)
  simpa [sq] using h
theorem half_injective {p : ℕ} [Fact p.Prime] (hp : Odd p) {r s : ℕ}
    (hr : 0<r) (hr' : r≤p/2) (hs : 0<s) (hs' : s≤p/2)
    (he : squareIndex p r % p = squareIndex p s % p) : r=s := by
  have hi := (ZMod.natCast_eq_natCast_iff' _ _ _).2 he
  have hq : (r:ZMod p)^2 = (s:ZMod p)^2 := by
    rw [←squareIndex_cast hp,←squareIndex_cast hp,hi]
  have hp0 := (Fact.out : Nat.Prime p).pos
  have vr : (r:ZMod p).val=r := ZMod.val_natCast_of_lt (by omega)
  have vs : (s:ZMod p).val=s := ZMod.val_natCast_of_lt (by omega)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with h|h
  · simpa [vr,vs] using congrArg ZMod.val h
  · have hs0 : (s:ZMod p)≠0 := by intro h0;rw [h0] at vs;simp at vs;omega
    let _ : NeZero (s:ZMod p) := ⟨hs0⟩
    have h' := congrArg ZMod.val h
    rw [vr,ZMod.val_neg_of_ne_zero,vs] at h'
    omega
theorem half_square_iff {p : ℕ} [Fact p.Prime] (hp : Odd p) (t : ℕ) :
    (∃ r : ℕ, 0<r ∧ r≤p/2 ∧ squareIndex p r%p=t%p) ↔
    (8*(t:ZMod p)+5≠0 ∧ IsSquare (8*(t:ZMod p)+5)) := by
  have hp' := (Fact.out : Nat.Prime p)
  have hn : p ≠ 2 := by rintro rfl; exact (by decide : ¬Odd 2) hp
  have h2 : (2:ZMod p) ≠ 0 := Ring.two_ne_zero ((ZMod.ringChar_zmod_n p).substr hn)
  have h8 : (8:ZMod p) ≠ 0 := by
    rw [show (8:ZMod p)=(2:ZMod p)^3 by ring]
    exact pow_ne_zero _ h2
  constructor
  · rintro ⟨r,hr,hr',he⟩
    have h := squareIndex_cast hp r
    rw [(ZMod.natCast_eq_natCast_iff' _ _ _).2 he] at h
    have hr0 : (r:ZMod p)≠0 := by
      have hv : (r:ZMod p).val=r := ZMod.val_natCast_of_lt (by omega)
      intro H;rw [H] at hv;simp at hv;omega
    exact ⟨h ▸ pow_ne_zero _ hr0, ⟨r,by simpa [sq] using h⟩⟩
  · rintro ⟨hy,y,he⟩
    have hy0 : y≠0 := by intro h;subst y;simp_all
    have hyval : y.val≠0 := by simpa using hy0
    let _ : NeZero y := ⟨hy0⟩
    obtain ⟨u,hu,hu0,hu2⟩ : ∃ u : ZMod p, u.val≤p/2 ∧ u.val≠0 ∧ u^2=y*y := by
      by_cases h : y.val≤p/2
      · exact ⟨y,h,hyval,by ring⟩
      · refine ⟨-y,?_,?_,by ring⟩
        · rw [ZMod.val_neg_of_ne_zero];have := y.val_lt;omega
        · simpa using neg_ne_zero.mpr hy0
    refine ⟨u.val,Nat.pos_of_ne_zero hu0,hu,(ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_⟩
    apply mul_left_cancel₀ h8
    apply add_right_cancel (b:=5)
    rw [squareIndex_cast hp,ZMod.natCast_zmod_val,hu2,←he]
end OMA.QuadraticChallenger.Charts
end

section
open Finset
namespace OMA.QuadraticChallenger.Charts
def powers (s : Finset ℕ) : ℕ := ∑ i ∈ s, 2^i
theorem powers_range (p : ℕ) : powers (range p)+1=2^p := by
  induction p with
  | zero => simp [powers]
  | succ p ih =>
    simp only [powers,sum_range_succ,pow_succ] at *
    omega
theorem powers_lt {s : Finset ℕ} {p : ℕ} (hs : s⊆range p) : powers s < 2^p := by
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => 2^i) hs (by intros;positivity)
  have he := powers_range p
  unfold powers at *
  omega
theorem powers_bit (s : Finset ℕ) (i : ℕ) : (powers s).testBit i = decide (i∈s) := by
  induction s using Finset.induction_on_max with
  | empty => simp [powers]
  | insert a s ha ih =>
    have hspan : s ⊆ range a := by intro x hx;exact mem_range.mpr (ha x hx)
    have hn : a∉s := by intro h;exact lt_irrefl a (ha a h)
    rw [show powers (insert a s) = 2^a+powers s by simp [powers,hn]]
    have h := Nat.two_pow_add_eq_or_of_lt (powers_lt hspan) 1
    simp only [mul_one] at h
    rw [h,Nat.testBit_or,Nat.testBit_two_pow,ih]
    simp [eq_comm]
theorem pow_periodic (a p : ℕ) : 2^a ≡ 2^(a%p) [MOD 2^p-1] := by
  have h : 2^p ≡ 1 [MOD 2^p-1] := Nat.modEq_sub (Nat.one_le_pow _ _ (by decide))
  calc
    2^a = 2^(a%p)*(2^p)^(a/p) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    _ ≡ 2^(a%p)*1^(a/p) [MOD 2^p-1] := Nat.ModEq.mul Nat.ModEq.rfl (h.pow _)
    _ = _ := by simp
theorem mod_powers (s : Finset ℕ) (v : ℕ → ℕ) (p : ℕ) :
    (∑ r ∈ s,2^(v r)) ≡ (∑ r ∈ s,2^(v r%p)) [MOD 2^p-1] := by
  induction s using Finset.induction_on with
  | empty => exact Nat.ModEq.rfl
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (pow_periodic _ _).add ih
def support (p : ℕ) := (Icc 1 (p/2)).image (fun r => squareIndex p r%p)
def squareSource (p : ℕ) := ∑ r ∈ Icc 1 (p/2), 2^(squareIndex p r)
theorem remainder_eq {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    squareSource p % (2^p-1) = powers (support p) := by
  have hp0 := (Fact.out : Nat.Prime p).pos
  have hinj : Set.InjOn (fun r => squareIndex p r%p) (Icc 1 (p/2) : Finset ℕ) := by
    intro r hr s hs h
    exact half_injective hp (mem_Icc.mp hr).1 (mem_Icc.mp hr).2 (mem_Icc.mp hs).1 (mem_Icc.mp hs).2 h
  have hset : support p ⊆ range p := by
    intro j h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.mod_lt _ hp0)
  have hcard : (support p).card < (range p).card := by
    rw [Finset.card_range]
    have := card_image_le (s:=Icc 1 (p/2)) (f:=fun r => squareIndex p r%p)
    simp only [Nat.card_Icc] at this
    change ((Icc 1 (p/2)).image _).card < p
    omega
  have hst : support p ⊂ range p := ssubset_of_subset_of_ne hset (by
    intro he;rw [he] at hcard;omega)
  have bound : powers (support p) < 2^p-1 := by
    have H : powers (support p) < powers (range p) := by
      obtain ⟨j,hj,hs⟩ := Finset.exists_of_ssubset hst
      exact Finset.sum_lt_sum_of_subset hset hj hs (by positivity) (by intros;positivity)
    have := powers_range p
    omega
  have he : powers (support p) = ∑ r ∈ Icc 1 (p/2), 2^(squareIndex p r%p) := by
    exact sum_image hinj
  have h := mod_powers (Icc 1 (p/2)) (squareIndex p) p
  unfold Nat.ModEq at h
  rw [←he,Nat.mod_eq_of_lt bound] at h
  exact h
theorem qr_read {p : ℕ} [Fact p.Prime] (hp : Odd p) (t : ℕ) :
    (squareSource p % (2^p-1)).testBit (t%p) = true ↔
      (8*(t:ZMod p)+5≠0 ∧ IsSquare (8*(t:ZMod p)+5)) := by
  rw [remainder_eq hp,powers_bit,decide_eq_true_eq,←half_square_iff hp, support,mem_image]
  simp only [mem_Icc,and_assoc,Nat.lt_iff_add_one_le, Nat.zero_add]
end OMA.QuadraticChallenger.Charts
end

section
open Finset OMA.QuadraticRecord.Binary
namespace OMA.QuadraticChallenger.Charts
def place (d i : ℕ) := (36*d)*(i/d)+i%d
def gate (d L : ℕ) := tile (36*d) (2^d-1) (72*L)
def halfSpread (d L x : ℕ) := (x ||| (x <<< (35*d))) &&& gate d L
def encoded (d : ℕ) (s : Finset ℕ) := powers (s.image (place d))
theorem place_block {d k u : ℕ} (hu : u<d) :
    place d (d*k+u) = 36*d*k+u := by
  have hd : 0<d := by omega
  unfold place
  rw [Nat.add_comm (d*k),Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt hu,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu]
theorem place_le (d i : ℕ) : place d i ≤ 36*i := by
  have h := Nat.mod_add_div i d
  unfold place
  calc
    _ ≤ 36*(i%d+d*(i/d)) := by rw [Nat.mul_add,←Nat.mul_assoc];omega
    _ = _ := by rw [h]
theorem gate_read {d L j : ℕ} (hd : 0<d) (hj : j≤72*L) :
    (gate d L).testBit j = decide (j%(36*d)<d) := by
  have hv : 2^d-1<2^(36*d) := by
    have h1 : 0<2^d := by positivity
    have h2 : 2^d≤2^(36*d) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [gate,tile_bit (by omega : 0<36*d) hv hj,Nat.testBit_two_pow_sub_one]
theorem place_move {d L i : ℕ} (hd : 0<d) (hdl : d≤L) (hi : i<L) :
    let a := place (2*d) i
    ((gate d L).testBit a = true ∧ (gate d L).testBit (a+35*d) = false ∧ place d i=a) ∨
    ((gate d L).testBit a = false ∧ (gate d L).testBit (a+35*d) = true ∧ place d i=a+35*d) := by
  dsimp only
  have hsize := place_le (2*d) i
  rw [gate_read hd (by omega),gate_read hd (by omega)]
  let q := i/(2*d)
  let r := i%(2*d)
  have hr : r<2*d := Nat.mod_lt _ (by omega)
  have he : 2*d*q+r=i := Nat.div_add_mod i (2*d)
  rw [←he,place_block hr]
  by_cases h : r<d
  · left
    have hi' : 2*d*q+r = d*(2*q)+r := by ring
    have h0 : 36*(2*d)*q = (36*d)*(2*q) := by ring
    have h1 : r+35*d<36*d := by omega
    rw [hi',place_block h,h0]
    have e0 : ((36*d)*(2*q)+r)%(36*d)=r := by simp [Nat.mod_eq_of_lt (by omega : r<36*d)]
    have e1 : ((36*d)*(2*q)+r+35*d)%(36*d)=r+35*d := by
      rw [Nat.add_assoc];simp [Nat.mod_eq_of_lt h1]
    simp [e0,e1,h,show ¬r+35*d<d by omega]
  · right
    let u := r-d
    have hu : u<d := by dsimp [u];omega
    have hru : r=d+u := by dsimp [u];omega
    have hi' : 2*d*q+r=d*(2*q+1)+u := by rw [hru];ring
    have h0 : 36*(2*d)*q = (36*d)*(2*q) := by ring
    rw [hi',place_block hu,h0]
    have e0 : ((36*d)*(2*q)+r)%(36*d)=r := by simp [Nat.mod_eq_of_lt (by omega : r<36*d)]
    have e : (36*d)*(2*q)+r+35*d = (36*d)*(2*q+1)+u := by rw [hru];ring
    rw [e,e0]
    simp [h,hu,Nat.mod_eq_of_lt (show u<36*d by omega)]
theorem encoded_bit (d : ℕ) (s : Finset ℕ) (j : ℕ) :
    (encoded d s).testBit j = true ↔ ∃ i∈s, place d i=j := by
  rw [encoded,powers_bit,decide_eq_true_eq,mem_image]
theorem halfSpread_eq {d L : ℕ} (hd : 0<d) (hdl : d≤L)
    (s : Finset ℕ) (hs : s ⊆ range L) :
    halfSpread d L (encoded (2*d) s) = encoded d s := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  simp only [halfSpread,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true,
    Nat.testBit_shiftLeft,decide_eq_true_eq,encoded_bit]
  constructor
  · rintro ⟨(⟨i,hi,he⟩|⟨hshift,i,hi,he⟩),hg⟩
    · have H := place_move hd hdl (mem_range.mp (hs hi))
      change (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _) at H
      rw [he] at H
      rcases H with H|H
      · exact ⟨i,hi,H.2.2⟩
      · simp [H.1] at hg
    · have hm : place (2*d) i+35*d=j := by omega
      have H := place_move hd hdl (mem_range.mp (hs hi))
      change (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _) at H
      rw [hm] at H
      rcases H with H|H
      · simp [H.2.1] at hg
      · exact ⟨i,hi,H.2.2⟩
  · rintro ⟨i,hi,rfl⟩
    have H := place_move hd hdl (mem_range.mp (hs hi))
    rcases H with H|H
    · rw [H.2.2]
      exact ⟨Or.inl ⟨i,hi,rfl⟩,H.1⟩
    · rw [H.2.2]
      exact ⟨Or.inr ⟨by omega,i,hi,by omega⟩,H.2.1⟩
def spreadStages (L : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | e+1,x => spreadStages L e (halfSpread (2^e) L x)
theorem spreadStages_eq {L e : ℕ} (he : 2^e≤L) (s : Finset ℕ) (hs : s ⊆ range L) :
    spreadStages L e (encoded (2^e) s) = encoded 1 s := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have hp : 0<2^e := by positivity
    rw [spreadStages,pow_succ,Nat.mul_comm (2^e),halfSpread_eq hp (by rw [pow_succ] at he;omega) s hs]
    exact ih (by rw [pow_succ] at he;omega)
theorem stretch (e : ℕ) (s : Finset ℕ) (hs : s ⊆ range (2^e)) :
    spreadStages (2^e) e (powers s) = powers (s.image (fun i => 36*i)) := by
  have h : encoded (2^e) s = powers s := by
    unfold encoded
    congr 1
    calc
      _ = s.image (fun i => i) := by
        apply Finset.image_congr
        intro i hi
        have hi' := mem_range.mp (hs hi)
        simp [place,Nat.div_eq_of_lt hi',Nat.mod_eq_of_lt hi']
      _ = s := Finset.image_id'
  rw [←h,spreadStages_eq le_rfl s hs]
  have h1 : place 1 = fun i => 36*i := by funext i;simp [place,Nat.mod_one]
  rw [encoded,h1]
end OMA.QuadraticChallenger.Charts
end

section
namespace OMA.QuadraticChallenger.Packed
def word (b : ℕ) (f : ℕ → ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => word b f t n + b^n*f (t+n)
theorem word_head (b : ℕ) (f : ℕ → ℕ) (t n : ℕ) :
    word b f t (n+1) = f t + b*word b f (t+1) n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word,ih,word,pow_succ]
    rw [show t+(n+1)=t+1+n by omega]
    ring
end OMA.QuadraticChallenger.Packed
end

section
namespace OMA.QuadraticChallenger.Packed
theorem word_congr {b t n : ℕ} {f g : ℕ → ℕ} (hf : ∀ j<n, f (t+j)=g (t+j)) :
    word b f t n = word b g t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word,word,ih (fun j hj => hf _ (by omega)),hf n (by omega)]
theorem word_scale (b c t n : ℕ) (f : ℕ → ℕ) :
    word b (fun j => c*f j) t n = c*word b f t n := by
  induction n with
  | zero => simp [word]
  | succ n ih => simp only [word,ih];ring
theorem word_sum (b t n : ℕ) (f g : ℕ → ℕ) :
    word b (fun j => f j+g j) t n = word b f t n + word b g t n := by
  induction n with
  | zero => simp [word]
  | succ n ih => simp only [word,ih];ring
theorem word_append (b t m n : ℕ) (f : ℕ → ℕ) :
    word b f t (m+n) = word b f t m + b^m*word b f (t+m) n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    change word b f t (m+n)+b^(m+n)*f (t+(m+n)) =
      word b f t m+b^m*(word b f (t+m) n+b^n*f ((t+m)+n))
    rw [ih,pow_add,Nat.add_assoc]
    ring
theorem word_lt {b : ℕ} (hb : 0<b) (f : ℕ → ℕ) (hc : ∀ j, f j<b) (t n : ℕ) :
    word b f t n < b^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word,pow_succ]
    have hh := Nat.mul_le_mul_left (b^n) (show f (t+n)+1≤b from hc _)
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega
theorem word_quot {b t m n : ℕ} (hb : 0<b) (f : ℕ → ℕ) (hc : ∀ j, f j<b) :
    word b f t (m+n)/b^m = word b f (t+m) n := by
  rw [word_append,Nat.add_mul_div_left _ _ (pow_pos hb _),Nat.div_eq_of_lt (word_lt hb f hc t m),zero_add]
theorem word_rem {b t m n : ℕ} (hb : 0<b) (f : ℕ → ℕ) (hc : ∀ j, f j<b) :
    word b f t (m+n)%b^m = word b f t m := by
  rw [word_append,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (word_lt hb f hc t m)]
theorem digit {b t n i : ℕ} (hb : 0<b) (f : ℕ → ℕ) (hc : ∀ j, f j<b) (hi : i<n) :
    (word b f t n / b^i)%b = f (t+i) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
  rw [show n=i+(j+1) by omega,word_quot hb f hc,word_head,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (hc _)]
theorem word_start {b n : ℕ} (f : ℕ → ℕ) (hf : ∀ j, f j = f (j%n)) (t z : ℕ) :
    word b f t z = word b f (t%n) z := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [word,word,ih]
    rw [hf (t+z),hf (t%n+z),Nat.mod_add_mod]
theorem rotate {b n t : ℕ} (hb : 0<b) (hn : 0<n) (f : ℕ → ℕ)
    (hf : ∀ j, f j=f (j%n)) (hc : ∀ j, f j<b) :
    let v := word b f 0 n
    word b f t n = v/b^(t%n) + b^(n-(t%n))*(v%b^(t%n)) := by
  let r := t%n
  have hr : r≤n := (Nat.mod_lt t hn).le
  have hn' : r+(n-r)=n := Nat.add_sub_of_le hr
  have href : word b f n r = word b f 0 r := by simpa using (word_start (b:=b) f hf n r)
  have hq := word_quot (t:=0) (m:=r) (n:=n-r) hb f hc
  have hm := word_rem (t:=0) (m:=r) (n:=n-r) hb f hc
  rw [hn',Nat.zero_add] at hq
  rw [hn'] at hm
  change word b f t n = word b f 0 n/b^r+b^(n-r)*(word b f 0 n%b^r)
  rw [word_start f hf t n,hq,hm]
  change word b f r n = _
  conv_lhs => rw [←Nat.sub_add_cancel hr,word_append]
  rw [hn',href]
end OMA.QuadraticChallenger.Packed
end

section
open Finset OMA.QuadraticRecord.Binary
open OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.Charts
def bitsBelow (x n : ℕ) := (range n).filter (fun i => x.testBit i)
theorem bitsBelow_pack (x n : ℕ) : powers (bitsBelow x n) = x%2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [powers_bit,bitsBelow,Nat.testBit_mod_two_pow, and_comm]
theorem word_as_sum (b : ℕ) (f : ℕ → ℕ) (t n : ℕ) :
    word b f t n = ∑ i ∈ range n, b^i*f (t+i) := by
  induction n with
  | zero => simp [word]
  | succ n ih => rw [word,ih,sum_range_succ]
def lanes (e n x : ℕ) := spreadStages (2^e) e (x%2^n)
abbrev radix := (2:ℕ)^36
theorem lanes_eq {e n : ℕ} (hn : n≤2^e) (x : ℕ) :
    lanes e n x = word radix (fun j => (x.testBit j).toNat) 0 n := by
  have hs : bitsBelow x n ⊆ range (2^e) := (filter_subset ..).trans (range_mono hn)
  rw [lanes,←bitsBelow_pack,stretch e _ hs,word_as_sum,powers,sum_image (by
    intro i hi j hj h
    change 36*i=36*j at h
    omega)]
  rw [bitsBelow,sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [Nat.zero_add,radix,pow_mul]
  cases h : x.testBit i <;> simp [h]
def natRead (v : Masks) (j : ℕ) : ℕ := if v.zeroBit.testBit j then 1 else if v.negBit.testBit j then 0 else 2
theorem read_natRead (v : Masks) (j : ℕ) : (natRead v j:ℤ)=v.read j+1 := by
  cases h : v.zeroBit.testBit j <;> cases h' : v.negBit.testBit j <;> simp [natRead,Masks.read,sign,h,h']
def digits (e n : ℕ) (v : Masks) : ℕ :=
  2*lanes e n ((2^n-1) ^^^ (v.negBit ||| v.zeroBit)) + lanes e n v.zeroBit
theorem digits_eq {e n : ℕ} (hn : n≤2^e) (v : Masks) :
    digits e n v = word radix (fun j => natRead v (j%n)) 0 n := by
  unfold digits
  rw [lanes_eq hn,lanes_eq hn,←word_scale,←word_sum]
  apply word_congr
  intro j hj
  simp only [zero_add,Nat.mod_eq_of_lt hj,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_two_pow_sub_one,hj,decide_true,Bool.true_xor]
  cases h : v.zeroBit.testBit j <;> cases h' : v.negBit.testBit j <;> simp [natRead,h,h']
def termNumerator (e n t w : ℕ) (v : Masks) :=
  let x := digits e n v
  let skip := 36*(t%n)
  w*((x >>> skip)+((x%2^skip) <<< (36*(n-(t%n)))))
theorem termNumerator_eq {e n : ℕ} (hn : n≤2^e) (hn0 : 0<n) (v : Masks) (t w : ℕ) :
    termNumerator e n t w v = word radix (fun i => w*natRead v (i%n)) t n := by
  let f := fun i : ℕ => natRead v (i%n)
  have hcyc (i : ℕ) : f i=f (i%n) := by simp [f]
  have hsize (i : ℕ) : f i<radix := by
    dsimp only [f,natRead]
    split <;> first | decide | split <;> decide
  have he := rotate (b:=radix) (t:=t) (by decide) hn0 f hcyc hsize
  change termNumerator e n t w v = word radix (fun i => w*f i) t n
  rw [word_scale,he,termNumerator,digits_eq hn,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  simp only [radix,pow_mul]
  dsimp [f]
  ring
end OMA.QuadraticChallenger.Charts
end

section
open Finset
namespace OMA.QuadraticChallenger.Charts
def bankPart (s a : ℕ) : ℕ → ℕ
  | 0 => if a = 0 ∨ a*a%8 ≠ s then 0 else 1 <<< (a*a/8)
  | h+1 => bankPart s a h ||| bankPart s (a+2^h) h
theorem bankPart_read (s a e j : ℕ) :
    (bankPart s a e).testBit j = true ↔
      ∃ r : ℕ, a ≤ r ∧ r<a+2^e ∧ 0<r ∧ r*r%8=s ∧ r*r/8=j := by
  induction e generalizing a with
  | zero =>
    simp only [bankPart,pow_zero]
    by_cases h : a=0 ∨ a*a%8≠s
    · simp only [if_pos h,Nat.zero_testBit,Bool.false_eq_true,false_iff]
      rintro ⟨r,hr,hu,h0,hs,hj⟩
      have : r=a := by omega
      subst r
      omega
    · simp only [if_neg h,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq]
      constructor
      · intro he;exact ⟨a,le_rfl,by omega,by omega,by omega,he⟩
      · rintro ⟨r,hr,hu,h0,hs,he⟩
        have : r=a := by omega
        simpa [this] using he
  | succ e ih =>
    simp only [bankPart,Nat.testBit_or,Bool.or_eq_true,ih,pow_succ]
    constructor
    · rintro (⟨r,hr,hu,ho,hs,he⟩|⟨r,hr,hu,ho,hs,he⟩) <;>
        exact ⟨r,by omega,by omega,ho,hs,he⟩
    · rintro ⟨r,hr,hu,ho,hs,he⟩
      by_cases h : r<a+2^e
      · exact Or.inl ⟨r,hr,h,ho,hs,he⟩
      · exact Or.inr ⟨r,by omega,by omega,ho,hs,he⟩
def shiftOf (p s : ℕ) := (shiftJ p s*p+s-5)/8
def shifted (e p s : ℕ) :=
  let m := p/2
  let mask := 2^(m*m/8+1)-1
  (bankPart s 0 e &&& mask) <<< shiftOf p s
def sourceFast (e p : ℕ) := shifted e p 0 ||| shifted e p 1 ||| shifted e p 4
theorem crop_square {m r : ℕ} (hm : 3 ≤ m) : r*r/8 ≤ m*m/8 ↔ r ≤ m := by
  constructor
  · intro h
    by_contra! h'
    by_cases he : m=3
    · subst m
      have : 16 ≤ r*r := by nlinarith
      omega
    have hu : m+1 ≤ r := by omega
    have hm4 : 4 ≤ m := by omega
    have : m*m+8 ≤ r*r := by nlinarith [Nat.mul_le_mul hu hu]
    omega
  · intro h
    exact Nat.div_le_div_right (Nat.mul_le_mul h h)
theorem shifted_read {e p s j : ℕ} (hp : 7 ≤ p) (hl : p/2<2^e) :
    (shifted e p s).testBit j = true ↔
      ∃ r : ℕ, 0<r ∧ r ≤ p/2 ∧ r*r%8=s ∧ squareIndex p r=j := by
  unfold shifted
  rw [Nat.testBit_shiftLeft]
  by_cases h : shiftOf p s ≤ j
  · simp only [h,decide_true,Bool.true_and,Nat.testBit_and,Bool.and_eq_true,
      Nat.testBit_two_pow_sub_one,decide_eq_true_eq,bankPart_read]
    constructor
    · rintro ⟨⟨r,hr,hr',h0,hs,he⟩,hc⟩
      refine ⟨r,h0,(crop_square (by omega : 3 ≤ p/2)).mp (by omega),hs,?_⟩
      change r*r/8+shiftOf p (r*r%8)=j
      rw [hs]
      omega
    · rintro ⟨r,h0,hr,hs,he⟩
      change r*r/8+shiftOf p (r*r%8)=j at he
      rw [hs] at he
      have hc := (crop_square (by omega : 3 ≤ p/2)).2 hr
      exact ⟨⟨r,by omega,by omega,h0,hs,by omega⟩,by omega⟩
  · simp only [h,decide_false,Bool.false_and,Bool.false_eq_true,false_iff]
    rintro ⟨r,h0,hr,hs,he⟩
    change r*r/8+shiftOf p (r*r%8)=j at he
    rw [hs] at he
    omega
theorem sourceFast_eq {e p : ℕ} [Fact p.Prime] (ho : Odd p) (hp : 7 ≤ p) (hl : p/2<2^e) :
    sourceFast e p = squareSource p := by
  have hinj : Set.InjOn (squareIndex p) (Icc 1 (p/2) : Finset ℕ) := by
    intro r hr s hs h
    exact half_injective ho (mem_Icc.mp hr).1 (mem_Icc.mp hr).2 (mem_Icc.mp hs).1
      (mem_Icc.mp hs).2 (congrArg (·%p) h)
  have he : powers ((Icc 1 (p/2)).image (squareIndex p)) = squareSource p := sum_image hinj
  rw [←he]
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  simp only [sourceFast,Nat.testBit_or,Bool.or_eq_true,shifted_read hp hl,powers_bit,
    decide_eq_true_eq,mem_image,mem_Icc]
  constructor
  · rintro ((⟨r,h0,hr,hs,hj⟩|⟨r,h0,hr,hs,hj⟩)|⟨r,h0,hr,hs,hj⟩) <;>
      exact ⟨r,⟨h0,hr⟩,hj⟩
  · rintro ⟨r,⟨h0,hr⟩,hj⟩
    have check : ∀ a : Fin 8, a.val*a.val%8=0 ∨ a.val*a.val%8=1 ∨ a.val*a.val%8=4 := by decide
    have h := check ⟨r%8,Nat.mod_lt _ (by decide)⟩
    dsimp only at h
    rw [←Nat.mul_mod] at h
    rcases h with H|H|H
    · exact Or.inl (Or.inl ⟨r,h0,hr,H,hj⟩)
    · exact Or.inl (Or.inr ⟨r,h0,hr,H,hj⟩)
    · exact Or.inr ⟨r,h0,hr,H,hj⟩
end OMA.QuadraticChallenger.Charts
end

section
open OMA.QuadraticRecord
namespace OMA.QuadraticChallenger.Charts
def zeroIndex (p : ℕ) := squareIndex p 0
def positiveChart (e p : ℕ) :=
  (if 7≤p then sourceFast e p else squareSource p)%(2^p-1)
theorem zeroIndex_lt {p : ℕ} (hp : Odd p) : zeroIndex p < p := by
  have h := squareIndex_eq p 0 hp
  simp only [Nat.zero_mul,Nat.zero_mod,Nat.zero_add] at h
  have hv : shiftJ p 0 < 8 := Nat.mod_lt _ (by decide)
  have hh := Nat.mul_lt_mul_of_pos_right hv hp.pos
  dsimp [zeroIndex]
  omega
theorem zeroIndex_read {p : ℕ} [Fact p.Prime] (hp : Odd p) (t : ℕ) :
    t%p=zeroIndex p ↔ (8*(t:ZMod p)+5=0) := by
  have h := squareIndex_cast hp 0
  simp only [Nat.cast_zero,zero_pow (by decide : 2≠0)] at h
  change (8:ZMod p)*(zeroIndex p:ℕ)+5=0 at h
  have hn : p ≠ 2 := by rintro rfl;exact (by decide : ¬Odd 2) hp
  have h2 : (2:ZMod p) ≠ 0 := Ring.two_ne_zero ((ZMod.ringChar_zmod_n p).substr hn)
  have h8 : (8:ZMod p) ≠ 0 := by rw [show (8:ZMod p)=2^3 by ring];exact pow_ne_zero _ h2
  rw [← h,add_left_inj,mul_right_inj' h8,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (zeroIndex_lt hp)]
theorem positiveChart_read {e p : ℕ} [Fact p.Prime] (hp : Odd p) (hl : p/2<2^e) (t : ℕ) :
    (positiveChart e p).testBit (t%p)=true ↔
      8*(t:ZMod p)+5≠0 ∧ IsSquare (8*(t:ZMod p)+5) := by
  unfold positiveChart
  by_cases h : 7≤p
  · rw [if_pos h,sourceFast_eq hp h hl,qr_read hp]
  · rw [if_neg h,qr_read hp]
def rowSign (e p t : ℕ) : ℤ :=
  if t%p=zeroIndex p then 0 else if (positiveChart e p).testBit (t%p) then 1 else -1
theorem rowSign_eq {e p : ℕ} [Fact p.Prime] (hp : Odd p) (hl : p/2<2^e) (t : ℕ) :
    (rowSign e p t : ℝ) = symbol (2*t+1) p := by
  rw [odd_symbol _ _ hp,←jacobiSym.legendreSym.to_jacobiSym]
  apply congrArg Int.cast
  let a := 8*t+5
  have he : ((a:ℕ):ZMod p)=8*(t:ZMod p)+5 := by simp [a]
  change rowSign e p t = legendreSym p a
  unfold rowSign
  split_ifs with hz hpos
  · symm;apply (legendreSym.eq_zero_iff p _).2
    push_cast
    exact he.trans ((zeroIndex_read hp _).1 hz)
  · symm;apply (legendreSym.eq_one_iff' p _).2
    · rw [he];exact ((positiveChart_read hp hl _).1 hpos).2
    · rw [he];exact ((positiveChart_read hp hl _).1 hpos).1
  · symm;apply (legendreSym.eq_neg_one_iff' p).2
    rw [he]
    intro hs
    exact hpos ((positiveChart_read hp hl t).2 ⟨(zeroIndex_read hp t).not.mp hz,hs⟩)
end OMA.QuadraticChallenger.Charts
end

section
open OMA.QuadraticRecord OMA.QuadraticRecord.Binary
namespace OMA.QuadraticChallenger.Charts
def primeRow (e p : ℕ) : Masks :=
  let z := 1 <<< zeroIndex p
  ⟨(2^p-1) ^^^ (positiveChart e p ||| z), z⟩
theorem primeRow_read {e p : ℕ} [Fact p.Prime] (hp : Odd p) (hl : p/2<2^e) (t : ℕ) :
    ((primeRow e p).read (t%p):ℝ) = symbol (2*t+1) p := by
  rw [←rowSign_eq hp hl]
  apply congrArg Int.cast
  simp only [primeRow,Masks.read,sign,rowSign,Nat.one_shiftLeft,Nat.testBit_two_pow,
    Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    Nat.mod_lt t (Fact.out : p.Prime).pos,decide_true, Bool.true_xor]
  by_cases he : t%p=zeroIndex p
  · simp [he]
  · cases h : (positiveChart e p).testBit (t%p) <;> simp [he,Ne.symm he,h]
def extendRow (n : ℕ) (v : Masks) (L : ℕ) : Masks :=
  ⟨tile n (v.negBit%2^n) L,tile n (v.zeroBit%2^n) L⟩
theorem extend_read {n L j : ℕ} (hn : 0<n) (hj : j≤L) (v : Masks) :
    (extendRow n v L).read j = v.read (j%n) := by
  simp [extendRow,Masks.read,sign,tile_bit hn (Nat.mod_lt _ (by positivity)) hj,
    Nat.testBit_mod_two_pow,Nat.mod_lt j hn]
def compositeRow (level : ℕ) (factor : ℕ → ℕ) : ℕ → ℕ → Masks
  | 0,_ => ⟨0,0⟩
  | e+1,n =>
    if n≤1 then ⟨0,0⟩ else
    let p := factor n
    if p=n then primeRow level p else
      (extendRow p (primeRow level p) n).mul
        (extendRow (n/p) (compositeRow level factor e (n/p)) n)
theorem compositeRow_read (level L : ℕ) (factor : ℕ → ℕ)
    (hfactor : ∀ n, 1<n → n≤L → (factor n).Prime ∧ factor n∣n)
    (hl : L≤2^level) {fuel n : ℕ} (ho : Odd n) (hn : n≤L) (hf : n≤2^fuel) (t : ℕ) :
    ((compositeRow level factor fuel n).read (t%n):ℝ) = symbol (2*t+1) n := by
  induction fuel generalizing n with
  | zero =>
    have he : n=1 := by have := ho.pos;simp only [pow_zero] at hf;omega
    simp [he,compositeRow,Masks.read,sign,symbol]
  | succ fuel IH =>
    by_cases h : n≤1
    · have he : n=1 := by have := ho.pos;omega
      simp [he,compositeRow,Masks.read,sign,symbol]
    let p := factor n
    obtain ⟨hp,hd⟩ := hfactor n (by omega) hn
    have hp' : p.Prime := hp
    change p∣n at hd
    have hp2 := hp'.two_le
    have hpn : p≤n := Nat.le_of_dvd ho.pos hd
    have he : p*(n/p)=n := Nat.mul_div_cancel' hd
    have hone := ho
    rw [←he,Nat.odd_mul] at hone
    have hpodd := hone.1
    have hqodd := hone.2
    let _ : Fact p.Prime := ⟨hp'⟩
    have hh : p/2<2^level := by have := hp'.pos;omega
    rw [compositeRow,if_neg h]
    change (Masks.read (if p=n then primeRow level p else
      (extendRow p (primeRow level p) n).mul
        (extendRow (n/p) (compositeRow level factor fuel (n/p)) n)) (t%n):ℝ) = _
    split
    next hp0 =>
      simpa only [hp0] using primeRow_read (p:=p) hpodd hh t
    next hp0 =>
      have hqn : n/p ≤ n := Nat.div_le_self _ _
      have hq : n/p ≤ 2^fuel := by
        have hh := Nat.mul_le_mul_right (n/p) hp2
        rw [pow_succ] at hf
        omega
      simp only [Masks.mul_read,Int.cast_mul,extend_read hp'.pos (Nat.mod_lt t ho.pos).le,
        extend_read hqodd.pos (Nat.mod_lt t ho.pos).le,Nat.mod_mod_of_dvd _ hd,
        Nat.mod_mod_of_dvd _ (Nat.div_dvd_of_dvd hd)]
      rw [primeRow_read hpodd hh,IH hqodd (hqn.trans hn) hq,←symbol_mul,he]
end OMA.QuadraticChallenger.Charts
end

section
open Finset OMA.QuadraticRecord OMA.QuadraticRecord.Binary
open OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.Charts
def sumTree (f : ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => f j
  | h+1 => sumTree f j h + sumTree f (j+2^h) h
theorem sumTree_eq (f : ℕ → ℕ) (j h : ℕ) :
    sumTree f j h = ∑ i ∈ range (2^h), f (j+i) := by
  induction h generalizing j with
  | zero => simp [sumTree]
  | succ h ih =>
    rw [sumTree,ih,ih,pow_succ,Nat.mul_two,sum_range_add]
    simp [Nat.add_assoc]
end OMA.QuadraticChallenger.Charts
end

section
open Finset OMA.QuadraticRecord
open OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.Charts
theorem sumTree_mono (c : ℕ → ℕ) {j h e : ℕ} (hle : j+2^h ≤ 2^e) :
    sumTree c j h ≤ sumTree c 0 e := by
  rw [sumTree_eq,sumTree_eq]
  simpa only [Nat.zero_add] using show (∑ i ∈ range (2^h), c (j+i)) ≤ ∑ i ∈ range (2^e), c i from by
    have h := sum_le_sum_of_subset_of_nonneg (f:=c) (range_mono hle) (by intros;omega)
    rw [sum_range_add] at h
    omega
end OMA.QuadraticChallenger.Charts
end

section
open OMA.QuadraticRecord.Binary OMA.QuadraticChallenger.Packed OMA.QuadraticRecord
namespace OMA.QuadraticChallenger.Charts
def level (n : ℕ) := (n-1).log2+1
theorem level_ok (n : ℕ) : n≤2^(level n) := by
  have h := Nat.lt_log2_self (n:=n-1)
  unfold level
  omega
def smartPositive (e p : ℕ) := positiveChart e p
theorem smartPositive_eq {p e : ℕ} [Fact p.Prime] (ho : Odd p) (he : p/2<2^e) :
    smartPositive e p = positiveChart e p := rfl
def smartPrime (e p : ℕ) : Masks :=
  let z := 1 <<< zeroIndex p
  ⟨(2^p-1) ^^^ (smartPositive e p ||| z),z⟩
def smartComposite (level : ℕ) (factor : ℕ → ℕ) : ℕ → ℕ → Masks
  | 0,_ => ⟨0,0⟩
  | h+1,n => if n≤1 then ⟨0,0⟩ else
    let p := factor n
    if p=n then smartPrime level p else
      (extendRow p (smartPrime level p) n).mul (extendRow (n/p) (smartComposite level factor h (n/p)) n)
theorem smartComposite_eq {e : ℕ} {f : ℕ → ℕ}
    (H : ∀ p,1<p → p≤2^e → (f p).Prime ∧ f p∣p) (k n : ℕ) (hn : n≤2^e) (ho : Odd n) :
    smartComposite e f k n=compositeRow e f k n := by
  induction k generalizing n with
  | zero => rfl
  | succ h ih =>
    by_cases small : n≤1
    · simp only [smartComposite,compositeRow,if_pos small]
    · have hp := H n (by omega) hn
      have hf : Fact (f n).Prime := ⟨hp.1⟩
      have oddp : Odd (f n) := ho.of_dvd_nat hp.2
      have pos := hp.1.pos
      have hl := (Nat.le_of_dvd ho.pos hp.2).trans hn
      have eq : smartPrime e (f n)=primeRow e (f n) := by
        simp only [smartPrime,primeRow,smartPositive_eq oddp (by omega : f n/2<2^e)]
      have hdiv := Nat.div_dvd_of_dvd hp.2
      simp only [smartComposite,compositeRow,if_neg small,eq]
      split
      · rfl
      · rw [ih _ ((Nat.div_le_self ..).trans hn) (ho.of_dvd_nat hdiv)]
end OMA.QuadraticChallenger.Charts
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750
open OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.Charts
theorem ones_eq (b t n : ℕ) (hb : 1<b) :
    (b-1)*word b (fun _ => 1) t n + 1 = b^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word,mul_one,Nat.mul_add,pow_succ]
    have he := congrArg (·*b^n) (Nat.sub_add_cancel (show 1≤b by omega))
    rw [add_mul,one_mul] at he
    nlinarith only [he,ih]
def broadcast (len c : ℕ) :=
  (((1 <<< (36*len))-1)/(radix-1))*c
theorem broadcast_eq (len c : ℕ) (t : ℕ) :
    broadcast len c = word radix (fun _ => c) t len := by
  have hd : 0<radix-1 := by decide
  have hi := ones_eq radix t len (by decide)
  have h0 : radix^len-1=(radix-1)*word radix (fun _ => 1) t len := by omega
  rw [show (fun _ : ℕ => c) = fun _ => c*1 by simp,word_scale,broadcast,
    Nat.one_shiftLeft,pow_mul,h0,Nat.mul_div_cancel_left _ hd,Nat.mul_comm]
end OMA.QuadraticChallenger.Charts
end

section
open Finset OMA.QuadraticRecord.Binary OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.Charts
def sparse (n x : ℕ) := lanes (level n) n x
theorem sparse_bit (n x j : ℕ) : (sparse n x).testBit j =
    (decide (j%36=0 ∧ j/36<n) && x.testBit (j/36)) := by
  have hs : bitsBelow x n ⊆ range (2^(level n)) := (filter_subset ..).trans (range_mono (level_ok n))
  rw [sparse,lanes,←bitsBelow_pack,stretch _ _ hs,powers_bit]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [decide_eq_true_eq,Bool.and_eq_true,mem_image,bitsBelow,mem_filter,mem_range]
  constructor
  · rintro ⟨i,⟨hi,hx⟩,rfl⟩
    simpa using And.intro hi hx
  · rintro ⟨⟨h,hn⟩,hx⟩
    exact ⟨j/36,⟨hn,hx⟩,by have := Nat.mod_add_div j 36;omega⟩
theorem sparse_lt (n x : ℕ) : sparse n x < 2^(36*n) := by
  rw [sparse,lanes_eq (level_ok _),pow_mul]
  apply word_lt (by decide : 0<radix)
  intro j
  cases x.testBit j <;> decide
theorem sparse_or (n x y : ℕ) : sparse n (x ||| y)=sparse n x ||| sparse n y := by
  apply Nat.eq_of_testBit_eq;intro j
  simp only [sparse_bit,Nat.testBit_or]
  cases decide (j%36=0 ∧ j/36<n) <;> simp
theorem sparse_xor (n x y : ℕ) : sparse n (x ^^^ y)=sparse n x ^^^ sparse n y := by
  apply Nat.eq_of_testBit_eq;intro j
  simp only [sparse_bit,Nat.testBit_xor]
  cases decide (j%36=0 ∧ j/36<n) <;> simp
theorem sparse_ones (n : ℕ) : sparse n (2^n-1) = broadcast n 1 := by
  rw [sparse,lanes_eq (level_ok _),broadcast_eq _ _ 0]
  apply word_congr
  intro j hj
  simp [Nat.testBit_two_pow_sub_one,hj]
def repeated (p x n : ℕ) := (tile (36*p) x (36*n))%2^(36*n)
theorem sparse_repeat {p : ℕ} (hp : 0<p) (x n : ℕ) :
    sparse n (tile p (x%2^p) n) = repeated p (sparse p x) n := by
  apply Nat.eq_of_testBit_eq;intro j
  rw [sparse_bit,repeated,Nat.testBit_mod_two_pow]
  by_cases hj : j<36*n
  · have hl : j/36<n := (Nat.div_lt_iff_lt_mul (by decide)).2 (by omega)
    rw [tile_bit (by omega : 0<36*p) (sparse_lt p x) hj.le,sparse_bit,
      tile_bit hp (Nat.mod_lt _ (by positivity)) hl.le,Nat.testBit_mod_two_pow]
    have hm : (j%(36*p))%36=j%36 := Nat.mod_mod_of_dvd _ (dvd_mul_right ..)
    have hd : (j%(36*p))/36=j/36%p := by rw [Nat.mod_mul_right_div_self]
    simp [hj,hl,hm,hd,Nat.mod_lt _ hp]
  · have hl : ¬j/36<n := by omega
    simp [hj,hl]
end OMA.QuadraticChallenger.Charts
end

section
open Finset OMA.QuadraticRecord OMA.QuadraticRecord.Binary OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.Charts
def embed (n : ℕ) (v : Masks) : Masks := ⟨sparse n v.negBit,sparse n v.zeroBit⟩
def wideRepeat (p : ℕ) (v : Masks) (n : ℕ) : Masks := ⟨repeated p v.negBit n,repeated p v.zeroBit n⟩
theorem embed_extend {p : ℕ} (hp : 0<p) (v : Masks) (n : ℕ) :
    embed n (extendRow p v n)=wideRepeat p (embed p v) n := by
  simp only [embed,extendRow,wideRepeat,sparse_repeat hp]
theorem embed_mul (n : ℕ) (v w : Masks) : embed n (v.mul w)=(embed n v).mul (embed n w) := by
  simp only [embed,Masks.mul,sparse_xor,sparse_or]
def widePrime (e p : ℕ) : Masks :=
  let z := 1 <<< (36*zeroIndex p)
  let pos := sparse p (smartPositive e p)
  ⟨broadcast p 1 ^^^ (pos ||| z),z⟩
theorem sparse_single {n j : ℕ} (hj : j<n) : sparse n (1 <<< j) = 1 <<< (36*j) := by
  apply Nat.eq_of_testBit_eq;intro i
  rw [sparse_bit,Nat.one_shiftLeft,Nat.one_shiftLeft,Nat.testBit_two_pow,Nat.testBit_two_pow]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  have H := Nat.mod_add_div i 36
  omega
theorem widePrime_eq {e p : ℕ} (ho : Odd p) :
    widePrime e p=embed p (smartPrime e p) := by
  simp only [widePrime,smartPrime,embed,sparse_xor,sparse_ones,sparse_or,sparse_single (zeroIndex_lt ho)]
def wideFactor (level : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → Masks
  | 0,_ => ⟨0,0⟩
  | k+1,n => if n≤1 then ⟨0,0⟩ else
    let p := f n
    if p=n then widePrime level p else
      (wideRepeat p (widePrime level p) n).mul (wideRepeat (n/p) (wideFactor level f k (n/p)) n)
theorem sparse_zero (n : ℕ) : sparse n 0=0 := by
  apply Nat.eq_of_testBit_eq
  simp [sparse_bit]
theorem wideFactor_eq {e : ℕ} {f : ℕ → ℕ}
    (H : ∀ p,1<p → Odd p → p≤2^e → (f p).Prime ∧ f p∣p)
    (k n : ℕ) (hn : n≤2^e) (ho : Odd n) :
    wideFactor e f k n = embed n (smartComposite e f k n) := by
  induction k generalizing n with
  | zero => simp [wideFactor,smartComposite,embed,sparse_zero]
  | succ k ih =>
    by_cases h : n≤1
    · simp [wideFactor,smartComposite,h,embed,sparse_zero]
    obtain ⟨hp,hd⟩ := H n (by omega) ho hn
    have oddp := ho.of_dvd_nat hd
    have oddq := ho.of_dvd_nat (Nat.div_dvd_of_dvd hd)
    simp only [wideFactor,smartComposite,if_neg h,widePrime_eq oddp]
    split
    next he => rw [he]
    next =>
      rw [ih _ ((Nat.div_le_self ..).trans hn) oddq,embed_mul,embed_extend hp.pos,embed_extend oddq.pos]
end OMA.QuadraticChallenger.Charts
end

section
open OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.Charts
theorem low_lane {n k i : ℕ} (f : ℕ → ℕ) (hf : ∀ a, f a<radix) (hi : i<n) :
    (word radix f k n).testBit (36*i) = (f (k+i)).testBit 0 := by
  have H := congrArg (fun z : ℕ => z.testBit 0) (digit (by decide : 0<radix) f hf (t:=k) hi)
  change ((word radix f k n / radix^i)%radix).testBit 0 = _ at H
  rw [show radix^i=2^(36*i) by rw [pow_mul]] at H
  simpa only [radix,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.add_zero,Nat.zero_add,
    show decide (0<36)=true by decide,Bool.true_and] using H
end OMA.QuadraticChallenger.Charts
end

section
open Finset OMA.QuadraticRecord.Binary OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.FiniteRepeat
def copies (v w : ℕ) : ℕ → ℕ → ℕ
  | 0,k => if k==0 then 0 else v
  | fuel+1,k =>
    if k≤1 then if k==0 then 0 else v else
      let half := copies v w fuel (k/2)
      let twice := half ||| (half <<< (w*(k/2)))
      if k%2==0 then twice else twice ||| (v <<< (w*(k-1)))
def geom (w k : ℕ) := ∑ j ∈ range k,(2^w)^j
theorem geom_split (w a b : ℕ) : geom w (a+b)=geom w a+2^(w*a)*geom w b := by
  rw [geom,sum_range_add]
  simp only [pow_add,mul_sum,geom,pow_mul]
theorem geom_succ (w n : ℕ) : geom w (n+1)=geom w n+2^(w*n) := by
  simp only [geom,sum_range_succ,pow_mul]
theorem geom_product {w v : ℕ} (_hw : 0<w) (hv : v<2^w) (k : ℕ) : v*geom w k < 2^(w*k) := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    rw [geom,sum_range_succ,mul_add,←pow_mul]
    change v*geom w k+v*2^(w*k)<_
    rw [Nat.mul_succ,pow_add]
    have hh := Nat.mul_le_mul_left (2^(w*k)) (show v+1≤2^w from hv)
    rw [Nat.mul_add,Nat.mul_one] at hh
    rw [Nat.mul_comm (2^(w*k)) v] at hh
    omega
theorem join_bits (a b shift : ℕ) (ha : a<2^shift) : a ||| (b <<< shift) = a+b*2^shift := by
  rw [Nat.shiftLeft_eq,Nat.mul_comm b]
  rw [Nat.or_comm,←Nat.two_pow_add_eq_or_of_lt ha b,Nat.add_comm]
theorem copies_eq {w v : ℕ} (hw : 0<w) (hv : v<2^w) (f k : ℕ) (hk : k≤2^f) :
    copies v w f k=v*geom w k := by
  induction f generalizing k with
  | zero =>
    have h : k≤1 := by simpa using hk
    interval_cases k <;> simp [copies,geom]
  | succ f ih =>
    by_cases small : k≤1
    · interval_cases k <;> simp [copies,geom]
    have hhalf : k/2 ≤ 2^f := by rw [pow_succ] at hk;omega
    let u := k/2
    have h2 : copies v w (f+1) k =
        let half := v*geom w u
        let twice := half ||| (half <<< (w*u))
        if k%2==0 then twice else twice ||| (v <<< (w*(k-1))) := by
      simp only [copies,if_neg small,ih _ hhalf,u]
    rw [h2]
    simp only
    rw [join_bits _ _ _ (geom_product hw hv u)]
    have dup : v*geom w u+v*geom w u*2^(w*u)=v*geom w (u+u) := by
      rw [geom_split];ring
    rw [dup]
    by_cases even : k%2=0
    · rw [if_pos (by simpa using even)]
      congr 2;dsimp [u];omega
    · rw [if_neg (by simpa using even)]
      have h : k-1=u+u := by dsimp [u];omega
      rw [h,join_bits _ _ _ (geom_product hw hv _),show k=(u+u)+1 by dsimp [u];omega,geom_succ]
      ring
def repeatTo (fuel v w size : ℕ) :=
  if size≤w then v &&& ((1 <<< size)-1) else
    let count := (size+w-1)/w
    (v * copies 1 w fuel count) &&& ((1 <<< size)-1)
theorem repeat_bit {p n v f : ℕ} (hp : 0<p) (hv : v<2^p) (hn : p∣n) (hf : n≤2^f)
    {i : ℕ} (hi : i<n) : (repeatTo f v p n).testBit i=v.testBit (i%p) := by
  unfold repeatTo
  by_cases h : n≤p
  · rw [if_pos h,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    simp [hi,Nat.mod_eq_of_lt (hi.trans_le h)]
  · rw [if_neg h,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    simp only [hi,decide_true,Bool.and_true]
    obtain ⟨k,rfl⟩ := hn
    have hcount : (p*k+p-1)/p=k := by
      rw [show p*k+p-1=p*k+(p-1) by omega,Nat.mul_add_div hp,Nat.div_eq_of_lt (by omega : p-1<p)];simp
    rw [hcount,copies_eq hp (Nat.one_lt_two_pow hp.ne') _ _ ((Nat.le_mul_of_pos_left _ hp).trans hf),one_mul]
    clear hf h hcount
    induction k with
    | zero => simp at hi
    | succ k ih =>
      have hs := geom_succ p k
      rw [hs,mul_add,←join_bits (v*geom p k) v (p*k) (geom_product hp hv _),Nat.testBit_or,Nat.testBit_shiftLeft]
      by_cases h' : i<p*k
      · simp [show ¬ p*k ≤ i by omega,ih h']
      · have hl : i%(p) = i-p*k := by
          have h0 : i-p*k<p := by rw [Nat.mul_succ] at hi;omega
          rw [show i=p*k+(i-p*k) by omega,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt h0]
          omega
        have hz := Nat.testBit_lt_two_pow (i:=i) ((geom_product hp hv k).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega : p*k ≤ i)))
        simp [hz,show p*k ≤ i by omega,hl]
theorem repeat_bound (f v w n : ℕ) : repeatTo f v w n <2^n := by
  have h : 0<2^n := by positivity
  unfold repeatTo
  split <;> apply lt_of_le_of_lt Nat.and_le_right <;> simp only [Nat.one_shiftLeft] <;> omega
theorem repeat_eq {f p n v : ℕ} (hp : 0<p) (hv : v<2^(36*p)) (div : p∣n) (hf : 36*n≤2^f) :
    repeatTo f v (36*p) (36*n)=repeated p v n := by
  apply Nat.eq_of_testBit_eq;intro i
  by_cases hi : i<36*n
  · rw [repeat_bit (by omega : 0<36*p) hv (Nat.mul_dvd_mul_left 36 div) hf hi,
      repeated,Nat.testBit_mod_two_pow,tile_bit (by omega : 0<36*p) hv hi.le]
    simp [hi]
  · rw [Nat.testBit_lt_two_pow ((repeat_bound f v (36*p) (36*n)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : 36*n ≤ i))),repeated,Nat.testBit_mod_two_pow]
    simp [hi]
theorem copies_broadcast {f n : ℕ} (hf : n≤2^f) :
    copies 1 36 f n = broadcast n 1 := by
  rw [copies_eq (by decide : 0<36) (by decide : 1<2^36) _ _ hf,one_mul,geom,Nat.geomSum_eq (by decide : 2≤2^36),broadcast,Nat.one_shiftLeft,pow_mul,mul_one]
end OMA.QuadraticChallenger.FiniteRepeat
end

section
open Finset OMA.QuadraticRecord.Binary OMA.QuadraticChallenger.Charts OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.FastCoefficients
theorem or_add {a b : ℕ} (h : ∀ j, a.testBit j=true → b.testBit j=false) : a ||| b = a+b := by
  let n := a+b+1
  let s := bitsBelow a n
  let t := bitsBelow b n
  have hs : powers s=a := by
    rw [show s=bitsBelow a n from rfl,bitsBelow_pack,Nat.mod_eq_of_lt]
    apply lt_of_le_of_lt _ (Nat.lt_two_pow_self (n:=n));dsimp [n];omega
  have ht : powers t=b := by
    rw [show t=bitsBelow b n from rfl,bitsBelow_pack,Nat.mod_eq_of_lt]
    apply lt_of_le_of_lt _ (Nat.lt_two_pow_self (n:=n));dsimp [n];omega
  have hd : Disjoint s t := by
    apply disjoint_left.mpr
    intro j hs ht
    have H := h j (mem_filter.mp hs).2
    exact Bool.noConfusion (H.symm.trans (mem_filter.mp ht).2)
  have huv : powers (s∪t)=powers s ||| powers t := by
    apply Nat.eq_of_testBit_eq;intro j
    simp [powers_bit,Nat.testBit_or]
  rw [←hs,←ht,←huv,powers,sum_union hd];rfl
theorem sparse_digit_join (n a b : ℕ) :
    (sparse n a <<< 1) ||| sparse n b = 2*sparse n a+sparse n b := by
  rw [or_add (b:=sparse n b) ?_,Nat.shiftLeft_eq]
  · ring
  · intro j hj
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,sparse_bit,Bool.and_eq_true] at hj
    rw [sparse_bit]
    have h := of_decide_eq_true hj.2.1
    have h1 := of_decide_eq_true hj.1
    have h0 : j%36≠0 := by omega
    simp [h0]
def sparseDigits (n : ℕ) (m : Masks) :=
  ((broadcast n 1 ^^^ (m.negBit ||| m.zeroBit)) <<< 1) ||| m.zeroBit
theorem sparseDigits_eq (n : ℕ) (m : Masks) :
    sparseDigits n (embed n m) = digits (level n) n m := by
  simp only [sparseDigits,embed,←sparse_ones,←sparse_or,←sparse_xor,sparse_digit_join]
  rfl
theorem rotate_weight {n w : ℕ} (hn : 0<n) (hw : 2*w<radix) (v : Masks) (t : ℕ) :
    let x := sparseDigits n (embed n v)*w
    let skip := 36*(t%n)
    (x >>> skip) ||| ((x &&& ((1 <<< skip)-1)) <<< (36*n-skip)) =
      termNumerator (level n) n t w v := by
  let f := fun j => w*natRead v (j%n)
  have hc (j : ℕ) : f j<radix := by
    apply lt_of_le_of_lt _ hw
    dsimp [f,natRead]
    split <;> first | omega | split <;> omega
  have hf (j : ℕ) : f j=f (j%n) := by simp [f]
  have hx : sparseDigits n (embed n v)*w=word radix f 0 n := by
    rw [sparseDigits_eq,digits_eq (level_ok n),Nat.mul_comm,←word_scale]
  let r := t%n
  have hr : r≤n := (Nat.mod_lt t hn).le
  have he : 36*n-36*r=36*(n-r) := by omega
  have powe (u : ℕ) : radix^u=2^(36*u) := (pow_mul ..).symm
  have hsmall : (word radix f 0 n >>> (36*r))<2^(36*(n-r)) := by
    rw [Nat.shiftRight_eq_div_pow,←powe,←powe,Nat.div_lt_iff_lt_mul (by positivity),
      ←pow_add,Nat.sub_add_cancel hr]
    exact word_lt (by decide) f hc 0 n
  change _ ||| _ = _
  rw [hx,show 36*n-36*(t%n)=36*(n-r) from he,FiniteRepeat.join_bits _ _ _ hsmall,
    Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
    termNumerator_eq (level_ok n) hn]
  change _ = word radix f t n
  rw [rotate (t:=t) (by decide) hn f hf hc]
  simp only [powe]
  dsimp [r]
  ring
end OMA.QuadraticChallenger.FastCoefficients
end

section
open OMA.QuadraticRecord OMA.QuadraticRecord.Binary OMA.QuadraticChallenger.Charts
open OMA.QuadraticChallenger.Packed OMA.QuadraticChallenger.FastCoefficients
namespace OMA.QuadraticChallenger.FastSemantics
def certifiedFactor (n : ℕ) := if n%2=0 then 2 else FastRun.factor n
abbrev FactorsOK := ∀ n, 1<n → n≤4096 → (certifiedFactor n).Prime ∧ certifiedFactor n ∣ n
abbrev ChartsOK := ∀ {p : ℕ}, Odd p → p.Prime → p≤4096 →
  FastRun.chart p=(widePrime 12 p).negBit ∧
    1 <<< (36*((p*(5*p%8)-5)/8)) = (widePrime 12 p).zeroBit
theorem tile_eq (v w f n : ℕ) : FastRun.tile v w f n=FiniteRepeat.copies v w f n := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih => simp only [FastRun.tile,FiniteRepeat.copies,ih]
theorem repeat_eq (v w n : ℕ) : FastRun.repeatTo v w n=FiniteRepeat.repeatTo 19 v w n := by
  simp only [FastRun.repeatTo,FiniteRepeat.repeatTo,tile_eq]
def pair (v : Masks) := (v.negBit,v.zeroBit)
theorem factor_eq (H : FactorsOK) (C : ChartsOK) (k n : ℕ) (ht : n≤4096) (hn : n≤2^k) (ho : Odd n) :
    FastRun.factors n (k+1)=pair (wideFactor 12 certifiedFactor k n) := by
  induction k generalizing n with
  | zero =>
    have h1 : n≤1 := by simpa using hn
    simp only [FastRun.factors,wideFactor,if_pos h1,pair]
  | succ k ih =>
    by_cases small : n≤1
    · simp only [FastRun.factors,wideFactor,if_pos small,pair]
    have fval : FastRun.factor n=certifiedFactor n := by
      simp [certifiedFactor,Nat.odd_iff.mp ho]
    let p := certifiedFactor n
    obtain ⟨hp,hd⟩ := H n (by omega) ht
    have oddp := ho.of_dvd_nat hd
    have oddq := ho.of_dvd_nat (Nat.div_dvd_of_dvd hd)
    have hl := Nat.le_of_dvd ho.pos hd
    obtain ⟨c1,c2⟩ := C oddp hp (hl.trans ht)
    rw [FastRun.factors,wideFactor]
    simp only [if_neg small,fval,beq_iff_eq,decide_eq_true_eq,c1,c2]
    split
    next h => rfl
    next h =>
      have hq : n/certifiedFactor n≤2^k := by
        have he := Nat.mul_div_cancel' hd
        have hp2 := Nat.mul_le_mul_right (n/certifiedFactor n) hp.two_le
        rw [pow_succ] at hn
        omega
      have hqle := Nat.div_le_self n (certifiedFactor n)
      have hr := ih _ (hqle.trans ht) hq oddq
      rw [hr]
      have prim := widePrime_eq (e:=12) oddp
      have sub := wideFactor_eq (e:=12) (f:=certifiedFactor) (fun m hm _ hl => H m hm hl)
        k _ (hqle.trans ht) oddq
      have pp : 0<certifiedFactor n := hp.pos
      have W : 36*n≤2^19 := by omega
      simp only [pair,wideRepeat,Masks.mul,repeat_eq]
      rw [FiniteRepeat.repeat_eq pp (by rw [prim]; exact sparse_lt _ _) hd W,
        FiniteRepeat.repeat_eq oddq.pos (by rw [sub];exact sparse_lt _ _) (Nat.div_dvd_of_dvd hd) W,
        FiniteRepeat.repeat_eq pp (by rw [prim];exact sparse_lt _ _) hd W,
        FiniteRepeat.repeat_eq oddq.pos (by rw [sub];exact sparse_lt _ _) (Nat.div_dvd_of_dvd hd) W]
end OMA.QuadraticChallenger.FastSemantics
end

section
open OMA.QuadraticChallenger.FastSemantics
namespace OMA.QuadraticChallenger.FactorCertificate
def allBlock (v : ℕ → Bool) (j : ℕ) : ℕ → Bool
  | 0 => v j
  | k+1 => allBlock v j k && allBlock v (j+(1 <<< k)) k
theorem allBlock_iff (v : ℕ → Bool) (j h : ℕ) :
    allBlock v j h=true ↔ ∀ i, j ≤ i → i < j+2^h → v i=true := by
  induction h generalizing j with
  | zero =>
    simp only [allBlock,pow_zero]
    constructor
    · intro z i lo hi;simpa only [show i=j by omega] using z
    · intro z;exact z j le_rfl (by omega)
  | succ k ih =>
    rw [allBlock,Bool.and_eq_true,Nat.one_shiftLeft,ih,ih,pow_succ]
    constructor
    · rintro ⟨a,b⟩ i lo hi
      by_cases small : i < j+2^k
      · exact a i lo small
      · exact b i (by omega) (by omega)
    · intro h
      exact ⟨fun i lo hi => h i lo (by omega),fun i lo hi => h i (by omega) (by omega)⟩
def trial (p d : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => if p < d*d then true else (p%d != 0) && trial p (d+1) k
theorem trial_covers (p d k : ℕ) (ok : trial p d k=true) (i : ℕ)
    (low : d ≤ i) (top : i < d+k) (sq : i*i ≤ p) : ¬ i ∣ p := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    have dd := (Nat.mul_le_mul low low).trans sq
    simp only [trial,if_neg (by omega : ¬p < d*d),Bool.and_eq_true,bne_iff_ne] at ok
    by_cases he : d=i
    · subst d;exact fun h => ok.1 (Nat.mod_eq_zero_of_dvd h)
    · exact ih _ ok.2 (by omega) (by omega)
def valid (n : ℕ) : Bool :=
  if n ≤ 1 then true else
    let p := certifiedFactor n
    (2 ≤ p && p ≤ 4096 && n%p==0 && trial p 2 64)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem verified : allBlock valid 0 12=true := by decide +kernel
theorem factors : FactorsOK := by
  intro n lo hi
  by_cases hn : n=4096
  · subst n;decide +kernel
  have H := (allBlock_iff valid 0 12).1 verified n (by omega) (by omega)
  simp only [valid,if_neg (by omega : ¬ n ≤ 1),Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at H
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨H.1.1.1,?_⟩,Nat.dvd_of_mod_eq_zero H.1.2⟩
  intro i low top
  have sq := (Nat.mul_le_mul top top).trans (Nat.sqrt_le _)
  have cap : i < 66 := by
    by_contra! b
    have z := Nat.mul_le_mul b b
    have upper := H.1.1.2
    omega
  exact trial_covers _ 2 64 H.2 i low cap sq
end OMA.QuadraticChallenger.FactorCertificate
end

section
open Finset OMA.QuadraticRecord.Binary OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.CompressedChart
theorem masks_kernels : ∀ i : Fin 12, FastRun.spreadMask (2^i.val)=
    gate (2^i.val) 4096 % 2^(36*4096) := by decide +kernel
theorem cut_encoded (d : ℕ) (s : Finset ℕ) (hs : s⊆range 4096) :
    encoded d s < 2^(36*4096) := by
  apply powers_lt
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have hh := mem_range.mp (hs hi)
  have hp := place_le d i
  exact mem_range.mpr (by omega)
theorem mask_half {a : ℕ} (ha : a<12) (s : Finset ℕ) (hs : s⊆range 4096) :
    ((encoded (2*(2^a)) s ||| (encoded (2*(2^a)) s <<< (35*2^a))) &&&
      FastRun.spreadMask (2^a))=encoded (2^a) s := by
  have hp : 2^a≤4096 := Nat.pow_le_pow_right (by decide) (show a≤12 by omega)
  have H := halfSpread_eq (show 0<2^a by positivity) hp s hs
  have M := masks_kernels ⟨a,ha⟩
  rw [M]
  apply Nat.eq_of_testBit_eq
  intro j
  have h := congrArg (fun x : ℕ => x.testBit j) H
  simp only [halfSpread,Nat.testBit_and] at h
  rw [Nat.testBit_and,Nat.testBit_mod_two_pow]
  by_cases hj : j<36*4096
  · simpa [hj] using h
  · have bound := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_gt hj)
    rw [Nat.testBit_lt_two_pow ((cut_encoded _ s hs).trans_le bound)]
    simp [hj]
theorem spread_encoded (s : Finset ℕ) (hs : s⊆range 4096) (a : ℕ) (ha : a≤12) :
    FastRun.spread (encoded (2^a) s) a=encoded 1 s := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [FastRun.spread,Nat.one_shiftLeft,pow_succ,Nat.mul_comm (2^a),mask_half (by omega) s hs]
    exact ih (by omega)
theorem spread_eq {x p a : ℕ} (hx : x<2^p) (hp : p≤2^a) (ha : a≤12) :
    FastRun.spread x a=sparse p x := by
  let s := bitsBelow x p
  have hs : s⊆range p := filter_subset ..
  have h4096 : 2^a≤4096 := Nat.pow_le_pow_right (by decide) ha
  have low (k : ℕ) (hk : p≤2^k) : encoded (2^k) s=x := by
    unfold encoded
    have he : s.image (place (2^k))=s := by
      conv_rhs => rw [←Finset.image_id' (s:=s)]
      apply image_congr
      intro i hi
      have h := (mem_range.mp (hs hi)).trans_le hk
      simp [place,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    rw [he,bitsBelow_pack,Nat.mod_eq_of_lt hx]
  have h1 := spread_encoded s (hs.trans (range_mono (hp.trans h4096))) a ha
  rw [low a hp] at h1
  have B := spreadStages_eq (L:=2^(level p)) (e:=level p) le_rfl s (hs.trans (range_mono (level_ok p)))
  rw [low _ (level_ok p)] at B
  simpa only [sparse,lanes,Nat.mod_eq_of_lt hx] using h1.trans B.symm
end OMA.QuadraticChallenger.CompressedChart
end

section
open Finset OMA.QuadraticRecord.Binary OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.CompressedChart
theorem zero_eq (p : ℕ) : (p*(5*p%8)-5)/8=zeroIndex p := by
  have hm : 13*p%8=5*p%8 := by omega
  simp only [zeroIndex,squareIndex,shiftJ,Nat.zero_mul,Nat.zero_mod,Nat.zero_div,Nat.zero_add,
    Nat.add_zero,Nat.sub_zero,hm,Nat.mul_comm p]
theorem row_exact {p : ℕ} (ho : Odd p) (hp : p.Prime) (hl : p≤4096) :
    FastRun.chart p=(widePrime 12 p).negBit ∧
      1 <<< (36*((p*(5*p%8)-5)/8))=(widePrime 12 p).zeroBit := by
  by_cases small : p=3 ∨ p=5
  · rcases small with rfl | rfl <;> decide +kernel
  have hh : 7≤p := by
    have := hp.two_le
    have := Nat.odd_iff.mp ho
    omega
  have lt : p<4096 := by have := Nat.odd_iff.mp ho;omega
  have : Fact p.Prime := ⟨hp⟩
  have ht11 : p/2<2^11 := by omega
  have ht12 : p/2<2^12 := by omega
  have a : p.log2+1≤12 := by
    have := (Nat.log2_lt (by omega : p≠0)).mpr (show p<2^12 from lt)
    omega
  have pos : sourceFast 11 p % (2^p-1)=smartPositive 12 p := by
    rw [smartPositive_eq ho ht12,positiveChart,if_pos hh,sourceFast_eq ho hh ht11,sourceFast_eq ho hh ht12]
  have h1 : 1<2^p := Nat.one_lt_two_pow hp.ne_zero
  have hx : sourceFast 11 p%(2^p-1)<2^p := (Nat.mod_lt _ (by omega)).trans (by omega)
  have hs : FastRun.spread (sourceFast 11 p%(2^p-1)) (p.log2+1)=sparse p (smartPositive 12 p) := by
    rw [spread_eq hx (Nat.lt_log2_self.le) a,pos]
  refine ⟨?_,by simp only [widePrime,zero_eq]⟩
  rw [FastRun.chart]
  simp only [beq_iff_eq,if_neg (by omega : p≠3),if_neg (by omega : p≠5),
    Nat.one_shiftLeft]
  change (FastRun.tile 1 36 19 p ^^^
    (FastRun.spread (sourceFast 11 p%(2^p-1)) (p.log2+1) ||| 2^(36*((p*(5*p%8)-5)/8))))=_
  rw [FastSemantics.tile_eq,FiniteRepeat.copies_broadcast (by omega),hs,zero_eq]
  simp only [widePrime,Nat.one_shiftLeft]
end OMA.QuadraticChallenger.CompressedChart
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750
namespace OMA.QuadraticChallenger.PositiveThird
theorem odd_sum {A : Type*} [AddCommMonoid A] (f : ℕ → A) (M : ℕ) :
    (∑ n ∈ (Ico 1 (2*M)).filter Odd, f n) = ∑ i ∈ range M, f (2*i+1) := by
  have hs : (Ico 1 (2*M)).filter Odd = (range M).image (fun i => 2*i+1) := by
    ext n
    constructor
    · intro h
      obtain ⟨hb,⟨i,hi⟩⟩ := mem_filter.mp h
      have hN := (mem_Ico.mp hb).2
      exact mem_image.mpr ⟨i,mem_range.mpr (by omega),hi.symm⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have hL := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,⟨i,rfl⟩⟩
  rw [hs,sum_image (fun _ _ _ _ eqv => by omega)]
end OMA.QuadraticChallenger.PositiveThird
end

section
open Finset OMA.QuadraticRecord OMA.QuadraticRecord.Binary
open OMA.QuadraticChallenger.Charts OMA.QuadraticChallenger.Packed OMA.QuadraticChallenger.FastSemantics
namespace OMA.QuadraticChallenger.PositiveThird
def model (n : ℕ) := smartComposite 12 certifiedFactor 12 n
end OMA.QuadraticChallenger.PositiveThird
end

section
open Finset
namespace OMA.QuadraticChallenger.RamifiedThree
variable {I : Type*} [Fintype I]
def form (K : I → I → ℝ) (u v : I → ℝ) := ∑ i, u i * ∑ j, K i j*v j
def sqNorm (v : I → ℝ) := ∑ i, (v i)^2
theorem form_bound {D : ℝ} (hD : 0≤D) {K : I → I → ℝ} (hb : normBound K D) (u : I → ℝ) :
    |form K u u| ≤ Real.sqrt D*sqNorm u := by
  have hn : 0 ≤ sqNorm u := by unfold sqNorm;positivity
  have h := sum_mul_sq_le_sq_mul_sq univ u (fun i => ∑ j,K i j*u j)
  have hc : (form K u u)^2 ≤ sqNorm u*(D*sqNorm u) := h.trans (mul_le_mul_of_nonneg_left (hb u) hn)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hn)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt hD];nlinarith only [hc]
end OMA.QuadraticChallenger.RamifiedThree
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750
namespace OMA.QuadraticChallenger.SquareClass
theorem third_symbol (j : ℕ) :
    symbol (6*j+1) 3 = -1 ∧ symbol (6*j+5) 3 = 0 := by
  have S (i : ℕ) := odd_symbol_residue (t:=i) (n:=3) (m:=3) (by decide) dvd_rfl
  have h0 : (3*j)%3=0 := by omega
  have h2 : (3*j+2)%3=2 := by omega
  rw [show 6*j+1=2*(3*j)+1 by omega,show 6*j+5=2*(3*j+2)+1 by omega,S (3*j),S (3*j+2),h0,h2]
  rw [odd_symbol _ _ (by decide),odd_symbol _ _ (by decide)]
  norm_num
end OMA.QuadraticChallenger.SquareClass
end

section
open Finset OMA.QuadraticRecord OMA.QuadraticRecord.Binary
open OMA.QuadraticChallenger.Charts OMA.QuadraticChallenger.FastSemantics
namespace OMA.QuadraticChallenger.RamifiedRows
theorem ceil_le {p n : ℕ} (hp : 0<p) (hn : 0<n) : (n+p-1)/p ≤ n := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  rw [Nat.succ_mul]
  have := Nat.le_mul_of_pos_right n hp
  omega
theorem repeat_exact {p n v : ℕ} (hp : 0<p) (hv : v<2^(36*p)) (hd : p∣n) (hn : 36*n≤2^20) :
    SmoothRun.repeatTo v (36*p) (36*n)=repeated p v n := by
  apply Eq.trans _ (FiniteRepeat.repeat_eq hp hv hd hn)
  unfold SmoothRun.repeatTo FiniteRepeat.repeatTo
  split
  · rfl
  · have hw : 0<36*p := by omega
    have hlen : (36*n+36*p-1)/(36*p) ≤ 2^20 := (ceil_le hw (by omega)).trans hn
    dsimp only
    rw [tile_eq,FiniteRepeat.copies_eq hw hv _ _ hlen,FiniteRepeat.copies_eq hw (Nat.one_lt_two_pow hw.ne') _ _ hlen,one_mul]
def small := PositiveThird.model
def joined (n p : ℕ) := (extendRow p (small p) n).mul (extendRow (n/p) (small (n/p)) n)
def row (n : ℕ) := if n≤4096 then small n else joined n (SmoothRun.divisor n)
def wide (n : ℕ) := if n≤4096 then FastRun.factors n 13 else SmoothRun.components n (SmoothRun.divisor n)
theorem small_eq {n : ℕ} (ho : Odd n) (hn : n≤4096) :
    FastRun.factors n 13=pair (embed n (small n)) := by
  have h := factor_eq FactorCertificate.factors CompressedChart.row_exact 12 n hn hn ho
  rwa [wideFactor_eq (fun m hm _ hl => FactorCertificate.factors m hm hl) _ _ hn ho] at h
theorem small_read {n : ℕ} (ho : Odd n) (hn : n≤4096) (j : ℕ) :
    ((small n).read (j%n):ℝ)=symbol (2*j+1) n := by
  have h := compositeRow_read 12 4096 certifiedFactor FactorCertificate.factors (by decide)
    (fuel:=12) ho hn hn j
  rwa [←smartComposite_eq (e:=12) FactorCertificate.factors 12 n hn ho] at h
theorem large_parts {n : ℕ} (hl : ¬n≤4096) (he : SmoothRun.eligible n=true) :
    let p := SmoothRun.divisor n
    0<p ∧ p∣n ∧ n/p≤4096 ∧ p≤4096 := by
  simp only [SmoothRun.eligible,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,hl,false_or] at he
  exact ⟨he.1.1.1.1,Nat.dvd_of_mod_eq_zero he.1.1.2,he.1.2,he.2⟩
theorem wide_eq {n : ℕ} (hn : n≤16384) (ho : Odd n) (he : SmoothRun.eligible n=true) :
    wide n=pair (embed n (row n)) := by
  unfold wide row
  split
  · exact small_eq ho (by assumption)
  · rename_i hl
    let p := SmoothRun.divisor n
    obtain ⟨hp,hd,hq,hlp⟩ := large_parts hl he
    change p∣n at hd
    have div := Nat.div_dvd_of_dvd hd
    have op := ho.of_dvd_nat hd
    have oq := ho.of_dvd_nat div
    have hcap : 36*n≤2^20 := by omega
    change SmoothRun.components n p=pair (embed n (joined n p))
    dsimp only [SmoothRun.components,joined]
    rw [small_eq op hlp,small_eq oq hq,embed_mul,embed_extend op.pos,embed_extend oq.pos]
    dsimp only [pair,embed,wideRepeat,Masks.mul]
    simp only [repeat_exact op.pos (sparse_lt _ _) hd hcap,repeat_exact oq.pos (sparse_lt _ _) div hcap]
theorem row_read {n : ℕ} (ho : Odd n) (he : SmoothRun.eligible n=true) (j : ℕ) :
    ((row n).read (j%n):ℝ)=symbol (2*j+1) n := by
  unfold row
  split
  · exact small_read ho (by assumption) j
  · rename_i hl
    let p := SmoothRun.divisor n
    obtain ⟨hp,hd,hq,hlp⟩ := large_parts hl he
    change p∣n at hd
    have div := Nat.div_dvd_of_dvd hd
    have op := ho.of_dvd_nat hd
    have oq := ho.of_dvd_nat div
    change ((joined n p).read (j%n):ℝ)=_
    rw [joined,Masks.mul_read,Int.cast_mul,extend_read op.pos (Nat.mod_lt j ho.pos).le,
      extend_read oq.pos (Nat.mod_lt j ho.pos).le,Nat.mod_mod_of_dvd _ hd,Nat.mod_mod_of_dvd _ div,
      small_read op hlp,small_read oq hq,←symbol_mul,Nat.mul_div_cancel' hd]
end OMA.QuadraticChallenger.RamifiedRows
end

section
open Finset Filter Topology OMA.QuadraticRecord
namespace OMA.QuadraticChallenger.Alternating
def osc (i : ℕ) : ℝ := if i%2=0 then 1 else -1
noncomputable def term (k i : ℕ) : ℝ := -osc (i+1)*symbol k (i+1)
theorem osc_add (a b : ℕ) : osc (a+b)=osc a*osc b := by
  unfold osc;rw [Nat.add_mod];split_ifs <;> norm_num <;> omega
theorem osc_sq (n : ℕ) : (osc n)^2=1 := by unfold osc;split <;> norm_num
theorem osc_shift {q : ℕ} (hq : Odd q) (i : ℕ) : osc (q+i)= -osc i := by
  rw [osc_add,show osc q= -1 by unfold osc;rw [if_neg (by have := Nat.odd_iff.mp hq;omega)]]
  ring
theorem pref_twist (a : ℕ → ℝ) (c : ℝ) (h : ∀ j, a (2*j+1)=c*a j) (n : ℕ) :
    pref (fun i => -osc (i+1)*a i) n=pref a n-2*c*pref a (n/2) := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    rw [pref_succ,ih,pref_succ a n]
    by_cases hn : n%2=0
    · rw [show (n+1)/2=n/2 by omega,show osc (n+1)= -1 by simp [osc,show (n+1)%2≠0 by omega]]
      ring
    · have v := h (n/2)
      rw [show 2*(n/2)+1=n by omega] at v
      rw [show (n+1)/2=n/2+1 by omega,pref_succ,show osc (n+1)=1 by simp [osc,show (n+1)%2=0 by omega]]
      linarith
theorem base_char (k : ℕ) (hk : Odd k) (j : ℕ) :
    symbol k (2*j+1+1)= -1*symbol k (j+1) := by
  rw [show 2*j+1+1=2*(j+1) by omega,symbol_mul,symbol_two k hk]
theorem harmonic_twist (k : ℕ) (hk : Odd k) (n : ℕ) :
    harmonic (term k) n=harmonic (fun i => symbol k (i+1)) n+harmonic (fun i => symbol k (i+1)) (n/2) := by
  let a := fun i : ℕ => symbol k (i+1)/((i:ℝ)+1)
  have hc (j : ℕ) : a (2*j+1)=(-1/2)*a j := by
    dsimp [a];rw [base_char k hk];push_cast;ring_nf
    field_simp
  have h := pref_twist a (-1/2) hc n
  change pref (fun i => (-osc (i+1)*symbol k (i+1))/((i:ℝ)+1)) n = pref a n + pref a (n/2)
  simp_rw [mul_div_assoc]
  change pref (fun i => -osc (i+1)*a i) n=_
  rw [h];ring
theorem harmonic_limit (k : ℕ) (hk : Odd k) :
    Tendsto (harmonic (term k)) atTop (𝓝 (2*Lval k)) := by
  have eq : harmonic (fun i => symbol k (i+1)) = partialSum (weight k) := by
    funext n
    rw [partialSum_shift]
    simp only [harmonic,pref,weight]
    apply Finset.sum_congr rfl
    intro j _
    change symbol k (j+1)/((j:ℝ)+1) = symbol k (j+1)/((j+1:ℕ):ℝ)
    norm_cast
  have h := eq ▸ Lval_tends k hk
  have hb : Tendsto (fun n : ℕ => n/2) atTop atTop := tendsto_atTop.2 fun a => eventually_atTop.2 ⟨2*a,fun _ v => by omega⟩
  rw [two_mul]
  simpa only [Function.comp_def,←harmonic_twist k hk] using h.add (h.comp hb)
theorem pref_bound (k : ℕ) (hk : Odd k) (n : ℕ) : |A (term k) n| ≤ 6*(discr k:ℝ) := by
  have hs (i : ℕ) : |pref (fun j => symbol k (j+1)) i|≤2*(discr k:ℝ) := by
    simpa only [Nat.one_add] using shifted_bound (prefix_symbol_bound k hk) 1 i
  change |pref (fun j => -osc (j+1)*symbol k (j+1)) n| ≤ _
  rw [pref_twist _ (-1) (base_char k hk)]
  have h := abs_add_le (pref (fun j =>symbol k (j+1)) n) (2*pref (fun j => symbol k (j+1)) (n/2))
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  calc
    _ = |pref (fun j =>symbol k (j+1)) n+2*pref (fun j => symbol k (j+1)) (n/2)| := by congr 1;ring
    _ ≤ _ := by linarith [hs n,hs (n/2)]
end OMA.QuadraticChallenger.Alternating
end

section
open Finset OMA.QuadraticRecord
namespace OMA.QuadraticChallenger.Alternating
open RamifiedThree
variable {q : ℕ} [NeZero q]
theorem at_most_period {n : ℕ} (hn : n≤q) (g : ZMod q → ℝ) :
    (∑ i ∈ range n,osc i*g (i:ZMod q))=∑ x,mask q n x*(osc x.val*g x) := by
  rw [masked_sum _ hn];apply sum_congr rfl;intro i hi
  rw [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hn)]
theorem cross_period (hq : Odd q) (n : ℕ) (g : ZMod q → ℝ) :
    (∑ i ∈ range n,osc (q+i)*g ((q+i:ℕ):ZMod q))= -(∑ i ∈ range n,osc i*g (i:ZMod q)) := by
  simp only [osc_shift hq,Nat.cast_add,ZMod.natCast_self,zero_add,neg_mul,sum_neg_distrib]
theorem pair_zero (hq : Odd q) (g : ZMod q → ℝ) :
    ∑ i ∈ range (2*q),osc i*g (i:ZMod q)=0 := by
  rw [two_mul,sum_range_add,cross_period hq];ring
theorem truncate (hq : Odd q) (n : ℕ) : ∃ w : ZMod q → ℝ, sqNorm w≤n ∧
    ∀ g : ZMod q → ℝ, (∑ i ∈ range n,osc i*g (i:ZMod q))=∑ x,w x*g x := by
  have hqpos := NeZero.pos q
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases first : n≤q
    · let w := fun x : ZMod q => mask q n x*osc x.val
      refine ⟨w,?_,?_⟩
      · have h (x : ZMod q) : (w x)^2=mask q n x*1 := by
          dsimp [w];rw [mul_pow,osc_sq];unfold mask;split <;> norm_num
        change (∑ i, (w i)^2) ≤ _
        rw [sum_congr rfl (fun i _ => h i),masked_sum (fun _ => (1:ℝ)) first];simp
      · intro g;rw [at_most_period first];apply sum_congr rfl;intro i _;simp [w,mul_assoc]
    by_cases second : n≤2*q
    · let w := fun x : ZMod q => (1-mask q (n-q) x)*osc x.val
      refine ⟨w,?_,?_⟩
      · have h (x : ZMod q) : (w x)^2≤1 := by
          dsimp [w];rw [mul_pow,osc_sq];unfold mask;split <;> norm_num
        have le := sum_le_sum (s:=univ) (fun x _ => h x)
        simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at le
        exact le.trans (by exact_mod_cast (by omega : q≤n))
      · intro g
        rw [show n=q+(n-q) by omega,sum_range_add,cross_period hq,at_most_period (le_refl q),
          at_most_period (by omega : n-q≤q),← sub_eq_add_neg,← sum_sub_distrib]
        apply sum_congr rfl;intro x _
        have h : mask q q x=1 := by simp [mask,x.val_lt]
        simp only [h,one_mul,w];ring
    · obtain ⟨w,hsize,H⟩ := ih (n-2*q) (by omega)
      refine ⟨w,hsize.trans (by exact_mod_cast Nat.sub_le n (2*q)),?_⟩
      intro g
      calc
        (∑ i ∈ range n,osc i*g (i:ZMod q)) = ∑ i ∈ range (2*q+(n-2*q)),osc i*g (i:ZMod q) := by rw [show 2*q+(n-2*q)=n by omega]
        _ = _ := by
          rw [sum_range_add,pair_zero hq,zero_add,←H g]
          apply sum_congr rfl;intro i _
          rw [osc_add,show osc (2*q)=1 by simp [osc],one_mul]
          push_cast
          simp
end OMA.QuadraticChallenger.Alternating
end

section
open Finset OMA.QuadraticRecord
namespace OMA.QuadraticChallenger.Alternating
open RamifiedThree
variable {q : ℕ} [NeZero q]
def tbox (f : ZMod q → ℝ) (n : ℕ) :=
  ∑ i ∈ range n,osc i*(∑ j ∈ range n,osc j*f ((i:ZMod q)-j))
theorem tbox_bound {D : ℕ} (hq : Odd q) (f : ZMod q → ℝ) (h : normBound (fun i j => f (i-j)) (D:ℝ)) (n : ℕ) :
    |tbox f n| ≤ Real.sqrt D*(n:ℝ) := by
  obtain ⟨w,hn,H⟩ := truncate hq n
  have inn (i : ZMod q) := H (fun j => f (i-j))
  have out := H (fun i => ∑ j,w j*f (i-j))
  have eq : tbox f n=form (fun i j => f (i-j)) w w := by
    unfold tbox
    simp_rw [inn]
    rw [out];unfold form
    simp only [mul_comm (w _) (f _)]
  rw [eq]
  exact (form_bound (by positivity) h w).trans (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _))
theorem osc_diff {j n : ℕ} (hj : j≤n) : osc n*osc j=osc (n-j) := by
  calc
    _ = osc ((n-j)+j)*osc j := by rw [Nat.sub_add_cancel hj]
    _ = osc (n-j) := by rw [osc_add,mul_assoc,←sq,osc_sq,mul_one]
theorem tbox_step (f : ZMod q → ℝ) (h0 : f 0=0) (he : ∀ x,f (-x)=f x) (n : ℕ) :
    tbox f (n+1)=tbox f n-2*A (fun i => -osc (i+1)*f ((i+1:ℕ):ZMod q)) n := by
  have hi : ∑ j ∈ range n, osc n*(osc j*f ((n:ZMod q)-j))=
      -A (fun i => -osc (i+1)*f ((i+1:ℕ):ZMod q)) n := by
    unfold A pref
    rw [←sum_neg_distrib,←sum_range_reflect (fun i : ℕ => -(-osc (i+1)*f ((i+1:ℕ):ZMod q))) n]
    apply sum_congr rfl;intro j hj
    have hjn := mem_range.mp hj
    rw [←mul_assoc,osc_diff (by omega),show n-1-j+1=n-j by omega,Nat.cast_sub (by omega : j≤n),neg_mul,neg_neg]
  have rev : ∑ i ∈ range n,osc i*(osc n*f ((i:ZMod q)-n))=
      ∑ j ∈ range n,osc n*(osc j*f ((n:ZMod q)-j)) := by
    apply sum_congr rfl;intro i _
    rw [←neg_sub (n:ZMod q) i,he,mul_left_comm]
  simp only [tbox,sum_range_succ,mul_add,sum_add_distrib,sub_self,h0,mul_zero,add_zero]
  rw [mul_sum,rev,hi];ring
theorem tbox_T (f : ZMod q → ℝ) (h0 : f 0=0) (he : ∀ x,f (-x)=f x) (n : ℕ) :
    tbox f (n+1)= -2*T (fun i => -osc (i+1)*f ((i+1:ℕ):ZMod q)) n := by
  induction n with
  | zero => simp [tbox,T,pref,h0]
  | succ n ih =>
    rw [tbox_step f h0 he,ih]
    simp only [T,pref_succ];ring
end OMA.QuadraticChallenger.Alternating
end

section
open Finset OMA.QuadraticRecord
namespace OMA.QuadraticChallenger.Alternating
theorem triangle (k : ℕ) (hk : Odd k) (n : ℕ) :
    |T (term k) n| ≤ Real.sqrt (discr k)*((n:ℝ)+1)/2 := by
  let D := discr k
  have hD : 1 < D := by have := hk.pos; dsimp [D,discr]; omega
  have hodd : Odd D := ⟨2*k,by dsimp [D,discr]; omega⟩
  obtain ⟨q,hq,hd,⟨M⟩⟩ := model_all D hodd
  let _ : NeZero q := hq
  have f_nat (j : ℕ) : M.f (j:ZMod q) = symbol k j := by
    change M.f (j:ZMod q) = (jacobiSym (j:ℤ) D:ℝ)
    simpa only [Int.cast_natCast] using M.agree (j:ℤ)
  have h0 : M.f 0=0 := by
    have h := M.agree 0
    simpa only [Int.cast_zero,jacobiSym.zero_left hD] using h
  have h4 : (D : ZMod 4)=1 := by simp [D,discr,show (4:ZMod 4)=0 by decide]
  have he (x : ZMod q) : M.f (-x)=M.f x := by
    have h := M.agree (-(x.val:ℤ))
    rw [jacobiSym.neg _ hodd,h4,map_one,one_mul] at h
    simpa only [Int.cast_neg,Int.cast_natCast,ZMod.natCast_zmod_val] using h.trans (M.agree (x.val:ℤ)).symm
  have hb := tbox_bound (D:=D) (hodd.of_dvd_nat hd) M.f M.energy (n+1)
  rw [tbox_T M.f h0 he] at hb
  simp_rw [f_nat] at hb
  change |-2*T (term k) n| ≤ Real.sqrt D*((n+1:ℕ):ℝ) at hb
  rw [abs_mul,show |(-2:ℝ)|=2 by norm_num] at hb
  push_cast at hb
  change |T (term k) n| ≤ Real.sqrt D*((n:ℝ)+1)/2
  linarith
noncomputable def roundedTwist (k S N : ℕ) : ℝ :=
  ∑ i ∈ range N, term k i*((floorWeight S N (i+1):ℕ):ℝ)/S
theorem rounded_bound (k : ℕ) (hk : Odd k) {N S : ℕ} (hN : 0<N) (hS : 0<S) :
    |2*Lval k - roundedTwist k S N| ≤ radius (Real.sqrt (discr k)) N + (N:ℝ)/S := by
  let a := fun i : ℕ => term k i
  let r := fun i : ℕ => rieszWeight N (i+1)
  let b := fun i : ℕ => (floorWeight S N (i+1):ℝ)/S
  have diff (i : ℕ) (hi : i ∈ range N) : |a i*r i-a i*b i| ≤ 1/(S:ℝ) := by
    have hr := floorWeight_spec hS (Nat.zero_lt_succ i) (mem_range.mp hi)
    rw [←mul_sub,abs_mul, abs_of_nonneg (show 0 ≤ r i-b i from hr.1)]
    have ha : |a i| ≤ 1 := by
      change |-osc (i+1)*symbol k (i+1)|≤1
      rw [abs_mul,abs_neg,show |osc (i+1)|=1 by unfold osc;split <;> norm_num,one_mul]
      rcases jacobiSym.trichotomy ((i:ℤ)+1) (discr k) with h|h|h <;> simp [symbol,h]
    exact (mul_le_mul_of_nonneg_right ha hr.1).trans (by simpa using hr.2)
  have err : |(∑ i ∈ range N, a i*r i) - ∑ i ∈ range N, a i*b i| ≤ (N:ℝ)/S := by
    rw [←sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((sum_le_sum diff).trans_eq ?_)
    simp [div_eq_mul_inv]
  calc
    _ = |2*Lval k-∑ i ∈ range N, a i*b i| := by simp [roundedTwist,a,b,mul_div_assoc]
    _ ≤ |2*Lval k-∑ i ∈ range N, a i*r i| + |(∑ i ∈ range N, a i*r i)-∑ i ∈ range N, a i*b i| :=
      abs_sub_le _ _ _
    _ ≤ _ := add_le_add (by rw [←smooth_weighted _ hN];exact smooth_bounds _ (triangle k hk) (smooth_tends _ (harmonic_limit k hk) (pref_bound k hk) (triangle k hk)) hN) err
theorem lower {k G N S : ℕ} (hk : Odd k) (hN : 0<N) (hS : 0<S) (hG : discr k≤G^2) :
    (roundedTwist k S N-(G:ℝ)/N-(N:ℝ)/S)/2 ≤ Lval k := by
  have h := (abs_le.mp (rounded_bound k hk hN hS)).1
  have g := radius_le_div hN hG
  linarith
end OMA.QuadraticChallenger.Alternating
end

section
open Finset OMA.QuadraticRecord
namespace OMA.QuadraticChallenger.Alternating
def oddWeight (S N e n : ℕ) := floorWeight S N n+altWeight S N e (2*n)
theorem twisted_contraction (k S M e : ℕ) (hk : Odd k) (hM : 0<M) (he : 2*M≤2^e) :
    (∑ n ∈ range (2*M), -osc n*symbol k n*(floorWeight S (2*M) n:ℝ)) =
      ∑ j ∈ range M,symbol k (2*j+1)*(oddWeight S (2*M) e (2*j+1):ℝ) := by
  let f := fun n : ℕ => symbol k n*(floorWeight S (2*M) n:ℝ)
  have iden : (∑ n ∈ range (2*M), -osc n*symbol k n*(floorWeight S (2*M) n:ℝ)) =
      2*(∑ j ∈ range M,f (2*j+1))-(∑ n ∈ range (2*M),f n) := by
    rw [sum_pair_rows (fun n => -osc n*symbol k n*(floorWeight S (2*M) n:ℝ)),sum_pair_rows f]
    have hev (j : ℕ) : osc (2*j)=1 := by simp [osc]
    have hod (j : ℕ) : osc (2*j+1)= -1 := by simp [osc]
    simp only [hev,hod,neg_one_mul,neg_neg,one_mul,neg_mul,sum_neg_distrib,f]
    ring
  rw [iden,show (∑ n ∈ range (2*M),f n)=_ from odd_contraction k S M e hk hM he,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro j _
  have row := altWeight_pair (S:=S) (by omega : 0<2*M) he (2*j+1)
  have h : (altWeight S (2*M) e (2*j+1):ℝ)+(altWeight S (2*M) e (2*(2*j+1)):ℝ)=floorWeight S (2*M) (2*j+1) := by exact_mod_cast row
  dsimp only [f,oddWeight];push_cast;linear_combination -(symbol k (2*j+1))*h
noncomputable def score (k S e : ℕ) : ℤ :=
  tabSum (fun i => jacobiSym (2*i+1:ℤ) (discr k)*(oddWeight S (2*2^e) (e+1) (2*i+1):ℤ)) 0 e
theorem score_spec (k S e : ℕ) (hk : Odd k) : (score k S e:ℝ)/S=roundedTwist k S (2*2^e) := by
  set M : ℕ := 2^e
  let N := 2*M
  let f := fun n : ℕ => -osc n*symbol k n*(floorWeight S N n:ℝ)
  have h0 : f 0=0 := by simp [f,floorWeight]
  have hN : f N=0 := by simp [f,floorWeight]
  have shift : (∑ i ∈ range N, f (i+1)) = ∑ i ∈ range N, f i := by
    have hh := sum_range_succ' f N;rw [sum_range_succ,h0,hN] at hh;simpa using hh.symm
  have he : 2*M≤2^(e+1) := by simp [M,pow_succ,Nat.mul_comm]
  simp only [roundedTwist,term,←sum_div]
  rw [show (∑ i ∈ range N,-osc (i+1)*symbol k (i+1)*(floorWeight S N (i+1):ℝ))= _ from shift,
    show (∑ i ∈ range N,f i)=_ from twisted_contraction k S M (e+1) hk (by dsimp [M];positivity) he]
  unfold score
  rw [tabSum_spec,Int.cast_sum]
  apply congrArg (fun z : ℝ => z/S)
  apply sum_congr rfl;intro i _
  simp [symbol,M]
end OMA.QuadraticChallenger.Alternating
end

section
open OMA.QuadraticRecord
namespace OMA.QuadraticChallenger.Unified
def rotated (n t : ℕ) :=
  let (a,b) := RamifiedRows.wide n
  let ones := FastRun.tile 1 36 19 n
  let raw := (((ones ^^^ (a ||| b)) <<< 1) ||| b)
  let skip := 36*(t%n)
  (raw >>> skip) ||| ((raw &&& ((1 <<< skip)-1)) <<< (36*n-skip))
end OMA.QuadraticChallenger.Unified
end

section
open Finset OMA.QuadraticRecord.Binary
open OMA.QuadraticChallenger.Charts OMA.QuadraticChallenger.Packed OMA.QuadraticChallenger.FastSemantics
namespace OMA.QuadraticChallenger.RamifiedRows
theorem word_periods {n : ℕ} (f : ℕ → ℕ) (hf : ∀ j,f j=f (j%n)) (t c : ℕ) :
    word radix f t (n*c)=word radix f t n * FiniteRepeat.geom (36*n) c := by
  induction c with
  | zero => simp [word,FiniteRepeat.geom]
  | succ c ih =>
    rw [Nat.mul_succ,word_append,ih,FiniteRepeat.geom_succ]
    have hstart := word_start (b:=radix) f hf (t+n*c) n
    rw [Nat.add_mul_mod_self_left,←word_start (b:=radix) f hf t n] at hstart
    rw [hstart]
    simp only [radix,pow_mul];ring
theorem crop {n : ℕ} (hn : 0<n) (f : ℕ → ℕ) (hf : ∀ j,f j=f (j%n)) (hb : ∀ j,f j<radix)
    (t len : ℕ) (hl : len≤2^19) :
    let v := word radix f t n
    let full := if len≤n then v else FastRun.tile v (36*n) 19 ((len+n-1)/n)
    full &&& ((1 <<< (36*len))-1) = word radix f t len := by
  dsimp only
  have trunc (m : ℕ) (hm : len ≤ m) :
      word radix f t m &&& ((1 <<< (36*len))-1)=word radix f t len := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,pow_mul]
    exact word_rem (by decide) f hb
  split
  · exact trunc n (by assumption)
  · rename_i hnle
    let c := (len+n-1)/n
    have hv : word radix f t n<2^(36*n) := by simpa [radix,pow_mul] using word_lt (b:=radix) (by decide) f hb t n
    have hfill : len ≤ n*c := by
      have hq := Nat.mod_add_div (len+n-1) n
      have hr := Nat.mod_lt (len+n-1) hn
      dsimp [c];omega
    rw [tile_eq,FiniteRepeat.copies_eq (by omega : 0<36*n) hv 19 c ((ceil_le hn (by omega)).trans hl),
      ←word_periods f hf t c]
    exact trunc _ hfill
end OMA.QuadraticChallenger.RamifiedRows
end

section
open Finset OMA.QuadraticRecord.Binary OMA.QuadraticChallenger.Charts OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.RamifiedRows
theorem word_zero (t len : ℕ) : word radix (fun _ => 0) t len=0 := by
  induction len with
  | zero => rfl
  | succ len ih => simp [word,ih]
end OMA.QuadraticChallenger.RamifiedRows
end

section
open Finset OMA.QuadraticRecord OMA.QuadraticRecord.Binary
open OMA.QuadraticChallenger.Charts OMA.QuadraticChallenger.Packed
open OMA.QuadraticChallenger.FastSemantics
namespace OMA.QuadraticChallenger.Unified
noncomputable def character (u n : ℕ) := jacobiSym (n:ℤ) (discr (2*u+1))
theorem rotation {n : ℕ} (hn : n≤16384) (ho : Odd n) (he : SmoothRun.eligible n=true) (t : ℕ) :
    rotated n t=word radix (fun i => natRead (RamifiedRows.row n) (i%n)) t n := by
  have h := FastCoefficients.rotate_weight (n:=n) (w:=1) ho.pos (by decide) (RamifiedRows.row n) t
  rw [termNumerator_eq (level_ok _) ho.pos] at h
  simp only [Nat.mul_one,Nat.one_mul] at h
  rw [rotated,RamifiedRows.wide_eq hn ho he]
  have tiled := (tile_eq 1 36 19 n).trans (FiniteRepeat.copies_broadcast (by omega : n≤2^19))
  simp only [pair,embed,tiled]
  exact h
end OMA.QuadraticChallenger.Unified
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750
namespace OMA.QuadraticChallenger.NegativeThird
open Alternating
theorem floor_three (S N n : ℕ) : 3*floorWeight S N (3*n)≤floorWeight S N n := by
  by_cases h : n=0 ∨ N=0
  · rcases h with rfl|rfl <;> simp [floorWeight]
  let d := n*N*(N+1)
  let a := S*(N-n)*(N+1-n)
  let b := S*(N-3*n)*(N+1-3*n)
  have hd : 0<d := by
    have hn : 0<n := by omega
    have hN : 0<N := by omega
    dsimp [d];positivity
  have hba : b≤a := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  change 3*(b/(3*n*N*(N+1)))≤ a/d
  rw [show 3*n*N*(N+1)=3*d by dsimp [d];ring]
  apply (Nat.le_div_iff_mul_le hd).mpr
  have H := (Nat.div_mul_le_self b (3*d)).trans hba
  simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using H
theorem wt_three (S N e n : ℕ) : oddWeight S N e (3*n)≤oddWeight S N e n := by
  by_cases h : n=0 ∨ N=0
  · rcases h with rfl|rfl
    · rfl
    · simp [oddWeight,floorWeight,altWeight_vanish S 0 e _ (Nat.zero_le _)]
  have hy := (altWeight_le S N e (2*(3*n))).trans
    (floorWeight_mono (S:=S) (by omega : 0<3*n) (by omega : 3*n≤2*(3*n)) (by omega : 0<N))
  have hz := floor_three S N n
  unfold oddWeight
  omega
def fold (S N e n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => if n<N then oddWeight S N e n-fold S N e (3*n) d else 0
theorem fold_le (S N e n d : ℕ) : fold S N e n d≤oddWeight S N e n := by
  cases d <;> simp only [fold]; omega
  split <;> omega
theorem fold_eq (S N e n d : ℕ) : (fold S N e n d:ℤ)=
    Stride.weight N 3 (-1) (fun m => (oddWeight S N e m:ℤ)) d n := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    by_cases hn : n<N
    · rw [fold,if_pos hn,Int.natCast_sub ((fold_le S N e (3*n) d).trans (wt_three S N e n)),ih,
        Stride.weight,if_pos hn];ring
    · simp [fold,Stride.weight,hn]
def k (j : ℕ) := 6*j+1
noncomputable def x (j n : ℕ) := jacobiSym (n:ℤ) (discr (k j))
def w (S e i : ℕ) := if (2*i+1)%3=0 then 0 else fold S (2*2^e) (e+1) (2*i+1) (e+1)
theorem contracted (S e j : ℕ) : score (k j) S e =
    ∑ i ∈ range (2^e),x j (2*i+1)*(w S e i:ℤ) := by
  have hc (d : ℕ) : x j (3*d)= -1*x j d := by
    have h := (SquareClass.third_symbol j).1
    change (x j 3:ℝ)= -1 at h
    have two : x j 3= -1 := by exact_mod_cast h
    rw [show x j (3*d)=x j 3*x j d by simp [x,jacobiSym.mul_left],two]
  have he : 2*2^e≤3^(e+1) := by
    have h := Nat.pow_le_pow_left (by decide : 2≤3) e
    rw [pow_succ];omega
  have h := Stride.contraction (N:=2*2^e) (q:=3) (e:=e+1) (by decide) he Odd
    (fun d => Nat.odd_mul.trans (and_iff_right (by decide : Odd 3))) (x j)
    (fun n => (oddWeight S (2*2^e) (e+1) n:ℤ)) (-1) hc
  conv_rhs at h => rw [sum_filter]
  rw [PositiveThird.odd_sum,PositiveThird.odd_sum] at h
  unfold score
  rw [tabSum_spec]
  trans ∑ i ∈ range (2^e),x j (2*i+1)*(oddWeight S (2*2^e) (e+1) (2*i+1):ℤ)
  · apply sum_congr rfl;intro i _;simp [x]
  rw [h]
  apply sum_congr rfl;intro i _
  rw [w,←fold_eq]
  by_cases hi : 3∣2*i+1
  · simp [hi,Nat.mod_eq_zero_of_dvd hi]
  · simp [hi,show (2*i+1)%3≠0 from fun hz => hi (Nat.dvd_of_mod_eq_zero hz)]
end OMA.QuadraticChallenger.NegativeThird
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750
namespace OMA.QuadraticChallenger.NegativeThird
noncomputable def part (S e j i : ℕ) := ((x j (2*i+1)+1).toNat)*w S e i
theorem part_eq (S e j i : ℕ) : (part S e j i:ℤ)=x j (2*i+1)*(w S e i:ℤ)+w S e i := by
  have h := jacobiSym.trichotomy ((2*i+1:ℕ):ℤ) (discr (k j))
  change x j (2*i+1)=0 ∨ x j (2*i+1)=1 ∨ x j (2*i+1)= -1 at h
  rcases h with h|h|h <;> simp [part,h] <;> ring
theorem aggregate {j e S T : ℕ} (h : T≤∑ i ∈ range (2^e),part S e j i) :
    (T:ℤ)-(∑ i ∈ range (2^e),w S e i:ℕ)≤Alternating.score (k j) S e := by
  rw [contracted]
  apply sub_le_iff_le_add.mpr
  apply (Int.ofNat_le.mpr h).trans_eq
  push_cast;simp_rw [part_eq];rw [sum_add_distrib]
end OMA.QuadraticChallenger.NegativeThird
end

section
open Finset OMA.QuadraticRecord.Binary
open OMA.QuadraticChallenger.Charts OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.NegativeThird
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bulk_mass : sumTree (w 268435456 12) 0 12=849124465 := by decide +kernel
end OMA.QuadraticChallenger.NegativeThird
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750
open OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.NegativeThird
def ceilBy (a b : ℕ) := (a+b-1)/b
theorem ceilBy_spec (a : ℕ) {b : ℕ} (hb : 0<b) : a≤ceilBy a b*b := by
  have h := Nat.mod_lt (a+b-1) hb
  have d := Nat.mod_add_div (a+b-1) b
  rw [Nat.mul_comm b] at d
  unfold ceilBy
  omega
def needed (S N mass G Q C : ℕ) := mass+N+ceilBy (S*(G*C+2*N*Q)) (N*C)
theorem from_score {j e S mass T G Q C : ℕ}
    (hS : 0<S) (hQ : 0<Q) (hC : 0<C) (hG : discr (k j)≤G^2)
    (hs : (T:ℤ)-mass≤Alternating.score (k j) S e)
    (ht : needed S (2*2^e) mass G Q C≤T)
    (hq : (∏' n,selected (k j) n)≤(Q:ℝ)/1000000) :
    hardyLittlewoodConst (k j)≤(C:ℝ)/1000000 := by
  let N := 2*2^e
  let z := ceilBy (S*(G*C+2*N*Q)) (N*C)
  have hN : 0<N := by dsimp [N]; positivity
  have hu := ceilBy_spec (S*(G*C+2*N*Q)) (Nat.mul_pos hN hC)
  change S*(G*C+2*N*Q)≤z*(N*C) at hu
  change mass+N+z≤T at ht
  have HU : (S:ℝ)*(G*C+2*(N:ℝ)*Q)≤z*(N*C:ℝ) := by exact_mod_cast hu
  have HT : (mass:ℝ)+N+z≤T := by exact_mod_cast ht
  have HS : (T:ℝ)-mass≤(Alternating.score (k j) S e:ℝ) := by exact_mod_cast hs
  have Cpos : (0:ℝ)<C := by exact_mod_cast hC
  have Npos : (0:ℝ)<N := by exact_mod_cast hN
  have Spos : (0:ℝ)<S := by exact_mod_cast hS
  have weight : 2*(Q:ℝ)/C+G/N≤z/S := by
    field_simp
    nlinarith only [HU]
  have ho : Odd (k j) := ⟨3*j,by unfold k;omega⟩
  have lv := Alternating.lower (G:=G) ho hN hS hG
  rw [←Alternating.score_spec (k j) S e ho] at lv
  change (((Alternating.score (k j) S e:ℝ)/S-(G:ℝ)/N-N/S)/2)≤_ at lv
  have zz : ((N:ℝ)+z)/S≤(Alternating.score (k j) S e:ℝ)/S := by
    apply div_le_div_of_nonneg_right _ Spos.le
    linarith only [HT,HS]
  rw [add_div] at zz
  have low : (Q:ℝ)/C≤Lval (k j) := by
    rw [mul_div_assoc] at weight
    linarith only [weight,lv,zz]
  have lhs : (0:ℝ)<(Q:ℝ)/C := by positivity
  rw [original_formula _ ho (lhs.trans_le low)]
  apply (div_le_iff₀ (lhs.trans_le low)).mpr
  apply hq.trans
  have h := (div_le_iff₀ Cpos).mp low
  linarith
end OMA.QuadraticChallenger.NegativeThird
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750 OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.Unified
theorem from_score {k e S mass T G Q C : ℕ} (ho : Odd k)
    (hS : 0<S) (hQ : 0<Q) (hC : 0<C) (hG : discr k≤G^2)
    (hs : (T:ℤ)-mass≤Alternating.score k S e)
    (ht : NegativeThird.needed S (2*2^e) mass G Q C≤T)
    (hq : (∏' n,selected k n)≤(Q:ℝ)/1000000) :
    hardyLittlewoodConst k≤(C:ℝ)/1000000 := by
  let N := 2*2^e
  let z := NegativeThird.ceilBy (S*(G*C+2*N*Q)) (N*C)
  have hN : 0<N := by dsimp [N]; positivity
  have hu := NegativeThird.ceilBy_spec (S*(G*C+2*N*Q)) (Nat.mul_pos hN hC)
  change S*(G*C+2*N*Q)≤z*(N*C) at hu
  change mass+N+z≤T at ht
  have HU : (S:ℝ)*(G*C+2*(N:ℝ)*Q)≤z*(N*C:ℝ) := by exact_mod_cast hu
  have HT : (mass:ℝ)+N+z≤T := by exact_mod_cast ht
  have HS : (T:ℝ)-mass≤(Alternating.score k S e:ℝ) := by exact_mod_cast hs
  have Cpos : (0:ℝ)<C := by exact_mod_cast hC
  have Npos : (0:ℝ)<N := by exact_mod_cast hN
  have Spos : (0:ℝ)<S := by exact_mod_cast hS
  have weight : 2*(Q:ℝ)/C+G/N≤z/S := by
    field_simp
    nlinarith only [HU]
  have lv := Alternating.lower (G:=G) ho hN hS hG
  rw [←Alternating.score_spec k S e ho] at lv
  change (((Alternating.score k S e:ℝ)/S-(G:ℝ)/N-N/S)/2)≤_ at lv
  have zz : ((N:ℝ)+z)/S≤(Alternating.score k S e:ℝ)/S := by
    apply div_le_div_of_nonneg_right _ Spos.le
    linarith only [HT,HS]
  rw [add_div] at zz
  have low : (Q:ℝ)/C≤Lval k := by
    rw [mul_div_assoc] at weight
    linarith only [weight,lv,zz]
  have lhs : (0:ℝ)<(Q:ℝ)/C := by positivity
  rw [original_formula _ ho (lhs.trans_le low)]
  apply (div_le_iff₀ (lhs.trans_le low)).mpr
  apply hq.trans
  have h := (div_le_iff₀ Cpos).mp low
  linarith
end OMA.QuadraticChallenger.Unified
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750
namespace OMA.QuadraticChallenger.Wheel
abbrev N : ℕ := 16384
noncomputable def localSign (t p : ℕ) := jacRound 40 (8*t+5) p
namespace WeightTable
open OMA.QuadraticChallenger.Packed
def raw (n : ℕ) := Alternating.oddWeight 268435456 N 14 n
theorem small (n : ℕ) : raw n<2^32 := by
  rcases n with _|n
  · decide +kernel
  have h₁ := floorWeight_mono (S:=268435456) (N:=N) (by decide : 0<1) (by omega : 1≤n+1) (by decide)
  have h₂ := floorWeight_mono (S:=268435456) (N:=N) (by decide : 0<1) (by omega : 1≤2*(n+1)) (by decide)
  have h₃ := altWeight_le 268435456 N 14 (2*(n+1))
  have bound : floorWeight 268435456 N 1 ≤ 268435456 := by decide +kernel
  unfold raw Alternating.oddWeight
  omega
def collect (i : ℕ) : ℕ → ℕ
  | 0 => raw i
  | h+1 => collect i h + (collect (i+(1 <<< h)) h <<< (32*(1 <<< h)))
theorem collect_eq (i h : ℕ) : collect i h=word (2^32) raw i (2^h) := by
  induction h generalizing i with
  | zero => simp [collect,word]
  | succ h ih =>
    rw [collect,Nat.one_shiftLeft,ih,ih,show (2:ℕ)^(h+1)=2^h+2^h by rw [pow_succ,Nat.mul_two],word_append,Nat.shiftLeft_eq,
      pow_mul,Nat.mul_comm (word ..)]
def block (b : ℕ) := collect (1024*b) 10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def saved (b : ℕ) : {v : ℕ // v=block b} := by
  refine match b with
    | 0 => ?_
    | 1 => ?_
    | 2 => ?_
    | 3 => ?_
    | 4 => ?_
    | 5 => ?_
    | 6 => ?_
    | 7 => ?_
    | 8 => ?_
    | 9 => ?_
    | 10 => ?_
    | 11 => ?_
    | 12 => ?_
    | 13 => ?_
    | 14 => ?_
    | 15 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
def get (n : ℕ) := (((saved (n/1024)).1 >>> (32*(n%1024))) &&& (2^32-1))
theorem correct (n : ℕ) : get n=raw n := by
  have h := Packed.digit (n:=1024) (b:=2^32) (t:=1024*(n/1024)) (by decide) raw small (Nat.mod_lt n (by decide : 0<1024))
  simpa only [get,(saved _).2,block,collect_eq,show (2:ℕ)^10=1024 by decide,Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,pow_mul,
    show 1024*(n/1024)+n%1024=n by omega] using h
end WeightTable
def baseWeight (n : ℕ) : ℤ := WeightTable.get n
noncomputable def weight3 (t : ℕ) := Stride.weight N 3 (localSign t 3) baseWeight 9
noncomputable def weight5 (t : ℕ) := Stride.weight N 5 (localSign t 5) (weight3 t) 7
noncomputable def coeff (t : ℕ) := Stride.weight N 7 (localSign t 7) (weight5 t) 5
def primeTo3 (n : ℕ) := Odd n ∧ ¬3∣n
def primeTo15 (n : ℕ) := primeTo3 n ∧ ¬5∣n
instance (n : ℕ) : Decidable (primeTo3 n) := by unfold primeTo3;infer_instance
instance (n : ℕ) : Decidable (primeTo15 n) := by unfold primeTo15;infer_instance
theorem local_eq {p : ℕ} (hp : p∣105) (big : 1<p) (ho : Odd p) (t j : ℕ) :
    Unified.character (105*j+t) p=localSign t p := by
  have h := odd_symbol (105*j+t) p ho
  change ((Unified.character (105*j+t) p:ℤ):ℝ)=_ at h
  have hj : 8*(105*j+t)+5 ≡ 8*t+5 [MOD p] := by
    have h0 : 105*j ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hp _)
    simpa using ((h0.add_right t).mul_left 8).add_right 5
  have hm : ((8*(105*j+t)+5:ℕ):ℤ)%(p:ℤ)=((8*t+5:ℕ):ℤ)%(p:ℤ) := by exact_mod_cast hj
  rw [localSign,jacRound_eq _ _ _ big (Nat.odd_iff.mp ho)]
  have e : Unified.character (105*j+t) p=jacobiSym ((8*(105*j+t)+5:ℕ):ℤ) p := by exact_mod_cast h
  rw [e,jacobiSym.mod_left ((8*(105*j+t)+5:ℕ):ℤ) p,hm,←jacobiSym.mod_left]
theorem multiplied {p : ℕ} (hp : p∣105) (big : 1<p) (ho : Odd p) (t j d : ℕ) :
    Unified.character (105*j+t) (p*d)=localSign t p*Unified.character (105*j+t) d := by
  rw [←local_eq hp big ho t j]
  simp only [Unified.character,Nat.cast_mul,jacobiSym.mul_left]
theorem initial (u : ℕ) :
    Alternating.score (2*u+1) 268435456 13 =
      ∑ n ∈ (Ico 1 N).filter Odd,Unified.character u n*baseWeight n := by
  rw [show N=2*8192 by decide,PositiveThird.odd_sum,Alternating.score,tabSum_spec]
  apply sum_congr rfl
  intro i _;simp [Unified.character,baseWeight,WeightTable.correct,WeightTable.raw]
theorem contracted (t j : ℕ) :
    Alternating.score (2*(105*j+t)+1) 268435456 13 =
      ∑ n ∈ ((Ico 1 N).filter primeTo15).filter (fun n => ¬7∣n),
        Unified.character (105*j+t) n*coeff t n := by
  let f := Unified.character (105*j+t)
  have a := Stride.contraction (N:=N) (q:=3) (e:=9) (by decide) (by decide) Odd
    (fun n => Nat.odd_mul.trans (and_iff_right (by decide : Odd 3))) f baseWeight (localSign t 3)
    (multiplied (by decide) (by decide) (by decide) t j)
  have s5 (d : ℕ) : primeTo3 (5*d) ↔ primeTo3 d := by
    simp only [primeTo3,Nat.odd_mul,Nat.prime_three.dvd_mul,show Odd 5 by decide,
      show ¬3∣5 by decide,true_and,false_or]
  have b := Stride.contraction (N:=N) (q:=5) (e:=7) (by decide) (by decide) primeTo3 s5
    f (weight3 t) (localSign t 5) (multiplied (by decide) (by decide) (by decide) t j)
  have s7 (d : ℕ) : primeTo15 (7*d) ↔ primeTo15 d := by
    simp only [primeTo15,primeTo3,Nat.odd_mul,Nat.prime_three.dvd_mul,(by decide : Nat.Prime 5).dvd_mul,
      show Odd 7 by decide,show ¬3∣7 by decide,show ¬5∣7 by decide,true_and,false_or]
  have c := Stride.contraction (N:=N) (q:=7) (e:=5) (by decide) (by decide) primeTo15 s7
    f (weight5 t) (localSign t 7) (multiplied (by decide) (by decide) (by decide) t j)
  rw [filter_filter] at a
  rw [filter_filter] at b
  exact (initial _).trans (a.trans (b.trans c))
end OMA.QuadraticChallenger.Wheel
end

section
open OMA.QuadraticRecord
namespace OMA.QuadraticChallenger.Wheel
def inverse (n : ℕ) := ([0,1,53,0,79,0,0,0,92,0,0,86,0,97,0,0,46,68,0,94,0,0,43,32,0,0,101,0,0,29,0,61,23,0,34,0,0,88,47,0,0,41,0,22,74,0,16,38,0,0,0,0,103,2,0,0,0,0,67,89,0,31,83,0,64,0,0,58,17,0,0,71,0,82,44,0,76,0,0,4,0,0,73,62,0,0,11,0,37,59,0,0,8,0,19,0,0,13,0,0,0,26,0,52,104] : List ℕ)[n%105]?.getD 0
def multiple (t n : ℕ) := 105+(170-t)*inverse n%105
def phase (t n : ℕ) := (t+multiple t n*n-65)/105
def rough (n : ℕ) := n%3≠0 ∧ n%5≠0 ∧ n%7≠0
instance (n : ℕ) : Decidable (rough n) := by unfold rough;infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem residues : ∀ t n : Fin 105, rough n.val → (t.val+multiple t n*n.val)%105=65 := by decide +kernel
theorem phase_eq {t n : ℕ} (ht : t<105) (hn : 0<n) (hr : rough n) :
    105*(8*phase t n+5) ≡ 8*t+5 [MOD n] := by
  have good : rough (n%105) := by
    simpa only [rough,Nat.mod_mod_of_dvd _ (by decide : 3∣105),Nat.mod_mod_of_dvd _ (by decide : 5∣105),
      Nat.mod_mod_of_dvd _ (by decide : 7∣105)] using hr
  have H := residues ⟨t,ht⟩ ⟨n%105,Nat.mod_lt _ (by decide)⟩ good
  change (t+multiple t (n%105)*(n%105))%105=65 at H
  have same : multiple t (n%105)=multiple t n := by simp [multiple,inverse]
  rw [same] at H
  have shift : (t+multiple t n*n)%105=65 := by
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using H
  have low : 105 ≤ multiple t n := by unfold multiple;omega
  have bound : 65≤t+multiple t n*n := by have := Nat.le_mul_of_pos_right (multiple t n) hn;omega
  have exactPhase : 105*phase t n+65=t+multiple t n*n := by
    have := Nat.mod_add_div (t+multiple t n*n) 105
    unfold phase;omega
  have eq : 105*(8*phase t n+5)=(8*t+5)+8*multiple t n*n := by
    nlinarith only [exactPhase]
  rw [eq]
  exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left n _))
noncomputable def multiplier (n : ℕ) := jacRound 40 105 n
theorem shifted {t n : ℕ} (ht : t<105) (hn : 1<n) (ho : Odd n) (hr : rough n) (j : ℕ) :
    Unified.character (105*j+t) n = multiplier n * Unified.character (j+phase t n) n := by
  have h := Stride.shift_symbol ho (phase_eq ht (by omega) hr) j
  rw [multiplier,jacRound_eq _ _ _ hn (Nat.odd_iff.mp ho)]

  change (Unified.character (105*j+t) n:ℝ) = (jacobiSym 105 n:ℝ) * (Unified.character (j+phase t n) n:ℝ) at h
  exact_mod_cast h
end OMA.QuadraticChallenger.Wheel
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750 OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.Charts
theorem threshold_at {n k j : ℕ} (f T : ℕ → ℕ) (hf : ∀ a, f a<2^35) (hT : ∀ a, T a ≤ 2^35)
    (hj : j<n) :
    (word radix f k n + word radix (fun a => 2^35-T a) k n).testBit (36*j+35)=true ↔
      T (k+j)  ≤  f (k+j) := by
  rw [←word_sum]
  let g := fun a => f a+(2^35-T a)
  have hg (a : ℕ) : g a<radix := by have := hf a;dsimp [g,radix];omega
  have h := congrArg (fun x : ℕ => x.testBit 35) (digit (b:=radix) (t:=k) (by decide) g hg hj)
  rw [show radix^j=2^(36*j) by rw [pow_mul],Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow] at h
  change (word radix g k n).testBit (36*j+35)=true ↔ _
  have z : (word radix g k n).testBit (36*j+35)=(g (k+j)).testBit 35 := by simpa [Nat.add_comm] using h
  rw [z,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  have hl := hg (k+j)
  have ht := hT (k+j)
  dsimp [g,radix] at *
  omega
theorem subset_threshold {n k B mask value bias : ℕ} (f T : ℕ → ℕ) (hlen : n ≤ 2^B)
    (hf : ∀ a, f a<2^35) (hT : ∀ a, T a ≤ 2^35)
    (hv : value=word radix f k n) (hb : bias=word radix (fun a => 2^35-T a) k n)
    (hc : (value+bias) &&& (lanes B n mask <<< 35) = lanes B n mask <<< 35)
    {j : ℕ} (hj : j<n) (good : mask.testBit j=true) : T (k+j)  ≤  f (k+j) := by
  have h := congrArg (fun x : ℕ => x.testBit (36*j+35)) hc
  have hm := low_lane (fun i => (mask.testBit i).toNat) (by intro i;cases mask.testBit i <;> decide) (k:=0) hj
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,show 36*j+35≥35 by omega,decide_true,Bool.true_and,Nat.add_sub_cancel,
    lanes_eq hlen,hm,zero_add,good] at h
  apply (threshold_at f T hf hT hj).mp
  simpa only [←hv,←hb,Bool.toNat_true, show Nat.testBit 1 0=true by decide,Bool.and_true] using h
end OMA.QuadraticChallenger.Charts
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750
open OMA.QuadraticChallenger.Charts OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.NegativeThird
def coarse (j : ℕ) := ([1600000,1428572,1587302,1632654,1500000,1600000,1428572,1666667,1587302,1428572,1567347,1500000,1666667,1587302,1500000,1523810,1428572,1632654,1666667,1500000,1523810,1500000,1587302,1587302,1469388,1600000,1500000,1587302,1666667,1428572,1523810,1469388,1666667,1666667,1428572] : List ℕ)[j%35]?.getD 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem coarse_caps : ∀ j : Fin 35, capProd (3*j.val)≤(coarse j.val:ℚ)/1000000 := by decide +kernel
theorem coarse_bound (j : ℕ) : (∏' n,selected (k j) n)≤(coarse j:ℝ)/1000000 := by
  have h := coarse_caps ⟨j%35,Nat.mod_lt _ (by decide)⟩
  change capProd (3*(j%35))≤(coarse (j%35):ℚ)/1000000 at h
  rw [show coarse (j%35)=coarse j by simp [coarse]] at h
  have z := (Rat.cast_le (K:=ℝ)).mpr h
  norm_num at z
  rw [show k j=2*(3*j)+1 by unfold k;omega]
  apply (qUpper (3*j)).trans
  rw [show (3*j)%105=3*(j%35) by omega]
  exact z
theorem inside_word (f : ℕ → ℕ) (l u t len : ℕ) :
    word radix (fun j => if l≤j ∧ j<u then f j else 0) t len =
      radix^(max t l-t)*word radix f (max t l) (min (t+len) u-max t l) := by
  induction len with
  | zero =>
    rw [show min (t+0) u-max t l=0 by omega];simp [word]
  | succ len ih =>
    rw [word,ih]
    by_cases h : l≤t+len ∧ t+len<u
    · rw [if_pos h]
      have h1 : min (t+(len+1)) u-max t l=(min (t+len) u-max t l)+1 := by omega
      have h2 : max t l-t+(min (t+len) u-max t l)=len := by omega
      have h3 : max t l+(min (t+len) u-max t l)=t+len := by omega
      rw [h1,word,h3,Nat.mul_add,←Nat.mul_assoc,←pow_add,h2]
    · rw [if_neg h,show min (t+(len+1)) u-max t l=min (t+len) u-max t l by omega];simp
end OMA.QuadraticChallenger.NegativeThird
end

section
open OMA.QuadraticRecord OMA.QuadraticRecord.Binary OMA.QuadraticChallenger.FactorCertificate
namespace OMA.QuadraticChallenger.ExceptionalRows
def eulerCell (p v j : ℕ) : Bool :=
  if j<p then value p v j == (if j=0 then 0 else if j^(p/2)%p=1 then 1 else -1) else true
def smallBlockFactor (p v e : ℕ) (hp : p.Prime) (he : p≤2^e) (hw : v<2^p)
    (H : allBlock (eulerCell p v) 0 e=true) : Factor := by
  apply littleFactor p v hp hw
  intro i
  have hc := (allBlock_iff _ _ _).mp H i.val (Nat.zero_le _) (by simpa using i.isLt.trans_le he)
  simpa only [eulerCell,if_pos i.isLt,beq_iff_eq] using hc
end OMA.QuadraticChallenger.ExceptionalRows
end

section
open OMA.QuadraticRecord OMA.QuadraticRecord.Binary OMA.QuadraticChallenger.FareyPrefix
namespace OMA.QuadraticChallenger.ExceptionalRows
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def factor233 := smallBlockFactor 233 0x58e13a40c7f61951795eee9f44a4cc948be5ddea7a2a61bf8c09721c68 8 (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def factor331 := smallBlockFactor 331 0x4e42dee3491646a09f2dfdd38bc762ff3815a65c555c59a57e300b91c2e34404b06fa9d976d3884bd8c 9 (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def factor661 := smallBlockFactor 661 0x8e90de2ad600a99dd634ebae9d8f5e024364bc2284cc1d95cb475b942611abf9a6f831b69817f8f8dbf6c7c7fa065b6307d967f562190a76b8b4ea6e0cc8510f49b0901ebc6e5d75cb1aee65401ad51ec25c4 10 (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def factor1847 := smallBlockFactor 1847 0x7bdea7fccd6aeab1b4b76dd9f9998e528a319b3e69e7e686ead39382d5bc721d94dd5e17d2da5ea97c96e93bf97dc069a888a30fd60ec048f662dfa17a1806f68365f6b362e8076bb21cf29862edc9d63ee58278bdc70e8eeb837ff6e04569878cc18091c90f54eba26955fcb5442195ee28384de3eb88567bdd52c05569ba28d50f6c76fe7cce1e695df890013e288e8f1c42e1be5883946c48b9e6b0c7b2291fe8b93290593e909fe7a17a04b990edfc8f940f3aeeea69fc4160236896c16a85a4b4178544d647b1c254be3634a89e981869832673aeb58e6660644912d272a8a94cc01a8420 11 (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed234197 : {x : ℕ // x=rebuild 234197 64 0x95cbe61e82e8db078831882c5758783fc4e1f0c9c37fe3de769efdf44ed288b0de03379285e49f50ee795aebbf444c15c18cb427a8c4f62c702ccb7894fefac696bb01c67ad10f6b073cee 0xd2fa8ad1f371810f5b4f3221c74f59c7b797b9dd46e769d39bf2d8ab260ea9da7e94fce523b9e1894bad265edb85a226bda03ecf3561c4f9ac5f4fd02d6e5abb4808546c00bb029010688f} := by
  refine ⟨?v,?cert⟩
  case cert => conv_rhs => whnf
def signs234197 := seed234197.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def factor234197 := bigFactor 234197 signs234197 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 234197 ≤ span (cover 234197))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed268637 : {x : ℕ // x=rebuild 268637 64 0x19df55c23a0a4fd87cfe182ed57a5f07eb37cd5b190cf56bfd1234cecffad4ff60532daaea36d82b0fd29135b3ee5446867e358f82f42e3443cc8f5cec4e817f7e2467d94a36acb92068960fa8871624c61a728002c6e 0x1424cb5b175d7b10e5e67c2734bacb413d8639ab253e1f2b2347aff31969db581394b1c5be6c71b0e21fd3cc8bfa0edb89a9e85dc1672713f9d1034cce4f2d99a8b5618d45c3f232a5e3397294ee59849b969b9724b1f} := by
  refine ⟨?v,?cert⟩
  case cert => conv_rhs => whnf
def signs268637 := seed268637.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def factor268637 := bigFactor 268637 signs268637 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 268637 ≤ span (cover 268637))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed280013 : {x : ℕ // x=rebuild 280013 64 0x235e1eb8c5b9bc640efb80dee25485573dc4cf74e39d1af2ecae989628ff46c46bfd9de68063bef0b8b4a592db8029d233ff1665ace596d330f86afca509de40c2b1a1b3531408a06fef1fed4e596a4183156b5c88c168253c2e 0x1c8dd8508422a5b050ccedcee44bce6411d41b7a7b33317b153cae4b7d3e7b81953d97db2f749d6436ee1da4de7cfb6ef0f65aacb92cd0781b0a523db4f73247ad761b35ed72ae94f75c7b88613eb23c5c4c82502348d031635f} := by
  refine ⟨?v,?cert⟩
  case cert => conv_rhs => whnf
def signs280013 := seed280013.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def factor280013 := bigFactor 280013 signs280013 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 280013 ≤ span (cover 280013))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed292157 : {x : ℕ // x=rebuild 292157 64 0x2d1bd35478288da8e76aadd0c9f41e4623b56cb74402c5f2c0b6b6be3af57edcad306dc3c94945f69f206670489cf43ef6127c0e67c72521f2c7f834f2caea174145c7d181fd4f41f694beabe74b4b9c34386e18c801474e616d6425346e 0x159766d4b31d3dd2027f9ffa36cc3d0bd044d4c6fbcf707bbd6848f2b37a71ae073dce2df4588d9feea16eff67ba9d54bd78fe75b638efa3bd890c599233709958bc7cdda2183df00278dd00d7cabf3a5c16a328fcd18890eb280910699f} := by
  refine ⟨?v,?cert⟩
  case cert => conv_rhs => whnf
def signs292157 := seed292157.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def factor292157 := bigFactor 292157 signs292157 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 292157 ≤ span (cover 292157))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed781997 : {x : ℕ // x=rebuild 781997 64 0x2fda500ffca25fb1f7f8cd4281bbe864c8d72da840009ef87a87c3776446b59e689449eb4a29eb8cf42da4a997e1e684c58810a4ceb36c675808d6393fda364972c3c597ac5f2cc62c74a25ddce36e5fde1d69178d48fccdd9058571f0be17a3d24f24ceeb88a0287ed6764ff174432b188ec23a5e1205bc06f6d4d07dce1520f55c72079bb476e88c345e6a88865b376eeadb01ba813b4d5367d48e6d271bd2c35c727d1ff383a3fad10e96ee4a97ee9d2867dbdfd352f48b34a1aedc2695114a8d008f88bb712f3824f3b47c57d9df8b6926b6e1e0a71a47b5c06fa373013c11237521486b56be2366cebedc6c889a00d8510fd0c06d6e2314ee 0x1509c1f691fdd59d62f7ce517c85fbf388950700e9fc924fd304958f276d3660334d4246d65a781c04db3d7d6dae7c64b58a9b22dcafdb1776853dfd7e242cde95abd06519f08a1c62292ed9bfabf8bb5e4278088a2e70ab36956fcda93f3adcd24cf6d6882ab48bdf50bb6f728cfc9bf8e651eb8fde8ba532cfd9f7cd18fba426f236784c3da67edf86d77db749bcb43f10cfb3add89d92f0e142cd2ad017acc25b9d9ed25fb5a37c18870264845a1d12836252ef2f89135af90677752c23c5ebc116cbbf4633e67b738be367f1481bc6953e3bfe51211c008f27d56950abf0bf3b9aa9112966ab81944315187c54f74c8a630c89e7800815639f} := by
  refine ⟨?v,?cert⟩
  case cert => conv_rhs => whnf
def signs781997 := seed781997.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def factor781997 := bigFactor 781997 signs781997 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 781997 ≤ span (cover 781997))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed979373 : {x : ℕ // x=rebuild 979373 64 0xc9c4f920de38988960d088e52d2ce983b902ac7d0eaa65457ccdc12ae7bd06e77c0c82cdfb93ea76a38e2ae9360b04f49cf7276367570df9fd9b39834798a2061784cf2593e9fcf02522ca873b4ee1078fd54ddef4acfe6cb71ede57ee1fc47c8e2510f802c3fa6a48e9feab6795905e0c5c2529f7a08b5f13f0fc38db6e4929b66f76a168249f7e5d71d1fc3a4e33162dc2fec19ab78830bc35d0519f2e83d1dc81bbc52ca898276d96e7a04c5e4c887c3d3f5f33dbaca4c6d5bd7ef8db852eaace0270726b7568ccec74cd4a0fbf21cccbc77c669bcc14d45bd7e7ac24026fdaa2c19ef152b11357078d578bc3e075df61c9769abd939150160c3da3d0634bfb58d583dd6ad16484aa8090782bb92b31d7962f658dd48ab960765281098627c52c4f595b0e0cb0aae33dcb0e38dcd0974147c8c1a164041cee 0x682110be76fcf1870cb59361befd4e00d2fd564fb25727960411097cc4a8b7476df137a32fda6000c23af612a31bc462783b8cfc05cb242b8bf4688b89d5d2e1c1d6dde9bdd7dd1107c5d7633dc6e1d5efacad69dca949546978f5166e0e367d0f47763cf8965d908bf1a48db23482458b8e31faefb19b88cd376006ff81ff9a34756e1071e6978f8ef1e9506a9a5c4791d82135649aad57a5af2e89e4bb8508bb66becfd2e798e4244e7e7a5efe56ded8fa0fda785eb918f3a779d86a1b681902333ab71142906e3bc454eafa0f493fc40cf6571b0d0cea5d63af2264e6a6bd96419f54d121bc72e7ce6f656878286237fd6d5aecf3f973978a612b177f65b3ad3b6585aa088465b65f61aa12b81679c5368faa569b1214b23e657d950ab6872065d8f3e760381d5cc921aa4eb4e2631ec60e486da190722b5f} := by
  refine ⟨?v,?cert⟩
  case cert => conv_rhs => whnf
def signs979373 := seed979373.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def factor979373 := bigFactor 979373 signs979373 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 979373 ≤ span (cover 979373))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed1821893 : {x : ℕ // x=rebuild 1821893 64 0xa828b8b6b85c050d9eb6dfe25019be0607a13d078dced1d2ea75715cbd0f6efc0832aa7e0eeab26e43698d0464382e99d20600c358c4abbb7e0e453a6c163d6c763189b6c9dbcf5a95e03faef4c306af13363bc5e7ec7a9f2f758d4facc55051ef4bb08dc45ad7ea937ac5c1681ccb5534af42d0ed7a1b795c2490d2fb5e3f558cf9e2ac3702acda6a2a3956a49f22db6d7440ea1b0ff44960ec7aca3fbea9f35d456b24366362eeb7559a27168077d6d814dc05b6c581d89823a1e6c19c59e3aeb77fca7193ad096a53984d01a4fc3a51dd162f5f7d4ce5fcac26fa20962b01cf318aad422a0dc9b53760cd6474cd3177edbd3e2f7049f4aa4d0897f1f676dd4c874ccc6fcbd116b11962986e4ea28a3d3593d0c816aad7ca7139af415b231c48e905b9dcfa2ea008f8e610009d4e93547f5f68cd5be6b26b4e764394a6836702a9ea549782c4805bfeaa7db7487e1fccb0a63f6222a95fed6ba93e2157ee1924ce5769fcebf2ae20c5cce3e6e0d351c0e97e0893822a2bbde5485dd7815bffab9eec00c38c1f1cbc7df77638ea5d74ac307423f7b35ee3525e2ec443e47f741ddd524f7ff194e55097cc1e6a7c51c3bb2ef64e1e6eb74284c02752c24450dc1c76b3de19aca18c608f0bb108aad0572f06824b7fca904c6ef466bb6ab4a0a031162022b9b0578f5e2d6e4f1a52eab02a1ad7865f1a5eb0dc06af9ee787f7a6d213f9f1b897ddea989422156c635bfc51951c2ef470a405b234d269f54f0bde04a2e6f31260b562e2e8848b9c334035115fc674de2ee46363c90488066ad345c750a0e26c2524ee 0xfdf6e98ba9d6851d805a3fe3585b74a6e84ad183a5303a37e21b6501d1680c7d86b1ab499b09fa6f44964544e85510c4311e0cd9967b154d7bc7d54d4dcfe6fb8682285f2bdf6488a4f6b41d3f73f8fc5b7c79727e0cf263ed67c45ac29b9126bd31c40db1c03de6f964f780db95c9549608920b639110d2f7c1bc85e57827d494f932bdd1da030ff7cdbb2f16287bb99d87f178b7df7682dd557130bd8dca1f215e18d8d02432b02e843e30edb2e8b0a6b9f9368ccdf2515b764397d4d5bb18bd166fdfe00c2904f255a89b50535c0565343909b1ca604ccfb5ef2fdd0e8c3202f65fcdfd946a6d70087988f6666a2942bf77c90c0606cefc3f2a5b05a8106cf09f4e20cd30693b3c7287efb55ff41c2eb2e4578afcdb9dbcc82664d347623f599ac5f8ed61ca78e1cced3b16f116dff2a8d9c22025769a0761ef6c9697d8dc957695f7408e7a9e3998983eef7a7f55bd9a90ccffc98be12c92abf155f6984a2b9c103aab7834fac547f3e013547b3e4ca33d55b827ff6f46f58b6a3a212018b569fb8e5707d798fc17031bf935f802c49ed0639cb87dd5b5e20d0f56f64788ca070e99c15a5477690febe1561b8ff6efd02e69fe33d56e2322dc8714ba502a79c7022a544be83feb67d7f640fe2f07876ea967e2a3ea24a9650a796bb45df8567992d15a7e0315baff0fe735534949893f56988bdb69e492cbddfd430875d07e6ebc693baa5026f96753fef6293f083d9adb03e15a79e0597801b1b55c3a87726109b0099928fe5ad30fc7a877d72b870874f5c9454203508447c82322ec498c925a019756b5f} := by
  refine ⟨?v,?cert⟩
  case cert => conv_rhs => whnf
def signs1821893 := seed1821893.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def factor1821893 := bigFactor 1821893 signs1821893 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 1821893 ≤ span (cover 1821893))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed3370517 : {x : ℕ // x=rebuild 3370517 64 0x5e80331e17bdbc1480d9aa36faae39a8fd80beb99809099acae0afa28525988d625f5b12c3c68f8b73f86298a4108e2e22d3f9ded586df473088202d451bf8f26633a93582a4690d672346c79f5244ec1d8d9942fd500862044102551837a595baad5ea12e3f67d849a3a3c5716d87e22e6220af39c00ee4854fb12a93160cc6936583d63b6cf1f77306857e1aec1c8bcc6c9fa6c7270910fa8a989afa15df7f73f022e5c5728f5094de6c2dc77eb0c6e4d0146bbe0915bdb4381daa13db0f757b07e75cb20c9345bba94da7d4009fcf7cf7c1fd15e48ce6b409590fea7495f0c12fb8e54017ff9f127825768777d1fc929e439000b883a0c279880423becfe44c7b5e88df712904f6cce262fd883edc6ced146f4fbe137ac8d501517fc5c5ffaef0f65c31d9a6e2e66c4bce127283b1a4eaae2eb660753dfe3f2ab401c34366af43dd2f1aa04ff39cc68dff90c9c07f588e420e7b390dcc6967b4413fee4f3676ab882dcf186b1d9dea3d228b98fda4fcbaacc19bcb4ec65df4460711840c5d71c926c83846439b44fedf19611ecfe78bbdd64132d033dac85bfc044cb73da2d9da31849bd8460bcc72fe10ace160b6fd2f5e2e7fa107eecc186abf7356dcd8af347e7e7f25c330cc452e363ba809bef6e6cf8f92d1be7def9994a1d972073a0e927f67abc2ad97b86aba8161ec703b987e9f8a7c8186b0c351cfa037d8cbb74c51bcb006f8395bed0be4071e3c72d7cd96073022201a926a6f788b06f82cedc596f5814bc5df063ff93954df8b5104f1120f992499f8e0226edb86032c371c231712f4c5a3354b6dba22cfddca2513e10719a872cd1ffa40c4ea45ca0259979212ff3300c1fb31389e92b3013d77e8b8eef6b9a6d8b5aeaa0f1d3e79fe93778d952478e7941cf3b0dd119d832e488e585564d0c4eff70bf492d488e15a0b49ae1da6d43774d0dc7314617c9edb481d256d4e48c0806c849dd3f912b0553c7b32fc26478f1e17c0f3ce1ccd0cafccbbc8cf2c3210fabd0e9651797b723a2982b683ff89f74f0ce6a089a36dc453b676fe0764b74af4bd76492c850db7050cfedcfe7bd71d1ba442915417d89584cab21f4f125169daa40ba71845ce98494dcd6d78fd35fcc7209f7f663edc18b6465956284267da7e003b5d903471533aab0830dd18257c1f47aab83a13d1a05253afb54f7c26b7aa61c762fe00e596af04f802fc93d8a6e4a19b5b1f9720c0325d576aa39a3a827e8d7fe1c19ee689d6a94b7e0b92d76c3f8787c71c4af49661ecf335fe980a41913080edbafd104105ad7e2bb2fef8cad26cec2e6997c82df4ad7e30873b6e88e6c8fccca471595217e60e5da5560e6f029527e4ea6af6bc693d2c0b3b8a537fbedc64d3431a632c2785fe80c19e79a690ddfa8a12fea970115fe24f52289b3cc89d00ec89d3a35056859687f9c77a3aab46d02945051b1adab433a17617cdd9849296e72aec6490cbb67282d3e432e0cb2606e60c90eb88c48f7150bd881ab2e0734ee 0x1fadc9b1812633e7e45200c688b22f4d7dfb73f11ac289e09d75abf5e24476fe76a3636054968b2748154ced47634a12e1d7c68b004b411e8725d73391aded3859cebedd7f220273befb92e7b9102f3d1d064f66dd95bc9861f3690c89387da43f9d86ca7ac6c90a108b5b0fb4dbd13864ad11877b8260a413852ea52e7eed76d4d2237b8d050079b057e0d7564ef6728b08f1c3c2585c4d2aa932bd2c8ea801a152d1397fdb25c6856be3d7d3e5bee6c1045838991bff5c4487639660db3af99ea47f71995cd53fbea910fecf4319e99f0bf14417c180c6fab11052aed9c5cb3416c46ee3915d32e9e22885f71cbde044b17aa108af028337ee6d553bd976552d53fb9fdd9470856f64ccf0fc71eedd7112c2f2fcffd7b4f4417ea6fc800d1de101853aa6ad5acfd7b1598e3584e8cf6a31f0eca6cdf120e6cf1c2608934e7157044a93d82eacc7e188ae780d020c0e3467d433552d5133b268cfd19b113c482b9398d17a3db954bf63cd1d35b01fe0b05607e31a57261a66a91b4070633ca51867fb3f10519d52a89d098539071ddc6b9f29f55a9399049a7907079ec891136a0131eb5c4cf5941cd6f34ff6ab774cad46214f2af5073ff503b9347d3ff269feb10bd5f209178c7e2cca8aa0ec45eeee45cb08a335969057ae7ade328fc892c9412aa0697cf92ceb2fc2c89b6c53b81a1d4989df2a1eec6a38d65b85c3afe9e4ab71b1f8d434a0b1b2e187acf64dd7ed01330e97260dafc901f45da413e78fa1d946fcdbd88669ac695c9713f50b62f23d02fdcda65e9244c6d70d1deaa746ef5c3e0d2342cca5c0494b45d62e8d2b71b92d75db31d79747fe86ba3319fc9a79d38c4d579f0ddf949a8bfcb76bb38b7952b9d0e6dab7c9a4a780ca32df366275efafd693fc8dee92f60c0b1d5a11062e30d27c73818f154a2886f5c796a1196e60a0e254dd314a9e7785ab4e22fc8b54b9833319b554f034226a9dcbdcb70e4b67d7aca886e81b8a813d1bf70ddf9e112a9e188724be152d649607e1f5dae46dc07c6ce120bf2496b63d73f66b2d1a7a3adbf39eff7584d57b6d136bd21fbe370b2d9e4ab6f590fd1ea80744fd356e8345f347f1fb3fe8f222cae4f815e2ef7cd1d072a80a6c66f40736d3043f258877054acd2b0e8db6d17554d64f23b1c849840a84fef138fcd347b61fbb74d8f2fdcede8ba8ac6a6407449a7b29065b9196a66403077d07a92b5de02fcc5e57fc96cfaa8d856dc9d798ef4889127506700b2c379a8617e285673d8a3fe267e4cc5d75472ab3913330d3ca1a59f9551e9fd0b83073f70f9470e0e3127aaf85fd2206dc670af3f80cb1970a10ab9719637a948e57163769b5dce5b03ff9eb2be449fd53d584dcc53da19bba754e4e503da247ce6fb2b8db739c7fb2835e7ad53a3701f720cd29152898178e10debf64fde7a29e9231c1eed63a94592448cd741caaa4f6610165200032f4eed355339d5300368f10c464ad89741459b46b4920cba4082c125c19977235f} := by
  refine ⟨?v,?cert⟩
  case cert => conv_rhs => whnf
def signs3370517 := seed3370517.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def factor3370517 := bigFactor 3370517 signs3370517 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 3370517 ≤ span (cover 3370517))]; decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed4900517 : {x : ℕ // x=rebuild 4900517 64 0x3e5285e9f4ea7d3fe43e72a27cc9759dabaef4b4f0164f9af3b37c2975deec7d161ac1caa881b8d22606d3b41209e8899532bda18feb3fb43b521d4e3f7394a285d5d6c4dcbc2ccc21063f47f8450e53693a97e911203c4af1e85927867718df9f8fc1c240cc5ee455ad4a66eec613dc8b25891615123c2f02e10eb224376c2cd92e2c7dfc075eabbe312d1f621d9ee17e7d998d62bba1f635fa0bd5591475accb1529ebe4fd1855ffa75a692f4e19e95480db413c2434529d87aef2cf2494cb86d0d26a7e45ea46a21d03a06c3ded858f348c3317387f303491660581dd43b5c2613e6fa33a34322d3486050b26bd54fe42dc0047465ef6369cd48b50a5ea596b0e2fa238fc20284e43eea8c93fcc2817871865afa3ad51f637031976789191d62853321d4681c115fef3b05d3b0a40a67c0acd7fe8bf265a3083d030f2fd1bcb6e3cc4221f25958199be2bc007918587dd21cffda8f675df427f0caad581fe02879ad0f352497cd009b3e6140936f4918c5734128f2625fee3fa6094a9a038af8b4e7c710cb1de27e03acbe1860ae9578aeef342f9d03f0ce8d27dd4a3206bb57b513ec1c473905b63e68b7974c9579d1c8cbf8132264a757e7358c0644fc925c42515619fdb7774d796ea59ae9483aa60ec6b4b78a5cbf84f2cc184aecfc0a2765b58a0edf820f3b7792e479663699ae8f35842bd74bb7e09b08de29a7793bfce87e4fdbcc2d7375994f932feeae486314ec665b5a602b939c6e80622e3ffa847cdf8615c1ac2dce0453f113e35678d7edb59b8d531fe2ef963dcc2ac754436a8f56b380e2e9d31cb4c5ee4c61839117da6b7ae3d1b6f7b297c9fb26af80eb818113386f6b70f6b8715aa4c0ad7e3fa913c46c0a5ec25ac40b897442cdb2dbc96ce27cc914b47cfa5159cc5af2f261e8235019ee30d84256ea1efa3ac107a6bd86e8b683cfde60f19ffb41b3e3f4d52981ee31a768289893aadb7f90a589d0f04699c8fd3c150680e7e29295f4129c04d79e86b40252ccfe21cc58e78daadcc3d9c97e9f514c71d04a76f87d51ffc2e6a95555d520eb819cf4c034ac7c9527145025a2008a887a4676a262f8d7574e3be3018059d265d60dbae147130579664e1c85b826f78401aebcef1001fb5c65f38781883b47d55788ffb7de3b2e3a63a6e3067fa6b73cb17b923da0b0a787b2afc7de2159e947cd640b67718320e7e5463c2b1c626f2b00e625311bacd858eebb6c67f9bee315aeadd5aadbc5045417ee67e9e5b2b5c68397ef82ed8bb3b1261a915e66dd00730bc056d123aab6e76f9c08081700fb8584ec4e30bdf46cf3fda39b30d8ec86f2d09ec0ac4b26c08967458cf3f20e08b5a6df3e8203c96b14416d9e5b4440567ff729dad22928231bb91e819b716752fb088d46bef1b2a4452fe6483a7c96a1cd8350223a92f1ac24ae1f60e17b19e8e15b9a1cedd366ce3fcf9f27d34ed237cbcde76df4614b86ba10e6dc60426e3b6e0a61ccd99b7bdc2fe345fe4b9e7cbf57e1a0a63f42665bc99b1c39b850eca5370d2c0bf711b6a5b7759ed97d6402e5bfe56379e14e759bd4b152eea5f4c6e0dc10ebf054a9ed2127045609107f20515ea64cbeffbf895cb8d3acd1cfe1b886f2058330acd96ad446aa9b683cc1496c6a1cf315858277eb6a7cda6aa76f050692d62f790815f7859b24fce0aaeb82aa357a5d11726b5c63f894d1b6a86becc2392293546fe12b044eef1c6e49a01d9e4d0927ff34dae4af8ce661eb230db2f2e9e66a24cdab6fe724b20909c8bfdab9700234f06acc001e8f9811640a37d7fd6a6d39042ab960d6e4f757d21db46b8d4fd02c413ba21c7e77cc9e002f013b851094f28856ac3973149a9eb586d23bbe5aaa106d97ace2535f1b225f7ead04cc353f2b90f194b268ffa933e5d4f670e749ec97c10b7cf1a445f6c8fa44d6eb610afb33f74dbd95f32162a5ad9203a058c7e47cf9af465de02add9e5fb5608b0bad3c671854840c37096b3348e87a6efb3cb80ac51b3659960385ca082854cb3a728f575e31b697516bedfa603c64397ad0954e698a75ede66bb244772348fe5783eb4192a7f2fa9244a8814b634b70bfe0807b34fd636c3dae4cb1b1e361fec2035486965c8d4742e58324ee3c2b25e7ad87b9e02e5a041ebb0a4e84cf32a2e87268141e059e8f6f8fd89e0c24ed156298822be25c6d2612e62a72cee 0xba4d431ff131d2ebb2927809a626e9924448ce9d331998c51c18f358aef5d7c23f43792ecc8dbd76dd5ee02df3fe6e76703af13725b059a34b0e413e867f93a3c5ef263488a9c6cd378f5e51e593e9f426cb2b043143e4a33e21573fd165bf390021efef33d5a91a6b472bc525f3150356b5d74a5d233d5725f622fda514fab9c9f79e35531e5026ab525117e092c6c4200228ee2bb195364109a99c22286c7d4a44a2dac7be99f7fad9f56f4f15d5887d3a7ab19697bfa3a22b93c5e204f4e3bbe2808bb356ba07abe156579a6c8f952edae373aa03d949e069799532641c517ab251e48c86bf594cf136cbe73719dc596165ab239fef389c690e1e44b47919d70b8d5ee71bff5e05e60243ad088b8810b6975142a9f743267b551e4ef5cc358c51df01549d627bcdf0eff08f1c5094e6fbe8a4087300b43d36ceafd0b1c3b842ff87c4f3d45c39bd2b83f05b047dbf18e79e60a9443e5b3dc4a454d8ee4fba7bd76a804f19f04a81628bd3fd64e0f0d7565a9941f29288f7191e51e94e167548c3781bef1b4a7797c6747b269fddd348a53f5da4f8532c874f01d1121461fe5a39e6b4b49e9d49370dec1aaf820c6a44de46e66c8acc5c10bd91af22e65092bc89a07219d1783430fe79fff5fa21003f3a70b728d1aef924a8cca40a880bdc3646dc31ee68963954956bdc6626c205f063b05885a6975ea5382de16410c13ac0916d5e1ce44e7d0dfcd0e7bcb0c8beb016ae883bd424e89953eb0468ceb353a591c19ebea276657403919b6179f256e2b246048bbdc42cbf77990ec28ca96f49b1459561b6bcf574f9f8236b1bd490e44788819357b48f302c7534042d6c156e37d1aa75c096e28acf071d1a07048e1c18feb8c94b5b269bc5a0465f0cab6cc2dfc8f23942b184793bf32274316de8492a725283bbf226b04fb58a787dd6e5fa382d76b797d264dab8eac64c307b32727fa9aecfd9637594c671f1d6edbb6a8eae4d7bf1b770d280f631d7d9776f35ec127d54a1024e62d54db950140e321cf9c1f80720227eb5303ff4efdcd9da3d59d696831be2a6e72e29475e0fe23b58f5796ef8761b91b3ec7384f2b8461ed9ea5057cae0f0f44ae268e90f59237c0dbab3844f76e20e69feaae59333a15238b17d9fef7629ef1b550d828ecdd6f275b0f899580e96dae189bf92688e1646b3d538bb3f2db838080753db951c398bc538cb3c963eed6f2971d170a05e3f9dcbba3cc982bb93f2fe0b73406e0eaf64a5d1d34ebe8716e8c1ef86c38d9fc2b2d608b0cff499f26597d80ec71b5ffe26ab2b48997f77ed0b24a36bd5bf793d989cd5c805835e8ce3c44171431202169f370fa05c5993ad238b0afc2db56cd2ddc7a8dd235b06b1cc4f36c3f4705fa9d04ed2f310572226e414c517951909b78eeb0bfcec29e50abcffd93fac7da54cb46cb8ea758717a6e1be61915a239a24493ade01012aa0317c36d5f21b049f2c080dd32e350cf64b7205b8de820d9d2d912580a06924b74f7d83749b3b6f3c2ceada5e58559c50281fbb7ea736982649056bbead98d2c36a97edd61510b4560e092755f7b855672de40b32f8fad90c61898af7591611e90c9387ca86ae436d0bb3f171e65c335caf206afdc5fa9c3b7c640a8b909abf9c7d07b14ed42fb5cedcefe7eda26a5eb2009b856792cf9cec611c29431f82add945ba7944212c5922fb0550c5887c119910297c64e35bf8f4c4f45a874e8bdb117b50d4699536c4c9c6a730129c39b59069ad77ce38c525ea089b361ad6c64f0fe370d61e7babe293bd02eb57e959905b86d04ff82e4c7b29f1679a1aa27e0af298ccdd2f99e78f41115ef02a06eef9efce2bcd59caeff2859b33c72cf9eb502559e0d725842bf0d0923a65883ab80a83d035713a75ca95b116c4518f45f0d4bc71a7ad9a6d3339897b8e400d576fdede8bf9e963ae625be6f4ec1d1ccae7d54f5f1d1ef819031053f0a16b6397bd70508ff94dd75f177970b4d174845c26638f34c786d35f21b94f654c7be8d9356bca063a554e771dfaf801c668705b326bff2ad889a4b90b18f5c2f1228cd283072eb3c3c2093a5fc9ca30716f6f59539039b5b9f95376a8da40e9f0aea857ce4901624c563ba1f718975d9acdfe0e083718d1bd4d0a1b222ab34a093e13ac2bc0b5c2872ae7a1bcc1903415804d5b681807893b3128cf51811af602977099f} := by
  refine ⟨?v,?cert⟩
  case cert => conv_rhs => whnf
def signs4900517 := seed4900517.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def factor4900517 := bigFactor 4900517 signs4900517 (by norm_num1) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by rw [← OMA.QuadraticChallenger.BitSelection.fastDoubles_eq (by decide : 4900517 ≤ span (cover 4900517))]; decide +kernel)
end OMA.QuadraticChallenger.ExceptionalRows
end

section
open OMA.QuadraticChallenger.IntervalScan
open Finset OMA.QuadraticRecord OMA.QuadraticRecord.Binary OMA.S_oeis_a394750
namespace OMA.QuadraticChallenger.ExceptionalRows
def xs38503 : List Factor := [factor233,factor661]
def r38503 : Row := ⟨38503,154013,2,64,xs38503,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan38503 : r38503.Read 1 154013 ⟨0,0,2271,19293757,70798400846757,71259339305631⟩ := by
  have part0 : r38503.Read 1 154013 ⟨0,0,2271,19293757,70798400846757,71259339305631⟩ := certified (.join (.join (.join (.join (.join (.join (.block 4096 12) (.block 4096 12)) (.block 8192 13)) (.block 16384 14)) (.block 32768 15)) (.block 65536 16)) (.block 22941 17))
  exact part0
theorem prod38503 :
    let u := qFast prime20 (crop (maskOf 20000 xs38503) 20001) 15
    459216108678105*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 459216108680366*u.2 := by decide +kernel
theorem upper38503 : hardyLittlewoodConst 38503 ≤ (6497327:ℝ)/1000000 := by
  have H : (0:ℝ) ≤ hardyLittlewoodConst 38503 ∧ hardyLittlewoodConst 38503 ≤ (6497327:ℝ)/1000000 := by
    apply checked_record (k:=38503) (D:=154013) (T:=2) (P:=20000) (E:=15) (pr:=prime20)
      (l:=(70741163747725:ℝ)/scale) (u:=(71316576404663:ℝ)/scale)
      xs38503 ⟨19251,rfl⟩ rfl rfl scan38503 (by decide) (by decide) prime20_ok
      459216108678105 459216108680366 prod38503
    all_goals norm_num [scale]
  exact H.2
theorem original38503 : hardyLittlewoodConst 38503 ≤ hardyLittlewoodConst ((candidates.filter (·≤38503)).sup id) := by
  rw [show (candidates.filter (·≤38503)).sup id=23929 by decide +kernel]
  exact upper38503.trans interval23929.1
def xs58549 : List Factor := [factor234197]
def r58549 : Row := ⟨58549,234197,2,64,xs58549,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan58549 : r58549.Read 1 234197 ⟨0,0,2522,33219368,67962411963068,68451710858182⟩ := by
  have part0 : r58549.Read 1 234197 ⟨0,0,2522,33219368,67962411963068,68451710858182⟩ := certified (.join (.join (.join (.join (.join (.join (.block 4096 12) (.block 4096 12)) (.block 8192 13)) (.block 16384 14)) (.block 32768 15)) (.block 65536 16)) (.block 103125 17))
  exact part0
theorem prod58549 :
    let u := qFast prime20 (crop (maskOf 20000 xs58549) 20001) 15
    459718540885741*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 459718540888004*u.2 := by decide +kernel
theorem upper58549 : hardyLittlewoodConst 58549 ≤ (6782339:ℝ)/1000000 := by
  have H : (0:ℝ) ≤ hardyLittlewoodConst 58549 ∧ hardyLittlewoodConst 58549 ≤ (6782339:ℝ)/1000000 := by
    apply checked_record (k:=58549) (D:=234197) (T:=2) (P:=20000) (E:=15) (pr:=prime20)
      (l:=(67919792720266:ℝ)/scale) (u:=(68494330100984:ℝ)/scale)
      xs58549 ⟨29274,rfl⟩ rfl rfl scan58549 (by decide) (by decide) prime20_ok
      459718540885741 459718540888004 prod58549
    all_goals norm_num [scale]
  exact H.2
theorem original58549 : hardyLittlewoodConst 58549 ≤ hardyLittlewoodConst ((candidates.filter (·≤58549)).sup id) := by
  rw [show (candidates.filter (·≤58549)).sup id=56269 by decide +kernel]
  exact upper58549.trans interval56269.1
def xs67159 : List Factor := [factor268637]
def r67159 : Row := ⟨67159,268637,4,128,xs67159,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan67159 : r67159.Read 1 268637 ⟨0,0,2100,36297800,67896353253290,68006925681032⟩ := by
  have part0 : r67159.Read 1 268637 ⟨0,0,2100,36297800,67896353253290,68006925681032⟩ := certified (.join (.join (.join (.join (.join (.join (.join (.join (.join (.join (.block 512 9) (.block 512 9)) (.block 1024 10)) (.block 2048 11)) (.block 4096 12)) (.block 8192 13)) (.block 16384 14)) (.block 32768 15)) (.block 65536 16)) (.block 131072 17)) (.block 6493 17))
  exact part0
theorem prod67159 :
    let u := qFast prime20 (crop (maskOf 20000 xs67159) 20001) 15
    460203323188870*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 460203323191133*u.2 := by decide +kernel
theorem upper67159 : hardyLittlewoodConst 67159 ≤ (6782339:ℝ)/1000000 := by
  have H : (0:ℝ) ≤ hardyLittlewoodConst 67159 ∧ hardyLittlewoodConst 67159 ≤ (6782339:ℝ)/1000000 := by
    apply checked_record (k:=67159) (D:=268637) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
      (l:=(67887504802449:ℝ)/scale) (u:=(68015774131873:ℝ)/scale)
      xs67159 ⟨33579,rfl⟩ rfl rfl scan67159 (by decide) (by decide) prime20_ok
      460203323188870 460203323191133 prod67159
    all_goals norm_num [scale]
  exact H.2
theorem original67159 : hardyLittlewoodConst 67159 ≤ hardyLittlewoodConst ((candidates.filter (·≤67159)).sup id) := by
  rw [show (candidates.filter (·≤67159)).sup id=56269 by decide +kernel]
  exact upper67159.trans interval56269.1
def xs70003 : List Factor := [factor280013]
def r70003 : Row := ⟨70003,280013,2,64,xs70003,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan70003 : r70003.Read 1 280013 ⟨0,0,4160,48066656,68163169708252,68665056366148⟩ := by
  have part0 : r70003.Read 1 280013 ⟨0,0,4160,48066656,68163169708252,68665056366148⟩ := certified (.join (.join (.join (.join (.join (.join (.join (.block 4096 12) (.block 4096 12)) (.block 8192 13)) (.block 16384 14)) (.block 32768 15)) (.block 65536 16)) (.block 131072 17)) (.block 17869 17))
  exact part0
theorem prod70003 :
    let u := qFast prime20 (crop (maskOf 20000 xs70003) 20001) 15
    460226507763771*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 460226507766035*u.2 := by decide +kernel
theorem upper70003 : hardyLittlewoodConst 70003 ≤ (6782339:ℝ)/1000000 := by
  have H : (0:ℝ) ≤ hardyLittlewoodConst 70003 ∧ hardyLittlewoodConst 70003 ≤ (6782339:ℝ)/1000000 := by
    apply checked_record (k:=70003) (D:=280013) (T:=2) (P:=20000) (E:=15) (pr:=prime20)
      (l:=(68120031212780:ℝ)/scale) (u:=(68708194861620:ℝ)/scale)
      xs70003 ⟨35001,rfl⟩ rfl rfl scan70003 (by decide) (by decide) prime20_ok
      460226507763771 460226507766035 prod70003
    all_goals norm_num [scale]
  exact H.2
theorem original70003 : hardyLittlewoodConst 70003 ≤ hardyLittlewoodConst ((candidates.filter (·≤70003)).sup id) := by
  rw [show (candidates.filter (·≤70003)).sup id=56269 by decide +kernel]
  exact upper70003.trans interval56269.1
def xs73039 : List Factor := [factor292157]
def r73039 : Row := ⟨73039,292157,4,128,xs73039,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan73039 : r73039.Read 1 292157 ⟨0,0,2224,47242282,68071687516284,68184925174024⟩ := by
  have part0 : r73039.Read 1 292157 ⟨0,0,2224,47242282,68071687516284,68184925174024⟩ := certified (.join (.join (.join (.join (.join (.join (.join (.join (.join (.join (.block 512 9) (.block 512 9)) (.block 1024 10)) (.block 2048 11)) (.block 4096 12)) (.block 8192 13)) (.block 16384 14)) (.block 32768 15)) (.block 65536 16)) (.block 131072 17)) (.block 30013 17))
  exact part0
theorem prod73039 :
    let u := qFast prime20 (crop (maskOf 20000 xs73039) 20001) 15
    460434138112895*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 460434138115159*u.2 := by decide +kernel
theorem upper73039 : hardyLittlewoodConst 73039 ≤ (6782339:ℝ)/1000000 := by
  have H : (0:ℝ) ≤ hardyLittlewoodConst 73039 ∧ hardyLittlewoodConst 73039 ≤ (6782339:ℝ)/1000000 := by
    apply checked_record (k:=73039) (D:=292157) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
      (l:=(68061950700143:ℝ)/scale) (u:=(68194661990165:ℝ)/scale)
      xs73039 ⟨36519,rfl⟩ rfl rfl scan73039 (by decide) (by decide) prime20_ok
      460434138112895 460434138115159 prod73039
    all_goals norm_num [scale]
  exact H.2
theorem original73039 : hardyLittlewoodConst 73039 ≤ hardyLittlewoodConst ((candidates.filter (·≤73039)).sup id) := by
  rw [show (candidates.filter (·≤73039)).sup id=56269 by decide +kernel]
  exact upper73039.trans interval56269.1
def xs152839 : List Factor := [factor331,factor1847]
def r152839 : Row := ⟨152839,611357,2,64,xs152839,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan152839 : r152839.Read 1 611357 ⟨0,0,5084,156935999,64662351089838,65212148745834⟩ := by
  have part0 : r152839.Read 1 524288 ⟨-96,-1541392,5084,156935999,64588061050044,65132807384012⟩ := certified (.join (.join (.join (.join (.join (.join (.join (.block 4096 12) (.block 4096 12)) (.block 8192 13)) (.block 16384 14)) (.block 32768 15)) (.block 65536 16)) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part1 : r152839.Read 524289 87069 ⟨96,9900016,4409,27037307,74290039794,79341361822⟩ := r152839.check 17 (by decide +kernel)
  exact (r152839.glue part0 part1)
theorem prod152839 :
    let u := qFast prime20 (crop (maskOf 20000 xs152839) 20001) 15
    460923207978814*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 460923207981075*u.2 := by decide +kernel
theorem upper152839 : hardyLittlewoodConst 152839 ≤ (7205943:ℝ)/1000000 := by
  have H : (0:ℝ) ≤ hardyLittlewoodConst 152839 ∧ hardyLittlewoodConst 152839 ≤ (7205943:ℝ)/1000000 := by
    apply checked_record (k:=152839) (D:=611357) (T:=2) (P:=20000) (E:=15) (pr:=prime20)
      (l:=(64632804216335:ℝ)/scale) (u:=(65241695619337:ℝ)/scale)
      xs152839 ⟨76419,rfl⟩ rfl rfl scan152839 (by decide) (by decide) prime20_ok
      460923207978814 460923207981075 prod152839
    all_goals norm_num [scale]
  exact H.2
theorem original152839 : hardyLittlewoodConst 152839 ≤ hardyLittlewoodConst ((candidates.filter (·≤152839)).sup id) := by
  rw [show (candidates.filter (·≤152839)).sup id=90073 by decide +kernel]
  exact upper152839.trans interval90073.1
def xs195499 : List Factor := [factor781997]
def r195499 : Row := ⟨195499,781997,4,128,xs195499,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan195499 : r195499.Read 1 781997 ⟨0,0,5392,345019878,62896428880337,63028944158307⟩ := by
  have part0 : r195499.Read 1 524288 ⟨-520,36996420,3846,345019878,62430973445892,62552860380440⟩ := certified (.join (.join (.join (.join (.join (.join (.join (.join (.join (.join (.block 512 9) (.block 512 9)) (.block 1024 10)) (.block 2048 11)) (.block 4096 12)) (.block 8192 13)) (.block 16384 14)) (.block 32768 15)) (.block 65536 16)) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part1 : r195499.Read 524289 257709 ⟨520,97012260,4872,116838648,465455434445,476083777867⟩ := certified (.join (.block 131072 17) (.block 126637 17))
  exact (r195499.glue part0 part1)
theorem prod195499 :
    let u := qFast prime20 (crop (maskOf 20000 xs195499) 20001) 15
    461090758406138*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 461090758408401*u.2 := by decide +kernel
theorem upper195499 : hardyLittlewoodConst 195499 ≤ (7333791:ℝ)/1000000 := by
  have H : (0:ℝ) ≤ hardyLittlewoodConst 195499 ∧ hardyLittlewoodConst 195499 ≤ (7333791:ℝ)/1000000 := by
    apply checked_record (k:=195499) (D:=781997) (T:=4) (P:=20000) (E:=15) (pr:=prime20)
      (l:=(62886503358800:ℝ)/scale) (u:=(63038869679844:ℝ)/scale)
      xs195499 ⟨97749,rfl⟩ rfl rfl scan195499 (by decide) (by decide) prime20_ok
      461090758406138 461090758408401 prod195499
    all_goals norm_num [scale]
  exact H.2
theorem original195499 : hardyLittlewoodConst 195499 ≤ hardyLittlewoodConst ((candidates.filter (·≤195499)).sup id) := by
  rw [show (candidates.filter (·≤195499)).sup id=169933 by decide +kernel]
  exact upper195499.trans interval169933.1
def xs244843 : List Factor := [factor979373]
def r244843 : Row := ⟨244843,979373,2,64,xs244843,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan244843 : r244843.Read 1 979373 ⟨0,0,5248,344751440,62051773022701,62607679826425⟩ := by
  have part0 : r244843.Read 1 524288 ⟨116,84290972,5162,204426826,62202958324616,62745645021020⟩ := certified (.join (.join (.join (.join (.join (.join (.join (.block 4096 12) (.block 4096 12)) (.block 8192 13)) (.block 16384 14)) (.block 32768 15)) (.block 65536 16)) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part1 : r244843.Read 524289 455085 ⟨-116,-137080832,5132,207670608,-151185301915,-137965194595⟩ := certified (.join (.join (.block 131072 17) (.block 131072 17)) (.join (.block 131072 17) (.block 61869 17)))
  exact (r244843.glue part0 part1)
theorem prod244843 :
    let u := qFast prime20 (crop (maskOf 20000 xs244843) 20001) 15
    461335300787571*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 461335300789834*u.2 := by decide +kernel
theorem upper244843 : hardyLittlewoodConst 244843 ≤ (7487388:ℝ)/1000000 := by
  have H : (0:ℝ) ≤ hardyLittlewoodConst 244843 ∧ hardyLittlewoodConst 244843 ≤ (7487388:ℝ)/1000000 := by
    apply checked_record (k:=244843) (D:=979373) (T:=2) (P:=20000) (E:=15) (pr:=prime20)
      (l:=(62026480685084:ℝ)/scale) (u:=(62632972164042:ℝ)/scale)
      xs244843 ⟨122421,rfl⟩ rfl rfl scan244843 (by decide) (by decide) prime20_ok
      461335300787571 461335300789834 prod244843
    all_goals norm_num [scale]
  exact H.2
theorem original244843 : hardyLittlewoodConst 244843 ≤ hardyLittlewoodConst ((candidates.filter (·≤244843)).sup id) := by
  rw [show (candidates.filter (·≤244843)).sup id=211999 by decide +kernel]
  exact upper244843.trans interval211999.1
def xs455473 : List Factor := [factor1821893]
def r455473 : Row := ⟨455473,1821893,2,64,xs455473,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan455473 : r455473.Read 1 1821893 ⟨0,0,6014,633035528,59010760703277,59568893621429⟩ := by
  have part0 : r455473.Read 1 524288 ⟨566,86154612,5210,140945050,59334593196366,59876346908780⟩ := certified (.join (.join (.join (.join (.join (.join (.join (.block 4096 12) (.block 4096 12)) (.block 8192 13)) (.block 16384 14)) (.block 32768 15)) (.block 65536 16)) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part1 : r455473.Read 524289 524288 ⟨-628,-165291218,5210,211451262,-299361664085,-286079926135⟩ := certified (.join (.join (.block 131072 17) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part2 : r455473.Read 1048577 524288 ⟨-48,-194761886,5952,367479472,-54104909344,-51544557230⟩ := certified (.join (.join (.block 131072 17) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part3 : r455473.Read 1572865 249029 ⟨110,37050530,4578,58155590,29634080340,30171196014⟩ := certified (.join (.block 131072 17) (.block 117957 17))
  exact (r455473.glue (r455473.glue part0 part1) (r455473.glue part2 part3))
theorem prod455473 :
    let u := qFast prime20 (crop (maskOf 20000 xs455473) 20001) 15
    461491937072930*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 461491937075193*u.2 := by decide +kernel
theorem upper455473 : hardyLittlewoodConst 455473 ≤ (7934606:ℝ)/1000000 := by
  have H : (0:ℝ) ≤ hardyLittlewoodConst 455473 ∧ hardyLittlewoodConst 455473 ≤ (7934606:ℝ)/1000000 := by
    apply checked_record (k:=455473) (D:=1821893) (T:=2) (P:=20000) (E:=15) (pr:=prime20)
      (l:=(58997340416595:ℝ)/scale) (u:=(59582313908111:ℝ)/scale)
      xs455473 ⟨227736,rfl⟩ rfl rfl scan455473 (by decide) (by decide) prime20_ok
      461491937072930 461491937075193 prod455473
    all_goals norm_num [scale]
  exact H.2
theorem original455473 : hardyLittlewoodConst 455473 ≤ hardyLittlewoodConst ((candidates.filter (·≤455473)).sup id) := by
  rw [show (candidates.filter (·≤455473)).sup id=349513 by decide +kernel]
  exact upper455473.trans interval349513.1
def xs842629 : List Factor := [factor3370517]
def r842629 : Row := ⟨842629,3370517,2,64,xs842629,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan842629 : r842629.Read 1 3370517 ⟨0,0,7062,2008606136,56714132451229,57272763502261⟩ := by
  have part0 : r842629.Read 1 524288 ⟨286,-7974024,4996,154115940,56751710756433,57293244995479⟩ := certified (.join (.join (.join (.join (.join (.join (.join (.block 4096 12) (.block 4096 12)) (.block 8192 13)) (.block 16384 14)) (.block 32768 15)) (.block 65536 16)) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part1 : r842629.Read 524289 524288 ⟨526,133339758,5306,178128820,209946122150,223012105440⟩ := certified (.join (.join (.block 131072 17) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part2 : r842629.Read 1048577 524288 ⟨-1010,-164353866,5598,265995086,-260619147984,-258173784066⟩ := certified (.join (.join (.block 131072 17) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part3 : r842629.Read 1572865 524288 ⟨-564,59100544,5240,187965576,-98752905697,-97879996875⟩ := certified (.join (.join (.block 131072 17) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part4 : r842629.Read 2097153 524288 ⟨-12,-40784004,5200,131542922,-4793748498,-4379916802⟩ := certified (.join (.join (.block 131072 17) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part5 : r842629.Read 2621441 524288 ⟨904,336250550,5672,417661454,133336927279,133567577737⟩ := certified (.join (.join (.block 131072 17) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part6 : r842629.Read 3145729 224789 ⟨-130,-11354360,4784,39202786,-16695552454,-16627478652⟩ := certified (.join (.block 131072 17) (.block 93717 17))
  exact (r842629.glue (r842629.glue (r842629.glue part0 part1) (r842629.glue part2 part3)) (r842629.glue (r842629.glue part4 part5) part6))
theorem prod842629 :
    let u := qFast prime20 (crop (maskOf 20000 xs842629) 20001) 15
    461564122733362*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 461564122735625*u.2 := by decide +kernel
theorem upper842629 : hardyLittlewoodConst 842629 ≤ (8196390:ℝ)/1000000 := by
  have H : (0:ℝ) ≤ hardyLittlewoodConst 842629 ∧ hardyLittlewoodConst 842629 ≤ (8196390:ℝ)/1000000 := by
    apply checked_record (k:=842629) (D:=3370517) (T:=2) (P:=20000) (E:=15) (pr:=prime20)
      (l:=(56701690704726:ℝ)/scale) (u:=(57285205248764:ℝ)/scale)
      xs842629 ⟨421314,rfl⟩ rfl rfl scan842629 (by decide) (by decide) prime20_ok
      461564122733362 461564122735625 prod842629
    all_goals norm_num [scale]
  exact H.2
theorem original842629 : hardyLittlewoodConst 842629 ≤ hardyLittlewoodConst ((candidates.filter (·≤842629)).sup id) := by
  rw [show (candidates.filter (·≤842629)).sup id=752293 by decide +kernel]
  exact upper842629.trans interval752293.1
def xs1225129 : List Factor := [factor4900517]
def r1225129 : Row := ⟨1225129,4900517,1,32,xs1225129,rfl,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan1225129 : r1225129.Read 1 4900517 ⟨0,0,7550,3323591518,57180535302690,59452049630938⟩ := by
  have part0 : r1225129.Read 1 524288 ⟨-90,-40096302,5254,158420466,57012288707744,59266693783278⟩ := certified (.join (.join (.block 131072 17) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part1 : r1225129.Read 524289 524288 ⟨882,142508424,6078,338687160,286188760882,299185188740⟩ := certified (.join (.join (.block 131072 17) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part2 : r1225129.Read 1048577 524288 ⟨304,61566376,5042,152596580,63864494255,66261243423⟩ := certified (.join (.join (.block 131072 17) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part3 : r1225129.Read 1572865 524288 ⟨-980,-145464666,5520,259449278,-141309334633,-140471734087⟩ := certified (.join (.join (.block 131072 17) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part4 : r1225129.Read 2097153 524288 ⟨148,-78557344,5626,266298714,11318905196,11706287412⟩ := certified (.join (.join (.block 131072 17) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part5 : r1225129.Read 2621441 524288 ⟨-1384,-318873420,5786,351289270,-134020761441,-133810435165⟩ := certified (.join (.join (.block 131072 17) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part6 : r1225129.Read 3145729 524288 ⟨74,57029390,5072,148709314,6793301423,6920078907⟩ := certified (.join (.join (.block 131072 17) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part7 : r1225129.Read 3670017 524288 ⟨718,282026530,6124,407435452,53038990858,53121254246⟩ := certified (.join (.join (.block 131072 17) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part8 : r1225129.Read 4194305 524288 ⟨242,186880974,5360,235292448,17021532146,17077921204⟩ := certified (.join (.join (.block 131072 17) (.block 131072 17)) (.join (.block 131072 17) (.block 131072 17)))
  have part9 : r1225129.Read 4718593 181925 ⟨86,34300596,4822,62555116,5350706260,5366042980⟩ := certified (.join (.block 131072 17) (.block 50853 17))
  exact (r1225129.glue (r1225129.glue (r1225129.glue (r1225129.glue part0 part1) (r1225129.glue part2 part3)) (r1225129.glue (r1225129.glue part4 part5) (r1225129.glue part6 part7))) (r1225129.glue part8 part9))
theorem prod1225129 :
    let u := qFast prime20 (crop (maskOf 20000 xs1225129) 20001) 15
    461277600619223*u.2 ≤ scale*u.1 ∧ scale*u.1 ≤ 461277600621486*u.2 := by decide +kernel
theorem upper1225129 : hardyLittlewoodConst 1225129 ≤ (8196390:ℝ)/1000000 := by
  have H : (0:ℝ) ≤ hardyLittlewoodConst 1225129 ∧ hardyLittlewoodConst 1225129 ≤ (8196390:ℝ)/1000000 := by
    apply checked_record (k:=1225129) (D:=4900517) (T:=1) (P:=20000) (E:=15) (pr:=prime20)
      (l:=(57141580288423:ℝ)/scale) (u:=(59491004645205:ℝ)/scale)
      xs1225129 ⟨612564,rfl⟩ rfl rfl scan1225129 (by decide) (by decide) prime20_ok
      461277600619223 461277600621486 prod1225129
    all_goals norm_num [scale]
  exact H.2
theorem original1225129 : hardyLittlewoodConst 1225129 ≤ hardyLittlewoodConst ((candidates.filter (·≤1225129)).sup id) := by
  rw [show (candidates.filter (·≤1225129)).sup id=752293 by decide +kernel]
  exact upper1225129.trans interval752293.1
def exceptions : Finset ℕ := {38503,58549,67159,70003,73039,152839,195499,244843,455473,842629,1225129}
theorem original {k : ℕ} (hk : k∈exceptions) : hardyLittlewoodConst k ≤ hardyLittlewoodConst ((candidates.filter (·≤k)).sup id) := by
  simp only [exceptions,mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [original38503,original58549,original67159,original70003,original73039,original152839,original195499,original244843,original455473,original842629,original1225129]
end OMA.QuadraticChallenger.ExceptionalRows
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750
open OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.NegativeThird
def bitset : List ℕ → ℕ
  | [] => 0
  | i::is => (1 <<< i) ||| bitset is
theorem bitset_on (is : List ℕ) (j : ℕ) : (bitset is).testBit j = decide (j∈is) := by
  induction is with
  | nil => simp [bitset]
  | cons i is ih =>
    simp [bitset,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,ih,eq_comm]
end OMA.QuadraticChallenger.NegativeThird
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750
open OMA.QuadraticChallenger.Charts OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.NegativeWideRows
open NegativeThird (w part x)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem mass13 : sumTree (w 268435456 13) 0 13=911142880 := by decide +kernel
end OMA.QuadraticChallenger.NegativeWideRows
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750
open OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.NegativeStage
open NegativeThird (part w k)
theorem subblocks (f : ℕ → ℕ) (s h b : ℕ) :
    (∑ r ∈ range b, sumTree f (s+r*2^h) h)=∑ i ∈ range (b*2^h),f (s+i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,Nat.succ_mul,sum_range_add,ih,sumTree_eq]
    simp only [Nat.add_assoc]
def inc (j : ℕ) := (candidates.filter (·≤k j)).sup id
end OMA.QuadraticChallenger.NegativeStage
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750
open OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.NegativeStage
def records : List (ℕ × ℕ) := [(1,3517094),(43,4062150),(73,4861067),(109,5575223),(283,5888412),(619,6233707),(2293,6244650),(6163,6318178),(7759,6382547),(23929,6497327),(42739,6653037),(56269,6782339),(82009,6965762),(90073,7205943),(153409,7208285),(169933,7333791),(211999,7487388),(249439,7569901),(321889,7593116),(328063,7862567),(349513,7934606),(501229,8004817),(752293,8196390),(1354363,8648811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem earlier_bound_aux : ∀ u c, u≠1354363 → (u,c)∈records → (c:ℝ)/1000000≤hardyLittlewoodConst u := by
  intro u c ne h
  simp only [records,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  exacts [interval1.1,interval43.1,interval73.1,interval109.1,interval283.1,interval619.1,interval2293.1,interval6163.1,interval7759.1,interval23929.1,interval42739.1,interval56269.1,interval82009.1,interval90073.1,interval153409.1,interval169933.1,interval211999.1,interval249439.1,interval321889.1,interval328063.1,interval349513.1,interval501229.1,interval752293.1,False.elim (ne rfl)]

theorem earlier_bound {k u c : ℕ} (hk : k≤1354363)
    (hu : (candidates.filter (·≤k)).sup id = u) (hr : (u,c) ∈ records)
    (h : (c:ℝ)/1000000≤hardyLittlewoodConst u → hardyLittlewoodConst k≤hardyLittlewoodConst u) :
    hardyLittlewoodConst k≤hardyLittlewoodConst u := by
  by_cases he : u=1354363
  · have below : u≤k := hu ▸ Finset.sup_le (fun a ha => (Finset.mem_filter.mp ha).2)
    have same : k=u := by omega
    exact le_of_eq (congrArg hardyLittlewoodConst same)
  · exact h (earlier_bound_aux _ _ he hr)
end OMA.QuadraticChallenger.NegativeStage
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750
open OMA.QuadraticChallenger.Charts OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.Unified
def coarse (u : ℕ) := ([1600000,1111112,1306123,1428572,1058202,1422223,1587302,1000000,1333334,1632654,1015874,1410935,1500000,952381,1481482,1600000,1088436,1269842,1428572,1111112,1354498,1666667,1000000,1306123,1587302,1015874,1481482,1428572,1000000,1481482,1567347,1058202,1269842,1500000,1058202,1422223,1666667,979592,1269842,1587302,1066667,1410935,1500000,1000000,1451248,1523810,1058202,1333334,1428572,1111112,1422223,1632654,952381,1269842,1666667,1015874,1481482,1500000,979592,1410935,1523810,1111112,1269842,1500000,1111112,1393198,1587302,952381,1333334,1587302,1066667,1481482,1469388,952381,1410935,1600000,1058202,1333334,1500000,1088436,1354498,1587302,1000000,1269842,1666667,1066667,1451248,1428572,952381,1481482,1523810,1111112,1333334,1469388,1058202,1354498,1666667,952381,1333334,1666667,1044898,1410935,1428572,1000000,1410935] : List ℕ)[u%105]?.getD 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem caps : ∀ u : Fin 105, 0<coarse u ∧ capProd u≤(coarse u:ℚ)/1000000 := by decide +kernel
theorem coarse_bound (u : ℕ) : (∏' n,selected (2*u+1) n)≤(coarse u:ℝ)/1000000 := by
  have hc := (caps ⟨u%105,Nat.mod_lt _ (by decide)⟩).2
  change capProd (u%105)≤(coarse (u%105):ℚ)/1000000 at hc
  rw [show coarse (u%105)=coarse u by simp [coarse]] at hc
  have z := (Rat.cast_le (K:=ℝ)).mpr hc
  norm_num at z
  exact (qUpper u).trans z
abbrev Band := Nat × Nat × Nat × Nat
def inc (u : ℕ) := (candidates.filter (·≤2*u+1)).sup id
theorem inc_mono : Monotone inc := by
  intro a b h;apply sup_mono;intro x hx
  obtain ⟨hx,le⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,by omega⟩
def splitInterval (hi c : ℕ) : ℕ → ℕ → List Band
  | 0,_ => []
  | f+1,lo => if hi≤lo then [] else
      let last := min hi (2048*(lo/2048+1))
      (lo,last,(8*(last-1)+5).sqrt+1,c)::splitInterval hi c f last
def fromRecords : List (ℕ × ℕ) → List Band
  | [] => []
  | (k,c)::rest =>
    let hi := (rest.head?.map Prod.fst).getD 1354365
    splitInterval ((hi-1)/2) c 332 ((k-1)/2) ++ fromRecords rest
def bands := fromRecords NegativeStage.records
def safe (b : Band) := b.1<b.2.1 ∧ 8*(b.2.1-1)+5≤b.2.2.1^2 ∧ 0<b.2.2.2 ∧
  inc b.1=inc (b.2.1-1) ∧ (inc b.1,b.2.2.2)∈NegativeStage.records
instance (b : Band) : Decidable (safe b) := by unfold safe;infer_instance
def adjacent (stop : ℕ) (lo : ℕ) : List Band → Bool
  | [] => lo==stop
  | b::bs => lo==b.1 && adjacent stop b.2.1 bs
theorem cover {stop u : ℕ} {bs : List Band} {lo : ℕ} (h : adjacent stop lo bs=true)
    (l : lo≤u) (r : u<stop) : ∃ b∈bs,b.1≤u ∧ u<b.2.1 := by
  induction bs generalizing lo with
  | nil => have := beq_iff_eq.mp h;omega
  | cons b bs ih =>
    simp only [adjacent,Bool.and_eq_true,beq_iff_eq] at h
    by_cases hit : u<b.2.1
    · exact ⟨b,List.mem_cons_self,by omega,hit⟩
    · obtain ⟨a,ha,z⟩ := ih h.2 (by omega)
      exact ⟨a,List.mem_cons_of_mem _ ha,z⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem partition : adjacent 677182 0 bands=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem ordered : bands.Pairwise (fun a b => a.2.1≤b.1) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem calibrated : ∀ b∈bands,safe b := by decide +kernel
end OMA.QuadraticChallenger.Unified
end

section
open OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.BinaryWords
abbrev B : ℕ := 2^32
def W (n : ℕ) (f : ℕ → ℕ) := word B f 0 n
def Small (f : ℕ → ℕ) := ∀ j,f j<B
def ones (n : ℕ) := W n (fun _ => 1)
theorem bit (n u : ℕ) (f : ℕ → ℕ) (hf : Small f) :
    (W n f).testBit u = (decide (u/32<n) && (f (u/32)).testBit (u%32)) := by
  by_cases h : u/32<n
  · have hd := congrArg (fun a : ℕ => a.testBit (u%32)) (digit (t:=0) (b:=B) (by decide) f hf h)
    simp only [B,←pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,zero_add,
      Nat.mod_lt u (by decide : 0<32),decide_true,Bool.true_and] at hd
    simpa only [W,show u%32+32*(u/32)=u by omega,h,decide_true,Bool.true_and] using hd
  · simp only [h,decide_false,Bool.false_and]
    apply Nat.testBit_lt_two_pow
    have bound := word_lt (b:=B) (by decide) f hf 0 n
    exact bound.trans_le (by rw [←pow_mul];apply Nat.pow_le_pow_right (by decide);omega)
theorem w_and (n : ℕ) {f g : ℕ → ℕ} (hf : Small f) (hg : Small g) :
    W n f &&& W n g=W n (fun j => f j &&& g j) := by
  apply Nat.eq_of_testBit_eq;intro u
  simp only [Nat.testBit_and,bit n u f hf,bit n u g hg,bit n u _ (fun j => Nat.and_lt_two_pow _ (hg j))]
  cases decide (u/32<n) <;> simp
theorem w_xor (n : ℕ) {f g : ℕ → ℕ} (hf : Small f) (hg : Small g) :
    W n f ^^^ W n g=W n (fun j => f j ^^^ g j) := by
  apply Nat.eq_of_testBit_eq;intro u
  simp only [Nat.testBit_xor,bit n u f hf,bit n u g hg,bit n u _ (fun j => Nat.xor_lt_two_pow (hf j) (hg j))]
  cases decide (u/32<n) <;> simp
theorem w_sub (n : ℕ) (f g : ℕ → ℕ) (le : ∀ j,g j≤f j) :
    W n f-W n g=W n (fun j => f j-g j) := by
  have iden : f=(fun j => (f j-g j)+g j) := funext fun j => (Nat.sub_add_cancel (le j)).symm
  conv_lhs => lhs;rw [iden]
  simp only [W,word_sum,Nat.add_sub_cancel]
def bits (o x k : ℕ) := (x >>> k) &&& o
theorem bits_eq (n k : ℕ) (hk : k<32) (f : ℕ → ℕ) (hf : Small f) :
    bits (ones n) (W n f) k=W n (fun j => ((f j).testBit k).toNat) := by
  apply Nat.eq_of_testBit_eq;intro u
  have small (j : ℕ) : ((f j).testBit k).toNat<B := by cases (f j).testBit k <;> decide
  simp only [bits,ones,Nat.testBit_and,Nat.testBit_shiftRight,bit n u _ small,
    bit n u (fun _ => 1) (fun _ => (by decide : 1<B)),bit n (k+u) f hf]
  by_cases hu : u%32=0
  · rw [show (k+u)/32=u/32 by omega,show (k+u)%32=k by omega,hu]
    cases decide (u/32<n) <;> cases (f (u/32)).testBit k <;> decide
  · have o : (1:ℕ).testBit (u%32)=false := by
      rw [Nat.testBit_lt_two_pow];exact Nat.one_lt_two_pow (by omega)
    rw [o]
    cases (f (u/32)).testBit k <;> simp [o]
end OMA.QuadraticChallenger.BinaryWords
end

section
namespace OMA.QuadraticChallenger.BinaryWords
open Packed
abbrev fl (p : ℕ → Bool) := fun j => (p j).toNat
def Flag (n : ℕ) (p : ℕ → Bool) := W n (fl p)
theorem fl_small (p : ℕ → Bool) : Small (fl p) := by intro j;cases h : p j <;> simp [fl,h,B]
theorem not_word (n : ℕ) (p : ℕ → Bool) : ones n ^^^ Flag n p=Flag n (fun j => !p j) := by
  rw [ones,Flag,w_xor _ (fun _ => (by decide : 1<B)) (fl_small p)]
  apply congrArg (W n);funext j;cases h : p j <;> simp [fl,h]
theorem and_flag (n : ℕ) (p z : ℕ → Bool) : Flag n p &&& Flag n z=Flag n (fun j => p j && z j) := by
  rw [Flag,Flag,w_and _ (fl_small p) (fl_small z)]
  apply congrArg (W n);funext j;cases h : p j <;> cases g : z j <;> simp [fl,h,g]
theorem xor_flag (n : ℕ) (p z : ℕ → Bool) : Flag n p ^^^ Flag n z=Flag n (fun j => p j ^^ z j) := by
  rw [Flag,Flag,w_xor _ (fl_small p) (fl_small z)]
  apply congrArg (W n);funext j;cases h : p j <;> cases g : z j <;> simp [fl,h,g]
theorem ones_scale (n c : ℕ) : c*ones n=W n (fun _ => c) := by
  simpa [ones,W] using (word_scale B c 0 n (fun _ => 1)).symm
def fill (v : ℕ) := (v <<< 32)-v
theorem fill_flag (n : ℕ) (p : ℕ → Bool) :
    fill (Flag n p)=W n (fun j => if p j then B-1 else 0) := by
  have hm : fill (Flag n p)=(B-1)*Flag n p := by
    rw [fill,Nat.shiftLeft_eq,Nat.mul_comm,Nat.sub_mul,Nat.one_mul]
  rw [hm,Flag,W,←word_scale]
  apply congrArg (fun f => word B f 0 n);funext j;cases h : p j <;> simp [fl,h]
theorem gate (n : ℕ) (f : ℕ → ℕ) (hf : Small f) (p : ℕ → Bool) :
    W n f &&& fill (Flag n p)=W n (fun j => if p j then f j else 0) := by
  rw [fill_flag,w_and _ hf (fun j => by split <;> decide)]
  apply congrArg (W n);funext j;cases h : p j
  · simp
  · simp only [if_true]
    exact (Nat.and_two_pow_sub_one_eq_mod (f j) 32).trans (Nat.mod_eq_of_lt (hf j))
def ge (o a b : ℕ) := bits o (a+(o <<< 31)-b) 31
theorem ge_scalar (a b : ℕ) (ha : a<2147483648) (hb : b<2147483648) :
    (a+2147483648-b).testBit 31=decide (b≤a) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : b≤a
  · have v : (a+2147483648-b)/2147483648=1 := by omega
    simp only [show 2^31=2147483648 by decide,v,h,decide_true]
  · simp only [show 2^31=2147483648 by decide,Nat.div_eq_of_lt (by omega : a+2147483648-b<2147483648),h,decide_false];decide
theorem ge_eq (n : ℕ) (a b : ℕ → ℕ) (ha : ∀ j,a j<2^31) (hb : ∀ j,b j<2^31) :
    ge (ones n) (W n a) (W n b)=Flag n (fun j => decide (b j≤a j)) := by
  let v := fun j => a j+2147483648
  let z := fun j => v j-b j
  have sh : ones n <<< 31=W n (fun _ => 2147483648) := by
    calc
      _ = 2147483648*ones n := (Nat.shiftLeft_eq _ _).trans (Nat.mul_comm ..)
      _ = _ := ones_scale n _
  have vp : W n a+W n (fun _ => 2147483648)=W n v := (word_sum B 0 n a (fun _ => 2147483648)).symm
  have zb : Small z := by intro j;have h := ha j;dsimp only [z,v,B];omega
  have sub : W n v-W n b=W n z := w_sub n v b (fun j => by have h := hb j;dsimp only [v];omega)
  unfold ge;rw [sh,vp,sub,bits_eq n 31 (by decide) z zb]
  apply congrArg (W n);funext j
  exact congrArg Bool.toNat (ge_scalar (a j) (b j) (ha j) (hb j))
theorem bit_zero (n : ℕ) (f : ℕ → ℕ) (hf : Small f) :
    W n f &&& ones n=Flag n (fun j => decide (f j%2=1)) := by
  have h := bits_eq n 0 (by decide) f hf
  simpa only [bits,Nat.shiftRight_zero,Flag,fl,Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one] using h
end OMA.QuadraticChallenger.BinaryWords
end

section
namespace OMA.QuadraticChallenger.BinarySymbol
def turn (flag : Bool) (z : ℤ) := if flag then -z else z
def twos (n : ℕ) := (n%8==3 || n%8==5)
def cross (a b : ℕ) := a%4==3 && b%4==3
def swap (a b : ℕ) := a%2==1 && a<b
theorem turn_twice (x y : Bool) (z : ℤ) : turn x (turn y z)=turn (x ^^ y) z := by
  cases x <;> cases y <;> simp [turn]
theorem even_step {a b : ℕ} (ha : a%2=0) (hb : b%2=1) :
    jacobiSym (a:ℤ) b = turn (twos b) (jacobiSym ((a/2:ℕ):ℤ) b) := by
  have H := jacobiSym.even_odd (a:=(a:ℤ)) (by exact_mod_cast ha) hb
  simpa [turn,twos,Int.natCast_ediv,Nat.cast_ofNat] using H.symm
theorem sub_step {a b : ℕ} (hab : b≤a) (ha : a%2=1) (hb : b%2=1) :
    jacobiSym (a:ℤ) b = turn (twos b) (jacobiSym (((a-b)/2:ℕ):ℤ) b) := by
  have he : (a-b)%2=0 := by omega
  rw [←even_step he hb,Nat.cast_sub hab]
  calc
    _ = jacobiSym ((a:ℤ)%(b:ℤ)) b := jacobiSym.mod_left (a:ℤ) b
    _ = jacobiSym (((a:ℤ)-(b:ℤ))%(b:ℤ)) b := by simp [Int.sub_emod]
    _ = _ := (jacobiSym.mod_left ((a:ℤ)-(b:ℤ)) b).symm
theorem reciprocate {a b : ℕ} (ha : a%2=1) (hb : b%2=1) :
    jacobiSym (a:ℤ) b=turn (cross a b) (jacobiSym (b:ℤ) a) := by
  have h := jacobiSym.quadratic_reciprocity_if ha hb
  by_cases a3 : a%4=3 <;> by_cases b3 : b%4=3 <;> simp [turn,cross,a3,b3] at h ⊢ <;> omega
def top (a b : ℕ) := if swap a b then b else a
def bottom (a b : ℕ) := if swap a b then a else b
def next (a b : ℕ) := (top a b-(if a%2=1 then bottom a b else 0))/2
def flip (a b : ℕ) := ((swap a b && cross a b) ^^ twos (bottom a b))
theorem next_law (a b : ℕ) (hb : b%2=1) : jacobiSym (a:ℤ) b =
    turn (flip a b) (jacobiSym ((next a b:ℕ):ℤ) (bottom a b)) := by
  by_cases ha : a%2=1
  · by_cases hl : a<b
    · have H := (reciprocate ha hb).trans (congrArg (turn (cross a b)) (sub_step hl.le hb ha))
      simpa [next,top,bottom,flip,swap,ha,hl,turn_twice] using H
    · simpa [next,top,bottom,flip,swap,ha,hl] using sub_step (by omega : b≤a) ha hb
  · have h0 : a%2=0 := by omega
    simpa [next,top,bottom,flip,swap,h0] using even_step h0 hb
end OMA.QuadraticChallenger.BinarySymbol
end

section
namespace OMA.QuadraticChallenger.BinarySymbol
theorem top_lt {a b M : ℕ} (ha : a<M) (hb : b<M) : top a b<M := by unfold top;split <;> assumption
theorem bottom_lt {a b M : ℕ} (ha : a<M) (hb : b<M) : bottom a b<M := by unfold bottom;split <;> assumption
theorem next_lt {a b M : ℕ} (ha : a<M) (hb : b<M) : next a b<M := by
  have h := top_lt ha hb
  unfold next;omega
theorem bottom_odd {a b : ℕ} (hb : b%2=1) : bottom a b%2=1 := by
  by_cases ha : a%2=1 <;> by_cases hl : a<b <;> simp [bottom,swap,ha,hl,hb]
theorem sub_le (a b : ℕ) : (if a%2=1 then bottom a b else 0) ≤ top a b := by
  by_cases ha : a%2=1 <;> by_cases hl : a<b <;> simp [bottom,top,swap,ha,hl] <;> omega
theorem double_next {a b : ℕ} (hb : b%2=1) :
    2*next a b=top a b-(if a%2=1 then bottom a b else 0) := by
  by_cases ha : a%2=1 <;> by_cases hl : a<b <;> simp [next,bottom,top,swap,ha,hl] <;> omega
theorem second (a : ℕ) (ha : a%2=1) : a.testBit 1=decide (a%4=3) := by
  rw [Nat.testBit_eq_decide_div_mod_eq,show 2^1=2 by decide]
  by_cases h : a%4=3
  · simp [h,show a/2%2=1 by omega]
  · simp [h,show a/2%2≠1 by omega]
theorem two_bits (b : ℕ) (hb : b%2=1) : (b.testBit 1 ^^ b.testBit 2)=twos b := by
  simp only [Nat.testBit_eq_decide_div_mod_eq,twos]
  rcases (show b%8=1 ∨ b%8=3 ∨ b%8=5 ∨ b%8=7 by omega) with h|h|h|h <;>
    simp [h] <;> omega
theorem reci_bits (a b : ℕ) (hb : b%2=1) :
    (swap a b && (a.testBit 1 && b.testBit 1)) = (swap a b && cross a b) := by
  by_cases h : a%2=1
  · rw [second _ h,second _ hb];rfl
  · simp [swap,show a%2=0 by omega]
theorem before {a b : ℕ} (hb : b%2=1) (s : Bool) :
    turn s (jacobiSym (a:ℤ) b)=turn (s ^^ flip a b) (jacobiSym ((next a b:ℕ):ℤ) (bottom a b)) := by
  rw [next_law a b hb,turn_twice]
end OMA.QuadraticChallenger.BinarySymbol
end

section
namespace OMA.QuadraticChallenger.BinaryWords
open Packed
open BinarySymbol
def delta (p a b : ℕ) := (a ^^^ b) &&& fill p
theorem delta_eq (n : ℕ) (p : ℕ → Bool) (a b : ℕ → ℕ) (ha : Small a) (hb : Small b) :
    delta (Flag n p) (W n a) (W n b)=W n (fun j => if p j then a j ^^^ b j else 0) := by
  rw [delta,w_xor _ ha hb,gate _ _ (fun j => Nat.xor_lt_two_pow (ha _) (hb _))]
theorem sides (n : ℕ) (p : ℕ → Bool) (a b : ℕ → ℕ) (ha : Small a) (hb : Small b) :
    let d := delta (Flag n p) (W n a) (W n b)
    (W n a ^^^ d = W n (fun j => if p j then b j else a j)) ∧
    (W n b ^^^ d = W n (fun j => if p j then a j else b j)) := by
  dsimp only
  rw [delta_eq n p a b ha hb]
  have hd (j : ℕ) : (if p j then a j ^^^ b j else 0)<B := by split;exact Nat.xor_lt_two_pow (ha j) (hb j);decide
  rw [w_xor _ ha hd,w_xor _ hb hd]
  constructor <;> apply congrArg (W n) <;> funext j <;> cases h : p j <;> simp [Nat.xor_assoc,Nat.xor_left_comm]
def step (o a b s : ℕ) : ℕ × ℕ × ℕ :=
  let odd := bits o a 0
  let sw := odd &&& (o ^^^ ge o a b)
  let d := delta sw a b
  let x := a ^^^ d
  let y := b ^^^ d
  let t := (x - (y &&& fill odd)) >>> 1
  let reci := sw &&& (bits o a 1 &&& bits o b 1)
  let two := bits o y 1 ^^^ bits o y 2
  (t,y,s ^^^ (reci ^^^ two))
theorem step_eq (n : ℕ) (a b : ℕ → ℕ) (s : ℕ → Bool) (ha : ∀ j,a j<2^31)
    (hb : ∀ j,b j<2^31) (ho : ∀ j,b j%2=1) :
    step (ones n) (W n a) (W n b) (Flag n s)=
      (W n (fun j => next (a j) (b j)),W n (fun j => bottom (a j) (b j)),
       Flag n (fun j => s j ^^ flip (a j) (b j))) := by
  let p := fun j => swap (a j) (b j)
  let o := fun j => decide (a j%2=1)
  let x := fun j => top (a j) (b j)
  let y := fun j => bottom (a j) (b j)
  have sa : Small a := fun j => lt_trans (ha j) (by decide)
  have sb : Small b := fun j => lt_trans (hb j) (by decide)
  have sy : Small y := fun j => bottom_lt (sa j) (sb j)
  have hh : bits (ones n) (W n a) 0=Flag n o := by simpa only [bits,Nat.shiftRight_zero] using bit_zero n a sa
  have sw : Flag n o &&& (ones n ^^^ ge (ones n) (W n a) (W n b))=Flag n p := by
    rw [ge_eq n a b ha hb,not_word,and_flag]
    apply congrArg (Flag n);funext j;by_cases h : a j%2=1 <;> by_cases v : b j≤a j <;> simp [o,p,swap,h,v,show (a j<b j) ↔ ¬b j≤a j by omega]
  obtain ⟨hx,hy⟩ := sides n p a b sa sb
  change _ = W n x at hx
  change _ = W n y at hy
  have hnum : W n x - (W n y &&& fill (Flag n o))=(2*W n (fun j => next (a j) (b j))) := by
    rw [gate n y sy o,w_sub _ _ _ (fun j => by simpa [x,y,o] using sub_le (a j) (b j))]
    unfold W;rw [←word_scale]
    apply congrArg (fun f => word B f 0 n);funext j
    simpa [x,y,o] using (double_next (a:=a j) (ho j)).symm
  have h1 (f : ℕ → ℕ) (hf : Small f) (v : ℕ) (hv : v<32) :
      bits (ones n) (W n f) v=Flag n (fun j => (f j).testBit v) := bits_eq n v hv f hf
  dsimp only [step]
  rw [hh,sw,hx,hy,hnum,Nat.shiftRight_eq_div_pow,show 2^1=2 by decide,Nat.mul_div_cancel_left _ (by decide : 0<2),
    h1 _ sa 1 (by decide),h1 _ sb 1 (by decide),h1 _ sy 1 (by decide),h1 _ sy 2 (by decide),
    and_flag,and_flag,xor_flag,xor_flag,xor_flag]
  congr 2
  apply congrArg (Flag n);funext j
  dsimp only [p,y,BinarySymbol.flip]
  rw [reci_bits (a j) (b j) (ho j),two_bits _ (bottom_odd (a:=a j) (ho j))]
end OMA.QuadraticChallenger.BinaryWords
end

section
namespace OMA.QuadraticChallenger.BinaryWords
open BinarySymbol
def readMarks (o a b s : ℕ) : ℕ × ℕ :=
  let done_ := o ^^^ ge o a o
  let nonunit := ge o b (2*o)
  ((done_ &&& (o ^^^ nonunit)) &&& (o ^^^ s),done_ &&& nonunit)
def positive (a b : ℕ) (s : Bool) := ((!decide (1≤a)) && (!decide (2≤b))) && (!s)
def vanishes (a b : ℕ) := (!decide (1≤a)) && decide (2≤b)
theorem read_eq (n : ℕ) (a b : ℕ → ℕ) (s : ℕ → Bool) (ha : ∀ j,a j<2^31) (hb : ∀ j,b j<2^31) :
    readMarks (ones n) (W n a) (W n b) (Flag n s)=
      (Flag n (fun j => positive (a j) (b j) (s j)),Flag n (fun j => vanishes (a j) (b j))) := by
  have h1 := ge_eq n a (fun _ => 1) ha (fun _ => (by decide : 1<2^31))
  have h2 := ge_eq n b (fun _ => 2) hb (fun _ => (by decide : 2<2^31))
  dsimp only [readMarks]
  rw [show ge (ones n) (W n a) (ones n)=_ from h1,ones_scale,h2,not_word,not_word,not_word,and_flag,and_flag,and_flag]
  simp only [positive,vanishes,Bool.and_assoc]
def run (o a b s : ℕ) : ℕ → ℕ × ℕ
  | 0 => readMarks o a b s
  | e+1 => let z := step o a b s;run o z.1 z.2.1 z.2.2 e
end OMA.QuadraticChallenger.BinaryWords
end

section
namespace OMA.QuadraticChallenger.BinaryWords
open BinarySymbol
theorem contracts (a b : ℕ) (h : b%2=1) : 2*(next a b*bottom a b)≤a*b := by
  have v := double_next (a:=a) h
  calc
    2*(next a b*bottom a b)=(2*next a b)*bottom a b := (Nat.mul_assoc ..).symm
    _ ≤ top a b*bottom a b := Nat.mul_le_mul_right _ (v.trans_le (Nat.sub_le ..))
    _ = a*b := by unfold top bottom;split <;> simp_all [Nat.mul_comm]
theorem read_done {a b : ℕ} (hz : a*b<1) (hb : b%2=1) (s : Bool) :
    positive a b s = decide (turn s (jacobiSym (a:ℤ) b)=1) ∧
    vanishes a b = decide (turn s (jacobiSym (a:ℤ) b)=0) := by
  have ha : a=0 := by rcases Nat.mul_eq_zero.mp (by omega : a*b=0) with h|h <;> omega
  subst a
  rcases (show b=1 ∨ 1<b by omega) with rfl|h
  · cases s <;> norm_num [positive,vanishes,turn]
  · cases s <;> simp [positive,vanishes,turn,jacobiSym.zero_left h,show 2≤b by omega]
theorem complete (n e : ℕ) (a b : ℕ → ℕ) (s : ℕ → Bool)
    (ha : ∀ j,a j<2^31) (hb : ∀ j,b j<2^31) (ho : ∀ j,b j%2=1) (hprod : ∀ j,a j*b j<2^e) :
    run (ones n) (W n a) (W n b) (Flag n s) e =
      (Flag n (fun j => decide (turn (s j) (jacobiSym (a j:ℤ) (b j))=1)),
       Flag n (fun j => decide (turn (s j) (jacobiSym (a j:ℤ) (b j))=0))) := by
  induction e generalizing a b s with
  | zero =>
    rw [run,read_eq n a b s ha hb]
    have h := fun j => read_done (by simpa using hprod j) (ho j) (s j)
    rw [show (fun j => positive (a j) (b j) (s j))=_ from funext (fun j => (h j).1),
        show (fun j => vanishes (a j) (b j))=_ from funext (fun j => (h j).2)]
  | succ e ih =>
    rw [run,step_eq n a b s ha hb ho]
    rw [ih _ _ _ (fun j => next_lt (ha j) (hb j)) (fun j => bottom_lt (ha j) (hb j))
      (fun j => bottom_odd (a:=a j) (ho j)) (fun j => by
        have hh := (contracts (a j) (b j) (ho j)).trans_lt (hprod j)
        rw [pow_succ] at hh;omega)]
    simp_rw [←before (a:=_) (ho _) (s _)]
end OMA.QuadraticChallenger.BinaryWords
end

section
open Finset
namespace OMA.QuadraticChallenger.BinaryWords
open Packed
def line (n : ℕ) := ((1 <<< (32*n))-1)/(B-1)
theorem line_eq (n : ℕ) : line n=ones n := by
  have h (k : ℕ) : (B-1)*ones k+1=B^k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (B-1)*(word B (fun _ => 1) 0 k+B^k*1)+1=B^(k+1)
      change (B-1)*(ones k+B^k*1)+1=_
      rw [pow_succ,mul_one,Nat.mul_add]
      have iden : (B-1)*B^k+B^k=B^k*B := by rw [←Nat.succ_mul,show (B-1).succ=B by decide,Nat.mul_comm]
      omega
  rw [line,Nat.one_shiftLeft,pow_mul,show 2^32=B by rfl,←h n,Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (by decide : 0<B-1)]
end OMA.QuadraticChallenger.BinaryWords
end

section
open Finset OMA.QuadraticRecord OMA.QuadraticChallenger.Packed OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.Transposed
open BinaryWords (line run W Flag ones)
theorem false_flag (n : ℕ) : Flag n (fun _ => false)=0 := by
  induction n with
  | zero => rfl
  | succ n h => change Flag n _+BinaryWords.B^n*false.toNat=0;rw [h];simp
end OMA.QuadraticChallenger.Transposed
end

section
open Finset OMA.QuadraticChallenger.Packed OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.IndexedRows
open BinaryWords (W B ones line)
theorem word_shift (f : ℕ → ℕ) (start n : ℕ) : word B f start n=W n (fun i => f (start+i)) := by
  induction n with
  | zero => rfl
  | succ n ih => change word B f start n+B^n*f (start+n)=W n _+B^n*f (start+(0+n));rw [ih,Nat.zero_add]
end OMA.QuadraticChallenger.IndexedRows
end

section
open Finset OMA.QuadraticChallenger.Packed OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.MatrixLayout
open BinaryWords (B W ones line)
def pack (width : ℕ) (f : ℕ → ℕ) (off : ℕ) : ℕ → ℕ
  | 0 => f off
  | h+1 => pack width f off h + (pack width f (off+(1 <<< h)) h <<< (width*(1 <<< h)))
def reversePack (width : ℕ) (f : ℕ → ℕ) (off : ℕ) : ℕ → ℕ
  | 0 => f off
  | h+1 => reversePack width f (off+(1 <<< h)) h + (reversePack width f off h <<< (width*(1 <<< h)))
theorem pack_eq (width : ℕ) (f : ℕ → ℕ) (i h : ℕ) :
    pack width f i h=word (2^width) f i (2^h) := by
  induction h generalizing i with
  | zero => simp [pack,word]
  | succ h ih =>
    rw [pack,Nat.one_shiftLeft,ih,ih,pow_succ,Nat.mul_two,word_append,Nat.shiftLeft_eq]
    simp only [←pow_mul];rw [Nat.mul_comm (word ..)]
theorem reverse_eq (width : ℕ) (f : ℕ → ℕ) (i h : ℕ) :
    reversePack width f i h=word (2^width) (fun a => f (i+(2^h-1-a))) 0 (2^h) := by
  induction h generalizing i with
  | zero => simp [reversePack,word]
  | succ h ih =>
    rw [reversePack,Nat.one_shiftLeft,ih,ih,pow_succ,Nat.mul_two,word_append,Nat.zero_add,Nat.shiftLeft_eq,←pow_mul]
    rw [Nat.mul_comm (word ..)]
    congr 1
    · apply word_congr;intro a ha
      congr 1;omega
    · congr 1
      have shift (b t m : ℕ) (g : ℕ → ℕ) : word b g t m=word b (fun a => g (t+a)) 0 m := by
        induction m with | zero => rfl | succ m ih => simp only [word,ih,zero_add]
      rw [shift (2^width) (2^h)]
      apply word_congr;intro a ha
      congr 1;omega
theorem flatten (L m : ℕ) (f : ℕ → ℕ) :
    W (L*m) f=word (B^L) (fun a => word B f (L*a) L) 0 m := by
  induction m with
  | zero => simp [W,word]
  | succ m ih =>
    rw [Nat.mul_succ,W,word_append]
    change W (L*m) f+_ = _
    rw [ih,word,zero_add,zero_add,pow_mul B L m]
theorem running_word (L c : ℕ) (f : ℕ → ℕ) : word B f (L*c) L=W L (fun a => f (L*c+a)) :=
  IndexedRows.word_shift _ _ _
def spread (w n : ℕ) := ((1 <<< (w*n))-1)/((1 <<< w)-1)
theorem spread_one {w : ℕ} (hw : 0 < w) (m : ℕ) :
    spread w m=word (2^w) (fun _ => 1) 0 m := by
  let b := 2^w
  have hb : 1<b := Nat.one_lt_two_pow (by omega)
  have H (n : ℕ) : (b-1)*word b (fun _ => 1) 0 n+1=b^n := by
    induction n with
    | zero => simp [word]
    | succ n ih =>
      have step : (b-1)*b^n+b^n=b^n*b := by
        rw [←Nat.succ_mul,show (b-1).succ=b by omega,Nat.mul_comm]
      rw [word,mul_one,Nat.mul_add,pow_succ];omega
  rw [spread,Nat.one_shiftLeft,Nat.one_shiftLeft,pow_mul,←H m,Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (show 0<b-1 by omega)]
end OMA.QuadraticChallenger.MatrixLayout
end

section
open Finset OMA.QuadraticChallenger.Packed OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.MatrixProduct
def coefficient (m : ℕ) (f g : ℕ → ℕ) (t : ℕ) :=
  ∑ i ∈ range m, if i ≤ t ∧ t-i < m then f (t-i)*g i else 0
theorem product_word (b m : ℕ) (f g : ℕ → ℕ) :
    word b f 0 m*word b g 0 m=word b (coefficient m f g) 0 (2*m) := by
  simp only [word_as_sum,zero_add,coefficient,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  let v := fun t => b^t*(if i ≤ t ∧ t-i < m then f (t-i)*g i else 0)
  change _=∑ t ∈ range (2*m),v t
  have pre : ∑ t ∈ range i,v t=0 := sum_eq_zero (fun t ht => by
    simp [v,show ¬i ≤ t by have := mem_range.mp ht;omega])
  have post : ∑ t ∈ range (m-i),v (i+(m+t))=0 := sum_eq_zero (fun t _ => by
    simp [v,show ¬i+(m+t)-i < m by omega])
  rw [show 2*m=i+(m+(m-i)) by omega,sum_range_add,pre,zero_add,sum_range_add,post,add_zero,sum_mul]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  simp only [v,Nat.le_add_right,Nat.add_sub_cancel_left,hk',and_self,if_true,pow_add]
  ring
theorem bounded {b m cap : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < m,f i ≤ cap)
    (hg : cap*(∑ i ∈ range m,g i) < b) (t : ℕ) : coefficient m f g t < b := by
  apply lt_of_le_of_lt _ hg
  rw [coefficient,mul_sum]
  apply sum_le_sum;intro i hi
  split
  next h => exact Nat.mul_le_mul_right _ (hf _ h.2)
  next => exact Nat.zero_le _
theorem middle {b m cap : ℕ} (hm : 0 < m) (hb : 0 < b) (f g : ℕ → ℕ)
    (hf : ∀ i < m,f i ≤ cap) (hg : cap*(∑ i ∈ range m,g i) < b) :
    ((word b f 0 m*word b g 0 m)/b^(m-1))%b = ∑ i ∈ range m, f (m-1-i)*g i := by
  rw [product_word,digit hb _ (bounded hf hg) (show m-1 < 2*m by omega)]
  simp only [zero_add,coefficient]
  apply sum_congr rfl;intro i hi
  have hh := mem_range.mp hi
  rw [if_pos (show i ≤ m-1 ∧ m-1-i < m by omega)]
end OMA.QuadraticChallenger.MatrixProduct
end

section
open Finset OMA.QuadraticChallenger.Packed OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.MatrixCharacter
open BinaryWords (B W ones line Flag run)
open MatrixLayout (pack reversePack spread)
theorem coords {L c j : ℕ} (hj : j < L) : (L*c+j)%L=j ∧ (L*c+j)/L=c := by
  constructor
  · simp [Nat.add_mod,Nat.mod_eq_of_lt hj]
  · rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hj,zero_add]
theorem repeated {L : ℕ} (hl : 0 < L) (m : ℕ) (f : ℕ → ℕ) :
    W (L*m) (fun a => f (a%L)) = W L f*spread (32*L) m := by
  rw [MatrixLayout.flatten,MatrixLayout.spread_one (by omega),←word_scale]
  change word (B^L) _ 0 m=word (2^(32*L)) _ 0 m
  rw [show B^L=2^(32*L) by simp [B,pow_mul]]
  apply word_congr;intro c hc
  simp only [Nat.zero_add,Nat.mul_one]
  rw [MatrixLayout.running_word]
  apply word_congr;intro a ha
  simp only [Nat.zero_add,(coords (c:=c) ha).1]
theorem constant_cols {L m : ℕ} (f : ℕ → ℕ) :
    W (L*m) (fun a => f ((a/L)%m))=line L*word (B^L) f 0 m := by
  rw [MatrixLayout.flatten,BinaryWords.line_eq,←word_scale]
  apply word_congr;intro c hc
  simp only [Nat.zero_add]
  rw [MatrixLayout.running_word,Nat.mul_comm (ones L),BinaryWords.ones_scale]
  apply word_congr;intro j hj
  simp only [Nat.zero_add,(coords (c:=c) hj).2,Nat.mod_eq_of_lt hc]
theorem done {len st A C : ℕ} (a b : ℕ → ℕ)
    (av : A=W len a) (bv : C=W len b) (ha : ∀ i, a i < 2^31) (hb : ∀ i, b i < 2^31)
    (ho : ∀ i, b i%2=1) (hs : ∀ i,a i*b i < 2^st) :
    let z := run (line len) A C 0 st
    (z.1 <<< 1)+z.2 = W len (fun i => (jacobiSym (a i:ℤ) (b i)+1).toNat) := by
  dsimp only
  have h := BinaryWords.complete len st a b (fun _ => false) ha hb ho hs
  simp only [BinarySymbol.turn,Bool.false_eq_true,if_false,Transposed.false_flag] at h
  rw [BinaryWords.line_eq,av,bv,h]
  dsimp only
  rw [Nat.shiftLeft_eq,Nat.mul_comm _ (2^1)]
  change 2*word B _ 0 len+word B _ 0 len=word B _ 0 len
  rw [←word_scale,←word_sum]
  apply congrArg (fun f => word B f 0 len);funext i
  change 2*(decide (jacobiSym (a i:ℤ) (b i)=1)).toNat+(decide (jacobiSym (a i:ℤ) (b i)=0)).toNat=_
  rcases jacobiSym.trichotomy (a i:ℤ) (b i) with h|h|h <;> simp [h]
theorem jac (j i : ℕ) : jacobiSym ((24*j+5:ℕ):ℤ) (2*i+1)=NegativeThird.x j (2*i+1) := by
  unfold NegativeThird.x
  rw [show OMA.QuadraticRecord.discr (NegativeThird.k j)=24*j+5 by unfold OMA.QuadraticRecord.discr NegativeThird.k;omega]
  exact jacobiSym.quadratic_reciprocity_one_mod_four (show (24*j+5)%4=1 by omega) (show Odd (2*i+1) from ⟨i,rfl⟩)
end OMA.QuadraticChallenger.MatrixCharacter
end

section
open Finset OMA.QuadraticChallenger.Packed OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.MatrixDot
open BinaryWords (B W ones)
theorem sum_words (n L : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ c ∈ range n, W L (f c))=W L (fun a => ∑ c ∈ range n,f c a) := by
  induction n with
  | zero =>
    simp only [sum_range_zero]
    exact (Transposed.false_flag L).symm
  | succ n ih =>
    simp only [sum_range_succ]
    rw [ih]
    exact (word_sum ..).symm
theorem dot {L m : ℕ} (hm : 0 < m) (v : ℕ → ℕ → ℕ) (w : ℕ → ℕ)
    (hv : ∀ c a,v c a ≤ 2) (hw : 2*(∑ i ∈ range m,w i) < B) :
    ((word (B^L) (fun c => W L (v c)) 0 m*word (B^L) (fun i => w (m-1-i)) 0 m)/(B^L)^(m-1))%(B^L)
       = W L (fun a => ∑ c ∈ range m,v c a*w c) := by
  let cap := 2*ones L
  have cap_ub (c : ℕ) : W L (v c) ≤ cap := by
    rw [show cap=W L (fun _ => 2) from BinaryWords.ones_scale L 2]
    simp only [W,word_as_sum,zero_add]
    exact sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (hv c j))
  have hc : cap*(∑ i ∈ range m,w (m-1-i)) < B^L := by
    rw [sum_range_reflect]
    let n := ∑ i ∈ range m,w i
    have eq : cap*n=(2*n)*ones L := by unfold cap;ring
    rw [show cap*(∑ i ∈ range m,w i)=(2*n)*ones L from eq,BinaryWords.ones_scale]
    exact word_lt (by decide : 0 < B) _ (fun _ => hw) 0 L
  rw [MatrixProduct.middle hm (by positivity) _ _ (fun c _ => cap_ub c) hc]
  change (∑ i ∈ range m,(fun c => W L (v c)*w c) (m-1-i))=_
  rw [sum_range_reflect (fun c => W L (v c)*w c) m]
  rw [←sum_words m L (fun c a => v c a*w c)]
  apply sum_congr rfl;intro c _
  unfold W
  rw [Nat.mul_comm,←word_scale]
  apply congrArg (fun f => word B f 0 L)
  funext j;exact Nat.mul_comm _ _
end OMA.QuadraticChallenger.MatrixDot
end

section
namespace OMA.QuadraticChallenger.HardMatrix
open BinaryWords (line run)
def width (w n : ℕ) := ((1 <<< (w*n))-1)/((1 <<< w)-1)
def bank (w : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => f i
  | h+1 => bank w f i h+(bank w f (i+(1 <<< h)) h <<< (w*(1 <<< h)))
def rev (w : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => f i
  | h+1 => rev w f (i+(1 <<< h)) h+(rev w f i h <<< (w*(1 <<< h)))
def score (L ds steps e i h : ℕ) :=
  let w := 32*L
  let m := 1 <<< h
  let o := line (L*m)
  let a := ds*width w m
  let b := line L*bank w (fun k => 2*k+1) i h
  let (pos,z) := run o a b 0 steps
  let digits := (pos <<< 1)+z
  let coefficients := rev w (NegativeThird.w 268435456 e) i h
  ((digits*coefficients) >>> (w*(m-1))) &&& ((1 <<< w)-1)
end OMA.QuadraticChallenger.HardMatrix
end

section
open Finset OMA.QuadraticChallenger.Packed OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.HardMatrix
open BinaryWords (B W line)
theorem bank_eq (width : ℕ) (f : ℕ → ℕ) (i h : ℕ) :
    bank width f i h=MatrixLayout.pack width f i h := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => rw [bank,MatrixLayout.pack,ih,ih]
theorem rev_eq (width : ℕ) (f : ℕ → ℕ) (i h : ℕ) :
    rev width f i h=MatrixLayout.reversePack width f i h := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => rw [rev,MatrixLayout.reversePack,ih,ih]
theorem score_eq {len ds steps e i h : ℕ} (js : ℕ → ℕ) (hl : 0 < len)
    (hj : ∀ a,js a < 225728) (D : ds=W len (fun a => 24*js a+5))
    (hi : 2*(i+2^h) ≤ 131072) (hs : ∀ a,(24*js a+5)*(2*(i+2^h)) ≤ 2^steps)
    (hw : 2*sumTree (NegativeThird.w 268435456 e) i h < B) :
    score len ds steps e i h=W len (fun a => sumTree (NegativeThird.part 268435456 e (js a)) i h) := by
  let m := 2^h
  let a := fun u => 24*js (u%len)+5
  let ns := fun c => 2*(i+c)+1
  let b := fun u => ns ((u/len)%m)
  let weight := fun c => NegativeThird.w 268435456 e (i+c)
  let v := fun c u => (NegativeThird.x (js u) (ns c)+1).toNat
  have mp : 0 < m := by dsimp [m];positivity
  have base : B^len=2^(32*len) := by simp [B,pow_mul]
  have A : ds*width (32*len) m=W (len*m) a := by
    rw [D];exact (MatrixCharacter.repeated hl m _).symm
  have C : line len*bank (32*len) (fun k => 2*k+1) i h=W (len*m) b := by
    rw [MatrixCharacter.constant_cols ns,bank_eq,MatrixLayout.pack_eq,base]
    congr 1
    rw [word_as_sum,word_as_sum];simp only [zero_add,ns,m]
  have leN (u : ℕ) : b u < 2*(i+2^h) := by
    have := Nat.mod_lt (u/len) mp;dsimp [b,ns];change (u/len)%m < m at this;dsimp [m] at this ⊢;omega
  have marks := MatrixCharacter.done (len:=len*m) (st:=steps) a b A C
    (fun u => by dsimp [a];have := hj (u%len);omega)
    (fun u => by have := leN u;omega) (fun u => by simp [b,ns])
    (fun u => (Nat.mul_lt_mul_of_pos_left (leN u) (by dsimp [a];omega : 0 < a u)).trans_le (hs (u%len)))
  have V : W (len*m) (fun u => (jacobiSym (a u:ℤ) (b u)+1).toNat)=word (B^len) (fun c => W len (v c)) 0 m := by
    rw [MatrixLayout.flatten]
    apply word_congr;intro c hc
    simp only [zero_add,MatrixLayout.running_word]
    apply word_congr;intro j hj'
    obtain ⟨x,y⟩ := MatrixCharacter.coords (c:=c) hj'
    simp only [zero_add,a,b,x,y,Nat.mod_eq_of_lt hc,ns,v,MatrixCharacter.jac]
  have ww : 2*(∑ c ∈ range m,weight c) < B := by simpa only [sumTree_eq] using hw
  have vv (c u : ℕ) : v c u ≤ 2 := by
    have tr := jacobiSym.trichotomy ((ns c:ℕ):ℤ) (OMA.QuadraticRecord.discr (NegativeThird.k (js u)))
    change NegativeThird.x (js u) (ns c)=0 ∨ NegativeThird.x (js u) (ns c)=1 ∨ NegativeThird.x (js u) (ns c)= -1 at tr
    rcases tr with z|z|z <;> simp [v,z]
  unfold score
  simp only [Nat.one_shiftLeft]
  change ((_ * rev (32*len) (NegativeThird.w 268435456 e) i h) >>> (32*len*(m-1))) &&& (2^(32*len)-1)=_
  dsimp only at marks
  rw [marks,V,rev_eq,MatrixLayout.reverse_eq,Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,
    pow_mul 2 (32*len),←base]
  have Q := MatrixDot.dot (L:=len) mp v weight vv ww
  rw [Q]
  apply congrArg (W len)
  funext u
  simp only [sumTree_eq,weight,v,ns,NegativeThird.part,m]
end OMA.QuadraticChallenger.HardMatrix
end

section
open Finset OMA.QuadraticChallenger.Packed OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.HardMatrix
open BinaryWords (B W)
def tally (L d st e h blocks : ℕ) := ∑ c ∈ range (2^blocks),score L d st e (c*2^h) h
def rolled (L d st e h blocks : ℕ) := sumTree (fun c => score L d st e (c*(1 <<< h)) h) 0 blocks
theorem rolled_eq (L d st e h blocks : ℕ) : rolled L d st e h blocks=tally L d st e h blocks := by
  simp only [rolled,tally,sumTree_eq,Nat.zero_add,Nat.one_shiftLeft]
theorem tally_eq {len ds steps e h blocks : ℕ} (js : ℕ → ℕ) (hl : 0 < len)
    (hj : ∀ a,js a < 225728) (D : ds=W len (fun a => 24*js a+5)) (split : e=blocks+h)
    (hi : 2*2^e ≤ 131072) (hs : ∀ a,(24*js a+5)*(2*2^e) ≤ 2^steps)
    (hw : 2*sumTree (NegativeThird.w 268435456 e) 0 e < B) :
    tally len ds steps e h blocks=W len (fun a => sumTree (NegativeThird.part 268435456 e (js a)) 0 e) := by
  have H (c : ℕ) (hc : c < 2^blocks) : c*2^h+2^h ≤ 2^e := by
    rw [split,pow_add,←Nat.succ_mul];exact Nat.mul_le_mul_right _ hc
  have part (f : ℕ → ℕ) :
      (∑ c ∈ range (2^blocks),sumTree f (c*2^h) h)=sumTree f 0 e := by
    have A := NegativeStage.subblocks f 0 h (2^blocks)
    simp only [zero_add,←pow_add,←split] at A
    simpa only [sumTree_eq,zero_add] using A
  rw [tally]
  calc
    _ = ∑ c ∈ range (2^blocks), W len (fun a => sumTree (NegativeThird.part 268435456 e (js a)) (c*2^h) h) := by
      apply sum_congr rfl;intro c hc
      have bound := H c (mem_range.mp hc)
      exact score_eq js hl hj D ((Nat.mul_le_mul_left 2 bound).trans hi)
        (fun a => (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 bound)).trans (hs a))
        ((Nat.mul_le_mul_left 2 (sumTree_mono _ bound)).trans_lt hw)
    _ = _ := by rw [MatrixDot.sum_words];apply congrArg (W len);funext a;exact part _
theorem score_small {e : ℕ} (hw : 2*sumTree (NegativeThird.w 268435456 e) 0 e < B) (j : ℕ) :
    sumTree (NegativeThird.part 268435456 e j) 0 e < B := by
  apply lt_of_le_of_lt _ hw
  simp only [sumTree_eq,zero_add,mul_sum];apply sum_le_sum;intro i _
  apply Nat.mul_le_mul_right
  have tr := jacobiSym.trichotomy ((2*i+1:ℕ):ℤ) (OMA.QuadraticRecord.discr (NegativeThird.k j))
  change NegativeThird.x j (2*i+1)=0 ∨ NegativeThird.x j (2*i+1)=1 ∨ NegativeThird.x j (2*i+1)= -1 at tr
  rcases tr with z|z|z <;> simp [z]
theorem read_slot {e len wordVal : ℕ} (js : ℕ → ℕ)
    (hw : 2*sumTree (NegativeThird.w 268435456 e) 0 e < B)
    (certificate : W len (fun a => sumTree (NegativeThird.part 268435456 e (js a)) 0 e)=wordVal)
    {c : ℕ} (hc : c < len) :
    sumTree (NegativeThird.part 268435456 e (js c)) 0 e=(wordVal >>> (32*c)) &&& (B-1) := by
  rw [←certificate,Nat.shiftRight_eq_div_pow]
  change _=(W len _/2^(32*c)) &&& (2^32-1)
  rw [Nat.and_two_pow_sub_one_eq_mod,pow_mul]
  simpa only [Nat.zero_add,W] using (digit (t:=0) (by decide : 0 < B) _ (fun a => score_small hw (js a)) hc).symm
end OMA.QuadraticChallenger.HardMatrix
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750 OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.ResidualRows
open NegativeThird (k w needed part)
theorem original {j e G C Q mass : ℕ} (g : 24*j+5≤G^2) (c : 0<C) (q : 0<Q)
    (hu : (C:ℝ)/1000000≤hardyLittlewoodConst (NegativeStage.inc j))
    (hq : (∏' n,selected (k j) n)≤(Q:ℝ)/1000000)
    (hm : sumTree (w 268435456 e) 0 e=mass)
    (hs : needed 268435456 (2*2^e) mass G Q C ≤ sumTree (part 268435456 e j) 0 e) :
    hardyLittlewoodConst (k j)≤hardyLittlewoodConst (NegativeStage.inc j) := by
  apply le_trans _ hu
  let T := needed 268435456 (2*2^e) mass G Q C
  apply NegativeThird.from_score (T:=T) (e:=e) (S:=268435456) (mass:=mass)
    (by decide) q c (by unfold discr k;omega) _ le_rfl hq
  rw [sumTree_eq] at hs hm
  simp only [zero_add] at hs hm
  rw [←hm]
  exact NegativeThird.aggregate hs
end OMA.QuadraticChallenger.ResidualRows
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750
namespace OMA.QuadraticChallenger.ResidualRows
theorem qGood {pr e P k : ℕ} (hsize : P+1≤2^e) (ho : Odd k)
    (hp : ∀ j<2^e, pr.testBit j = decide (j≤P ∧ j.Prime)) :
    Good (sparse (fun p => qRatio p (jacRound 40 p (discr k))) e 0 pr) (qProd k P) := by
  let f (j : ℕ) : ℝ := if j≤P then selected k j else 1
  have hg (p : ℕ) (hb : p<2^e) :
      Good (if pr.testBit p then qRatio p (jacRound 40 p (discr k)) else (1,1)) (f p) := by
    rw [hp p hb]
    by_cases h : p≤P ∧ p.Prime
    · simp only [h]
      let s := jacRound 40 p (discr k)
      have hs : (s:ℝ) = symbol k p := by
        rw [show s=jacobiSym (p:ℤ) (discr k) from jacRound_eq _ _ _ (by have := ho.pos;unfold discr;omega) (by unfold discr;omega)]
        rfl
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
  have htree := good_tree (fun p => if pr.testBit p then qRatio p (jacRound 40 p (discr k)) else (1,1)) f e 0
    (fun j hj => by simpa using hg j hj)
  have hprod : (∏ j ∈ range (2^e), f j) = qProd k P := by
    rw [show 2^e = (P+1)+(2^e-(P+1)) by omega,prod_range_add,qProd_selected]
    have ht : (∏ j ∈ range (2^e-(P+1)), f (P+1+j))=1 :=
      prod_eq_one fun j hj => by simp [f,show ¬ P+1+j≤P by omega]
    rw [ht,mul_one]
    exact prod_congr rfl fun j hj => if_pos (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [sparse_eq _ (fun p => if pr.testBit p then qRatio p (jacRound 40 p (discr k)) else (1,1)) _ _ _ (by intros;simp)]
  simpa only [Nat.zero_add,hprod] using htree
def primeWord (P : ℕ) := prime20 &&& ((1 <<< (P+1))-1)
theorem primeWord_bit {P j : ℕ} (_hP : P≤2003) (hj : j<2048) :
    (primeWord P).testBit j = decide (j≤P ∧ j.Prime) := by
  rw [primeWord,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,prime20_ok _ (by omega)]
  by_cases a : j≤P <;> by_cases b : j.Prime <;> simp [a,b,show (j<P+1) ↔ j≤P by omega,show j≤20000 by omega]
noncomputable def evalQ (j P : ℕ) := sparse (fun p => qRatio p (jacRound 40 p (24*j+5))) 11 0 (primeWord P)
noncomputable def goodQ (j P Q : ℕ) := let z := evalQ j P; decide ((1000000:ℤ)*P*z.1≤(Q:ℤ)*(P-1)*z.2)
theorem upperQ {j P Q : ℕ} (hP : 2≤P) (ht : P≤2003) (H : goodQ j P Q=true) :
    (∏' n,selected (NegativeThird.k j) n)≤(Q:ℝ)/1000000 := by
  let k := NegativeThird.k j
  have ho : Odd k := ⟨3*j,by unfold k NegativeThird.k;omega⟩
  have Z : Good (evalQ j P) (qProd k P) := by
    rw [evalQ,←show discr k=24*j+5 by unfold k discr NegativeThird.k;omega]
    exact qGood (by omega) ho (fun _ hj => primeWord_bit ht hj)
  have check := of_decide_eq_true H
  change (1000000:ℤ)*P*(evalQ j P).1≤(Q:ℤ)*(P-1)*(evalQ j P).2 at check
  have C : (1000000:ℝ)*P*((evalQ j P).1:ℝ)≤(Q:ℝ)*(P-1)*((evalQ j P).2:ℝ) := by exact_mod_cast check
  rw [Z.2] at C
  have z : (0:ℝ)<(evalQ j P).2 := by exact_mod_cast Z.1
  have p : (0:ℝ)<(P:ℝ)-1 := by
    have h : (2:ℝ)≤P := by exact_mod_cast hP
    linarith
  apply (qProd_enclosure k P ho hP).2.trans
  apply (div_le_div_iff₀ p (by norm_num : (0:ℝ)<1000000)).mpr
  apply le_of_mul_le_mul_right _ z
  nlinarith only [C]
end OMA.QuadraticChallenger.ResidualRows
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750 OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.ResidualPackets
open BinaryWords (B W)
structure Packet where
  length : ℕ
  exponent : ℕ
  block : ℕ
  input : ℕ
  scores : ℕ
  localCaps : ℕ
  deriving DecidableEq
def limb (x a : ℕ) := (x >>> (32*a)) &&& (B-1)
def index (p : Packet) (a : ℕ) := min 225727 ((limb p.input a-5)/24)
def period (p : Packet) (a : ℕ) : ℕ :=
  match limb p.localCaps a >>> 21 with
  | 0 => 0 | 1 => 31 | 2 => 127 | 3 => 511 | _ => 2003
def qcap (p : Packet) (a : ℕ) :=
  if period p a=0 then NegativeThird.coarse (index p a) else limb p.localCaps a &&& 2097151
def stepsFor (p : Packet) := if p.exponent ≤ 13 then 37 else 40
def observed (p : Packet) := HardMatrix.rolled p.length p.input (stepsFor p) p.exponent p.block (p.exponent-p.block)
def mass : ℕ → ℕ
  | 12 => 849124465 | 13 => 911142880 | 14 => 973167503 | 15 => 1035179253 | _ => 1097190301
def lower (j : ℕ) := (NegativeStage.records.lookup (NegativeStage.inc j)).getD 0
def radius (j : ℕ) := (24*j+5).sqrt+1
def rowFacts (p : Packet) (a : ℕ) : Prop :=
  let j := index p a
  24*j+5 ≤ (radius j)^2 ∧ 0 < lower j ∧ (NegativeStage.inc j,lower j)∈NegativeStage.records ∧
  0 < qcap p a ∧ NegativeThird.needed 268435456 (2*2^p.exponent) (mass p.exponent)
    (radius j) (qcap p a) (lower j) ≤ limb p.scores a ∧
  (period p a=0 ∨ (2 ≤ period p a ∧ period p a ≤ 2003 ∧ ResidualRows.goodQ j (period p a) (qcap p a)=true))
noncomputable instance (p : Packet) (a : ℕ) : Decidable (rowFacts p a) := by unfold rowFacts;infer_instance
def Facts (p : Packet) : Prop :=
  0 < p.length ∧ 12 ≤ p.exponent ∧ p.exponent ≤ 16 ∧ p.block ≤ p.exponent ∧
  p.input=W p.length (fun a => 24*index p a+5) ∧ ∀ a : Fin p.length,rowFacts p a.val
noncomputable instance (p : Packet) : Decidable (Facts p) := by unfold Facts;infer_instance
theorem slot {p : Packet} (H : Facts p) (O : observed p=p.scores)
    (M : sumTree (NegativeThird.w 268435456 p.exponent) 0 p.exponent=mass p.exponent)
    (a : Fin p.length) :
    hardyLittlewoodConst (NegativeThird.k (index p a))≤hardyLittlewoodConst (NegativeStage.inc (index p a)) := by
  obtain ⟨L,elo,ehi,ord,D,checked⟩ := H
  have small (i : ℕ) : index p i < 225728 := by unfold index;omega
  have cap : 2*sumTree (NegativeThird.w 268435456 p.exponent) 0 p.exponent < B := by
    rw [M];interval_cases e : p.exponent <;> decide
  have pow : 2*2^p.exponent ≤ 131072 :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 2) ehi)
  have bounds (b : ℕ) : (24*index p b+5)*(2*2^p.exponent) ≤ 2^(stepsFor p) := by
    have h1 : 24*index p b+5 ≤ 5417453 := by have := small b;omega
    unfold stepsFor;split
    next hh =>
      have cut : 2*2^p.exponent ≤ 16384 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
      exact (Nat.mul_le_mul h1 cut).trans (by decide)
    next => exact (Nat.mul_le_mul h1 pow).trans (by decide)
  have cert := HardMatrix.tally_eq (len:=p.length) (h:=p.block) (blocks:=p.exponent-p.block) (index p) L small D
    (by omega) pow bounds cap
  rw [observed,HardMatrix.rolled_eq,cert] at O
  have val := HardMatrix.read_slot (index p) cap O a.isLt
  obtain ⟨rad,c,rec,q,score,loc⟩ := checked a
  apply NegativeStage.earlier_bound (u:=NegativeStage.inc (index p a)) (c:=lower (index p a))
    (by have := small a; unfold NegativeThird.k; omega) rfl rec
  intro incumbent
  refine ResidualRows.original rad c q incumbent ?_ M ?_
  · rcases loc with z|⟨lp,up,hq⟩
    · simpa only [qcap,z,if_true] using NegativeThird.coarse_bound (index p a)
    · exact ResidualRows.upperQ lp up hq
  · exact score.trans_eq val.symm
end OMA.QuadraticChallenger.ResidualPackets
end

section
namespace OMA.QuadraticChallenger.ResidualPackets.Encoded
open OMA.QuadraticChallenger.ResidualPackets
def input (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1,j,d => (24*j+5) + (input w n (j+(d &&& ((1 <<< w)-1))) (d >>> w) <<< 32)
def caps : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,z => ((z &&& 0xffffff) <<< (32*((z >>> 24) &&& 63))) ||| caps n (z >>> 30)
def make (l e h start w d c z : ℕ) : Packet := ⟨l,e,h,input w l start d,0,caps c z⟩
def batches : List (ℕ × Packet) := [
  (5,make 52 12 9 347 11 0x65469b16d145ca08d900de0582685b6b8bc85ca590c61680d0180b61187a1190780c46e037264254d48ce2bc0382d1730f82bc3980b0300b84609a0140e01388885c04c1c02d 0 0),
  (6,make 52 12 9 28 13 0x4ca44c6cd43c28edc41a21b05781a4f8404103c01181a22d60a986f40843ed0188e385000970bb076c07008c17683b00bc3a700f89101ea23e06482f411813b05508101020d215206041543ce228801412c3a7 14 0xcd642843258bc0ac5632877058fa28bd640bee559141a8d645485d58fb3361643041158f2e23d637e98b58dac52563be58358f7d5),
  (7,make 52 12 9 543 12 0x842bdc30230219f14091044b24924e0c41e40a53203260680830ff69e2301642ac50f0e776b3f84fa14f1ef47e1c834c35812b1133cb2c60f41cc0150953e37620c82632a705b26102807e0ea 34 0xcde2d0c3258fd96c5e35542f58ebd1b9e35896d58d936b16411c6b590aeba9e396ea858fbb999e38ce6558fd8f9163c69a35903fb89e35dca158f89b8163f221c78de0d6d644795a5915a56563d55d878d1385d641385658eb264de38edd178f15341e3538cf78cd022d6415ac959168f1d642f38658e17011e385f4358c711),
  (8,make 18 12 9 1258 13 0x42e690852559a7450bd937862011eaaa0678a0a145a58093971438e 14 0x46634c31078dd213e638038e5908bd35e3265cb58f9e529e363cc85906f61de3c398678d53f11643af0358e2dc09647558178db47),
  (7,make 32 13 9 50608 15 0x16e47ef8485320a51102fe057356fe02bc1e780b21d1000225360d4a12b812e871ba9522a989bdced4af73344b550c85983cf1e1e822853223f5 0 0),
  (7,make 32 13 9 41202 14 0x35985cf941436e729314a069502f803f19716de0606bf8d4467000d9873b18c263f680ec06a03dab846dd131aa8d49122718ce2eba595 0 0),
  (7,make 32 13 9 41983 15 0x1d6cf3a86aa1f2c6d3438201304d94456052b0438050e4b1582f034810ae203c0b29e2919aa43819b3c8ae1ae809b5f0d802319fba5197371341 0 0),
  (7,make 32 13 9 34137 15 0x11cecb9583d90a80587d256094c362470a81c7070755a23c1016581b808a23678d273a7006041940e0b1d7308a41c6c72d897f65df91f5164abc6 0 0),
  (7,make 32 13 9 31798 16 0xe0503ac00b419b404c5050f0cb601130d9d0cef1fa4091a1fb80c21225b2a761004154f47711f4105e30fe801130ef61be4211c040007442d4105e1bba3 0 0),
  (7,make 32 13 9 46828 15 0x125cfc7206f9ca81a2402781321840160d0a1066d76ac698c046b114530439e49218fc78f7222c494c11122184acd136995be0b3426d80ff000e 0 0),
  (7,make 32 13 9 43337 16 0xf3b286f020d048a01ce17a700fa00f035b203de07ed0a56000514d2037f17ca12fb12670842027c33530ccc008c448e81f606bf18211fe14ce9124409b5 0 0),
  (7,make 32 13 9 42697 15 0x49024c9432184c19c860222ff046a487065bbfbb330c9a00069289a3540063c11d18252a082634629a12e012e0f88e1002a3a44d287d699a143 0 0),
  (7,make 32 13 9 31637 15 0x1ad0d5725390ca8343422601722c246bb910d21fd23ee732d0358042099a55a4a02444340e41004ce4023f401844e81639d0547a71b98892b8be 0 0),
  (7,make 32 13 9 33327 15 0xab2c96081710cee10400d01c89061808705259b843f2c9f349152ced8e30bce45cf9fdc1d748b4808f012b13ec926ee291efb21343b2142a85b0 0 0),
  (7,make 32 13 9 38462 15 0x5614929414600fa042812982a819966a001638fa4188014618ae0cfd2aee4fd40489d3e0922683825d8865978645b4d4c889899903fff8f88c09 0 0),
  (7,make 32 13 9 34382 15 0x1a185cfa7914dda00183369e051ffe25441810d1b4e8ca4b021e82350262cad4192b26e31c4040cd0a225b4b64621d9b211df0243aef04ada441 0 0),
  (7,make 32 13 9 35448 15 0x14f1c2080867d0c2866f320231014a46b14da20023c1e1d6419e85e714584d584a60afb0bb8c008e8a02762e4d4cfa29e8c2a23dc105499986a9 0 0),
  (7,make 32 13 9 34332 16 0x81b026804510e9b010e0a6413a2050f02a310ea02610852238d14c8290320441505049b0cfd21210c087bc50276186f108b17b196b805be0f333e6b0a83 0 0),
  (7,make 32 13 9 36967 15 0xf1f04f90a6635a6096c05401db2e5c2260a20a266258a6758ac313d3305213d887d168f47f42e180f4a30f25e44f50f1426a17fdca4361000e15 0 0),
  (7,make 32 13 9 35798 15 0x12847620d5202740181312852d549c895436194f42e866f6c1538aba2af85b007738c63051c4c59f5b82b11586395d6e6794676b43dcdccf842d 0 0),
  (7,make 32 13 9 24162 15 0x3e0c31a84f12c0659f076b8b2308c04bb40e583583c3222600d4c371126f2290d4a1b3127a60f4cfdea8ce164d41bdee08be11a8ee51045ba0a8 0 0),
  (8,make 32 13 9 78013 15 0x1ea02cd03cb22d6ee5c8d4038e075a086c53c81b80ee04d1c07395cc267a5830c358aff1c6e13642f5868b1b62038203aa42609bc69d8bfbe310 0 0),
  (8,make 32 13 9 31808 15 0x193f1b787041e503cf0287944046203a70129163f4aa632908b80b9b3d4819686510cae0df281883ca08e212861af1047805089145d1d4c3fd04 0 0),
  (8,make 32 13 9 34403 15 0xf4200f084fa1574161814f048d0c64105523db9720da074540a28d8955c88ea8372a90f2f4e75bda0100371aeb04b41f485901f733c6d44da949 0 0),
  (8,make 32 13 9 23002 15 0xb360a020e472ad21c581f48fe6795e47a44bf0815638826705da12bf40c64600340b5345b4a150143c00af027627608b90e8c21d6ae772552e2c 0 0),
  (8,make 32 13 9 21952 15 0x40d80eb04ba01983c404e40c9067502abc2d80d7c2efa5de90d8381e6b94086c377afb22f260926382801d50032de1c57074e16da819ccb436bb 0 0),
  (8,make 32 13 9 24017 16 0x15270bb701090bae0bb10232021c0ae1084e15ee221b037e18dd14eb0c2b07fe17b11d2d321a1720210b3ff20b133bcf0847467e0770183d099899ac0b3b 0 0),
  (8,make 32 13 9 20332 15 0x52f4c0d981e079e774c6778ac231b075d41499054628478dc23f020e043649ed1fd1860ad8efaf0e62206c41289dd4df907df49d6810c63b22fc 0 0),
  (8,make 32 13 9 65077 15 0x2a1c0dc0e011298097840d843c2008377c0af095f37c8aeedc3c09d824e8296cbbf96e4265024a471c120c2d5a18142aa82f8767871c1141c1c9 0 0),
  (8,make 32 13 9 24757 15 0x1f4ab10bff082a3c3ca871b70150e58e812c207103d441673298ce713dc07713f1078e05b46cc407fd06318ec1c70dc590cbd8ba702f0fc8d1b 0 0),
  (8,make 32 13 9 25317 15 0xf41754883127ca00ec74e81b855b4332cf9300d828da4114e150fbe3c3c0d749da0ec016c0d680488123937f1b6e436b060e074f2fdab5e2333 0 0),
  (8,make 32 13 9 20717 15 0x165025c909531f665f83a70032110803481b587b6350435fcea8409d1c2ad430dc9ac1a2f7826859fc032142d653ac47bb98f1659b74843db7a5 0 0),
  (8,make 32 13 9 20342 15 0x2275402042f01c0094c5eb02d10168198899c8027005a1874938937820b245b59203cfa43d36bbc1431fea3a7056542e6dcb60d19c21423737f6 0 0),
  (8,make 32 13 9 38512 15 0x1d8834088320de452f46f21ed7171711fc5c505472ac4665f946105e03406aa4787253a27d8a26c0509626646c33d0c829af922100b281fbb70b 0 0),
  (8,make 32 13 9 22342 15 0x39687c602940d54077cff301d561b21f7c16b2afc7244a1000eb037f40886bbcc7b9ccaa9af1ffcbd120b260365cb812e8a333d6837744fe1f86 0 0),
  (9,make 32 13 9 16658 15 0x12278690114a225460bc12487a30850129cad994f41a90ad100d48be04ccc355c90d15d228dc25d06b307b71b74db169314b7dec0e2c5d043089c 0 0),
  (9,make 32 13 9 14812 16 0x35b1fd701d518ca06ae06ad20db0a4f18a601230a9103d80f9600460db636a20405054b1f040d2f12350f4a15f50c0c1eb755fd15a4028a1c2ff8bb0410 0 0),
  (9,make 32 13 9 38427 15 0x5a845c838e15045b051f02e912da8026d30b836a0a0c2248bab8b691e328f80c65231854d062e4571479a2c888be830c815449f11aac615a2ba 0 0),
  (9,make 32 13 9 19313 16 0x15be093c259a013f09c002ac11720338018b005111c6290d00be041a0b9018d429210eba37b504831ce856ae14182aad154f1e9702f720c205284920853d 0 0),
  (9,make 32 13 9 45577 15 0x2bc00c8071c21fe1d24dc798cd14b619c4f8e82214e18b29432f97d40292462c02a1ef11098e230fa9819502ee11490a121760b4990e36538811 0 0),
  (9,make 32 13 9 13207 16 0x52403020037066d176100a90c2b2c981379120b0442023a11a308c008851c5b02cc040a02760efc16d91d1b224c2f805d34049b0222d06a69eb22890596 0 0),
  (9,make 32 13 9 13333 16 0x5cc07bd05550edd36ab26d417920b3b06ae187e1ee21049066d18f21eb326f327eb021c091a0fba01fe031002d1d8b336a011441b041df50db625c207b6 0 0),
  (9,make 32 13 9 12282 15 0x5f282010bb76b1409d4d31882051c20d4caf009f63aa014ccba110a90dd6c4a01458a4106d60ac505695ae52957358589ce1102958d1db14832f 0 0),
  (10,make 32 13 9 27468 16 0x1bbc031f10e6159e0b9b034501b5154d0cf50150058b367f1c8e02b603c609c31a0900651d0625df134703480046453c01ea153c410f057276fd85e20609 0 0),
  (10,make 32 13 9 13083 15 0x630d7c80ca21540422c7199af455aa3a241900b8f01386ae197f8b2c1cd21e0427820131dfe2778a8e8be4113d88a60e433be4ac2eb90fca91b1 0 0),
  (10,make 32 13 9 17113 16 0x6c601eb16c01d3339861b99127501fd0a4b05000ae706680c2b109e055f6c3e11722d270e980888170d02fd174d07ee116b9d86023f26b132e02bed11fd 0 0),
  (10,make 32 13 9 9853 16 0x11810613068506d62a6c33ea06af0441013705d714b300870fab09151fa31db109ba335d32794a912252025304fa1c3f04c81f64369b01829cd13b7d030c 0 0),
  (10,make 32 13 9 7208 15 0xacce60021b01422e78276037b06d4215c426c39a3dd687c8cac8b2727a84f49dfe0eaf4846954858f01133e0613b3a8e56f910921f52a922ba6 3 0x1a58c9835d636f38058f416),
  (11,make 32 13 9 3983 15 0x6400534a4532788e3bd25c082609f47b4c1dd94d63e2605902c3479019141cfc57582129e729ed6418090607ed67b482994d833e88d6d8ad994f 6 0x7963b5a5c58ede66d632c2cf58ec5909641248058fecb),
  (11,make 32 13 9 13307 15 0x4ee453f042390c420e9f2c126f274c3934a1e03f22f2e0d74101158c56d6449431b0ff1041aa100fe615be8b366e2e72bad4f320c2b0dc6a89c0 7 0x1f58f8717163a73d458e01b2163f7d8559057f0d643d7c258f6fd),
  (11,make 32 13 9 2483 16 0x1117039c0ec000270f830f550cf81a0817702aa113ef05ef4b8c043e01ee222a21a604382d46302008fc30a3122f0f3b1b042936005448368fe20bae1243 12 0x75632e71c58f36e6563e4ed858bade5963ad75159066a41642388558fc510d645ad42590018056467280590879),
  (12,make 32 13 9 4547 15 0x93d1aea06682d4805280f5130f19e609c439fb61b51d449d810d855b00c6d43026e864f2ed69e729982f0d177b292f97e1f9422744470c419b04 13 0x1f58f86a6d6400e1a58fb9b416448b4f590a8239645a30a59109f256430008591ad31964379035929aa09648a10058f4a5),
  (12,make 32 13 9 8092 15 0x2d78cbf095b015e5b500461af429f603808af022f004639f8578887a123e53d439aa02f0a851e19319e9884aa63634da57df57362197c7e43c64 17 0x1e58ebe371641ad9a58e91c61636bcd558fdce51644c6d3590fdb4963cdc11590cb83d63f670e58e53c3163c7ec958fe7715644a5445901ab096435b4159085f),
  (12,make 32 13 9 8267 15 0x7ae03250a100d48670835c245a21a28558041863a2242048c84016fe78bc1428a4112492e5207fdc1f9a3b33d84b28589b2ff878231ae71a67f3 14 0x7d63619da58fd3f5d6451e5658a91b4d63db9d258f57f4163fca4e5908d3316422386591837156433b44590ce905648a140591b84),
  (13,make 32 13 9 2912 15 0x2464575a1e91a0202583988bf905be44442564ef233ae3ff93ce946968ec1f2e05c84a1011b3a382671c9d8aca233880ccd6b3cfd6b1c35a0b72 17 0x1f78d43379643479c58f32761643c11758ec275563af654590a083de3d418d5906da31647a54b590f5629e3804c7591d3919e3ff4c459243a05e3ef94078d2a3),
  (13,make 32 13 9 147 16 0x2bce03ad07c10c4e02615c490b631bb704d30127097404880c8600c713070483038810e62e90549b0aa00e4d14d634a32f818150113a2b0741061e3201ef 20 0x7d6409e5e78ead775e3347db78e2e96163684175913e559647325558ac634d644b01078d5ee3d6427a0c78d2122d645578a78f33a25647eb4858f6661d64637455918d30563ae24078acbf),
  (13,make 32 13 9 13503 15 0x94080a0854f3fc248f80870a90269833bc1040889819b5fe19fa07e418d8a7e8a6b192e2c9c73c475d2b996cd48a224e702d079062eb81b50e60 19 0x1f78cf3375645571b78e1036963e1c9758f9ce59644691578d18e49e3d4b5158e9be3de38480e78e1b225643688878e1c819e3f9e8578de6c116481d4378f4e109641d20178ff9b),
  (14,make 32 13 9 11877 16 0x37f05290faf01b820f22dc407a3031f0d7b08e3014f2264024e199104b553660696149503de0848051e35ad359ca6040f460fb5051d270c31e650e2138d 16 0x75634189c9854c66e6291d19394eb76163ef11798e8b141640594f5900583a637484c58eeb929e35c58978e32221644460798db2e11e3ff64078f3bc),
  (16,make 29 13 9 1503 16 0x5e109b51d5a22a21991059b02a739451b6c28f0749938ff08ce03481078090614b3380032ef41410bfa02bc090a015e0861a02e0325168e 21 0x1c59079f6de39c4d9591b0861e3c1e9778df2259e3401945908df4a6384011788ed6416448e4e98d83c35e37a80c78e55e2d640d38878e42d1de35fa8578f8d20de3c78c278d86005e3917c0590177),
  (6,make 20 14 10 166647 15 0x333008c0fe10134111c1d884200c6c26981a682bc013400781a689ca06cce2dc9ddc79f 0 0),
  (7,make 20 14 10 172102 14 0xbe50c9481127ec11e0308a1922ca08a049834d304a81a0604d922db8207427d10e 0 0),
  (7,make 20 14 10 140683 14 0x15a81be469126ac40f0b941400ec451d1b44046eb29ca8a1c8eba323df8757973a3 0 0),
  (7,make 20 14 10 108043 15 0x94c228505aa120c0c94a3505f918c4092a3ea937f001c5d3803a99ee0922bbe828ed73a 0 0),
  (7,make 20 14 10 144687 14 0x4833dcc4c551788c10e72de13da8d074bdcf2858ad25b6824ba52d797015388ba9 0 0),
  (7,make 20 14 10 119868 15 0x6a1849c83254c5468483398bd02a643850b0e8159056c3f110808ceac1e88cc44068e3c 0 0),
  (7,make 20 14 10 107093 14 0x3ad125db98933449625fea7fbe7d53f0451590aed4f64c304bf3c8900724b7adf5 0 0),
  (7,make 20 14 10 92638 15 0x309b0b38311b6a016c9cd844c008cda4c72d918097e83c7d571865f637437ee32d8617 0 0),
  (8,make 20 14 10 82633 15 0x170d49188e731bc1cd5d9708e37b533c649f9307a3f4606ccb1894696f52717485e8b58 0 0),
  (8,make 20 14 10 84882 15 0x54d451e26c01c0e01dc4ce999b2434485dfbd09421c703354b046d3255a2a6e0c02a748 0 0),
  (8,make 20 14 10 85433 15 0x238cc3a18e20f50438140e955f1bda6bd04be87a8a406903c388daa5078c0e7247c1cd4 0 0),
  (8,make 20 14 10 61058 16 0x26239180efb059b1337097f047307c60a5b3ae8022a1802317424f84a0102e5a22b62bf0127 0 0),
  (9,make 20 14 10 68402 15 0x34a8ab68ab4061a15287a0908ba1fe9d459413e1d8a6e30255c41cac01c4e5384922a1c 0 0),
  (9,make 20 14 10 54478 16 0x115804600d12200322190375396c33056e4015310672217a2d7383051180046009c31a3c1eae 0 0),
  (9,make 20 14 10 43027 17 0x21ec090611ed027e06ae02bbe006a04d5894f853a42bc08ee605608188626802118054b030d60d66 0 0),
  (10,make 20 14 10 37177 15 0xdf711ad8a73373c659074415d65382b954c4d82225bfe577c05863009e8f83993878d71 0 0),
  (10,make 20 14 10 32352 15 0xadaf5b387d0099289d36ecdc2b402cb478e9a1fb81ee4a1a9cc4938d35deaa2c31d0637 0 0),
  (11,make 20 14 10 16427 16 0x407e12bb0261261b29b901ee2e136361b6ca1b171d3e67e82990146d296315bd108b01e50e93 1 0x358fc19),
  (12,make 20 14 10 2597 16 0x824b6fb325da0e52020d6d2345d4207f359e051d48df0c8b29f42a7f09983aac02a20c7601dc 8 0x3164759cb5927a22164969055929190d64447825915e9056447680590cc1),
  (13,make 20 14 10 3087 16 0xd5b037fb5f91fff4335ab3106772b7917ca353e263e67570ac40806265c156904ab063f12a3 12 0x4de3cfc1259189045643b94c59314b29649c408592be6196495bc478fe940de3c8a02591e550564135c0591ff4),
  (16,make 20 14 10 452 16 0x6938140f1bc14f7d32055e1542b401859475185b92464a3d04ba07fd016c004c0555039d0b9f 13 0x137902c43d646a68b5927a62964bbe087901891de40b7465920331563f06445909150d64286c25911a306638484078cd72),
  (18,make 8 15 10 158093 15 0x391c59625ed27e30b1ea330a27 0 0),
  (19,make 8 15 10 112278 15 0x29a53d092c015d633f5175f689 0 0),
  (23,make 8 15 10 25967 16 0x10c32a1bfe387a2c404150f06b0e 1 0x59249d),
  (24,make 8 15 10 7077 16 0x3ddcbc2f31fb9e6523afaa1e4e62 4 0x19649ff05592a4d05e3df68078ef72),
  (27,make 8 15 10 6233 17 0xf488a09738db1ce005d38a0ee1685 5 0x7592a591164abdc37907f50564a5dc058ae51),
  (28,make 4 15 10 14308 15 0xbb7c192c88f 3 0x2790489056499fc078fb34),
  (47,make 4 16 10 5992 18 0xc68e0c0ae1d68 1 0x78f6ae),
  (52,make 4 16 10 3847 17 0x5fa8c12980a83 4 0xde4273427908da05e3e044078fbcd),
  (56,make 4 16 10 21852 13 0x9270212fc 4 0xd64b79427902ae066408b4098fe48),
  (57,make 4 16 10 21567 0 0 4 0xd64c24825930920564c2480593092)]
def expanded := batches.map Prod.snd
end OMA.QuadraticChallenger.ResidualPackets.Encoded
namespace OMA.QuadraticChallenger.ResidualPackets
def withScore (p : Packet) : Packet := {p with scores := observed p}
theorem calculated_score (p : Packet) : observed (withScore p)=(withScore p).scores := rfl
def packets := Encoded.expanded.map withScore
end OMA.QuadraticChallenger.ResidualPackets
end

section
open Finset OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.HardMatrix
def massList : List ℕ := [843008820,60065335,34094159,23369725,17610403,14139908,11804317,10117080,8848576,7795464,6892192,6135139,5475538,4894051,4394183,3940966,3528715,3171955,2848925,2555556,2297938,2060706,1845890,1660129,1492278,1340892,1209671,1090838,983617,890880,807135,731913,667174,606761,550343,499914,452647,408495,368944,331906,297364,266390,237469,210590,186508,164136,143472,125004,107988,92415,78603,66020,54693,44747,35900,28111,21461,15761,10975,7133,4120,1930,433,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem masses (b : Fin 64) : sumTree (NegativeThird.w 268435456 16) (b.val*1024) 10=massList[b.val]?.getD 0 := by
  fin_cases b <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem partition (f : ℕ → ℕ) : sumTree f 0 16=∑ b ∈ range 64, sumTree f (b*1024) 10 := by
  have H := NegativeStage.subblocks f 0 10 64
  simp only [zero_add] at H
  simpa only [sumTree_eq,zero_add,show (2:ℕ)^10=1024 by decide,show (2:ℕ)^16=65536 by decide,show (64:ℕ)*1024=65536 by decide] using H.symm
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem mass16 : sumTree (NegativeThird.w 268435456 16) 0 16=1097190301 := by
  rw [partition]
  calc
    _ = ∑ b ∈ range 64, massList[b]?.getD 0 := sum_congr rfl (fun b hb => masses ⟨b,mem_range.mp hb⟩)
    _ = _ := by decide +kernel
end OMA.QuadraticChallenger.HardMatrix
end

section
open Finset OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.HardMatrix
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
def ml14 : List ℕ := [836528336,53629790,29684617,18710309,12097315,7870111,5137353,3413019,2326295,1563513,1012125,620459,346161,164370,56402,7328]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cells14 (b : Fin 16) : sumTree (NegativeThird.w 268435456 14) (b.val*1024) 10=ml14[b.val]?.getD 0 := by
  fin_cases b <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem mass14 : sumTree (NegativeThird.w 268435456 14) 0 14=973167503 := by
  let f := NegativeThird.w 268435456 14
  have H := NegativeStage.subblocks f 0 10 16
  simp only [zero_add,show (2:ℕ)^10=1024 by decide,show (16:ℕ)*1024=16384 by decide] at H
  change sumTree f 0 14=_
  rw [sumTree_eq]
  simp only [zero_add,show (2:ℕ)^14=16384 by decide]
  rw [←H]
  calc
    _ = ∑ b ∈ range 16, ml14[b]?.getD 0 := sum_congr rfl (fun b hb => cells14 ⟨b,mem_range.mp hb⟩)
    _ = _ := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
def ml15 : List ℕ := [841114846,57372475,31780189,21935417,16619143,13037963,10376354,8322921,6706488,5408400,4352750,3509577,2835719,2297824,1876696,1540700,1272405,1051461,862059,700161,564565,448700,350478,269039,200886,144753,99873,64395,37506,18480,6372,658]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cells15 (b : Fin 32) : sumTree (NegativeThird.w 268435456 15) (b.val*1024) 10=ml15[b.val]?.getD 0 := by
  fin_cases b <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem mass15 : sumTree (NegativeThird.w 268435456 15) 0 15=1035179253 := by
  let f := NegativeThird.w 268435456 15
  have H := NegativeStage.subblocks f 0 10 32
  simp only [zero_add,show (2:ℕ)^10=1024 by decide,show (32:ℕ)*1024=32768 by decide] at H
  change sumTree f 0 15=_
  rw [sumTree_eq]
  simp only [zero_add,show (2:ℕ)^15=32768 by decide]
  rw [←H]
  calc
    _ = ∑ b ∈ range 32, ml15[b]?.getD 0 := sum_congr rfl (fun b hb => cells15 ⟨b,mem_range.mp hb⟩)
    _ = _ := by decide +kernel
end OMA.QuadraticChallenger.HardMatrix
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750 OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.ResidualPackets
def indicesOf (p : Packet) := (List.range p.length).map (index p)
def allIndices := packets.flatMap indicesOf
theorem mass_correct {e : ℕ} (lo : 12 ≤ e) (hi : e ≤ 16) :
    sumTree (NegativeThird.w 268435456 e) 0 e=mass e := by
  interval_cases e
  exacts [NegativeThird.bulk_mass,NegativeWideRows.mass13,HardMatrix.mass14,HardMatrix.mass15,HardMatrix.mass16]
end OMA.QuadraticChallenger.ResidualPackets
end

section
open OMA.S_oeis_a394750 OMA.QuadraticRecord
namespace OMA.QuadraticChallenger.ResidualPackets
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def extraPacket : Packet := ⟨7,13,11,0xfc05000078c500006c050000585500001bf500001a15000004e5,0x3f9f1ed13fae218a3fa842963fb59f2e3f737a1c3f74693c3faa9c2a,0⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem extraFacts : Facts extraPacket := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem extraScores : observed extraPacket=extraPacket.scores := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def extraKeys : List ℕ := [313,1669,1789,5653,6913,7729,16129]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem extraRows {n : ℕ} (h : n∈extraKeys) :
    hardyLittlewoodConst n≤hardyLittlewoodConst ((candidates.filter (·≤n)).sup id) := by
  have allRows : ∀ k∈extraKeys,∃ a : Fin extraPacket.length, NegativeThird.k (index extraPacket a)=k := by decide +kernel
  obtain ⟨a,rfl⟩ := allRows n h
  exact slot extraFacts extraScores NegativeWideRows.mass13 a
end OMA.QuadraticChallenger.ResidualPackets
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750
open OMA.QuadraticChallenger.Charts OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.Unified
def tightKeys : List ℕ := [38503,58549,67159,70003,73039,152839,195499,244843,455473,842629,1225129]
def smallKeys : List ℕ := [29,31]++ResidualPackets.extraKeys++tightKeys
def recordKeys := NegativeStage.records.map Prod.fst
def holes : List ℕ := (ResidualPackets.allIndices.map (fun j => 3*j)) ++
  ((smallKeys++recordKeys).map (fun k => (k-1)/2))
end OMA.QuadraticChallenger.Unified
end

section
open OMA.QuadraticRecord
open OMA.QuadraticChallenger.Charts OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.Wheel
def length (t : ℕ) := (677182+104-t)/105
def first (t u : ℕ) := (u+104-t)/105
noncomputable def signedCoeff (t n : ℕ) := (if n=1 then 1 else multiplier n)*coeff t n
noncomputable def piece (t R len i : ℕ) :=
  let n := 2*i+1
  if ¬rough n ∨ R<n ∨ SmoothRun.eligible n=false then 0 else
    let w := signedCoeff t n
    let v := Unified.rotated n (phase t n)
    let v := if w<0 then broadcast n 2 - v else v
    let full := if len≤n then v else FastRun.tile v (36*n) 19 ((len+n-1)/n)
    (full &&& ((1 <<< (36*len))-1))*w.natAbs
noncomputable def total (t R len i : ℕ) : ℕ → ℕ
  | 0 => piece t R len i
  | h+1 => if R<2*i+1 then 0 else total t R len i h + total t R len (i+2^h) h
def credit (t M G C : ℕ) := 2^35-NegativeThird.needed 268435456 N M G (Unified.coarse t) C
def blockBias (t M : ℕ) (b : Unified.Band) :=
  let a := first t b.1
  (broadcast (first t b.2.1 - a) (credit t M b.2.2.1 b.2.2.2)) <<< (36*a)
def bias (t M : ℕ) := (Unified.bands.map (blockBias t M)).sum
def skips (t : ℕ) := (Unified.holes.filter (fun u => u%105==t)).map (·/105)
def mask (t : ℕ) := (2^(length t)-1) ^^^ ((NegativeThird.bitset (skips t))%2^(length t))
noncomputable def check (t R M : ℕ) :=
  let on := lanes 13 (length t) (mask t) <<< 35
  ((total t R (length t) 0 13 + bias t M) &&& on)==on
end OMA.QuadraticChallenger.Wheel
end

section
open Finset OMA.QuadraticRecord OMA.QuadraticRecord.Binary
open OMA.QuadraticChallenger.Charts OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.Wheel
def digit (n j : ℕ) := natRead (RamifiedRows.row n) (j%n)
theorem digit_small (n j : ℕ) : digit n j≤2 := by
  unfold digit natRead;split <;> first | decide | split <;> decide
def oriented (n : ℕ) (w : ℤ) (j : ℕ) := if w<0 then 2-digit n j else digit n j
theorem oriented_word (n t : ℕ) (w : ℤ) :
    (if w<0 then broadcast n 2-word radix (digit n) t n else word radix (digit n) t n) =
      word radix (oriented n w) t n := by
  by_cases h : w<0
  · have f : (fun j => digit n j+oriented n w j) = fun _ => 2 := by
      funext j;simp only [oriented,if_pos h];have := digit_small n j;omega
    have sum := word_sum radix t n (digit n) (oriented n w)
    rw [f,←broadcast_eq] at sum
    rw [if_pos h,sum];omega
  · rw [if_neg h];apply word_congr;intro j _;simp only [oriented,if_neg h]
theorem word_move (b : ℕ) (f : ℕ → ℕ) (a len : ℕ) :
    word b f a len=word b (fun j => f (a+j)) 0 len := by
  induction len with
  | zero => rfl
  | succ len ih => simp only [word,ih,zero_add]
noncomputable def amount (t R j i : ℕ) :=
  let n := 2*i+1
  if ¬rough n ∨ R<n ∨ SmoothRun.eligible n=false then 0 else
    (signedCoeff t n).natAbs*oriented n (signedCoeff t n) (phase t n+j)
theorem piece_eq {i : ℕ} (hi : i<8192) (t R len : ℕ) (hl : len≤2^19) :
    piece t R len i=word radix (fun j => amount t R j i) 0 len := by
  let n := 2*i+1
  have ho : Odd n := ⟨i,rfl⟩
  have hn : n≤16384 := by dsimp [n];omega
  by_cases skip : ¬rough n ∨ R<n ∨ SmoothRun.eligible n=false
  · simp only [piece,amount,←show n=2*i+1 from rfl,if_pos skip,RamifiedRows.word_zero]
  · have he : SmoothRun.eligible n=true := by cases h : SmoothRun.eligible n <;> simp_all
    let w := signedCoeff t n
    let f := oriented n w
    have per (a : ℕ) : f a=f (a%n) := by simp [f,oriented,digit]
    have size (a : ℕ) : f a<radix := by
      have := digit_small n a;unfold f oriented;split <;> unfold radix <;> omega
    simp only [piece,amount,←show n=2*i+1 from rfl,if_neg skip]
    rw [Unified.rotation hn ho he]
    change _=word radix (fun j => w.natAbs*f (phase t n+j)) 0 len
    rw [word_scale,←word_move]
    have ori := oriented_word n (phase t n) w
    change (if w<0 then broadcast n 2 - _ else _) = word radix f _ n at ori
    change (if signedCoeff t n < 0 then broadcast n 2 - word radix (fun a => natRead (RamifiedRows.row n) (a%n)) (phase t n) n else word radix (fun a => natRead (RamifiedRows.row n) (a%n)) (phase t n) n) = word radix f (phase t n) n at ori
    rw [ori,RamifiedRows.crop ho.pos f per size _ _ hl,Nat.mul_comm]
theorem evaluated {i h : ℕ} (hi : i+2^h≤8192) (t R len : ℕ) (hl : len≤2^19) :
    total t R len i h=word radix (fun j => sumTree (amount t R j) i h) 0 len := by
  induction h generalizing i with
  | zero => exact piece_eq (by simp at hi;omega) t R len hl
  | succ h ih =>
    rw [total]
    by_cases outside : R<2*i+1
    · rw [if_pos outside]
      have z (j : ℕ) : sumTree (amount t R j) i (h+1)=0 := by
        rw [sumTree_eq]
        apply sum_eq_zero;intro a ha
        unfold amount
        exact if_pos (Or.inr (Or.inl (by omega)))
      simp only [z,RamifiedRows.word_zero]
    · rw [if_neg outside,ih (by rw [pow_succ] at hi;omega),ih (by rw [pow_succ] at hi;omega)]
      exact (word_sum ..).symm
end OMA.QuadraticChallenger.Wheel
end

section
open Finset OMA.QuadraticRecord
open OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.Wheel
theorem digit_eq {n : ℕ} (ho : Odd n) (he : SmoothRun.eligible n=true) (a : ℕ) :
    (digit n a:ℤ)=Unified.character a n+1 := by
  have h := RamifiedRows.row_read ho he a
  change (((RamifiedRows.row n).read (a%n):ℤ):ℝ)=(Unified.character a n:ℝ) at h
  have z : (RamifiedRows.row n).read (a%n)=Unified.character a n := by exact_mod_cast h
  exact (read_natRead _ _).trans (by rw [z])
theorem oriented_eq {n : ℕ} (ho : Odd n) (he : SmoothRun.eligible n=true) (w : ℤ) (a : ℕ) :
    (w.natAbs:ℤ)*(oriented n w a:ℤ)=w*Unified.character a n+|w| := by
  have d := digit_eq ho he a
  rw [Int.natCast_natAbs]
  unfold oriented
  split
  · rename_i h
    rw [abs_of_neg h,Int.ofNat_sub (digit_small n a)]
    push_cast
    rw [d];ring
  · rename_i h
    rw [abs_of_nonneg (by omega),d];ring
theorem transfer {t n : ℕ} (ht : t<105) (ho : Odd n) (hr : rough n) (j : ℕ) :
    signedCoeff t n*Unified.character (phase t n+j) n = coeff t n*Unified.character (105*j+t) n ∧
      |signedCoeff t n|≤|coeff t n| := by
  by_cases h : n=1
  · subst n;simp [signedCoeff,Unified.character]
  · have hn := ho.pos
    rw [signedCoeff,if_neg h,shifted ht (by omega) ho hr j,add_comm (phase t n) j,abs_mul]
    constructor
    · ring
    · have htri := jacobiSym.trichotomy (105:ℤ) n
      rw [multiplier,jacRound_eq _ _ _ (by omega) (Nat.odd_iff.mp ho)]
      rcases htri with h|h|h <;> simp [h]
noncomputable def massTerm (t i : ℕ) := if rough (2*i+1) then (coeff t (2*i+1)).natAbs else 0
noncomputable def mass (t : ℕ) := sumTree (massTerm t) 0 13
noncomputable def value (t R j : ℕ) := sumTree (amount t R j) 0 13
theorem point {t : ℕ} (ht : t<105) (R j i : ℕ) :
    (amount t R j i:ℤ) ≤ (if rough (2*i+1) then Unified.character (105*j+t) (2*i+1)*coeff t (2*i+1) else 0) +
      (massTerm t i:ℤ) := by
  let n := 2*i+1
  have ho : Odd n := ⟨i,rfl⟩
  simp only [amount,massTerm,←show n=2*i+1 from rfl]
  by_cases hr : rough n
  · rw [if_pos hr,if_pos hr,Int.natCast_natAbs]
    by_cases skip : ¬rough n ∨ R<n ∨ SmoothRun.eligible n=false
    · rw [if_pos skip,Nat.cast_zero]
      have tri := jacobiSym.trichotomy (n:ℤ) (discr (2*(105*j+t)+1))
      change Unified.character (105*j+t) n=0 ∨ Unified.character (105*j+t) n=1 ∨ Unified.character (105*j+t) n= -1 at tri
      have a := le_abs_self (coeff t n)
      have b := neg_le_abs (coeff t n)
      rcases tri with h|h|h <;> simp [h] <;> omega
    · have he : SmoothRun.eligible n=true := by cases h : SmoothRun.eligible n <;> simp_all
      rw [if_neg skip,Nat.cast_mul,oriented_eq ho he]
      have tr := transfer ht ho hr j
      rw [tr.1,mul_comm];omega
  · simp [hr]
theorem score_eq (t j : ℕ) :
    Alternating.score (2*(105*j+t)+1) 268435456 13 =
    ∑ i ∈ range 8192, if rough (2*i+1) then Unified.character (105*j+t) (2*i+1)*coeff t (2*i+1) else 0 := by
  rw [contracted,← PositiveThird.odd_sum (fun n => if rough n then Unified.character (105*j+t) n*coeff t n else 0) 8192]
  have sz : N=2*8192 := rfl
  change (∑ n ∈ ((Ico 1 N).filter primeTo15).filter (fun n => ¬7∣n),_) = _
  have sides : ((Ico 1 N).filter primeTo15).filter (fun n => ¬7∣n) =
      ((Ico 1 N).filter Odd).filter rough := by
    ext n;simp only [mem_filter,primeTo15,primeTo3,rough,Nat.dvd_iff_mod_eq_zero];tauto
  rw [sides,sum_filter]
theorem aggregate {t : ℕ} (ht : t<105) (R j : ℕ) :
    (value t R j:ℤ)-mass t≤Alternating.score (2*(105*j+t)+1) 268435456 13 := by
  rw [sub_le_iff_le_add,score_eq,value,mass,sumTree_eq,sumTree_eq]
  change ((∑ i ∈ range 8192, amount t R j (0+i):ℕ):ℤ) ≤ _ + ((∑ i ∈ range 8192, massTerm t (0+i):ℕ):ℤ)
  simp only [zero_add,Nat.cast_sum,←sum_add_distrib]
  exact sum_le_sum (fun i _ => point ht R j i)
end OMA.QuadraticChallenger.Wheel
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750
open OMA.QuadraticChallenger.Charts OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.Wheel
theorem amount_small {t : ℕ} (ht : t<105) (R j i : ℕ) : amount t R j i≤2*massTerm t i := by
  let n := 2*i+1
  have ho : Odd n := ⟨i,rfl⟩
  simp only [amount,massTerm,←show n=2*i+1 from rfl]
  split
  · exact Nat.zero_le _
  · rename_i h
    have hr : rough n := by tauto
    rw [if_pos hr]
    have za := (transfer ht ho hr j).2
    rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs] at za
    have ha : (signedCoeff t n).natAbs≤(coeff t n).natAbs := by exact_mod_cast za
    have bound : oriented n (signedCoeff t n) (phase t n+j)≤2 := by
      unfold oriented;split <;> first | omega | exact digit_small .. 
    rw [Nat.mul_comm];exact Nat.mul_le_mul bound ha
theorem value_le {t : ℕ} (ht : t<105) (R j : ℕ) : value t R j≤2*mass t := by
  simp only [value,mass,sumTree_eq,zero_add,mul_sum]
  exact sum_le_sum (fun i _ => amount_small ht R j i)
theorem first_le {t : ℕ} (ht : t<105) (u j : ℕ) :
    first t u≤j ↔ u≤105*j+t := by unfold first;omega
theorem less_first {t : ℕ} (ht : t<105) (u j : ℕ) :
    j<first t u ↔ 105*j+t<u := by have := first_le ht u j;omega
def atBand (t M : ℕ) (b : Unified.Band) (j : ℕ) :=
  if b.1≤105*j+t ∧ 105*j+t<b.2.1 then credit t M b.2.2.1 b.2.2.2 else 0
def allowance (t M : ℕ) (bs : List Unified.Band) (j : ℕ) := (bs.map (fun b => atBand t M b j)).sum
theorem block_eq {t : ℕ} (ht : t<105) (M : ℕ) (b : Unified.Band) (hi : b.2.1≤677182) :
    blockBias t M b=word radix (atBand t M b) 0 (length t) := by
  have funEq : atBand t M b = fun j => if first t b.1≤j ∧ j<first t b.2.1 then credit t M b.2.2.1 b.2.2.2 else 0 := by
    funext j;simp only [atBand,first_le ht,less_first ht]
  have le : first t b.2.1≤length t := by unfold first length;omega
  rw [funEq,NegativeThird.inside_word,blockBias]
  simp only [Nat.zero_le,Nat.max_eq_right,zero_add,min_eq_right le,Nat.sub_zero,
    broadcast_eq _ _ (first t b.1),Nat.shiftLeft_eq,radix,pow_mul]
  exact Nat.mul_comm _ _
theorem blocks_eq {t : ℕ} (ht : t<105) (M : ℕ) (bs : List Unified.Band)
    (hi : ∀ b∈bs,b.2.1≤677182) :
    (bs.map (blockBias t M)).sum=word radix (allowance t M bs) 0 (length t) := by
  induction bs with
  | nil => exact (RamifiedRows.word_zero ..).symm
  | cons b bs ih =>
    change blockBias t M b+(bs.map (blockBias t M)).sum=_
    rw [block_eq ht _ _ (hi _ (by simp)),ih (fun b h => hi _ (List.mem_cons_of_mem _ h)),←word_sum];rfl
theorem off (t M j : ℕ) {bs : List Unified.Band} (h : ∀ b∈bs,105*j+t<b.1 ∨ b.2.1≤105*j+t) :
    allowance t M bs j=0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hz := h b (by simp)
    change atBand t M b j+allowance t M bs j=0
    simp [atBand,show ¬(b.1≤105*j+t ∧ 105*j+t<b.2.1) by omega,ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
theorem onBand (t M j : ℕ) {bs : List Unified.Band} (ord : bs.Pairwise (fun a b => a.2.1≤b.1))
    {b} (hb : b∈bs) (here : b.1≤105*j+t ∧ 105*j+t<b.2.1) :
    allowance t M bs j=credit t M b.2.2.1 b.2.2.2 := by
  induction bs with
  | nil => simp at hb
  | cons a bs ih =>
    have pair := List.pairwise_cons.mp ord
    change atBand t M a j + allowance t M bs j=_
    rcases List.mem_cons.mp hb with rfl|hm
    · rw [off _ _ _ (fun c hc => Or.inl (here.2.trans_le (pair.1 c hc)))];simp [atBand,here]
    · have rel := pair.1 b hm
      simp [atBand,show ¬(a.1≤105*j+t ∧ 105*j+t<a.2.1) by omega,ih pair.2 hm]
theorem allowance_le (t M j : ℕ) (bs : List Unified.Band) (ord : bs.Pairwise (fun a b => a.2.1≤b.1)) :
    allowance t M bs j ≤ 2^35 := by
  by_cases existsB : ∃ b∈bs,b.1≤105*j+t ∧ 105*j+t<b.2.1
  · obtain ⟨b,hb,here⟩ := existsB;rw [onBand _ _ _ ord hb here];exact Nat.sub_le .. 
  · rw [off _ _ _ (fun a ha => by by_contra! z;exact existsB ⟨a,ha,by omega⟩)];exact Nat.zero_le _
theorem marked {j t : ℕ} (ht : t<105) (hj : j<length t) (live : 105*j+t∉Unified.holes) :
    (mask t).testBit j=true := by
  have absent : j∉skips t := by
    intro h
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp h
    obtain ⟨hu,hmod⟩ := List.mem_filter.mp hu
    have e := beq_iff_eq.mp hmod
    have q := Nat.mod_add_div u 105
    apply live;convert hu using 1 <;> omega
  simp [mask,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow,NegativeThird.bitset_on,hj,absent]
set_option maxHeartbeats 0 in
theorem endpoints : ∀ b∈Unified.bands,b.2.1≤677182 := by decide +kernel
theorem original {t R M j : ℕ} (ht : t<105) (hj : 105*j+t<677182) (live : 105*j+t∉Unified.holes)
    (hm : mass t=M) (sm : 2*M<2^35) (ok : check t R M=true) :
    hardyLittlewoodConst (2*(105*j+t)+1)≤hardyLittlewoodConst (Unified.inc (105*j+t)) := by
  have hl : length t≤2^13 := by unfold length;omega
  have bound : j<length t := (less_first ht 677182 j).mpr hj
  let T := fun a => 2^35-allowance t M Unified.bands a
  have diff : (fun a => 2^35-T a)=allowance t M Unified.bands := by
    funext a;exact Nat.sub_sub_self (allowance_le _ _ _ _ Unified.ordered)
  have small (a : ℕ) : value t R a<2^35 := (value_le ht R a).trans_lt (hm ▸ sm)
  have hh := subset_threshold (value t R) T hl small (fun _ => Nat.sub_le ..)
    (evaluated (by decide : 0+2^13≤8192) t R _ (by omega))
    ((blocks_eq ht M _ (hi:=endpoints)).trans (by rw [diff])) (beq_iff_eq.mp ok) bound (marked ht bound live)
  obtain ⟨b,hb,here⟩ := Unified.cover Unified.partition (Nat.zero_le _) hj
  obtain ⟨lo,g,cp,both,hr⟩ := Unified.calibrated b hb
  simp only [zero_add,T] at hh
  rw [onBand _ _ _ Unified.ordered hb here] at hh
  have need : NegativeThird.needed 268435456 N M b.2.2.1 (Unified.coarse t) b.2.2.2≤value t R j := by
    have := small j;unfold credit at hh;omega
  have incEq : Unified.inc (105*j+t)=Unified.inc b.1 := le_antisymm
    ((Unified.inc_mono (by omega : 105*j+t≤b.2.1-1)).trans_eq both.symm) (Unified.inc_mono here.1)
  rw [incEq]
  apply NegativeStage.earlier_bound (by omega) incEq hr
  intro incumbent
  apply le_trans _ incumbent
  have he : Unified.coarse (105*j+t)=Unified.coarse t := by simp [Unified.coarse,Nat.add_comm (105*j) t]
  have hq := (Unified.caps ⟨t,ht⟩).1
  exact Unified.from_score (e:=13) (ho:=⟨105*j+t,rfl⟩) (by decide : 0<268435456) hq cp (by unfold discr;omega)
    (by simpa only [hm] using aggregate ht R j) need (by rw [←he];exact Unified.coarse_bound _)
end OMA.QuadraticChallenger.Wheel
end

section
open OMA.QuadraticRecord
open OMA.QuadraticChallenger.Charts OMA.QuadraticChallenger.Packed
namespace OMA.QuadraticChallenger.WheelCache
def raw (i : ℕ) :=
  let n := 2*i+1
  if Wheel.rough n ∧ SmoothRun.eligible n=true then
    let (a,b) := RamifiedRows.wide n
    let ones := FastRun.tile 1 36 19 n
    ((ones ^^^ (a ||| b)) <<< 1) ||| b
  else 0
def width (p : ℕ) := 36*(32*p+31)
def pack (w i : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => raw i + (pack w (i+1) h <<< w)
def block (p : ℕ) := pack (width p) (16*p) 16
abbrev Record (p : ℕ) := {x : ℕ // x=block p}
def lookup (data : ∀ p,Record p) (i : ℕ) :=
  let p := i/16
  ((data p).1 >>> (width p*(i%16))) &&& ((1 <<< width p)-1)
def rotate (n t base : ℕ) :=
  let skip := 36*(t%n)
  (base >>> skip) ||| ((base &&& ((1 <<< skip)-1)) <<< (36*n-skip))
theorem rot_raw {i : ℕ} (hr : Wheel.rough (2*i+1)) (hs : SmoothRun.eligible (2*i+1)=true) (t : ℕ) :
    rotate (2*i+1) t (raw i)=Unified.rotated (2*i+1) t := by simp only [raw,if_pos (And.intro hr hs)];rfl
theorem raw_lt {i : ℕ} (hi : i<8192) : raw i<2^(36*(2*i+1)) := by
  let n := 2*i+1
  by_cases h : Wheel.rough n ∧ SmoothRun.eligible n=true
  · have rot := rot_raw h.1 h.2 0
    have id : rotate n 0 (raw i)=raw i := by simp [rotate]
    rw [id,Unified.rotation (by dsimp [n];omega) (⟨i,rfl⟩ : Odd n) h.2] at rot
    rw [rot,pow_mul]
    apply word_lt (b:=radix) (by decide)
    intro a
    have sm := Wheel.digit_small n a
    change natRead (RamifiedRows.row n) (a%n)≤2 at sm
    unfold radix;omega
  · simp only [raw,←show n=2*i+1 from rfl,if_neg h];positivity
theorem pack_eq (w i h : ℕ) : pack w i h=word (2^w) raw i h := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => rw [pack,word_head,ih,Nat.shiftLeft_eq,Nat.mul_comm (word ..)]
theorem lookup_eq (data : ∀ p, Record p) {i : ℕ} (hi : i<8192) : lookup data i=raw i := by
  let p := i/16
  let w := width p
  have pos : 1<2^w := by
    have : 0<w := by dsimp [w,width];omega
    exact Nat.one_lt_two_pow this.ne'
  let f := fun j => raw j % 2^w
  have equal : word (2^w) raw (16*p) 16=word (2^w) f (16*p) 16 := by
    apply word_congr;intro j hj
    have small := raw_lt (i:=16*p+j) (by dsimp [p];omega)
    have wide : 36*(2*(16*p+j)+1)≤w := by dsimp [w,width];omega
    exact (Nat.mod_eq_of_lt (small.trans_le (Nat.pow_le_pow_right (by decide) wide))).symm
  have read := digit (b:=2^w) (t:=16*p) (by positivity) f (fun _ => Nat.mod_lt _ (by positivity)) (Nat.mod_lt i (by decide : 0<16))
  change ((data p).1 >>> (w*(i%16))) &&& ((1 <<< w)-1)=raw i
  rw [(data p).2,block,pack_eq,equal,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
  rw [read,show 16*p+i%16=i by dsimp [p];omega]
  unfold f
  apply Nat.mod_eq_of_lt
  exact (raw_lt hi).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [w,width,p];omega))
noncomputable def piece (data : ∀ p,Record p) (t R len i : ℕ) :=
  let n := 2*i+1
  if ¬Wheel.rough n ∨ R<n ∨ SmoothRun.eligible n=false then 0 else
    let w := Wheel.signedCoeff t n
    let v := rotate n (Wheel.phase t n) (lookup data i)
    let v := if w<0 then broadcast n 2 - v else v
    let full := if len≤n then v else FastRun.tile v (36*n) 19 ((len+n-1)/n)
    (full &&& ((1 <<< (36*len))-1))*w.natAbs
noncomputable def total (data : ∀ p,Record p) (t R len i : ℕ) : ℕ → ℕ
  | 0 => piece data t R len i
  | h+1 => if R<2*i+1 then 0 else total data t R len i h + total data t R len (i+2^h) h
noncomputable def check (data : ∀ p,Record p) (t R M : ℕ) :=
  let on := lanes 13 (Wheel.length t) (Wheel.mask t) <<< 35
  ((total data t R (Wheel.length t) 0 13 + Wheel.bias t M) &&& on)==on
theorem piece_eq (data : ∀ p,Record p) (t R len i : ℕ) (hi : i<8192) : piece data t R len i=Wheel.piece t R len i := by
  by_cases skip : ¬Wheel.rough (2*i+1) ∨ R<2*i+1 ∨ SmoothRun.eligible (2*i+1)=false
  · simp only [piece,Wheel.piece,if_pos skip]
  · have hr : Wheel.rough (2*i+1) := by tauto
    have hs : SmoothRun.eligible (2*i+1)=true := by cases h : SmoothRun.eligible (2*i+1) <;> simp_all
    simp only [piece,Wheel.piece,if_neg skip,lookup_eq _ hi,rot_raw hr hs]
theorem total_eq (data : ∀ p,Record p) (t R len i h : ℕ) (hi : i+2^h≤8192) :
    total data t R len i h=Wheel.total t R len i h := by
  induction h generalizing i with
  | zero => exact piece_eq _ _ _ _ _ (by simp at hi;omega)
  | succ h ih =>
    rw [total,Wheel.total]
    split
    · rfl
    · rw [ih _ (by rw [pow_succ] at hi;omega),ih _ (by rw [pow_succ] at hi;omega)]
theorem exactCheck (data : ∀ p,Record p) (t R M : ℕ) : check data t R M=Wheel.check t R M := by
  simp only [check,Wheel.check,total_eq _ _ _ _ _ _ (by decide : 0+2^13≤8192)]
end OMA.QuadraticChallenger.WheelCache
end

section
open Finset OMA.QuadraticRecord OMA.S_oeis_a394750
namespace OMA.QuadraticChallenger.Unified
theorem reserved {u : ℕ} (hu : u∈holes) (hc : 2*u+1∉candidates)
    (cert : ∀ p∈ResidualPackets.packets, ResidualPackets.Facts p ∧ ResidualPackets.observed p=p.scores) :
    hardyLittlewoodConst (2*u+1)≤hardyLittlewoodConst (inc u) := by
  rcases List.mem_append.mp hu with H|H
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp H
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    obtain ⟨A,B⟩ := cert p hp
    have K := ResidualPackets.slot A B (ResidualPackets.mass_correct A.2.1 A.2.2.1) ⟨a,List.mem_range.mp ha⟩
    have eq (z : ℕ) : NegativeThird.k z=2*(3*z)+1 := by unfold NegativeThird.k;omega
    simpa only [NegativeStage.inc,inc,eq] using K
  · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp H
    have prop : ∀ k∈smallKeys++recordKeys,Odd k := by decide +kernel
    obtain ⟨j,hj⟩ := prop n hn
    have eq : 2*((n-1)/2)+1=n := by omega
    simp only [inc,eq] at hc ⊢
    rcases List.mem_append.mp hn with hm|hm
    · rcases List.mem_append.mp hm with hm|hm
      · rcases List.mem_append.mp hm with hm|hm
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
          rcases hm with rfl|rfl <;> exact first_interval (by decide) (by decide) (by decide) hc
        · exact ResidualPackets.extraRows hm
      · have valid : ∀ k∈tightKeys,k∈ExceptionalRows.exceptions := by decide +kernel
        exact ExceptionalRows.original (valid _ hm)
    · have valid : ∀ k∈recordKeys,k∈candidates := by decide +kernel
      exact (hc (valid _ hm)).elim
theorem original (cert : ∀ p∈ResidualPackets.packets, ResidualPackets.Facts p ∧ ResidualPackets.observed p=p.scores)
    (bulk : ∀ u<677182,u∉holes → hardyLittlewoodConst (2*u+1)≤hardyLittlewoodConst (inc u)) :
    OMA.R_oeis_a394750_R2.H2 := by
  intro k hk hl ho hc
  obtain ⟨u,he⟩ := ho
  have eq : k=2*u+1 := by omega
  subst k
  by_cases h : u∈holes
  · exact reserved h hc cert
  · exact bulk u (by omega) h
end OMA.QuadraticChallenger.Unified
end

section
open OMA.QuadraticRecord OMA.QuadraticRecord.Binary
namespace OMA.QuadraticChallenger.WheelBanks
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def bankData (s : ℕ) : {x : ℕ // x=FastRun.bank s} := by
  refine match s with
    | 0 => ?_
    | 1 => ?_
    | 4 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shifted (p s mask : ℕ) :=
  let j := (13-s)*p%8
  ((bankData s).1 &&& mask) <<< ((j*p+s-5)/8)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shifted_eq (p s mask : ℕ) : shifted p s mask=FastRun.shiftedBank p s mask := by
  simp only [shifted,FastRun.shiftedBank,(bankData s).2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def spreadData (d : ℕ) : {x : ℕ // x=FastRun.spreadMask d} := by
  refine match d with
    | 1 => ?_
    | 2 => ?_
    | 4 => ?_
    | 8 => ?_
    | 16 => ?_
    | 32 => ?_
    | 64 => ?_
    | 128 => ?_
    | 256 => ?_
    | 512 => ?_
    | 1024 => ?_
    | 2048 => ?_
    | 4096 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def spread (x : ℕ) : ℕ → ℕ
  | 0 => x
  | s+1 => let d := 1 <<< s
           spread ((x ||| (x <<< (35*d))) &&& (spreadData d).1) s
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem spread_eq (x s : ℕ) : spread x s=FastRun.spread x s := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => rw [spread,FastRun.spread,(spreadData _).2,ih]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def chart (p : ℕ) :=
  if p==3 then 1 else if p==5 then (1 <<< 144) ||| (1 <<< 36) else
    let m := p/2
    let mask := (1 <<< (m*m/8+1))-1
    let src := shifted p 0 mask ||| shifted p 1 mask ||| shifted p 4 mask
    let pos := spread (src%((1 <<< p)-1)) (Nat.log2 p+1)
    let z := (p*(5*p%8)-5)/8
    (FastRun.tile 1 36 19 p) ^^^ (pos ||| (1 <<< (36*z)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chart_eq (p : ℕ) : chart p=FastRun.chart p := by
  simp only [chart,FastRun.chart,shifted_eq,spread_eq];rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def factors (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 =>
    if n≤1 then (0,0) else
    let p := FastRun.factor n
    let z := (p*(5*p%8)-5)/8
    let a := chart p
    let b := 1 <<< (36*z)
    if p==n then (a,b) else
      let q := n/p
      let (c,d) := factors q i
      (FastRun.repeatTo a (36*p) (36*n) ^^^ FastRun.repeatTo c (36*q) (36*n),
       FastRun.repeatTo b (36*p) (36*n) ||| FastRun.repeatTo d (36*q) (36*n))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem factors_eq (n i : ℕ) : factors n i=FastRun.factors n i := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih => simp only [factors,FastRun.factors,chart_eq,ih]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pair (n : ℕ) :=
  if n≤4096 then factors n 13 else
    let p := SmoothRun.divisor n
    let q := n/p
    let (a,b) := factors p 13
    let (c,d) := factors q 13
    (SmoothRun.repeatTo a (36*p) (36*n) ^^^ SmoothRun.repeatTo c (36*q) (36*n),
     SmoothRun.repeatTo b (36*p) (36*n) ||| SmoothRun.repeatTo d (36*q) (36*n))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pair_eq (n : ℕ) : pair n=RamifiedRows.wide n := by
  simp only [pair,RamifiedRows.wide,SmoothRun.components,factors_eq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def raw (i : ℕ) :=
  let n := 2*i+1
  if Wheel.rough n ∧ SmoothRun.eligible n=true then
    let (a,b) := pair n
    let ones := FastRun.tile 1 36 19 n
    ((ones ^^^ (a ||| b)) <<< 1) ||| b
  else 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem raw_eq (i : ℕ) : raw i=WheelCache.raw i := by simp only [raw,WheelCache.raw,pair_eq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pack (w i : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => raw i + (pack w (i+1) h <<< w)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pack_eq (w i h : ℕ) : pack w i h=WheelCache.pack w i h := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => simp only [pack,WheelCache.pack,raw_eq,ih]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def block (p : ℕ) := pack (WheelCache.width p) (16*p) 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def record {p : ℕ} (v : {n : ℕ // n=block p}) : WheelCache.Record p :=
  ⟨v.1,v.2.trans (pack_eq ..)⟩
end OMA.QuadraticChallenger.WheelBanks
end

section
namespace OMA.QuadraticChallenger.WheelCache
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group0 (p : ℕ) : Record p := by
  refine match p with
    | 0 => ?_
    | 1 => ?_
    | 2 => ?_
    | 3 => ?_
    | 4 => ?_
    | 5 => ?_
    | 6 => ?_
    | 7 => ?_
    | 8 => ?_
    | 9 => ?_
    | 10 => ?_
    | 11 => ?_
    | 12 => ?_
    | 13 => ?_
    | 14 => ?_
    | 15 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group1 (p : ℕ) : Record p := by
  refine match p with
    | 16 => ?_
    | 17 => ?_
    | 18 => ?_
    | 19 => ?_
    | 20 => ?_
    | 21 => ?_
    | 22 => ?_
    | 23 => ?_
    | 24 => ?_
    | 25 => ?_
    | 26 => ?_
    | 27 => ?_
    | 28 => ?_
    | 29 => ?_
    | 30 => ?_
    | 31 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group2 (p : ℕ) : Record p := by
  refine match p with
    | 32 => ?_
    | 33 => ?_
    | 34 => ?_
    | 35 => ?_
    | 36 => ?_
    | 37 => ?_
    | 38 => ?_
    | 39 => ?_
    | 40 => ?_
    | 41 => ?_
    | 42 => ?_
    | 43 => ?_
    | 44 => ?_
    | 45 => ?_
    | 46 => ?_
    | 47 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group3 (p : ℕ) : Record p := by
  refine match p with
    | 48 => ?_
    | 49 => ?_
    | 50 => ?_
    | 51 => ?_
    | 52 => ?_
    | 53 => ?_
    | 54 => ?_
    | 55 => ?_
    | 56 => ?_
    | 57 => ?_
    | 58 => ?_
    | 59 => ?_
    | 60 => ?_
    | 61 => ?_
    | 62 => ?_
    | 63 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group4 (p : ℕ) : Record p := by
  refine match p with
    | 64 => ?_
    | 65 => ?_
    | 66 => ?_
    | 67 => ?_
    | 68 => ?_
    | 69 => ?_
    | 70 => ?_
    | 71 => ?_
    | 72 => ?_
    | 73 => ?_
    | 74 => ?_
    | 75 => ?_
    | 76 => ?_
    | 77 => ?_
    | 78 => ?_
    | 79 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group5 (p : ℕ) : Record p := by
  refine match p with
    | 80 => ?_
    | 81 => ?_
    | 82 => ?_
    | 83 => ?_
    | 84 => ?_
    | 85 => ?_
    | 86 => ?_
    | 87 => ?_
    | 88 => ?_
    | 89 => ?_
    | 90 => ?_
    | 91 => ?_
    | 92 => ?_
    | 93 => ?_
    | 94 => ?_
    | 95 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group6 (p : ℕ) : Record p := by
  refine match p with
    | 96 => ?_
    | 97 => ?_
    | 98 => ?_
    | 99 => ?_
    | 100 => ?_
    | 101 => ?_
    | 102 => ?_
    | 103 => ?_
    | 104 => ?_
    | 105 => ?_
    | 106 => ?_
    | 107 => ?_
    | 108 => ?_
    | 109 => ?_
    | 110 => ?_
    | 111 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group7 (p : ℕ) : Record p := by
  refine match p with
    | 112 => ?_
    | 113 => ?_
    | 114 => ?_
    | 115 => ?_
    | 116 => ?_
    | 117 => ?_
    | 118 => ?_
    | 119 => ?_
    | 120 => ?_
    | 121 => ?_
    | 122 => ?_
    | 123 => ?_
    | 124 => ?_
    | 125 => ?_
    | 126 => ?_
    | 127 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group8 (p : ℕ) : Record p := by
  refine match p with
    | 128 => ?_
    | 129 => ?_
    | 130 => ?_
    | 131 => ?_
    | 132 => ?_
    | 133 => ?_
    | 134 => ?_
    | 135 => ?_
    | 136 => ?_
    | 137 => ?_
    | 138 => ?_
    | 139 => ?_
    | 140 => ?_
    | 141 => ?_
    | 142 => ?_
    | 143 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group9 (p : ℕ) : Record p := by
  refine match p with
    | 144 => ?_
    | 145 => ?_
    | 146 => ?_
    | 147 => ?_
    | 148 => ?_
    | 149 => ?_
    | 150 => ?_
    | 151 => ?_
    | 152 => ?_
    | 153 => ?_
    | 154 => ?_
    | 155 => ?_
    | 156 => ?_
    | 157 => ?_
    | 158 => ?_
    | 159 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group10 (p : ℕ) : Record p := by
  refine match p with
    | 160 => ?_
    | 161 => ?_
    | 162 => ?_
    | 163 => ?_
    | 164 => ?_
    | 165 => ?_
    | 166 => ?_
    | 167 => ?_
    | 168 => ?_
    | 169 => ?_
    | 170 => ?_
    | 171 => ?_
    | 172 => ?_
    | 173 => ?_
    | 174 => ?_
    | 175 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group11 (p : ℕ) : Record p := by
  refine match p with
    | 176 => ?_
    | 177 => ?_
    | 178 => ?_
    | 179 => ?_
    | 180 => ?_
    | 181 => ?_
    | 182 => ?_
    | 183 => ?_
    | 184 => ?_
    | 185 => ?_
    | 186 => ?_
    | 187 => ?_
    | 188 => ?_
    | 189 => ?_
    | 190 => ?_
    | 191 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group12 (p : ℕ) : Record p := by
  refine match p with
    | 192 => ?_
    | 193 => ?_
    | 194 => ?_
    | 195 => ?_
    | 196 => ?_
    | 197 => ?_
    | 198 => ?_
    | 199 => ?_
    | 200 => ?_
    | 201 => ?_
    | 202 => ?_
    | 203 => ?_
    | 204 => ?_
    | 205 => ?_
    | 206 => ?_
    | 207 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group13 (p : ℕ) : Record p := by
  refine match p with
    | 208 => ?_
    | 209 => ?_
    | 210 => ?_
    | 211 => ?_
    | 212 => ?_
    | 213 => ?_
    | 214 => ?_
    | 215 => ?_
    | 216 => ?_
    | 217 => ?_
    | 218 => ?_
    | 219 => ?_
    | 220 => ?_
    | 221 => ?_
    | 222 => ?_
    | 223 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group14 (p : ℕ) : Record p := by
  refine match p with
    | 224 => ?_
    | 225 => ?_
    | 226 => ?_
    | 227 => ?_
    | 228 => ?_
    | 229 => ?_
    | 230 => ?_
    | 231 => ?_
    | 232 => ?_
    | 233 => ?_
    | 234 => ?_
    | 235 => ?_
    | 236 => ?_
    | 237 => ?_
    | 238 => ?_
    | 239 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group15 (p : ℕ) : Record p := by
  refine match p with
    | 240 => ?_
    | 241 => ?_
    | 242 => ?_
    | 243 => ?_
    | 244 => ?_
    | 245 => ?_
    | 246 => ?_
    | 247 => ?_
    | 248 => ?_
    | 249 => ?_
    | 250 => ?_
    | 251 => ?_
    | 252 => ?_
    | 253 => ?_
    | 254 => ?_
    | 255 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group16 (p : ℕ) : Record p := by
  refine match p with
    | 256 => ?_
    | 257 => ?_
    | 258 => ?_
    | 259 => ?_
    | 260 => ?_
    | 261 => ?_
    | 262 => ?_
    | 263 => ?_
    | 264 => ?_
    | 265 => ?_
    | 266 => ?_
    | 267 => ?_
    | 268 => ?_
    | 269 => ?_
    | 270 => ?_
    | 271 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group17 (p : ℕ) : Record p := by
  refine match p with
    | 272 => ?_
    | 273 => ?_
    | 274 => ?_
    | 275 => ?_
    | 276 => ?_
    | 277 => ?_
    | 278 => ?_
    | 279 => ?_
    | 280 => ?_
    | 281 => ?_
    | 282 => ?_
    | 283 => ?_
    | 284 => ?_
    | 285 => ?_
    | 286 => ?_
    | 287 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group18 (p : ℕ) : Record p := by
  refine match p with
    | 288 => ?_
    | 289 => ?_
    | 290 => ?_
    | 291 => ?_
    | 292 => ?_
    | 293 => ?_
    | 294 => ?_
    | 295 => ?_
    | 296 => ?_
    | 297 => ?_
    | 298 => ?_
    | 299 => ?_
    | 300 => ?_
    | 301 => ?_
    | 302 => ?_
    | 303 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group19 (p : ℕ) : Record p := by
  refine match p with
    | 304 => ?_
    | 305 => ?_
    | 306 => ?_
    | 307 => ?_
    | 308 => ?_
    | 309 => ?_
    | 310 => ?_
    | 311 => ?_
    | 312 => ?_
    | 313 => ?_
    | 314 => ?_
    | 315 => ?_
    | 316 => ?_
    | 317 => ?_
    | 318 => ?_
    | 319 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group20 (p : ℕ) : Record p := by
  refine match p with
    | 320 => ?_
    | 321 => ?_
    | 322 => ?_
    | 323 => ?_
    | 324 => ?_
    | 325 => ?_
    | 326 => ?_
    | 327 => ?_
    | 328 => ?_
    | 329 => ?_
    | 330 => ?_
    | 331 => ?_
    | 332 => ?_
    | 333 => ?_
    | 334 => ?_
    | 335 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group21 (p : ℕ) : Record p := by
  refine match p with
    | 336 => ?_
    | 337 => ?_
    | 338 => ?_
    | 339 => ?_
    | 340 => ?_
    | 341 => ?_
    | 342 => ?_
    | 343 => ?_
    | 344 => ?_
    | 345 => ?_
    | 346 => ?_
    | 347 => ?_
    | 348 => ?_
    | 349 => ?_
    | 350 => ?_
    | 351 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group22 (p : ℕ) : Record p := by
  refine match p with
    | 352 => ?_
    | 353 => ?_
    | 354 => ?_
    | 355 => ?_
    | _ => ⟨_,rfl⟩
  all_goals
    refine WheelBanks.record ?_
    refine ⟨?_,?_⟩
    rotate_left
    conv_rhs => whnf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def shared (p : ℕ) : Record p := (if p<176 then (if p<80 then (if p<32 then (if p<16 then group0 p else group1 p) else (if p<48 then group2 p else (if p<64 then group3 p else group4 p))) else (if p<128 then (if p<96 then group5 p else (if p<112 then group6 p else group7 p)) else (if p<144 then group8 p else (if p<160 then group9 p else group10 p)))) else (if p<272 then (if p<224 then (if p<192 then group11 p else (if p<208 then group12 p else group13 p)) else (if p<240 then group14 p else (if p<256 then group15 p else group16 p))) else (if p<320 then (if p<288 then group17 p else (if p<304 then group18 p else group19 p)) else (if p<336 then group20 p else (if p<352 then group21 p else group22 p)))))
end OMA.QuadraticChallenger.WheelCache
end

section
open OMA.S_oeis_a394750
namespace OMA.QuadraticChallenger.WheelCache
def plan (t : ℕ) := ([(7039,598782312),(1023,948253566),(895,1046388594),(895,911142880),(383,1196564538),(2047,778710326),(5375,647416448),(383,1332312198),(1023,937365872),(7423,571505498),(383,1397477230),(1791,841393938),(2687,721457280),(255,1674840602),(5887,664975112),(7039,598782312),(767,1058796976),(639,1182094042),(767,911142880),(895,948253566),(895,984079124),(10239,510976744),(383,1332312198),(767,1046388594),(5375,647416448),(383,1397477230),(4479,664975112),(767,911142880),(383,1332312198),(4607,664975112),(3839,669369824),(511,1196564538),(511,1182094042),(2303,721457280),(511,1196564538),(1919,778710326),(10367,510976744),(255,1485326422),(639,1182094042),(5631,647416448),(639,1109053976),(1919,841393938),(2687,721457280),(383,1332312198),(2303,743306306),(2175,757711270),(511,1196564538),(895,937365872),(1023,911142880),(895,948253566),(2047,778710326),(8575,571505498),(255,1674840602),(639,1182094042),(9727,510976744),(383,1397477230),(3711,664975112),(2559,721457280),(383,1485326422),(1535,841393938),(2303,757711270),(1023,948253566),(639,1182094042),(2687,721457280),(895,948253566),(1407,870029919),(4735,647416448),(255,1674840602),(1023,937365872),(5759,647416448),(639,1109053976),(3967,664975112),(1791,805851788),(255,1674840602),(1407,841393938),(6527,598782312),(511,1196564538),(1023,937365872),(2943,721457280),(767,1058796976),(1023,984079124),(6143,647416448),(383,1332312198),(511,1182094042),(11391,510976744),(767,1109053976),(2559,743306306),(1023,911142880),(255,1674840602),(6527,664975112),(2047,757711270),(1023,948253566),(1023,937365872),(1663,805851788),(383,1196564538),(895,984079124),(10239,510976744),(255,1674840602),(1023,937365872),(8191,510976744),(639,1237637028),(1663,841393938),(1023,911142880),(383,1332312198),(1535,841393938)] : List (ℕ × ℕ))[t]?.getD (0,0)
def representative (t : ℕ) := ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,0,16,17,3,1,20,21,7,2,6,10,14,3,7,14,30,4,17,12,4,5,21,37,17,6,40,11,12,7,44,45,4,8,3,1,5,9,13,17,21,10,14,12,37,11,45,1,17,12,1,65,6,13,8,6,40,14,72,13,11,0,4,8,12,16,20,6,7,17,21,40,44,3,13,14,45,1,8,72,4,20,21,13,8,21,100,11,3,7,11] : List ℕ)[t]?.getD 0
def anchors : List (ℕ × ℕ) := [(0,598782312),(1,948253566),(2,1046388594),(3,911142880),(4,1196564538),(5,778710326),(6,647416448),(7,1332312198),(8,937365872),(9,571505498),(10,1397477230),(11,841393938),(12,721457280),(13,1674840602),(14,664975112),(16,1058796976),(17,1182094042),(20,984079124),(21,510976744),(30,669369824),(37,1485326422),(40,1109053976),(44,743306306),(45,757711270),(65,870029919),(72,805851788),(100,1237637028)]
theorem mass_transport {t a : ℕ} (h3 : Wheel.localSign t 3=Wheel.localSign a 3)
    (h5 : Wheel.localSign t 5=Wheel.localSign a 5) (h7 : Wheel.localSign t 7=Wheel.localSign a 7) :
    Wheel.mass t=Wheel.mass a := by
  have b3 : Wheel.weight3 t = Wheel.weight3 a := by unfold Wheel.weight3;rw [h3]
  have b5 : Wheel.weight5 t = Wheel.weight5 a := by unfold Wheel.weight5;rw [h5,b3]
  have bc : Wheel.coeff t = Wheel.coeff a := by unfold Wheel.coeff;rw [h7,b5]
  have b : Wheel.massTerm t = Wheel.massTerm a := by funext i;unfold Wheel.massTerm;rw [bc]
  exact congrArg (fun f => Charts.sumTree f 0 13) b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem calibration : ∀ t : Fin 105, (representative t,(plan t).2)∈anchors ∧
    Wheel.localSign t 3=Wheel.localSign (representative t) 3 ∧
    Wheel.localSign t 5=Wheel.localSign (representative t) 5 ∧
    Wheel.localSign t 7=Wheel.localSign (representative t) 7 ∧ 2*(plan t).2<2^35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Masses := ∀ x∈anchors,Wheel.mass x.1=x.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Comparisons (data : ∀ p, Record p) :=
  ∀ t : Fin 105,check data t (plan t).1 (plan t).2=true
set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
theorem classProof (data : ∀ p,Record p) (masses : Masses) (checks : Comparisons data)
    (t : Fin 105) (j : ℕ) (within : 105*j+t.val<677182) (live : 105*j+t.val∉Unified.holes) :
    hardyLittlewoodConst (2*(105*j+t.val)+1)≤hardyLittlewoodConst (Unified.inc (105*j+t.val)) := by
  obtain ⟨hm,h3,h5,h7,small⟩ := calibration t
  have mh := mass_transport (t:=t.val) (a:=representative t) h3 h5 h7
  have checked : Wheel.check t (plan t).1 (plan t).2=true :=
    Eq.trans (exactCheck data t (plan t).1 (plan t).2).symm (checks t)
  exact @Wheel.original t.val (plan t).1 (plan t).2 j t.isLt within live
    (Eq.trans mh (masses (representative t,(plan t).2) hm)) small checked
set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
theorem allRows (data : ∀ p,Record p) (masses : Masses) (checks : Comparisons data)
    (u : ℕ) (hu : u<677182) (live : u∉Unified.holes) :
    hardyLittlewoodConst (2*u+1)≤hardyLittlewoodConst (Unified.inc u) := by
  let t : Fin 105 := ⟨u%105,Nat.mod_lt _ (by decide)⟩
  have splitAt : 105*(u/105)+t.val=u := by dsimp [t];omega
  have scope : 105*(u/105)+t.val<677182 := splitAt.symm ▸ hu
  have active : 105*(u/105)+t.val∉Unified.holes := splitAt.symm ▸ live
  have pass := classProof data masses checks t (u/105) scope active
  simpa only [splitAt] using pass
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (data : ∀ p,Record p) (masses : Masses) (checks : Comparisons data)
    (cert : ∀ p∈ResidualPackets.packets,ResidualPackets.Facts p ∧ ResidualPackets.observed p=p.scores) :
    OMA.R_oeis_a394750_R2.H2 := Unified.original cert (allRows data masses checks)
end OMA.QuadraticChallenger.WheelCache
end

section
namespace OMA.QuadraticChallenger.Wheel.MassValues
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at0 : mass 0=598782312 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at1 : mass 1=948253566 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at2 : mass 2=1046388594 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at3 : mass 3=911142880 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at4 : mass 4=1196564538 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at5 : mass 5=778710326 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at6 : mass 6=647416448 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at7 : mass 7=1332312198 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at8 : mass 8=937365872 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at9 : mass 9=571505498 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at10 : mass 10=1397477230 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at11 : mass 11=841393938 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at12 : mass 12=721457280 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at13 : mass 13=1674840602 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at14 : mass 14=664975112 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at16 : mass 16=1058796976 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at17 : mass 17=1182094042 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at20 : mass 20=984079124 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at21 : mass 21=510976744 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at30 : mass 30=669369824 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at37 : mass 37=1485326422 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at40 : mass 40=1109053976 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at44 : mass 44=743306306 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at45 : mass 45=757711270 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at65 : mass 65=870029919 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at72 : mass 72=805851788 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem at100 : mass 100=1237637028 := by decide +kernel
end OMA.QuadraticChallenger.Wheel.MassValues
end

section
namespace OMA.QuadraticChallenger.WheelCache
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def Grid (b : ℕ) := ∀ a : Fin 8,8*b+a.val<105 → check shared (8*b+a.val) (plan (8*b+a.val)).1 (plan (8*b+a.val)).2=true
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem grid0 : Grid 0 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem grid1 : Grid 1 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem grid2 : Grid 2 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem grid3 : Grid 3 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem grid4 : Grid 4 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem grid5 : Grid 5 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem grid6 : Grid 6 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem grid7 : Grid 7 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem grid8 : Grid 8 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem grid9 : Grid 9 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem grid10 : Grid 10 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem grid11 : Grid 11 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem grid12 : Grid 12 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem grid13 : Grid 13 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem gridAt (i : Fin 14) : Grid i := by
  fin_cases i
  exacts [grid0,grid1,grid2,grid3,grid4,grid5,grid6,grid7,grid8,grid9,grid10,grid11,grid12,grid13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allChecked : Comparisons shared := by
  intro t
  have slot : 8*(t.val/8)+t.val%8=t.val := by omega
  have h := gridAt ⟨t.val/8,by omega⟩ ⟨t.val%8,Nat.mod_lt _ (by decide)⟩
  change 8*(t.val/8)+t.val%8<105 → check shared (8*(t.val/8)+t.val%8) (plan (8*(t.val/8)+t.val%8)).1 (plan (8*(t.val/8)+t.val%8)).2=true at h
  rw [slot] at h;exact h t.isLt
end OMA.QuadraticChallenger.WheelCache
end

section
open Finset OMA.QuadraticChallenger.Packed OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.ResidualPackets
open BinaryWords (B W)
def early (p : Packet) (count : ℕ) :=
  sumTree (fun c => if c<count then
    HardMatrix.score p.length p.input (stepsFor p) p.exponent (c*(1 <<< p.block)) p.block else 0) 0 (p.exponent-p.block)
def prefixPacket (p : Packet) (count : ℕ) : Packet := {p with scores := early p count}

theorem sumLimb_mono {L K : ℕ} (f : ℕ → ℕ → ℕ) (n i : ℕ) (hi : i<L)
    (H : ∀ a,(∑ c ∈ range K,f c a)<B) :
    limb (∑ c ∈ range K,if c<n then W L (f c) else 0) i ≤
    limb (∑ c ∈ range K,W L (f c)) i := by
  let g := fun c a => if c<n then f c a else 0
  have z : W L (fun _ => 0)=0 := by simp [W,word_as_sum]
  have eq : ∀ c,(if c<n then W L (f c) else 0)=W L (g c) := by
    intro c;by_cases hc : c<n <;> simp [hc,g,z]
  simp only [eq,MatrixDot.sum_words]
  have read (F : ℕ → ℕ) (hf : ∀ a,F a<B) : limb (W L F) i=F i := by
    simp only [limb,Nat.shiftRight_eq_div_pow,B,Nat.and_two_pow_sub_one_eq_mod]
    simpa only [W,B,pow_mul,zero_add] using digit (b:=B) (t:=0) (by decide) F hf hi
  have le (a : ℕ) : (∑ c ∈ range K,g c a)≤∑ c ∈ range K,f c a := by
    apply sum_le_sum;intro b _;dsimp [g];split <;> omega
  rw [read _ (fun a => (le a).trans_lt (H a)),read _ H]
  exact le i

theorem prefix_limb {p : Packet} (count : ℕ) (hL : 0<p.length) (eh : p.exponent≤16)
    (be : p.block≤p.exponent) (D : p.input=W p.length (fun a => 24*index p a+5))
    (M : sumTree (NegativeThird.w 268435456 p.exponent) 0 p.exponent=mass p.exponent)
    (sm : 2*mass p.exponent<B) {i : ℕ} (hi : i<p.length) :
    limb (early p count) i≤limb (observed p) i := by
  let b := p.block
  let e := p.exponent
  let K := 2^(e-b)
  let f := fun c a => sumTree (NegativeThird.part 268435456 e (index p a)) (c*2^b) b
  have cap : 2*sumTree (NegativeThird.w 268435456 e) 0 e<B := M ▸ sm
  have split : 2^(e-b)*2^b=2^e := by rw [←pow_add,Nat.sub_add_cancel be]
  have eb : e-b+b=e := Nat.sub_add_cancel be
  have sums (a : ℕ) : (∑ c ∈ range K,f c a)=sumTree (NegativeThird.part 268435456 e (index p a)) 0 e := by
    have H := NegativeStage.subblocks (NegativeThird.part 268435456 e (index p a)) 0 b K
    simpa only [f,K,zero_add,←pow_add,eb,sumTree_eq] using H
  have hscore (c : ℕ) (hc : c∈range K) :
      HardMatrix.score p.length p.input (stepsFor p) e (c*2^b) b=W p.length (f c) := by
    have hspan : c*2^b+2^b ≤ 2^e := by
      rw [←split,←Nat.succ_mul];exact Nat.mul_le_mul_right _ (mem_range.mp hc)
    have hfull : 2*2^e≤131072 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<2) eh)
    have hsmall (a : ℕ) : index p a<225728 := by unfold index;omega
    apply HardMatrix.score_eq (index p) hL hsmall D ((Nat.mul_le_mul_left _ hspan).trans hfull) _ ((Nat.mul_le_mul_left _ (sumTree_mono _ hspan)).trans_lt cap)
    intro a
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hspan)).trans
    have A : 24*index p a+5≤5417453 := by have := hsmall a;omega
    unfold stepsFor;split
    next h => exact (Nat.mul_le_mul A (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<2) h))).trans (by decide)
    next => exact (Nat.mul_le_mul A hfull).trans (by decide)
  have base := sumLimb_mono (L:=p.length) (K:=K) f count i hi (fun a => (sums a).symm ▸ HardMatrix.score_small cap _)
  let S := fun c => HardMatrix.score p.length p.input (stepsFor p) e (c*2^b) b
  have full : (∑ c ∈ range K,S c)=∑ c ∈ range K,W p.length (f c) := sum_congr rfl hscore
  have part : (∑ c ∈ range K,if c<count then S c else 0)=∑ c ∈ range K,if c<count then W p.length (f c) else 0 := by
    apply sum_congr rfl;intro c hc;rw [show S c=W p.length (f c) from hscore c hc]
  simp only [early,observed,HardMatrix.rolled,sumTree_eq,zero_add,Nat.one_shiftLeft]
  change limb _ i ≤ limb (∑ c ∈ range K,S c) i
  rw [part,full];exact base

theorem fromPrefix {p : Packet} {count : ℕ} (h : Facts (prefixPacket p count)) : Facts (withScore p) := by
  obtain ⟨hl,lo,hi,bl,input,rows⟩ := h
  refine ⟨hl,lo,hi,bl,input,?_⟩
  change 12≤p.exponent at lo
  change p.exponent≤16 at hi
  have m := mass_correct (e:=p.exponent) lo hi
  have sm : 2*mass p.exponent<B := by
    interval_cases he : p.exponent <;> decide
  intro x
  obtain ⟨rad,c,rec,q,sc,fac⟩ := rows x
  exact ⟨rad,c,rec,q,sc.trans (prefix_limb count hl hi bl input m sm x.isLt),fac⟩

end OMA.QuadraticChallenger.ResidualPackets
end
section
open OMA.QuadraticChallenger.Charts
namespace OMA.QuadraticChallenger.ResidualPackets.MatrixCache
open HardMatrix BinaryWords
def columns (L h c : ℕ) := line L * bank (32*L) (fun k => 2*k+1) (c*(1 <<< h)) h
def weights (L e h c : ℕ) := rev (32*L) (NegativeThird.w 268435456 e) (c*(1 <<< h)) h
structure Record (L e h c : ℕ) where
  col : ℕ
  coef : ℕ
  col_eq : col=columns L h c
  coef_eq : coef=weights L e h c
def plain (L e h c : ℕ) : Record L e h c := ⟨_,_,rfl,rfl⟩
def eval {L e h c : ℕ} (saved : Record L e h c) (d st : ℕ) :=
  let w := 32*L
  let m := 1 <<< h
  let (pos,z) := run (line (L*m)) (d*width w m) saved.col 0 st
  ((((pos <<< 1)+z)*saved.coef) >>> (w*(m-1))) &&& ((1 <<< w)-1)
theorem eval_eq {L e h c : ℕ} (saved : Record L e h c) (d st : ℕ) :
    eval saved d st=score L d st e (c*(1 <<< h)) h := by
  simp only [eval,score,saved.col_eq,saved.coef_eq,columns,weights]
def sum (table : ∀ L e h c,Record L e h c) (p : Packet) (count : ℕ) :=
  sumTree (fun c => if c<count then eval (table p.length p.exponent p.block c) p.input (stepsFor p) else 0) 0 (p.exponent-p.block)
theorem sum_eq (table : ∀ L e h c,Record L e h c) (p : Packet) (count : ℕ) :
    sum table p count=early p count := by simp only [sum,early,eval_eq]
end OMA.QuadraticChallenger.ResidualPackets.MatrixCache
end
section
namespace OMA.QuadraticChallenger.ResidualPackets.MatrixCache
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def vectors12 (c : ℕ) : Record 52 12 9 c := by
  refine match c with
    | 0 => ?_
    | 1 => ?_
    | 2 => ?_
    | 3 => ?_
    | 4 => ?_
    | 5 => ?_
    | 6 => ?_
    | _ => plain _ _ _ _
  all_goals
    refine ⟨?_,?_,?_,?_⟩
    rotate_left 2
    conv_rhs => whnf
    conv_rhs => whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def vectors13 (c : ℕ) : Record 32 13 9 c := by
  refine match c with
    | 0 => ?_
    | 1 => ?_
    | 2 => ?_
    | 3 => ?_
    | 4 => ?_
    | 5 => ?_
    | 6 => ?_
    | 7 => ?_
    | 8 => ?_
    | 9 => ?_
    | 10 => ?_
    | 11 => ?_
    | 12 => ?_
    | 13 => ?_
    | _ => plain _ _ _ _
  all_goals
    refine ⟨?_,?_,?_,?_⟩
    rotate_left 2
    conv_rhs => whnf
    conv_rhs => whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def vectors14 (c : ℕ) : Record 20 14 10 c := by
  refine match c with
    | 0 => ?_
    | 1 => ?_
    | 2 => ?_
    | 3 => ?_
    | 4 => ?_
    | 5 => ?_
    | 6 => ?_
    | 7 => ?_
    | 8 => ?_
    | 9 => ?_
    | 10 => ?_
    | 11 => ?_
    | 12 => ?_
    | 13 => ?_
    | 14 => ?_
    | 15 => ?_
    | _ => plain _ _ _ _
  all_goals
    refine ⟨?_,?_,?_,?_⟩
    rotate_left 2
    conv_rhs => whnf
    conv_rhs => whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def vectors15 (c : ℕ) : Record 8 15 10 c := by
  refine match c with
    | 0 => ?_
    | 1 => ?_
    | 2 => ?_
    | 3 => ?_
    | 4 => ?_
    | 5 => ?_
    | 6 => ?_
    | 7 => ?_
    | 8 => ?_
    | 9 => ?_
    | 10 => ?_
    | 11 => ?_
    | 12 => ?_
    | 13 => ?_
    | 14 => ?_
    | 15 => ?_
    | 16 => ?_
    | 17 => ?_
    | 18 => ?_
    | 19 => ?_
    | 20 => ?_
    | 21 => ?_
    | 22 => ?_
    | 23 => ?_
    | 24 => ?_
    | 25 => ?_
    | 26 => ?_
    | _ => plain _ _ _ _
  all_goals
    refine ⟨?_,?_,?_,?_⟩
    rotate_left 2
    conv_rhs => whnf
    conv_rhs => whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def vectors16 (c : ℕ) : Record 4 16 10 c := by
  refine match c with
    | 0 => ?_
    | 1 => ?_
    | 2 => ?_
    | 3 => ?_
    | 4 => ?_
    | 5 => ?_
    | 6 => ?_
    | 7 => ?_
    | 8 => ?_
    | 9 => ?_
    | 10 => ?_
    | 11 => ?_
    | 12 => ?_
    | 13 => ?_
    | 14 => ?_
    | 15 => ?_
    | 16 => ?_
    | 17 => ?_
    | 18 => ?_
    | 19 => ?_
    | 20 => ?_
    | 21 => ?_
    | 22 => ?_
    | 23 => ?_
    | 24 => ?_
    | 25 => ?_
    | 26 => ?_
    | 27 => ?_
    | 28 => ?_
    | 29 => ?_
    | 30 => ?_
    | 31 => ?_
    | 32 => ?_
    | 33 => ?_
    | 34 => ?_
    | 35 => ?_
    | 36 => ?_
    | 37 => ?_
    | 38 => ?_
    | 39 => ?_
    | 40 => ?_
    | 41 => ?_
    | 42 => ?_
    | 43 => ?_
    | 44 => ?_
    | 45 => ?_
    | 46 => ?_
    | 47 => ?_
    | 48 => ?_
    | 49 => ?_
    | 50 => ?_
    | 51 => ?_
    | 52 => ?_
    | 53 => ?_
    | 54 => ?_
    | 55 => ?_
    | _ => plain _ _ _ _
  all_goals
    refine ⟨?_,?_,?_,?_⟩
    rotate_left 2
    conv_rhs => whnf
    conv_rhs => whnf
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tables : ∀ L e h c,Record L e h c
  | 52,12,9,c => vectors12 c
  | 32,13,9,c => vectors13 c
  | 20,14,10,c => vectors14 c
  | 8,15,10,c => vectors15 c
  | 4,16,10,c => vectors16 c
  | L,e,h,c => plain L e h c
end OMA.QuadraticChallenger.ResidualPackets.MatrixCache
end

namespace OMA.QuadraticChallenger.ResidualPackets.MatrixCache
def package (p : Packet) (cut : ℕ) := {p with scores := sum tables p cut}
theorem valid {p : Packet} {cut : ℕ} (H : Facts (package p cut)) : Facts (withScore p) := by
  apply fromPrefix (count:=cut)
  simpa only [package,sum_eq,prefixPacket] using H
end OMA.QuadraticChallenger.ResidualPackets.MatrixCache
namespace OMA.QuadraticChallenger.WheelCache
open OMA.QuadraticChallenger.ResidualPackets
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem massChecks : Masses := by
  intro x hx
  simp only [anchors,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [Wheel.MassValues.at0,Wheel.MassValues.at1,Wheel.MassValues.at2,Wheel.MassValues.at3,Wheel.MassValues.at4,Wheel.MassValues.at5,Wheel.MassValues.at6,Wheel.MassValues.at7,Wheel.MassValues.at8,Wheel.MassValues.at9,Wheel.MassValues.at10,Wheel.MassValues.at11,Wheel.MassValues.at12,Wheel.MassValues.at13,Wheel.MassValues.at14,Wheel.MassValues.at16,Wheel.MassValues.at17,Wheel.MassValues.at20,Wheel.MassValues.at21,Wheel.MassValues.at30,Wheel.MassValues.at37,Wheel.MassValues.at40,Wheel.MassValues.at44,Wheel.MassValues.at45,Wheel.MassValues.at65,Wheel.MassValues.at72,Wheel.MassValues.at100]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def entry (i : ℕ) := Encoded.batches[i]?.getD (0,⟨0,0,0,0,0,0⟩)
def recipe (i : ℕ) := (entry i).2
def measured (i : ℕ) := MatrixCache.package (recipe i) (entry i).1
def Page (b : ℕ) := ∀ a : Fin 8,8*b+a.val<90 → Facts (measured (8*b+a.val))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem page0 : Page 0 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem page1 : Page 1 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem page2 : Page 2 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem page3 : Page 3 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem page4 : Page 4 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem page5 : Page 5 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem page6 : Page 6 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem page7 : Page 7 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem page8 : Page 8 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem page9 : Page 9 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem page10 : Page 10 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem page11 : Page 11 := by intro a;fin_cases a <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem perPage (i : Fin 12) : Page i := by
  fin_cases i
  exacts [page0,page1,page2,page3,page4,page5,page6,page7,page8,page9,page10,page11]
theorem eachRecipe (i : Fin 90) : Facts (withScore (recipe i)) := by
  have slot : 8*(i.val/8)+i.val%8=i.val := by omega
  have h := perPage ⟨i.val/8,by omega⟩ ⟨i.val%8,Nat.mod_lt _ (by decide)⟩
  change 8*(i.val/8)+i.val%8<90 → Facts (measured (8*(i.val/8)+i.val%8)) at h
  rw [slot] at h
  exact MatrixCache.valid (h i.isLt)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem packetChecks (p : Packet) (hp : p∈packets) : Facts p ∧ observed p=p.scores := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  obtain ⟨i,hi,hq⟩ := List.getElem_of_mem ha
  have len : Encoded.expanded.length=90 := by decide +kernel
  have hi' : i<Encoded.batches.length := by simpa [Encoded.expanded] using hi
  have hval : Encoded.batches[i].2=a := by simpa [Encoded.expanded] using hq
  have eq : recipe i=a := by simp only [recipe,entry,List.getElem?_eq_getElem hi',Option.getD_some,hval]
  exact ⟨eq ▸ eachRecipe ⟨i,len ▸ hi⟩,calculated_score _⟩
end OMA.QuadraticChallenger.WheelCache
theorem OMA.solution : OMA.R_oeis_a394750_R2.H2 :=
  OMA.QuadraticChallenger.WheelCache.original _ OMA.QuadraticChallenger.WheelCache.massChecks
    OMA.QuadraticChallenger.WheelCache.allChecked OMA.QuadraticChallenger.WheelCache.packetChecks
