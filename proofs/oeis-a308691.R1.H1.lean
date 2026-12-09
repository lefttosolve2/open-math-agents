import OMAReductions.R_oeis_a308691_R1
import Mathlib.RingTheory.ZMod.UnitsCyclic

open OMA.S_oeis_a308691

theorem OMA.solution : OMA.R_oeis_a308691_R1.H1 := by
  intro j _ hj hz
  have digits (k : ℕ) : len k = Nat.log 10 (2^k) + 1 :=
    Nat.length_digits 10 (2^k) (by decide) (by positivity)
  have len_le : len j ≤ 69 := by
    rw [← OMA.R_oeis_a308691_R1.len_229, digits, digits]
    exact Nat.add_le_add_right (Nat.log_mono_right (Nat.pow_le_pow_right (by decide) hj)) 1
  have len_pos : 0 < len j := by rw [digits]; omega
  have den : (0 : ℚ) < len j := by exact_mod_cast len_pos
  have width : (len j : ℚ) ≤ 69 := by exact_mod_cast len_le
  have count : (1 : ℚ) ≤ zeros j := by exact_mod_cast (show 1 ≤ zeros j from hz)
  exact (div_le_div_iff₀ (by norm_num) den).mpr (by linarith)

namespace ZeroDigitBounds
open OMA.S_oeis_a308691

/-- Omitting a decimal prefix cannot increase the number of zero digits. -/
theorem suffix_le (n d : ℕ) :
    ((10 : ℕ).digits (n % 10^d)).count 0 ≤ ((10 : ℕ).digits n).count 0 := by
  by_cases small : n < 10^d
  · simp [Nat.mod_eq_of_lt small]
  let r := n % 10^d
  have rm : r < 10^d := Nat.mod_lt _ (by positivity)
  have w : (Nat.digits 10 r).length ≤ d := (Nat.digits_length_le_iff (by decide) r).2 rm
  have hi : 0 < n / 10^d := Nat.div_pos (by omega) (by positivity)
  have append := Nat.digits_append_zeroes_append_digits (k:=d-(Nat.digits 10 r).length)
    (n:=r) (by decide : 1 < 10) hi
  rw [Nat.add_sub_of_le w, show r + 10^d*(n/10^d) = n from Nat.mod_add_div ..] at append
  rw [←append]
  simp only [List.count_append, r]
  omega

/-- A suffix alone can certify the required density, at any exponent. -/
theorem enough_suffix {k d l : ℕ} (width : len k ≤ l)
    (enough : l ≤ 69*((10 : ℕ).digits (2^k % 10^d)).count 0) :
    len k ≤ 69*zeros k :=
  width.trans (enough.trans (Nat.mul_le_mul_left 69 (suffix_le (2^k) d)))

end ZeroDigitBounds

namespace ZeroDigitBounds
open OMA.S_oeis_a308691

/-- The last `d` digits of a power of two recur periodically once the exponent reaches `d`. -/
theorem decimal_period (d k u : ℕ) (dk : d ≤ k) :
    2^(k+(5^d).totient*u) ≡ 2^k [MOD 10^d] := by
  have co : (2^d).Coprime (5^d) := ((by decide : Nat.Coprime 2 5).pow_left _).pow_right _
  rw [show (10:ℕ)^d=2^d*5^d by rw [←mul_pow]; rfl]
  apply (Nat.modEq_and_modEq_iff_modEq_mul co).mp
  constructor
  · exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega))).trans
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 dk)).symm
  · have periodic := (Nat.ModEq.pow_totient ((by decide : Nat.Coprime 2 5).pow_right d)).pow u
    simpa only [pow_add, pow_mul, one_pow, mul_one] using periodic.mul_left (2^k)

end ZeroDigitBounds

namespace ZeroDigitBounds
open OMA.S_oeis_a308691

private theorem zero_padding {k d n z : ℕ} (height : 10^d ≤ 2^k)
    (res : 2^k % 10^d = n) (width : n < 10^(d-z)) (enough : z ≤ d) : z ≤ zeros k := by
  have w : (Nat.digits 10 n).length ≤ d-z := (Nat.digits_length_le_iff (by decide) n).2 width
  have pos : 0 < 2^k/10^d := Nat.div_pos height (by positivity)
  have suff := Nat.digits_append_zeroes_append_digits (b:=10) (n:=n)
    (k:=d-(Nat.digits 10 n).length) (by decide) pos
  rw [Nat.add_sub_of_le (show (Nat.digits 10 n).length ≤ d by omega),←res,Nat.mod_add_div] at suff
  change z ≤ (Nat.digits 10 (2^k)).count 0
  rw [←suff]
  simp only [List.count_append,List.count_replicate_self,res]
  omega

/-- Every prescribed exponent progression contains an infinite progression on which
every power of two has at least `z` zero digits. -/
theorem zero_subprogression (a h z : ℕ) (pos : 0<h) :
    ∃ b s : ℕ, 0<s ∧ ∀ u : ℕ, ∃ j : ℕ, b+s*u = a+h*j ∧ z ≤ zeros (b+s*u) := by
  let d := a + h*(3*(z+1))
  let t := (5^d).totient
  let s := t*h
  let b := d + s*(4*d)
  have ht : 0<t := Nat.totient_pos.mpr (by positivity)
  have hs : 0<s := Nat.mul_pos ht pos
  have three : 3*(z+1) ≤ d := by
    have v := Nat.mul_le_mul_right (3*(z+1)) (show 1≤h from pos)
    dsimp [d]; omega
  have width : 2^d < 10^(d-z) := calc
    2^d ≤ 2^(2*(d-z)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^2)^(d-z) := pow_mul ..
    _ < 10^(d-z) := Nat.pow_lt_pow_left (by decide) (by omega)
  refine ⟨b,s,hs,fun u => ⟨3*(z+1)+t*(4*d+u),?_,?_⟩⟩
  · dsimp [b,s,d]
    ring
  have align : b+s*u = d+t*(h*(4*d+u)) := by dsimp [b,s];ring
  have high : 10^d ≤ 2^(b+s*u) := calc
    (10:ℕ)^d ≤ (2^4)^d := Nat.pow_le_pow_left (by decide) _
    _ = 2^(4*d) := (pow_mul ..).symm
    _ ≤ 2^(b+s*u) := by
      have v := Nat.mul_le_mul_right (4*d) (show 1 ≤ s from hs)
      apply Nat.pow_le_pow_right (by decide)
      dsimp [b];omega
  apply zero_padding high (n:=2^d) _ width (by omega)
  rw [align]
  have eq : 2^(d+t*(h*(4*d+u))) % 10^d = 2^d % 10^d := decimal_period d d _ le_rfl
  exact eq.trans (Nat.mod_eq_of_lt (width.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))))

end ZeroDigitBounds

/-! The binomial recurrence adapts the earlier DecimalDigitCounts proof for digit five.
Exact counts of padded decimal suffixes with a prescribed number of zeros. -/

namespace ZeroDigitBounds.Words
open Finset

/-- Count zeros among the k least significant decimal digits, padding on the left with zeros. -/
def paddedZeros : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => paddedZeros k (x/10) + if x%10 = 0 then 1 else 0

theorem paddedZeros_mod (k x : ℕ) : paddedZeros k (x % 10^k) = paddedZeros k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_comm, paddedZeros, paddedZeros, Nat.mod_mul_right_div_self, ih,
      Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]

private theorem blocks (n : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ range (n*10), f x = ∑ q ∈ range n, ∑ b ∈ range 10, f (q*10+b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ (fun q => ∑ b ∈ range 10, f (q*10+b)), ih]

private theorem at_digit (q b k : ℕ) (hb : b < 10) :
    paddedZeros (k+1) (q*10+b) = paddedZeros k q + if b = 0 then 1 else 0 := by
  simp [paddedZeros,Nat.add_comm (q*10) b,Nat.add_mul_div_right, Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb]

private theorem count_step (k : ℕ) (F : ℕ → ℕ) :
    ∑ x ∈ range (10^(k+1)), F (paddedZeros (k+1) x) =
      9 * (∑ x ∈ range (10^k), F (paddedZeros k x)) + ∑ x ∈ range (10^k), F (paddedZeros k x + 1) := by
  rw [pow_succ, blocks, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  calc
    _ = ∑ b ∈ range 10, F (paddedZeros k q + if b = 0 then 1 else 0) := by
      apply sum_congr rfl
      intro b hb
      rw [at_digit _ _ _ (mem_range.mp hb)]
    _ = _ := by norm_num [sum_range_succ]; ring

def count (k i : ℕ) := ((range (10^k)).filter (fun x => paddedZeros k x = i)).card

theorem exact_count (k i : ℕ) : count k i = k.choose i * 9^(k-i) := by
  induction k generalizing i with
  | zero => cases i <;> simp [count,paddedZeros]
  | succ k ih =>
    have he := count_step k (fun u => if u=i then 1 else 0)
    cases i with
    | zero =>
      have step : count (k+1) 0 = 9 * count k 0 := by
        simpa only [count, Finset.card_filter, Nat.succ_ne_zero, if_false, Finset.sum_const_zero, add_zero] using he
      rw [step, ih]
      simp [pow_succ, Nat.mul_comm]
    | succ i =>
      simp only [Nat.add_right_cancel_iff] at he
      have step : count (k+1) (i+1) = 9 * count k (i+1) + count k i := by
        simpa only [count, Finset.card_filter] using he
      rw [step, ih, ih, Nat.choose_succ_succ]
      by_cases hi : i+1 ≤ k
      · have h : k-i = (k-(i+1))+1 := by omega
        rw [Nat.succ_sub_succ_eq_sub, h, pow_succ]
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : k < i+1)]
        simp

theorem few_count (k m : ℕ) :
    ((range (10^k)).filter (fun x => paddedZeros k x < m)).card =
      ∑ i ∈ range m, k.choose i * 9^(k-i) := by
  have h := sum_card_fiberwise_eq_card_filter (range (10^k)) (range m) (paddedZeros k)
  simp_rw [← exact_count]
  simpa only [mem_range, count] using h.symm

theorem split_paddedZeros (k l x : ℕ) :
    paddedZeros (k+l) x = paddedZeros l x + paddedZeros k (x/10^l) := by
  induction l generalizing x with
  | zero => simp [paddedZeros]
  | succ l ih =>
    change paddedZeros (k+l) (x/10) + _ = (paddedZeros l (x/10) + _) + paddedZeros k (x / 10^(l+1))
    rw [ih, pow_succ', ← Nat.div_div_eq_div_mul]
    omega

theorem padded_le_digits {k n : ℕ} (height : 10^k ≤ n) :
    paddedZeros k n ≤ (Nat.digits 10 n).count 0 := by
  induction k generalizing n with
  | zero => simp [paddedZeros]
  | succ k ih =>
    have hp : 0<n := lt_of_lt_of_le (by positivity) height
    have smaller : 10^k ≤ n/10 := (Nat.le_div_iff_mul_le (by decide)).2
      (by simpa only [pow_succ] using height)
    have bound := ih smaller
    rw [Nat.digits_def' (by decide) hp,List.count_cons,paddedZeros]
    by_cases hz : n%10=0 <;> simp [hz] <;> omega

theorem prefix_le {h s n : ℕ} (height : 10^(h+s) ≤ n) :
    paddedZeros h ((n%10^(h+s))/10^s) ≤ (Nat.digits 10 n).count 0 := by
  have bound := padded_le_digits height
  rw [←paddedZeros_mod (h+s) n, split_paddedZeros] at bound
  omega

end ZeroDigitBounds.Words

namespace ZeroDigitBounds
open OMA.S_oeis_a308691

/-- Stop scanning once the requested number of zeros has been found. -/
private def searchZeros : ℕ → ℕ → ℕ → Bool
  | 0, z, _ => z == 0
  | _+1, 0, _ => true
  | d+1, z+1, n =>
    if n%10=0 then searchZeros d z (n/10) else searchZeros d (z+1) (n/10)

private theorem searchZeros_sound {d z n : ℕ} (test : searchZeros d z n = true) :
    z ≤ Words.paddedZeros d n := by
  induction d generalizing z n with
  | zero => simpa [searchZeros,Words.paddedZeros] using test
  | succ d ih =>
    cases z with
    | zero => exact Nat.zero_le _
    | succ z =>
      by_cases hz : n%10=0
      · simp [searchZeros,hz] at test
        simpa [Words.paddedZeros,hz] using ih test
      · simp [searchZeros,hz] at test
        simpa [Words.paddedZeros,hz] using ih test

private def scan (w m z : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rows+1, r => searchZeros w z r && scan w m z rows ((r*2)%m)

private theorem scan_sound {w z rows k : ℕ}
    (checked : scan w (10^w) z rows (2^k % 10^w) = true) :
    ∀ j < rows, z ≤ Words.paddedZeros w (2^(k+j)) := by
  induction rows generalizing k with
  | zero => omega
  | succ rows ih =>
    simp only [scan, Bool.and_eq_true] at checked
    intro j hj
    cases j with
    | zero => simpa [Words.paddedZeros_mod] using searchZeros_sound checked.1
    | succ j =>
      have eq : (2^k%10^w*2)%10^w=2^(k+1)%10^w := by rw [pow_succ,Nat.mod_mul_mod]
      rw [eq] at checked
      simpa only [show k+(j+1)=k+1+j by omega] using ih checked.2 j (by omega)

private theorem covers {z d k start rows : ℕ} (lo : start ≤ k) (hi : k < start+rows)
    (suffixFits : 10^d ≤ 2^start) (width : 2^(start+rows-1) < 10^(69*z))
    (checked : scan d (10^d) z rows (2^start % (10^d)) = true) : len k ≤ 69*zeros k := by
  have upper := (Nat.pow_le_pow_right (by decide : 0<2) (show k ≤ start+rows-1 by omega)).trans_lt width
  have length : len k ≤ 69*z := (Nat.digits_length_le_iff (by decide) _).2 upper
  have lower := scan_sound checked (k-start) (by omega)
  rw [Nat.add_sub_of_le lo] at lower
  exact length.trans (Nat.mul_le_mul_left 69 (lower.trans
    (Words.padded_le_digits (suffixFits.trans (Nat.pow_le_pow_right (by decide) lo)))))

set_option maxRecDepth 15000 in
private theorem test_first : scan 164 (10^164) 6 200 (2^1001 % (10^164)) = true := by
  decide +kernel

set_option maxRecDepth 15000 in
private theorem test_second : scan 212 (10^212) 9 800 (2^1201 % (10^212)) = true := by
  decide +kernel

set_option maxRecDepth 25000 in
private theorem test_third : scan 356 (10^356) 18 2096 (2^2001 % (10^356)) = true := by
  decide +kernel

/-- Every exponent from 1001 through 4096 meets the catalog's zero-count threshold. -/
theorem through_4096 {k : ℕ} (lo : 1000 < k) (hi : k ≤ 4096) : len k ≤ 69*zeros k := by
  by_cases a : k ≤ 1200
  · exact covers (by omega) (by omega) (by decide +kernel) (by decide +kernel) test_first
  by_cases b : k ≤ 2000
  · exact covers (by omega) (by omega) (by decide +kernel) (by decide +kernel) test_second
  exact covers (by omega) (by omega) (by decide +kernel) (by decide +kernel) test_third

end ZeroDigitBounds

namespace FiveOrderBlock

/-- Two has full multiplicative order modulo each positive power of five. -/
theorem order_two (r : ℕ) : orderOf (2 : ZMod (5^(r+1))) = 4*5^r := by
  have four : orderOf (2 : ZMod 5) = 4 := by
    apply (orderOf_eq_iff (by decide : 0 < 4)).2
    exact ⟨by decide, fun m lt pos => by interval_cases m <;> decide⟩
  let f := ZMod.castHom (dvd_pow_self 5 (Nat.succ_ne_zero r)) (ZMod 5)
  have divides : 4 ∣ orderOf (2 : ZMod (5^(r+1))) := by
    have h := orderOf_map_dvd f.toMonoidHom (2 : ZMod (5^(r+1)))
    change orderOf (f 2) ∣ orderOf (2 : ZMod (5^(r+1))) at h
    simpa only [map_ofNat, four] using h
  have fourth : (2 : ZMod (5^(r+1)))^4 = 1 + (5:ℕ) * (3:ℤ) := by norm_num
  have h := ZMod.orderOf_one_add_mul_prime (p:=5) (by decide) (by decide) 3 (by decide) r
  rw [← fourth, orderOf_pow_of_dvd (by decide) divides] at h
  rw [← h, Nat.mul_div_cancel' divides]

/-- A full block of successive powers, starting at any exponent, has distinct residues. -/
theorem powers_block_injective (r start : ℕ) {i j : ℕ} (hi : i<4*5^r) (hj : j<4*5^r)
    (h : 2^(start+i) ≡ 2^(start+j) [MOD 5^(r+1)]) : i=j := by
  have positive : 0 < orderOf (2 : ZMod (5^(r+1))) := by rw [order_two]; positivity
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  simp only [Nat.cast_pow, Nat.cast_ofNat] at eq
  have modEq := (orderOf_pos_iff.mp positive).pow_eq_pow_iff_modEq.mp eq
  rw [order_two] at modEq
  exact (Nat.ModEq.add_left_cancel' start modEq).eq_of_lt_of_lt hi hj

end FiveOrderBlock

namespace ZeroDigitBounds
open Finset OMA.S_oeis_a308691

/-- Within one prefix cell there are at most one hundred admissible coordinates.
The remainder modulo one hundred distinguishes them. -/
private theorem same_cell {A S u v : ℕ} (positive : 0<A) (step : 0<S)
    (width : S≤100*A) (cell : A*u/S = A*v/S) (code : u%100=v%100) : u=v := by
  have near {x y : ℕ} (hc : A*x/S=A*y/S) : y<x+100 := by
    have hy := Nat.mod_add_div (A*y) S
    have hx := Nat.mod_add_div (A*x) S
    have hr := Nat.mod_lt (A*y) step
    rw [←hc] at hy
    apply (Nat.mul_lt_mul_left positive).mp
    rw [Nat.mul_add,Nat.mul_comm A 100]
    omega
  have h1 := near cell
  have h2 := near cell.symm
  omega

/-- If the selected suffix period is at least as long as the exponent block, a word
of length h occurs as its leading prefix on at most a hundred exponents under the
given width condition. -/
theorem few_zeros_block {start N h s r m : ℕ} (place : h+s=r+1)
    (high : 10^(h+s) ≤ 2^start) (starts : h+s ≤ start)
    (period : N ≤ 4*5^r) (width : 10^s ≤ 100*2^(h+s)) :
    ((range N).filter (fun i => zeros (start+i) < m)).card ≤
      100 * ∑ j ∈ range m, h.choose j * 9^(h-j) := by
  let d := h+s
  let R := fun i : ℕ => 2^(start+i) % 10^d
  let U := fun i : ℕ => (R i)/2^d
  have base : (10:ℕ)^d=2^d*5^d := by rw [←mul_pow];rfl
  have decomp (i : ℕ) : 2^d*U i = R i := by
    have dd : 2^d ∣ (2:ℕ)^(start+i) := pow_dvd_pow _ (show d ≤ start+i by dsimp [d];omega)
    have dm : 2^d ∣ (10:ℕ)^d := by rw [base];exact dvd_mul_right _ _
    exact Nat.mul_div_cancel' ((Nat.dvd_mod_iff dm).mpr dd)
  let w := fun i : ℕ => R i / 10^s
  let bad := (range (10^h)).filter (fun a => Words.paddedZeros h a < m)
  let code := fun i : ℕ => (w i,U i%100)
  have inj := @Finset.card_le_card_of_injOn _ _
    ((range N).filter (fun i => zeros (start+i) < m)) (bad ×ˢ range 100) code
  have maps : Set.MapsTo code ↑((range N).filter (fun i => zeros (start+i) < m))
      ↑(bad ×ˢ range 100) := by
    intro i hi
    obtain ⟨_,few⟩ := mem_filter.mp hi
    have rh : R i<10^h*10^s := by rw [←pow_add];exact Nat.mod_lt _ (by positivity)
    have lowerBound := Words.prefix_le (h:=h) (s:=s) (n:=2^(start+i))
      (high.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).2 rh),
      lowerBound.trans_lt few⟩, mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  have bound := inj maps (by
    intro i hi j hj eq
    have wi : w i=w j := congrArg Prod.fst eq
    have ui : U i%100=U j%100 := congrArg Prod.snd eq
    have hc : 2^d*U i/10^s=2^d*U j/10^s := by rw [decomp,decomp]; exact wi
    have q := same_cell (by positivity) (by positivity) width hc ui
    have ri : R i=R j := by rw [←decomp,←decomp,q]
    have congr : 2^(start+i) ≡ 2^(start+j) [MOD 10^d] := ri
    have five : 5^(r+1) ∣ (10:ℕ)^d := by rw [←place,base];exact dvd_mul_left _ _
    exact FiveOrderBlock.powers_block_injective r start ((mem_range.mp (mem_filter.mp hi).1).trans_le period)
      ((mem_range.mp (mem_filter.mp hj).1).trans_le period) (congr.of_dvd five))
  rw [Finset.card_product,Finset.card_range,show bad.card = _ from Words.few_count h m,Nat.mul_comm] at bound
  exact bound

end ZeroDigitBounds

namespace ZeroDigitBounds
open Finset OMA.S_oeis_a308691

/-- A quantitative bound on any interval of X consecutive exponents with fewer than m zero digits. -/
theorem few_zeros_interval (a X m : ℕ) (positive : 0<X) :
    let h := Nat.log 10 X
    let d := Nat.log 5 (2*X)+1
    ((range X).filter (fun k => zeros (a+k) < m)).card ≤
      4*d + 100 * ∑ j ∈ range m, h.choose j * 9^(h-j) := by
  let h := Nat.log 10 X
  let r := Nat.log 5 (2*X)
  let d := r+1
  change _ ≤ 4*d + 100 * ∑ j ∈ range m, h.choose j * 9^(h-j)
  have xlo : 10^h ≤ X := Nat.pow_log_le_self _ (by omega)
  have xhi : X < 10^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
  have flo : 5^r ≤ 2*X := Nat.pow_log_le_self _ (by omega)
  have fhi : 2*X < 5^d := Nat.lt_pow_succ_log_self (by decide) _
  have hd : h ≤ d := by
    by_contra! hn
    have v := Nat.pow_le_pow_right (by decide : 0<10) (show d+1 ≤ h by omega)
    have y := Nat.pow_le_pow_left (by decide : 5≤10) d
    rw [pow_succ] at v
    omega
  have places : h+(d-h)=d := Nat.add_sub_of_le hd
  have dupper : 5^d ≤ 100*10^h := by
    change 5^(r+1) ≤ _
    rw [pow_succ] at xhi ⊢
    omega
  have gap : 10^(d-h) ≤ 100*2^d := by
    refine Nat.le_of_mul_le_mul_left (c:=10^h) ?_ (by positivity)
    rw [←pow_add,places]
    calc
      (10:ℕ)^d = 2^d*5^d := by rw [←mul_pow];rfl
      _ ≤ 2^d*(100*10^h) := Nat.mul_le_mul_left _ dupper
      _ = _ := by ring
  have era : X ≤ 4*5^r := by
    change 2*X < 5^(r+1) at fhi
    rw [pow_succ] at fhi
    omega
  have whole : 10^d ≤ 2^(4*d) := by
    rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
  by_cases small : X < 4*d
  · have v := card_filter_le (range X) (fun k => zeros (a+k) < m)
    rw [card_range] at v
    omega
  have b := few_zeros_block (start:=a+4*d) (N:=X-4*d) (h:=h) (s:=d-h) (r:=r) (m:=m)
    places (by rw [places]; exact whole.trans (Nat.pow_le_pow_right (by decide) (by omega))) (by rw [places];omega)
    ((Nat.sub_le ..).trans era) (by simpa only [places] using gap)
  rw [Finset.card_filter] at b ⊢
  conv_lhs => rw [show X=4*d+(X-4*d) by omega,Finset.sum_range_add]
  have cap := Finset.card_filter_le (range (4*d)) (fun k => zeros (a+k) < m)
  rw [Finset.card_filter, Finset.card_range] at cap
  simpa only [Nat.add_assoc] using Nat.add_le_add cap b

end ZeroDigitBounds

namespace ZeroDigitBounds
open Finset OMA.S_oeis_a308691

/-- A weighted binomial bound for the small-zero-count tail. -/
theorem weighted_tail {h m : ℕ} {t : ℝ} (tpos : 0 < t) (tone : t ≤ 1) (cut : m ≤ h+1) :
    ((∑ j ∈ range m, h.choose j * 9^(h-j) : ℕ) : ℝ) * t^m ≤ (9+t)^h := by
  push_cast
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ range m, (h.choose j : ℝ) * 9^(h-j) * t^j := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one tpos.le tone (mem_range.mp hj).le) (by positivity)
    _ ≤ ∑ j ∈ range (h+1), (h.choose j : ℝ) * 9^(h-j) * t^j :=
      sum_le_sum_of_subset_of_nonneg (range_mono cut) (by intros; positivity)
    _ = _ := by
      rw [add_comm (9:ℝ) t, add_pow]
      exact sum_congr rfl (fun j _ => by ring)

end ZeroDigitBounds
