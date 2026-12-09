import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

namespace TernaryObstructions
open Finset

private def window (a b : ℕ) := (Nat.primesLE b).filter fun p => a<p

private theorem mem_window {a b p : ℕ} :
    p∈window a b ↔ a<p ∧ p≤b ∧ p.Prime := by
  simp only [window,mem_filter,Nat.mem_primesLE]
  tauto

private theorem window_split {u v w : ℕ} (hu : u≤v) (hv : v≤w) :
    window u w = window u v ∪ window v w := by
  ext p
  simp only [mem_union,mem_window]
  by_cases prime : p.Prime
  · simp [prime]; omega
  · simp [prime]

private theorem window_disjoint (u v w : ℕ) : Disjoint (window u v) (window v w) := by
  refine Finset.disjoint_left.mpr ?_
  intro p h q
  exact (not_lt_of_ge (mem_window.mp h).2.1) (mem_window.mp q).1

/-- At most 2·2^j / j primes lie in the j-th dyadic interval. Their product
divides the middle binomial coefficient and each prime is larger than 2^j. -/
private theorem dyadic_bin_card (j : ℕ) :
    j*(window (2^j) (2^(j+1))).card ≤ 2*2^j := by
  let x := 2^j
  let S := window x (x+x)
  have divides : (∏ p∈S, p) ∣ (x+x).choose x := by
    apply Finset.prod_primes_dvd _ (fun p h => (mem_window.mp h).2.2.prime)
    intro p h
    obtain ⟨gt,le,prime⟩ := mem_window.mp h
    exact prime.dvd_choose_add gt gt le
  have lower : x^S.card ≤ ∏ p∈S, p := by
    calc x^S.card = ∏ _p∈S, x := by simp
         _ ≤ _ := prod_le_prod' (fun p h => (mem_window.mp h).1.le)
  have upper : ∏ p∈S, p ≤ 2^(x+x) :=
    (Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_right x x)) divides).trans (Nat.choose_le_two_pow _ _)
  have compare : (2:ℕ)^(j*S.card) ≤ 2^(x+x) := by
    rw [pow_mul]
    exact lower.trans upper
  have result := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp compare
  simpa [S,x,pow_succ,two_mul,mul_two] using result

private theorem bin_mass_bound {j : ℕ} (hj : 0<j) :
    ∑ p∈window (2^j) (2^(j+1)), (1:ℝ)/p ≤ 2/j := by
  let S := window (2^j) (2^(j+1))
  have x : (0:ℝ)<(2:ℝ)^j := by positivity
  have jpos : (0:ℝ)<j := by exact_mod_cast hj
  have c : (j:ℝ)*S.card ≤ 2*(2:ℝ)^j := by exact_mod_cast dyadic_bin_card j
  calc ∑ p∈S, (1:ℝ)/p ≤ ∑ _p∈S, (1:ℝ)/(2:ℝ)^j := by
         apply sum_le_sum
         intro p h
         exact one_div_le_one_div_of_le x (by exact_mod_cast (mem_window.mp h).1.le)
       _ = S.card/(2:ℝ)^j := by simp [div_eq_mul_inv]
       _ ≤ 2/j := by
         apply (div_le_div_iff₀ x jpos).mpr
         linarith

private theorem window_mass_bound {a : ℕ} (ha : 0<a) (b : ℕ) :
    ∑ p∈window (2^a) (2^(a+b)), (1:ℝ)/p ≤ 2*b/a := by
  induction b with
  | zero =>
    have empty : window (2^a) (2^a)=∅ := by ext p; simp [mem_window]; omega
    simp [empty]
  | succ b ih =>
    rw [Nat.add_succ,window_split (v:=2^(a+b))
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega)),
      sum_union (window_disjoint ..)]
    have po : (0:ℝ)<a := by exact_mod_cast ha
    have ab : (a:ℝ) ≤ (a+b:ℕ) := by exact_mod_cast Nat.le_add_right a b
    have localBound := bin_mass_bound (j:=a+b) (by omega)
    have frac : (2:ℝ)/(a+b:ℕ) ≤ 2/a := div_le_div_of_nonneg_left (by norm_num) po ab
    exact (add_le_add ih (localBound.trans frac)).trans_eq (by push_cast; ring)

/-- The reciprocal masses over t shifted dyadic intervals are bounded by
the first exponent and the number of intervals. -/
theorem dyadic_prime_window_bound (J t : ℕ) (hJ : 0<J) :
    ∑ p∈(Nat.primesLE (2^(J+t))).filter (fun p => 2^J<p), (1:ℝ)/p ≤ 2*t/J :=
  window_mass_bound hJ t

private theorem scaled_window (A w t : ℕ) (hA : 0<A) (ht : 0<t) :
    ∑ p∈window (2^(A*t)) (2^((A+w)*t)), (1:ℝ)/p ≤
      ∑ i∈range w, (2:ℝ)/(A+i:ℕ) := by
  induction w with
  | zero =>
    have empty : window (2^(A*t)) (2^(A*t))=∅ := by ext p; simp [mem_window]; omega
    simp [empty]
  | succ w ih =>
    rw [sum_range_succ,window_split (v:=2^((A+w)*t))
      (Nat.pow_le_pow_right (by decide : 0<2) (by gcongr;omega))
      (Nat.pow_le_pow_right (by decide : 0<2) (by gcongr;omega)),
      sum_union (window_disjoint ..)]
    apply add_le_add ih
    have block := window_mass_bound (Nat.mul_pos (show 0<A+w by omega) ht) t
    rw [show (A+(w+1))*t=(A+w)*t+t by ring]
    apply block.trans
    push_cast
    have tpos : (0:ℝ)<t := by exact_mod_cast ht
    have apos : (0:ℝ)<A+w := by exact_mod_cast (show 0<A+w by omega)
    field_simp
    ring_nf
    exact le_rfl

/-- The primes in a block of t consecutive dyadic intervals beginning at
2^(A·t) carry at most 2/A total reciprocal mass. -/
theorem dyadic_prime_window (A t : ℕ) (hA : 0<A) (ht : 0<t) :
    ∑ p∈(Nat.primesLE (2^((A+1)*t))).filter (fun p => 2^(A*t)<p), (1:ℝ)/p ≤ 2/A := by
  have bound := window_mass_bound (Nat.mul_pos hA ht) t
  rw [add_mul,one_mul]
  change ∑ p∈window (2^(A*t)) (2^(A*t+t)), (1:ℝ)/p ≤ _
  apply bound.trans
  push_cast
  have tpos : (0:ℝ)<t := by exact_mod_cast ht
  have apos : (0:ℝ)<A := by exact_mod_cast hA
  field_simp
  ring_nf
  exact le_rfl

/-- The interval from 2^(4t) to 2^(6t) has reciprocal prime mass at most 9/10. -/
theorem dyadic_prime_window_three_halves (t : ℕ) (ht : 0<t) :
    ∑ p∈(Nat.primesLE (2^(6*t))).filter (fun p => 2^(4*t)<p), (1:ℝ)/p ≤ 9/10 := by
  apply (scaled_window 4 2 t (by decide) ht).trans
  norm_num [sum_range_succ]

/-- Six successive groups yield a subunit mass even with an upper exponent 8/5
times the lower one. -/
theorem dyadic_prime_window_eight_fifths (t : ℕ) (ht : 0<t) :
    ∑ p∈(Nat.primesLE (2^(16*t))).filter (fun p => 2^(10*t)<p), (1:ℝ)/p ≤ 49/50 := by
  apply (scaled_window 10 6 t (by decide) ht).trans
  norm_num [sum_range_succ]

end TernaryObstructions
