import OMAReductions.R_oeis_a263613_R1_H2_R1

/-!
# Base-four palindromic cubes of minimal digit length
Credit: ksepehr. A two-direction uniqueness argument eliminates carries.
Related plan by ordinarybob in Left to Solve note 2454251.
-/
namespace TwoReadings
open Finset OMA.S_oeis_a263613

def low (n : ℕ) (x : ℕ → ℕ) : ℕ := ∑ i ∈ range n, 4^i*x i

def high (n : ℕ) (x : ℕ → ℕ) : ℕ := ∑ i ∈ range n, 4^(n-1-i)*x i

theorem low_step (n : ℕ) (x : ℕ → ℕ) :
    low (n+1) x = 4*low n (fun i => x (i+1)) + x 0 := by
  unfold low
  rw [sum_range_succ', mul_sum]
  simp only [pow_succ', mul_assoc, pow_zero, one_mul]

theorem high_step (n : ℕ) (x : ℕ → ℕ) :
    high (n+1) x = high n (fun i => x (i+1)) + 4^n*x 0 := by
  unfold high
  rw [sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show n - (i+1) = n - 1 - i by omega]

theorem high_bound (n : ℕ) (x : ℕ → ℕ) (hx : ∀ i < n, x i < 4) :
    high n x < 4^n := by
  induction n generalizing x with
  | zero => simp [high]
  | succ n ih =>
    rw [high_step, pow_succ]
    have a := ih (fun i => x (i+1)) (fun i hi => hx (i+1) (by omega))
    have b := Nat.mul_le_mul_left (4^n) (show x 0 ≤ 3 by have z := hx 0 (Nat.succ_pos n); omega)
    omega

/-- Only one of the vectors is assumed to have bounded coefficients.
    The high reading bounds the first coefficient of the other vector.
    The low reading then identifies it modulo four. -/
theorem two_readings (n : ℕ) (c e : ℕ → ℕ) (he : ∀ i < n, e i < 4)
    (hl : low n c = low n e) (hh : high n c = high n e) :
    ∀ i < n, c i = e i := by
  induction n generalizing c e with
  | zero => simp
  | succ n ih =>
    have h : high (n+1) c < 4^(n+1) := hh.trans_lt (high_bound _ _ he)
    rw [high_step, pow_succ] at h
    have hc : c 0 < 4 := Nat.lt_of_mul_lt_mul_left
      (lt_of_le_of_lt (Nat.le_add_left _ _) h)
    rw [low_step, low_step] at hl
    rw [high_step, high_step] at hh
    have he0 := he 0 (Nat.succ_pos n)
    have h0 : c 0 = e 0 := by omega
    rw [h0] at hl hh
    intro i hi
    cases i with
    | zero => exact h0
    | succ i =>
      exact ih (fun j => c (j+1)) (fun j => e (j+1))
        (fun j hj => he _ (by omega)) (by omega) (by omega) i (by omega)

def digit (x i : ℕ) : ℕ := x / 4^i % 4

theorem digit_val {x i : ℕ} (hi : i < (Nat.digits 4 x).length) :
    digit x i = (Nat.digits 4 x)[i] := by
  rw [digit, Nat.self_div_pow_eq_ofDigits_drop i x (by decide : 2 ≤ 4),
    List.drop_eq_getElem_cons hi, Nat.ofDigits_cons, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (Nat.digits_lt_base (by decide : 1 < 4) (List.getElem_mem hi))

theorem reflected {x k : ℕ} (hx : IsBase4Palindrome x)
    (hlen : (Nat.digits 4 x).length = k+1) (i : ℕ) (hi : i ≤ k) :
    digit x (k-i) = digit x i := by
  have ht : i < (Nat.digits 4 x).reverse.length := by simp [hlen,hi]
  have h := List.getElem_reverse ht
  unfold IsBase4Palindrome at hx
  simp only [hx, hlen, Nat.add_sub_cancel] at h
  rw [digit_val (by omega : k-i < (Nat.digits 4 x).length),
    digit_val (by omega : i < (Nat.digits 4 x).length)]
  exact h.symm

theorem low_digits (x n : ℕ) : low n (digit x) = x % 4^n := by
  induction n with
  | zero => simp [low, Nat.mod_one]
  | succ n ih =>
    unfold low at *
    rw [sum_range_succ, ih, Nat.mod_pow_succ]
    rfl

theorem readings {x k : ℕ} (hx : IsBase4Palindrome x)
    (hlen : (Nat.digits 4 x).length = k+1) :
    low (k+1) (digit x) = x ∧ high (k+1) (digit x) = x := by
  have hl : low (k+1) (digit x) = x := by
    rw [low_digits]
    exact Nat.mod_eq_of_lt ((Nat.digits_length_le_iff (by decide : 1 < 4) x).mp hlen.le)
  refine ⟨hl, ?_⟩
  refine Eq.trans ?_ hl
  unfold low high
  rw [← sum_range_reflect (fun i => 4^i * digit x i) (k+1)]
  apply sum_congr rfl
  intro i hi
  simp only [Nat.add_sub_cancel]
  rw [reflected hx hlen i (by simpa using mem_range.mp hi)]

end TwoReadings


namespace TwoReadings
open Finset OMA.S_oeis_a263613

abbrev Triple := ℕ × ℕ × ℕ

def box (k : ℕ) : Finset Triple :=
  range (k+1) ×ˢ (range (k+1) ×ˢ range (k+1))

def idx (u : Triple) := u.1 + u.2.1 + u.2.2

def weight (d : ℕ → ℕ) (u : Triple) := d u.1 * d u.2.1 * d u.2.2

def coeff (k : ℕ) (d : ℕ → ℕ) (j : ℕ) :=
  ∑ u ∈ box k, if idx u = j then weight d u else 0

theorem mem_box {k i j t : ℕ} :
    (i,j,t) ∈ box k ↔ i ≤ k ∧ j ≤ k ∧ t ≤ k := by
  simp [box]

theorem sum_coeff (k : ℕ) (d a : ℕ → ℕ) :
    ∑ j ∈ range (3*k+1), a j * coeff k d j =
      ∑ u ∈ box k, a (idx u) * weight d u := by
  simp only [coeff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  rintro ⟨i,j,t⟩ h
  obtain ⟨hi,hj,ht⟩ := mem_box.mp h
  rw [sum_eq_single_of_mem (idx (i,j,t)) (mem_range.mpr (by unfold idx; dsimp; omega))]
  · simp
  · intro b _ hb
    simp only [if_neg (Ne.symm hb), mul_zero]

theorem product_sum (k : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (k+1), f i)^3 = ∑ u ∈ box k, weight f u := by
  rw [pow_succ, sq]
  simp only [box, sum_product, weight, sum_mul, mul_sum]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => sum_congr rfl (fun l _ => ?_)))
  ring

theorem low_coeff (k : ℕ) (d : ℕ → ℕ) :
    low (3*k+1) (coeff k d) = (low (k+1) d)^3 := by
  unfold low
  rw [sum_coeff k d (fun j => 4^j), product_sum]
  refine sum_congr rfl ?_
  rintro ⟨i,j,t⟩ _
  simp only [weight, idx, pow_add]
  ring

theorem high_coeff (k : ℕ) (d : ℕ → ℕ) :
    high (3*k+1) (coeff k d) = (high (k+1) d)^3 := by
  unfold high
  simp only [Nat.add_sub_cancel]
  rw [sum_coeff k d (fun j => 4^(3*k-j)), product_sum]
  refine sum_congr rfl ?_
  rintro ⟨i,j,t⟩ h
  obtain ⟨hi,hj,ht⟩ := mem_box.mp h
  simp only [weight, idx]
  rw [show 3*k-(i+j+t) = (k-i)+(k-j)+(k-t) by omega, pow_add, pow_add]
  ring

theorem all_small {r k : ℕ} (hr : IsBase4Palindrome r) (hc : IsBase4Palindrome (r^3))
    (hn : (Nat.digits 4 r).length = k+1)
    (hm : (Nat.digits 4 (r^3)).length = 3*k+1) (j : ℕ) (hj : j ≤ 3*k) :
    coeff k (digit r) j < 4 := by
  obtain ⟨a,b⟩ := readings hr hn
  obtain ⟨c,d⟩ := readings hc hm
  have he : ∀ i < 3*k+1, digit (r^3) i < 4 := fun _ _ => Nat.mod_lt _ (by decide)
  have h := two_readings (3*k+1) (coeff k (digit r)) (digit (r^3)) he
    (by rw [low_coeff, a, c]) (by rw [high_coeff, b, d])
  rw [h j (by omega)]
  exact he j (by omega)

end TwoReadings


namespace TwoReadings
open Finset OMA.S_oeis_a263613

/-- Four contributions to the coefficient of degree k include the three
    endpoint permutations and a triple formed by a mirrored interior pair. -/
theorem middle {d : ℕ → ℕ} {k : ℕ} (hk : 0 < k) (ha : 0 < d 0) (hb : 0 < d k)
    (h : coeff k d k < 4) {i : ℕ} (hi : 0 < i) (hj : i < k) (hs : d (k-i) = d i) :
    d i = 0 := by
  by_contra hn
  let t : Finset Triple := {(0,0,k), (0,k,0), (k,0,0), (i,k-i,0)}
  have hsub : t ⊆ box k := by
    intro u hu
    simp only [t, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> rw [mem_box] <;> omega
  have hcard : t.card = 4 := by
    have hk0 : k ≠ 0 := ne_of_gt hk
    have h0k : 0 ≠ k := Ne.symm hk0
    have hi0 : i ≠ 0 := ne_of_gt hi
    have h0i : 0 ≠ i := Ne.symm hi0
    have hki : k ≠ i := ne_of_gt hj
    simp [t,hk0,h0k,h0i,hki]
  have hpos : 0 < d (k-i) := hs.symm ▸ Nat.pos_of_ne_zero hn
  have le : 4 ≤ coeff k d k := by
    calc
      4 = ∑ _ ∈ t, (1 : ℕ) := by simp [hcard]
      _ ≤ ∑ u ∈ t, if idx u = k then weight d u else 0 := by
        apply sum_le_sum
        intro u hu
        have hi' := Nat.pos_of_ne_zero hn
        simp only [t, mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;>
          simp only [idx, weight, Nat.zero_add, Nat.add_zero, Nat.add_sub_of_le hj.le, if_true] <;>
          exact Nat.succ_le_of_lt (by positivity)
      _ ≤ coeff k d k := sum_le_sum_of_subset hsub
  exact (not_lt_of_ge le) h

theorem classification (r : ℕ) (hr : 4 ≤ r) (pr : IsBase4Palindrome r)
    (pc : IsBase4Palindrome (r^3))
    (hlen : (Nat.digits 4 (r^3)).length + 2 = 3 * (Nat.digits 4 r).length) :
    ∃ k : ℕ, r = 4^(k+1)+1 := by
  let k := (Nat.digits 4 r).length - 1
  have hl : 1 < (Nat.digits 4 r).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 4) _).mpr hr
  have hk : 0 < k := by dsimp [k]; omega
  have hn : (Nat.digits 4 r).length = k+1 := by dsimp [k]; omega
  have hm : (Nat.digits 4 (r^3)).length = 3*k+1 := by omega
  have bound := all_small pr pc hn hm
  have last : 0 < digit r k := by
    have h1 : 4^k ≤ r :=
      (Nat.lt_digits_length_iff (by decide : 1 < 4) r).mp (by omega)
    have h2 := (Nat.digits_length_le_iff (by decide : 1 < 4) r).mp hn.le
    rw [pow_succ, mul_comm] at h2
    rw [digit, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 4^k)).mpr h2)]
    exact Nat.div_pos h1 (by positivity)
  have eq : digit r k = digit r 0 := by simpa using reflected pr hn 0 (Nat.zero_le k)
  have first : digit r 0 = 1 := by
    have ht : digit r 0 ^ 3 ≤ coeff k (digit r) 0 := by
      have hmem : (0,0,0) ∈ box k := mem_box.mpr (by omega)
      simpa [coeff, idx, weight, pow_succ] using
        (single_le_sum (f:=fun u => if idx u = 0 then weight (digit r) u else 0)
          (fun _ _ => Nat.zero_le _) hmem)
    have u := bound 0 (by omega)
    by_contra h
    have v := Nat.pow_le_pow_left (by omega : 2 ≤ digit r 0) 3
    omega
  have zero (i : ℕ) (a : 0 < i) (b : i < k) : digit r i = 0 :=
    middle hk (by omega) last (bound k (by omega)) a b (reflected pr hn i b.le)
  have goal := (readings pr hn).1
  unfold low at goal
  rw [sum_range_succ, sum_eq_single_of_mem 0 (mem_range.mpr hk), eq, first] at goal
  · refine ⟨k-1, ?_⟩
    rw [Nat.sub_add_cancel hk]
    simpa [add_comm] using goal.symm
  · intro i hi hz
    rw [zero i (Nat.pos_of_ne_zero hz) (mem_range.mp hi), mul_zero]

end TwoReadings

theorem OMA.solution : OMA.R_oeis_a263613_R1_H2_R1.H1 := TwoReadings.classification
