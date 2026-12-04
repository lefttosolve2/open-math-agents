-- Port: the mod 29 Kronecker evaluation from proofs/RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H1.lean, extended to 125000
import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

open Finset PowerSeries

namespace TauPackB

private def q1 : ℕ := 2^360
private def q2 (j : ℕ) : ℤ := (j : ℤ) - 288
private def weight (i : ℤ) : ℕ := if i % 2 = 0 then 1 else 28

private noncomputable def q3 : Polynomial ℕ :=
  ∑ j ∈ range 577, Polynomial.monomial (pentagonal (q2 j)) (weight (q2 j))

private def q4 (n : ℕ) : ℕ :=
  (List.range n).foldl (fun acc j =>
    acc + (weight (q2 j) <<< (360 * pentagonal (q2 j)))) 0

private def q5 : ℕ := q4 577

private theorem q6 (n : ℕ) :
    q4 n = ∑ j ∈ range n, weight (q2 j) * q1 ^ pentagonal (q2 j) := by
  induction n with
  | zero => simp [q4]
  | succ n ih =>
    rw [show q4 (n+1) = q4 n + (weight (q2 n) <<< (360 * pentagonal (q2 n))) by
      simp only [q4, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil],
      sum_range_succ, ih, Nat.shiftLeft_eq, q1, ← pow_mul]

private theorem q7 : q5 = q3.eval q1 := by
  rw [q5, q6, q3, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]

private theorem q8 {i : ℤ} {n : ℕ} (h : pentagonal i = n) (hn : n < 125000) :
    -288 ≤ i ∧ i ≤ 288 := by
  have hp := two_mul_natCast_pentagonal i
  rw [h] at hp
  have hn' : (n : ℤ) < 125000 := by exact_mod_cast hn
  constructor
  · by_contra! hi
    nlinarith [mul_nonneg (show 0 ≤ -i-288 by omega) (show 0 ≤ -i by omega)]
  · by_contra! hi
    nlinarith [mul_nonneg (show 0 ≤ i-288 by omega) (show 0 ≤ i by omega)]

private theorem q9 (i : ℤ) : (weight i : ZMod 29) = (i.negOnePow : ZMod 29) := by
  unfold weight
  split
  · rw [Int.negOnePow_even _ (Int.even_iff.mpr (by assumption))]
    norm_num
  · have hi : Odd i := Int.odd_iff.mpr (by omega)
    rw [Int.negOnePow_odd _ hi]
    decide

private noncomputable def q10 : (ZMod 29)⟦X⟧ :=
  (q3.map (Nat.castRingHom (ZMod 29)) : Polynomial (ZMod 29))

private theorem q11 (n : ℕ) (hn : n < 125000) :
    coeff n q10 = coeff n (pentagonalSeries (ZMod 29)) := by
  rw [q10, Polynomial.coeff_coe, Polynomial.coeff_map, q3, Polynomial.finsetSum_coeff]
  push_cast
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨i, hi⟩ := h
    obtain ⟨hl, hu⟩ := q8 hi hn
    let j := (i+288).toNat
    have hj : q2 j = i := by unfold j q2; omega
    have hjm : j ∈ range 577 := by rw [mem_range]; unfold j; omega
    rw [← hi, coeff_pentagonalSeries_pentagonal]
    rw [Finset.sum_eq_single j]
    · simp [hj, q9]
    · intro k _ hkj
      have hk : q2 k ≠ i := by
        intro he
        apply hkj
        unfold q2 at he hj
        omega
      simp [Polynomial.coeff_monomial, pentagonal_inj, hk]
    · exact fun hn => (hn hjm).elim
  · rw [coeff_pentagonalSeries_eq_zero _ h]
    apply Finset.sum_eq_zero
    intro j _
    have hj : pentagonal (q2 j) ≠ n := fun e => h ⟨_,e⟩
    simp [Polynomial.coeff_monomial, hj]

private theorem q12 (n : ℕ) (hn : n < 125000) :
    ((q3^24).coeff n : ZMod 29) = coeff n (pentagonalSeries (ZMod 29) ^ 24) := by
  have ht : trunc 125000 q10 = trunc 125000 (pentagonalSeries (ZMod 29)) := by
    ext i
    rw [coeff_trunc, coeff_trunc]
    split
    · exact q11 i (by assumption)
    · rfl
  have ht' : trunc 125000 (q10 ^ 24) = trunc 125000 (pentagonalSeries (ZMod 29) ^ 24) := by
    rw [← trunc_trunc_pow q10 125000 24, ht, trunc_trunc_pow]
  have hc := congrArg (fun P : Polynomial (ZMod 29) => P.coeff n) ht'
  simp only [coeff_trunc, hn, if_true] at hc
  rw [← hc]
  rw [q10, ← Polynomial.coe_pow, ← Polynomial.map_pow, Polynomial.coeff_coe,
    Polynomial.coeff_map]
  rfl

private theorem q13 (P : Polynomial ℕ) (b : ℕ) (hb : 0 < b) (i : ℕ)
    (h : ∀ j, P.coeff j < b) : P.eval b / b^i % b = P.coeff i := by
  induction i generalizing P with
  | zero =>
    rw [pow_zero, Nat.div_one]
    have he := congrArg (Polynomial.eval b) (Polynomial.X_mul_divX_add P)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at he
    rw [← he, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (h 0)]
  | succ i ih =>
    have he := congrArg (Polynomial.eval b) (Polynomial.X_mul_divX_add P)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at he
    have hd : P.eval b / b = P.divX.eval b := by
      rw [← he, Nat.mul_add_div hb, Nat.div_eq_of_lt (h 0), add_zero]
    rw [show b^(i+1) = b * b^i by rw [pow_succ, Nat.mul_comm],
      ← Nat.div_div_eq_div_mul, hd, ih, Polynomial.coeff_divX]
    intro j
    rw [Polynomial.coeff_divX]
    exact h _

private theorem q14 (i : ℕ) : (q3^24).coeff i < q1 := by
  let P := q3^24
  have h1 : P.coeff i ≤ P.eval 1 := by
    let N := max i P.natDegree + 1
    rw [Polynomial.eval_eq_sum_range' (n := N) (by dsimp [N]; omega) 1]
    simp only [one_pow, mul_one]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (mem_range.mpr (by dsimp [N]; omega))
  have hP : q3.eval 1 ≤ 577*28 := by
    rw [q3, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial, one_pow, mul_one]
    calc
      _ ≤ ∑ j ∈ range 577, (28 : ℕ) := Finset.sum_le_sum (by
        intro j _
        unfold weight
        split <;> decide)
      _ = _ := by simp
  have hb : (577*28 : ℕ)^24 < q1 := by
    calc
      _ < (2^15)^24 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = q1 := by rw [← pow_mul]; rfl
  have htop : P.eval 1 ≤ (577*28)^24 := by
    simpa only [P, Polynomial.eval_pow] using Nat.pow_le_pow_left hP 24
  exact h1.trans_lt (htop.trans_lt hb)




private def q15 {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | v+1 => f (v+1)

private theorem q16 {α : Type} (n : ℕ) (f : ℕ → α) : q15 n f = f n := by
  cases n <;> rfl

private def q17 (m x : ℕ) : ℕ := x &&& ((1 <<< (360*m))-1)

private theorem q18 (m x : ℕ) : q17 m x = x % q1^m := by
  rw [q17, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, q1, ← pow_mul]

private theorem q19 (m x y : ℕ) :
    q17 m (q17 m x * q17 m y) = q17 m (x*y) := by
  simp only [q18]
  exact (Nat.mul_mod x y _).symm

private def q20 (m x : ℕ) : ℕ := q17 m (x*x)

private theorem q21 (m x : ℕ) : q20 m (q17 m x) = q17 m (x*x) :=
  q19 m x x

private def q22 (m v : ℕ) : ℕ :=
  q15 (q17 m v) fun u =>
  q15 (q20 m u) fun a =>
  q15 (q20 m a) fun b =>
  q15 (q20 m b) fun c =>
  q15 (q20 m c) fun d =>
  q17 m (c*d)

private theorem q23 (m v : ℕ) : q22 m v = q17 m (v^24) := by
  simp only [q22, q16, q21, q19]
  congr 1
  ring

private def q24 (m : ℕ) : ℕ := q22 m q5

private theorem q25 (m : ℕ) : q24 m = q17 m (q5^24) :=
  q23 m q5

private def digit (v n : ℕ) : ℕ := ((v >>> (360*n)) &&& ((1 <<< 360)-1)) % 29

private theorem q26 (v n : ℕ) : digit v n = (v / q1^n % q1) % 29 := by
  rw [digit, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
    q1, ← pow_mul]

private theorem q27 (v m n : ℕ) (h : n < m) : digit (q17 m v) n = digit v n := by
  rw [q26, q26, q18]
  have he : m = n+(m-n) := by omega
  rw [he, pow_add, Nat.mod_mul_right_div_self]
  have he' : m-n = 1+(m-n-1) := by omega
  rw [he', pow_add, pow_one, Nat.mod_mul_right_mod]

private theorem q28 (m n : ℕ) (h : n < m) :
    digit (q24 m) n = (q3^24).coeff n % 29 := by
  rw [q25, q27 _ _ _ h, q26, q7, ← Polynomial.eval_pow,
    q13 _ _ (by unfold q1; positivity) _ q14]

private theorem q29 : map (Int.castRingHom (ZMod 29)) (pentagonalSeries ℤ) =
    pentagonalSeries (ZMod 29) := by
  ext n
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    simp [coeff_map]
  · simp [coeff_map, coeff_pentagonalSeries_eq_zero _ hn]

private theorem q30 (n : ℕ) (hn : n < 125000) :
    (RamanujanTau.τ (n+1) : ZMod 29) = ((q3^24).coeff n : ZMod 29) := by
  change (Int.castRingHom (ZMod 29)) (coeff (n+1) RamanujanTau.Δ) = _
  rw [← coeff_map, OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1.euler_product,
    map_mul, map_X, map_pow, q29, coeff_succ_X_mul, q12 _ hn]

private def q31 : List ℕ :=
  [70481,92593,96739,105031,120233]

private def q32 (j : ℕ) : ℕ :=
  ([2,0,2,3,2,5,2,0,2,3,2,0,2,17,2,3,2,0,2,13,2,3,2,7,2,5,2,3,2,19,2,0,2,3,2,5,2,7,2,3,2,0,2,0,2,3,2,17,2,0,2,3,2,0,2,5,2,3,2,11,2,0,2,3,2,5,2,19,2,3,2,13,2,0,2,3,2,0,2,7,2,3,2,0,2,5,2,3,2,0,2,151,2,3,2,5,2,13,2,3,2,0,2,11,2,3,2,7,2,29,2,3,2,37,2,5,2,3,2,283,2,7,2,3,2,5,2,241,2,3,2,197,2,0,2,3,2,167,2,0,2,3,2,19,2,5,2,3,2,7,2,0,2,3,2,5,2,43,2,3,2,23,2,7,2,3,2,29,2,11,2,3,2,0,2,5,2,3,2,61,2]: List ℕ)[j]?.getD 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem q33 : ∀ j : Fin 181,
    let p := 691*j.val+690
    let d := q32 j.val
    62189 < p → p ≤ 125000 → p ∈ q31 ∨ (2 ≤ d ∧ d < p ∧ d ∣ p) := by
  decide +kernel

private def q34 : Bool :=
  q15 (q24 125000) (fun v => q31.all (fun p => digit v (p-1) != 0))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem q35 : q34 = true := by
  decide +kernel

private theorem q36 (p : ℕ) (hp : p ∈ q31) :
    digit (q24 125000) (p-1) ≠ 0 := by
  have ha := q35
  rw [q34, q16] at ha
  simpa only [ne_eq, bne_iff_ne] using (List.all_eq_true.mp ha) p hp

end TauPackB

open TauPackB in
theorem OMA.solution : OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1.H1 := by
  intro p hp hlo hhi hmod _
  have hj : p / 691 < 181 := by omega
  have he : 691*(p/691)+690 = p := by omega
  have hm : p ∈ q31 := by
    have h := q33 ⟨p/691,hj⟩
    dsimp only at h
    rw [he] at h
    rcases h hlo hhi with hm | ⟨hd, hlt, hdvd⟩
    · exact hm
    · exact (Nat.not_prime_of_dvd_of_lt hdvd hd hlt hp).elim
  have hr := q36 p hm
  have hlt : p-1 < 125000 := by omega
  rw [q28 _ _ hlt] at hr
  intro hz
  have hc := q30 (p-1) hlt
  rw [show p-1+1 = p by omega, hz, Int.cast_zero] at hc
  exact hr (Nat.dvd_iff_mod_eq_zero.mp
    ((ZMod.natCast_eq_zero_iff _ _).mp hc.symm))
