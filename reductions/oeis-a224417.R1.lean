import OMAStatements.S_oeis_a224417

/-!
The Bell coefficients are verified from their recurrence. The finite-field
checker, adapted from the A220072 reduction, excludes irreducible factors
of degrees at most half the polynomial degree by modular exponentiation
and pseudo-division.
-/

namespace OMA.R_oeis_a224417_R1

open Polynomial

private def coeffTable : List ℕ :=
  [1, 1, 2, 5, 15, 52,
   203, 877, 4140, 21147, 115975, 678570,
   4213597, 27644437, 190899322, 1382958545, 10480142147]

private def tab (i : ℕ) : ℕ := coeffTable[i]?.getD 0

private theorem tab_succ (n : ℕ) (hn : n < 16) :
    tab (n + 1) = ∑ i ≤ n, n.choose i * tab (n - i) := by
  interval_cases n <;> decide +kernel

private theorem table_eq (k : ℕ) (hk : k ≤ 16) : Nat.bell k = tab k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [tab, coeffTable]
    | succ k =>
      rw [Nat.bell_succ, tab_succ k (by omega)]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih (k - i) (by omega) (by omega)]

private noncomputable def bellPoly (p n : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ Finset.range (n + 1), C (Nat.bell k : ZMod p) * X ^ (n - k)

private theorem bell_degree (p n : ℕ) [NeZero p] [Fact p.Prime] :
    (bellPoly p n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold bellPoly
    exact natDegree_sum_le_of_forall_le _ _
      fun k _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · unfold bellPoly
    rw [finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro k hk hne
      have hlt := Finset.mem_range.mp hk
      have hnot : n - k ≠ n := by omega
      simp [Ne.symm hnot]
    · simp

-- These coefficients are in ascending degree order. The list operations are
-- computed in ℕ and interpreted in (ZMod p)[X] by the soundness lemmas.
private abbrev Coeffs := List ℕ

private noncomputable def poly (p : ℕ) : Coeffs → (ZMod p)[X]
  | [] => 0
  | a :: as => C (a : ZMod p) + X * poly p as

private def add (p : ℕ) : Coeffs → Coeffs → Coeffs
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) % p :: add p as bs

private def scale (p a : ℕ) (bs : Coeffs) : Coeffs := bs.map fun b => a * b % p

private def mul (p : ℕ) : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a :: as, bs => add p (scale p a bs) (0 :: mul p as bs)

private theorem poly_add (p : ℕ) (as bs : Coeffs) :
    poly p (add p as bs) = poly p as + poly p bs := by
  induction as generalizing bs with
  | nil => simp [add, poly]
  | cons a as ih =>
    cases bs with
    | nil => simp [add, poly]
    | cons b bs => simp only [add, poly, ZMod.natCast_mod, Nat.cast_add, map_add, ih]; ring

private theorem poly_scale (p a : ℕ) (bs : Coeffs) :
    poly p (scale p a bs) = C (a : ZMod p) * poly p bs := by
  induction bs with
  | nil => simp [scale, poly]
  | cons b bs ih =>
    simp only [scale, List.map_cons, poly, ZMod.natCast_mod, Nat.cast_mul, map_mul]
    rw [show poly p (List.map (fun b => a * b % p) bs) = _ from ih]
    ring

private theorem poly_mul (p : ℕ) (as bs : Coeffs) :
    poly p (mul p as bs) = poly p as * poly p bs := by
  induction as with
  | nil => simp [mul, poly]
  | cons a as ih => simp only [mul, poly_add, poly_scale, poly, Nat.cast_zero, map_zero, ih]; ring

private theorem poly_shift (p k : ℕ) (as : Coeffs) :
    poly p (List.replicate k 0 ++ as) = X ^ k * poly p as := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, poly, ih, pow_succ', mul_assoc]

private def trim : Coeffs → Coeffs
  | [] => []
  | a :: as =>
    let bs := trim as
    if a = 0 ∧ bs = [] then [] else a :: bs

private theorem poly_trim (p : ℕ) (as : Coeffs) : poly p (trim as) = poly p as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [trim]
    split_ifs with h
    · obtain ⟨rfl, hs⟩ := h
      rw [hs] at ih
      simp [poly, ← ih]
    · rw [poly, poly, ih]

-- Pseudo-division preserves common divisors. With a monic divisor it also
-- preserves the dividend's class modulo that polynomial.
private def reduceStep (p : ℕ) (f r : Coeffs) : Coeffs :=
  add p (scale p (f.getLastD 0) r)
    (List.replicate (r.length - f.length) 0 ++ scale p (p - r.getLastD 0) f)

private def reduce (p : ℕ) (f : Coeffs) : ℕ → Coeffs → Coeffs
  | 0, r => trim r
  | j + 1, r =>
    let s := trim r
    if s.length < f.length ∨ f.isEmpty = true then s
    else reduce p f j (reduceStep p f s)

private theorem reduce_dvd {p : ℕ} {d : (ZMod p)[X]} (f r : Coeffs) (j : ℕ)
    (hf : d ∣ poly p f) (hr : d ∣ poly p r) : d ∣ poly p (reduce p f j r) := by
  induction j generalizing r with
  | zero => simpa only [reduce, poly_trim] using hr
  | succ j ih =>
    rw [reduce]
    split_ifs
    · simpa only [poly_trim] using hr
    · apply ih
      rw [reduceStep, poly_add, poly_scale, poly_shift, poly_scale, poly_trim]
      exact dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hf _) _)

private theorem mk_reduce {p : ℕ} (f r : Coeffs) (j : ℕ) (hf : f.getLastD 0 = 1) :
    AdjoinRoot.mk (poly p f) (poly p (reduce p f j r)) = AdjoinRoot.mk (poly p f) (poly p r) := by
  induction j generalizing r with
  | zero => simp only [reduce, poly_trim]
  | succ j ih =>
    rw [reduce]
    split_ifs
    · rw [poly_trim]
    · rw [ih, reduceStep, poly_add, poly_scale, poly_shift, poly_scale, poly_trim, hf]
      simp

private def powRem (p : ℕ) (f a : Coeffs) : ℕ → ℕ → Coeffs
  | 0, _ => [1]
  | j + 1, e =>
    if e = 0 then [1] else
      let r := powRem p f a j (e / 2)
      let s := if e % 2 = 0 then mul p r r else mul p (mul p r r) a
      reduce p f s.length s

private theorem poly_one (p : ℕ) : poly p [1] = 1 := by simp [poly]
private theorem poly_X (p : ℕ) : poly p [0, 1] = X := by simp [poly]

private theorem mk_powRem (p : ℕ) (f a : Coeffs) (hf : f.getLastD 0 = 1)
    (j e : ℕ) (he : e < 2 ^ j) :
    AdjoinRoot.mk (poly p f) (poly p (powRem p f a j e)) = AdjoinRoot.mk (poly p f) (poly p a) ^ e := by
  induction j generalizing e with
  | zero =>
    have hz : e = 0 := by simpa using he
    simp [powRem, hz, poly_one]
  | succ j ih =>
    rw [pow_succ] at he
    have hhalf : e / 2 < 2 ^ j := by omega
    by_cases hz : e = 0
    · simp [powRem, hz, poly_one]
    rw [powRem, if_neg hz]
    split_ifs with h
    · rw [mk_reduce _ _ _ hf, poly_mul, map_mul, ih _ hhalf, ← pow_add]
      congr 1
      omega
    · rw [mk_reduce _ _ _ hf, poly_mul, poly_mul, map_mul, map_mul, ih _ hhalf, ← pow_add, ← pow_succ]
      congr 1
      omega

private def frob (p : ℕ) (f : Coeffs) : ℕ → Coeffs
  | 0 => [0, 1]
  | k + 1 => powRem p f (frob p f k) 10 p

private theorem mk_frob (p : ℕ) (f : Coeffs) (hf : f.getLastD 0 = 1) (hp : p < 1024) (k : ℕ) :
    AdjoinRoot.mk (poly p f) (poly p (frob p f k)) = AdjoinRoot.mk (poly p f) (X ^ (p ^ k)) := by
  induction k with
  | zero => simp [frob, poly_X]
  | succ k ih => rw [frob, mk_powRem p f _ hf 10 p hp, ih, map_pow, map_pow, ← pow_mul, pow_succ]

private def eliminate (p : ℕ) : ℕ → Coeffs → Coeffs → Coeffs
  | 0, a, _ => a
  | j + 1, a, b =>
    let s := trim b
    if s.isEmpty then a else eliminate p j s (reduce p s a.length a)

private theorem eliminate_dvd {p : ℕ} {d : (ZMod p)[X]} (j : ℕ) (a b : Coeffs)
    (ha : d ∣ poly p a) (hb : d ∣ poly p b) : d ∣ poly p (eliminate p j a b) := by
  induction j generalizing a b with
  | zero => exact ha
  | succ j ih =>
    rw [eliminate]
    split_ifs
    · exact ha
    · have hs : d ∣ poly p (trim b) := by rwa [poly_trim]
      exact ih _ _ hs (reduce_dvd _ _ _ hs ha)

private def constantUnit (p : ℕ) : Coeffs → Bool
  | [a] => a % p != 0
  | _ => false

private theorem constantUnit_sound {p : ℕ} [Fact p.Prime] (a : Coeffs)
    (ha : constantUnit p a = true) : IsUnit (poly p a) := by
  rcases a with _ | ⟨a, _ | ⟨b, bs⟩⟩
  · contradiction
  · have h : a % p ≠ 0 := by simpa [constantUnit] using ha
    have hne : (a : ZMod p) ≠ 0 := by
      intro he
      have hv := congrArg ZMod.val he
      exact h (by simpa only [ZMod.val_natCast, ZMod.val_zero] using hv)
    simpa [poly] using (isUnit_C.mpr (Ne.isUnit hne) : IsUnit (C (a : ZMod p)))
  · contradiction

-- An irreducible divisor of degree k divides X^(p^k) - X. A constant unit
-- at the end of the elimination rules out such a common divisor.
private def check (p : ℕ) (f : Coeffs) (k : ℕ) : Bool :=
  constantUnit p (eliminate p (f.length + 1) f (add p (frob p f k) [0, p - 1]))

private theorem irred_of_checks {p : ℕ} [Fact p.Prime] (f : Coeffs)
    (hm : f.getLastD 0 = 1) (hp : p < 1024) (hd : 0 < (poly p f).natDegree)
    (hc : ∀ k : Fin ((poly p f).natDegree / 2), check p f (k.val + 1) = true) :
    Irreducible (poly p f) := by
  have hf : poly p f ≠ 0 := by intro h; simp [h] at hd
  have hunit : ¬ IsUnit (poly p f) := fun h => (Nat.ne_of_gt hd) (natDegree_eq_zero_of_isUnit h)
  apply (irreducible_iff_lt_natDegree_lt hf hunit).mpr
  intro q hq hdeg hqf
  obtain ⟨hqlo, hqhi⟩ := Finset.mem_Ioc.mp hdeg
  have hqunit : ¬ IsUnit q := fun h => (Nat.ne_of_gt hqlo) (natDegree_eq_zero_of_isUnit h)
  obtain ⟨d, hir, hdq⟩ := WfDvdMonoid.exists_irreducible_factor hqunit hq.ne_zero
  have hdf := hdq.trans hqf
  have hdlo := hir.natDegree_pos
  have hdhi := (natDegree_le_of_dvd hdq hq.ne_zero).trans hqhi
  have hdiv : d ∣ (X ^ (p ^ d.natDegree) - X) := by
    simpa only [Nat.card_zmod] using
      (hir.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d.natDegree)).mp (dvd_refl _)
  have hr : poly p f ∣ poly p (frob p f d.natDegree) - X ^ (p ^ d.natDegree) :=
    AdjoinRoot.mk_eq_mk.mp (mk_frob p f hm hp _)
  have hminus : poly p [0, p - 1] = -X := by
    rw [poly, poly, poly, Nat.cast_sub (Fact.out : p.Prime).one_lt.le]
    simp
  have hdr : d ∣ poly p (add p (frob p f d.natDegree) [0, p - 1]) := by
    rw [poly_add, hminus, ← sub_eq_add_neg, ← sub_add_sub_cancel _ (X ^ (p ^ d.natDegree)) X]
    exact dvd_add (hdf.trans hr) hdiv
  have hchecked : check p f d.natDegree = true := by
    have he : d.natDegree - 1 + 1 = d.natDegree := by omega
    simpa only [he] using hc ⟨d.natDegree - 1, by omega⟩
  exact hir.not_isUnit (isUnit_of_dvd_unit (eliminate_dvd _ _ _ hdf hdr) (constantUnit_sound _ hchecked))

private def witness (n : ℕ) : ℕ :=
  ([0, 2, 3, 2, 11, 3, 2, 193, 113, 2, 29, 71, 167, 19, 3, 7, 13] : List ℕ)[n]?.getD 0

private def coefficients (n : ℕ) : Coeffs := (coeffTable.take (n + 1)).reverse

private theorem coefficients_eval (p n : ℕ) (hn : n ≤ 16) :
    poly p (coefficients n) = bellPoly p n := by
  unfold bellPoly
  rw [show (∑ k ∈ Finset.range (n + 1), C (Nat.bell k : ZMod p) * X ^ (n - k)) =
      ∑ k ∈ Finset.range (n + 1), C (tab k : ZMod p) * X ^ (n - k) by
        apply Finset.sum_congr rfl
        intro k hk
        rw [table_eq k (by have := Finset.mem_range.mp hk; omega)]]
  interval_cases n <;>
    simp [coefficients, coeffTable, poly, tab, Finset.sum_range_succ, C_ofNat] <;> ring

private def checkChain (p : ℕ) (f : Coeffs) : ℕ → Coeffs → Bool
  | 0, _ => true
  | j + 1, r =>
    let s := powRem p f r 10 p
    constantUnit p (eliminate p (f.length + 1) f (add p s [0, p - 1])) && checkChain p f j s

private theorem chain_sound (p : ℕ) (f : Coeffs) (j k : ℕ)
    (h : checkChain p f j (frob p f k) = true) :
    ∀ i < j, check p f (k + i + 1) = true := by
  induction j generalizing k with
  | zero => omega
  | succ j ih =>
    obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    cases i with
    | zero => simpa only [Nat.add_zero] using (show check p f (k + 1) = true from hs)
    | succ i =>
      rw [show k + (i + 1) + 1 = (k + 1) + i + 1 by omega]
      exact ih (k + 1) ht i (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked1 : checkChain (witness 1) (coefficients 1) (1 / 2) [0, 1] = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked2 : checkChain (witness 2) (coefficients 2) (2 / 2) [0, 1] = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked3 : checkChain (witness 3) (coefficients 3) (3 / 2) [0, 1] = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked4 : checkChain (witness 4) (coefficients 4) (4 / 2) [0, 1] = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked5 : checkChain (witness 5) (coefficients 5) (5 / 2) [0, 1] = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked6 : checkChain (witness 6) (coefficients 6) (6 / 2) [0, 1] = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked7 : checkChain (witness 7) (coefficients 7) (7 / 2) [0, 1] = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked8 : checkChain (witness 8) (coefficients 8) (8 / 2) [0, 1] = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked9 : checkChain (witness 9) (coefficients 9) (9 / 2) [0, 1] = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked10 : checkChain (witness 10) (coefficients 10) (10 / 2) [0, 1] = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked11 : checkChain (witness 11) (coefficients 11) (11 / 2) [0, 1] = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked12 : checkChain (witness 12) (coefficients 12) (12 / 2) [0, 1] = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked13 : checkChain (witness 13) (coefficients 13) (13 / 2) [0, 1] = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked14 : checkChain (witness 14) (coefficients 14) (14 / 2) [0, 1] = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked15 : checkChain (witness 15) (coefficients 15) (15 / 2) [0, 1] = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked16 : checkChain (witness 16) (coefficients 16) (16 / 2) [0, 1] = true := by
  decide +kernel


private theorem checked (n : ℕ) (hn : 0 < n) (hu : n ≤ 16) :
    checkChain (witness n) (coefficients n) (n / 2) [0, 1] = true := by
  interval_cases n
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16

private def HasWitness (n : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q + 1 < 4 * n ^ 2 ∧ Irreducible (bellPoly q n)

set_option maxRecDepth 12000 in
private theorem finite_witness (n : ℕ) (hn : 0 < n) (hu : n ≤ 16) : HasWitness n := by
  have hp : (witness n).Prime := by interval_cases n <;> decide +kernel
  let _ : Fact (witness n).Prime := ⟨hp⟩
  have hb : witness n + 1 < 4 * n ^ 2 := by interval_cases n <;> decide
  have h1024 : witness n < 1024 := by interval_cases n <;> decide
  have hm : (coefficients n).getLastD 0 = 1 := by interval_cases n <;> decide
  have he := coefficients_eval (witness n) n hu
  have hd : (poly (witness n) (coefficients n)).natDegree = n := by rw [he, bell_degree]
  refine ⟨witness n, hp, hb, ?_⟩
  rw [← he]
  apply irred_of_checks _ hm h1024 (hd.symm ▸ hn)
  rw [hd]
  intro k
  simpa only [zero_add] using chain_sound (witness n) (coefficients n) (n / 2) 0
    (checked n hn hu) k.val k.isLt

/-- Larger even degrees. -/
def H1 : Prop := ∀ n : ℕ, 16 < n → n % 2 = 0 → HasWitness n

/-- Larger odd degrees. -/
def H2 : Prop := ∀ n : ℕ, 16 < n → n % 2 = 1 → HasWitness n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224417.main := by
  intro h₁ h₂ n hn
  by_cases hs : n ≤ 16
  · exact finite_witness n hn hs
  · by_cases he : n % 2 = 0
    · exact h₁ n (by omega) he
    · exact h₂ n (by omega) (by omega)

end OMA.R_oeis_a224417_R1
