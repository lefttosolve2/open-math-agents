import OMAReductions.R_oeis_a191355_R1_H1_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Palindrome
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


namespace PalindromicCoefficients

open scoped Polynomial

private theorem ofDigits_ends (b x : ℕ) (l : List ℕ) :
    Nat.ofDigits b (x :: (l ++ [x])) = x + b * Nat.ofDigits b l + b ^ (l.length + 1) * x := by
  change Nat.ofDigits b ((x :: l) ++ [x]) = _
  rw [Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_singleton, List.length_cons]

/-- A palindromic coefficient list and its normalized digits cannot differ when
they have the same length and the normalized digits are also palindromic. -/
theorem eq_of_equal_value {b : ℕ} (hb : 1 < b) {raw normalized : List ℕ}
    (hr : raw.Palindrome) (hd : normalized.Palindrome)
    (hlen : raw.length = normalized.length) (hsmall : ∀ d ∈ normalized, d < b)
    (hval : Nat.ofDigits b raw = Nat.ofDigits b normalized) : raw = normalized := by
  induction hr generalizing normalized with
  | nil => exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  | singleton x =>
    cases hd with
    | nil => simp at hlen
    | singleton y => simpa only [Nat.ofDigits_singleton, List.cons.injEq, and_true] using hval
    | cons_concat y hdy => simp at hlen
  | @cons_concat x xs hr ih =>
    cases hd with
    | nil => simp at hlen
    | singleton y => simp at hlen
    | @cons_concat y ys hd =>
      have hmiddle_len : xs.length = ys.length := by simpa using hlen
      have hy : y < b := hsmall y (by simp)
      have htop : b ^ (xs.length + 1) * x ≤ Nat.ofDigits b (x :: (xs ++ [x])) := by
        rw [ofDigits_ends]
        omega
      have hmaximum : Nat.ofDigits b (x :: (xs ++ [x])) < b ^ (xs.length + 1) * b := by
        rw [hval]
        have h := Nat.ofDigits_lt_base_pow_length hb hsmall
        rw [← hlen] at h
        simpa [List.length_append, Nat.add_assoc, pow_succ] using h
      have hx : x < b := by
        by_contra! h
        have := Nat.mul_le_mul_left (b ^ (xs.length + 1)) h
        omega
      have hex : x = y := by
        have hm := congrArg (· % b) hval
        simpa [Nat.ofDigits_mod_eq_head!, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using hm
      subst y
      rw [ofDigits_ends, ofDigits_ends, hmiddle_len] at hval
      have hmiddle : Nat.ofDigits b xs = Nat.ofDigits b ys :=
        Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel (Nat.add_right_cancel hval))
      have heq := ih hd hmiddle_len (fun d hd => hsmall d (by simp [hd])) hmiddle
      rw [heq]

open Polynomial

/-- Read a list, least significant digit first, as a polynomial of coefficients. -/
noncomputable def ofList (l : List ℕ) : ℕ[X] := Polynomial.ofFn l.length fun i => l[i.1]'i.isLt

/-- The `natDegree + 1` coefficients, ordered from constant to leading. -/
def coefficientList (p : ℕ[X]) : List ℕ := List.ofFn fun i : Fin (p.natDegree + 1) => p.coeff i

private theorem ofDigits_ofFn (b : ℕ) {n : ℕ} (f : Fin n → ℕ) :
    Nat.ofDigits b (List.ofFn f) = ∑ i : Fin n, f i * b ^ (i : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl

theorem eval_ofList (b : ℕ) (l : List ℕ) : (ofList l).eval b = Nat.ofDigits b l := by
  have h := ofDigits_ofFn b (fun i : Fin l.length => l[i.1]'i.isLt)
  rw [List.ofFn_getElem] at h
  rw [ofList, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
  simpa only [Polynomial.eval_monomial] using h.symm

theorem ofDigits_coefficientList (b : ℕ) (p : ℕ[X]) :
    Nat.ofDigits b (coefficientList p) = p.eval b := by
  have hpoly : p = ∑ i : Fin (p.natDegree + 1), monomial i (p.coeff i) := calc
    p = Polynomial.ofFn (p.natDegree + 1) (Polynomial.toFn (p.natDegree + 1) p) :=
      (Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_self _)).symm
    _ = _ := by simp [Polynomial.ofFn_eq_sum_monomial, Polynomial.toFn]
  have h := congrArg (Polynomial.eval b) hpoly
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial] at h
  exact (ofDigits_ofFn b _).trans h.symm

theorem palindrome_coefficientList {p : ℕ[X]} (hp : p.reverse = p) :
    (coefficientList p).Palindrome := by
  apply List.Palindrome.of_reverse_eq
  apply List.ext_getElem List.length_reverse
  intro i hi h'i
  rw [List.getElem_reverse]
  simp only [coefficientList, List.length_ofFn, List.getElem_ofFn, Nat.add_sub_cancel]
  have hle : i ≤ p.natDegree := by
    have h : i < p.natDegree+1 := by simpa [coefficientList] using h'i
    omega
  have h := congrArg (fun q : ℕ[X] => q.coeff i) hp
  simpa [Polynomial.coeff_reverse, revAt_le hle] using h

/-- For a self-reciprocal polynomial, a palindromic value with the expected
number of digits implies that all the coefficients were already digits. -/
theorem coeff_lt_of_palindromic_eval {b : ℕ} {p : ℕ[X]} (hb : 1 < b) (hrev : p.reverse = p)
    (hpal : (Nat.digits b (p.eval b)).Palindrome)
    (hlen : (Nat.digits b (p.eval b)).length = p.natDegree + 1)
    {i : ℕ} (hi : i ≤ p.natDegree) : p.coeff i < b := by
  have heq := eq_of_equal_value hb (palindrome_coefficientList hrev) hpal
    (by simpa [coefficientList] using hlen.symm) (fun d hd => Nat.digits_lt_base hb hd)
    ((ofDigits_coefficientList b p).trans (Nat.ofDigits_digits _ _).symm)
  have hm : p.coeff i ∈ coefficientList p := List.mem_ofFn.mpr ⟨⟨i, by omega⟩, rfl⟩
  rw [heq] at hm
  exact Nat.digits_lt_base hb hm

theorem coeff_ofList {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    (ofList l).coeff i = l[i] := Polynomial.ofFn_coeff_eq_val_of_lt _ hi

theorem degree_ofList {l : List ℕ} (hne : l ≠ []) (hlast : l.getLast hne ≠ 0) :
    (ofList l).natDegree = l.length - 1 := by
  have hpos : 1 ≤ l.length := List.length_pos_iff.mpr hne
  have hlt : (ofList l).natDegree < l.length := Polynomial.ofFn_natDegree_lt hpos _
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (show (ofList l).natDegree ≤ l.length - 1 by omega)
  rw [coeff_ofList (by omega)]
  simpa only [List.getLast_eq_getElem hne] using hlast

theorem reverse_ofList {l : List ℕ} (hpal : l.Palindrome) (hne : l ≠ [])
    (hlast : l.getLast hne ≠ 0) : (ofList l).reverse = ofList l := by
  ext i
  rw [Polynomial.coeff_reverse, degree_ofList hne hlast]
  by_cases hi : i < l.length
  · have him : l.length - 1 - i < l.length := by omega
    rw [revAt_le (by omega), coeff_ofList him, coeff_ofList hi]
    have hop := congrArg (fun s : List ℕ => s[i]?) hpal.reverse_eq
    rw [List.getElem?_reverse hi, List.getElem?_eq_getElem him, List.getElem?_eq_getElem hi] at hop
    exact Option.some.inj hop
  · have hpos : 0 < l.length := List.length_pos_iff.mpr hne
    rw [revAt_eq_self_of_lt (by omega)]

/-- In the non-overflow regime, the raw coefficients of the cubed digit
polynomial of a palindromic cube root must all be single digits. -/
theorem cube_coeff_lt {b k : ℕ} (hb : 1 < b) (hk : k ≠ 0)
    (hpal : (Nat.digits b k).Palindrome) (hpalCube : (Nat.digits b (k ^ 3)).Palindrome)
    (hsize : (Nat.digits b (k ^ 3)).length = 3 * ((Nat.digits b k).length - 1) + 1)
    {i : ℕ} (hi : i ≤ 3 * ((Nat.digits b k).length - 1)) :
    ((ofList (Nat.digits b k)) ^ 3).coeff i < b := by
  have hn := (Nat.digits_ne_nil_iff_ne_zero (b := b)).mpr hk
  have hlast := Nat.getLast_digit_ne_zero b hk
  have hdegree := degree_ofList hn hlast
  have hrev := reverse_ofList hpal hn hlast
  have hrevCube : ((ofList (Nat.digits b k)) ^ 3).reverse = (ofList (Nat.digits b k)) ^ 3 := by
    simp [pow_succ, Polynomial.reverse_mul_of_domain, hrev]
  have hvalue : ((ofList (Nat.digits b k)) ^ 3).eval b = k ^ 3 := by
    rw [Polynomial.eval_pow, eval_ofList, Nat.ofDigits_digits]
  apply coeff_lt_of_palindromic_eval hb hrevCube
  · simpa only [hvalue] using hpalCube
  · simpa only [hvalue, Polynomial.natDegree_pow, hdegree] using hsize
  · simpa only [Polynomial.natDegree_pow, hdegree] using hi

private theorem coeff_mul_ge_one (p q : ℕ[X]) (i j : ℕ) :
    p.coeff i * q.coeff j ≤ (p * q).coeff (i+j) := by
  rw [Polynomial.coeff_mul]
  have hm : (i,j) ∈ Finset.HasAntidiagonal.antidiagonal (i+j) := Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (fun (t : ℕ × ℕ) _ => Nat.zero_le (p.coeff t.1 * q.coeff t.2))
    hm

private theorem coeff_mul_ge_two (p q : ℕ[X]) {i j u v : ℕ} (h : u+v = i+j)
    (hneq : (i,j) ≠ (u,v)) :
    p.coeff i * q.coeff j + p.coeff u * q.coeff v ≤ (p * q).coeff (i+j) := by
  rw [Polynomial.coeff_mul]
  let f (z : ℕ × ℕ) := p.coeff z.1 * q.coeff z.2
  change f (i,j) + f (u,v) ≤ _
  rw [← Finset.sum_pair hneq]
  apply Finset.sum_le_sum_of_subset
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr h

/-- Three copies of an index pattern with one unequal position contribute to the cube. -/
theorem cube_coeff_ge_repeated (p : ℕ[X]) {i j : ℕ} (hne : i ≠ j) :
    3 * (p.coeff i) ^ 2 * p.coeff j ≤ (p ^ 3).coeff (i+i+j) := by
  have hswap : (i,j) ≠ (j,i) := fun h => hne (congrArg Prod.fst h)
  have houter : (i+i,j) ≠ (i+j,i) := fun h => hne (congrArg Prod.snd h).symm
  calc
    _ = (p.coeff i * p.coeff i) * p.coeff j +
        (p.coeff i * p.coeff j + p.coeff j * p.coeff i) * p.coeff i := by ring
    _ ≤ (p*p).coeff (i+i) * p.coeff j + (p*p).coeff (i+j) * p.coeff i :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (coeff_mul_ge_one p p i i))
        (Nat.mul_le_mul_right _ (coeff_mul_ge_two p p (by omega) hswap))
    _ ≤ _ := by
      simpa [pow_succ, mul_assoc] using coeff_mul_ge_two (p*p) p (by omega) houter

/-- An endpoint digit one forces every digit of a carry-free cube root to be zero or one. -/
theorem digits_zero_or_one_of_no_carry (p : ℕ[X]) (s : ℕ) (h0 : p.coeff 0 = 1)
    (hc : ∀ i ≤ 3*s, (p^3).coeff i < 10) : ∀ i ≤ s, p.coeff i = 0 ∨ p.coeff i = 1 := by
  intro i hi
  by_cases he : i = 0
  · exact Or.inr (by rw [he, h0])
  · have hlo := cube_coeff_ge_repeated p he
    rw [h0, mul_one] at hlo
    have hbound := hc (i+i+0) (by omega)
    by_contra! h
    have hlarge := Nat.mul_le_mul_left 3
      (Nat.pow_le_pow_left (show 2 ≤ p.coeff i by omega) 2)
    omega

/-- Two endpoint digits equal to two contradict a carry-free cube. -/
theorem not_no_carry_of_two_endpoints (p : ℕ[X]) {s : ℕ} (hs : 0 < s)
    (h0 : p.coeff 0 = 2) (hend : p.coeff s = 2) : ¬ (p^3).coeff s < 10 := by
  have hlo := cube_coeff_ge_repeated p (i := 0) (j := s) (by omega)
  norm_num [h0, hend] at hlo
  omega

/-- Five or more occupied positions force a coefficient at least twelve at
index `s`. Every occupied position contributes to the coefficient of the
square at `s`, and each occupied interior position contributes twice more. -/
theorem support_card_le_four_of_no_carry (p : ℕ[X]) {s : ℕ} (hs : 0 < s)
    (h0 : p.coeff 0 = 1) (hsym : ∀ j ≤ s, p.coeff (s-j) = p.coeff j)
    (hc : (p^3).coeff s < 10) :
    ((Finset.HasAntidiagonal.antidiagonal s).filter (fun ij => 0 < p.coeff ij.1)).card ≤ 4 := by
  let t := (Finset.HasAntidiagonal.antidiagonal s).filter (fun ij => 0 < p.coeff ij.1)
  have hend : p.coeff s = 1 := by simpa [h0] using hsym 0 (Nat.zero_le _)
  have hleft : (s,0) ∈ t := by simp [t, hend]
  have hright : (0,s) ∈ t := by simp [t, h0]
  have hright' : (0,s) ∈ t.erase (s,0) := by simp [hright, show s ≠ 0 by omega]
  have mirror {ij : Nat × Nat} (hm : ij ∈ t) : p.coeff ij.2 = p.coeff ij.1 := by
    have ha := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hm).1
    have he : s - ij.1 = ij.2 := by omega
    simpa [he] using hsym ij.1 (by omega)
  have hsquare : t.card ≤ (p*p).coeff s := by
    rw [Polynomial.coeff_mul]
    calc
      _ = ∑ _ ∈ t, 1 := by simp
      _ ≤ ∑ ij ∈ t, p.coeff ij.1 * p.coeff ij.2 := by
        apply Finset.sum_le_sum
        intro ij hm
        have hpositive : 0 < p.coeff ij.1 := (Finset.mem_filter.mp hm).2
        rw [mirror hm]
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hpositive.ne' hpositive.ne')
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  let f (z : ℕ × ℕ) := (p*p).coeff z.1 * p.coeff z.2
  let u := (t.erase (s,0)).erase (0,s)
  have hu : u.card + 2 = t.card := by
    dsimp [u]
    rw [Finset.card_erase_of_mem hright', Finset.card_erase_of_mem hleft]
    have ha := Finset.card_pos.mpr ⟨(0,s), hright'⟩
    rw [Finset.card_erase_of_mem hleft] at ha
    omega
  have hh : ∀ ij ∈ u, 2 ≤ f ij := by
    intro ij hij
    have h' := (Finset.mem_erase.mp hij).2
    have hmem := (Finset.mem_erase.mp h').2
    have hx : ij.1 ≠ 0 := by
      intro he
      have ha := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hmem).1
      have hb : ij = (0,s) := Prod.ext he (by omega)
      exact (Finset.mem_erase.mp hij).1 hb
    have hineq : (0,ij.1) ≠ (ij.1,0) := fun he => hx (congrArg Prod.fst he).symm
    have hlo := coeff_mul_ge_two p p (i := 0) (j := ij.1) (u := ij.1) (v := 0)
      (by omega) hineq
    have hpos : 1 ≤ p.coeff ij.1 := (Finset.mem_filter.mp hmem).2
    rw [h0, zero_add, one_mul, mul_one] at hlo
    have hprod : (p*p).coeff ij.1 ≤ f ij := by
      simpa only [f, mul_one] using Nat.mul_le_mul_left ((p*p).coeff ij.1)
        (show 1 ≤ p.coeff ij.2 by rwa [mirror hmem])
    omega
  have hsum : 2 * u.card ≤ ∑ ij ∈ u, f ij := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum hh
  have hleft_sum : t.card ≤ f (s,0) := by simpa [f, h0] using hsquare
  have hright_sum : 1 ≤ f (0,s) := by
    have h := coeff_mul_ge_one p p 0 0
    simpa [f, h0, hend] using h
  have h1 := Finset.sum_erase_add (s := t) f hleft
  have h2 := Finset.sum_erase_add (s := t.erase (s,0)) f hright'
  change (∑ ij ∈ u, f ij) + f (0,s) = ∑ ij ∈ t.erase (s,0), f ij at h2
  have htotal : (∑ ij ∈ t, f ij) ≤ (p^3).coeff s := by
    rw [show p^3 = (p*p)*p by ring, Polynomial.coeff_mul]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  change t.card ≤ 4
  omega

end PalindromicCoefficients


namespace PalindromicCoefficients

private theorem value_endpoints {l : List ℕ} (hpal : l.Palindrome)
    (hdigits : ∀ d ∈ l, d < 10) :
    l.head! * 10 ^ (l.length-1) ≤ Nat.ofDigits 10 l ∧
      Nat.ofDigits 10 l < (l.head!+1) * 10 ^ (l.length-1) := by
  cases hpal with
  | nil => simp
  | singleton d => simp
  | @cons_concat d mid _ =>
    change d * 10 ^ (((d::mid)++[d]).length-1) ≤ Nat.ofDigits 10 ((d::mid)++[d]) ∧ _
    have hlen : (((d::mid)++[d]).length-1) = (d::mid).length := by simp
    have hprefix := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide)
      (l := d::mid) (fun d' hd' => hdigits d' (show d' ∈ (d::mid)++[d] from List.mem_append_left _ hd'))
    change _ ∧ Nat.ofDigits 10 ((d::mid)++[d]) <
      (d+1) * 10 ^ (((d::mid)++[d]).length-1)
    rw [hlen, Nat.ofDigits_append, Nat.ofDigits_singleton]
    rw [Nat.add_mul, one_mul, Nat.mul_comm d]
    omega

private theorem digit_bounds {n : ℕ} (h : (Nat.digits 10 n).Palindrome) :
    (n % 10) * 10 ^ ((Nat.digits 10 n).length-1) ≤ n ∧
      n < (n % 10 + 1) * 10 ^ ((Nat.digits 10 n).length-1) := by
  simpa only [Nat.ofDigits_digits, Nat.head!_digits (by decide : 10 ≠ 1)] using
    value_endpoints h (fun _ hd => Nat.digits_lt_base (by decide) hd)

private theorem endpoint_table :
    ∀ d : Fin 10, ∀ t : Fin 3,
      1 ≤ d.val →
      d.val^3 < (d.val^3%10+1)*10^t.val →
      (d.val^3%10)*10^t.val < (d.val+1)^3 →
      d.val = 7 ∨ d.val = 9 ∨ (d.val = 1 ∨ d.val = 2) ∧ t.val = 0 := by
  decide

/-- In a decimal palindrome root with a palindromic cube, all but four possible
endpoint digits are ruled out by the first digit alone. With endpoint one or
two the cube has the same length as the coefficient list of the cube. -/
theorem decimal_endpoint_cases {n : ℕ} (hn : n ≠ 0)
    (hp : (Nat.digits 10 n).Palindrome) (hc : (Nat.digits 10 (n^3)).Palindrome) :
    n % 10 = 7 ∨ n % 10 = 9 ∨
      (n % 10 = 1 ∨ n % 10 = 2) ∧
        (Nat.digits 10 (n^3)).length = 3 * ((Nat.digits 10 n).length-1) + 1 := by
  let d := n % 10
  let s := (Nat.digits 10 n).length-1
  let c := (Nat.digits 10 (n^3)).length-1
  let t := c-3*s
  let r := d^3 % 10
  have hl : 0 < (Nat.digits 10 n).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hn)
  have hcl : 0 < (Nat.digits 10 (n^3)).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (pow_ne_zero _ hn))
  have hs : s+1 = (Nat.digits 10 n).length := by dsimp [s]; omega
  have hcn : c+1 = (Nat.digits 10 (n^3)).length := by dsimp [c]; omega
  have hlow : 10^s ≤ n := (Nat.lt_digits_length_iff (by decide) n).mp (by omega)
  have hhi : n < 10^(s+1) := (Nat.digits_length_le_iff (by decide) n).mp (by omega)
  have hclow : 10^(3*s) ≤ n^3 := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hlow _
  have hchi : n^3 < 10^(3*s+3) := by
    rw [show 3*s+3 = (s+1)*3 by omega, pow_mul]
    exact Nat.pow_lt_pow_left hhi (by decide)
  have hc1 : 3*s < (Nat.digits 10 (n^3)).length :=
    (Nat.lt_digits_length_iff (by decide) (n^3)).mpr hclow
  have hc2 : (Nat.digits 10 (n^3)).length ≤ 3*s+3 :=
    (Nat.digits_length_le_iff (by decide) (n^3)).mpr hchi
  have hce : c = 3*s+t := by dsimp [t]; omega
  have ht : t ≤ 2 := by omega
  have hd : d < 10 := Nat.mod_lt _ (by decide)
  have hr : r = n^3 % 10 := (Nat.pow_mod n 3 10).symm
  have hdigen := digit_bounds hp
  change d * 10^s ≤ n ∧ n < (d+1)*10^s at hdigen
  have hdz : 1 ≤ d := by
    by_contra! h
    have hh : d=0 := by omega
    simp [hh] at hdigen
    omega
  have hcdigen := digit_bounds hc
  rw [← hr] at hcdigen
  change r * 10^c ≤ n^3 ∧ n^3 < (r+1)*10^c at hcdigen
  rw [hce, pow_add] at hcdigen
  have ha := Nat.pow_le_pow_left hdigen.1 3
  have hb := Nat.pow_lt_pow_left hdigen.2 (by decide : 3 ≠ 0)
  rw [mul_pow, ← pow_mul, Nat.mul_comm s 3] at ha hb
  have hpositive : 0 < 10^(3*s) := pow_pos (by decide) _
  have h1 : d^3 < (r+1)*10^t := by
    apply (Nat.mul_lt_mul_right hpositive).mp
    exact ha.trans_lt (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hcdigen.2)
  have h2 : r*10^t < (d+1)^3 := by
    apply (Nat.mul_lt_mul_right hpositive).mp
    have hb' : (r*10^t)*10^(3*s) ≤ n^3 := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hcdigen.1
    exact hb'.trans_lt hb
  change d = 7 ∨ d = 9 ∨ (d = 1 ∨ d = 2) ∧ _
  have hcase := endpoint_table ⟨d, hd⟩ ⟨t, by omega⟩ hdz h1 h2
  rcases hcase with h | h | ⟨h, hzero⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨h, ?_⟩)
    change t = 0 at hzero
    change (Nat.digits 10 (n^3)).length = 3*s+1
    omega

end PalindromicCoefficients


namespace PalindromicCoefficients

open scoped Polynomial
open Polynomial

private def wt (i : Fin 4) : ℕ := if i = 0 ∨ i = 3 then 1 else 3

private def exponent (r q : ℕ) (u : Fin 4 × Fin 4) : ℕ := u.1.val*r + u.2.val*q

private def fiber (r q d : ℕ) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun u => exponent r q u = d

private theorem mem_fiber {r q d : ℕ} {u : Fin 4 × Fin 4} :
    u ∈ fiber r q d ↔ exponent r q u = d := by simp [fiber]

private theorem binomial_cube (r : ℕ) :
    ((1 : ℕ[X]) + X^r)^3 = ∑ i : Fin 4, monomial (i.val*r) (wt i) := by
  simp [Fin.sum_univ_succ, wt, ← Polynomial.C_mul_X_pow_eq_monomial]
  ring

private theorem pair_cube_coeff (r q d : ℕ) :
    (((1 + (X : ℕ[X])^r) * (1 + X^q)) ^ 3).coeff d =
      ∑ u ∈ fiber r q d, wt u.1 * wt u.2 := by
  rw [mul_pow, binomial_cube, binomial_cube, Finset.sum_mul_sum, ← Finset.sum_product']
  simp only [Finset.univ_product_univ, Polynomial.monomial_mul_monomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, fiber, Finset.sum_filter, exponent, eq_comm]

/-- The double-exponent case fails already at coefficient `3*r`. -/
theorem four_ones_cube_coeff_ge (r : ℕ) :
    10 ≤ (((1 + (X : ℕ[X])^r) * (1 + X^(2*r))) ^ 3).coeff (3*r) := by
  rw [pair_cube_coeff]
  let a : Fin 4 × Fin 4 := (3,0)
  let b : Fin 4 × Fin 4 := (1,1)
  have hab : a ≠ b := by decide
  have ha : a ∈ fiber r (2*r) (3*r) := by simp [mem_fiber, exponent, a]
  have hb : b ∈ fiber r (2*r) (3*r) := by
    simp only [mem_fiber, exponent, b]
    norm_num
    omega
  calc
    _ = ∑ u ∈ ({a,b} : Finset (Fin 4 × Fin 4)), wt u.1 * wt u.2 := by
      rw [Finset.sum_pair hab]; decide
    _ ≤ _ := Finset.sum_le_sum_of_subset (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact ha
      · exact hb)

end PalindromicCoefficients

namespace PalindromicCoefficients

open scoped Polynomial
open Polynomial

private theorem support_le_four {p : ℕ[X]} {s : ℕ} (hs : 0 < s) (hdeg : p.natDegree = s)
    (h0 : p.coeff 0 = 1) (hsym : ∀ i ≤ s, p.coeff (s-i) = p.coeff i)
    (hc : (p^3).coeff s < 10) : p.support.card ≤ 4 := by
  have h := support_card_le_four_of_no_carry p hs h0 hsym hc
  rw [Finset.Nat.antidiagonal_eq_map, Finset.filter_map, Finset.card_map] at h
  have hsupport : ((Finset.range (s+1)).filter (fun i => 0 < p.coeff i)) = p.support := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Polynomial.mem_support_iff]
    constructor
    · omega
    · intro hi
      have h := Polynomial.le_natDegree_of_ne_zero hi
      omega
  change ((Finset.range (s+1)).filter (fun i => 0 < p.coeff i)).card ≤ 4 at h
  rwa [hsupport] at h

private theorem support_cases {p : ℕ[X]} {s : ℕ} (hs : 0 < s) (hdeg : p.natDegree = s)
    (h0 : p.coeff 0 = 1) (hsym : ∀ i ≤ s, p.coeff (s-i) = p.coeff i)
    (hc : (p^3).coeff s < 10) :
    p.support = {0,s} ∨ (s % 2 = 0 ∧ p.support = {0,s/2,s}) ∨
      ∃ u : ℕ, 1 ≤ u ∧ 2*u < s ∧ p.support = {0,u,s-u,s} := by
  have hcard := support_le_four hs hdeg h0 hsym hc
  have hzero : 0 ∈ p.support := by simp [Polynomial.mem_support_iff, h0]
  have hsend : s ∈ p.support := by
    have h := hsym 0 (Nat.zero_le _)
    rw [Nat.sub_zero, h0] at h
    simp [Polynomial.mem_support_iff, h]
  let t := (p.support.erase 0).erase s
  have hs' : s ∈ p.support.erase 0 := Finset.mem_erase.mpr ⟨by omega, hsend⟩
  have htcard : t.card ≤ 2 := by
    dsimp [t]
    rw [Finset.card_erase_of_mem hs', Finset.card_erase_of_mem hzero]
    omega
  have ht {i : ℕ} : i ∈ t ↔ 0 < i ∧ i < s ∧ i ∈ p.support := by
    simp only [t, Finset.mem_erase]
    constructor
    · rintro ⟨hne, hnz, hi⟩
      have := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
      exact ⟨by omega, by omega, hi⟩
    · rintro ⟨hi, hlt, hm⟩
      exact ⟨by omega, by omega, hm⟩
  have hrestore : p.support = insert 0 (insert s t) := by
    rw [Finset.insert_erase hs', Finset.insert_erase hzero]
  have hmirror {i : ℕ} (hi : i ∈ t) : s-i ∈ t := by
    obtain ⟨hpos, hlt, hm⟩ := ht.mp hi
    refine ht.mpr ⟨by omega, by omega, ?_⟩
    rw [Polynomial.mem_support_iff, hsym i (by omega)]
    exact Polynomial.mem_support_iff.mp hm
  by_cases hempty : t = ∅
  · exact Or.inl (by rw [hrestore, hempty]; simp)
  have hnonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  let u := t.min' hnonempty
  have hu : u ∈ t := Finset.min'_mem _ _
  have hsu : s-u ∈ t := hmirror hu
  have hule {i} (hi : i ∈ t) : u ≤ i := Finset.min'_le _ _ hi
  have hub := hule hsu
  have hup := (ht.mp hu).1
  by_cases he : u = s-u
  · have hsingleton : t = {u} := by
      ext i
      simp only [Finset.mem_singleton]
      constructor
      · intro hi
        have h1 := hule hi
        have h2 := hule (hmirror hi)
        have h3 := (ht.mp hi).2.1
        omega
      · rintro rfl
        exact hu
    refine Or.inr (Or.inl ⟨by omega, ?_⟩)
    have hue : u = s/2 := by omega
    rw [hrestore, hsingleton, hue]
    ext i
    simp [or_comm, or_left_comm]
  · have hpair : t = {u,s-u} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact hu
        · exact hsu
      · rw [Finset.card_pair he]
        exact htcard
    refine Or.inr (Or.inr ⟨u, by omega, by omega, ?_⟩)
    rw [hrestore, hpair]
    ext i
    simp [or_comm, or_left_comm]

private theorem sum_support {p : ℕ[X]} {s : ℕ} (hdeg : p.natDegree = s)
    (hbinary : ∀ i ≤ s, p.coeff i = 0 ∨ p.coeff i = 1) :
    p = ∑ i ∈ p.support, (X : ℕ[X])^i := by
  calc
    p = ∑ i ∈ p.support, monomial i (p.coeff i) := (Polynomial.sum_monomial_eq p).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne := Polynomial.mem_support_iff.mp hi
      have hle := Polynomial.le_natDegree_of_ne_zero hne
      rw [hdeg] at hle
      have ho := (hbinary i hle).resolve_left hne
      rw [ho, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]

/-- Every polynomial in the no-carry regime has one of the three support patterns. -/
theorem forward_polynomial {p : ℕ[X]} {s : ℕ} (hs : 0 < s) (hdeg : p.natDegree = s)
    (h0 : p.coeff 0 = 1) (hsym : ∀ i ≤ s, p.coeff (s-i) = p.coeff i)
    (hc : ∀ i ≤ 3*s, (p^3).coeff i < 10) :
    p.eval 10 = 10^s + 1 ∨ (s%2=0 ∧ p.eval 10 = 10^s + 10^(s/2) + 1) ∨
      ∃ u : ℕ, 1 ≤ u ∧ 2*u < s ∧ s ≠ 3*u ∧
        p.eval 10 = 10^s + 10^(s-u) + 10^u + 1 := by
  have hsum := sum_support hdeg (digits_zero_or_one_of_no_carry p s h0 hc)
  rcases support_cases hs hdeg h0 hsym (hc s (by omega)) with h | ⟨he,h⟩ | ⟨u, hu, hus, h⟩
  · left
    rw [h, Finset.sum_pair (show 0 ≠ s by omega)] at hsum
    rw [hsum]
    simp [Nat.add_comm]
  · right
    left
    refine ⟨he, ?_⟩
    rw [h, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)] at hsum
    rw [hsum]
    simp [Nat.add_comm]
  · right
    right
    rw [h, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_pair (by omega)] at hsum
    have hregular : s ≠ 3*u := by
      intro he
      have hpow : s-u = 2*u := by omega
      have hfac : p = (1 + X^u)*(1+X^(s-u)) := by
        rw [hsum, pow_zero, add_mul, one_mul, mul_add, mul_one, ← pow_add,
          show u+(s-u)=s by omega]
        ac_rfl
      have hbad := four_ones_cube_coeff_ge u
      rw [← hpow, ← hfac] at hbad
      exact (Nat.not_lt_of_ge hbad) (hc (3*u) (by omega))
    refine ⟨u, hu, hus, hregular, ?_⟩
    rw [hsum]
    simp [Nat.add_comm, Nat.add_left_comm]

end PalindromicCoefficients

namespace PalindromicCoefficients

open scoped Polynomial
open Polynomial

/-- Decimal root classification outside the endpoint-seven and endpoint-nine families. -/
theorem forward_decimal {s k : ℕ} (hs : 1 ≤ s) (hlo : 10^s ≤ k) (hhi : k < 10^(s+1))
    (hp : (Nat.digits 10 k).Palindrome) (hcube : (Nat.digits 10 (k^3)).Palindrome)
    (hex : ¬ (k%10=7 ∨ k%10=9)) :
    k = 10^s + 1 ∨ (s%2=0 ∧ k = 10^s + 10^(s/2) + 1) ∨
      ∃ u : ℕ, 1 ≤ u ∧ 2*u < s ∧ s ≠ 3*u ∧ k = 10^s + 10^(s-u) + 10^u + 1 := by
  have hbase : 1 < 10 := by decide
  have hpos : 0 < (10 : ℕ)^s := Nat.pow_pos (by decide)
  have hk : k ≠ 0 := by omega
  have hlength : (Nat.digits 10 k).length = s+1 := by
    have h₁ := (Nat.lt_digits_length_iff hbase k).mpr hlo
    have h₂ := (Nat.digits_length_le_iff hbase k).mpr hhi
    omega
  have hraw := decimal_endpoint_cases hk hp hcube
  rcases hraw.resolve_left (fun h => hex (Or.inl h)) with h | ⟨hd,hsize⟩
  · exact (hex (Or.inr h)).elim
  let l := Nat.digits 10 k
  let p := ofList l
  have hne : l ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hk
  have hdeg : p.natDegree = s := by
    simpa [p, l, hlength] using degree_ofList hne (Nat.getLast_digit_ne_zero 10 hk)
  have hn : ∀ i ≤ 3*s, (p^3).coeff i < 10 := by
    intro i hi
    exact cube_coeff_lt hbase hk hp hcube hsize (by simpa [hlength] using hi)
  have hcoeff0 : p.coeff 0 = k%10 := by
    change (ofList l).coeff 0 = _
    have hlen : 0 < l.length := List.length_pos_iff.mpr hne
    rw [coeff_ofList hlen, ← Nat.head!_digits (by decide : 10 ≠ 1),
      ← show l = Nat.digits 10 k from rfl, List.head!_eq_head?_getD, List.head?_eq_getElem?,
      List.getElem?_eq_getElem hlen]
    rfl
  have hsym : ∀ i ≤ s, p.coeff (s-i) = p.coeff i := by
    intro i hi
    have hr := congrArg (fun q : ℕ[X] => q.coeff i)
      (reverse_ofList hp hne (Nat.getLast_digit_ne_zero 10 hk))
    change p.reverse.coeff i = p.coeff i at hr
    simpa only [Polynomial.coeff_reverse, hdeg, revAt_le hi] using hr
  have hone : k%10 = 1 := by
    rcases hd with h | h
    · exact h
    · have hlast : p.coeff s = 2 := by simpa [hcoeff0, h] using hsym 0 (Nat.zero_le _)
      exact (not_no_carry_of_two_endpoints p hs (hcoeff0.trans h) hlast (hn s (by omega))).elim
  have heval : p.eval 10 = k := (eval_ofList 10 l).trans (Nat.ofDigits_digits _ _)
  rw [← heval]
  exact forward_polynomial hs hdeg (hcoeff0.trans hone) hsym hn

end PalindromicCoefficients


open OMA.S_oeis_a191355
open OMA.R_oeis_a191355_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a191355_R1_H1_R1.H1 := by
  intro s hs k hk
  obtain ⟨hrange, ⟨hp, hc⟩, hex⟩ := core_iff.mp hk
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hrange
  exact A191355Patterns.mem_candidates.mpr
    (PalindromicCoefficients.forward_decimal hs hlo hhi
      (List.Palindrome.of_reverse_eq hp) (List.Palindrome.of_reverse_eq hc) hex)
