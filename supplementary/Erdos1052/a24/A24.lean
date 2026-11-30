import FormalConjectures.ErdosProblems.«1052»
import Mathlib

/-!
Auxiliary theorems for the fifth component 73, including the exponent a = 24.
The Euler product proof below is by @DPS0340, adapted from @adammcarter,
as credited in proofs/Erdos1052.erdos_1052.R3.H2.R3.H1.lean
in lefttosolve2/open-math-agents (Apache-2.0).
-/

namespace Erdos1052.Fifth73

/-- The fifth-component exclusion proved by `exclusion_at_24` in A24Exclusion. -/
def ExclusionAt24 : Prop :=
  ¬ ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2 = 24 ∧
    n.factorization 73 = 1 ∧
    (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card = 5

open Finset
open scoped BigOperators

private lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

private lemma factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

private lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q =
      if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈
      Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

private lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

theorem unitaryProduct :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  intro n ⟨hs, hpos⟩
  refine ⟨hpos, ?_⟩
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hs]
    ring
  rw [← hsum, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hpos.ne'))
    (fun S hS => ppart_mem_udiv hpos.ne' (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)).symm

/-- Every exact prime component contributes its successor to the unitary sum. -/
theorem successor_dvd {n p : ℕ} (h : IsUnitaryPerfect n)
    (he : n.factorization p ≠ 0) : 1 + p ^ n.factorization p ∣ 2 * n := by
  have hp : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr he
  rw [← (unitaryProduct n h).2]
  exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp

private theorem odd_factor {n p d : ℕ} (h : IsUnitaryPerfect n)
    (he : n.factorization p ≠ 0) (hd : d.Prime) (hd2 : ¬ d ∣ 2)
    (hs : d ∣ 1 + p ^ n.factorization p) : d ∣ n :=
  (hd.dvd_mul.mp (hs.trans (successor_dvd h he))).resolve_left hd2

/-- The five compulsory bases for the a=24 branch. The assumption at 29
is the exact square supplied by the preceding abundance bound. -/
theorem compulsory_bases {n : ℕ} (h : IsUnitaryPerfect n)
    (ha : n.factorization 2 = 24) (hx : n.factorization 73 = 1)
    (h29 : n.factorization 29 = 2) :
    37 ∣ n ∧ 97 ∣ n ∧ 257 ∣ n ∧ 673 ∣ n ∧ 421 ∣ n := by
  refine ⟨odd_factor (p := 73) h (by omega) (by norm_num1) (by decide) ?_,
    odd_factor (p := 2) h (by omega) (by norm_num1) (by decide) ?_,
    odd_factor (p := 2) h (by omega) (by norm_num1) (by decide) ?_,
    odd_factor (p := 2) h (by omega) (by norm_num1) (by decide) ?_,
    odd_factor (p := 29) h (by omega) (by norm_num1) (by decide) ?_⟩ <;>
    simp only [ha, hx, h29] <;> decide

private theorem five_sq_not_dvd {n : ℕ} (hn : n ≠ 0)
    (hv : n.factorization 5 = 1) : ¬ 25 ∣ n := by
  intro hd
  have hle := (Nat.factorization_le_iff_dvd (by decide : (25 : ℕ) ≠ 0) hn).mpr hd 5
  have he : (25 : ℕ).factorization 5 = 2 := by
    rw [show (25 : ℕ) = 5 * 5 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.Prime.factorization_self (by decide : Nat.Prime 5)]
  omega

/-- In the branch v5(n)=1, even exponents at 257 are divisible by 4. -/
theorem four_dvd_exponent_257 {n : ℕ} (h : IsUnitaryPerfect n)
    (hv : n.factorization 5 = 1) (he : Even (n.factorization 257)) :
    4 ∣ n.factorization 257 := by
  by_contra h4
  obtain ⟨t, ht⟩ := he
  have hj : n.factorization 257 = 4 * (t / 2) + 2 := by omega
  have hs := successor_dvd (p := 257) h (by omega)
  have hp : (257 : ℕ) ^ 4 ≡ 1 [MOD 25] := by decide
  have hm := (hp.pow (t / 2)).mul_right ((257 : ℕ) ^ 2)
  have hm' : 257 ^ n.factorization 257 ≡ 24 [MOD 25] := by
    rw [hj, pow_add, pow_mul]
    simpa using hm.trans (by simp; decide)
  have h25 : 25 ∣ 1 + 257 ^ n.factorization 257 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    change 257 ^ n.factorization 257 % 25 = 24 at hm'
    omega
  have hc : Nat.Coprime 25 2 := by decide
  exact five_sq_not_dvd h.2.ne' hv (hc.dvd_of_dvd_mul_left (h25.trans hs))

/-- The same three bases are compulsory for every odd multiple of 24. -/
theorem seed_at_odd_multiple {n m : ℕ} (h : IsUnitaryPerfect n)
    (ha : n.factorization 2 = 24 * m) (hm : Odd m) :
    97 ∣ n ∧ 257 ∣ n ∧ 673 ∣ n := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hs : (2 : ℕ) ^ 24 + 1 ∣ 1 + 2 ^ n.factorization 2 := by
    rw [ha, pow_mul, add_comm 1]
    simpa only [one_pow] using (hm.nat_add_dvd_pow_add_pow (x := (2 : ℕ) ^ 24) (y := 1))
  refine ⟨odd_factor (p := 2) h (by simp [ha, hm0]) (by norm_num1) (by decide) ?_,
    odd_factor (p := 2) h (by simp [ha, hm0]) (by norm_num1) (by decide) ?_,
    odd_factor (p := 2) h (by simp [ha, hm0]) (by norm_num1) (by decide) ?_⟩
  all_goals exact dvd_trans (by decide) hs

/-- For every odd quotient of the exponent, the corresponding smaller
successor already divides the unitary sum. -/
theorem dyadic_successor_dvd {n p j m : ℕ} (h : IsUnitaryPerfect n)
    (he : n.factorization p = 2 ^ j * m) (hm : Odd m) :
    p ^ (2 ^ j) + 1 ∣ 2 * n := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  refine dvd_trans ?_ (successor_dvd (p := p) h (by simp [he, hm0]))
  rw [he, pow_mul, add_comm 1]
  simpa using (hm.nat_add_dvd_pow_add_pow (x := p ^ (2 ^ j)) (y := 1))

private theorem mem_of_factorization_ne {n p : ℕ} (hp : n.factorization p ≠ 0) :
    p ∈ n.primeFactors := by
  rw [← Nat.support_factorization]
  exact Finsupp.mem_support_iff.mpr hp

/-- Two different component successors cannot both spend the single factor of 5. -/
theorem no_two_suppliers {n p q : ℕ} (h : IsUnitaryPerfect n)
    (hv : n.factorization 5 = 1) (hp : n.factorization p ≠ 0)
    (hq : n.factorization q ≠ 0) (hpq : p ≠ q)
    (sp : 5 ∣ 1 + p ^ n.factorization p) (sq : 5 ∣ 1 + q ^ n.factorization q) : False := by
  let f := fun r : ℕ => 1 + r ^ n.factorization r
  have hq' : q ∈ n.primeFactors.erase p :=
    Finset.mem_erase.mpr ⟨Ne.symm hpq, mem_of_factorization_ne hq⟩
  have hs : 5 ∣ ∏ r ∈ n.primeFactors.erase p, f r :=
    sq.trans (Finset.dvd_prod_of_mem f hq')
  have h25 : 25 ∣ 2 * n := by
    rw [← (unitaryProduct n h).2]
    change 5 * 5 ∣ ∏ r ∈ n.primeFactors, f r
    rw [← Finset.prod_erase_mul _ f (mem_of_factorization_ne hp)]
    exact mul_dvd_mul hs sp
  exact five_sq_not_dvd h.2.ne' hv ((by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left h25)

/-- If the exponent is 2 mod 4, then p²+1 divides the full successor. -/
theorem square_successor_dvd {p e : ℕ} (he : e % 4 = 2) :
    p ^ 2 + 1 ∣ 1 + p ^ e := by
  let m := 2 * (e / 4) + 1
  have hm : Odd m := ⟨e / 4, rfl⟩
  have he' : e = 2 * m := by dsimp [m]; omega
  rw [he', pow_mul, add_comm 1]
  simpa only [one_pow] using (hm.nat_add_dvd_pow_add_pow (x := p ^ 2) (y := 1))

/-- Among the bases 37, 97, 673, at most one exponent may be 2 mod 4. -/
theorem at_most_one_of_three {n p q : ℕ} (h : IsUnitaryPerfect n)
    (hv : n.factorization 5 = 1) (hp : p ∈ [37,97,673]) (hq : q ∈ [37,97,673])
    (ep : n.factorization p % 4 = 2) (eq : n.factorization q % 4 = 2) : p = q := by
  have supplier (r : ℕ) (hr : r ∈ [37,97,673]) (er : n.factorization r % 4 = 2) :
      5 ∣ 1 + r ^ n.factorization r := by
    refine dvd_trans ?_ (square_successor_dvd er)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  by_contra hne
  exact no_two_suppliers h hv (by omega) (by omega) hne (supplier p hp ep) (supplier q hq eq)

/-- In a five-way profile the value 0 denotes an exponent that is 2 mod 4.
The coordinates are 37, 97, 257, 673, and 421, in that order. -/
def violatesFive (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : Bool :=
  let (a,b,c,d,_) := t
  c == 0 || (a == 0 && b == 0) || (a == 0 && d == 0) || (b == 0 && d == 0)

theorem valuation_profile_count :
    (Finset.univ.filter fun t => violatesFive t = true).card = 885 := by
  decide +kernel

/-- Product form of the union bound used to bound the smallest remaining component. -/
theorem product_union_bound (y : ℕ) (xs : List ℕ) (hx : ∀ x ∈ xs, y ≤ x) :
    (y + 1) * (xs.map (fun x => x + 1)).prod ≤
      xs.length * (xs.map (fun x => x + 1)).prod + (y + 1) * xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hxy := hx x (by simp)
    have step := Nat.mul_le_mul_left x (ih (fun z hz => hx z (by simp [hz])))
    have extra := Nat.mul_le_mul_right ((xs.map (fun t => t + 1)).prod)
      (show y + 1 ≤ xs.length + x + 1 by omega)
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    nlinarith only [step, extra]

private theorem prod_succ_pos (xs : List ℕ) :
    0 < (xs.map (fun x => x + 1)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih => exact Nat.mul_pos (Nat.succ_pos x) ih

private theorem prod_le_succ (xs : List ℕ) :
    xs.prod ≤ (xs.map (fun x => x + 1)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih => exact Nat.mul_le_mul (by omega : x ≤ x + 1) ih

/-- For residual product n/d, the least of k remaining components y obeys
(n-d)(y+1) ≤ kn, in subtraction-free form. All arithmetic is exact. -/
theorem least_component_upper (n d y : ℕ) (xs : List ℕ)
    (heq : n * xs.prod = d * (xs.map (fun x => x + 1)).prod)
    (hmin : ∀ x ∈ xs, y ≤ x) :
    (y+1)*n ≤ xs.length*n + (y+1)*d := by
  let u := (xs.map (fun x => x + 1)).prod
  have hu : 0 < u := prod_succ_pos xs
  apply Nat.le_of_mul_le_mul_right _ hu
  have h := Nat.mul_le_mul_left n (product_union_bound y xs hmin)
  change n * ((y + 1) * u) ≤ n * (xs.length * u + (y + 1) * xs.prod) at h
  change _ ≤ _ * u
  change n * xs.prod = d * u at heq
  calc
    _ ≤ n * (xs.length * u + (y + 1) * xs.prod) := by simpa [mul_comm, mul_left_comm, mul_assoc] using h
    _ = (xs.length*n + (y+1)*d) * u := by
      calc
        _ = xs.length * n * u + (y+1) * (n * xs.prod) := by ring
        _ = _ := by rw [heq]; ring

/-- The other endpoint, d ≤ (n-d)y, for any proposed next component. -/
theorem component_lower (n d y : ℕ) (rest : List ℕ) (hpos : 0 < rest.prod)
    (heq : n * (y * rest.prod) = d * ((y+1) * (rest.map (fun x => x+1)).prod)) :
    d*(y+1) ≤ n*y := by
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ ≤ (d*(y+1)) * (rest.map (fun x => x+1)).prod :=
      Nat.mul_le_mul_left _ (prod_le_succ rest)
    _ = _ := by simpa [mul_assoc] using heq.symm

private theorem prod_lt_succ_of_cons (x : ℕ) (xs : List ℕ) :
    (x :: xs).prod < ((x :: xs).map (fun t => t+1)).prod := by
  have h := Nat.mul_le_mul_left x (prod_le_succ xs)
  have hu := prod_succ_pos xs
  simp only [List.map_cons, List.prod_cons]
  nlinarith only [h,hu]

private theorem positive_gap {n d x : ℕ} {xs : List ℕ} (hd : 0 < d)
    (eqn : n*(x::xs).prod = d*((x::xs).map (fun t => t+1)).prod) : d < n := by
  by_contra! bad
  have h1 := Nat.mul_le_mul_right (x::xs).prod bad
  have h2 := Nat.mul_lt_mul_of_pos_left (prod_lt_succ_of_cons x xs) hd
  omega

/-- Uniform growth of the remaining components in a sorted exact product.
The bound applies to arbitrary integer residual numerators and denominators. -/
theorem tail_growth (xs : List ℕ) (n d B : ℕ) (hd : 0 < d) (hB : 1 ≤ B)
    (hcount : xs.length ≤ 15) (hcap : 15*n ≤ B)
    (sorted : xs.Pairwise (· ≤ ·))
    (eqn : n*xs.prod = d*(xs.map (fun t => t+1)).prod) :
    ∀ z ∈ xs, z ≤ B^(2^(xs.length-1)) := by
  induction xs generalizing n d B with
  | nil => simp
  | cons x xs ih =>
    have ord := List.pairwise_cons.mp sorted
    have hm : ∀ z ∈ x::xs, x ≤ z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact le_rfl
      · exact ord.1 _ h
    have upper := least_component_upper n d x (x::xs) eqn hm
    have gap := positive_gap hd eqn
    have mg := Nat.mul_le_mul_left (x+1) (show d+1 ≤ n by omega)
    have mlen := Nat.mul_le_mul_right n hcount
    have xB : x ≤ B := by nlinarith only [upper,mg,mlen,hcap]
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact xB.trans (Nat.le_self_pow (by positivity) B)
    · have tailEq : (n*x)*xs.prod = (d*(x+1))*(xs.map (fun t => t+1)).prod := by
        simpa [mul_assoc] using eqn
      have nextCap : 15*(n*x) ≤ B^2 := by
        have h := Nat.mul_le_mul hcap xB
        simpa [pow_two,mul_assoc] using h
      have hr := ih (n*x) (d*(x+1)) (B^2) (Nat.mul_pos hd (Nat.succ_pos _))
        (by simpa [pow_two] using Nat.mul_le_mul hB hB) (by simpa using Nat.le_of_succ_le hcount)
        nextCap ord.2 tailEq z hz
      have hlen : xs.length ≠ 0 := by
        intro hl
        have he : xs = [] := List.length_eq_zero_iff.mp hl
        simp [he] at hz
      have hexp : 2*(2^(xs.length-1)) = 2^xs.length := by
        conv_rhs => rw [show xs.length = (xs.length-1)+1 by omega, pow_succ]
        omega
      rw [← pow_mul, hexp] at hr
      simpa only [List.length_cons, Nat.add_sub_cancel] using hr

/-- These are the two reduced residual fractions after fixing 29² and b². -/
def residualPair (n d : ℕ) : Prop :=
  (n = 261368872960 ∧ d = 261338709209) ∨
  (n = 486566066421760 ∧ d = 486351337837949)

theorem residual_components_cap {n d y : ℕ} {xs : List ℕ}
    (hpair : residualPair n d) (hlen : xs.length = 14)
    (hs : (y::xs).Pairwise (· ≤ ·))
    (eqn : n*(y::xs).prod = d*((y::xs).map (fun r => r+1)).prod) :
    ∀ z ∈ y::xs, z ≤ (2^69)^8192 := by
  have ord := List.pairwise_cons.mp hs
  have hmin (z) (hz : z ∈ y::xs) : y ≤ z := by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact le_rfl
    · exact ord.1 _ hz
  have h := least_component_upper n d y (y::xs) eqn hmin
  simp only [List.length_cons, hlen] at h
  have hd : 0 < d := by rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have cap : 15*(n*y) ≤ 2^69 := by
    rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  have hy : y ≤ 2^69 := by
    rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  have htail := tail_growth xs (n*y) (d*(y+1)) (2^69) (Nat.mul_pos hd (Nat.succ_pos _))
    (by decide) (by omega) cap ord.2 (by simpa [mul_assoc] using eqn)
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hy.trans (Nat.le_self_pow (by decide) _)
  · have h := htail z hz
    rw [hlen, show (2 : ℕ) ^ (14-1) = 8192 by decide] at h
    exact h

/-- For any one of the five compulsory bases the actual exponent is below
2^17. No a priori search limit on the candidate number occurs here. -/
theorem exponent_cap {n d y p e : ℕ} {xs : List ℕ}
    (hpair : residualPair n d) (hlen : xs.length = 14)
    (hs : (y::xs).Pairwise (· ≤ ·))
    (eqn : n*(y::xs).prod = d*((y::xs).map (fun r => r+1)).prod)
    (hp : 37 ≤ p) (hm : p^e ∈ y::xs) : e < 131072 := by
  have hu := residual_components_cap hpair hlen hs eqn (p^e) hm
  by_contra! he
  have hlo : (2^5 : ℕ)^131072 ≤ p^e :=
    (Nat.pow_le_pow_left (show (2:ℕ)^5 ≤ p by omega) 131072).trans
      (Nat.pow_le_pow_right (by omega) he)
  have impossible : ((2:ℕ)^69)^8192 < (2^5)^131072 := by
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  exact (not_lt_of_ge (hlo.trans hu)) impossible

abbrev Profile := Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5

def profileAt (t : Profile) : Fin 5 → Fin 5 :=
  ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]

def seed : Fin 5 → ℕ := ![37,97,257,673,421]

/-- Row entries are only asserted to be coprime blocks. Counting a block
requires no primality proof for its (possibly very large) value. -/
def row : Fin 5 → Fin 5 → List ℕ :=
  ![![[5,137], [89,10529], [17,103308219233], [5566657,1108161677126609953], []],
    ![[5,941], [233,189977], [17,230512752775793], [7681,580417,6889058352154370361793], []],
    ![[5,5,1321], [17,128307953], [193,1601,12097,15377,165553], [97,5857,25409,297693422977,42140162533983233], []],
    ![[5,45293], [59417,1726313], [17,1237774686436320725873], [15937,56417,984905291299292743650178797111957089], []],
    ![[13,17,401], [97,137,1181969], [264289,1867014467578129], [1217,31821313,211279685857,59513723321784968513], []]]

def labels : List ℕ := [2,3,5,7,13,73,37,97,257,673,421,29,41,61,137,89,10529,17,103308219233,5566657,1108161677126609953,941,233,189977,230512752775793,7681,580417,6889058352154370361793,1321,128307953,193,1601,12097,15377,165553,5857,25409,297693422977,42140162533983233,45293,59417,1726313,1237774686436320725873,15937,56417,984905291299292743650178797111957089,401,1181969,264289,1867014467578129,1217,31821313,211279685857,59513723321784968513]

private theorem labels_valid : ∀ q ∈ labels, 1 < q := by decide +kernel

private theorem labels_coprime :
    ∀ x ∈ labels, ∀ y ∈ labels, x ≠ y → Nat.Coprime x y := by decide +kernel

private theorem row_checked : ∀ i j : Fin 5, ∀ q ∈ row i j,
    q ∈ labels ∧ j ≠ 4 ∧ Nat.Coprime q 2 ∧ q ∣ seed i ^ (2^(j.val+1)) + 1 := by
  decide +kernel

def fixedBlocks (b : ℕ) : List ℕ := [2,3,5,7,13,73,29,b,37,97,257,673,421]

def neededBlocks (t : Profile) (b : ℕ) : Finset ℕ :=
  ((fixedBlocks b) ++ (List.finRange 5).flatMap (fun i => row i (profileAt t i))).toFinset

def fits (n : ℕ) (t : Profile) : Prop :=
  ∀ i : Fin 5, profileAt t i ≠ 4 →
    ∃ m : ℕ, Odd m ∧ n.factorization (seed i) = 2^((profileAt t i).val+1) * m

theorem needed_blocks_bound {n b : ℕ} (h : IsUnitaryPerfect n) (t : Profile)
    (ht : fits n t) (hb : b = 41 ∨ b = 61) (hf : ∀ q ∈ fixedBlocks b, q ∣ n) :
    (neededBlocks t b).card ≤ n.primeFactors.card := by
  have required (q) (hq : q ∈ neededBlocks t b) : q ∈ labels ∧ q ∣ n := by
    simp only [neededBlocks, List.mem_toFinset, List.mem_append, List.mem_flatMap] at hq
    rcases hq with hfix | ⟨i, _, hrow⟩
    · refine ⟨?_, hf _ hfix⟩
      have sub : ∀ q ∈ fixedBlocks b, q ∈ labels := by
        rcases hb with rfl | rfl <;> decide +kernel
      exact sub q hfix
    · obtain ⟨hl, hj, hc, hd⟩ := row_checked i (profileAt t i) q hrow
      obtain ⟨m, hm, he⟩ := ht i hj
      exact ⟨hl, hc.dvd_of_dvd_mul_left (hd.trans (dyadic_successor_dvd h he hm))⟩
  apply Finset.card_le_card_of_injOn Nat.minFac
  · intro q hq
    obtain ⟨hl,hd⟩ := required q hq
    exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by have := labels_valid q hl; omega),
      (Nat.minFac_dvd q).trans hd, h.2.ne'⟩
  · intro x hx y hy hxy
    by_contra hne
    have hxl := (required x hx).1
    have hyl := (required y hy).1
    have hc := (labels_coprime x hxl y hyl hne).gcd_eq_one
    have hp : x.minFac.Prime := Nat.minFac_prime (by have := labels_valid x hxl; omega)
    have hdy : x.minFac ∣ y := hxy ▸ Nat.minFac_dvd y
    exact hp.not_dvd_one (hc ▸ Nat.dvd_gcd (Nat.minFac_dvd x) hdy)

def exceedsSlots (t : Profile) : Bool :=
  decide (23 < (neededBlocks t 41).card ∧ 23 < (neededBlocks t 61).card)

theorem slot_contradiction {n b : ℕ} (h : IsUnitaryPerfect n) (t : Profile)
    (ht : fits n t) (hb : b = 41 ∨ b = 61) (hf : ∀ q ∈ fixedBlocks b, q ∣ n)
    (hc : n.primeFactors.card = 23) (bad : exceedsSlots t = true) : False := by
  have hle := needed_blocks_bound h t ht hb hf
  have hx : 23 < (neededBlocks t 41).card ∧ 23 < (neededBlocks t 61).card := of_decide_eq_true bad
  rcases hb with rfl | rfl <;> omega

theorem valuation_contradiction {n : ℕ} (h : IsUnitaryPerfect n) (t : Profile)
    (hv : n.factorization 5 = 1) (ht : fits n t) (bad : violatesFive t = true) : False := by
  have zeroClass (i : Fin 5) (hz : profileAt t i = 0) : n.factorization (seed i) % 4 = 2 := by
    obtain ⟨m, ⟨k,hk⟩, he⟩ := ht i (by rw [hz]; decide)
    rw [hz] at he
    change n.factorization (seed i) = 2*m at he
    omega
  have c : profileAt t 2 ≠ 0 := by
    intro eq
    have he : n.factorization 257 % 4 = 2 := zeroClass 2 eq
    have even : Even (n.factorization 257) := ⟨n.factorization 257 / 2, by omega⟩
    have h4 := four_dvd_exponent_257 h hv even
    omega
  have ab : ¬(profileAt t 0 = 0 ∧ profileAt t 1 = 0) := by
    rintro ⟨ha,hb⟩
    have he := at_most_one_of_three (p := 37) (q := 97) h hv (by decide) (by decide)
      (zeroClass 0 ha) (zeroClass 1 hb)
    omega
  have ad : ¬(profileAt t 0 = 0 ∧ profileAt t 3 = 0) := by
    rintro ⟨ha,hd⟩
    have he := at_most_one_of_three (p := 37) (q := 673) h hv (by decide) (by decide)
      (zeroClass 0 ha) (zeroClass 3 hd)
    omega
  have bd : ¬(profileAt t 1 = 0 ∧ profileAt t 3 = 0) := by
    rintro ⟨hb,hd⟩
    have he := at_most_one_of_three (p := 97) (q := 673) h hv (by decide) (by decide)
      (zeroClass 1 hb) (zeroClass 3 hd)
    omega
  rcases t with ⟨a,b,e,d,f⟩
  change e ≠ 0 at c
  change ¬(a = 0 ∧ b = 0) at ab
  change ¬(a = 0 ∧ d = 0) at ad
  change ¬(b = 0 ∧ d = 0) at bd
  simpa [violatesFive,c,ab,ad,bd] using bad

def exponentClass (e : ℕ) : Fin 5 :=
  if e % 4 = 2 then 0 else if e % 8 = 4 then 1 else
  if e % 16 = 8 then 2 else if e % 32 = 16 then 3 else 4

private def pack (g : Fin 5 → Fin 5) : Profile := (g 0,g 1,g 2,g 3,g 4)

private theorem unpack (g : Fin 5 → Fin 5) (i : Fin 5) : profileAt (pack g) i = g i := by
  fin_cases i <;> rfl

def actualProfile (n : ℕ) : Profile := pack (fun i => exponentClass (n.factorization (seed i)))

private theorem exponentClass_spec (e : ℕ) (hlow : exponentClass e ≠ 4) :
    ∃ m : ℕ, Odd m ∧ e = 2^((exponentClass e).val+1)*m := by
  unfold exponentClass at *
  split_ifs at * <;> try contradiction
  · exact ⟨e / 2, ⟨e / 4, by omega⟩, by change e = 2*(e/2); omega⟩
  · exact ⟨e / 4, ⟨e / 8, by omega⟩, by change e = 4*(e/4); omega⟩
  · exact ⟨e / 8, ⟨e / 16, by omega⟩, by change e = 8*(e/8); omega⟩
  · exact ⟨e / 16, ⟨e / 32, by omega⟩, by change e = 16*(e/16); omega⟩

theorem high_exponent (e : ℕ) (he : Even e) (h : exponentClass e = 4) : 32 ∣ e := by
  obtain ⟨k,hk⟩ := he
  unfold exponentClass at h
  split_ifs at h <;> first | contradiction | omega

theorem actual_fits (n : ℕ) : fits n (actualProfile n) := by
  intro i
  simp only [actualProfile, unpack]
  exact exponentClass_spec _

private theorem base_dvd {n p : ℕ} (he : n.factorization p ≠ 0) : p ∣ n := by
  exact Nat.dvd_of_mem_primeFactors (mem_of_factorization_ne he)

private theorem false_of_forbidden (b : Bool) (h : b = true → False) : b = false := by
  cases b <;> simp_all

/-- Both filters exclude actual exponent profiles when the compulsory
divisors and the exact number of prime bases have been established. -/
theorem surviving_profiles {n b : ℕ} (h : IsUnitaryPerfect n)
    (hv : n.factorization 5 = 1) (hb : b = 41 ∨ b = 61)
    (fixed : ∀ q ∈ fixedBlocks b, q ∣ n) (hc : n.primeFactors.card = 23) :
    violatesFive (actualProfile n) = false ∧ exceedsSlots (actualProfile n) = false :=
  ⟨false_of_forbidden _ (valuation_contradiction h _ hv (actual_fits n)),
   false_of_forbidden _ (slot_contradiction h _ (actual_fits n) hb fixed hc)⟩

private lemma pow_mod_four_eq_one {p e : ℕ} (hp_odd : p % 2 = 1)
    (hcond : Even e ∨ p % 4 = 1) : p ^ e % 4 = 1 := by
  rcases hcond with ⟨m, rfl⟩ | hp4
  · have hsq : (p ^ 2) % 4 = 1 := by
      have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod4 with h1 | h3
      · rw [sq, Nat.mul_mod, h1]
      · rw [sq, Nat.mul_mod, h3]
    have hpow : p ^ (m + m) = (p ^ 2) ^ m := by ring
    rw [hpow, Nat.pow_mod, hsq, one_pow]
    rfl
  · rw [Nat.pow_mod, hp4, one_pow]
    rfl

theorem successor_two_value :
    ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
      (1 + p ^ e).factorization 2 = 1 := by
  intro p e hp hp2 hcond
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hmod4 : (1 + p ^ e) % 4 = 2 := by
    have h1 := pow_mod_four_eq_one hp_odd hcond
    omega
  set q := (1 + p ^ e) / 2
  have hmul : 1 + p ^ e = 2 * q := by omega
  have hq_odd : ¬ 2 ∣ q := by omega
  have hq_ne : q ≠ 0 := by omega
  rw [hmul, Nat.factorization_mul (by norm_num) hq_ne, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hq_odd]

/-- The slot count follows from the 2-adic valuation. Away from 2,3,7
it suffices to know that the exponent is even or its base is 1 mod 4. -/
theorem cardinal_at_24 {n : ℕ} (h : IsUnitaryPerfect n) (ha : n.factorization 2 = 24)
    (h3 : n.factorization 3 = 1) (h7 : n.factorization 7 = 1)
    (hrest : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 7 →
      Even (n.factorization p) ∨ p % 4 = 1) : n.primeFactors.card = 23 := by
  let f := fun p : ℕ => (1 + p ^ n.factorization p).factorization 2
  have hsum : (∑ p ∈ n.primeFactors, f p) = 25 := by
    rw [show (∑ p ∈ n.primeFactors, f p) =
        (∏ p ∈ n.primeFactors, (1 + p^n.factorization p)).factorization 2 from
      (Nat.factorization_prod_apply (fun x _ => by positivity)).symm,
      (unitaryProduct n h).2, Nat.factorization_mul (by decide) h.2.ne',
      Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two, ha]
  have mem2 : 2 ∈ n.primeFactors := mem_of_factorization_ne (by omega)
  have mem3 : 3 ∈ n.primeFactors := mem_of_factorization_ne (by omega)
  have mem7 : 7 ∈ n.primeFactors := mem_of_factorization_ne (by omega)
  let s := ((n.primeFactors.erase 2).erase 3).erase 7
  have m3 : 3 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,mem3⟩
  have m7 : 7 ∈ (n.primeFactors.erase 2).erase 3 := by
    simp [mem7]
  have hval2 : f 2 = 0 := by
    dsimp [f]; rw [ha]; apply Nat.factorization_eq_zero_of_not_dvd; decide
  have hval3 : f 3 = 2 := by
    dsimp [f]; rw [h3]; change (2*2).factorization 2 = 2
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
  have hval7 : f 7 = 3 := by
    dsimp [f]; rw [h7]; change ((2*2)*2).factorization 2 = 3
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
  have ones : (∑ p ∈ s, f p) = s.card := by
    calc
      _ = ∑ _p ∈ s, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro p hp
        simp only [s, Finset.mem_erase] at hp
        obtain ⟨p7,p3,p2,pm⟩ := hp
        exact successor_two_value _ _ (Nat.prime_of_mem_primeFactors pm) p2 (hrest _ pm p2 p3 p7)
      _ = _ := by simp
  have hs2 := Finset.sum_erase_add _ f mem2
  have hs3 := Finset.sum_erase_add _ f m3
  have hs7 := Finset.sum_erase_add _ f m7
  have hc2 := Finset.card_erase_of_mem mem2
  have hc3 := Finset.card_erase_of_mem m3
  have hc7 := Finset.card_erase_of_mem m7
  dsimp only [s] at ones
  omega

end Erdos1052.Fifth73

#print axioms Erdos1052.Fifth73.surviving_profiles
#print axioms Erdos1052.Fifth73.exponent_cap
#print axioms Erdos1052.Fifth73.cardinal_at_24
