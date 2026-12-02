import FormalConjectures.OEIS.«79727»
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Derivative

namespace Bala3

private abbrev PS := PowerSeries
private abbrev Pl := Polynomial
private abbrev fr := Finset.range
private abbrev cb := Nat.centralBinom

open PowerSeries
open scoped Padic QuadraticAlgebra

-- 1. Formal power series divisibility and logarithm precision

private lemma d61 {R : Type*} [CommRing R] {f : PS R} {p : R} {q : ℕ}
    (hf : ∀ i < q, p ∣ coeff i f) (m : ℕ) : ∀ n < q, p ^ m ∣ coeff n (f ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro n hn; rw [pow_succ p, pow_succ f, coeff_mul]
    refine Finset.dvd_sum fun ij hij => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    exact mul_dvd_mul (ih ij.1 (by omega)) (hf ij.2 (by omega))

private lemma d41 {R : Type*} [CommRing R] {f : PS R} {p : R} {q : ℕ}
    (hf : ∀ i < q, p ∣ coeff i f) (h0 : constantCoeff f = 0) (m : ℕ) :
    p ^ (m + 2) ∣ coeff q (f ^ (m + 2)) := by
  rw [pow_succ p, pow_succ f, coeff_mul]
  refine Finset.dvd_sum fun ij hij => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hi : ij.1 = 0
  · simp [hi, coeff_zero_eq_constantCoeff_apply, h0]
  by_cases hj : ij.2 = 0
  · simp [hj, coeff_zero_eq_constantCoeff_apply, h0]
  exact mul_dvd_mul (d61 hf (m + 1) ij.1 (by omega)) (hf ij.2 (by omega))

private lemma d12 {K : Type*} [Field K] (L f : PS K) (c : K)
    (h0 : constantCoeff f = 0) (hL0 : coeff 0 L = 0) (hL1 : coeff 1 L = 1)
    (h : L.subst f = C c * L) (n : ℕ) :
    c * coeff n L = coeff n f + ∑ m ∈ Finset.Icc 2 n, coeff m L * coeff n (f ^ m) := by
  classical
  have hh := congrArg (coeff n) h
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' h0), coeff_C_mul] at hh
  simp only [smul_eq_mul] at hh
  have hs : Function.support (fun m => coeff m L * coeff n (f ^ m)) ⊆ (↑(insert 1 (Finset.Icc 2 n)) : Set ℕ) := by
    intro m hm; change coeff m L * coeff n (f ^ m) ≠ 0 at hm; change m ∈ insert 1 (Finset.Icc 2 n)
    by_cases he : m = 0
    · simp [he, hL0] at hm
    by_cases hle : m ≤ n
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    · obtain ⟨g, hg⟩ := X_dvd_iff.mpr h0; simp [hg, mul_pow, coeff_X_pow_mul', hle] at hm
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_insert (by simp)] at hh
  simpa [hL1] using hh.symm

private lemma d26 {K : Type*} [Field K] [CharZero K] (R : Subring K) {p : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (units : ∀ u : ℕ, ¬ p ∣ u → (u : K)⁻¹ ∈ R)
    (f v : PS R) (b : ℕ → R)
    (hf : ∀ i < p ^ 2, (p : R) ∣ coeff i f) (h0 : constantCoeff f = 0)
    (hv : ∀ j, 0 < j → j ≤ p ^ 2 → (p : R) ∣ coeff j v) (hv0 : coeff 0 v = 1)
    (hlog : (b (p ^ 2) : K) / p = ((coeff (R := R) (p ^ 2) f : R) : K) +
      ∑ m ∈ Finset.Icc 2 (p ^ 2), (b m : K) * ((coeff (R := R) (p ^ 2) (f ^ m) : R) : K) / (m : K)) :
    (p : R) ^ 3 ∣ b (p ^ 2) - p * coeff (p ^ 2) (f * v) := by
  classical
  have hlogden (m : ℕ) (hm : 2 ≤ m) : padicValNat p m + 2 ≤ m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have bound (n : ℕ) : 2 + n < p ^ (n + 1) := by
      induction n with
      | zero => simpa using (show 2 < p by omega)
      | succ n ih => rw [pow_succ]; nlinarith [Nat.mul_le_mul (by omega : 3 ≤ p) (by omega : n + 3 ≤ p ^ (n + 1))]
    by_contra! hh
    exact Nat.not_le_of_lt (bound k) (Nat.le_of_dvd (by omega)
      ((pow_dvd_pow p (by omega : k + 1 ≤ padicValNat p (2 + k))).trans pow_padicValNat_dvd))
  have hterms (m : ℕ) (hm : m ∈ Finset.Icc 2 (p ^ 2)) :
      ∃ z : R, (b m : K) * ((coeff (R := R) (p ^ 2) (f ^ m) : R) : K) / (m : K) = (p : K) ^ 2 * (z : K) := by
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm2
    have ha : (p : R) ^ m ∣ coeff (p ^ 2) (f ^ m) := by rw [hk, Nat.add_comm 2 k]; exact d41 hf h0 k
    obtain ⟨w, hw⟩ := ha
    let d := padicValNat p m; let u := Nat.divMaxPow m p
    have hde : d + 2 ≤ m := hlogden m hm2
    have hdu : p ^ d * u = m := Nat.pow_padicValNat_mul_divMaxPow p m
    have hu : ¬ p ∣ u := Nat.not_dvd_divMaxPow (by omega) (by omega)
    have huK : (u : K) ≠ 0 := by exact_mod_cast (show u ≠ 0 from fun hz => hu (hz ▸ dvd_zero p))
    refine ⟨b m * w * (p : R) ^ (m - (d + 2)) * ⟨(u : K)⁻¹, units u hu⟩, (div_eq_iff (by exact_mod_cast (by omega : m ≠ 0))).mpr ?_⟩
    have hpow : (p : K) ^ m = (p : K) ^ 2 * (p : K) ^ (m - (d + 2)) * (p : K) ^ d := by
      conv_lhs => rw [show m = 2 + (m - (d + 2)) + d by omega]; simp only [pow_add]
    have hmcast : (p : K) ^ d * (u : K) = (m : K) := by exact_mod_cast hdu
    rw [hw, ← hmcast]; push_cast
    change _ = (p : K) ^ 2 * (b m * (w : K) * (p : K) ^ (m - (d + 2)) * (u : K)⁻¹) * _; rw [hpow]; field_simp
  choose z hz using hterms
  let q7 : R := ∑ m ∈ (Finset.Icc 2 (p ^ 2)).attach, z m.1 m.2
  have hsum : (∑ m ∈ Finset.Icc 2 (p ^ 2), (b m : K) * ((coeff (R := R) (p ^ 2) (f ^ m) : R) : K) / (m : K)) =
      (p : K) ^ 2 * (q7 : K) := by
    rw [← Finset.sum_attach]; unfold q7; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => hz m.1 m.2
  have hnum : (p : R) ^ 2 ∣ coeff (p ^ 2) (f * v) - coeff (p ^ 2) f := by
    have hm : (p ^ 2, 0) ∈ Finset.HasAntidiagonal.antidiagonal (p ^ 2) := Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero (p ^ 2))
    rw [coeff_mul, ← Finset.sum_erase_add _ _ hm]
    simp only [hv0, mul_one, add_sub_cancel_right]
    refine Finset.dvd_sum fun ij hij => ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hij
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
    have hj : 0 < ij.2 := by by_contra! h; exact hne (Prod.ext (by omega) (by omega))
    rw [pow_two]; exact mul_dvd_mul (hf ij.1 (by omega)) (hv ij.2 hj (by omega))
  obtain ⟨c, hc⟩ := hnum
  refine ⟨q7 - c, Subtype.ext ?_⟩
  rw [hsum] at hlog
  have hlog' := (div_eq_iff (by exact_mod_cast (by omega : p ≠ 0) : (p : K) ≠ 0)).mp hlog
  have hcast := congrArg (fun a : R => (a : K)) hc
  push_cast at hcast ⊢; linear_combination hlog' - (p : K) * hcast

private lemma d9 (p k : ℕ) [Fact p.Prime] (h : p ≤ 2 * (k % p)) : p ∣ (2 * k).choose k := by
  have hr := Nat.mod_lt k (Fact.out : p.Prime).pos
  have h2 : (2 * k) % p = (2 * (k % p)) % p := by simp [two_mul, Nat.add_mod]
  have hrem : 2 * (k % p) - p < p := by omega
  rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hrem] at h2
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * k) (k := k) (p := p)
  rw [Nat.choose_eq_zero_of_lt (by omega : (2 * k) % p < k % p), zero_mul] at hl
  exact Nat.dvd_of_mod_eq_zero hl

-- 2. Hasse invariant of cubics and Jacobi d4 in characteristic p

noncomputable section Hasse

private def d51 {k : Type*} [Field k] (G F : Pl k) (N : ℕ) : Pl k :=
  MvPolynomial.aeval ![G, Polynomial.X] (F.homogenize N)

private lemma d60 {k : Type*} [Field k] (G F : Pl k) (d n : ℕ) (hd : F.natDegree ≤ d) :
    d51 G (F ^ n) (d * n) = (d51 G F d) ^ n := by
  induction n with
  | zero => simp [d51, Polynomial.homogenize_one]
  | succ n ih =>
    rw [Nat.mul_succ, pow_succ F, d51, Polynomial.homogenize_mul _ _ _ hd, map_mul, ← d51, ih, pow_succ]
    · rfl
    · exact (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left n hd)).trans (by rw [Nat.mul_comm])

private lemma d49 {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (G F : Pl k) (N : ℕ)
    (g0 : G.coeff 0 = 1) (hdeg : F.natDegree ≤ N) (hN : p - 1 ≤ N) (hmax : N < 2 * p - 1) :
    ((d51 G F N) * (G - Polynomial.X * G.derivative)).coeff (N - (p - 1)) = F.coeff (p - 1) := by
  classical
  have pp := (Fact.out : p.Prime).pos
  have heuler (U : Pl k) (i : ℕ) : (Polynomial.X * U.derivative).coeff i = (i : k) * U.coeff i := by
    cases i with | zero => simp | succ i => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, mul_comm]; simp
  have hmono {j : ℕ} (hj : j ≤ N) :
      (G ^ j * Polynomial.X ^ (N - j) * (G - Polynomial.X * G.derivative)).coeff (N - (p - 1)) = if j = p - 1 then 1 else 0 := by
    rw [mul_right_comm (G ^ j), Polynomial.coeff_mul_X_pow']
    split_ifs with hle he he
    · rw [he, Nat.sub_self]; simp [g0]
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, g0, one_pow]
    · let i := N - (p - 1) - (N - j)
      have hi : j + 1 = p + i := by dsimp [i]; omega
      have hnon : (↑(j + 1) : k) ≠ 0 := by
        rw [ne_eq, CharP.cast_eq_zero_iff k p]; rintro ⟨w, hw⟩
        rcases eq_or_ne w 0 with rfl | h0; · simp at hw
        rcases eq_or_ne w 1 with rfl | h1; · simp at hw; omega
        have := Nat.mul_le_mul_left p (show 2 ≤ w by omega); omega
      have hid : Polynomial.C (↑(j + 1) : k) * (G ^ j * (G - Polynomial.X * G.derivative)) =
          Polynomial.C (↑(j + 1) : k) * G ^ (j + 1) - Polynomial.X * (G ^ (j + 1)).derivative := by
        rw [Polynomial.derivative_pow_succ, pow_succ, Nat.cast_add_one, map_add, map_one, Polynomial.C_eq_natCast]; ring
      have hc := congrArg (fun H : Pl k => H.coeff i) hid
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, heuler] at hc
      rw [← show (↑(j + 1) : k) = (i : k) by rw [hi, Nat.cast_add, CharP.cast_eq_zero, zero_add], sub_self] at hc
      exact (mul_eq_zero.mp hc).resolve_left hnon
    · omega
    · rfl
  unfold d51
  conv_lhs => rw [F.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hdeg)]
  rw [Polynomial.homogenize_finsetSum, map_sum, Finset.sum_mul, Polynomial.finsetSum_coeff, Finset.sum_eq_single (p - 1)]
  · simp [Polynomial.homogenize_C_mul, Polynomial.homogenize_X_pow hN, mul_assoc (Polynomial.C _), Polynomial.coeff_C_mul, hmono hN]
  · intro j hj hjne
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    simp [Polynomial.homogenize_C_mul, Polynomial.homogenize_X_pow hj', mul_assoc (Polynomial.C _), Polynomial.coeff_C_mul, hmono hj', hjne]
  · simp [hN]

private def H {k : Type*} [Field k] (h : ℕ) (a b c : k) : k :=
  ((Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) ^ h).coeff (2 * h)

private lemma d54 {k : Type*} [Field k] (p h : ℕ) [Fact p.Prime] [CharP k p] (ph : p = 2 * h + 1)
    (G : Pl k) (g0 : G.coeff 0 = 1) (a b c : k) :
    ((G ^ 3 + Polynomial.C a * G ^ 2 * Polynomial.X + Polynomial.C b * G * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X ^ 3) ^ h *
      (G - Polynomial.X * G.derivative)).coeff h = H h a b c := by
  let P : Pl k := Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hdeg : P.natDegree ≤ 3 := by dsimp [P]; compute_degree!
  have hh := d49 p G (P ^ h) (3 * h) g0
    ((Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left h hdeg)).trans (by rw [Nat.mul_comm])) (by omega) (by omega)
  have hpc : d51 G P 3 = G ^ 3 + Polynomial.C a * G ^ 2 * Polynomial.X + Polynomial.C b * G * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X ^ 3 := by
    simp [d51, P, Polynomial.homogenize_add, Polynomial.homogenize_C_mul, Polynomial.homogenize_X, Polynomial.homogenize_C]; ring
  rw [d60 _ _ _ _ hdeg, hpc] at hh
  simpa only [show 3 * h - 2 * h = h by omega, show p - 1 = 2 * h by omega, H, P] using hh

private lemma d23 {k : Type*} [Field k] (p h : ℕ) [Fact p.Prime] [CharP k p] (ph : p = 2 * h + 1) (a b c : k) :
    ((1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X ^ 3) ^ h).coeff h = H h a b c := by
  simpa using d54 p h ph 1 (by simp) a b c

private lemma d53 {k : Type*} [Field k] (p h : ℕ) [Fact p.Prime] [CharP k p] (ph : p = 2 * h + 1) (a b c r : k) :
    H h (a + 3 * r) (b + 2 * a * r + 3 * r ^ 2) (c + b * r + a * r ^ 2 + r ^ 3) = H h a b c := by
  let G : Pl k := 1 + Polynomial.C r * Polynomial.X
  have z := d54 p h ph G (by simp [G]) a b c
  have e : G ^ 3 + Polynomial.C a * G ^ 2 * Polynomial.X + Polynomial.C b * G * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X ^ 3 =
      1 + Polynomial.C (a + 3 * r) * Polynomial.X + Polynomial.C (b + 2 * a * r + 3 * r ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (c + b * r + a * r ^ 2 + r ^ 3) * Polynomial.X ^ 3 := by simp [G, map_ofNat]; ring
  rw [show G - Polynomial.X * G.derivative = 1 by simp [G], mul_one, e, d23 p h ph] at z; exact z

private lemma d45 {k : Type*} [Field k] (p h : ℕ) [Fact p.Prime] [CharP k p] (ph : p = 2 * h + 1) (a b : k) :
    H h (-2 * a) (a ^ 2 - 4 * b) 0 = H h a b 0 := by
  let G : Pl k := 1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2
  let D : Pl k := 1 - Polynomial.C b * Polynomial.X ^ 2
  have z := d54 p h ph G (by simp [G, Polynomial.coeff_zero_eq_eval_zero]) (-2 * a) (a ^ 2 - 4 * b) 0
  have he : G ^ 3 + Polynomial.C (-2 * a) * G ^ 2 * Polynomial.X + Polynomial.C (a ^ 2 - 4 * b) * G * Polynomial.X ^ 2 +
      Polynomial.C (0 : k) * Polynomial.X ^ 3 = G * D ^ 2 := by simp [G, D, map_ofNat]; ring
  rw [he, show G - Polynomial.X * G.derivative = D by simp [G, D]; ring, mul_pow, mul_assoc, ← pow_mul, ← pow_succ, ← ph] at z
  rw [← z, ← d23 p h ph a b 0]; simp only [map_zero, zero_mul, add_zero]
  change (G ^ h * (1 - Polynomial.C b * Polynomial.X ^ 2) ^ p).coeff h = (G ^ h).coeff h
  rw [sub_pow_char, one_pow, mul_sub, mul_one, Polynomial.coeff_sub, mul_pow, ← pow_mul, ← mul_assoc,
    Polynomial.coeff_mul_X_pow', if_neg (by omega), sub_zero]

private lemma d37 (p : ℕ) [Fact p.Prime] (eligible : OeisA3625.A p) : legendreSym p (-7) = -1 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp2 : p ≠ 2 := by rintro rfl; norm_num [OeisA3625.A] at eligible
  have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two eligible.1).mpr hp2
  have h7 : legendreSym 7 p = -1 := by
    rw [legendreSym.mod]; change legendreSym 7 ((p : ℤ) % 7) = -1
    rw [show (p : ℤ) % 7 = ((p % 7 : ℕ) : ℤ) by norm_cast]
    rcases eligible.2 with h | h | h <;> rw [h] <;> norm_num
  have qr := legendreSym.quadratic_reciprocity' (p := 7) (q := p) (by decide) hp2
  norm_cast at qr
  rw [legendreSym.at_neg hp2 7, ZMod.χ₄_eq_neg_one_pow hodd, qr, h7]; norm_num only [Nat.reduceDiv]
  change (-1 : ℤ) ^ (p / 2) * ((-1 : ℤ) ^ (3 * (p / 2)) * (-1)) = -1
  rw [← mul_assoc, ← pow_add, show p / 2 + 3 * (p / 2) = 2 * (2 * (p / 2)) by omega, pow_mul]; norm_num

private def d4 {k : Type*} [CommRing k] (x : k) : Pl k :=
  1 - Polynomial.C (2 * x) * Polynomial.X ^ 2 + Polynomial.X ^ 4

private lemma d21 {R : Type*} [CommRing R] (x : R) :
    (d4 x : PS R) = 1 - C (2 * x) * X ^ 2 + X ^ 4 := by
  simp only [d4, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_C, Polynomial.coe_one, Polynomial.coe_X]

private lemma d46 {k : Type*} [Field k] (p h : ℕ) [Fact p.Prime] [CharP k p]
    (eligible : OeisA3625.A p) (ph : p = 2 * h + 1) (s : k) (hs : s ^ 2 = -7) :
    ((d4 (3 * s)) ^ h).coeff (p - 1) = 0 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num [OeisA3625.A] at eligible
  have hp7 : p ≠ 7 := by rintro rfl; norm_num [OeisA3625.A] at eligible
  have hn (n : ℕ) (hn : n.Prime) (hne : p ≠ n) : (n : k) ≠ 0 :=
    (CharP.cast_eq_zero_iff k p n).not.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq eligible.1 hn).mp hd)
  have ht : (2 : k) ≠ 0 := by simpa using hn 2 (by decide) hp2
  have hseven : (7 : k) ≠ 0 := by simpa using hn 7 (by decide) hp7
  have hs0 : s ≠ 0 := by rintro rfl; simp_all
  have hfour : (4 : k) ≠ 0 := by rw [show (4 : k) = 2 * 2 by ring]; exact mul_ne_zero ht ht
  have hsf : s ^ p = -s := by
    have he := legendreSym.eq_pow p (-7); rw [d37 p eligible, show p / 2 = h by omega] at he
    have hm := congrArg (ZMod.castHom (by rfl : p ∣ p) k) he
    have hc : (-7 : k) ^ h = -1 := by simp only [map_pow, map_intCast] at hm; exact_mod_cast hm.symm
    rw [ph, pow_succ, pow_mul, hs, hc, neg_one_mul]
  let x := 3 * s; let a := (1 - s) / 2; let r := (-3 - s) / 2
  have ha : a ^ 2 = r := by dsimp [a, r]; linear_combination (norm := (field_simp; ring)) (1 / 4 : k) * hs
  have haf : a ^ p = (1 + s) / 2 := by
    change (frobenius k p) ((1 - s) / 2) = _
    rw [map_div₀, map_sub, map_one, map_ofNat, frobenius_def, hsf, sub_neg_eq_add]
  have hd : r ^ h ≠ 1 := fun hr => by
    rw [← ha, ← pow_mul] at hr
    have t : a ^ p = a := by rw [ph, pow_succ, hr, one_mul]
    rw [haf] at t; change (1 + s) / 2 = (1 - s) / 2 at t
    exact hs0 ((mul_eq_zero.mp (by linear_combination (norm := (field_simp; ring)) 2 * t : (2 : k) * s = 0)).resolve_left ht)
  let W := H h (-2 * x) (-4) (8 * x)
  have plus : H h (6 - 2 * x) (8 * (1 - x)) 0 = W := by convert d53 p h ph (-2 * x) (-4) (8 * x) 2 using 2 <;> ring
  have q9 : H h (-6 - 2 * x) (8 * (1 + x)) 0 = W := by convert d53 p h ph (-2 * x) (-4) (8 * x) (-2) using 2 <;> ring
  have hscale (u v : k) : H h (r * u) (r ^ 2 * v) 0 = r ^ h * H h u v 0 := by
    rw [← d23 p h ph, ← d23 p h ph]; simp only [map_zero, zero_mul, add_zero]
    rw [← show (1 + Polynomial.C u * Polynomial.X + Polynomial.C v * Polynomial.X ^ 2).comp (Polynomial.C r * Polynomial.X) =
        1 + Polynomial.C (r * u) * Polynomial.X + Polynomial.C (r ^ 2 * v) * Polynomial.X ^ 2 by simp; ring,
      ← Polynomial.pow_comp, Polynomial.comp_C_mul_X_coeff, mul_comm]
  have he := d45 p h ph (6 - 2 * x) (8 * (1 - x))
  rw [show -2 * (6 - 2 * x) = r * (-6 - 2 * x) by dsimp [r, x]; linear_combination (norm := (field_simp; ring)) -3 * hs,
    show (6 - 2 * x) ^ 2 - 4 * (8 * (1 - x)) = r ^ 2 * (8 * (1 + x)) by dsimp [r, x]; linear_combination (norm := (field_simp; ring)) (-2 * (3 * s + 1)) * hs,
    hscale, plus, q9] at he
  have hW : W = 0 := (mul_eq_zero.mp (by linear_combination he : (r ^ h - 1) * W = 0)).resolve_left (sub_ne_zero.mpr hd)
  have hq0 : H h (-2 * x) 1 0 = 0 := by
    rw [← d45 p h ph, show H h (-2 * (-2 * x)) ((-2 * x) ^ 2 - 4 * 1) 0 = W by convert d53 p h ph (-2 * x) (-4) (8 * x) (2 * x) using 2 <;> ring, hW]
  let G : Pl k := 1 + Polynomial.C (-2 * x) * Polynomial.X + Polynomial.X ^ 2
  have heq : d4 x = Polynomial.expand k 2 G := by dsimp [G, d4]; simp [Polynomial.expand_eq_comp_X_pow]; ring
  rw [show 3 * s = x from rfl, heq, ← map_pow, show p - 1 = 2 * h by omega, Polynomial.coeff_expand_mul' (by decide : 0 < 2)]
  have hh := d23 p h ph (-2 * x) 1 0; rw [hq0] at hh; simpa [G] using hh

private lemma d25 {k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p] (h : ℕ) (ph : p = 2 * h + 1)
    (x : k) (B : PS k) (hsqrt : (d4 x : PS k) * B ^ 2 = 1) (n : ℕ) (hn : p ∣ n + 1) :
    coeff n B = ((d4 x) ^ h).coeff (p - 1) * coeff (n - (p - 1)) (B ^ p) := by
  let A := (d4 x) ^ h
  have hdeg : A.natDegree ≤ 4 * h :=
    (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left h (show (d4 x).natDegree ≤ 4 by unfold d4; compute_degree!))).trans (by rw [Nat.mul_comm])
  have hsplit : B = (A : PS k) * B ^ p := by
    dsimp [A]; rw [ph, pow_succ, pow_mul, ← mul_assoc, Polynomial.coe_pow, ← mul_pow, hsqrt, one_pow, one_mul]
  have hp0 := (Fact.out : p.Prime).ne_zero; have hpos := (Fact.out : p.Prime).pos
  have hle : p - 1 ≤ n := by have := Nat.le_of_dvd (by omega) hn; omega
  conv_lhs => rw [hsplit, coeff_mul]
  rw [Finset.sum_eq_single (p - 1, n - (p - 1))]
  · rw [Polynomial.coeff_coe]
  · intro ab hab hne
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases hd : p ∣ ab.2
    · have hda : p ∣ ab.1 + 1 := by rwa [show n + 1 = (ab.1 + 1) + ab.2 by omega, Nat.dvd_add_left hd] at hn
      have hlarge : 4 * h < ab.1 := by
        by_contra! hb; obtain ⟨d, hd'⟩ := hda
        have hd2 : d < 2 := by by_contra! h2; have := Nat.mul_le_mul_left p h2; omega
        rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
        · simp at hd'
        · rw [mul_one] at hd'; exact hne (Prod.ext (by omega) (by omega))
      simp [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hlarge)]
    · have he : map (frobenius k p) (expand p hp0 B) = B ^ p := MvPowerSeries.map_frobenius_expand p hp0
      rw [← he, coeff_map, coeff_expand_of_not_dvd p hp0 B hd, map_zero, mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)))

private lemma d52 {R : Type*} [CommRing R] (Q : PS R) (hQ : constantCoeff Q = 1) (hu : IsUnit (2 : R)) :
    ∃ B : PS R, constantCoeff B = 1 ∧ Q * B ^ 2 = 1 := by
  obtain ⟨u, hu'⟩ := hu; let v : R := ↑u⁻¹
  have hv : (2 : R) * v = 1 := by rw [← hu']; exact u.mul_inv
  let Z := C (v ^ 2) * (1 - Q); have hz : constantCoeff Z = 0 := by simp [Z, hQ]
  let S := map (Nat.castRingHom R) catalanSeries
  have hcat : S ^ 2 * X + 1 = S := by simpa [S] using congrArg (map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
  let sub := substAlgHom (R := R) (S := R) (HasSubst.of_constantCoeff_zero' hz)
  let T := sub S
  have hT : T ^ 2 * Z + 1 = T := by simpa [T, sub, substAlgHom_X] using congrArg sub hcat
  let Y := 1 - 2 * Z * T
  have hZ : 4 * Z = 1 - Q := by
    have he := congrArg (C (R := R)) (by linear_combination (2 * v + 1) * hv : (4 : R) * v ^ 2 = 1)
    simp only [map_mul, map_pow, map_ofNat, map_one] at he
    dsimp [Z]; rw [map_pow]; linear_combination ((1 : PS R) - Q) * he
  have hs : Y ^ 2 = Q := by dsimp [Y]; linear_combination 4 * Z * hT - hZ
  exact ⟨invOfUnit Y 1, by simp [constantCoeff_invOfUnit], by rw [← hs, ← mul_pow, mul_invOfUnit _ _ (by simp [Y, hz]), one_pow]⟩

end Hasse

-- 3. Unramified quadratic local ring over Z_p

noncomputable section LocalRing

private abbrev d32 (A : Type*) [CommRing A] := QuadraticAlgebra A (-7) 0

private lemma d13 (p : ℕ) [Fact p.Prime] (hp : OeisA3625.A p) : ∀ t : ZMod p, t ^ 2 ≠ -7 + 0 * t := fun t ht =>
  (legendreSym.eq_neg_one_iff p).mp (d37 p hp) ⟨t, by simpa [sq] using ht.symm⟩

private lemma d8 (p : ℕ) [Fact p.Prime] (hp : OeisA3625.A p) : ∀ t : ℚ_[p], t ^ 2 ≠ -7 + 0 * t := by
  intro t ht; simp only [zero_mul, add_zero] at ht
  have hn : ‖t‖ ≤ 1 := by
    have h := congrArg norm ht; rw [norm_pow, norm_neg] at h
    have hb : ‖(7 : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) 7
    nlinarith [norm_nonneg t]
  let z : ℤ_[p] := ⟨t, hn⟩
  have hz : z ^ 2 = -7 := Subtype.ext ht
  have hred := congrArg (PadicInt.toZMod (p := p)) hz
  exact d13 p hp _ (by simpa only [map_pow, map_neg, map_ofNat, zero_mul, add_zero] using hred)

private def d10 {A C : Type*} [CommRing A] [CommRing C] (e : A →+* C) : d32 A →+* d32 C where
  toFun z := ⟨e z.re, e z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [map_ofNat]

private def d62 (p : ℕ) [Fact p.Prime] : d32 ℤ_[p] →+* d32 ℚ_[p] := d10 (PadicInt.Coe.ringHom (p := p))

private lemma d40 (p : ℕ) [Fact p.Prime] : Function.Injective (d62 p) := fun _ _ he =>
  QuadraticAlgebra.ext (Subtype.ext (congrArg QuadraticAlgebra.re he)) (Subtype.ext (congrArg QuadraticAlgebra.im he))

private abbrev d14 (p : ℕ) [Fact p.Prime] := (d62 p).range

private def d5 (p : ℕ) [Fact p.Prime] : d32 ℤ_[p] ≃+* d14 p :=
  RingEquiv.ofLeftInverse (d40 p).hasLeftInverse.choose_spec

private def d50 (p : ℕ) [Fact p.Prime] : d14 p →+* d32 (ZMod p) :=
  (d10 PadicInt.toZMod).comp (d5 p).symm.toRingHom

private lemma d28 (p : ℕ) [Fact p.Prime] (z : d14 p) : d50 p z = 0 ↔ (p : d14 p) ∣ z := by
  have bk (t : ℤ_[p]) : PadicInt.toZMod t = 0 ↔ (p : ℤ_[p]) ∣ t := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  obtain ⟨u, rfl⟩ := (d5 p).surjective z
  change d10 PadicInt.toZMod ((d5 p).symm (d5 p u)) = 0 ↔ _
  rw [RingEquiv.symm_apply_apply]
  constructor
  · intro he
    obtain ⟨r, hr⟩ := (bk _).mp (congrArg QuadraticAlgebra.re he)
    obtain ⟨i, hi⟩ := (bk _).mp (congrArg QuadraticAlgebra.im he)
    refine ⟨d5 p ⟨r, i⟩, ?_⟩
    conv_lhs => rw [show u = (p : d32 ℤ_[p]) * ⟨r, i⟩ by ext <;> simp [hr, hi], map_mul, map_natCast]
  · rintro ⟨w, hw⟩
    have hh : PadicInt.toZMod u.re = 0 ∧ PadicInt.toZMod u.im = 0 := by simpa [d50, d10] using congrArg (d50 p) hw
    exact QuadraticAlgebra.ext hh.1 hh.2

private lemma d20 (p : ℕ) [Fact p.Prime] (hp : OeisA3625.A p) (n : ℕ) (hn : ¬ p ∣ n) :
    let _ : Fact (∀ t : ℚ_[p], t ^ 2 ≠ -7 + 0 * t) := ⟨d8 p hp⟩
    (n : d32 ℚ_[p])⁻¹ ∈ d14 p := by
  let _ : Fact (∀ t : ℚ_[p], t ^ 2 ≠ -7 + 0 * t) := ⟨d8 p hp⟩
  let w : ℤ_[p] := ⟨(n : ℚ_[p])⁻¹, by simp [norm_inv, (Padic.norm_natCast_eq_one_iff (p := p)).mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn)]⟩
  refine ⟨(⟨w, 0⟩ : d32 ℤ_[p]), eq_inv_of_mul_eq_one_left ?_⟩
  ext <;> simp [d62, d10, w]
  change (n : ℚ_[p])⁻¹ * (n : ℚ_[p]) = 1
  exact inv_mul_cancel₀ (by exact_mod_cast (show n ≠ 0 from fun hz => hn (hz ▸ dvd_zero p)))

end LocalRing

-- 4. Formal logarithm, Jacobi addition law, and division polynomials

noncomputable section Jacobi

private def d2 {K : Type*} [Field K] (B : PS K) : PS K := mk fun n => coeff (n - 1) B / (n : K)

private lemma d11 {K : Type*} [Field K] [CharZero K] (B : PS K) :
    derivative K (d2 B) = B := by
  ext n; rw [coeff_derivative, d2, coeff_mk, Nat.add_sub_cancel]; push_cast; field_simp

private def d16 {K : Type*} [Field K] (L : PS K) (h1 : IsUnit (coeff 1 L)) (n : ℕ) :=
  (L.substInvOfIsUnit h1).subst (C (n : K) * L)

private lemma d29 {K : Type*} [Field K] (L : PS K) (h0 : constantCoeff L = 0)
    (h1 : IsUnit (coeff 1 L)) (n : ℕ) :
    constantCoeff (d16 L h1 n) = 0 ∧ L.subst (d16 L h1 n) = C (n : K) * L := by
  have hinner : constantCoeff (C (n : K) * L) = 0 := by simp [h0]
  have hi := HasSubst.of_constantCoeff_zero' hinner
  exact ⟨constantCoeff_subst_eq_zero hinner _ (constantCoeff_substInvOfIsUnit ..), by
    unfold d16; rw [← subst_comp_subst_apply (HasSubst.substInvOfIsUnit L h1) hi, subst_substInvOfIsUnit_right L h0 h1, subst_X hi]⟩

private def jq {A : Type*} [CommRing A] (x t : A) := 1 - 2 * x * t ^ 2 + t ^ 4
private def d7 {A : Type*} [CommRing A] (x t : A) := 2 * t ^ 3 - 2 * x * t
private def d22 {A : Type*} [CommRing A] (u v z w : A) := u * w + z * v
private def d3 {A : Type*} [CommRing A] (u z : A) := 1 - u ^ 2 * z ^ 2
private def d15 {A : Type*} [CommRing A] (x u v z w : A) :=
  (v * w + z * d7 x u) * d3 u z + 2 * u * z ^ 2 * v * d22 u v z w

private structure Arc {K : Type*} [Field K] (x : K) (B : PS K) (n : K) (u v : PS K) : Prop where
  zero : constantCoeff u = 0
  one : constantCoeff v = 1
  curve : v ^ 2 = jq (C x) u
  speed : derivative K u = C n * v * B

private lemma Arc.ordinate {K : Type*} [Field K] [CharZero K] {x n : K} {B u v : PS K} (a : Arc x B n u v) :
    derivative K v = C n * d7 (C x) u * B := by
  have hd := congrArg (derivative K) a.curve
  have d2 : derivative K (2 : PS K) = 0 := by rw [show (2 : PS K) = C (2 : K) by rw [map_ofNat]]; exact derivative_C
  simp [jq, d2, Derivation.leibniz, smul_eq_mul, a.speed] at hd
  have hv : v ≠ 0 := fun h => by simpa [h] using a.one
  have h2 : (2 : PS K) ≠ 0 := fun h => by have := congrArg constantCoeff h; norm_num [map_ofNat] at this
  apply mul_left_cancel₀ (mul_ne_zero h2 hv); unfold d7; linear_combination hd

private lemma Arc.add {K : Type*} [Field K] [CharZero K] {x n m : K} {B u v z w : PS K}
    (a : Arc x B n u v) (b : Arc x B m z w) :
    Arc x B (n + m) (d22 u v z w * (d3 u z)⁻¹) (d15 (C x) u v z w * ((d3 u z)⁻¹) ^ 2) := by
  have hD : constantCoeff (d3 u z) = 1 := by simp [d3, a.zero, b.zero]
  have hi := PowerSeries.mul_inv_cancel (d3 u z) (by rw [hD]; exact one_ne_zero)
  have hc : (d15 (C x) u v z w) ^ 2 = (d3 u z) ^ 4 - 2 * C x * (d22 u v z w) ^ 2 * (d3 u z) ^ 2 + (d22 u v z w) ^ 4 := by
    have hu := a.curve; have hz := b.curve; unfold d15 d7 d3 d22; unfold jq at hu hz; grind
  have hs : d15 (C x) u v z w = d15 (C x) z w u v := by
    have hu := a.curve; have hz := b.curve; unfold d15 d3 d22 d7; unfold jq at hu hz
    linear_combination 2 * u * z ^ 3 * hu - 2 * z * u ^ 3 * hz
  refine ⟨by simp [d22, a.zero, b.zero], by simp [d15, d22, d7, constantCoeff_inv, hD, a.zero, a.one, b.zero, b.one], ?_, ?_⟩
  · unfold jq
    calc _ = (d15 (C x) u v z w) ^ 2 * ((d3 u z)⁻¹) ^ 4 := by ring
      _ = _ := by
        rw [hc]
        linear_combination (1 + d3 u z * (d3 u z)⁻¹ + (d3 u z * (d3 u z)⁻¹) ^ 2 +
          (d3 u z * (d3 u z)⁻¹) ^ 3 - 2 * C x * (d22 u v z w) ^ 2 * ((d3 u z)⁻¹) ^ 2 * (1 + d3 u z * (d3 u z)⁻¹)) * hi
  · rw [map_add]; simp only [Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_inv']
    have dnum : derivative K (d22 u v z w) = C n * B * (v * w + z * d7 (C x) u) + C m * B * (w * v + u * d7 (C x) z) := by
      simp [d22, Derivation.leibniz, smul_eq_mul, a.speed, b.speed, a.ordinate, b.ordinate]; ring
    have dden : derivative K (d3 u z) = -(C n * B * (2 * u * z ^ 2 * v) + C m * B * (2 * z * u ^ 2 * w)) := by
      simp [d3, Derivation.leibniz, smul_eq_mul, a.speed, b.speed]; ring
    rw [dnum, dden]
    have ea : d15 (C x) u v z w = (v * w + z * d7 (C x) u) * d3 u z + 2 * u * z ^ 2 * v * d22 u v z w := rfl
    have eb : d15 (C x) u v z w = (w * v + u * d7 (C x) z) * d3 u z + 2 * z * u ^ 2 * w * d22 u v z w := by
      rw [hs]; simp only [d15, d3, d22]; ring
    linear_combination -(C n * B * ((d3 u z)⁻¹) ^ 2) * ea - (C m * B * ((d3 u z)⁻¹) ^ 2) * eb -
      (C n * B * (v * w + z * d7 (C x) u) + C m * B * (w * v + u * d7 (C x) z)) * (d3 u z)⁻¹ * hi

private lemma d31 {K : Type*} [Field K] [CharZero K] {x : K} (B : PS K) (h0 : constantCoeff B = 1)
    (hb : jq (C x) (X : PS K) * B ^ 2 = 1) (h1 : IsUnit (coeff 1 (d2 B))) :
    let f := d16 (d2 B) h1
    f 1 = X ∧ ∀ m : ℕ, (f (2 * m)) ^ 2 * (1 - (f m) ^ 4) ^ 2 = 4 * (f m) ^ 2 * jq (C x) (f m) ∧
      f (2 * m + 1) * X * (1 - (f (m + 1)) ^ 2 * (f m) ^ 2) = (f (m + 1)) ^ 2 - (f m) ^ 2 := by
  let L := d2 B; let f := d16 L h1
  have hl0 : constantCoeff L = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [L, d2]
  have hsub1 {u : PS K} (hu : constantCoeff u = 0) : constantCoeff (B.subst u) = 1 := by
    have h := constantCoeff_subst_eq_zero hu (B - 1) (by simp [h0])
    rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero' hu), map_sub, map_one, map_sub, map_one, sub_eq_zero] at h
    simpa only [coe_substAlgHom, constantCoeff.eq_def] using h
  have hsubq {u : PS K} (hu : constantCoeff u = 0) : jq (C x) u * (B.subst u) ^ 2 = 1 := by
    let φ := substAlgHom (R := K) (HasSubst.of_constantCoeff_zero' hu)
    have h := congrArg φ hb
    have hx : φ (X : PS K) = u := substAlgHom_X _
    have hc : φ (C x) = C x := by simpa only [φ, coe_substAlgHom, C, constantCoeff.eq_def] using subst_C (a := u) x
    simp only [jq, map_sub, map_one, map_add, map_pow, map_mul, map_ofNat, hx, hc] at h
    simpa only [φ, coe_substAlgHom, jq] using h
  have q1 {n : ℕ} {u v : PS K} (a : Arc x B (n : K) u v) : u = f n := by
    have hnorm : v * (B.subst u) = 1 := by
      rcases sq_eq_one_iff.mp (by rw [mul_pow, a.curve, hsubq a.zero] : (v * B.subst u) ^ 2 = 1) with ht | ht
      · exact ht
      · have hh := congrArg constantCoeff ht
        rw [map_mul, a.one, hsub1 a.zero, map_neg, map_one, one_mul] at hh
        exact absurd hh (by norm_num : (1 : K) ≠ -1)
    have hlog : L.subst u = C (n : K) * L := by
      refine derivative.ext ?_ (by rw [map_mul, hl0, mul_zero]; exact constantCoeff_subst_eq_zero a.zero _ hl0)
      rw [derivative_subst (HasSubst.of_constantCoeff_zero' a.zero)]
      simp only [L, Derivation.leibniz, smul_eq_mul, derivative_C, mul_zero, add_zero, d11, a.speed]
      linear_combination C (n : K) * B * hnorm
    have hi := HasSubst.of_constantCoeff_zero' a.zero
    change u = (L.substInvOfIsUnit h1).subst (C (n : K) * L)
    rw [← hlog, ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hl0) hi, subst_substInvOfIsUnit_left L hl0 h1, subst_X hi]
  have harc (n : ℕ) : ∃ v, Arc x B (n : K) (f n) v := by
    obtain ⟨hu, hm⟩ := d29 L hl0 h1 n
    change constantCoeff (f n) = 0 at hu; change L.subst (f n) = C (n : K) * L at hm
    let v := jq (C x) (f n) * (B.subst (f n))
    have q6 : v * (B.subst (f n)) = 1 := by dsimp [v]; rw [mul_assoc, ← sq, hsubq hu]
    refine ⟨v, hu, by simp [v, jq, hu, hsub1 hu], by linear_combination jq (C x) (f n) * hsubq hu, ?_⟩
    have hd := congrArg (derivative K) hm
    rw [derivative_subst (HasSubst.of_constantCoeff_zero' hu)] at hd
    simp only [L, d11, Derivation.leibniz, smul_eq_mul, derivative_C, mul_zero, add_zero] at hd
    linear_combination v * hd - derivative K (f n) * q6
  have aX : Arc x B ((1 : ℕ) : K) (X : PS K) (jq (C x) X * B) :=
    ⟨by simp, by simp [jq, h0], by linear_combination jq (C x) (X : PS K) * hb, by simp; rw [mul_assoc, ← sq, hb]⟩
  have e1 : f 1 = X := (q1 aX).symm
  refine ⟨e1, fun m => ?_⟩
  obtain ⟨w, b⟩ := harc m; obtain ⟨y, c⟩ := harc (m + 1)
  have bneg : Arc x B (-(m : K)) (-f m) w := ⟨by simp [b.zero], b.one, by rw [b.curve]; unfold jq; ring, by simp [b.speed]⟩
  have add := b.add b; rw [show (m : K) + m = ((2 * m : ℕ) : K) by push_cast; ring] at add
  have plus := c.add b; rw [show ((m + 1 : ℕ) : K) + m = ((2 * m + 1 : ℕ) : K) by push_cast; ring] at plus
  have q9 := c.add bneg; rw [show ((m + 1 : ℕ) : K) + -(m : K) = ((1 : ℕ) : K) by push_cast; ring] at q9
  constructor
  · have hi := PowerSeries.mul_inv_cancel (d3 (f m) (f m)) (by simp [d3, b.zero])
    have he : f (2 * m) * d3 (f m) (f m) = 2 * f m * w := by rw [← q1 add]; unfold d22; linear_combination 2 * f m * w * hi
    change (f (2 * m)) ^ 2 * (1 - (f m) ^ 4) ^ 2 = 4 * (f m) ^ 2 * jq (C x) (f m)
    rw [show 1 - (f m) ^ 4 = d3 (f m) (f m) by unfold d3; ring, ← mul_pow, he, ← b.curve]; ring
  · have hi := PowerSeries.mul_inv_cancel (d3 (f (m + 1)) (f m)) (by simp [d3, c.zero, b.zero])
    have e : d22 (f (m + 1)) y (f m) w * d22 (f (m + 1)) y (-f m) w = ((f (m + 1)) ^ 2 - (f m) ^ 2) * d3 (f (m + 1)) (f m) := by
      have eu := c.curve; have ez := b.curve; unfold d22 d3; unfold jq at eu ez; linear_combination (f (m + 1)) ^ 2 * ez - (f m) ^ 2 * eu
    change f (2 * m + 1) * X * (1 - (f (m + 1)) ^ 2 * (f m) ^ 2) = (f (m + 1)) ^ 2 - (f m) ^ 2
    rw [← q1 plus, ← e1, ← q1 q9, show d3 (f (m + 1)) (-f m) = d3 (f (m + 1)) (f m) by unfold d3; ring]
    calc _ = d22 (f (m + 1)) y (f m) w * d22 (f (m + 1)) y (-f m) w * (d3 (f (m + 1)) (f m))⁻¹ *
          (d3 (f (m + 1)) (f m) * (d3 (f (m + 1)) (f m))⁻¹) := by unfold d3; ring
      _ = _ := by rw [e, hi, mul_one, mul_assoc, hi, mul_one]

-- Division polynomial reciprocity

private structure Form (R : Type*) [CommRing R] (d : ℕ) where
  val : Pl R
  bound : val.natDegree ≤ d

namespace Form
variable {R : Type*} [CommRing R] {d e : ℕ}
lemma ext {a b : Form R d} (h : a.val = b.val) : a = b := by cases a; cases b; congr
def rev (a : Form R d) : Form R d := ⟨a.val.reflect d, Polynomial.natDegree_reflect_le.trans (max_le le_rfl a.bound)⟩
def mul (a : Form R d) (b : Form R e) : Form R (d + e) := ⟨a.val * b.val, Polynomial.natDegree_mul_le.trans (Nat.add_le_add a.bound b.bound)⟩
def add (a b : Form R d) : Form R d := ⟨a.val + b.val, (Polynomial.natDegree_add_le ..).trans (max_le a.bound b.bound)⟩
def sub (a b : Form R d) : Form R d := ⟨a.val - b.val, (Polynomial.natDegree_sub_le ..).trans (max_le a.bound b.bound)⟩
def scale (c : R) (a : Form R d) : Form R d := ⟨Polynomial.C c * a.val, (Polynomial.natDegree_C_mul_le ..).trans a.bound⟩
def X : Form R 1 := ⟨Polynomial.X, Polynomial.natDegree_X_le⟩
def one (d : ℕ) : Form R d := ⟨1, by simp⟩
@[local simp] lemma rev_rev (a : Form R d) : a.rev.rev = a := ext Polynomial.reflect_reflect
@[local simp] lemma rev_mul (a : Form R d) (b : Form R e) : (a.mul b).rev = a.rev.mul b.rev := ext (Polynomial.reflect_mul _ _ a.bound b.bound)
@[local simp] lemma rev_add (a b : Form R d) : (a.add b).rev = a.rev.add b.rev := ext (Polynomial.reflect_add ..)
@[local simp] lemma rev_sub (a b : Form R d) : (a.sub b).rev = a.rev.sub b.rev := ext (Polynomial.reflect_sub ..)
@[local simp] lemma rev_scale (c : R) (a : Form R d) : (a.scale c).rev = a.rev.scale c := ext (Polynomial.reflect_C_mul ..)
@[local simp] lemma rev_X : (X : Form R 1).rev = one 1 := ext Polynomial.reflect_one_X
@[local simp] lemma rev_one : (one 1 : Form R 1).rev = X := by rw [← rev_X, rev_rev]
end Form

private def ev {R K : Type*} [CommRing R] [Field K] (ι : R →+* K) : Pl R →+* PS K :=
  Polynomial.eval₂RingHom (C.comp ι) (X ^ 2)

private def d35 {R K : Type*} [CommRing R] [Field K] (ι : R →+* K) (f : PS K) (d : ℕ) :=
  ∃ u v : Form R d, v.val.eval 0 = 1 ∧ (u.rev = v ∨ u.rev.val = -v.val) ∧ f * ev ι v.val = X * ev ι u.val

private def d44 {R : Type*} [CommRing R] {d : ℕ} (a : Form R d × Form R d) (even : Bool) : Prop :=
  if even then a.1.rev = a.1 ∧ a.2.rev = a.2 else a.1.rev = a.2 ∧ a.2.rev = a.1

private structure Rep {R K : Type*} [CommRing R] [Field K] (ι : R →+* K) (u : PS K) (d : ℕ) (even : Bool) (a : Form R d × Form R d) : Prop where
  normal : a.1.val.eval 0 = 0 ∧ a.2.val.eval 0 = 1
  q4 : d44 a even
  equation : u ^ 2 * ev ι a.2.val = ev ι a.1.val

set_option maxHeartbeats 600000 in
private lemma d24 {R K : Type*} [CommRing R] [Field K] (ι : R →+* K) (x : R)
    (f : ℕ → PS K) (h1 : f 1 = X)
    (rec : ∀ m : ℕ, (f (2 * m)) ^ 2 * (1 - (f m) ^ 4) ^ 2 = 4 * (f m) ^ 2 * jq (C (ι x)) (f m) ∧
      f (2 * m + 1) * X * (1 - (f (m + 1)) ^ 2 * (f m) ^ 2) = (f (m + 1)) ^ 2 - (f m) ^ 2)
    (n : ℕ) (hn : 0 < n) (hodd : n % 2 = 1) : d35 ι (f n) (n ^ 2 / 2) := by
  have q3 {d : ℕ} (u v : Form R d) {g : PS K} (hv : v.val.eval 0 = 1)
      (hr : u.rev = v ∨ u.rev.val = -v.val) (eqn : g * ev ι v.val = X * ev ι u.val) :
      Rep ι g (1 + (d + d)) false (Form.X.mul (u.mul u), (Form.one 1).mul (v.mul v)) := by
    have ht : (X : PS K) ^ 2 = ev ι Polynomial.X := by simp [ev]
    refine ⟨by simp [Form.X, Form.one, Form.mul, hv], ?_, ?_⟩
    · change (Form.X.mul (u.mul u)).rev = (Form.one 1).mul (v.mul v) ∧ ((Form.one 1).mul (v.mul v)).rev = Form.X.mul (u.mul u)
      suffices hi : (Form.X.mul (u.mul u)).rev = (Form.one 1).mul (v.mul v) from ⟨hi, by rw [← hi, Form.rev_rev]⟩
      simp only [Form.rev_mul, Form.rev_X]
      rcases hr with hr | hr
      · rw [hr]
      · apply Form.ext; dsimp only [Form.mul]; rw [hr]; ring
    · simp only [Form.mul, Form.one, Form.X, map_mul, one_mul, ← ht]
      linear_combination (g * ev ι v.val + X * ev ι u.val) * eqn
  have hall (m : ℕ) : 0 < m → (∃ a : Form R (m ^ 2) × Form R (m ^ 2), Rep ι (f m) (m ^ 2) (decide (m % 2 = 0)) a) ∧
      (m % 2 = 1 → d35 ι (f m) (m ^ 2 / 2)) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases base : m = 1
      · subst m
        have hc : d35 ι (f 1) 0 := ⟨Form.one 0, Form.one 0, by simp [Form.one],
          Or.inl (Form.ext (by simp [Form.one, Form.rev, Polynomial.reflect_one])), by simp [Form.one, h1]⟩
        obtain ⟨u, v, hv, hr, eqn⟩ := id hc; exact ⟨⟨_, q3 u v hv hr eqn⟩, fun _ => hc⟩
      let k := m / 2
      obtain ⟨⟨b, rb⟩, _⟩ := ih k (by omega) (by omega)
      by_cases hev : m % 2 = 0
      · have hm' : m = 2 * k := by dsimp [k]; omega
        have len : (k ^ 2 + k ^ 2) + (k ^ 2 + k ^ 2) = m ^ 2 := by rw [hm']; ring
        let n2 := b.1.mul b.1; let v2 := b.2.mul b.2; let nv := b.1.mul b.2
        let dbl : Form R ((k ^ 2 + k ^ 2) + (k ^ 2 + k ^ 2)) × Form R ((k ^ 2 + k ^ 2) + (k ^ 2 + k ^ 2)) :=
          (((nv.mul ((v2.sub (nv.scale (2 * x))).add n2)).scale 4), (v2.sub n2).mul (v2.sub n2))
        have rdbl : Rep ι (f (2 * k)) _ true dbl := by
          obtain ⟨⟨hn1, hd1⟩, hm1, heq1⟩ := rb
          refine ⟨by simp [dbl, n2, v2, nv, Form.scale, Form.mul, Form.sub, Form.add, hn1, hd1], ?_, ?_⟩
          · cases hpar : decide (k % 2 = 0) <;>
              simp only [d44, hpar, Bool.false_eq_true, if_false, if_true] at hm1 ⊢ <;>
              obtain ⟨h1', h2'⟩ := hm1 <;> simp only [dbl, n2, v2, nv, Form.rev_scale, Form.rev_mul, Form.rev_sub, Form.rev_add, h1', h2'] <;>
              constructor <;> first | trivial | (apply Form.ext; dsimp [Form.mul, Form.sub, Form.add, Form.scale]; ring)
          · have ec (c : R) : ev ι (Polynomial.C c) = C (ι c) := by simp [ev]
            simp only [dbl, n2, v2, nv, Form.mul, Form.add, Form.sub, Form.scale, map_mul, map_add, map_sub, ec, ← heq1, map_ofNat]
            have hrec := (rec k).1; unfold jq at hrec; linear_combination (ev ι b.2.val) ^ 4 * hrec
        rw [← hm'] at rdbl
        refine ⟨?_, by omega⟩
        rw [← len]; simp only [hev, decide_true]; exact ⟨dbl, rdbl⟩
      · have hm' : m = 2 * k + 1 := by dsimp [k]; omega
        obtain ⟨⟨a, ra⟩, _⟩ := ih (k + 1) (by omega) (by omega)
        have hpar : decide (k % 2 = 0) = !(decide ((k + 1) % 2 = 0)) := by
          by_cases h : k % 2 = 0 <;> simp [h, show (k + 1) % 2 = 0 ↔ ¬ k % 2 = 0 by omega]
        rw [hpar] at rb
        have he : m ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by rw [hm']; ring
        have len : (k + 1) ^ 2 + k ^ 2 = 1 + m ^ 2 / 2 := by
          have : (k + 1) ^ 2 + k ^ 2 = 1 + (2 * k ^ 2 + 2 * k) := by ring
          omega
        let diff : Form R ((k + 1) ^ 2 + k ^ 2) × Form R ((k + 1) ^ 2 + k ^ 2) :=
          ((a.1.mul b.2).sub (a.2.mul b.1), (a.2.mul b.2).sub (a.1.mul b.1))
        have q14 : diff.1.rev = diff.2 ∨ diff.1.rev.val = -diff.2.val := by
          obtain ⟨_, hma, _⟩ := ra; obtain ⟨_, hmb, _⟩ := rb
          cases hj : decide ((k + 1) % 2 = 0) <;>
            simp only [d44, hj, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] at hma hmb <;>
            obtain ⟨ha1, ha2⟩ := hma <;> obtain ⟨hb1, hb2⟩ := hmb <;>
            simp only [diff, Form.rev_sub, Form.rev_mul, ha1, ha2, hb1, hb2]
          · exact Or.inl trivial
          · right; dsimp [Form.sub]; ring
        have q2 : diff.1.val.eval 0 = 0 ∧ diff.2.val.eval 0 = 1 ∧ f (2 * k + 1) * X * ev ι diff.2.val = ev ι diff.1.val := by
          obtain ⟨⟨an, ad⟩, _, aeq⟩ := ra; obtain ⟨⟨bn, bd⟩, _, beq⟩ := rb
          simp only [diff, Form.sub, Form.mul, Polynomial.eval_sub, Polynomial.eval_mul, an, ad, bn, bd,
            zero_mul, mul_zero, one_mul, sub_zero, map_sub, map_mul, ← aeq, ← beq]
          exact ⟨trivial, trivial, by linear_combination ev ι a.2.val * ev ι b.2.val * (rec k).2⟩
        have hc : d35 ι (f m) (m ^ 2 / 2) := by
          have hstrip {kd ld : ℕ} (p1 p2 : Form R kd) (hlen : kd = 1 + ld) (an : p1.val.eval 0 = 0) (ad : p2.val.eval 0 = 1)
              (eqn : f (2 * k + 1) * X * ev ι p2.val = ev ι p1.val) (hr : p1.rev = p2 ∨ p1.rev.val = -p2.val) :
              d35 ι (f (2 * k + 1)) ld := by
            subst kd
            let U : Form R ld := ⟨p1.val.divX, by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; have := p1.bound; omega⟩
            have haU : p1.val = Polynomial.X * U.val := by
              simpa [U, Polynomial.coeff_zero_eq_eval_zero, an] using (Polynomial.X_mul_divX_add p1.val).symm
            have erev : p1.rev.val = U.rev.val := by
              change Polynomial.reflect (1 + ld) p1.val = Polynomial.reflect ld U.val
              rw [haU, Polynomial.reflect_mul _ _ Polynomial.natDegree_X_le U.bound, Polynomial.reflect_one_X, one_mul]
            have hUV : ∃ V : Form R ld, V.val = p2.val ∧ (U.rev = V ∨ U.rev.val = -V.val) := by
              rcases hr with hp | hneg
              · exact ⟨U.rev, erev.symm.trans (congrArg Form.val hp), Or.inl rfl⟩
              · have hv : U.rev.val = -p2.val := erev.symm.trans hneg
                exact ⟨⟨p2.val, by rw [← neg_neg p2.val, ← hv, Polynomial.natDegree_neg]; exact U.rev.bound⟩, rfl, Or.inr hv⟩
            obtain ⟨V, hV, hrev⟩ := hUV
            refine ⟨U, V, hV ▸ ad, hrev, mul_left_cancel₀ (PowerSeries.X_ne_zero (R := K)) ?_⟩
            have hx : ev ι Polynomial.X = (X : PS K) ^ 2 := by simp [ev]
            rw [haU, map_mul, hx] at eqn
            rw [hV]; calc X * (f (2 * k + 1) * ev ι p2.val) = f (2 * k + 1) * X * ev ι p2.val := by ring
              _ = X ^ 2 * ev ι U.val := eqn
              _ = X * (X * ev ι U.val) := by ring
          have hc' := hstrip diff.1 diff.2 len q2.1 q2.2.1 q2.2.2 q14
          rwa [← hm'] at hc'
        obtain ⟨u, v, hv, hr, eqn⟩ := id hc
        have ex : ∃ a : Form R (1 + (m ^ 2 / 2 + m ^ 2 / 2)) × Form R (1 + (m ^ 2 / 2 + m ^ 2 / 2)), Rep ι (f m) _ false a := ⟨_, q3 u v hv hr eqn⟩
        rw [← show m ^ 2 = 1 + (m ^ 2 / 2 + m ^ 2 / 2) by omega] at ex
        exact ⟨by simpa [hev] using ex, fun _ => hc⟩
  exact (hall n hn).2 hodd

set_option maxHeartbeats 500000 in
private lemma d33 {K : Type*} [Field K] [CharZero K] (R : Subring K) {p : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (odd : p % 2 = 1) (units : ∀ n : ℕ, ¬ p ∣ n → (n : K)⁻¹ ∈ R)
    (x : R) (B : PS R) (B0 : constantCoeff B = 1) (BE : (d4 x : PS R) * B ^ 2 = 1)
    (f : PS K) (f0 : constantCoeff f = 0)
    (hm : (d2 (map R.subtype B)).subst f = C (p : K) * d2 (map R.subtype B))
    (low : ∀ n < p ^ 2, ∃ a : R, coeff n f = (p : K) * (a : K)) :
    (p : R) ^ 4 ∣ (coeff (p ^ 2 - 1) B) ^ 2 - (p : R) ^ 2 := by
  let b := map R.subtype B; let L := d2 b
  have hB0 : constantCoeff b = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [b, coeff_zero_eq_constantCoeff_apply, B0]
  have hL0 : constantCoeff L = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [L, d2]
  have hL1 : coeff 1 L = 1 := by simp [L, d2, coeff_zero_eq_constantCoeff_apply, hB0]
  have h1 : IsUnit (coeff 1 L) := hL1 ▸ isUnit_one
  have hq : jq (C (R.subtype x)) X * b ^ 2 = 1 := by
    rw [d21] at BE; have h := congrArg (map R.subtype) BE
    simp only [map_mul, map_add, map_sub, map_C, map_pow, map_X, map_one] at h
    simpa only [b, jq, map_mul, map_ofNat] using h
  let F := d16 L h1
  have hf : F p = f := by
    change (L.substInvOfIsUnit h1).subst (C (p : K) * L) = f
    rw [← hm, ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hL0) (HasSubst.of_constantCoeff_zero' f0),
      subst_substInvOfIsUnit_left L hL0 h1, subst_X (HasSubst.of_constantCoeff_zero' f0)]
  obtain ⟨one, rec⟩ := d31 b hB0 hq h1
  have hc := d24 R.subtype x F one rec p (by omega) odd; rw [hf] at hc
  have hd2 : 2 * (p ^ 2 / 2) + 1 = p ^ 2 := by
    have : p ^ 2 = 2 * (2 * (p / 2) ^ 2 + 2 * (p / 2)) + 1 := by
      conv_lhs => rw [show p = 2 * (p / 2) + 1 by omega]
      ring
    omega
  obtain ⟨u, v, hv0', hr, eqn⟩ := hc
  let U := Polynomial.X * Polynomial.expand R 2 u.val; let V := Polynomial.expand R 2 v.val
  have hv0 : coeff 0 (V : PS R) = 1 := by
    rw [Polynomial.coeff_coe, show V = Polynomial.expand R 2 v.val from rfl, Polynomial.coeff_expand (by decide),
      if_pos (dvd_zero _), Nat.zero_div, Polynomial.coeff_zero_eq_eval_zero, hv0']
  have hv1 : constantCoeff (V : PS R) = 1 := by rwa [← coeff_zero_eq_constantCoeff_apply]
  let g := (U : PS R) * (V : PS R).invOfUnit 1
  have hgV : g * (V : PS R) = (U : PS R) := by rw [show g = _ from rfl, mul_assoc, invOfUnit_mul _ _ hv1, mul_one]
  have hev_exp (P : Pl R) : ev R.subtype P = map R.subtype (Polynomial.expand R 2 P : PS R) := by
    induction P using Polynomial.induction_on' with
    | add _ _ ha hb => simp only [map_add, Polynomial.coe_add, ha, hb]
    | monomial _ _ => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [ev, Polynomial.expand_eq_comp_X_pow]
  have hm_g : map R.subtype g = f := by
    have he : f * map R.subtype (V : PS R) = map R.subtype (U : PS R) := by
      simpa only [U, V, Polynomial.coe_mul, Polynomial.coe_X, map_mul, map_X, ← hev_exp] using eqn
    have hv' : map R.subtype (V : PS R) ≠ 0 := fun hz => by
      have := congrArg (coeff 0) hz; rw [coeff_map, hv0, map_one] at this; simp at this
    exact mul_right_cancel₀ hv' (by rw [← map_mul, hgV, he])
  have hlo (i : ℕ) (hi : i < p ^ 2) : (p : R) ∣ coeff i g := by
    obtain ⟨a, ha⟩ := low i hi; refine ⟨a, Subtype.ext ?_⟩
    rw [← hm_g, coeff_map] at ha; exact ha
  have hU (i : ℕ) (hi : i < p ^ 2) : (p : R) ∣ U.coeff i := by
    rw [← Polynomial.coeff_coe, ← hgV, coeff_mul]
    exact Finset.dvd_sum fun ab hab => dvd_mul_of_dvd_left (hlo _ (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab; omega)) _
  have q11 (j : ℕ) : U.coeff (2 * j + 1) = u.val.coeff j := by
    rw [show U = _ from rfl, Polynomial.coeff_X_mul, Polynomial.coeff_expand_mul' (by decide)]
  have q4 (j : ℕ) (hj : j ≤ p ^ 2 / 2) : u.val.coeff (p ^ 2 / 2 - j) = v.val.coeff j ∨ u.val.coeff (p ^ 2 / 2 - j) = -v.val.coeff j := by
    rcases hr with ht | ht
    · left; simpa [Form.rev, Polynomial.revAt_le hj] using congrArg (fun t : Form R (p ^ 2 / 2) => t.val.coeff j) ht
    · right; simpa [Form.rev, Polynomial.revAt_le hj] using congrArg (fun t : Pl R => t.coeff j) ht
  have hpos (j : ℕ) (hj : 0 < j) (hle : j ≤ p ^ 2) : (p : R) ∣ coeff j (V : PS R) := by
    rw [Polynomial.coeff_coe, show V = _ from rfl, Polynomial.coeff_expand (by decide)]
    split_ifs with hev
    · have hh := hU (2 * (p ^ 2 / 2 - j / 2) + 1) (by omega); rw [q11] at hh
      rcases q4 (j / 2) (by omega) with ht | ht <;> simpa [ht] using hh
    · exact dvd_zero _
  have htop : (coeff (p ^ 2) (g * (V : PS R))) ^ 2 = 1 := by
    rw [hgV, Polynomial.coeff_coe, ← hd2, q11]
    have he := q4 0 (Nat.zero_le _); rw [Nat.sub_zero, Polynomial.coeff_zero_eq_eval_zero, hv0'] at he
    rcases he with he | he <;> simp [he]
  have hg0 : constantCoeff g = 0 := R.subtype_injective (by
    have := congrArg (coeff 0) hm_g; rw [coeff_map, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, f0] at this; simpa using this)
  let c := fun n : ℕ => coeff (n - 1) B
  have he := d12 L f (p : K) f0 (by rwa [coeff_zero_eq_constantCoeff_apply]) hL1 hm (p ^ 2)
  rw [← hm_g] at he
  simp only [show ∀ n, coeff n L = (c n : K) / (n : K) by intro n; simp [L, b, c, d2],
    ← map_pow, coeff_map, Subring.coe_subtype, div_mul_eq_mul_div] at he
  have hlog := d26 R hp units g (V : PS R) c hlo hg0 hpos hv0 (by rw [← he]; push_cast; field_simp)
  obtain ⟨k, hk⟩ := hlog
  refine ⟨2 * coeff (p ^ 2) (g * (V : PS R)) * k + (p : R) ^ 2 * k ^ 2, ?_⟩
  have hce : coeff (p ^ 2 - 1) B = coeff (p ^ 2) (g * (V : PS R)) * p + (p : R) ^ 3 * k := by
    change c (p ^ 2) = _; linear_combination hk
  rw [hce]; linear_combination (p : R) ^ 2 * htop

end Jacobi

-- 5. Legendre generating function and Clausen square identity

noncomputable section Clausen

private def d6 {K : Type*} [Field K] (x : K) : ℕ → K
  | 0 => 1
  | 1 => x
  | n + 2 => (((2 * (n : K) + 3) * x) * d6 x (n + 1) - ((n : K) + 1) * d6 x n) / ((n : K) + 2)

private lemma d36 {K : Type*} [Field K] [CharZero K] (x : K) (B : PS K)
    (h0 : constantCoeff B = 1) (hq : jq (C x) X * B ^ 2 = 1) (n : ℕ) : coeff (2 * n) B = d6 x n := by
  let D := X * derivative K B
  have hd := congrArg (derivative K) hq
  have d2 : derivative K (2 : PS K) = 0 := by rw [show (2 : PS K) = C (2 : K) by rw [map_ofNat]]; exact derivative_C
  simp [jq, Derivation.leibniz, smul_eq_mul, d2] at hd
  have hB : B ≠ 0 := fun he => by simp [he] at h0
  have h2 : (2 : PS K) ≠ 0 := fun he => by have := congrArg constantCoeff he; norm_num [map_ofNat] at this
  have h : D + X ^ 4 * (D + C (2 : K) * B) = C (2 * x) * (X ^ 2 * (D + B)) := by
    apply mul_left_cancel₀ (mul_ne_zero h2 hB); dsimp [D]; rw [map_mul, map_ofNat]; linear_combination X * hd
  have hD (i : ℕ) : coeff i D = (i : K) * coeff i B := by
    cases i with
    | zero => simp [D, coeff_zero_eq_constantCoeff_apply]
    | succ i => rw [show D = X ^ 1 * derivative K B by simp [D], coeff_X_pow_mul, coeff_derivative]; push_cast; ring
  induction n using Nat.twoStepInduction with
  | zero => simpa [d6, coeff_zero_eq_constantCoeff_apply] using h0
  | one =>
    have e := congrArg (coeff 2) h
    simp only [map_add, coeff_C_mul, coeff_X_pow_mul', show ¬ 4 ≤ 2 by decide, if_false, show 2 ≤ 2 by decide, if_true,
      Nat.sub_self, hD, Nat.cast_zero, zero_add, add_zero, Nat.cast_ofNat, coeff_zero_eq_constantCoeff_apply, h0, mul_one] at e
    change coeff 2 B = x; linear_combination e / 2
  | more n ha hb =>
    rw [d6, eq_div_iff (by exact_mod_cast (by omega : n + 2 ≠ 0)), ← ha, ← hb]
    have e := congrArg (coeff (2 * n + 4)) h
    simp only [map_add, coeff_C_mul, coeff_X_pow_mul', show 4 ≤ 2 * n + 4 by omega, show 2 ≤ 2 * n + 4 by omega,
      if_true, show 2 * n + 4 - 4 = 2 * n by omega, show 2 * n + 4 - 2 = 2 * n + 2 by omega, hD, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at e
    rw [show 2 * (n + 2) = 2 * n + 4 by omega, show 2 * (n + 1) = 2 * n + 2 by omega]; linear_combination e / 2

private def d1 (K : Type*) [Field K] (n k : ℕ) : K := (cb k : K) ^ 2 * ((n + k).choose (2 * k) : K)

private lemma d19 {K : Type*} [Field K] [CharZero K] (n k : ℕ) :
    d1 K n k = ((n : K) + 1 - k) / ((n : K) + k + 1) * d1 K (n + 1) k := by
  have hp : (n : K) + k + 1 ≠ 0 := by exact_mod_cast (by omega : n + k + 1 ≠ 0)
  by_cases hk : 2 * k ≤ n + k + 1
  · have e := congrArg (fun a : ℕ => (a : K)) (Nat.choose_mul_succ_eq (n + k) (2 * k))
    push_cast [Nat.cast_sub hk] at e; unfold d1; rw [show n + 1 + k = n + k + 1 by omega]
    field_simp; linear_combination (cb k : K) ^ 2 * e
  · unfold d1; rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

private lemma d43 {K : Type*} [Field K] [CharZero K] (n k : ℕ) :
    d1 K n k = ((k : K) + 1) ^ 3 / (2 * (2 * (k : K) + 1) * ((n : K) + k + 2) * ((n : K) + k + 1)) * d1 K (n + 1) (k + 1) := by
  let c := (cb k : K); let d := (cb (k + 1) : K)
  let a := ((n + k).choose (2 * k) : K); let b := ((n + k + 1).choose (2 * k + 1) : K); let e := ((n + k + 2).choose (2 * k + 2) : K)
  have hk : 2 * (k : K) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  have hn1 : (n : K) + k + 1 ≠ 0 := by exact_mod_cast (by omega : n + k + 1 ≠ 0)
  have hn2 : (n : K) + k + 2 ≠ 0 := by exact_mod_cast (by omega : n + k + 2 ≠ 0)
  have hk1 : (k : K) + 1 ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
  have hcd : ((k : K) + 1) * d = 2 * (2 * (k : K) + 1) * c := by dsimp [c, d]; exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hab : ((n : K) + k + 1) * a = b * (2 * (k : K) + 1) := by dsimp [a, b]; exact_mod_cast Nat.add_one_mul_choose_eq (n + k) (2 * k)
  have hbe : ((n : K) + k + 2) * b = e * (2 * (k : K) + 2) := by
    simpa only [b, e, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, add_assoc, one_add_one_eq_two] using
      congrArg (fun i : ℕ => (i : K)) (Nat.add_one_mul_choose_eq (n + k + 1) (2 * k + 1))
  unfold d1; rw [show n + 1 + (k + 1) = n + k + 2 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
  change c ^ 2 * a = _ * (d ^ 2 * e)
  have hd : d = 2 * (2 * (k : K) + 1) * c / ((k : K) + 1) := (eq_div_iff hk1).mpr (by linear_combination hcd)
  have ha : a = b * (2 * (k : K) + 1) / ((n : K) + k + 1) := (eq_div_iff hn1).mpr (by linear_combination hab)
  have hb : b = e * (2 * (k : K) + 2) / ((n : K) + k + 2) := (eq_div_iff hn2).mpr (by linear_combination hbe)
  rw [hd, ha, hb]; field_simp

set_option maxHeartbeats 2000000 in
private lemma d59 {K : Type*} [Field K] [CharZero K] (n k : ℕ) :
    let a : K := 2 * n + 3; let b : K := 2 * n + 5; let w : K := a * b - ((n : K) + 2) ^ 2
    ((n : K) + 3) ^ 2 * a * d1 K (n + 3) (k + 1) =
      w * (b * d1 K (n + 2) (k + 1) - a * d1 K (n + 1) (k + 1)) +
      4 * a * b * (b * d1 K (n + 2) k - a * d1 K (n + 1) k) +
      ((n : K) + 1) ^ 2 * b * d1 K n (k + 1) := by
  dsimp only; rw [d19 n (k + 1), d19 (n + 1) (k + 1), d19 (n + 2) (k + 1), d19 (n + 1) k, d43 (n + 2) k]
  push_cast
  have z2 : (n : K) + k + 2 ≠ 0 := by exact_mod_cast (by omega : n + k + 2 ≠ 0)
  have z3 : (n : K) + k + 3 ≠ 0 := by exact_mod_cast (by omega : n + k + 3 ≠ 0)
  have z4 : (n : K) + k + 4 ≠ 0 := by exact_mod_cast (by omega : n + k + 4 ≠ 0)
  have zk : 2 * (k : K) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  simp only [show (n : K) + 2 + (k + 1) + 1 = n + k + 4 by ring, show (n : K) + 1 + (k + 1) + 1 = n + k + 3 by ring,
    show (n : K) + (k + 1) + 1 = n + k + 2 by ring, show (n : K) + 1 + k + 1 = n + k + 2 by ring,
    show (n : K) + 2 + k + 2 = n + k + 4 by ring, show (n : K) + 2 + k + 1 = n + k + 3 by ring]
  field_simp [z2, z3, z4, zk]; ring

private lemma d39 {K : Type*} [Field K] [CharZero K] (x : K) (n : ℕ) :
    (d6 x n) ^ 2 = ∑ k ∈ fr (n + 1), d1 K n k * ((x ^ 2 - 1) / 4) ^ k := by
  let y : K := (x ^ 2 - 1) / 4
  let W (m : ℕ) : K := ∑ k ∈ fr (m + 1), d1 K m k * y ^ k
  have hpad (m N : ℕ) (h : m ≤ N) : W m = ∑ k ∈ fr (N + 1), d1 K m k * y ^ k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hkm => ?_
    simp only [Finset.mem_range] at hk hkm
    simp [d1, Nat.choose_eq_zero_of_lt (by omega : m + k < 2 * k)]
  change (d6 x n) ^ 2 = W n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h3 : n < 3
    · interval_cases n <;> norm_num [W, y, Finset.sum_range_succ, d1, Nat.centralBinom, d6, Nat.choose] <;> ring
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      let a : K := 2 * m + 3; let b : K := 2 * m + 5; let w : K := a * b - ((m : K) + 2) ^ 2
      have hsq : ((m : K) + 3) ^ 2 * a * (d6 x (m + 3)) ^ 2 =
          (a * b * x ^ 2 - ((m : K) + 2) ^ 2) * (b * (d6 x (m + 2)) ^ 2 - a * (d6 x (m + 1)) ^ 2) +
          ((m : K) + 1) ^ 2 * b * (d6 x m) ^ 2 := by
        rw [show d6 x (m + 3) = (((2 * ((m + 1 : ℕ) : K) + 3) * x) * d6 x (m + 2) - (((m + 1 : ℕ) : K) + 1) * d6 x (m + 1)) /
            (((m + 1 : ℕ) : K) + 2) from rfl, show d6 x (m + 2) = _ from d6.eq_3 x m]
        dsimp [a, b]; push_cast; rw [show (m : K) + 1 + 2 = m + 3 by ring]
        have h2 : (m : K) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
        have h3' : (m : K) + 3 ≠ 0 := by exact_mod_cast (by omega : m + 3 ≠ 0)
        field_simp [h2, h3']; ring
      have hWrec : ((m : K) + 3) ^ 2 * a * W (m + 3) =
          (a * b * x ^ 2 - ((m : K) + 2) ^ 2) * (b * W (m + 2) - a * W (m + 1)) + ((m : K) + 1) ^ 2 * b * W m := by
        have h4y : a * b * x ^ 2 - ((m : K) + 2) ^ 2 = w + 4 * a * b * y := by dsimp [w, y]; ring
        rw [h4y, hpad (m + 3) (m + 3) le_rfl, hpad (m + 2) (m + 3) (by omega), hpad (m + 1) (m + 3) (by omega), hpad m (m + 3) (by omega)]
        have hzero : ((m : K) + 3) ^ 2 * a * (d1 K (m + 3) 0 * y ^ 0) =
            w * (b * (d1 K (m + 2) 0 * y ^ 0) - a * (d1 K (m + 1) 0 * y ^ 0)) + ((m : K) + 1) ^ 2 * b * (d1 K m 0 * y ^ 0) := by
          simp [d1, w, a, b]; ring
        have htop0 : b * d1 K (m + 2) (m + 3) - a * d1 K (m + 1) (m + 3) = 0 := by
          simp [d1, Nat.choose_eq_zero_of_lt (by omega : m + 2 + (m + 3) < 2 * (m + 3)),
            Nat.choose_eq_zero_of_lt (by omega : m + 1 + (m + 3) < 2 * (m + 3))]
        have hshift : 4 * a * b * y * (b * (∑ k ∈ fr (m + 4), d1 K (m + 2) k * y ^ k) -
            a * (∑ k ∈ fr (m + 4), d1 K (m + 1) k * y ^ k)) =
            ∑ k ∈ fr (m + 3), 4 * a * b * (b * d1 K (m + 2) k - a * d1 K (m + 1) k) * y ^ (k + 1) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_range_succ]
          have ht0 : 4 * a * b * y * (b * (d1 K (m + 2) (m + 3) * y ^ (m + 3)) - a * (d1 K (m + 1) (m + 3) * y ^ (m + 3))) = 0 := by
            linear_combination 4 * a * b * y * y ^ (m + 3) * htop0
          rw [ht0, add_zero]
          exact Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
        have q5 : ∑ k ∈ fr (m + 3), ((m : K) + 3) ^ 2 * a * (d1 K (m + 3) (k + 1) * y ^ (k + 1)) =
            ∑ k ∈ fr (m + 3), (w * (b * (d1 K (m + 2) (k + 1) * y ^ (k + 1)) - a * (d1 K (m + 1) (k + 1) * y ^ (k + 1))) +
              4 * a * b * (b * d1 K (m + 2) k - a * d1 K (m + 1) k) * y ^ (k + 1) +
              ((m : K) + 1) ^ 2 * b * (d1 K m (k + 1) * y ^ (k + 1))) :=
          Finset.sum_congr rfl fun k _ => by linear_combination (d59 (K := K) m k) * y ^ (k + 1)
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at q5
        rw [add_mul, hshift, Finset.sum_range_succ' _ (m + 3), Finset.sum_range_succ' _ (m + 3),
          Finset.sum_range_succ' _ (m + 3), Finset.sum_range_succ' _ (m + 3)]
        linear_combination hzero + q5
      rw [ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega), ← hWrec] at hsq
      have ha0 : a ≠ 0 := by dsimp [a]; exact_mod_cast (by omega : 2 * m + 3 ≠ 0)
      exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (by omega : m + 3 ≠ 0))) ha0) hsq

end Clausen

-- 6. Weighted central binomial sum, elliptic congruence, and p-adic weights

noncomputable section Weighted

private def d38 (n : ℕ) : ℤ :=
  ∑ k ∈ fr (n + 1), (cb k : ℤ) ^ 2 * ((n + k).choose (2 * k) : ℤ) * (-16) ^ k

private def d30 (K : Type*) [Field K] (d k : ℕ) : K := ∏ j ∈ fr k, (1 - ((d : K) / (2 * (j : K) + 1)) ^ 2)

private lemma d47 {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (d38 n : K) = ∑ k ∈ fr (n + 1), (cb k : K) ^ 3 * d30 K (2 * n + 1) k := by
  have hwt (k : ℕ) : d1 K n k * (-16) ^ k = (cb k : K) ^ 3 * d30 K (2 * n + 1) k := by
    induction k with
    | zero => simp [d1, d30]
    | succ k ih =>
      have z1 : (k : K) + 1 ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
      have z2 : (n : K) + k + 1 ≠ 0 := by exact_mod_cast (by omega : n + k + 1 ≠ 0)
      have z3 : (n : K) + k + 2 ≠ 0 := by exact_mod_cast (by omega : n + k + 2 ≠ 0)
      have z4 : 2 * (k : K) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
      have hc : (cb k : K) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero k
      have hu : d1 K (n + 1) (k + 1) = (2 * (2 * (k : K) + 1) * ((n : K) + k + 2) * ((n : K) + k + 1)) / ((k : K) + 1) ^ 3 * d1 K n k := by
        rw [d43 (K := K) n k]; field_simp
      have hcentral : (cb (k + 1) : K) = 2 * (2 * (k : K) + 1) / ((k : K) + 1) * (cb k : K) := by
        have h := congrArg (fun a : ℕ => (a : K)) (Nat.succ_mul_centralBinom_succ k); push_cast at h; field_simp; linear_combination h
      have hw : d30 K (2 * n + 1) k = d1 K n k * (-16) ^ k / (cb k : K) ^ 3 :=
        (eq_div_iff (pow_ne_zero 3 hc)).mpr (by linear_combination ih.symm)
      rw [d19 n (k + 1), hu, hcentral, pow_succ,
        show d30 K (2 * n + 1) (k + 1) = d30 K (2 * n + 1) k * (1 - (((2 * n + 1 : ℕ) : K) / (2 * (k : K) + 1)) ^ 2) from Finset.prod_range_succ ..]
      push_cast; rw [show (n : K) + (k + 1) + 1 = n + k + 2 by ring, hw,
        show 1 - ((2 * (n : K) + 1) / (2 * (k : K) + 1)) ^ 2 = (-4 * ((n : K) - k) * ((n : K) + k + 1)) / (2 * (k : K) + 1) ^ 2 by
          rw [div_pow, sub_div' (pow_ne_zero 2 z4)]; congr 1; ring]
      field_simp [z1, z2, z3, z4, hc]; ring
  simp only [d38, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_neg, Int.cast_ofNat]
  exact Finset.sum_congr rfl fun k _ => hwt k

private lemma d27 (p : ℕ) (hp : OeisA3625.A p) :
    (p : ℤ) ^ 4 ∣ d38 ((p ^ 2 - 1) / 2) - (p : ℤ) ^ 2 ∧ ∀ n, p ∣ 2 * n + 1 → (p : ℤ) ^ 2 ∣ d38 n := by
  let _ : Fact p.Prime := ⟨hp.1⟩
  let _ : Fact (∀ t : ℚ_[p], t ^ 2 ≠ -7 + 0 * t) := ⟨d8 p hp⟩
  let _ : Fact (∀ t : ZMod p, t ^ 2 ≠ -7 + 0 * t) := ⟨d13 p hp⟩
  let R := d14 p; let F := d32 ℚ_[p]; let k := d32 (ZMod p)
  let _ : CharP k p := charP_of_injective_ringHom (algebraMap (ZMod p) k).injective p
  let ρ := d50 p
  obtain ⟨s, hs⟩ : ∃ s : R, s ^ 2 = -7 := ⟨d5 p QuadraticAlgebra.omega, by
    have : (QuadraticAlgebra.omega : d32 ℤ_[p]) ^ 2 = -7 := by rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]; ext <;> rfl
    simpa [map_ofNat] using congrArg (d5 p) this⟩
  have hres : (ρ s) ^ 2 = -7 := by simpa [map_ofNat] using congrArg ρ hs
  have hp2 : p ≠ 2 := by rintro rfl; norm_num [OeisA3625.A] at hp
  have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two hp.1).mpr hp2
  have ph : p = 2 * (p / 2) + 1 := by omega
  have htwo : IsUnit (2 : R) := by
    have hnd : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).mp h)
    refine isUnit_iff_exists_inv.mpr ⟨⟨(2 : F)⁻¹, by exact_mod_cast d20 p hp 2 hnd⟩, Subtype.ext ?_⟩
    exact mul_inv_cancel₀ (by norm_num : (2 : F) ≠ 0)
  obtain ⟨B, hB0, hB⟩ := d52 (d4 (3 * s) : PS R) (by simp [d4]) htwo
  have hQk : (d4 (3 * ρ s) : PS k) * (map ρ B) ^ 2 = 1 := by
    have ht := congrArg (map ρ) hB; rw [d21 (3 * s)] at ht; rw [d21 (3 * ρ s)]
    simp only [map_mul, map_add, map_sub, map_C, map_pow, map_X, map_one, map_ofNat] at ht; simpa only [map_mul, map_ofNat] using ht
  have hdiff (n : ℕ) (hn : p ∣ n + 1) : coeff n (map ρ B) = 0 := by
    rw [d25 p (p / 2) ph _ _ hQk n hn, d46 p (p / 2) hp ph _ hres, zero_mul]
  let L := d2 (map R.subtype B)
  have hl0 : constantCoeff L = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [L, d2]
  have hl1 : coeff 1 L = 1 := by simp [L, d2, coeff_zero_eq_constantCoeff_apply, hB0]
  have hli (m : ℕ) (hm : m < p ^ 2) : coeff m L ∈ R := by
    simp only [L, d2, coeff_mk, coeff_map, Subring.coe_subtype]
    rcases eq_or_ne m 0 with rfl | hm0; · simp
    by_cases hd : p ∣ m
    · obtain ⟨u, hu⟩ := hd
      have hu0 : u ≠ 0 := by rintro rfl; omega
      have hup : u < p := (Nat.mul_lt_mul_left hp.1.pos).mp (by rwa [pow_two, hu] at hm)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      obtain ⟨w, hw⟩ := (d28 p _).mp (by simpa [coeff_map] using hdiff j ⟨u, hu⟩)
      have he : ((coeff (R := R) j B : R) : F) / (j.succ : F) = (w : F) * (u : F)⁻¹ := by
        have hp0 : (p : F) ≠ 0 := by exact_mod_cast hp.1.ne_zero
        rw [hw, hu]; push_cast; field_simp
      rw [Nat.succ_sub_one, he]; exact R.mul_mem w.property (d20 p hp u (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hu0) hup))
    · simpa only [div_eq_mul_inv] using R.mul_mem (coeff (R := R) (m - 1) B).property (d20 p hp m hd)
  let f := d16 L (hl1 ▸ isUnit_one) p
  obtain ⟨hf0, hf⟩ := d29 L hl0 (hl1 ▸ isUnit_one) p
  have hlow : ∀ n < p ^ 2, ∃ a : R, coeff n f = (p : F) * (a : F) := by
    let J := Submodule.span R {(p : F)}
    have memJ (z : F) : z ∈ J ↔ ∃ a : R, z = (p : F) * (a : F) := by
      rw [Submodule.mem_span_singleton]; exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm.trans (mul_comm _ _)⟩, fun ⟨a, h⟩ => ⟨a, h ▸ mul_comm _ _⟩⟩
    have inR {z : F} (hz : z ∈ J) : z ∈ R := by obtain ⟨a, rfl⟩ := (memJ _).mp hz; exact R.mul_mem (by exact_mod_cast (p : R).property) a.property
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have q8 (i : ℕ) (hi : i < n) : coeff i f ∈ J := (memJ _).mpr (ih i hi (hi.trans hn))
      have q13 (m i : ℕ) (hm : 0 < m) (hi : i < n) : coeff i (f ^ m) ∈ J := by
        induction m generalizing i with
        | zero => omega
        | succ m ih' =>
          rcases Nat.eq_zero_or_pos m with rfl | hm'; · simpa using q8 i hi
          rw [pow_succ, coeff_mul]; refine J.sum_mem fun ab hab => ?_
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          exact J.smul_mem (⟨_, inR (ih' _ hm' (by omega))⟩ : R) (q8 _ (by omega))
      have q12 (m : ℕ) (hm : 2 ≤ m) : coeff n (f ^ m) ∈ J := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [pow_succ, coeff_mul]; refine J.sum_mem fun ab hab => ?_
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        by_cases ha : ab.1 = 0; · simp [ha, coeff_zero_eq_constantCoeff_apply, show constantCoeff f = 0 from hf0, show j ≠ 0 by omega]
        by_cases hb : ab.2 = 0; · simp [hb, coeff_zero_eq_constantCoeff_apply, show constantCoeff f = 0 from hf0]
        exact J.smul_mem (⟨_, inR (q13 j _ (by omega) (by omega))⟩ : R) (q8 _ (by omega))
      have hh := d12 L f (p : F) hf0 (by simpa [coeff_zero_eq_constantCoeff_apply] using hl0) hl1 hf n
      refine (memJ _).mp (by
        rw [show coeff n f = (p : F) * coeff n L - ∑ m ∈ Finset.Icc 2 n, coeff m L * coeff n (f ^ m) by linear_combination hh.symm]
        exact J.sub_mem ((memJ _).mpr ⟨⟨_, hli n hn⟩, rfl⟩)
          (J.sum_mem fun i hi => J.smul_mem (⟨_, hli _ ((Finset.mem_Icc.mp hi).2.trans_lt hn)⟩ : R) (q12 _ (Finset.mem_Icc.mp hi).1)))
  have hprec := d33 R (by have := hp.1.two_le; omega) hodd (d20 p hp) (3 * s) B hB0 hB f hf0 hf hlow
  obtain ⟨x, hx⟩ : ∃ x : R, x = 3 * s := ⟨3 * s, rfl⟩
  rw [← hx] at hB
  have hQ' : jq (C (x : F)) X * (map R.subtype B) ^ 2 = 1 := by
    rw [d21] at hB; have h := congrArg (map R.subtype) hB
    simp only [map_mul, map_add, map_sub, map_C, map_pow, map_X, map_one] at h
    simpa only [jq, map_mul, map_ofNat, Subring.coe_subtype] using h
  have h0' : constantCoeff (map R.subtype B) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hB0, map_one]
  have hxF : (x : F) ^ 2 = -63 := by
    have : x ^ 2 = (-63 : R) := by rw [hx]; linear_combination 9 * hs
    exact_mod_cast congrArg R.subtype this
  have ew (n : ℕ) : (d38 n : R) = (coeff (2 * n) B) ^ 2 := R.subtype_injective (by
    rw [map_intCast, map_pow, ← coeff_map, d36 (x : F) _ h0' hQ' n,
      d39 (x : F) n, hxF]
    norm_num [d38, d1])
  have q10 (m : ℕ) (z : ℤ) (h : (p : R) ^ m ∣ (z : R)) : (p : ℤ) ^ m ∣ z := by
    let φ := (d10 (PadicInt.toZModPow (p := p) m)).comp (d5 p).symm.toRingHom
    obtain ⟨v, hv⟩ := h; have he := congrArg φ hv
    simp only [map_intCast, map_mul, map_pow, map_natCast] at he
    have hp0 : (p : d32 (ZMod (p ^ m))) ^ m = 0 := by
      have hh := congrArg (algebraMap (ZMod (p ^ m)) (d32 (ZMod (p ^ m)))) (ZMod.natCast_self (p ^ m))
      change algebraMap (ZMod (p ^ m)) (d32 (ZMod (p ^ m))) ((p ^ m : ℕ) : ZMod (p ^ m)) = _ at hh
      rwa [map_natCast, map_zero, Nat.cast_pow] at hh
    rw [hp0, zero_mul] at he
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd z (p ^ m)).mp (by simpa using congrArg QuadraticAlgebra.re he)
  have par : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hodd]
  refine ⟨q10 4 _ (by push_cast; rw [ew, show 2 * ((p ^ 2 - 1) / 2) = p ^ 2 - 1 by omega]; exact hprec),
    fun n hn => q10 2 _ (by rw [ew]; exact pow_dvd_pow_of_dvd ((d28 p _).mp (by simpa [coeff_map] using hdiff (2 * n) hn)) 2)⟩

private def d18 (p : ℕ) [Fact p.Prime] (t : ℕ) : ℤ_[p] :=
  if ht : p ∣ t then 0 else ⟨(t : ℚ_[p])⁻¹, by
    simp [norm_inv, (Padic.norm_natCast_eq_one_iff (p := p)).mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr ht)]⟩

private def d55 (p : ℕ) [Fact p.Prime] (c j : ℕ) : ℤ_[p] :=
  if p ∣ 2 * j + 1 then (c : ℤ_[p]) * d18 p ((2 * j + 1) / p) else (p : ℤ_[p]) * c * d18 p (2 * j + 1)

private def d57 (p : ℕ) [Fact p.Prime] (m t : ℕ) : ZMod (p ^ m) := PadicInt.toZModPow m (d18 p t)

private def d48 (p : ℕ) [Fact p.Prime] (m c j : ℕ) : ZMod (p ^ m) :=
  if p ∣ 2 * j + 1 then (c : ZMod (p ^ m)) * d57 p m ((2 * j + 1) / p) else (p : ZMod (p ^ m)) * c * d57 p m (2 * j + 1)

private def W (p : ℕ) [Fact p.Prime] (m c k : ℕ) : ZMod (p ^ m) := ∏ j ∈ fr k, (1 - (d48 p m c j) ^ 2)

private lemma d64 (p m : ℕ) : (p : ZMod (p ^ m)) ^ m = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]

private lemma d42 (p : ℕ) [Fact p.Prime] {t : ℕ} (h : ¬ p ∣ t) : PadicInt.Coe.ringHom (d18 p t) = (t : ℚ_[p])⁻¹ := by
  simp [d18, h]; rfl

private lemma d63 (p : ℕ) [Fact p.Prime] (m t : ℕ) (h : ¬ p ∣ t) : (t : ZMod (p ^ m)) * d57 p m t = 1 := by
  have hh : (t : ℤ_[p]) * d18 p t = 1 := Subtype.ext (by
    change PadicInt.Coe.ringHom ((t : ℤ_[p]) * d18 p t) = 1
    rw [map_mul, map_natCast, d42 p h, mul_inv_cancel₀ (by exact_mod_cast (show t ≠ 0 from fun ez => h (ez ▸ dvd_zero p)))])
  simpa only [map_natCast, map_mul, map_one, d57] using congrArg (PadicInt.toZModPow m) hh

private lemma d58 (p : ℕ) [Fact p.Prime] (m c n : ℕ) (hd : 2 * n + 1 = p * c) (hb : 2 * n + 1 ≤ p ^ 2) :
    (d38 n : ZMod (p ^ m)) = ∑ k ∈ fr (n + 1), (cb k : ZMod (p ^ m)) ^ 3 * W p m c k := by
  let w (k : ℕ) : ℤ_[p] := ∏ j ∈ fr k, (1 - (d55 p c j) ^ 2)
  have hcoe (j : ℕ) (hlt : 2 * j + 1 < p ^ 2) : ((d55 p c j : ℤ_[p]) : ℚ_[p]) = ((p * c : ℕ) : ℚ_[p]) / (2 * (j : ℚ_[p]) + 1) := by
    let t := 2 * j + 1; have ht : 0 < t := by omega
    have htz : (t : ℚ_[p]) ≠ 0 := by exact_mod_cast ht.ne'
    change (↑(if p ∣ t then (c : ℤ_[p]) * d18 p (t / p) else (p : ℤ_[p]) * c * d18 p t) : ℚ_[p]) = _
    rw [show 2 * (j : ℚ_[p]) + 1 = (t : ℚ_[p]) by simp [t], Nat.cast_mul]
    split_ifs with hdv
    · have he := Nat.div_mul_cancel hdv
      have q6 : ¬ p ∣ t / p := fun hh =>
        Nat.not_le_of_gt hlt (Nat.le_of_dvd ht (show p ^ 2 ∣ t by rw [← he, pow_two]; exact mul_dvd_mul hh dvd_rfl))
      have hu : ((t / p : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast (show t / p ≠ 0 from fun ez => q6 (ez ▸ dvd_zero _))
      have he' : ((t / p : ℕ) : ℚ_[p]) * (p : ℚ_[p]) = (t : ℚ_[p]) := by exact_mod_cast he
      change PadicInt.Coe.ringHom ((c : ℤ_[p]) * d18 p (t / p)) = _
      rw [map_mul, map_natCast, d42 p q6]; field_simp; linear_combination (c : ℚ_[p]) * he'.symm
    · change PadicInt.Coe.ringHom ((p : ℤ_[p]) * (c : ℤ_[p]) * d18 p t) = _
      rw [map_mul, map_mul, map_natCast, map_natCast, d42 p hdv, div_eq_mul_inv]
  have hh : (d38 n : ℤ_[p]) = ∑ k ∈ fr (n + 1), (cb k : ℤ_[p]) ^ 3 * w k := Subtype.ext (by
    change PadicInt.Coe.ringHom (d38 n : ℤ_[p]) = PadicInt.Coe.ringHom _
    simp only [map_intCast, map_sum, map_mul, map_pow, map_natCast, d47]
    refine Finset.sum_congr rfl fun k hk => congrArg _ ?_
    symm; simp only [w, d30, map_prod, map_sub, map_one, map_pow, hd]
    exact Finset.prod_congr rfl fun j hj => by
      change 1 - ((d55 p c j : ℤ_[p]) : ℚ_[p]) ^ 2 = _
      rw [hcoe j (by have := Finset.mem_range.mp hk; have := Finset.mem_range.mp hj; omega)])
  have hg (j : ℕ) : PadicInt.toZModPow m (d55 p c j) = d48 p m c j := by unfold d55 d48 d57; split_ifs <;> simp
  simpa only [w, W, map_intCast, map_sum, map_mul, map_pow, map_natCast, map_prod, map_sub, map_one, hg] using
    congrArg (PadicInt.toZModPow m) hh

-- 7. Block congruences, tail vanishing, and final assembly

private def d34 (p a l : ℕ) := ∑ r ∈ fr l, (p * a + r).centralBinom ^ 3

private lemma d17 (p a r : ℕ) [Fact p.Prime] (hr : 2 * r < p) :
    (p * a + r).centralBinom ≡ r.centralBinom * a.centralBinom [MOD p] := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h1 : (2 * (p * a + r)) % p = 2 * r := by
    rw [show 2 * (p * a + r) = 2 * r + p * (2 * a) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have h2 : (2 * (p * a + r)) / p = 2 * a := by
    rw [show 2 * (p * a + r) = 2 * r + p * (2 * a) by ring, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add]
  have h3 : (p * a + r) % p = r := by rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h4 : (p * a + r) / p = a := by rw [add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
  simpa only [Nat.centralBinom_eq_two_mul_choose, h1, h2, h3, h4] using
    Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * (p * a + r)) (k := p * a + r)

private lemma d56 (p : ℕ) [Fact p.Prime] (elig : OeisA3625.A p) (hp : 3 < p) (a : ℕ) :
    p ∣ d34 p a (p / 2 + 1) := by
  let h := p / 2
  have odd := (Nat.Prime.mod_two_eq_one_iff_ne_two elig.1).mpr (by omega)
  have h0 : p ∣ d34 p 0 (h + 1) := by
    have hz : (d38 h : ZMod (p ^ 1)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (dvd_trans (by exact_mod_cast pow_dvd_pow p (by decide : 1 ≤ 2) : ((p ^ 1 : ℕ) : ℤ) ∣ (p : ℤ) ^ 2)
        (by simpa using (d27 p elig).2 h (by rw [show 2 * h + 1 = p by omega])))
    rw [d58 p 1 1 h (by omega) (by have : 2 * h + 1 = p := (by omega); nlinarith)] at hz
    have hw : ∀ k ∈ fr (h + 1), W p 1 1 k = 1 := fun k hk => Finset.prod_eq_one fun j hj => by
      have := Finset.mem_range.mp hk; have := Finset.mem_range.mp hj
      have hnd : ¬ p ∣ 2 * j + 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      rw [d48, if_neg hnd, show (p : ZMod (p ^ 1)) = 0 by simpa using d64 p 1]; ring
    have hb : (d34 p 0 (h + 1) : ZMod (p ^ 1)) = 0 := by
      simpa only [d34, Nat.mul_zero, zero_add, Nat.cast_sum, Nat.cast_pow] using
        (Finset.sum_congr rfl fun k hk => by rw [hw k hk, mul_one]).trans hz
    simpa using (ZMod.natCast_eq_zero_iff ..).mp hb
  refine (ZMod.natCast_eq_zero_iff ..).mp ?_
  have hsum : (d34 p a (h + 1) : ZMod p) = (d34 p 0 (h + 1) : ZMod p) * (a.centralBinom : ZMod p) ^ 3 := by
    simp only [d34, Nat.mul_zero, zero_add, Nat.cast_sum, Nat.cast_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hl : ((p * a + r).centralBinom : ZMod p) = (r.centralBinom : ZMod p) * (a.centralBinom : ZMod p) := by
      simpa using (ZMod.natCast_eq_natCast_iff ..).mpr (d17 p a r (by have := Finset.mem_range.mp hr; omega))
    rw [hl, mul_pow]
  rw [hsum, (ZMod.natCast_eq_zero_iff ..).mpr h0, zero_mul]

theorem conjecture2 (p : ℕ) (hp : OeisA3625.A p) : OeisA79727.a (p * (p - 1)) ≡ p ^ 2 [MOD p ^ 3] := by
  have hp2 : 2 < p := by
    have := hp.1.two_le
    have : p ≠ 2 := by rintro rfl; norm_num [OeisA3625.A] at hp
    omega
  let _ : Fact p.Prime := ⟨hp.1⟩
  let h := p / 2; let N := (p ^ 2 - 1) / 2
  have odd := (Nat.Prime.mod_two_eq_one_iff_ne_two hp.1).mpr (by omega)
  have ph : p = 2 * h + 1 := by dsimp [h]; omega
  have p2 : p ^ 2 = 2 * (p * h + h) + 1 := by rw [ph]; ring
  have en : N = p * h + h := by dsimp [N]; omega
  have hNle : N ≤ p * (p - 1) := by
    have : p * (p - 1) = p * (2 * h) := by congr 1; omega
    rw [en, this]; nlinarith
  have htail : (OeisA79727.a (p * (p - 1)) : ZMod (p ^ 3)) = (OeisA79727.a N : ZMod (p ^ 3)) := by
    simp only [OeisA79727.a, Nat.cast_sum, Nat.cast_pow, ← Nat.centralBinom_eq_two_mul_choose]
    rw [show p * (p - 1) + 1 = (N + 1) + (p * (p - 1) - N) by omega, Finset.sum_range_add]
    refine add_eq_left.mpr (Finset.sum_eq_zero fun t ht => ?_)
    have hk_lt : N + 1 + t < p ^ 2 := by
      have := Finset.mem_range.mp ht
      have hpp : p * (p - 1) + p = p ^ 2 := by
        rw [Nat.mul_sub_one, Nat.sub_add_cancel (by nlinarith), sq]
      omega
    have hdiv : p ∣ (N + 1 + t).centralBinom := by
      let k := N + 1 + t
      by_cases hr : p ≤ 2 * (k % p)
      · exact d9 p k hr
      · have hqa : k / p < p := (Nat.div_lt_iff_lt_mul hp.1.pos).mpr (by simpa [sq] using hk_lt)
        have hql : h < k / p := by
          have hdm := Nat.div_add_mod k p
          have : k > p * h + h := by omega
          nlinarith
        have hda : p ∣ (k / p).centralBinom := d9 p (k / p) (by rw [Nat.mod_eq_of_lt hqa]; omega)
        have hluc := d17 p (k / p) (k % p) (by omega)
        rw [Nat.div_add_mod] at hluc
        exact Nat.modEq_zero_iff_dvd.mp (hluc.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hda _)))
    obtain ⟨z, hz⟩ := hdiv
    rw [hz, Nat.cast_mul, mul_pow, d64 p 3, zero_mul]
  refine ((ZMod.natCast_eq_natCast_iff ..).mp htail).trans ?_
  by_cases small : p = 3
  · have h4 : N = 4 := by dsimp [N]; rw [small]; rfl
    rw [h4, small, OeisA79727.a_4]; decide
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  have big : 3 < p := by omega
  have hmult (k : ℕ) : (p : ZMod (p ^ 3)) ^ 2 ∣ W p 3 p k - 1 := by
    induction k with
    | zero => simp [W]
    | succ k ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨u, hu⟩ : (p : ZMod (p ^ 3)) ∣ d48 p 3 p k := by unfold d48; split_ifs <;> simp [mul_assoc]
      rw [show W p 3 p (k + 1) = W p 3 p k * (1 - (d48 p 3 p k) ^ 2) from Finset.prod_range_succ .., hu]
      exact ⟨v - W p 3 p k * u ^ 2, by linear_combination hv⟩
  have hsame (a r : ℕ) (hr : r ≤ h) : W p 3 p (p * a + r) = W p 3 p (p * a) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hnd : ¬ p ∣ 2 * (p * a + r) + 1 := by
        rw [show 2 * (p * a + r) + 1 = p * (2 * a) + (2 * r + 1) by ring, Nat.dvd_add_right (dvd_mul_right p _)]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      have q5 : W p 3 p (p * a + r + 1) = W p 3 p (p * a + r) := by
        rw [show W p 3 p (p * a + r + 1) = W p 3 p (p * a + r) * (1 - (d48 p 3 p (p * a + r)) ^ 2) from Finset.prod_range_succ ..,
          d48, if_neg hnd, show ((p : ZMod (p ^ 3)) * p * d57 p 3 (2 * (p * a + r) + 1)) ^ 2 = 0 by
            linear_combination (p : ZMod (p ^ 3)) * (d57 p 3 (2 * (p * a + r) + 1)) ^ 2 * d64 p 3, sub_zero, mul_one]
      exact q5.trans (ih (by omega))
  let T (k : ℕ) : ZMod (p ^ 3) := (k.centralBinom : ZMod (p ^ 3)) ^ 3 * (W p 3 p k - 1)
  have hlower (a : ℕ) : ∑ r ∈ fr (h + 1), T (p * a + r) = 0 := by
    have hh : ∑ r ∈ fr (h + 1), T (p * a + r) = (d34 p a (h + 1) : ZMod (p ^ 3)) * (W p 3 p (p * a) - 1) := by
      simp only [d34, Nat.cast_sum, Nat.cast_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r hr => by dsimp only [T]; rw [hsame a r (by have := Finset.mem_range.mp hr; omega)]
    rw [hh]; obtain ⟨d, hd⟩ := d56 p hp big a; obtain ⟨v, hv⟩ := hmult (p * a)
    rw [hd, hv, Nat.cast_mul]; linear_combination (d : ZMod (p ^ 3)) * v * d64 p 3
  have hfull (a : ℕ) : ∑ r ∈ fr p, T (p * a + r) = 0 := by
    rw [show fr p = fr (h + 1 + (p - (h + 1))) from congrArg fr (by omega), Finset.sum_range_add, hlower, zero_add]
    refine Finset.sum_eq_zero fun r hr => ?_
    have := Finset.mem_range.mp hr
    obtain ⟨z, hz⟩ := d9 p (p * a + (h + 1 + r)) (by simpa [Nat.mod_eq_of_lt (by omega : h + 1 + r < p)] using (show p ≤ 2 * (h + 1 + r) by omega))
    dsimp only [T]; rw [show (p * a + (h + 1 + r)).centralBinom = p * z from hz, Nat.cast_mul, mul_pow, d64 p 3, zero_mul, zero_mul]
  have hpref (a : ℕ) : ∑ k ∈ fr (p * a), T k = 0 := by
    induction a with | zero => simp | succ a ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add, hfull]
  have ht : ∑ k ∈ fr (N + 1), T k = 0 := by rw [en, Nat.add_assoc, Finset.sum_range_add, hpref, zero_add, hlower]
  have hcomp : (d38 N : ZMod (p ^ 3)) = (OeisA79727.a N : ZMod (p ^ 3)) := by
    rw [d58 p 3 p N (by rw [en, ← p2, pow_two]) (by rw [en, ← p2])]
    simp only [OeisA79727.a, Nat.cast_sum, Nat.cast_pow, ← Nat.centralBinom_eq_two_mul_choose]
    refine sub_eq_zero.mp ?_
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun k _ => by dsimp [T]; ring).trans ht
  rw [← hcomp, Nat.cast_pow]
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 3)).mpr
    (dvd_trans (by exact_mod_cast pow_dvd_pow p (by decide : 3 ≤ 4) : ((p ^ 3 : ℕ) : ℤ) ∣ ((p ^ 4 : ℕ) : ℤ))
      (by simpa using (d27 p hp).1 : ((p ^ 4 : ℕ) : ℤ) ∣ d38 N - (p : ℤ) ^ 2))
  push_cast at h; exact sub_eq_zero.mp h

end Weighted
end Bala3

theorem OMA.solution : type_of% @OeisA79727.conjecture2 := Bala3.conjecture2
