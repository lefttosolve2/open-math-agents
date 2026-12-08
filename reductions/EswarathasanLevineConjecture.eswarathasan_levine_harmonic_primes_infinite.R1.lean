import FormalConjectures.Wikipedia.EswarathasanLevineConjecture
import Mathlib

/-!
Eswarathasan and Levine's digit recurrence (Discrete Math. 91 (1991), Theorem 3.1)
reduces harmonic-prime testing to four rows of `p` residues. Write `a = p-1`.
The only allowed base-`p` digit strings are the root, `a`, `a0`, and `aa`.
A child has the form `p*u+r`. The test only needs `H_r` for `r<p` and one
constant `H_u/p` per row. Boyd studied harmonic primes with this tree in
Experimental Mathematics 3 (1994), §4. The infinitude of primes passing
the finite test is open. Eisenstein's congruence excludes base-2 Wieferich primes.
Lehmer's quarter-index congruence gives four explicit first-row hits at each
such prime. Reflection reduces every surviving row to digits at most `p/2`.
-/

namespace OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1

open EswarathasanLevineConjecture



private lemma sum_pairs (f : ℕ → ℕ) (m : ℕ) :
    f 0 + ∑ i ∈ Finset.range m, (f (2*i+1) + f (2*i+2)) =
      ∑ i ∈ Finset.range (2*m+1), f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, show 2*m+2+1 = (2*m+1)+1+1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.sum_range_succ, ← ih, Nat.add_assoc]

private lemma even_choose (m : ℕ) :
    1 + ∑ i ∈ Finset.range m, (2*m+1).choose (2*i+2) = 2^(2*m) := by
  rw [← Nat.sum_range_choose (2*m), ← sum_pairs (Nat.choose (2*m)) m]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ]

private lemma signed_choose (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : k < p) :
    ((p-1).choose k : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (ZMod.natCast_eq_zero_iff (p.choose (k+1)) p).mpr
      (hp.dvd_choose_self (by omega) hk)
    have step : p.choose (k+1) = (p-1).choose k + (p-1).choose (k+1) := by
      conv_lhs => rw [show p = p-1+1 by omega]
      exact Nat.choose_succ_succ _ _
    rw [step, Nat.cast_add, ih (by omega)] at h
    rw [pow_succ]; linear_combination h

private lemma dvd_num_iff (p : ℕ) [Fact p.Prime] (q : ℚ) :
    (p : ℤ) ∣ q.num ↔ padicNorm p q < 1 := by
  have hp : p.Prime := Fact.out
  have hq : padicNorm p q = padicNorm p (q.num : ℚ) / padicNorm p (q.den : ℚ) := by
    rw [← padicNorm.div, Rat.num_div_den]
  constructor
  · intro h
    have h1 : padicNorm p (q.num : ℚ) < 1 := (padicNorm.int_lt_one_iff q.num).mpr h
    have h2 : ¬ p ∣ q.den := by
      intro hd
      have hcop : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
      have h3 := Nat.dvd_gcd (Int.natCast_dvd.mp h) hd
      rw [hcop] at h3
      exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
    rw [hq, (padicNorm.nat_eq_one_iff q.den).mpr h2, div_one]
    exact h1
  · intro h
    rw [hq] at h
    have hden0 : padicNorm p (q.den : ℚ) ≠ 0 :=
      padicNorm.nonzero (by exact_mod_cast q.den_nz)
    have hpos : 0 < padicNorm p (q.den : ℚ) :=
      lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm hden0)
    exact (padicNorm.int_lt_one_iff q.num).mp
      ((div_lt_one hpos).mp h |>.trans_le (padicNorm.of_nat _))

private lemma sum_small {p : ℕ} [Fact p.Prime] (m : ℕ) (f : ℕ → ℚ)
    (hh : ∀ i < m, padicNorm p (f i) < 1) :
    padicNorm p (∑ i ∈ Finset.range m, f i) < 1 := by
  induction m with
  | zero => simp [padicNorm.zero]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact padicNorm.nonarchimedean.trans_lt (max_lt (ih fun i hi => hh i (by omega)) (hh m (by omega)))

/-- Rational form of Eisenstein's congruence, for any odd prime written as `2*m+1`. -/
theorem eisenstein (p m : ℕ) (hp : p.Prime) (hpm : p = 2*m+1) :
    padicNorm p (((2:ℚ)^(p-1)-1)/p + harmonic m/2) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp0 : 0 < p := hp.pos
  have hpq : (p:ℚ) ≠ 0 := by positivity
  have step (i : ℕ) :
      ((p.choose (2*i+2) : ℚ) / p) = ((p-1).choose (2*i+1) : ℚ) / (2*(i+1)) := by
    have e := Nat.add_one_mul_choose_eq (p-1) (2*i+1)
    rw [show p-1+1 = p by omega] at e
    have eq : (p:ℚ)*((p-1).choose (2*i+1):ℚ) = (p.choose (2*i+2):ℚ) * (2*(i+1)) := by
      exact_mod_cast (by simpa only [show 2*(i+1) = 2*i+1+1 by omega] using e :
        p*(p-1).choose (2*i+1) = p.choose (2*i+2)*(2*(i+1)))
    field_simp; linarith
  have sm : 1 + ∑ i ∈ Finset.range m, (p.choose (2*i+2) : ℚ) = 2^(p-1) := by
    subst p
    exact_mod_cast (by simpa using even_choose m)
  have hterm (i : ℕ) (hi : i < m) :
      padicNorm p ((((p-1).choose (2*i+1) : ℚ)+1)/(2*(i+1))) < 1 := by
    have sign := signed_choose p hp (2*i+1) (by omega)
    rw [pow_succ, pow_mul, neg_one_pow_two, one_pow] at sign
    have hd := (ZMod.natCast_eq_zero_iff ((p-1).choose (2*i+1)+1) p).mp (by
      push_cast; rw [sign]; ring)
    have num := (padicNorm.nat_lt_one_iff (p := p) ((p-1).choose (2*i+1)+1)).mpr hd
    have den := (padicNorm.nat_eq_one_iff (p := p) (2*(i+1))).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    push_cast at num den
    rw [padicNorm.div, den, div_one]; exact num
  have key := sum_small m _ hterm
  have e : (∑ i ∈ Finset.range m, (((p-1).choose (2*i+1) : ℚ)+1)/(2*(i+1))) =
      (((2:ℚ)^(p-1)-1)/p + harmonic m/2) := by
    simp only [add_div, Finset.sum_add_distrib, ← step, ← Finset.sum_div]
    rw [← sm, add_tsub_cancel_left]
    change _ = _ + (∑ i ∈ Finset.range m, (((i+1:ℕ):ℚ)⁻¹)) / 2
    congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    field_simp
  rw [← e]; exact key

private lemma small_sum_iff {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (h : padicNorm p (a + b) < 1) : padicNorm p a < 1 ↔ padicNorm p b < 1 := by
  constructor
  · intro ha
    rw [show b = (a+b)-a by ring]
    exact padicNorm.sub.trans_lt (max_lt h ha)
  · intro hb
    rw [show a = (a+b)-b by ring]
    exact padicNorm.sub.trans_lt (max_lt h hb)

/-- A base-2 Wieferich prime is exactly an odd prime that divides the middle harmonic numerator. -/
theorem wieferich_iff_middle (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    p^2 ∣ 2^(p-1)-1 ↔ (p:ℤ) ∣ (harmonic (p/2)).num := by
  let : Fact p.Prime := ⟨hp⟩
  have odd := hp.odd_of_ne_two (by omega)
  have hpm : p = 2*(p/2)+1 := by obtain ⟨j, hj⟩ := odd; omega
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have co : (2:ℕ).Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp2)).symm
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp co)
  have pos : 1 ≤ 2^(p-1) := Nat.one_le_pow _ _ (by decide)
  have cast : (2:ℚ)^(p-1)-1 = p*q := by
    exact_mod_cast (by omega : 2^(p-1) - 1 = p*q)
  have mid := small_sum_iff (eisenstein p (p/2) hp hpm)
  rw [cast, mul_div_cancel_left₀ _ hp0, padicNorm.div] at mid
  have unit := (padicNorm.nat_eq_one_iff (p := p) 2).mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp2)
  change padicNorm p 2 = 1 at unit
  rw [unit, div_one, padicNorm.nat_lt_one_iff, ← dvd_num_iff] at mid
  rw [hq, pow_two, Nat.mul_dvd_mul_iff_left hp.pos, mid]

private lemma tails (m q : ℕ) (h : q ≤ m) :
    (∑ i ∈ Finset.range (m-q), (((m-i:ℕ):ℚ)⁻¹)) = harmonic m - harmonic q := by
  have forward (n : ℕ) : (∑ i ∈ Finset.range n, (((q+i+1:ℕ):ℚ)⁻¹)) =
      harmonic (q+n) - harmonic q := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, ← Nat.add_assoc, harmonic_succ]
      ring
  calc
    _ = ∑ i ∈ Finset.range (m-q), (((q+(m-q-1-i)+1:ℕ):ℚ)⁻¹) := by
      apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      rw [show q+(m-q-1-i)+1 = m-i by omega]
    _ = ∑ i ∈ Finset.range (m-q), (((q+i+1:ℕ):ℚ)⁻¹) := Finset.sum_range_reflect (fun j : ℕ => (((q+j+1:ℕ):ℚ)⁻¹)) (m-q)
    _ = _ := by rw [forward, show q+(m-q) = m by omega]

private lemma parity_split (m : ℕ) :
    harmonic m = harmonic (m/2)/2 + ∑ i ∈ Finset.range (m-m/2), (((2*i+1:ℕ):ℚ)⁻¹) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m%2 = 0
    · rw [harmonic_succ, show (m+1)/2 = m/2 by omega,
        show m+1-m/2 = m-m/2+1 by omega, Finset.sum_range_succ, ih,
        show 2*(m-m/2)+1 = m+1 by omega]
      ring
    · rw [show (m+1)/2 = m/2+1 by omega,
        show m+1-(m/2+1) = m-m/2 by omega, harmonic_succ m, harmonic_succ (m/2), ih,
        show m+1 = 2*(m/2+1) by omega]
      push_cast
      rw [mul_inv]
      ring

private lemma opposite {p : ℕ} [Fact p.Prime] (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : x+y=p) : padicNorm p ((x:ℚ)⁻¹ + (y:ℚ)⁻¹) < 1 := by
  have eq : (x:ℚ)⁻¹ + (y:ℚ)⁻¹ = p/(x*y) := by
    rw [← h]; push_cast; field_simp; ring
  rw [eq, padicNorm.div, padicNorm.mul,
    (padicNorm.nat_eq_one_iff _).mpr (Nat.not_dvd_of_pos_of_lt hx (by omega)),
    (padicNorm.nat_eq_one_iff _).mpr (Nat.not_dvd_of_pos_of_lt hy (by omega)),
    one_mul, div_one]
  exact padicNorm.padicNorm_p_lt_one_of_prime

private lemma double_unit {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) : padicNorm p 2 = 1 :=
  (padicNorm.nat_eq_one_iff (p := p) 2).mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp2)

private lemma reflect_aux {p : ℕ} [Fact p.Prime] (r : ℕ) (hr : r ≤ p-1) :
    padicNorm p (harmonic r + (harmonic (p-1) - harmonic (p-1-r))) < 1 := by
  have pair := sum_small r _ fun i hi => opposite (p := p) (i+1) (p-1-i)
    (by omega) (by omega) (by omega)
  rw [Finset.sum_add_distrib] at pair
  have tail := tails (p-1) (p-1-r) (by omega)
  rw [show p-1-(p-1-r) = r by omega] at tail
  rw [tail] at pair
  exact pair

/-- Complementary base-`p` digits have the same harmonic residue. -/
theorem reflected_digits {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (r : ℕ) (hr : r < p) :
    padicNorm p (harmonic r - harmonic (p-1-r)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have full := reflect_aux (p := p) (p-1) (le_refl _)
  simp only [Nat.sub_self, harmonic_zero, sub_zero, ← two_mul, padicNorm.mul,
    double_unit hp2, one_mul] at full
  have pair := reflect_aux (p := p) r (by omega)
  rw [show harmonic r - harmonic (p-1-r) = (harmonic r + (harmonic (p-1)-harmonic (p-1-r)))-harmonic (p-1) by ring]
  exact padicNorm.sub.trans_lt (max_lt pair full)

/-- Lehmer's quarter-index congruence at first order. -/
theorem quarter_congruence {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    padicNorm p (3 * harmonic (p/2) / 2 - harmonic (p/4)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let m := p/2
  have odd := hp.odd_of_ne_two (by omega)
  have hpm : p = 2*m+1 := by dsimp [m]; obtain ⟨j, hj⟩ := odd; omega
  have pair := sum_small (m-m/2) _ fun i hi => opposite (p := p) (2*i+1) (2*(m-i))
    (by omega) (by omega) (by omega)
  have split := parity_split m
  have tail := tails m (m/2) (by omega)
  rw [Finset.sum_add_distrib] at pair
  have ev : (∑ i ∈ Finset.range (m-m/2), (((2*(m-i):ℕ):ℚ)⁻¹)) =
      (harmonic m - harmonic (m/2))/2 := by
    rw [← tail, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_inv]
    ring
  rw [ev] at pair
  have eq : p/4 = m/2 := by dsimp [m]; omega
  rw [eq]
  change padicNorm p (3 * harmonic m / 2 - harmonic (m/2)) < 1
  convert pair using 2
  linarith [split]

/-- Four explicit, distinct first-row hits for every base-2 Wieferich prime. -/
theorem four_first_row_hits (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hw : p^2 ∣ 2^(p-1)-1) :
    let digits : Finset ℕ := {p/4, p/2, p-1-p/4, p-1}
    digits.card = 4 ∧ ∀ r ∈ digits, 0 < r ∧ r < p ∧ (p:ℤ) ∣ (harmonic r).num := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by omega
  have hm := (dvd_num_iff p _).mp ((wieferich_iff_middle p hp hp2).mp hw)
  have half3 : padicNorm p (3*harmonic (p/2)/2) < 1 := by
    rw [padicNorm.div, double_unit hp2, div_one, padicNorm.mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (padicNorm.nonneg _)
      (show padicNorm p 3 ≤ 1 from padicNorm.of_nat 3)) hm
  have hq : padicNorm p (harmonic (p/4)) < 1 := by
    rw [show harmonic (p/4) = 3*harmonic (p/2)/2 - (3*harmonic (p/2)/2 - harmonic (p/4)) by ring]
    exact padicNorm.sub.trans_lt (max_lt half3 (quarter_congruence hp hp2))
  have hr : padicNorm p (harmonic (p-1-p/4)) < 1 := by
    rw [show harmonic (p-1-p/4) = harmonic (p/4) - (harmonic (p/4) - harmonic (p-1-p/4)) by ring]
    exact padicNorm.sub.trans_lt (max_lt hq (reflected_digits hp hp2 _ (by omega)))
  have hl := reflected_digits hp hp2 0 (by omega)
  simp only [Nat.sub_zero, harmonic_zero, zero_sub, padicNorm.neg] at hl
  have lt₁ : p/4 < p/2 := by omega
  have lt₂ : p/2 < p-1-p/4 := by omega
  have lt₃ : p-1-p/4 < p-1 := by omega
  dsimp
  constructor
  · simp [Finset.card_insert_of_notMem, lt₁.ne, (lt₁.trans lt₂).ne,
      ((lt₁.trans lt₂).trans lt₃).ne, lt₂.ne, (lt₂.trans lt₃).ne, lt₃.ne]
  · intro r hr'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases hr' with rfl | rfl | rfl | rfl <;> refine ⟨by omega, by omega, (dvd_num_iff p _).mpr ?_⟩
    · exact hq
    · exact hm
    · exact hr
    · exact hl

/-- Base-2 Wieferich primes fail the cardinality-three definition of a harmonic prime. -/
theorem wieferich_not_harmonic_prime (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hw : p^2 ∣ 2^(p-1)-1) :
    ({n : ℕ | 1 ≤ n ∧ (p:ℤ) ∣ (harmonic n).num} : Set ℕ).ncard ≠ 3 := by
  intro hc
  let J : Set ℕ := {n | 1 ≤ n ∧ (p:ℤ) ∣ (harmonic n).num}
  let digits : Finset ℕ := {p/4, p/2, p-1-p/4, p-1}
  obtain ⟨hcard, hall⟩ := four_first_row_hits p hp hp5 hw
  have hs : (digits : Set ℕ) ⊆ J := fun _ hr => ⟨(hall _ hr).1, (hall _ hr).2.2⟩
  have finite : J.Finite := Set.finite_of_ncard_pos (by change 0 < ({n : ℕ | 1 ≤ n ∧ (p:ℤ) ∣ (harmonic n).num} : Set ℕ).ncard; omega)
  have hle := Set.ncard_le_ncard hs finite
  change J.ncard = 3 at hc
  rw [Set.ncard_coe_finset, hc] at hle
  change digits.card = 4 at hcard
  omega

private lemma translated_reflection {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (c : ℚ) (r : Fin p) :
    ((p:ℤ) ∣ (c + harmonic r).num) ↔
      (p:ℤ) ∣ (c + harmonic (p-1-r)).num := by
  let : Fact p.Prime := ⟨hp⟩
  rw [dvd_num_iff, dvd_num_iff]
  have h := reflected_digits hp (by omega) (r:ℕ) r.isLt
  have e : padicNorm p ((c + harmonic r) + -(c + harmonic (p-1-r))) < 1 := by
    convert h using 2
    ring
  simpa only [padicNorm.neg] using small_sum_iff e

set_option maxHeartbeats 900000 in
private lemma row_mem {p : ℕ} (hp : 5 ≤ p) (u : ℕ) (r : Fin p) :
    let a := p-1
    p*u+r ∈ ({0, a, p*a, p*a+a} : Finset ℕ) ↔
      (u = 0 ∨ u = a) ∧ ((r:ℕ) = 0 ∨ (r:ℕ) = a) := by
  let a := p-1
  have hr := r.isLt
  have uniq (j k : ℕ) (hk : k < p) :
      p*u+(r:ℕ) = p*j+k ↔ u=j ∧ (r:ℕ)=k := by
    constructor
    · intro h
      have hu := congrArg (fun n => n / p) h
      simp only [Nat.mul_add_div (show 0<p by omega), Nat.div_eq_of_lt hk,
        Nat.div_eq_of_lt hr, Nat.add_zero] at hu
      refine ⟨hu, ?_⟩
      simpa [hu] using h
    · rintro ⟨rfl, he⟩
      rw [he]
  have z0 := uniq 0 0 (by omega)
  have za := uniq 0 a (by dsimp [a]; omega)
  have a0 := uniq a 0 (by omega)
  have aa := uniq a a (by dsimp [a]; omega)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at z0 za a0
  change p*u+r ∈ ({0, a, p*a, p*a+a}:Finset ℕ) ↔ _
  simp only [Finset.mem_insert, Finset.mem_singleton, z0, za, a0, aa]
  constructor
  · rintro (⟨hu, hr⟩ | ⟨hu, hr⟩ | ⟨hu, hr⟩ | ⟨hu, hr⟩)
    · exact ⟨.inl hu, .inl hr⟩
    · exact ⟨.inl hu, .inr hr⟩
    · exact ⟨.inr hu, .inl hr⟩
    · exact ⟨.inr hu, .inr hr⟩
  · rintro ⟨hu | hu, hr | hr⟩
    · exact .inl ⟨hu, hr⟩
    · exact .inr (.inl ⟨hu, hr⟩)
    · exact .inr (.inr (.inl ⟨hu, hr⟩))
    · exact .inr (.inr (.inr ⟨hu, hr⟩))

private lemma row_reflection {p : ℕ} (hp : 5 ≤ p) (u : ℕ) (r : Fin p) :
    let a := p-1
    let nodes : Finset ℕ := {0, a, p*a, p*a+a}
    p*u+(r:ℕ) ∈ nodes ↔ p*u+(p-1-(r:ℕ)) ∈ nodes := by
  let s : Fin p := ⟨p-1-r, by omega⟩
  change _ ↔ p*u+(s:ℕ) ∈ _
  have hrule := row_mem hp u r
  have srule := row_mem hp u s
  dsimp only at hrule srule
  rw [hrule, srule]
  dsimp [s]
  omega

/-- Every actual harmonic prime survives the preliminary Fermat-quotient screen. -/
theorem harmonic_prime_not_wieferich {p : ℕ} (hc : IsHarmonicPrime p) :
    ¬ p^2 ∣ 2^(p-1)-1 := fun hw => wieferich_not_harmonic_prime p hc.1 hc.2.1 hw hc.2.2

private lemma parent_mem {p n : ℕ} (hp : 5 ≤ p)
    (hn : n ∈ ({0, p - 1, p * (p - 1), p * (p - 1) + (p - 1)} : Finset ℕ)) :
    n / p ∈ ({0, p - 1, p * (p - 1), p * (p - 1) + (p - 1)} : Finset ℕ) := by
  have ha : p - 1 < p := by omega
  have hpos : 0 < p := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn ⊢
  rcases hn with rfl | rfl | rfl | rfl
  · simp
  · exact Or.inl (Nat.div_eq_of_lt ha)
  · simp [hpos]
  · simp [Nat.mul_add_div hpos, Nat.div_eq_of_lt ha]

/-- The classical digit recurrence, including the necessary parent condition. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ u : ℕ, ∀ r : Fin p,
    (p : ℤ) ∣ (harmonic (p * u + r)).num ↔
      (p : ℤ) ∣ (harmonic u).num ∧ (p : ℤ) ∣ (harmonic u / p + harmonic r).num

/-- Arbitrarily large non-Wieferich primes pass the lower half of four finite residue rows. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ p : ℕ, b < p ∧ p.Prime ∧ 5 ≤ p ∧ (¬ p^2 ∣ 2^(p-1)-1) ∧
    let a := p - 1
    let nodes : Finset ℕ := {0, a, p * a, p * a + a}
    ∀ u ∈ nodes, ∀ r : Fin p, ∀ _ : (r : ℕ) ≤ p/2,
      (p : ℤ) ∣ (harmonic u / p + harmonic r).num ↔ p * u + r ∈ nodes

theorem main : H1 → H2 →
    type_of% @EswarathasanLevineConjecture.eswarathasan_levine_harmonic_primes_infinite := by
  intro digit tested
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨p, hbp, hp, hp5, _, lower⟩ := tested b
  let a := p - 1
  let nodes : Finset ℕ := {0, a, p * a, p * a + a}
  have test (u : ℕ) (hu : u ∈ nodes) (r : Fin p) :
      (p : ℤ) ∣ (harmonic u / p + harmonic r).num ↔ p*u+r ∈ nodes := by
    by_cases hr : (r:ℕ) ≤ p/2
    · exact lower u hu r hr
    let s : Fin p := ⟨p-1-r, by omega⟩
    have low : (s:ℕ) ≤ p/2 := by dsimp [s]; omega
    exact (translated_reflection hp hp5 _ r).trans
      ((lower u hu s low).trans (row_reflection hp5 u r).symm)
  have classify (n : ℕ) : (p : ℤ) ∣ (harmonic n).num ↔ n ∈ nodes := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · simp [hn, nodes]
      let r : Fin p := ⟨n % p, Nat.mod_lt n hp.pos⟩
      have split : p * (n / p) + (r : ℕ) = n := Nat.div_add_mod n p
      have parent := ih (n / p) (Nat.div_lt_self (by omega) hp.one_lt)
      have step := digit p hp hp5 (n / p) r
      rw [split, parent] at step
      constructor
      · intro h
        obtain ⟨hm, hr⟩ := step.mp h
        exact split ▸ (test _ hm r).mp hr
      · intro h
        have hm := parent_mem hp5 h
        exact step.mpr ⟨hm, (test _ hm r).mpr (split.symm ▸ h)⟩
  have hpos : 0 < a := by dsimp [a]; omega
  have hlt : a < p * a := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
  have eqnodes : harmonicNumDivisibleSet p = ({a, p * a, p * a + a} : Set ℕ) := by
    ext n
    change (1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num) ↔ _
    rw [classify]
    simp only [nodes, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  refine ⟨p, ⟨hp, hp5, ?_⟩, hbp⟩
  rw [eqnodes, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton] <;>
    simp <;> omega

end OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1
