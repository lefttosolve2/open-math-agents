import OMAStatements.S_oeis_a158361

/-!
# A158361 via a sieve and two divisor sums

Credit: @teamwong111

For each prime p > 2 retain N = p^4 + 16 when its least prime factor exceeds p.
Write R for the number retained and A, B for the total numbers of distinct prime
divisors in the classes 1, 9 modulo 16, counting each pair (p,q) once.

We prove unconditionally that at least 2R - A - B retained values are prime.
Indeed, every prime divisor belongs to one of those classes. A retained composite
cannot be a power of a single prime. Only squares and cubes could occur by size,
and the cube case is excluded in the Gaussian integers.

The three remaining estimates concern only the rough count and the two first
moments. The constants give a margin of 1/8, since 2 - 9/8 - 3/4 = 1/8.
-/

namespace OMA.R_oeis_a158361_R2

open Finset

/-- Unboundedly many prime inputs survive sifting up to p. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ x : ℕ, K ≤ ((range x).filter fun p =>
    p.Prime ∧ 2 < p ∧ p < (p ^ 4 + 16).minFac).card

/-- Bound the mean number of distinct prime factors congruent to 1 mod 16. -/
def H2 : Prop :=
  ∃ u : ℕ, ∀ x : ℕ, u ≤ x →
    let S := (range x).filter fun p => p.Prime ∧ 2 < p ∧ p < (p ^ 4 + 16).minFac
    8 * (∑ p ∈ S, ((p ^ 4 + 16).primeFactors.filter fun q => q % 16 = 1).card) ≤ 9 * S.card

/-- Bound the mean number of distinct prime factors congruent to 9 mod 16. -/
def H3 : Prop :=
  ∃ v : ℕ, ∀ x : ℕ, v ≤ x →
    let S := (range x).filter fun p => p.Prime ∧ 2 < p ∧ p < (p ^ 4 + 16).minFac
    4 * (∑ p ∈ S, ((p ^ 4 + 16).primeFactors.filter fun q => q % 16 = 9).card) ≤ 3 * S.card

open GaussianInt

theorem gauss_cube {x y : ℕ} (hx : Odd x) (h : x^2 + 16 = y^3) :
    ∃ z : GaussianInt, z^3 = ⟨(x : ℤ), (4 : ℤ)⟩ := by
  let a : GaussianInt := ⟨x, 4⟩
  let b : GaussianInt := ⟨x, -4⟩
  let c : GaussianInt := ⟨y, 0⟩
  have hcop : IsCoprime a b := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (x : ℤ)^2 + 16 = 1 + 8 * k := by
      obtain ⟨r, hr⟩ := hx
      rcases Nat.even_or_odd r with ⟨s, hs⟩ | ⟨s, hs⟩
      · refine ⟨2 * (s : ℤ)^2 + s + 2, ?_⟩
        rw [hr, hs]
        push_cast
        ring
      · refine ⟨2 * (s : ℤ)^2 + 3 * s + 3, ?_⟩
        rw [hr, hs]
        push_cast
        ring
    refine ⟨⟨x, k - 4⟩, ⟨0, -k⟩, ?_⟩
    ext <;> simp [a, b]
    · linear_combination hk
    · ring
  have hprod : a * b = c^3 := by
    have hc : (x : ℤ)^2 + 16 = (y : ℤ)^3 := by exact_mod_cast h
    ext <;> simp [a, b, c, pow_succ]
    · linear_combination hc
    · ring
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  have hfour : (u : GaussianInt)^4 = 1 := by
    let w := (u : GaussianInt)
    have hn : w.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide) w).mpr u.isUnit
    simp [Zsqrtd.norm] at hn
    have hm : w.re * w.im = 0 := by
      have h₁ : 2 * (w.re * w.im) ≤ 1 := by nlinarith [sq_nonneg (w.re - w.im)]
      have h₂ : -1 ≤ 2 * (w.re * w.im) := by nlinarith [sq_nonneg (w.re + w.im)]
      omega
    change w^4 = 1
    ext <;> simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul,
      Zsqrtd.re_one, Zsqrtd.im_one]
    · linear_combination (w.re^2 + w.im^2 + 1) * hn - 8 * (w.re * w.im) * hm
    · linear_combination 4 * (w.re^2 - w.im^2) * hm
  refine ⟨d * (u : GaussianInt)^3, ?_⟩
  rw [mul_pow, ← pow_mul, show 3 * 3 = 4 * 2 + 1 by rfl,
    pow_succ (u : GaussianInt) (4 * 2), pow_mul, hfour, one_pow, one_mul]
  exact hu

/-- No Gaussian cube has imaginary part four. -/
lemma im_cube_ne_four (z : GaussianInt) : (z ^ 3).im ≠ 4 := by
  intro h
  rw [pow_succ, sq, Zsqrtd.im_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at h
  have he : z.im * (3 * z.re ^ 2 - z.im ^ 2) = 4 := by linear_combination h
  have hd : z.im ∣ (4 : ℤ) := ⟨_, he.symm⟩
  have hb := Int.natAbs_le_of_dvd_ne_zero hd (by decide)
  have lo : -4 ≤ z.im := by omega
  have hi : z.im ≤ 4 := by omega
  have ha : z.re ^ 2 ≤ 1 ∨ z.re ^ 2 = 4 ∨ 9 ≤ z.re ^ 2 := by
    by_cases ht : 3 ≤ z.re
    · right; right; nlinarith
    by_cases hu : z.re ≤ -3
    · right; right; nlinarith
    have hl : -2 ≤ z.re := by omega
    have hu' : z.re ≤ 2 := by omega
    interval_cases z.re <;> norm_num
  have := sq_nonneg z.re
  interval_cases z.im <;> norm_num at he <;> omega

/-- For a prime divisor q > 2, p/2 modulo q is a primitive eighth root of unity. -/
lemma factor_classes {p q : ℕ} (hq : q ∈ (p ^ 4 + 16).primeFactors) (h2 : 2 < q) :
    q % 16 = 1 ∨ q % 16 = 9 := by
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hq
  let : Fact q.Prime := ⟨hprime⟩
  let : Fact (2 < q) := ⟨h2⟩
  have ht : (2 : ZMod q) ≠ 0 := by
    have : ¬ q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) h2
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 q).mp this)
  have hzero := (ZMod.natCast_eq_zero_iff (p ^ 4 + 16) q).mpr hd
  push_cast at hzero
  let a := (p : ZMod q) / 2
  have ha : a ^ 4 = -1 := by
    rw [show a = (p : ZMod q) / 2 from rfl, div_pow, div_eq_iff (pow_ne_zero 4 ht)]
    linear_combination hzero
  have hd' : q ∣ a.val ^ (2 ^ 2) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val,
      Nat.cast_one, show (2 : ℕ) ^ 2 = 4 from rfl, ha, neg_add_cancel]
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hprime (by omega) hd'
  norm_num at hk
  omega

/-- The quartic lies strictly between successive squares once p ≥ 3. -/
lemma no_square {p y : ℕ} (hp : 2 < p) : p ^ 4 + 16 ≠ y ^ 2 := by
  intro h
  have hp2 : 9 ≤ p ^ 2 := by nlinarith
  have hy : p ^ 2 < y := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    nlinarith
  have := Nat.pow_le_pow_left (show p ^ 2 + 1 ≤ y by omega) 2
  nlinarith

/-- For odd p even the cube case is impossible. -/
lemma no_cube {p y : ℕ} (hp : Odd p) : p ^ 4 + 16 ≠ y ^ 3 := by
  intro h
  have he : (p ^ 2) ^ 2 + 16 = y ^ 3 := by rw [← pow_mul]; exact h
  obtain ⟨z, hz⟩ := gauss_cube (hp.pow (n := 2)) he
  apply im_cube_ne_four z
  rw [hz]

/-- A composite surviving the sieve has two distinct prime divisors. -/
lemma rough_composite {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hr : p < (p ^ 4 + 16).minFac) (hc : ¬ (p ^ 4 + 16).Prime) :
    2 ≤ (p ^ 4 + 16).primeFactors.card := by
  change 1 < (p ^ 4 + 16).primeFactors.card
  rw [Finset.one_lt_card_iff_nontrivial, ← Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)]
  intro hpp
  obtain ⟨q, k, hq, hk, he⟩ := (isPrimePow_nat_iff _).mp hpp
  rw [← he, hq.pow_minFac hk.ne'] at hr
  have hb : k < 4 := by
    by_contra! hge
    have h1 : (p + 1) ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hr 4
    have h2 : q ^ 4 ≤ q ^ k := Nat.pow_le_pow_right hq.pos hge
    have h3 : p ^ 4 + 16 < (p + 1) ^ 4 := by nlinarith [Nat.zero_le (p ^ 3)]
    omega
  interval_cases k
  · simp only [pow_one] at he
    exact hc (he ▸ hq)
  · exact no_square hp2 he.symm
  · exact no_cube (hp.odd_of_ne_two (by omega)) he.symm

/-- Each survivor costs one incidence if prime, and at least two if composite. -/
lemma pointwise {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hr : p < (p ^ 4 + 16).minFac) :
    2 ≤ (((p ^ 4 + 16).primeFactors.filter fun q => q % 16 = 1).card +
      ((p ^ 4 + 16).primeFactors.filter fun q => q % 16 = 9).card) +
      (if (p ^ 4 + 16).Prime then 1 else 0) := by
  let F := (p ^ 4 + 16).primeFactors
  have hsub : F ⊆ (F.filter fun q => q % 16 = 1) ∪ (F.filter fun q => q % 16 = 9) := by
    intro q hq
    have hmin := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le
      (Nat.dvd_of_mem_primeFactors hq)
    rcases factor_classes hq (by omega) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hq, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hq, h⟩)
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  dsimp [F] at hu
  split
  next h =>
    have hcard := isPrimePow_iff_card_primeFactors_eq_one.mp h.isPrimePow
    omega
  next h =>
    have := rough_composite hp hp2 hr h
    omega

/-- An unconditional lower bound, valid for any finite sample of sifted inputs. -/
lemma sieve_bound (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ p < (p ^ 4 + 16).minFac) :
    2 * S.card ≤
      (∑ p ∈ S, ((p ^ 4 + 16).primeFactors.filter fun q => q % 16 = 1).card) +
      (∑ p ∈ S, ((p ^ 4 + 16).primeFactors.filter fun q => q % 16 = 9).card) +
      (S.filter fun p => (p ^ 4 + 16).Prime).card := by
  have h := sum_le_sum (s := S) fun p hp =>
    pointwise (hs p hp).1 (hs p hp).2.1 (hs p hp).2.2
  simpa only [sum_const, smul_eq_mul, mul_comm S.card, sum_add_distrib,
    sum_boole, Nat.cast_id] using h

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a158361.main := by
  rintro h1 ⟨u, hu⟩ ⟨v, hv⟩
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨x, hx⟩ := h1 (8 * (n + 1) + u + v + 1)
  let S := (range x).filter fun p => p.Prime ∧ 2 < p ∧ p < (p ^ 4 + 16).minFac
  change 8 * (n + 1) + u + v + 1 ≤ S.card at hx
  have hsize : S.card ≤ x := (card_filter_le _ _).trans_eq (card_range x)
  have ha := hu x (by omega)
  have hb := hv x (by omega)
  have hs : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ p < (p ^ 4 + 16).minFac :=
    fun _ hp => (mem_filter.mp hp).2
  have h := sieve_bound S hs
  let T := S.filter fun p => (p ^ 4 + 16).Prime
  have ht : n + 1 < T.card := by
    dsimp only [T, S] at *
    omega
  have hnot : ¬ T ⊆ range (n + 1) := by
    intro hsub
    exact ht.not_ge ((card_le_card hsub).trans_eq (card_range _))
  obtain ⟨p, hp, hgt⟩ := Finset.not_subset.mp hnot
  obtain ⟨hps, hprime⟩ := mem_filter.mp hp
  exact ⟨p, ⟨(hs p hps).1, hprime⟩, by simpa using hgt⟩

end OMA.R_oeis_a158361_R2
