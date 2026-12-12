import OMAStatements.S_oeis_a154723

-- Reduction oeis-a154723.R2 of A154723
-- Credit: @teamwong111

/-!
# A cube-root sieve for the noncomposite pairs of A154723

For primes p < n sift the partners b = 2*n-p by primes up to the cube
root of 2*n. Every surviving composite b is the product of two primes.
Counting ordered factors q ≤ r (including squares) counts each such
partner exactly once. The sieve identity below is unconditional.

H1 asks for a lower estimate on the sifted set. H2 asks for an upper
estimate on prime triples p + q*r = 2*n in the remaining factor range.
The common threshold uses only n, its odd prime divisors and the natural
logarithm. Neither estimate uses the count of prime pairs as an input.
-/

namespace OMA.R_oeis_a154723_R2

open OMA.S_oeis_a154723 Finset

-- Each small row has a witness among the positive numbers below 30.
set_option maxHeartbeats 4000000 in
private theorem small_rows (n : ℕ) (hn : 2 ≤ n) (hs : n < 200) :
    ∃ a b, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  have h : ∀ i : Fin 200, 2 ≤ i.val → ∃ j : Fin 30,
      j.val < i.val ∧ (j.val = 1 ∨ (2 ≤ j.val ∧ j.val.minFac = j.val)) ∧
      2 ≤ 2 * i.val - j.val ∧ (2 * i.val - j.val).minFac = 2 * i.val - j.val := by
    decide +kernel
  obtain ⟨a, ha, hna, hnb⟩ := h ⟨n, hs⟩ hn
  change a.val < n at ha
  exact ⟨a.val, 2 * n - a.val, hna.imp_right Nat.prime_def_minFac.mpr,
    Or.inr (Nat.prime_def_minFac.mpr hnb), ha, by omega, by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

private theorem least_factor {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hle : q ≤ r) :
    (q * r).minFac = q := by
  have hu := Nat.minFac_le_of_dvd hq.two_le (dvd_mul_right q r)
  have hp : (q * r).minFac.Prime :=
    Nat.minFac_prime (by have := Nat.mul_le_mul hq.two_le hr.two_le; omega)
  rcases hp.dvd_mul.mp (Nat.minFac_dvd (q * r)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp h
  · have := (Nat.prime_dvd_prime_iff_eq hp hr).mp h
    omega

/-- The small-row search cannot be made uniform. Every odd noncomposite
p occurs as the least smaller entry in arbitrarily large rows. In fact,
every positive a < p has a composite partner in the constructed row. -/
theorem prescribed_least (p B : ℕ) (hp : IsNoncomposite p) (hne : p ≠ 2) :
    ∃ n q : ℕ, B < n ∧ 2 ≤ n ∧ IsNoncomposite p ∧ IsNoncomposite q ∧
      p < n ∧ n < q ∧ p + q = 2 * n ∧
      ∀ a : ℕ, 0 < a → a < p → ¬ IsNoncomposite (2 * n - a) := by
  have hop : p % 2 = 1 := by
    rcases hp with h | h
    · omega
    · exact h.mod_two_eq_one_iff_ne_two.mpr hne
  obtain ⟨q, hq, hbig, hc⟩ :=
    Nat.exists_prime_gt_modEq_one (2 * B + p + 2) (Nat.factorial_pos p).ne'
  have hoq := hq.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hmod : p.factorial ∣ q - 1 := (Nat.modEq_iff_dvd' hq.pos).mp hc.symm
  let n := (p + q) / 2
  have he : p + q = 2 * n := by omega
  refine ⟨n, q, by omega, by omega, hp, Or.inr hq, by omega, by omega, he, ?_⟩
  intro a ha hap
  let d := p - a + 1
  have hd : 2 ≤ d := by omega
  have hdp : d ≤ p := by omega
  have hf : d ∣ p.factorial := Nat.dvd_factorial (by omega) hdp
  have hdiv : d ∣ 2 * n - a := by
    rw [show 2 * n - a = (q - 1) + d by omega]
    exact dvd_add (hf.trans hmod) (dvd_refl d)
  rintro (h | h)
  · omega
  · rcases h.eq_one_or_self_of_dvd d hdiv with h1 | h2 <;> omega

set_option maxHeartbeats 800000 in
/-- The cube-root sieve count is the sum of the prime-pair count and a
bilinear count with both factors prime. No multiplicity factor is needed
for squares, since the factors are taken in nondecreasing order. -/
theorem sieve_identity (n : ℕ) (hn : 2 ≤ n) :
    ((range n).filter fun p => p.Prime ∧ 2 * n < (2 * n - p).minFac ^ 3).card =
      ((range n).filter fun p => p.Prime ∧ (2 * n - p).Prime).card +
      (((range (2 * n)) ×ˢ (range (2 * n))).filter fun z =>
        z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ 2 * n < z.1 ^ 3 ∧
        n < z.1 * z.2 ∧ (2 * n - z.1 * z.2).Prime).card := by
  let A := (range n).filter fun p => p.Prime ∧ 2 * n < (2 * n - p).minFac ^ 3
  let D := ((range (2 * n)) ×ˢ (range (2 * n))).filter fun z =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ 2 * n < z.1 ^ 3 ∧
    n < z.1 * z.2 ∧ (2 * n - z.1 * z.2).Prime
  have good : (A.filter fun p => (2 * n - p).Prime) =
      (range n).filter fun p => p.Prime ∧ (2 * n - p).Prime := by
    ext p
    simp only [A, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨hp, ha, -⟩, hb⟩
      exact ⟨hp, ha, hb⟩
    · rintro ⟨hp, ha, hb⟩
      refine ⟨⟨hp, ha, ?_⟩, hb⟩
      rw [hb.minFac_eq, pow_succ]
      exact lt_of_lt_of_le (show 2 * n < (2 * n - p) * 2 by omega)
        (Nat.mul_le_mul (Nat.le_pow (by decide)) hb.two_le)
  have bad : D.card = (A.filter fun p => ¬ (2 * n - p).Prime).card := by
    refine card_bij (fun z _ => 2 * n - z.1 * z.2) ?_ ?_ ?_
    · rintro ⟨q, r⟩ hz
      simp only [D, mem_filter] at hz
      obtain ⟨-, hq, hr, hle, hcut, hnr, hp⟩ := hz
      have hp2 := hp.two_le
      have he : 2 * n - (2 * n - q * r) = q * r := by omega
      simp only [A, mem_filter, mem_range, he, least_factor hq hr hle]
      exact ⟨⟨by omega, hp, hcut⟩, Nat.not_prime_mul hq.ne_one hr.ne_one⟩
    · rintro ⟨q, r⟩ hz ⟨u, v⟩ hw h
      simp only [D, mem_filter] at hz hw
      obtain ⟨-, hq, hr, hqr, -, -, hp⟩ := hz
      obtain ⟨-, hu, hv, huv, -, -, ht⟩ := hw
      have hp2 := hp.two_le
      have ht2 := ht.two_le
      change 2 * n - q * r = 2 * n - u * v at h
      have he : q * r = u * v := by omega
      have eq := congrArg Nat.minFac he
      rw [least_factor hq hr hqr, least_factor hu hv huv] at eq
      subst u
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hq.pos he)
    · intro p hp
      simp only [A, mem_filter, mem_range] at hp
      obtain ⟨⟨hlt, hprime, hrough⟩, hc⟩ := hp
      let q := (2 * n - p).minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      obtain ⟨r, hr, hle, he⟩ := semiprime_of_rough_composite (by omega) hc
        (lt_of_le_of_lt (Nat.sub_le _ _) hrough)
      change 2 * n - p = q * r at he
      have hrq : r ≤ q * r := Nat.le_mul_of_pos_left r hq.pos
      have hp2 := hprime.two_le
      have eq : 2 * n - q * r = p := by omega
      refine ⟨(q, r), ?_, eq⟩
      change q ≤ r at hle
      simp only [D, mem_filter, mem_product, mem_range]
      exact ⟨⟨by omega, by omega⟩, hq, hr, hle, hrough, by omega, eq.symm ▸ hprime⟩
  have h := card_filter_add_card_filter_not (s := A) (fun p => (2 * n - p).Prime)
  rw [good, ← bad] at h
  exact h.symm

/-- Lower estimate after removing small prime factors from the partners. -/
def H1 : Prop :=
  ∀ n : ℕ, 200 ≤ n →
    (3 * (n : ℝ) / (2 * Real.log n ^ 2)) *
        (∏ q ∈ n.primeFactors.erase 2, ((q : ℝ) - 1) / ((q : ℝ) - 2)) <
      (((range n).filter fun p => p.Prime ∧ 2 * n < (2 * n - p).minFac ^ 3).card : ℝ)

/-- Upper estimate for balanced prime products with prime complement. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 ≤ n →
    ((((range (2 * n)) ×ˢ (range (2 * n))).filter fun z =>
        z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ 2 * n < z.1 ^ 3 ∧
        n < z.1 * z.2 ∧ (2 * n - z.1 * z.2).Prime).card : ℝ) ≤
      (3 * (n : ℝ) / (2 * Real.log n ^ 2)) *
        (∏ q ∈ n.primeFactors.erase 2, ((q : ℝ) - 1) / ((q : ℝ) - 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a154723.main := by
  intro h1 h2 n hn
  by_cases hs : n < 200
  · exact small_rows n hn hs
  have ht := Nat.le_of_not_lt hs
  have h := lt_of_le_of_lt (h2 n ht) (h1 n ht)
  rw [sieve_identity n hn, Nat.cast_lt] at h
  have hpos := Nat.pos_of_lt_add_left h
  obtain ⟨p, hp⟩ := card_pos.mp hpos
  obtain ⟨hpn, hpr, hb⟩ := mem_filter.mp hp
  have hlt := mem_range.mp hpn
  exact ⟨p, 2 * n - p, Or.inr hpr, Or.inr hb, hlt, by omega, by omega⟩

end OMA.R_oeis_a154723_R2
