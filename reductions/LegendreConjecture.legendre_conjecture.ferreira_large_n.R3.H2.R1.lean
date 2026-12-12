import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3

/-!
# Two ranges for the smaller factor in the semiprime estimate

Credit: @Cameron64

The first factor p is at most n - floor(sqrt(n)). We count the prime
cofactors in its quotient interval and split this sum at p^10 = n^7.
-/

namespace OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3_H2_R1

open Finset Filter

/-- For two odd factors of a number in the first half of a square interval,
the smaller factor is at most `n - n.sqrt`. -/
theorem odd_factor_bound {n p q : Nat}
    (hp : p % 2 = 1) (hq : q % 2 = 1) (hpq : p ≤ q)
    (hlo : n * n < p * q) (hhi : p * q ≤ n * n + n) :
    p ≤ n - n.sqrt := by
  have hpn : p ≤ n := by
    apply Classical.byContradiction
    intro h
    have hl : n + 1 ≤ p := by omega
    have hm := Nat.mul_le_mul hl (Nat.le_trans hl hpq)
    have he : (n + 1) * (n + 1) = n * n + n + n + 1 := by grind only
    omega
  let a := n - p
  have hsum : p + a = n := by dsimp [a]; omega
  have hid : p * (n + a) + a * a = n * n := by
    rw [← hsum]
    grind only
  have hs : n + a < q := by
    apply Classical.byContradiction
    intro h
    have hm := Nat.mul_le_mul_left p (Nat.le_of_not_gt h)
    omega
  -- The next candidate of the same parity is at least two units away.
  have hq2 : n + a + 2 ≤ q := by omega
  have hm := Nat.mul_le_mul_left p hq2
  have hid2 : p * (n + a + 2) + (a + 1) * (a + 1) = n * n + n + n + 1 := by
    rw [← hsum]
    grind only
  have hsquare : n < (a + 1) * (a + 1) := by omega
  have hroot : n.sqrt ≤ a := by
    apply Classical.byContradiction
    intro h
    have hnext : a + 1 ≤ n.sqrt := by omega
    have hmul := Nat.mul_le_mul hnext hnext
    have hfloor := Nat.sqrt_le n
    omega
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/86a447fb90aaa53bfb1ac825dc2c21107802a467/reductions/Oppermann.oppermann_conjecture.parts.i.R1.H2.R2.lean (via LTS Wiki)
-- The minFac argument and sigma-bijection pattern are adapted from @csjune.
private theorem least_factor_of_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) : (p * q).minFac = p := by
  have product : 1 < p * q := by nlinarith [hp.two_le, hq.two_le]
  have hm := Nat.minFac_prime (n := p * q) (by omega)
  have small := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases hm.dvd_mul.mp (Nat.minFac_dvd (p * q)) with d | d
  · exact (Nat.prime_dvd_prime_iff_eq hm hp).mp d
  · have e := (Nat.prime_dvd_prime_iff_eq hm hq).mp d
    omega

private theorem count_primes_Ioc {a b : ℕ} (hab : a ≤ b) :
    ((Ioc a b).filter Nat.Prime).card = b.primeCounting - a.primeCounting := by
  have hset : (Ioc a b).filter Nat.Prime = b.primesLE \ a.primesLE := by
    ext m
    simp only [mem_filter, mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    by_cases h : m.Prime
    · simp [h]
      omega
    · simp [h]
  have hsub : a.primesLE ⊆ b.primesLE := fun _ hm =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hm).1.trans hab, (Nat.mem_primesLE.mp hm).2⟩
  rw [hset, card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]

/-- Count by the smaller prime, including both the parity cutoff and the exact R3 endpoints. -/
theorem rough_semiprime_count (n : ℕ) (hn : 3 ≤ n) :
    ((Ioc (n ^ 2) (n ^ 2 + n)).filter
      (fun m => n ^ 2 + n < m.minFac ^ 3 ∧ (m / m.minFac).Prime)).card =
    ∑ p ∈ ((n - n.sqrt).primesLE.filter (fun p => n ^ 2 + n < p ^ 3)),
      (((n ^ 2 + n) / p).primeCounting - ((n ^ 2) / p).primeCounting) := by
  let P := (n - n.sqrt).primesLE.filter (fun p => n ^ 2 + n < p ^ 3)
  let Q := fun p => (Ioc ((n ^ 2) / p) ((n ^ 2 + n) / p)).filter Nat.Prime
  let S := (Ioc (n ^ 2) (n ^ 2 + n)).filter
    (fun m => n ^ 2 + n < m.minFac ^ 3 ∧ (m / m.minFac).Prime)
  have forward {m : ℕ} (h : m ∈ S) :
      (⟨m.minFac, m / m.minFac⟩ : Σ _ : ℕ, ℕ) ∈ P.sigma Q := by
    obtain ⟨hw, hcut, hq⟩ := mem_filter.mp h
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hw
    have hsize : 8 < n ^ 2 + n := by nlinarith
    have hp := Nat.minFac_prime (n := m) (by nlinarith)
    have hprod := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hprod' := Nat.div_mul_cancel (Nat.minFac_dvd m)
    have hpq : m.minFac ≤ m / m.minFac :=
      Nat.minFac_le_of_dvd hq.two_le ⟨m.minFac, hprod'.symm⟩
    have hp2 : m.minFac ≠ 2 := by
      rintro e
      rw [e] at hcut
      omega
    have hp_ge := hp.two_le
    have hq2 : m / m.minFac ≠ 2 := by omega
    have hbound := odd_factor_bound (n := n) (hp.eq_two_or_odd.resolve_left hp2)
      (hq.eq_two_or_odd.resolve_left hq2) hpq
      (by simpa only [hprod, ← pow_two] using hlo)
      (by simpa only [hprod, ← pow_two] using hhi)
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hbound, hp⟩, hcut⟩, ?_⟩
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hq⟩
    · apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
      simpa only [hprod'] using hlo
    · apply (Nat.le_div_iff_mul_le hp.pos).mpr
      simpa only [hprod'] using hhi
  have backward {w : Σ _ : ℕ, ℕ} (h : w ∈ P.sigma Q) :
      w.1 * w.2 ∈ S ∧ (w.1 * w.2).minFac = w.1 := by
    rcases w with ⟨p, q⟩
    obtain ⟨hpP, hqQ⟩ := mem_sigma.mp h
    change p ∈ P at hpP
    change q ∈ Q p at hqQ
    obtain ⟨hpS, hcut⟩ := mem_filter.mp hpP
    obtain ⟨hbound, hp⟩ := Nat.mem_primesLE.mp hpS
    obtain ⟨hqS, hq⟩ := mem_filter.mp hqQ
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hqS
    have hlo := (Nat.div_lt_iff_lt_mul hp.pos).mp hl
    have hhi := (Nat.le_div_iff_mul_le hp.pos).mp hr
    rw [Nat.mul_comm q p] at hlo hhi
    have hpn : p ≤ n := by omega
    have hnq : n < q := by
      by_contra! hc
      have hle := Nat.mul_le_mul hpn hc
      rw [← pow_two] at hle
      omega
    have hleast := least_factor_of_pair hp hq (hpn.trans_lt hnq)
    change p * q ∈ S ∧ (p * q).minFac = p
    refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, hhi⟩, ?_⟩, hleast⟩
    simpa only [hleast, Nat.mul_div_cancel_left q hp.pos] using And.intro hcut hq
  change S.card = ∑ p ∈ P, _
  calc
    S.card = (P.sigma Q).card := by
      apply card_bij' (fun m _ => (⟨m.minFac, m / m.minFac⟩ : Σ _ : ℕ, ℕ))
        (fun w _ => w.1 * w.2)
      · exact fun _ h => forward h
      · exact fun _ h => (backward h).1
      · exact fun m _ => Nat.mul_div_cancel' (Nat.minFac_dvd m)
      · rintro ⟨p, q⟩ h
        have eq := (backward h).2
        have hp := (Nat.mem_primesLE.mp (mem_filter.mp (mem_sigma.mp h).1).1).2
        dsimp at eq hp ⊢
        rw [eq, Nat.mul_div_cancel_left q hp.pos]
    _ = ∑ p ∈ P, (Q p).card := card_sigma _ _
    _ = _ := by
      apply sum_congr rfl
      intro p _
      exact count_primes_Ioc (Nat.div_le_div_right (Nat.le_add_right _ _))

/-- Small-factor contribution, with the cutoff written in exact integer powers.
The modulus-one Brun–Titchmarsh inequality and partial summation give a paper
bound of 2 log(7/6) times n / log n, below this allocation. -/
def H1 : Prop := ∀ᶠ n : ℕ in Filter.atTop,
    20 * (∑ p ∈ (((n - n.sqrt).primesLE.filter (fun p => n ^ 2 + n < p ^ 3)).filter
      (fun p => p ^ 10 ≤ n ^ 7)),
      (((n ^ 2 + n) / p).primeCounting - ((n ^ 2) / p).primeCounting)) ≤
      9 * (n / Nat.log 2 n)

/-- Large-factor contribution, counting prime cofactors in the exact quotient
interval for each smaller prime. A uniform estimate on this sum is still needed. -/
def H2 : Prop := ∀ᶠ n : ℕ in Filter.atTop,
    20 * (∑ p ∈ (((n - n.sqrt).primesLE.filter (fun p => n ^ 2 + n < p ^ 3)).filter
      (fun p => n ^ 7 < p ^ 10)),
      (((n ^ 2 + n) / p).primeCounting - ((n ^ 2) / p).primeCounting)) ≤
      11 * (n / Nat.log 2 n)

theorem main : H1 → H2 → OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3.H2 := by
  intro small large
  filter_upwards [small, large, Filter.eventually_ge_atTop (3 : ℕ)] with n hs hl hn
  rw [rough_semiprime_count n hn]
  let P := (n - n.sqrt).primesLE.filter (fun p => n ^ 2 + n < p ^ 3)
  let w (p : ℕ) := ((n ^ 2 + n) / p).primeCounting - ((n ^ 2) / p).primeCounting
  have parts := Finset.sum_filter_add_sum_filter_not P (fun p => p ^ 10 ≤ n ^ 7) w
  simp only [not_le] at parts
  change 20 * (∑ p ∈ P.filter (fun p => p ^ 10 ≤ n ^ 7), w p) ≤ 9 * (n / Nat.log 2 n) at hs
  change 20 * (∑ p ∈ P.filter (fun p => n ^ 7 < p ^ 10), w p) ≤ 11 * (n / Nat.log 2 n) at hl
  change (∑ p ∈ P, w p) ≤ n / Nat.log 2 n
  omega

end OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3_H2_R1
