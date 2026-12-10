import OMAReductions.R_oeis_a110074_R1_H2_R1
import Mathlib

-- Proof of H1 of the unmerged reduction oeis-a110074.R1.H2.R1 (four distinct prime factors).
-- Parts of this file are adapted from reductions/oeis-a110074.R1.H2.R1.lean:
-- * in OMA.solution, the block hsmall (every prime factor is at least 7) is copied from the
--   lemma at_least_four there, and the sorted and nodup setup, the grind orderings, the
--   coprimality chain and the totient rewrite follow the three-factor branch of that lemma;
-- * in a110074_four_impossible, the zify opening and the step that is linear in the last
--   factor (a * (s - 1) + 1 = b * s, hence (a - b) * s = a - 1 and s = (a - 1) / (a - b))
--   follow the lemma three_factor_impossible there.
-- The bounds lemma a110074_four_bounds and the Bool certificate okAll are new here.

lemma a110074_four_bounds (p q r s : ℤ) (hp : 7 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h : 6 * (p - 1) * (q - 1) * (r - 1) * (s - 1) + 1 = 5 * p * q * r * s) :
    p < 24 ∧ q < 108 ∧ 5 * p * q < 6 * ((p - 1) * (q - 1)) ∧
    r * (6 * ((p - 1) * (q - 1)) - 5 * p * q) < 12 * ((p - 1) * (q - 1)) ∧
    5 * p * q * r < 6 * ((p - 1) * (q - 1)) * (r - 1) := by
  have hA : 36 ≤ (p - 1) * (q - 1) := by nlinarith
  have h1 : (6 * ((p - 1) * (q - 1)) * (r - 1) - 5 * p * q * r) * s
      = 6 * ((p - 1) * (q - 1)) * (r - 1) - 1 := by linear_combination h
  have ha : 2 ≤ 6 * ((p - 1) * (q - 1)) * (r - 1) := by nlinarith
  have hab : 0 < 6 * ((p - 1) * (q - 1)) * (r - 1) - 5 * p * q * r := by
    by_contra! hc
    nlinarith
  have hd : 6 * ((p - 1) * (q - 1)) * (r - 1) - 5 * p * q * r
      = r * (6 * ((p - 1) * (q - 1)) - 5 * p * q) - 6 * ((p - 1) * (q - 1)) := by ring
  have hre : r * (6 * ((p - 1) * (q - 1)) - 5 * p * q) < 12 * ((p - 1) * (q - 1)) := by
    by_contra! hc
    have h2 : (6 * ((p - 1) * (q - 1)) * (r - 1) - 5 * p * q * r) * (r + 1)
        ≤ 6 * ((p - 1) * (q - 1)) * (r - 1) - 1 := by
      rw [← h1]; exact mul_le_mul_of_nonneg_left (by omega) hab.le
    rw [hd] at h2
    nlinarith
  have he : 0 < 6 * ((p - 1) * (q - 1)) - 5 * p * q := by
    by_contra! hc
    nlinarith
  have hqe : q * (6 * ((p - 1) * (q - 1)) - 5 * p * q) < 12 * ((p - 1) * (q - 1)) := by
    nlinarith
  have hpq' : (p - 6) * (q - 18) < 90 := by
    have : (6 * ((p - 1) * (q - 1)) - 5 * p * q) < 12 * (p - 1) := by nlinarith
    nlinarith
  refine ⟨?_, ?_, by linarith, hre, by linarith⟩
  · by_contra! hc
    nlinarith
  · by_contra! hc
    nlinarith

def okR (p q r : ℕ) : Bool :=
  let a := 6 * ((p - 1) * (q - 1)) * (r - 1)
  let b := 5 * p * q * r
  !(decide (q < r) && decide (b < a) && decide ((a - 1) % (a - b) = 0) &&
    decide (r < (a - 1) / (a - b)) && decide ((a - 1) / (a - b) % 5 ≠ 0))

def okPQ (p q : ℕ) : Bool :=
  !(decide (7 ≤ p) && decide (p < q) && decide (q % 7 ≠ 0)) ||
    (List.range (12 * ((p - 1) * (q - 1)) / (6 * ((p - 1) * (q - 1)) - 5 * p * q) + 1)).all
      (fun r => okR p q r)

def okAll : Bool := (List.range 24).all fun p => (List.range 108).all fun q => okPQ p q

theorem okAll_true : okAll = true := by decide +kernel

lemma a110074_cert_apply {p q r : ℕ} (hp24 : p < 24) (hq108 : q < 108) (h7 : 7 ≤ p) (hpq : p < q)
    (hq7 : q % 7 ≠ 0) (he : 0 < 6 * ((p - 1) * (q - 1)) - 5 * p * q)
    (hr : r * (6 * ((p - 1) * (q - 1)) - 5 * p * q) < 12 * ((p - 1) * (q - 1))) :
    okR p q r = true := by
  have h := okAll_true
  unfold okAll at h
  rw [List.all_eq_true] at h
  have h1 := h p (List.mem_range.mpr hp24)
  rw [List.all_eq_true] at h1
  have h2 := h1 q (List.mem_range.mpr hq108)
  unfold okPQ at h2
  have hc : (decide (7 ≤ p) && decide (p < q) && decide (q % 7 ≠ 0)) = true := by
    simp [h7, hpq, hq7]
  rw [hc] at h2
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at h2
  apply h2
  have : r ≤ 12 * ((p - 1) * (q - 1)) / (6 * ((p - 1) * (q - 1)) - 5 * p * q) :=
    (Nat.le_div_iff_mul_le he).mpr hr.le
  omega

lemma a110074_four_impossible {p q r s : ℕ} (hp7 : 7 ≤ p) (hpq : p < q) (hqr : q < r)
    (hrs : r < s) (hq7 : q % 7 ≠ 0) (hs5 : s % 5 ≠ 0)
    (h : 6 * (p - 1) * (q - 1) * (r - 1) * (s - 1) + 1 = 5 * p * q * r * s) : False := by
  have hz := h
  zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show 1 ≤ r by omega,
    show 1 ≤ s by omega] at hz
  obtain ⟨h24, h108, he, hre, hba⟩ :=
    a110074_four_bounds p q r s (by exact_mod_cast hp7) (by exact_mod_cast hpq)
      (by exact_mod_cast hqr) (by exact_mod_cast hrs) hz
  have h24' : p < 24 := by exact_mod_cast h24
  have h108' : q < 108 := by exact_mod_cast h108
  have he' : 5 * p * q < 6 * ((p - 1) * (q - 1)) := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega]; exact he
  have hre' : r * (6 * ((p - 1) * (q - 1)) - 5 * p * q) < 12 * ((p - 1) * (q - 1)) := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega, he'.le]; exact hre
  have hba' : 5 * p * q * r < 6 * ((p - 1) * (q - 1)) * (r - 1) := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show 1 ≤ r by omega]; exact hba
  have hok := a110074_cert_apply h24' h108' hp7 hpq hq7 (by omega) hre'
  set a := 6 * ((p - 1) * (q - 1)) * (r - 1) with ha
  set b := 5 * p * q * r with hb
  have heq : a * (s - 1) + 1 = b * s := by
    rw [ha, hb]; rw [← h]; ring
  have hsa : a * (s - 1) + a = a * s := by
    calc a * (s - 1) + a = a * ((s - 1) + 1) := by ring
      _ = a * s := by congr 1; omega
  have hmul : (a - b) * s = a - 1 := by rw [Nat.sub_mul]; omega
  have hpos : 0 < a - b := by omega
  have hdiv : (a - 1) % (a - b) = 0 := Nat.mod_eq_zero_of_dvd ⟨s, hmul.symm⟩
  have hquo : (a - 1) / (a - b) = s := by rw [← hmul, Nat.mul_div_cancel_left _ hpos]
  unfold okR at hok
  simp only [← ha, ← hb, hdiv, hquo] at hok
  simp [hqr, hba', hrs, hs5] at hok

theorem OMA.solution : OMA.R_oeis_a110074_R1_H2_R1.H1 := by
  intro v ho hc h5 hs hf he _
  have hprod := Nat.prod_primeFactorsList hs.ne_zero
  have hsmall (p : ℕ) (hm : p ∈ v.primeFactorsList) : 7 ≤ p ∧ p.Prime := by
    have hp := Nat.prime_of_mem_primeFactorsList hm
    have hd := Nat.dvd_of_mem_primeFactorsList hm
    refine ⟨?_, hp⟩
    by_contra! hn
    have h2 := ho.not_two_dvd_nat
    have h3 := (show (3:ℕ).Prime by decide).coprime_iff_not_dvd.mp hc
    interval_cases p <;> norm_num at hp <;> contradiction
  have sorted := (Nat.primeFactorsList_sorted v).pairwise
  have nodup := hs.nodup_primeFactorsList
  obtain ⟨p, l, hl1⟩ := List.exists_cons_of_length_eq_add_one hf
  have hl3 : l.length = 3 := by rw [hl1] at hf; simpa using hf
  obtain ⟨q, r, s, hl⟩ := List.length_eq_three.mp hl3
  subst hl
  obtain ⟨h7, hp⟩ := hsmall p (by simp [hl1])
  obtain ⟨_, hq⟩ := hsmall q (by simp [hl1])
  obtain ⟨_, hr⟩ := hsmall r (by simp [hl1])
  obtain ⟨hs7, hs⟩ := hsmall s (by simp [hl1])
  rw [hl1] at sorted nodup hprod
  simp at sorted nodup hprod
  have hpq : p < q := by grind
  have hqr : q < r := by grind
  have hrs : r < s := by grind
  have hcrs := (Nat.coprime_primes hr hs).mpr hrs.ne
  have hcq := ((Nat.coprime_primes hq hr).mpr hqr.ne).mul_right
    ((Nat.coprime_primes hq hs).mpr (hqr.trans hrs).ne)
  have hcp := ((Nat.coprime_primes hp hq).mpr hpq.ne).mul_right
    (((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).mul_right
      ((Nat.coprime_primes hp hs).mpr (hpq.trans (hqr.trans hrs)).ne))
  rw [← hprod, Nat.totient_mul hcp, Nat.totient_mul hcq, Nat.totient_mul hcrs,
    Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_prime hr,
    Nat.totient_prime hs] at he
  have hq7 : q % 7 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hs5 : s % 5 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hs).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  exact a110074_four_impossible h7 hpq hqr hrs hq7 hs5 (by
    have : 6 * (p - 1) * (q - 1) * (r - 1) * (s - 1) = 6 * ((p - 1) * ((q - 1) * ((r - 1) * (s - 1)))) := by ring
    have h' : 5 * p * q * r * s = 5 * (p * (q * (r * s))) := by ring
    rw [this, h']; exact he)
