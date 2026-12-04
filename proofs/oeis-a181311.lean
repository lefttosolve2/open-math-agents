import OMAStatements.S_oeis_a181311

namespace OMA

open scoped ArithmeticFunction.sigma

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => 1 + p * geom p e

private theorem sigma_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p ^ e) = geom p e := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ', pow_zero, ← Finset.mul_sum, ih, geom, Nat.add_comm]

private theorem sigma_mul {a b : ℕ} (h : a.Coprime b) :
    σ 1 (a * b) = σ 1 a * σ 1 b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private theorem sigma_split {r p : ℕ} (hr : 0 < r) (hp : p.Prime) :
    σ 1 r = geom p (r.factorization p) * σ 1 (ordCompl[p] r) := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self r p]
  rw [sigma_mul ((Nat.coprime_ordCompl hp hr.ne').pow_left _), sigma_prime_pow hp]

private theorem geom_pos (p e : ℕ) : 0 < geom p e := by
  cases e <;> simp [geom]

private theorem sigma_mul_prime_le {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    σ 1 (p * r) ≤ (p + 1) * σ 1 r := by
  rw [sigma_split (Nat.mul_pos hp.pos hr) hp, sigma_split hr hp,
    Nat.ordCompl_mul, show ordCompl[p] p = 1 by
      simpa using Nat.ordCompl_self_pow (k := 1) hp,
    one_mul, Nat.factorization_mul hp.ne_zero hr.ne', Finsupp.add_apply,
    hp.factorization_self, Nat.add_comm 1, geom, ← mul_assoc]
  apply Nat.mul_le_mul_right
  have := geom_pos p (r.factorization p)
  rw [Nat.add_mul]
  omega

-- If the remaining prime factors are at least k, fewer than k^(j+1)
-- permits at most j prime factors counted with multiplicity.
private theorem sigma_bound (k j : ℕ) {r : ℕ} (hr : 0 < r)
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ r → k ≤ p) (hsize : r < k ^ (j + 1)) :
    σ 1 r * k ^ j ≤ r * (k + 1) ^ j := by
  induction j generalizing r with
  | zero =>
    have heq : r = 1 := by
      by_contra hne
      have hmin := hlarge _ (Nat.minFac_prime hne) (Nat.minFac_dvd r)
      have hle := Nat.le_of_dvd hr (Nat.minFac_dvd r)
      simp at hsize
      omega
    simp [heq]
  | succ j ih =>
    by_cases heq : r = 1
    · simpa [heq] using
        (Nat.pow_le_pow_left (show k ≤ k + 1 by omega) (j + 1))
    obtain ⟨m, hm⟩ := Nat.minFac_dvd r
    let p := r.minFac
    have hp : p.Prime := Nat.minFac_prime heq
    change r = p * m at hm
    have hkp : k ≤ p := hlarge p hp (Nat.minFac_dvd r)
    have hmpos : 0 < m := by
      by_contra h
      have : m = 0 := by omega
      simp [hm, this] at hr
    have hmsize : m < k ^ (j + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := k)
      calc
        k * m ≤ p * m := Nat.mul_le_mul_right _ hkp
        _ = r := hm.symm
        _ < k * k ^ (j + 1) := by simpa [pow_succ'] using hsize
    have him := ih hmpos (fun q hq hqm =>
      hlarge q hq (hm ▸ dvd_mul_of_dvd_right hqm p)) hmsize
    have hratio : (p + 1) * k ≤ p * (k + 1) := by
      simpa [Nat.add_mul, Nat.mul_add] using Nat.add_le_add_left hkp (p * k)
    rw [hm, pow_succ, pow_succ]
    calc
      σ 1 (p * m) * (k ^ j * k) ≤ (p + 1) * σ 1 m * (k ^ j * k) :=
        Nat.mul_le_mul_right _ (sigma_mul_prime_le hp hmpos)
      _ = ((p + 1) * k) * (σ 1 m * k ^ j) := by ac_rfl
      _ ≤ (p * (k + 1)) * (m * (k + 1) ^ j) := Nat.mul_le_mul hratio him
      _ = p * m * ((k + 1) ^ j * (k + 1)) := by ac_rfl

-- The state records a cofactor bound, the divisor sum of the prime powers
-- already removed, and the smallest allowed prime of the cofactor.
private def check : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, bound, weight, k =>
    let j := Nat.log k bound
    decide (weight * bound * (k + 1) ^ j < 219477024 * k ^ j)
  | f + 1, bound, weight, k =>
    let j := Nat.log k bound
    if weight * bound * (k + 1) ^ j < 219477024 * k ^ j then true
    else if k.Prime then
      (List.range (j + 1)).all fun e =>
        check f (bound / k ^ e) (weight * geom k e) (k + 1)
    else
      check f bound weight (k + 1)

private theorem check_bound (bound weight k : ℕ) (hk : 1 < k) {r : ℕ}
    (hr : 0 < r) (hrb : r ≤ bound) (hlarge : ∀ p : ℕ, p.Prime → p ∣ r → k ≤ p)
    (h : weight * bound * (k + 1) ^ Nat.log k bound <
      219477024 * k ^ Nat.log k bound) :
    weight * σ 1 r < 219477024 := by
  have hσ := sigma_bound k (Nat.log k bound) hr hlarge
    (hrb.trans_lt (Nat.lt_pow_succ_log_self hk bound))
  apply Nat.lt_of_mul_lt_mul_right
  calc
    weight * σ 1 r * k ^ Nat.log k bound ≤ weight * (r * (k + 1) ^ Nat.log k bound) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hσ
    _ ≤ weight * bound * (k + 1) ^ Nat.log k bound := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hrb)
    _ < 219477024 * k ^ Nat.log k bound := h

private theorem check_sound (fuel bound weight k : ℕ) (hk : 1 < k)
    (hc : check fuel bound weight k = true) {r : ℕ} (hr : 0 < r)
    (hrb : r ≤ bound) (hlarge : ∀ p : ℕ, p.Prime → p ∣ r → k ≤ p) :
    weight * σ 1 r < 219477024 := by
  induction fuel generalizing bound weight k r with
  | zero =>
    exact check_bound bound weight k hk hr hrb hlarge (of_decide_eq_true hc)
  | succ fuel ih =>
    simp only [check] at hc
    split at hc
    · rename_i h
      exact check_bound bound weight k hk hr hrb hlarge h
    · split at hc
      · rename_i hp
        let e := r.factorization k
        let m := ordCompl[k] r
        have hmpos : 0 < m := Nat.ordCompl_pos k hr.ne'
        have hpow : k ^ e ≤ bound := (Nat.ordProj_le k hr.ne').trans hrb
        have he : e ∈ List.range (Nat.log k bound + 1) :=
          List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hk hpow))
        have hm : m ≤ bound / k ^ e := Nat.div_le_div_right hrb
        have hnext : ∀ p : ℕ, p.Prime → p ∣ m → k + 1 ≤ p := by
          intro p hprime hd
          have hle := hlarge p hprime (hd.trans (Nat.ordCompl_dvd r k))
          have hne : p ≠ k := by
            intro h
            apply Nat.not_dvd_ordCompl hp hr.ne'
            change k ∣ m
            simpa only [h] using hd
          omega
        have hh := ih _ _ _ (by omega) (List.all_eq_true.mp hc e he) hmpos hm hnext
        simpa only [sigma_split hr hp, ← Nat.mul_assoc] using hh
      · rename_i hp
        exact ih _ _ _ (by omega) hc hr hrb fun p hprime hd => by
          have hle := hlarge p hprime hd
          have hne : p ≠ k := fun h => hp (h ▸ hprime)
          omega

private theorem record_check : check 27 46846799 1 2 = true := by
  decide +kernel

private def factorValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * factorValue rest

private def factorSum : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => geom p e * factorSum rest

private def validFactors : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: rest =>
    decide (p.Prime ∧ (p ^ e).Coprime (factorValue rest)) && validFactors rest

private theorem factorSum_correct (factors : List (ℕ × ℕ))
    (h : validFactors factors = true) : σ 1 (factorValue factors) = factorSum factors := by
  induction factors with
  | nil => simp [factorValue, factorSum]
  | cons pe rest ih =>
    obtain ⟨p, e⟩ := pe
    simp only [validFactors, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [factorValue, factorSum, sigma_mul h.1.2, sigma_prime_pow h.1.1, ih h.2]

private theorem sigma_certificate (factors : List (ℕ × ℕ)) (n s : ℕ)
    (h : factorValue factors = n ∧ factorSum factors = s ∧ validFactors factors = true) :
    σ 1 n = s := by
  rw [← h.1, ← h.2.1]
  exact factorSum_correct factors h.2.2

private theorem sigma_counterexample : σ 1 46846800 = 219477024 :=
  sigma_certificate [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 2)] _ _ (by decide)

private theorem highlyAbundant_counterexample :
    S_oeis_a181311.IsHighlyAbundant 46846800 := by
  refine ⟨by decide, ?_⟩
  intro r hr hrn
  change (∑ d ∈ r.divisors, d) < ∑ d ∈ (46846800 : ℕ).divisors, d
  rw [← ArithmeticFunction.sigma_one_apply, ← ArithmeticFunction.sigma_one_apply,
    sigma_counterexample]
  simpa only [one_mul] using
    (check_sound 27 46846799 1 2 (by decide) record_check hr (by omega)
      fun p hp _ => hp.two_le)

private theorem beaten_by {n w : ℕ} (hw : 0 < w) (hlt : w < n)
    (hσ : σ 1 n ≤ σ 1 w) : ¬ S_oeis_a181311.IsHighlyAbundant n := by
  intro h
  apply (not_lt_of_ge hσ)
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply]
  exact h.2 w hw hlt

-- Scaling each divisor of a by k embeds the divisors of a into those of k*a.
private theorem scaled_sigma_le (a k : ℕ) (ha : 0 < a) (hk : 0 < k) :
    k * σ 1 a ≤ σ 1 (a * k) := by
  let emb : ℕ ↪ ℕ := ⟨fun d => k * d, fun _ _ h => Nat.eq_of_mul_eq_mul_left hk h⟩
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply, Finset.mul_sum]
  change (∑ d ∈ a.divisors, id (emb d)) ≤ _
  rw [← Finset.sum_map]
  apply Finset.sum_le_sum_of_subset
  intro d hd
  obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hd
  rw [Nat.mem_divisors] at he ⊢
  refine ⟨?_, (Nat.mul_pos ha hk).ne'⟩
  change k * e ∣ a * k
  simpa only [mul_comm a k] using Nat.mul_dvd_mul_left k he.1

private theorem no_large_prime (p : ℕ) (hp : p.Prime) (hlarge : 41 ≤ p) :
    ¬ S_oeis_a181311.IsHighlyAbundant (46846800 * p) := by
  let k := (46846800 * p - 1) / 36756720
  have hk : 0 < k := by dsimp [k]; omega
  have hlt : 36756720 * k < 46846800 * p := by dsimp [k]; omega
  have hc : Nat.Coprime 46846800 p := by
    apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have hfac : 46846800 = 2 ^ 4 * 3 ^ 2 * 5 ^ 2 * 7 * 11 * 13 ^ 2 := by decide
    rw [hfac] at hd
    simp only [hp.dvd_mul, hp.prime.dvd_pow_iff_dvd (by decide : 4 ≠ 0),
      hp.prime.dvd_pow_iff_dvd (by decide : 2 ≠ 0), or_assoc] at hd
    rcases hd with h | h | h | h | h | h <;>
      have := Nat.le_of_dvd (by decide) h <;> omega
  refine beaten_by (Nat.mul_pos (by decide) hk) hlt ?_
  rw [sigma_mul hc, sigma_counterexample, ← pow_one p, sigma_prime_pow hp]
  change 219477024 * (1 + p * 1) ≤ σ 1 (36756720 * k)
  have hbase : σ 1 36756720 = 179988480 :=
    sigma_certificate [(2, 4), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)]
      _ _ (by decide)
  have hscale := scaled_sigma_le 36756720 k (by decide) hk
  rw [hbase] at hscale
  apply le_trans ?_ hscale
  dsimp [k]
  omega


private theorem no_small_prime (p : ℕ) (hp : p.Prime) (hsmall : p < 41) :
    ¬ S_oeis_a181311.IsHighlyAbundant (46846800 * p) := by
  have htwo := hp.two_le
  have h : p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] := by
    interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) hp).elim
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine beaten_by (w := 91891800) (by decide) (by decide) ?_
    rw [show 46846800 * 2 = 93693600 by decide,
      sigma_certificate [(2, 5), (3, 2), (5, 2), (7, 1), (11, 1), (13, 2)] _ 446033952 (by decide),
      sigma_certificate [(2, 3), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] _ 449971200 (by decide)]
    decide
  · refine beaten_by (w := 136936800) (by decide) (by decide) ?_
    rw [show 46846800 * 3 = 140540400 by decide,
      sigma_certificate [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 2)] _ 675313920 (by decide),
      sigma_certificate [(2, 5), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (19, 1)] _ 682456320 (by decide)]
    decide
  · refine beaten_by (w := 232792560) (by decide) (by decide) ?_
    rw [show 46846800 * 5 = 234234000 by decide,
      sigma_certificate [(2, 4), (3, 2), (5, 3), (7, 1), (11, 1), (13, 2)] _ 1104465024 (by decide),
      sigma_certificate [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)] _ 1169925120 (by decide)]
    decide
  · refine beaten_by (w := 324324000) (by decide) (by decide) ?_
    rw [show 46846800 * 7 = 327927600 by decide,
      sigma_certificate [(2, 4), (3, 2), (5, 2), (7, 2), (11, 1), (13, 2)] _ 1563773796 (by decide),
      sigma_certificate [(2, 5), (3, 4), (5, 3), (7, 1), (11, 1), (13, 1)] _ 1598268672 (by decide)]
    decide
  · refine beaten_by (w := 514594080) (by decide) (by decide) ?_
    rw [show 46846800 * 11 = 515314800 by decide,
      sigma_certificate [(2, 4), (3, 2), (5, 2), (7, 1), (11, 2), (13, 2)] _ 2432537016 (by decide),
      sigma_certificate [(2, 5), (3, 3), (5, 1), (7, 2), (11, 1), (13, 1), (17, 1)] _ 2606204160 (by decide)]
    decide
  · refine beaten_by (w := 605404800) (by decide) (by decide) ?_
    rw [show 46846800 * 13 = 609008400 by decide,
      sigma_certificate [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 3)] _ 2854400640 (by decide),
      sigma_certificate [(2, 7), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1)] _ 3027931200 (by decide)]
    decide
  · refine beaten_by (w := 794233440) (by decide) (by decide) ?_
    rw [show 46846800 * 17 = 796395600 by decide,
      sigma_certificate [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 2), (17, 1)] _ 3950586432 (by decide),
      sigma_certificate [(2, 5), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (19, 1), (29, 1)] _ 3962649600 (by decide)]
    decide
  · refine beaten_by (w := 882161280) (by decide) (by decide) ?_
    rw [show 46846800 * 19 = 890089200 by decide,
      sigma_certificate [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 2), (19, 1)] _ 4389540480 (by decide),
      sigma_certificate [(2, 7), (3, 4), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)] _ 4478664960 (by decide)]
    decide
  · refine beaten_by (w := 1074427200) (by decide) (by decide) ?_
    rw [show 46846800 * 23 = 1077476400 by decide,
      sigma_certificate [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 2), (23, 1)] _ 5267448576 (by decide),
      sigma_certificate [(2, 6), (3, 3), (5, 2), (7, 1), (11, 1), (17, 1), (19, 1)] _ 5442508800 (by decide)]
    decide
  · refine beaten_by (w := 1347746400) (by decide) (by decide) ?_
    rw [show 46846800 * 29 = 1358557200 by decide,
      sigma_certificate [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 2), (29, 1)] _ 6584310720 (by decide),
      sigma_certificate [(2, 5), (3, 2), (5, 2), (7, 1), (11, 2), (13, 1), (17, 1)] _ 6807501792 (by decide)]
    decide
  · refine beaten_by (w := 1437836400) (by decide) (by decide) ?_
    rw [show 46846800 * 31 = 1452250800 by decide,
      sigma_certificate [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 2), (31, 1)] _ 7023264768 (by decide),
      sigma_certificate [(2, 4), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (19, 1)] _ 7362028800 (by decide)]
    decide
  · refine beaten_by (w := 1715313600) (by decide) (by decide) ?_
    rw [show 46846800 * 37 = 1733331600 by decide,
      sigma_certificate [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 2), (37, 1)] _ 8340126912 (by decide),
      sigma_certificate [(2, 6), (3, 2), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1)] _ 8821966608 (by decide)]
    decide

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a181311.main) := by
  intro h
  obtain ⟨p, hp, ha⟩ := h 46846800 OMA.highlyAbundant_counterexample
  by_cases hsmall : p < 41
  · exact OMA.no_small_prime p hp hsmall ha
  · exact OMA.no_large_prime p hp (by omega) ha
