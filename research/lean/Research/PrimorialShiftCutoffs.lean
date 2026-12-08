import Mathlib

/-!
# Lower bounds for prime-shift searches in arithmetic progressions

No fixed multiple of the number of prime divisors of the modulus can bound
the number of shifts required. The threshold is uniform over all sequences
of nonnegative integer offsets.
-/

namespace PrimeShiftCover

/-- Any prescribed pool of sufficiently many unused primes works for every input. -/
theorem extend_with_prescribed_primes {ι : Type*} (T : Finset ι) (s : ι → ℕ)
    (D a : ℕ) (hD : 0 < D) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ ¬p ∣ D)
    (budget : (T.filter fun i => (a+s i).Coprime D).card ≤ P.card) :
    ∃ b < D * ∏ p ∈ P, p, b ≡ a [MOD D] ∧
      ∀ i ∈ T, ¬(b+s i).Coprime (D * ∏ p ∈ P, p) := by
  classical
  let U := T.filter fun i => (a+s i).Coprime D
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card U ≤ Fintype.card P by simpa [U] using budget)
  let f : U → ℕ := fun i => (e i).val
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let x := Function.extend f (fun i : U => s i) (fun _ => 0)
  have hx (i : U) : x (f i) = s i := inj.extend_apply _ _ _
  let R (p : ℕ) := (x p+1)*p-x p
  have sum (p : ℕ) (hpp : 0 < p) : R p+x p = (x p+1)*p := by
    dsimp [R]
    exact Nat.sub_add_cancel ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hpp))
  have nonzero (p : ℕ) (hp : p ∈ P) : p ≠ 0 := (hP p hp).1.ne_zero
  have pair : Set.Pairwise (↑P : Set ℕ) (fun p q => p.Coprime q) := by
    intro p hp q hq h
    exact (Nat.coprime_primes (hP p hp).1 (hP q hq).1).mpr h
  let r := Nat.chineseRemainderOfFinset R id P nonzero pair
  let G := ∏ p ∈ P, p
  have hG : 0 < G := Finset.prod_pos fun p hp => (hP p hp).1.pos
  have cop : D.Coprime G := Nat.coprime_prod_right_iff.mpr fun p hp =>
    ((hP p hp).1.coprime_iff_not_dvd.mpr (hP p hp).2).symm
  obtain ⟨w, hwD, hwG⟩ := Nat.chineseRemainder cop a r
  let M := D*G
  have hM : 0 < M := Nat.mul_pos hD hG
  have dM : D ∣ M := dvd_mul_right D G
  have reduce := Nat.mod_modEq w M
  have wD := (reduce.of_dvd dM).trans hwD
  refine ⟨w%M,Nat.mod_lt _ hM,wD,?_⟩
  intro i hi
  by_cases hsurv : (a+s i).Coprime D
  · let j : U := ⟨i,Finset.mem_filter.mpr ⟨hi,hsurv⟩⟩
    let p := f j
    have hpP : p ∈ P := (e j).property
    have hpG : p ∣ G := Finset.dvd_prod_of_mem id hpP
    have hpM : p ∣ M := hpG.trans (dvd_mul_left _ _)
    have hw := ((reduce.of_dvd hpM).trans (hwG.of_dvd hpG)).trans (r.property p hpP)
    have hxp : x p = s i := hx j
    have hd : p ∣ R p+s i := by
      rw [← hxp,sum p (hP p hpP).1.pos]
      exact dvd_mul_left _ _
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,(hP p hpP).1,((hw.add_right (s i)).dvd_iff (dvd_refl p)).mpr hd,hpM⟩
  · exact fun hcop => hsurv (((wD.add_right (s i)).gcd_eq).symm.trans (hcop.coprime_dvd_right dM))

open Finset

/-- Primorials have arbitrarily large ratio to their Euler totient. -/
theorem exists_primorial_small_totient (C : ℕ) : ∃ N : ℕ,
    let D := ∏ p ∈ N.primesBelow, p
    0 < D ∧ C * D.totient < D := by
  classical
  let f := Set.indicator {p : ℕ | p.Prime} (fun p : ℕ => (1:ℝ)/p)
  have hf (p : ℕ) : 0 ≤ f p := Set.indicator_nonneg (fun _ _ => by positivity) _
  have enough : ∃ N : ℕ, Real.log ((C:ℝ)+1) < ∑ p ∈ range N, f p := by
    by_contra! h
    exact not_summable_one_div_on_primes (summable_of_sum_range_le hf h)
  obtain ⟨N,hN⟩ := enough
  let S := (range N).filter Nat.Prime
  have hp (p) (h : p ∈ S) : Nat.Prime p := (mem_filter.mp h).2
  have hsum : Real.log ((C:ℝ)+1) < ∑ p ∈ S, (1:ℝ)/p := by
    simpa only [S, sum_filter, f, Set.indicator_apply, Set.mem_ofPred_eq] using hN
  let D := ∏ p ∈ S, p
  have hd : 0 < D := prod_pos fun p hm => (hp p hm).pos
  have htot : D.totient = ∏ p ∈ S, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_prod hp]
    change D / D * _ = _
    rw [Nat.div_self hd, one_mul]
  have ratio : (D.totient:ℝ)/D ≤ Real.exp (-(∑ p ∈ S, (1:ℝ)/p)) := by
    rw [htot]
    dsimp [D]
    push_cast
    rw [← Finset.prod_div_distrib, ← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p _
      positivity
    · intro p hm
      have hpn := (hp p hm).pos
      have hpr : (0 : ℝ) < p := by exact_mod_cast hpn
      have he := Real.add_one_le_exp (-(1/(p:ℝ)))
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_div, div_self hpr.ne']
      linarith
  have hC : (0:ℝ) < C+1 := by positivity
  have hD : (0:ℝ) < D := by exact_mod_cast hd
  have hrat : (D.totient:ℝ)/D < 1/((C:ℝ)+1) := calc
    _ ≤ _ := ratio
    _ < Real.exp (-Real.log ((C:ℝ)+1)) := Real.exp_lt_exp.mpr (neg_lt_neg hsum)
    _ = _ := by rw [Real.exp_neg, Real.exp_log hC, one_div]
  have hstrict : (C+1)*D.totient < D := by
    have := (div_lt_div_iff₀ hD hC).mp hrat
    rw [one_mul, mul_comm] at this
    exact_mod_cast this
  exact ⟨N,hd,lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ C)) hstrict⟩

private theorem primesBelow_nth_product (r : ℕ) :
    (∏ p ∈ (Nat.nth Nat.Prime r).primesBelow, p) = ∏ i ∈ range r, Nat.nth Nat.Prime i := by
  let Q := (Nat.nth Nat.Prime r).primesBelow
  have hc : Q.card = r := (Nat.primesBelow_card_eq_primeCounting' _).trans (Nat.primeCounting'_nth_eq _)
  have hNth := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have himage : (range r).image (Nat.nth Nat.Prime) = Q := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hm
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
      exact Nat.mem_primesBelow.mpr ⟨hNth (Finset.mem_range.mp hi), Nat.prime_nth_prime i⟩
    · rw [hc, Finset.card_image_of_injective _ hNth.injective, Finset.card_range]
  change (∏ p ∈ Q, p) = _
  rw [← himage, Finset.prod_image]
  exact fun _ _ _ _ h => hNth.injective h

/-- The product of the first r primes has precisely r distinct prime divisors. -/
theorem first_primes_product_spec (r : ℕ) :
    0 < (∏ i ∈ range r, Nat.nth Nat.Prime i) ∧
      (∏ i ∈ range r, Nat.nth Nat.Prime i).primeFactors.card = r := by
  rw [← primesBelow_nth_product, Nat.primeFactors_prod
    (fun p hp => Nat.prime_of_mem_primesBelow hp)]
  exact ⟨prod_pos (fun p hp => (Nat.prime_of_mem_primesBelow hp).pos),
    (Nat.primesBelow_card_eq_primeCounting' _).trans (Nat.primeCounting'_nth_eq _)⟩

/-- Extend an initial prime product to exactly the first r primes. -/
theorem primorial_complement (N r : ℕ) (hr : N.primesBelow.card ≤ r) :
    let D := ∏ p ∈ N.primesBelow, p
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ Disjoint P D.primeFactors ∧
      P.card = r - D.primeFactors.card ∧
      D * (∏ p ∈ P, p) = ∏ i ∈ range r, Nat.nth Nat.Prime i := by
  classical
  let Q := (Nat.nth Nat.Prime r).primesBelow
  have hc : Q.card = r := (Nat.primesBelow_card_eq_primeCounting' _).trans (Nat.primeCounting'_nth_eq _)
  have hS : N.primesBelow ⊆ Q := by
    rcases le_total N (Nat.nth Nat.Prime r) with h | h
    · exact Nat.primesBelow_mono h
    · exact (Finset.eq_of_subset_of_card_le (Nat.primesBelow_mono h) (hr.trans hc.ge)).ge
  have hfac := Nat.primeFactors_prod (s := N.primesBelow)
    (fun p hp => Nat.prime_of_mem_primesBelow hp)
  dsimp only
  rw [hfac]
  refine ⟨Q \ N.primesBelow, fun p hp => Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1,
    Finset.sdiff_disjoint, (Finset.card_sdiff_of_subset hS).trans (by rw [hc]), ?_⟩
  rw [mul_comm, Finset.prod_sdiff hS]
  exact primesBelow_nth_product r

/-- Averaging the starting residue leaves at most the totient proportion
of any prescribed finite family of shifts coprime to the modulus. -/
theorem few_surviving_shifts (s : ℕ → ℕ) (T : Finset ℕ) {d : ℕ} (hd : 0 < d) :
    ∃ a < d, d * (T.filter fun i => (a+s i).Coprime d).card ≤ T.card * d.totient := by
  classical
  have one (x : ℕ) :
      ∑ a ∈ Finset.range d, (if (a+x).Coprime d then 1 else 0 : ℕ) = d.totient := by
    have h := Nat.filter_coprime_Ico_eq_totient d x
    rw [Finset.card_filter, Finset.sum_Ico_eq_sum_range] at h
    simpa [Nat.coprime_comm, Nat.add_comm] using h
  have total : ∑ a ∈ Finset.range d, (T.filter fun i => (a+s i).Coprime d).card =
      T.card * d.totient := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp [one]
  by_contra! h
  have H := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hd.ne') (fun a ha =>
    h a (Finset.mem_range.mp ha))
  rw [← Finset.mul_sum (Finset.range d) (fun a => (T.filter fun i => (a+s i).Coprime d).card) d,
    total] at H
  simp at H

private theorem budget {C r d t k : ℕ} (hd : 0 < d)
    (hφ : (2*C)*d.totient ≤ d) (hs : d*t ≤ C*r*d.totient) (hr : 2*k ≤ r) :
    k+t ≤ r := by
  have ht : d*(2*t) ≤ d*r := calc
    d*(2*t) = 2*(d*t) := by ring
    _ ≤ 2*(C*r*d.totient) := Nat.mul_le_mul_left _ hs
    _ = ((2*C)*d.totient)*r := by ring
    _ ≤ d*r := Nat.mul_le_mul_right _ hφ
  have ht' := Nat.le_of_mul_le_mul_left ht hd
  omega

/-- Even the modulus given by the first r primes admits an obstructing residue
class for the first C*r shifts. The threshold is independent of the offsets. -/
theorem primorial_blocks_linear_prefix (C : ℕ) : ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ s : ℕ → ℕ,
    let M := ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i
    ∃ b < M, ∀ n > M, n ≡ b [MOD M] → ∀ i < C*r, ¬ (n+s i).Prime := by
  obtain ⟨N, hN⟩ := exists_primorial_small_totient (2*C)
  let D := ∏ p ∈ N.primesBelow, p
  obtain ⟨hD, hφ⟩ := (show 0 < D ∧ (2*C)*D.totient < D from hN)
  have hpr (p : ℕ) (hp : p ∈ N.primesBelow) : p.Prime := (Nat.mem_primesBelow.mp hp).2
  have fac : D.primeFactors = N.primesBelow := Nat.primeFactors_prod hpr
  refine ⟨2*D.primeFactors.card,?_⟩
  intro r hr s
  let T := Finset.range (C*r)
  obtain ⟨a,_,ha⟩ := few_surviving_shifts s T hD
  have hsize : T.card = C*r := Finset.card_range _
  have fit := budget hD hφ.le (hsize ▸ ha) hr
  have hbase : N.primesBelow.card ≤ r := by rw [← fac]; omega
  obtain ⟨P,hprimes,hdis,hcard,hprod⟩ := primorial_complement N r hbase
  change P.card = r-D.primeFactors.card at hcard
  change D * (∏ p ∈ P, p) = ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i at hprod
  have fresh (q : ℕ) (hq : q ∈ P) : q.Prime ∧ ¬q ∣ D := by
    refine ⟨hprimes q hq,?_⟩
    intro h
    have hm := Nat.mem_primeFactors.mpr ⟨hprimes q hq,h,hD.ne'⟩
    exact Finset.disjoint_left.mp hdis hq hm
  obtain ⟨b,hb,_,hit⟩ := extend_with_prescribed_primes T s D a hD P fresh (by rw [hcard]; omega)
  rw [hprod] at hb hit
  refine ⟨b,hb,?_⟩
  intro n hn hnb i hi hp
  have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (first_primes_product_spec r).1 (by omega))
  exact hit i (Finset.mem_range.mpr hi) ((hnb.add_right (s i)).gcd_eq.symm.trans cop)

/-- Any cutoff guaranteeing a prime shift at arbitrarily large starts in
every residue class eventually exceeds every linear function of the budget. -/
theorem cutoff_grows_superlinearly (s K : ℕ → ℕ)
    (cover : ∀ r M b : ℕ, 0 < M → b < M → M.primeFactors.card ≤ r →
      ∀ B : ℕ, ∃ n > B, n ≡ b [MOD M] ∧ ∃ i < K r, (n+s i).Prime) :
    ∀ C : ℕ, ∃ r₀ : ℕ, ∀ r ≥ r₀, C*r < K r := by
  intro C
  obtain ⟨r₀,h⟩ := primorial_blocks_linear_prefix C
  refine ⟨r₀,?_⟩
  intro r hr
  let M := ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i
  obtain ⟨hM,hcount⟩ := first_primes_product_spec r
  obtain ⟨b,hb,hblock⟩ := h r hr s
  obtain ⟨n,hn,hnb,i,hi,hp⟩ := cover r M b hM hb hcount.le M
  by_contra! hbad
  exact hblock n hn hnb i (hi.trans_le hbad) hp

end PrimeShiftCover

#print axioms PrimeShiftCover.primorial_blocks_linear_prefix
#print axioms PrimeShiftCover.cutoff_grows_superlinearly
