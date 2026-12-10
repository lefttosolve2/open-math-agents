import OMAStatements.S_oeis_a335080

namespace OMA.S_oeis_a335080

open Finset
open scoped Nat

private def exponent (n p : ℕ) : ℕ :=
  if p ≤ n + 1 then 2 * n + 4 else 1

private theorem exponent_pos (n p : ℕ) : 0 < exponent n p := by
  simp only [exponent]
  split <;> omega

private def denominator (n p : ℕ) : ℕ := p ^ exponent n p

private theorem denominator_pos (n : ℕ) {p : ℕ} (hp : p.Prime) :
    0 < denominator n p := pow_pos hp.pos _

private theorem large_denominator (n : ℕ) {p : ℕ} (hp : p.Prime) :
    n + 1 < denominator n p := by
  by_cases hs : p ≤ n + 1
  · have h := Nat.lt_pow_self (n := 2 * n + 4) hp.one_lt
    simp only [denominator, exponent, if_pos hs]
    omega
  · simpa [denominator, exponent, hs] using Nat.lt_of_not_ge hs

private noncomputable def weight (n p : ℕ) : ℝ :=
  if p.Prime then 1 / (denominator n p : ℝ) else 0

private theorem weight_nonneg (n p : ℕ) : 0 ≤ weight n p := by
  unfold weight
  split <;> positivity

private theorem weight_lt (n p : ℕ) : weight n p < 1 / (n + 1 : ℝ) := by
  by_cases hp : p.Prime
  · rw [weight, if_pos hp]
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast large_denominator n hp
  · rw [weight, if_neg hp]
    positivity

private theorem find_primes (n : ℕ) (hn : 0 < n) :
    ∃ K : ℕ, n + 2 < K ∧
      (n : ℝ) / (n + 1) < ∑ p ∈ (range K).filter Nat.Prime, 1 / (denominator n p : ℝ) ∧
      (∑ p ∈ (range K).filter Nat.Prime, 1 / (denominator n p : ℝ)) < 1 := by
  let threshold : ℝ := n / (n + 1 : ℝ)
  have exists_large : ∃ K, threshold < ∑ p ∈ range K, weight n p := by
    by_contra! h
    apply not_summable_one_div_on_primes
    apply (summable_of_sum_range_le (weight_nonneg n) h).congr_atTop
    filter_upwards [Filter.eventually_ge_atTop (n + 2)] with p hp
    have hpn : ¬ p ≤ n + 1 := by omega
    by_cases h : p.Prime <;> simp [weight, h, denominator, exponent, hpn, Set.indicator]
  let K := Nat.find exists_large
  have hK := Nat.find_spec exists_large
  change threshold < ∑ p ∈ range K, weight n p at hK
  have initial_bound : (∑ p ∈ range (n + 2), weight n p) ≤ threshold := by
    have hterm p (hp : p ∈ range (n + 2)) :
        weight n p ≤ 1 / (2 * (n : ℝ) + 5) := by
      by_cases hprime : p.Prime
      · have hsmall : p ≤ n + 1 := by have := mem_range.mp hp; omega
        have hpow := Nat.lt_pow_self (n := 2 * n + 4) hprime.one_lt
        rw [weight, if_pos hprime]
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (show 2 * n + 5 ≤ denominator n p by
          rw [denominator, exponent, if_pos hsmall]
          omega)
      · rw [weight, if_neg hprime]
        positivity
    calc
      (∑ p ∈ range (n + 2), weight n p) ≤ ∑ _p ∈ range (n + 2), 1 / (2 * (n : ℝ) + 5) :=
        sum_le_sum hterm
      _ ≤ threshold := by
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat, mul_one_div]
        apply le_trans (b := (1 : ℝ) / 2)
        · apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
          nlinarith
        · dsimp [threshold]
          apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
          have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
  have hKbig : n + 2 < K := by
    by_contra! h
    exact hK.not_ge ((sum_le_sum_of_subset_of_nonneg (range_mono h)
      (fun p _ _ => weight_nonneg n p)).trans initial_bound)
  obtain ⟨j, hj⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  have hjSmall : (∑ p ∈ range j, weight n p) ≤ threshold := by
    by_contra! h
    have hle := Nat.find_min' exists_large h
    omega
  have hsum : (∑ p ∈ range K, weight n p) < 1 := by
    rw [hj, sum_range_succ]
    have := weight_lt n j
    have hidentity : threshold + 1 / (n + 1 : ℝ) = 1 := by
      dsimp [threshold]
      rw [← add_div, div_self (by positivity)]
    linarith
  refine ⟨K, hKbig, ?_, ?_⟩
  · simpa [sum_filter, weight, threshold] using hK
  · simpa [sum_filter, weight] using hsum

private theorem factorization_product (s : Finset ℕ) (e : ℕ → ℕ)
    (prime : ∀ p ∈ s, Nat.Prime p) (p : ℕ) :
    (∏ r ∈ s, r ^ e r).factorization p = if p ∈ s then e p else 0 := by
  rw [Nat.factorization_prod_apply (fun r hr => pow_ne_zero _ (prime r hr).ne_zero)]
  by_cases hp : p ∈ s
  · rw [if_pos hp, sum_eq_single p]
    · simp [(prime p hp).factorization_pow]
    · intro r hr hne
      simp [(prime r hr).factorization_pow, Ne.symm hne]
    · exact fun h => (h hp).elim
  · rw [if_neg hp]
    apply sum_eq_zero
    intro r hr
    have hne : p ≠ r := fun h => hp (h ▸ hr)
    simp [(prime r hr).factorization_pow, hne]

private theorem primeFactors_of_exponents {m : ℕ} {s : Finset ℕ}
    (support : ∀ p, 0 < m.factorization p ↔ p ∈ s) : m.primeFactors = s := by
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero, support]

private theorem residues_unique {m x y : ℕ} (hx : x < m) (hy : y < m)
    (residues : ∀ p ∈ m.primeFactors, Nat.ModEq (p ^ m.factorization p) x y) :
    x = y := by
  wlog hxy : x ≤ y
  · exact (this hy hx (fun p hp => (residues p hp).symm) (by omega)).symm
  have hm : m ≠ 0 := by omega
  have hdvd : m ∣ y - x := by
    rcases eq_or_ne (y - x) 0 with hzero | hz
    · rw [hzero]
      exact dvd_zero _
    apply (Nat.factorization_le_iff_dvd hm hz).1
    intro p
    by_cases hp : p ∈ m.primeFactors
    · exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hz).1
        (residues p hp).dvd'
    · have hzero : m.factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa [Nat.support_factorization] using hp
      simp [hzero]
  by_contra hne
  have := Nat.le_of_dvd (show 0 < y - x by omega) hdvd
  omega

private theorem spectralBasis_eq_image {m : ℕ} {s : Finset ℕ} {b : ℕ → ℕ}
    (hs : m.primeFactors = s) (hb : ∀ p ∈ s, b p < m)
    (residues : ∀ p ∈ s, ∀ r ∈ s, Nat.ModEq (r ^ m.factorization r) (b p)
      (if r = p then 1 else 0)) :
    spectralBasis m = s.image b := by
  classical
  ext x
  simp only [spectralBasis, mem_filter, mem_range, hs, mem_image]
  constructor
  · rintro ⟨hx, p, hp, hr⟩
    refine ⟨p, hp, residues_unique (hb p hp) hx ?_⟩
    intro r hrm
    have hrs : r ∈ s := hs ▸ hrm
    exact (residues p hp r hrs).trans (hr r hrs).symm
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hb p hp, p, hp, residues p hp⟩

private theorem construct (n : ℕ) (hn : 0 < n) :
    ∃ N : ℕ, ∃ s : Finset ℕ, ∃ b : ℕ → ℕ,
      0 < N ∧ N.primeFactors = s ∧ 2 ≤ s.card ∧
      (∀ p ∈ s, n * b p < N) ∧
      (∀ p ∈ s, ∀ r ∈ s, Nat.ModEq (r ^ N.factorization r) (b p)
        (if r = p then 1 else 0)) ∧
      Set.InjOn b (s : Set ℕ) ∧ (∑ p ∈ s, b p) = N + 1 ∧
      (∀ k, 0 < k → k ≤ n → k ∣ N ∧ (N / k).primeFactors = s) := by
  classical
  obtain ⟨K, hK, hsumlo, hsumhi⟩ := find_primes n hn
  let S := (range K).filter Nat.Prime
  let D := denominator n
  let M := ∏ p ∈ S, D p
  let c (p : ℕ) := ∏ r ∈ S.erase p, D r
  let A := ∑ p ∈ S, c p
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime := (mem_filter.mp hp).2
  have hsmall (p : ℕ) (hp : p.Prime) (hle : p ≤ n + 1) : p ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
  have hposM : 0 < M := prod_pos (fun p hp => denominator_pos n (hprime p hp))
  have hposc (p : ℕ) : 0 < c p := prod_pos (fun r hr =>
    denominator_pos n (hprime r (mem_erase.mp hr).2))
  have hsplit (p : ℕ) (hp : p ∈ S) : c p * D p = M := prod_erase_mul S D hp
  have hdiv (p : ℕ) (hp : p ∈ S) : D p ∣ M := dvd_prod_of_mem D hp
  have hdivc {p r : ℕ} (hp : p ∈ S) (hne : p ≠ r) : D p ∣ c r :=
    dvd_prod_of_mem D (mem_erase.mpr ⟨hne, hp⟩)
  have hresA (p : ℕ) (hp : p ∈ S) : Nat.ModEq (D p) A (c p) := by
    have hzero : Nat.ModEq (D p) (∑ r ∈ S.erase p, c r) 0 :=
      Nat.modEq_zero_iff_dvd.mpr <|
        dvd_sum fun r hr => hdivc hp (mem_erase.mp hr).1.symm
    have h := hzero.add_right (c p)
    rwa [sum_erase_add S c hp, zero_add] at h
  have hsum : (∑ p ∈ S, 1 / (D p : ℝ)) = (A : ℝ) / M := by
    rw [show (A : ℝ) = ∑ p ∈ S, (c p : ℝ) by simp [A], sum_div]
    apply sum_congr rfl
    intro p hp
    have heq : (c p : ℝ) * (D p : ℝ) = (M : ℝ) := by exact_mod_cast hsplit p hp
    rw [← heq]
    have hc : (c p : ℝ) ≠ 0 := by exact_mod_cast (hposc p).ne'
    field_simp
  change (n : ℝ) / (n + 1) < (∑ p ∈ S, 1 / (D p : ℝ)) at hsumlo
  change (∑ p ∈ S, 1 / (D p : ℝ)) < 1 at hsumhi
  rw [hsum] at hsumlo hsumhi
  have hMR : (0 : ℝ) < M := by exact_mod_cast hposM
  have hAM : A < M := by exact_mod_cast (div_lt_one hMR).mp hsumhi
  have hgap : n * M < (n + 1) * A := by
    have := (div_lt_div_iff₀ (by positivity : 0 < (n : ℝ) + 1) hMR).mp hsumlo
    exact_mod_cast (show (n : ℝ) * M < ((n : ℝ) + 1) * A by linarith)
  have hfactM := factorization_product S (exponent n) hprime
  have hcop : A.Coprime M := by
    apply Nat.coprime_of_dvd
    intro p hp hpA hpM
    have hpS : p ∈ S := by
      have hpos := hp.factorization_pos_of_dvd hposM.ne' hpM
      change 0 < (∏ r ∈ S, r ^ exponent n r).factorization p at hpos
      rw [hfactM] at hpos
      by_contra hnot
      simp [hnot] at hpos
    have hpDp : p ∣ D p := dvd_pow_self _ (exponent_pos n p).ne'
    have hpc : p ∣ c p := by
      have hac := (hresA p hpS).of_dvd hpDp
      exact Nat.modEq_zero_iff_dvd.mp (hac.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpA))
    obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpc
    have hne := (mem_erase.mp hr).1
    have hrprime := hprime r (mem_erase.mp hr).2
    have hpr' : p ∣ r := hp.dvd_of_dvd_pow hpr
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hrprime).mp hpr').symm
  let a := ((A : ZMod M)⁻¹).val
  have ha : Nat.ModEq M (a * A) 1 := by
    have ha' := ZMod.val_inv_mul hcop
    rwa [← Nat.cast_one, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff] at ha'
  obtain ⟨q, hqK, hq, hqa⟩ := Nat.forall_exists_prime_gt_and_modEq K hposM.ne'
    (Nat.coprime_of_mul_modEq_one A ha)
  have hqA := (hqa.mul_right A).trans ha
  have hqS : q ∉ S := fun h => by have := mem_range.mp (mem_filter.mp h).1; omega
  let N := q * M
  let E := q * (M - A) + 1
  let s := insert q S
  let b (p : ℕ) := if p = q then E else q * c p
  have hposN : 0 < N := mul_pos hq.pos hposM
  have hE : q * A + E = N + 1 := by
    dsimp [E, N]
    have heq : A + (M - A) = M := by omega
    rw [← add_assoc, ← Nat.mul_add, heq]
  have hEm : Nat.ModEq M E 0 := by
    apply hqA.add_left_cancel
    rw [hE, add_zero]
    simpa [N, mul_comm] using (Nat.ModEq.modulus_mul_add (m := M) (a := q) (b := 1))
  have hEq : Nat.ModEq q E 1 := by
    dsimp [E]
    exact Nat.ModEq.modulus_mul_add
  have hfactN (p : ℕ) :
      N.factorization p = (if p = q then 1 else 0) + (if p ∈ S then exponent n p else 0) := by
    rw [Nat.factorization_mul hq.ne_zero hposM.ne']
    simp only [Finsupp.add_apply]
    change q.factorization p + (∏ r ∈ S, r ^ exponent n r).factorization p = _
    rw [hfactM, hq.factorization, Finsupp.single_apply]
    by_cases hpq : p = q
    · simp [hpq]
    · simp [hpq, Ne.symm hpq]
  have hsupport (p : ℕ) : 0 < N.factorization p ↔ p ∈ s := by
    rw [hfactN]
    by_cases heq : p = q
    · simp [s, heq]
    · by_cases hp : p ∈ S
      · simp [s, heq, hp, exponent_pos]
      · simp [s, heq, hp]
  have hfac : N.primeFactors = s := primeFactors_of_exponents hsupport
  have hs2 : 2 ≤ s.card := by
    have htwo : 2 ∈ S := hsmall 2 Nat.prime_two (by omega)
    rw [card_insert_of_notMem hqS]
    have := card_pos.mpr ⟨2, htwo⟩
    omega
  have hres (p : ℕ) (hp : p ∈ s) (r : ℕ) (hr : r ∈ s) :
      Nat.ModEq (r ^ N.factorization r) (b p) (if r = p then 1 else 0) := by
    rcases mem_insert.mp hr with hrEq | hrS
    · subst r
      rw [hfactN, if_pos rfl, if_neg hqS, add_zero, pow_one]
      by_cases hpq : p = q
      · subst p
        simpa [b] using hEq
      · simpa [b, hpq, Ne.symm hpq] using
          (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q (c p)) : Nat.ModEq q (q * c p) 0)
    · have hrq : r ≠ q := fun heq => hqS (heq ▸ hrS)
      rw [hfactN, if_neg hrq, if_pos hrS, zero_add]
      change Nat.ModEq (D r) (b p) (if r = p then 1 else 0)
      by_cases hpq : p = q
      · subst p
        simpa [b, hrq] using hEm.of_dvd (hdiv r hrS)
      · by_cases hrp : r = p
        · subst r
          have h := (hqA.of_dvd (hdiv p hrS))
          have h' := ((hresA p hrS).mul_left q).symm.trans h
          simpa [b, hpq] using h'
        · simpa [b, hpq, hrp] using
            (Nat.modEq_zero_iff_dvd.mpr ((hdivc hrS hrp).trans (dvd_mul_left (c p) q)) :
              Nat.ModEq (D r) (q * c p) 0)
  have hb (p : ℕ) (hp : p ∈ s) : n * b p < N := by
    rcases mem_insert.mp hp with hpEq | hpS
    · subst p
      have hdiff : (n + 1) * (M - A) + 1 ≤ M := by
        have heq := Nat.mul_sub_left_distrib (n + 1) M A
        have hsum := Nat.add_mul n 1 M
        omega
      have hprod := Nat.mul_le_mul_left q hdiff
      have hq' : n + 1 ≤ q := by omega
      dsimp [b]
      rw [if_pos rfl]
      dsimp [E, N] at *
      nlinarith
    · have hpq : p ≠ q := fun heq => hqS (heq ▸ hpS)
      rw [show b p = q * c p by simp [b, hpq], mul_left_comm]
      apply Nat.mul_lt_mul_of_pos_left _ hq.pos
      rw [← hsplit p hpS, mul_comm n]
      exact Nat.mul_lt_mul_of_pos_left (lt_trans (by omega) (large_denominator n (hprime p hpS)))
        (hposc p)
  have hinj : Set.InjOn b (s : Set ℕ) := by
    intro p hp r hr heq
    by_contra hne
    have h1 := hres p hp p hp
    have h0 := hres r hr p hp
    rw [if_pos rfl] at h1
    rw [if_neg hne, ← heq] at h0
    have hmod := h1.symm.trans h0
    have hpos := (hsupport p).2 hp
    have hpprime := Nat.prime_of_mem_primeFactors (hfac.symm ▸ hp)
    have hpow : 1 < p ^ N.factorization p := one_lt_pow₀ hpprime.one_lt hpos.ne'
    exact (by decide : (1 : ℕ) ≠ 0)
      (hmod.eq_of_lt_of_lt hpow (by omega))
  have htotal : (∑ p ∈ s, b p) = N + 1 := by
    rw [sum_insert hqS]
    have hrest : (∑ p ∈ S, b p) = q * A := by
      change (∑ p ∈ S, b p) = q * ∑ p ∈ S, c p
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      have hpq : p ≠ q := fun heq => hqS (heq ▸ hp)
      simp [b, hpq]
    rw [hrest, show b q = E by simp [b], add_comm, hE]
  refine ⟨N, s, b, hposN, hfac, hs2, hb, hres, hinj, htotal, ?_⟩
  intro k hk hkn
  have hstrict (p : ℕ) (hpk : 0 < k.factorization p) :
      k.factorization p < N.factorization p := by
    have hp : p ∈ k.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact hpk.ne'
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpn := (Nat.le_of_mem_primeFactors hp).trans hkn
    have hpn' : p ≤ n + 1 := by omega
    have hpS := hsmall p hpprime hpn'
    have hlt := Nat.factorization_lt p hk.ne'
    rw [hfactN, if_pos hpS, exponent, if_pos hpn']
    omega
  have hle (p : ℕ) : k.factorization p ≤ N.factorization p := by
    by_cases hpk : 0 < k.factorization p
    · exact (hstrict p hpk).le
    · omega
  have hkd : k ∣ N := (Nat.factorization_le_iff_dvd hk.ne' hposN.ne').mp hle
  refine ⟨hkd, primeFactors_of_exponents (fun p => ?_)⟩
  rw [Nat.factorization_div hkd, Finsupp.tsub_apply]
  constructor
  · intro hp
    exact (hsupport p).1 (by omega)
  · intro hp
    by_cases hpk : 0 < k.factorization p
    · have := hstrict p hpk
      omega
    · have := (hsupport p).2 hp
      omega

end OMA.S_oeis_a335080

open OMA.S_oeis_a335080 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a335080.main := by
  intro n hn
  obtain ⟨N, s, b, hN, hs, hs2, hb, hres, hinj, hsum, hreduce⟩ := construct n hn
  refine ⟨fun i => N / (i.val + 1), fun i => ?_⟩
  simp only [Nat.div_one, zero_add]
  let k := i.val + 1
  have hk : 0 < k := Nat.succ_pos _
  have hkn : k ≤ n := i.isLt
  obtain ⟨hkd, hsupport⟩ := hreduce k hk hkn
  have heq : k * (N / k) = N := Nat.mul_div_cancel' hkd
  have hb' (p : ℕ) (hp : p ∈ s) : b p < N / k := by
    have h := (Nat.mul_le_mul_right (b p) hkn).trans_lt (hb p hp)
    rw [← heq] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have hle (r : ℕ) : (N / k).factorization r ≤ N.factorization r := by
    rw [Nat.factorization_div hkd, Finsupp.tsub_apply]
    exact Nat.sub_le _ _
  have himage := spectralBasis_eq_image hsupport hb'
    (fun p hp r hr => (hres p hp r hr).of_dvd (pow_dvd_pow r (hle r)))
  have hfull := spectralBasis_eq_image hs (fun p hp => by
    exact (Nat.le_mul_of_pos_left (b p) hn).trans_lt (hb p hp)) hres
  change 2 ≤ (N / k).primeFactors.card ∧
    k * (N / k) = N ∧ spectralBasis (N / k) = spectralBasis N ∧ _
  refine ⟨by simpa [hsupport] using hs2, heq, himage.trans hfull.symm, ?_⟩
  change (∑ x ∈ spectralBasis (N / k), x) = k * (N / k) + 1
  rw [himage, sum_image hinj, heq]
  exact hsum
