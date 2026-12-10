import OMAReductions.R_oeis_a067843_R1_H2_R1_H3_R2

open Finset
open scoped BigOperators

private def primeRatio (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem one_le_ratio {p : ℕ} (hp : 2 ≤ p) : 1 ≤ primeRatio p := by
  have h : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact (one_le_div₀ (by linarith)).mpr (by linarith)

private theorem ratio_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    primeRatio q ≤ primeRatio p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold primeRatio
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith only [hpq'])

private def primePrefix (b : ℕ) (P : ℕ → Prop) [DecidablePred P] : Finset ℕ :=
  (range (b + 1)).filter fun p => p.Prime ∧ P p

/-- At fixed cardinality, the initial admissible primes give the largest product.
The two set differences are compared using the ratio at the cutoff. -/
private theorem prefix_max {b : ℕ} (hb : 2 ≤ b) {P : ℕ → Prop} [DecidablePred P]
    (S : Finset ℕ) (hP : ∀ p ∈ S, p.Prime ∧ P p) (hcard : S.card ≤ (primePrefix b P).card) :
    (∏ p ∈ S, primeRatio p) ≤ ∏ p ∈ primePrefix b P, primeRatio p := by
  let T := primePrefix b P
  have hT : ∀ p ∈ T, p ≤ b ∧ p.Prime := by
    intro p hp
    have h := mem_filter.mp hp
    exact ⟨by have := mem_range.mp h.1; omega, h.2.1⟩
  have hD : (S \ T).card ≤ (T \ S).card := card_sdiff_le_card_sdiff_iff.mpr hcard
  have hout : (∏ p ∈ S \ T, primeRatio p) ≤ primeRatio b ^ (S \ T).card := by
    rw [← prod_const]
    refine prod_le_prod (fun p hp => le_trans zero_le_one (one_le_ratio (hP p (mem_sdiff.mp hp).1).1.two_le)) ?_
    intro p hp
    obtain ⟨hpS, hpT⟩ := mem_sdiff.mp hp
    have hbp : b ≤ p := by
      by_contra! h
      exact hpT (mem_filter.mpr ⟨mem_range.mpr (by omega), hP p hpS⟩)
    exact ratio_antitone hb hbp
  have hmiss : primeRatio b ^ (T \ S).card ≤ ∏ p ∈ T \ S, primeRatio p := by
    rw [← prod_const]
    refine prod_le_prod (fun _ _ => le_trans zero_le_one (one_le_ratio hb)) ?_
    intro p hp
    obtain ⟨hpb, hpp⟩ := hT p (mem_sdiff.mp hp).1
    exact ratio_antitone hpp.two_le hpb
  have hdiff := (hout.trans (pow_le_pow_right₀ (one_le_ratio hb) hD)).trans hmiss
  have hI : 0 ≤ ∏ p ∈ S ∩ T, primeRatio p :=
    prod_nonneg fun p hp => le_trans zero_le_one (one_le_ratio (hP p (mem_inter.mp hp).1).1.two_le)
  have hs : (∏ p ∈ S \ T, primeRatio p) * (∏ p ∈ S ∩ T, primeRatio p) =
      ∏ p ∈ S, primeRatio p := by
    simpa only [sdiff_inter_self_left] using
      (prod_sdiff (f := primeRatio) (inter_subset_left : S ∩ T ⊆ S))
  have ht : (∏ p ∈ T \ S, primeRatio p) * (∏ p ∈ S ∩ T, primeRatio p) =
      ∏ p ∈ T, primeRatio p := by
    simpa only [sdiff_inter_self_right] using
      (prod_sdiff (f := primeRatio) (inter_subset_right : S ∩ T ⊆ T))
  rw [← hs, ← ht]
  exact mul_le_mul_of_nonneg_right hdiff hI

private theorem ratio_factor {p : ℕ} (hp : p.Prime) :
    (1 - (p : ℚ)⁻¹) * primeRatio p = 1 := by
  have h : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hn : (p : ℚ) ≠ 0 := by linarith
  have hm : (p : ℚ) - 1 ≠ 0 := by linarith
  unfold primeRatio
  field_simp

private theorem six_card : (primePrefix 19 (fun p => 5 ≤ p)).card = 6 := by decide +kernel
private theorem six_product : (∏ p ∈ primePrefix 19 (fun p => 5 ≤ p), primeRatio p) < 2 := by
  decide +kernel

private abbrev goodResidue (p : ℕ) : Prop := p % 24 ∈ ({1, 5, 19, 23} : Finset ℕ)

private def admissiblePrimes : List ℕ :=
  [5, 19, 23, 29, 43, 47, 53, 67, 71, 73, 97, 101, 139,
   149, 163, 167, 173, 191, 193, 197, 211, 239, 241, 263, 269, 283,
   293, 307, 311, 313, 317, 331, 337, 359, 379, 383, 389, 409, 431,
   433, 457, 461, 479, 499, 503, 509, 523, 547, 557, 571, 577, 599,
   601, 619, 643, 647, 653, 673, 677, 691, 701, 719, 739, 743, 769,
   773, 787, 797, 811, 821, 839, 859, 863, 883, 887, 907, 911, 937,
   941, 983, 1009, 1013, 1031, 1033, 1051, 1061, 1103, 1109, 1123, 1129, 1151,
   1153, 1171, 1181, 1201, 1223, 1229, 1249, 1277, 1291, 1297, 1301, 1319, 1321,
   1367, 1373, 1439, 1459, 1483, 1487, 1489, 1493, 1511, 1531, 1559, 1579, 1583,
   1607, 1609, 1613, 1627, 1637, 1657, 1699, 1709, 1723, 1733, 1747, 1753, 1777]

private def smallPrime (p : ℕ) : Prop :=
  if p ≤ 42 then p.Prime else p.Coprime (Nat.factorial 42)

private instance (p : ℕ) : Decidable (smallPrime p) := by
  unfold smallPrime
  infer_instance

private theorem smallPrime_iff {p : ℕ} (hb : p < 1778) : smallPrime p ↔ p.Prime := by
  by_cases hp : p ≤ 42
  · simp [smallPrime, hp]
  · simp only [smallPrime, if_neg hp]
    refine ⟨fun hc => ?_, fun h => h.coprime_factorial_of_lt (by omega)⟩
    by_contra hn
    have hf := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
    have hs := Nat.pow_le_pow_left (show 43 ≤ p.minFac by omega) 2
    have hm := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    omega

private def admissibleBlock (start count : ℕ) : List ℕ :=
  (List.range' start count).filter fun p => decide (smallPrime p ∧ goodResidue p)

private theorem admissibleBlock_append (start n m : ℕ) :
    admissibleBlock start n ++ admissibleBlock (start + n) m =
      admissibleBlock start (n + m) := by
  rw [admissibleBlock, admissibleBlock, admissibleBlock, ← List.filter_append,
    List.range'_append_1]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem admissible_eq : primePrefix 1777 goodResidue = admissiblePrimes.toFinset := by
  have h₀ : admissibleBlock 0 256 =
      [5, 19, 23, 29, 43, 47, 53, 67, 71, 73, 97, 101, 139, 149, 163, 167, 173,
       191, 193, 197, 211, 239, 241] := by decide +kernel
  have h₁ : admissibleBlock 256 256 =
      [263, 269, 283, 293, 307, 311, 313, 317, 331, 337, 359, 379, 383, 389,
       409, 431, 433, 457, 461, 479, 499, 503, 509] := by decide +kernel
  have h₂ : admissibleBlock 512 256 =
      [523, 547, 557, 571, 577, 599, 601, 619, 643, 647, 653, 673, 677, 691,
       701, 719, 739, 743] := by decide +kernel
  have h₃ : admissibleBlock 768 256 =
      [769, 773, 787, 797, 811, 821, 839, 859, 863, 883, 887, 907, 911, 937,
       941, 983, 1009, 1013] := by decide +kernel
  have h₄ : admissibleBlock 1024 256 =
      [1031, 1033, 1051, 1061, 1103, 1109, 1123, 1129, 1151, 1153, 1171, 1181,
       1201, 1223, 1229, 1249, 1277] := by decide +kernel
  have h₅ : admissibleBlock 1280 256 =
      [1291, 1297, 1301, 1319, 1321, 1367, 1373, 1439, 1459, 1483, 1487, 1489,
       1493, 1511, 1531] := by decide +kernel
  have h₆ : admissibleBlock 1536 242 =
      [1559, 1579, 1583, 1607, 1609, 1613, 1627, 1637, 1657, 1699, 1709, 1723,
       1733, 1747, 1753, 1777] := by decide +kernel
  have h : admissibleBlock 0 1778 = admissiblePrimes := by
    rw [← admissibleBlock_append 0 1536 242, ← admissibleBlock_append 0 1280 256,
      ← admissibleBlock_append 0 1024 256, ← admissibleBlock_append 0 768 256,
      ← admissibleBlock_append 0 512 256, ← admissibleBlock_append 0 256 256]
    change ((((((admissibleBlock 0 256 ++ admissibleBlock 256 256) ++
      admissibleBlock 512 256) ++ admissibleBlock 768 256) ++ admissibleBlock 1024 256) ++
      admissibleBlock 1280 256) ++ admissibleBlock 1536 242) = admissiblePrimes
    rw [h₀, h₁, h₂, h₃, h₄, h₅, h₆]
    rfl
  rw [← h]
  ext p
  simp only [primePrefix, mem_filter, mem_range, List.mem_toFinset, admissibleBlock,
    ← List.range_eq_range', List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact and_congr_right fun hp => and_congr (smallPrime_iff hp).symm Iff.rfl

private theorem admissible_nodup : admissiblePrimes.Nodup := by decide +kernel

private theorem admissible_card : (primePrefix 1777 goodResidue).card = 130 := by
  rw [admissible_eq, List.toFinset_card_of_nodup admissible_nodup]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem admissible_product : (∏ p ∈ primePrefix 1777 goodResidue, primeRatio p) < 2 := by
  let T := primePrefix 1777 goodResidue
  have hp (p : ℕ) (hm : p ∈ T) : 1 ≤ p := (mem_filter.mp hm).2.1.one_lt.le
  have hd : 0 < ∏ p ∈ T, ((p : ℚ) - 1) := by
    refine prod_pos fun p hm => ?_
    have hh : (2 : ℚ) ≤ p := by exact_mod_cast (mem_filter.mp hm).2.1.two_le
    linarith
  have hc : (∏ p ∈ T, ((p : ℚ) - 1)) = ((∏ p ∈ T, (p - 1)) : ℕ) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun p hm => (Nat.cast_sub (hp p hm)).symm
  have hn : (∏ p ∈ T, p) < 2 * (∏ p ∈ T, (p - 1)) := by
    have h : admissiblePrimes.prod < 2 * (admissiblePrimes.map (· - 1)).prod := by decide +kernel
    rw [show T = admissiblePrimes.toFinset from admissible_eq,
      List.prod_toFinset _ admissible_nodup, List.prod_toFinset _ admissible_nodup,
      List.map_id']
    exact h
  change (∏ p ∈ T, primeRatio p) < 2
  simp only [primeRatio, prod_div_distrib]
  apply (div_lt_iff₀ hd).mpr
  rw [hc, ← Nat.cast_prod]
  exact_mod_cast hn

theorem OMA.solution : OMA.R_oeis_a067843_R1_H2_R1_H3_R2.H2 := by
  constructor
  · intro N hodd hthree hN hcard
    have hP (p : ℕ) (hp : p ∈ N.primeFactors) : p.Prime ∧ 5 ≤ p := by
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      have h2 : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)
      have h3 : p ≠ 3 := by rintro rfl; exact hthree hd
      have hpar := Nat.odd_iff.mp (hpP.odd_of_ne_two h2)
      exact ⟨hpP, by have := hpP.two_le; omega⟩
    have hbound := (prefix_max (by decide : 2 ≤ 19) N.primeFactors hP
      (by simpa only [six_card] using hcard)).trans_lt six_product
    have hprod : (∏ p ∈ N.primeFactors, (1 - (p : ℚ)⁻¹)) *
        (∏ p ∈ N.primeFactors, primeRatio p) = 1 := by
      rw [← prod_mul_distrib]
      exact prod_eq_one fun p hp => ratio_factor (Nat.prime_of_mem_primeFactors hp)
    have heq : (N.totient : ℚ) * (∏ p ∈ N.primeFactors, primeRatio p) = N := by
      rw [Nat.totient_eq_mul_prod_factors, mul_assoc, hprod, mul_one]
    have ht : (0 : ℚ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < N)
    have hh := mul_lt_mul_of_pos_left hbound ht
    rw [heq, mul_comm (N.totient : ℚ) 2] at hh
    exact_mod_cast hh
  · intro S hP hres hcard
    exact (prefix_max (by decide : 2 ≤ 1777) S (fun p hp => ⟨hP p hp, hres p hp⟩)
      (by simpa only [admissible_card] using hcard)).trans_lt admissible_product
