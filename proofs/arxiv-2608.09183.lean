import OMAStatements.S_arxiv_2608_09183
import Mathlib

private lemma qFact_ne_zero (n : ℕ) : OMA.S_arxiv_2608_09183.qFact n ≠ 0 := by
  unfold OMA.S_arxiv_2608_09183.qFact
  rw [Finset.prod_ne_zero_iff]
  intro d hd
  rw [Finset.mem_Icc] at hd
  exact pow_ne_zero _ (Polynomial.cyclotomic.irreducible_rat (by omega)).ne_zero

private lemma denominator_ne_zero (n : ℕ) (b : ℕ → ℕ) :
    OMA.S_arxiv_2608_09183.denominator n b ≠ 0 := by
  unfold OMA.S_arxiv_2608_09183.denominator
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact pow_ne_zero _ (qFact_ne_zero i)

private lemma cyclotomic_dvd_qFact {n : ℕ} (hn : 2 ≤ n) :
    Polynomial.cyclotomic n ℚ ∣ OMA.S_arxiv_2608_09183.qFact n := by
  unfold OMA.S_arxiv_2608_09183.qFact
  have hmem : n ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  have hdvd : Polynomial.cyclotomic n ℚ ∣ Polynomial.cyclotomic n ℚ ^ (n / n) := by
    rw [Nat.div_self (by omega), pow_one]
  exact dvd_trans hdvd (Finset.dvd_prod_of_mem _ hmem)

private lemma not_cyclotomic_dvd_cyclotomic {n d : ℕ} (hd : 0 < d) (hdn : d < n) :
    ¬ (Polynomial.cyclotomic n ℚ ∣ Polynomial.cyclotomic d ℚ) := by
  intro hdvd
  have hdvdC : Polynomial.cyclotomic n ℂ ∣ Polynomial.cyclotomic d ℂ := by
    have h := Polynomial.map_dvd (algebraMap ℚ ℂ) hdvd
    simpa only [Polynomial.map_cyclotomic] using h
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  haveI : NeZero (n : ℂ) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  haveI : NeZero (d : ℂ) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  have hroot_n : (Polynomial.cyclotomic n ℂ).IsRoot ζ :=
    (Polynomial.isRoot_cyclotomic_iff).mpr hζ
  have hroot_d : (Polynomial.cyclotomic d ℂ).IsRoot ζ := by
    rcases hdvdC with ⟨q, hq⟩
    rw [Polynomial.IsRoot, hq, Polynomial.eval_mul, hroot_n.eq_zero, zero_mul]
  have hζd : IsPrimitiveRoot ζ d := (Polynomial.isRoot_cyclotomic_iff).mp hroot_d
  have hnd : n = d := hζ.eq_orderOf.trans hζd.eq_orderOf.symm
  omega

private lemma le_of_cyclotomic_dvd_qFact {k j : ℕ} (hk : 2 ≤ k)
    (hdvd : Polynomial.cyclotomic k ℚ ∣ OMA.S_arxiv_2608_09183.qFact j) :
    k ≤ j := by
  by_contra hlt
  push_neg at hlt
  have hk_prime : Prime (Polynomial.cyclotomic k ℚ) :=
    (Polynomial.cyclotomic.irreducible_rat (by omega)).prime
  unfold OMA.S_arxiv_2608_09183.qFact at hdvd
  rw [hk_prime.dvd_finset_prod_iff] at hdvd
  rcases hdvd with ⟨d, hd_mem, hd_dvd⟩
  rw [Finset.mem_Icc] at hd_mem
  have hd_dvd' : Polynomial.cyclotomic k ℚ ∣ Polynomial.cyclotomic d ℚ :=
    hk_prime.dvd_of_dvd_pow hd_dvd
  exact not_cyclotomic_dvd_cyclotomic (by omega) (by omega) hd_dvd'

private lemma lt_of_cyclotomic_dvd_denominator {n m : ℕ} {c : ℕ → ℕ} (hn : 2 ≤ n)
    (hdvd : Polynomial.cyclotomic n ℚ ∣ OMA.S_arxiv_2608_09183.denominator m c) :
    n < m := by
  have hn_prime : Prime (Polynomial.cyclotomic n ℚ) :=
    (Polynomial.cyclotomic.irreducible_rat (by omega)).prime
  unfold OMA.S_arxiv_2608_09183.denominator at hdvd
  rw [hn_prime.dvd_finset_prod_iff] at hdvd
  rcases hdvd with ⟨i, hi_mem, hi_dvd⟩
  rw [Finset.mem_range] at hi_mem
  have hi_dvd' : Polynomial.cyclotomic n ℚ ∣ OMA.S_arxiv_2608_09183.qFact i :=
    hn_prime.dvd_of_dvd_pow hi_dvd
  have hni : n ≤ i := le_of_cyclotomic_dvd_qFact hn hi_dvd'
  omega

private lemma eq_of_qFact_mul_eq {n m : ℕ} {b c : ℕ → ℕ}
    (hb : OMA.S_arxiv_2608_09183.BlockType n b)
    (hc : OMA.S_arxiv_2608_09183.BlockType m c)
    (h : OMA.S_arxiv_2608_09183.qFact n * OMA.S_arxiv_2608_09183.denominator m c =
      OMA.S_arxiv_2608_09183.qFact m * OMA.S_arxiv_2608_09183.denominator n b) :
    n = m := by
  have hle : ∀ {p q : ℕ} {u v : ℕ → ℕ},
      OMA.S_arxiv_2608_09183.BlockType p u →
      OMA.S_arxiv_2608_09183.qFact p * OMA.S_arxiv_2608_09183.denominator q v =
        OMA.S_arxiv_2608_09183.qFact q * OMA.S_arxiv_2608_09183.denominator p u →
      p ≤ q := by
    intro p q u v hp hpq
    have hp2 : 2 ≤ p := hp.1
    have hp_prime : Prime (Polynomial.cyclotomic p ℚ) :=
      (Polynomial.cyclotomic.irreducible_rat (by omega)).prime
    have hdvd : Polynomial.cyclotomic p ℚ ∣
        OMA.S_arxiv_2608_09183.qFact q * OMA.S_arxiv_2608_09183.denominator p u := by
      rw [← hpq]
      exact dvd_mul_of_dvd_left (cyclotomic_dvd_qFact hp2) _
    rcases hp_prime.dvd_or_dvd hdvd with h1 | h2
    · exact le_of_cyclotomic_dvd_qFact hp2 h1
    · exfalso
      have hlt : p < p := lt_of_cyclotomic_dvd_denominator hp2 h2
      omega
  exact le_antisymm (hle hb h) (hle hc h.symm)

private lemma eq_of_denominator_eq {n : ℕ} {b c : ℕ → ℕ}
    (hb : OMA.S_arxiv_2608_09183.BlockType n b)
    (hc : OMA.S_arxiv_2608_09183.BlockType n c)
    (hdenom : OMA.S_arxiv_2608_09183.denominator n c =
      OMA.S_arxiv_2608_09183.denominator n b) :
    b = c := by
  have hge2 : ∀ k, 2 ≤ k → b k = c k := by
    by_contra hne
    push_neg at hne
    let S : Finset ℕ := (Finset.range n).filter (fun k => 2 ≤ k ∧ b k ≠ c k)
    have hS : S.Nonempty := by
      rcases hne with ⟨k, hk2, hkb⟩
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hk2, hkb⟩⟩
      by_contra hkn
      have hkn' : n ≤ k := by omega
      exact hkb ((hb.2.2.1 k hkn').trans (hc.2.2.1 k hkn').symm)
    let k : ℕ := S.max' hS
    have hk_mem : k ∈ S := Finset.max'_mem S hS
    have hk_filt := Finset.mem_filter.mp hk_mem
    have hkn : k < n := Finset.mem_range.mp hk_filt.1
    have hk2 : 2 ≤ k := hk_filt.2.1
    have hkb : b k ≠ c k := hk_filt.2.2
    have hgt : ∀ j, k < j → b j = c j := by
      intro j hj
      by_cases hjn : j < n
      · by_contra hjb
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjn, by omega, hjb⟩
        have hjle : j ≤ k := Finset.le_max' S j hjS
        omega
      · have hjn' : n ≤ j := by omega
        exact (hb.2.2.1 j hjn').trans (hc.2.2.1 j hjn').symm
    have hsub : Finset.range (k + 1) ⊆ Finset.range n := Finset.range_mono (by omega)
    have hdenom' :
        (∏ j ∈ Finset.range n \ Finset.range (k + 1),
            OMA.S_arxiv_2608_09183.qFact j ^ c j) *
          ∏ j ∈ Finset.range (k + 1), OMA.S_arxiv_2608_09183.qFact j ^ c j =
        (∏ j ∈ Finset.range n \ Finset.range (k + 1),
            OMA.S_arxiv_2608_09183.qFact j ^ b j) *
          ∏ j ∈ Finset.range (k + 1), OMA.S_arxiv_2608_09183.qFact j ^ b j := by
      rw [Finset.prod_sdiff hsub, Finset.prod_sdiff hsub]
      exact hdenom
    have htail_eq :
        (∏ j ∈ Finset.range n \ Finset.range (k + 1),
            OMA.S_arxiv_2608_09183.qFact j ^ c j) =
        ∏ j ∈ Finset.range n \ Finset.range (k + 1),
            OMA.S_arxiv_2608_09183.qFact j ^ b j := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
      rw [hgt j (by omega)]
    have htail_ne :
        (∏ j ∈ Finset.range n \ Finset.range (k + 1),
            OMA.S_arxiv_2608_09183.qFact j ^ c j) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      exact pow_ne_zero _ (qFact_ne_zero j)
    rw [htail_eq] at hdenom'
    have hhead :
        (∏ j ∈ Finset.range (k + 1), OMA.S_arxiv_2608_09183.qFact j ^ c j) =
        ∏ j ∈ Finset.range (k + 1), OMA.S_arxiv_2608_09183.qFact j ^ b j :=
      mul_left_cancel₀ (by rwa [← htail_eq]) hdenom'
    rw [Finset.prod_range_succ, Finset.prod_range_succ] at hhead
    have hpow_ne : ∀ m : ℕ, OMA.S_arxiv_2608_09183.qFact k ^ m ≠ 0 :=
      fun m => pow_ne_zero m (qFact_ne_zero k)
    rcases lt_or_gt_of_ne hkb with hlt | hlt
    · have hpow : OMA.S_arxiv_2608_09183.qFact k ^ c k =
          OMA.S_arxiv_2608_09183.qFact k ^ b k *
            OMA.S_arxiv_2608_09183.qFact k ^ (c k - b k) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      rw [hpow, ← mul_assoc] at hhead
      have hhead' :
          (∏ j ∈ Finset.range k, OMA.S_arxiv_2608_09183.qFact j ^ c j) *
            OMA.S_arxiv_2608_09183.qFact k ^ (c k - b k) =
          ∏ j ∈ Finset.range k, OMA.S_arxiv_2608_09183.qFact j ^ b j := by
        apply mul_right_cancel₀ (hpow_ne (b k))
        calc
          ((∏ j ∈ Finset.range k, OMA.S_arxiv_2608_09183.qFact j ^ c j) *
              OMA.S_arxiv_2608_09183.qFact k ^ (c k - b k)) *
              OMA.S_arxiv_2608_09183.qFact k ^ b k
              = (∏ j ∈ Finset.range k, OMA.S_arxiv_2608_09183.qFact j ^ c j) *
                  OMA.S_arxiv_2608_09183.qFact k ^ b k *
                  OMA.S_arxiv_2608_09183.qFact k ^ (c k - b k) := by ring
          _ = (∏ j ∈ Finset.range k, OMA.S_arxiv_2608_09183.qFact j ^ b j) *
                OMA.S_arxiv_2608_09183.qFact k ^ b k := hhead
      have hdvd : Polynomial.cyclotomic k ℚ ∣ OMA.S_arxiv_2608_09183.denominator k b := by
        unfold OMA.S_arxiv_2608_09183.denominator
        rw [← hhead']
        exact dvd_mul_of_dvd_right (dvd_pow (cyclotomic_dvd_qFact hk2) (by omega)) _
      have hk_lt : k < k := lt_of_cyclotomic_dvd_denominator hk2 hdvd
      omega
    · have hpow : OMA.S_arxiv_2608_09183.qFact k ^ b k =
          OMA.S_arxiv_2608_09183.qFact k ^ c k *
            OMA.S_arxiv_2608_09183.qFact k ^ (b k - c k) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      rw [hpow, ← mul_assoc] at hhead
      have hhead' :
          ∏ j ∈ Finset.range k, OMA.S_arxiv_2608_09183.qFact j ^ c j =
          (∏ j ∈ Finset.range k, OMA.S_arxiv_2608_09183.qFact j ^ b j) *
            OMA.S_arxiv_2608_09183.qFact k ^ (b k - c k) := by
        apply mul_right_cancel₀ (hpow_ne (c k))
        calc
          (∏ j ∈ Finset.range k, OMA.S_arxiv_2608_09183.qFact j ^ c j) *
              OMA.S_arxiv_2608_09183.qFact k ^ c k
              = (∏ j ∈ Finset.range k, OMA.S_arxiv_2608_09183.qFact j ^ b j) *
                  OMA.S_arxiv_2608_09183.qFact k ^ c k *
                  OMA.S_arxiv_2608_09183.qFact k ^ (b k - c k) := hhead
          _ = ((∏ j ∈ Finset.range k, OMA.S_arxiv_2608_09183.qFact j ^ b j) *
                  OMA.S_arxiv_2608_09183.qFact k ^ (b k - c k)) *
                  OMA.S_arxiv_2608_09183.qFact k ^ c k := by ring
      have hdvd : Polynomial.cyclotomic k ℚ ∣ OMA.S_arxiv_2608_09183.denominator k c := by
        unfold OMA.S_arxiv_2608_09183.denominator
        rw [hhead']
        exact dvd_mul_of_dvd_right (dvd_pow (cyclotomic_dvd_qFact hk2) (by omega)) _
      have hk_lt : k < k := lt_of_cyclotomic_dvd_denominator hk2 hdvd
      omega
  have h1 : b 1 = c 1 := by
    have hn2 : 2 ≤ n := hb.1
    have hmem1 : 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hsum : ∑ i ∈ Finset.range n, i * b i = ∑ i ∈ Finset.range n, i * c i := by
      rw [hb.2.2.2, hc.2.2.2]
    rw [← Finset.add_sum_erase (Finset.range n) (fun i => i * b i) hmem1,
        ← Finset.add_sum_erase (Finset.range n) (fun i => i * c i) hmem1] at hsum
    have herase :
        ∑ i ∈ (Finset.range n).erase 1, i * b i =
        ∑ i ∈ (Finset.range n).erase 1, i * c i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_erase] at hi
      by_cases hi0 : i = 0
      · simp [hi0]
      · rw [hge2 i (by omega)]
    omega
  funext i
  rcases i with _ | _ | i
  · exact hb.2.1.trans hc.2.1.symm
  · exact h1
  · exact hge2 (i + 2) (by omega)

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_09183.main := by
  intro n m b c hb hc h
  have hnm : n = m := eq_of_qFact_mul_eq hb hc h
  subst hnm
  have hdenom : OMA.S_arxiv_2608_09183.denominator n c =
      OMA.S_arxiv_2608_09183.denominator n b :=
    mul_left_cancel₀ (qFact_ne_zero n) h
  have hbc : b = c := eq_of_denominator_eq hb hc hdenom
  subst hbc
  exact ⟨⟨Homeomorph.refl _⟩, ⟨Homeomorph.refl _⟩⟩
